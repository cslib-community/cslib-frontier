/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.BatchOT
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Beaver Oblivious Transfer Precomputation (Random-OT to Chosen-OT)

This module formalizes Beaver's Random-OT to Chosen-OT precomputation reduction (Donald Beaver,
"Precomputing Oblivious Transfer", CRYPTO 1995 — background context; primary PDF not inspected at
source) in `CslibFrontier.Crypto.Protocols.MPC`, reducing batched 1-out-of-2 oblivious transfer
(`batchOTFunctionality` from `CslibFrontier.Crypto.Protocols.MPC.BatchOT`, [Goldreich2004],
Section 7.3.2, Eq. 7.20, p. 640) over any finite additive commutative group `R` to one call to an
ideal Random-OT correlation plus two online messages:

1. **Ideal Random Oblivious Transfer (`randomOTSpec`, `randomOTAnswer`, `randomOTSampler`,
   `randomOTWorld`):** samples uniform sender pairs `r : Fin k → Bool → R` and uniform receiver
   choice bits `b : Fin k → Bool`, giving `r` to slot `0` and `(b, fun j => r j (b j))` to slot
   `1`, with exact marginal uniformity theorems (`eval_randomOTSampler_slot0`,
   `eval_randomOTSampler_slot1`, `eval_randomOTSampler_slot1_with_unchosen`).
2. **Beaver Random-OT to Chosen-OT Protocol (`otPrecompSchedule`, `otPrecompProtocol`,
   `otPrecompSim`, `perfectSemiHonestPrivate_otPrecomp`):** reduces `batchOTFunctionality k R` to
   one call to `randomOTSpec k R` plus two online messages (`d j = c j ^^ b j` from receiver
   `1 → 0`, and `u j bit = m j bit + r j (bit ^^ d j)` from sender `0 → 1`), proved perfectly
   semi-honest private against all 4 static coalitions `I`.

## Scope

`PerfectSemiHonestPrivate` establishes exact `PMF` equality of joint coalition views and outputs in
the ideal-correlation hybrid model (`randomOTWorld k R`) with unrestricted `ProbComp` simulators and
no polynomial-time simulator certificate (matching `Beaver.lean` and `OTMultiplication.lean`, and
differing from computational security in [Goldreich2004], Definitions 7.2.1 and 7.5.1). Random-COT
to Chosen-COT precomputation is deferred until a downstream library consumer lands.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.randomOTSpec`, `Cslib.Crypto.Protocols.MPC.randomOTAnswer`,
  `Cslib.Crypto.Protocols.MPC.randomOTSampler`, `Cslib.Crypto.Protocols.MPC.randomOTWorld`:
  ideal `k`-fold Random-OT correlation oracle and uniform sampler.
* `Cslib.Crypto.Protocols.MPC.otPrecompSchedule`, `Cslib.Crypto.Protocols.MPC.otPrecompMaskChoice`,
  `Cslib.Crypto.Protocols.MPC.otPrecompMaskPayload`, `Cslib.Crypto.Protocols.MPC.otPrecompRecover`,
  `Cslib.Crypto.Protocols.MPC.otPrecompProtocol`, `Cslib.Crypto.Protocols.MPC.otPrecompSim`:
  Beaver's Random-OT to Chosen-OT precomputation protocol and 4-coalition simulator.

## Main results

* `Cslib.Crypto.Protocols.MPC.eval_randomOTSampler_slot0`,
  `Cslib.Crypto.Protocols.MPC.eval_randomOTSampler_slot1`,
  `Cslib.Crypto.Protocols.MPC.eval_randomOTSampler_slot1_with_unchosen`: marginal uniformity and
  unchosen-entry independence of `randomOTSampler`.
* `Cslib.Crypto.Protocols.MPC.otPrecompRecover_eq`: algebraic correctness of online un-masking.
* `Cslib.Crypto.Protocols.MPC.output_otPrecompProtocol_of_mem_support`,
  `Cslib.Crypto.Protocols.MPC.perfectSemiHonestPrivate_otPrecomp`: output correctness and full
  4-coalition perfect semi-honest privacy of `otPrecompProtocol k R`.

## References

* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.2.2.1 (Definition 7.2.1, pp. 620–622), Section 7.3.2 (Eq. 7.20, p. 640), and
  Section 7.5.1.2 (Definition 7.5.1, pp. 696–697).
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib.Probability Cslib.ProbComp

/-! ### 1. Ideal Random Oblivious Transfer Correlation -/

/-- Specification for `k` parallel 1-out-of-2 random oblivious transfers over `R`: slot `0`
(sender) receives pairs `Fin k → Bool → R`, and slot `1` (receiver) receives random choice bits
and selected values `(Fin k → Bool) × (Fin k → R)`. -/
@[expose, reducible] def randomOTSpec (k : ℕ) (R : Type) : MultiOracleSpec where
  Op := Unit
  arity _ := 2
  Query _ _ := Unit
  Answer _ s := match s with | ⟨0, _⟩ => Fin k → Bool → R | ⟨1, _⟩ => (Fin k → Bool) × (Fin k → R)

/-- Answer tuple for `randomOTSpec k R` from sender pairs `r` and receiver bits `b`. -/
@[expose] def randomOTAnswer {k : ℕ} {R : Type} (r : Fin k → Bool → R) (b : Fin k → Bool) :
    (s : Fin 2) → (randomOTSpec k R).Answer () s
  | ⟨0, _⟩ => r
  | ⟨1, _⟩ => (b, fun j => r j (b j))

/-- Joint sampler for `randomOTSpec k R`: draws independent uniform `r : Fin k → Bool → R` and
`b : Fin k → Bool`. -/
noncomputable def randomOTSampler (k : ℕ) (R : Type) [Fintype R] [Nonempty R] :
    ProbComp ((s : Fin 2) → (randomOTSpec k R).Answer () s) := do
  let r ← ProbComp.uniform (Fin k → Bool → R)
  let b ← ProbComp.uniform (Fin k → Bool)
  return randomOTAnswer r b

/-- Memoryless ideal world for `randomOTSpec k R`. -/
noncomputable def randomOTWorld (k : ℕ) (R : Type) [Fintype R] [Nonempty R] :
    MultiOracleWorld (randomOTSpec k R) :=
  fun _ _ => randomOTSampler k R

private theorem eval_randomOTSampler_eq_map (k : ℕ) (R : Type) [Fintype R] [Nonempty R] :
    ProbComp.eval (randomOTSampler k R) =
      (PMF.uniformOfFintype ((Fin k → Bool → R) × (Fin k → Bool))).map
        (fun p => randomOTAnswer p.fst p.snd) := by
  simp only [randomOTSampler, pmf_norm, bind_pure_comp, ProbComp.eval_uniform,
    PMF.uniformOfFintype_bind_map]

private def randomOTSplitEquiv (k : ℕ) (R : Type) :
    ((Fin k → Bool → R) × (Fin k → Bool)) ≃
      (((Fin k → Bool) × (Fin k → R)) × (Fin k → R)) where
  toFun p := ((p.snd, fun j => p.fst j (p.snd j)), fun j => p.fst j (!(p.snd j)))
  invFun q := (fun j bit => if bit = q.fst.fst j then q.fst.snd j else q.snd j, q.fst.fst)
  left_inv p := by
    refine Prod.ext (funext fun j => funext fun bit => ?_) rfl
    by_cases hbit : bit = p.snd j
    · simp [hbit]
    · simp [Bool.eq_not_of_ne hbit]
  right_inv q := by
    refine Prod.ext (Prod.ext rfl (funext fun j => by simp)) (funext fun j => by simp)

/-- Slot `0`'s output `(r)` from `randomOTSampler k R` is uniformly distributed. -/
theorem eval_randomOTSampler_slot0 (k : ℕ) (R : Type) [Fintype R] [Nonempty R] :
    (ProbComp.eval (randomOTSampler k R)).map (fun ans => ans 0) =
      PMF.uniformOfFintype (Fin k → Bool → R) := by
  rw [eval_randomOTSampler_eq_map, PMF.map_comp]
  exact @PMF.uniformOfFintype_prod_map_fst (Fin k → Bool → R) (Fin k → Bool) _ _ _ _

/-- Jointly with slot `1`'s `(b, fun j => r j (b j))`, the unchosen sender entries
`fun j => r j (!b j)` remain independently uniform. -/
theorem eval_randomOTSampler_slot1_with_unchosen (k : ℕ) (R : Type) [Fintype R] [Nonempty R] :
    (ProbComp.eval (randomOTSampler k R)).map
        (fun ans => (ans 1, fun j => ans 0 j (!(ans 1).fst j))) =
      PMF.uniformOfFintype (((Fin k → Bool) × (Fin k → R)) × (Fin k → R)) := by
  rw [eval_randomOTSampler_eq_map, PMF.map_comp]
  exact PMF.uniformOfFintype_map_equiv (randomOTSplitEquiv k R)

/-- Slot `1`'s marginal output `(b, fun j => r j (b j))` from `randomOTSampler k R` is uniform. -/
theorem eval_randomOTSampler_slot1 (k : ℕ) (R : Type) [Fintype R] [Nonempty R] :
    (ProbComp.eval (randomOTSampler k R)).map (fun ans => ans 1) =
      PMF.uniformOfFintype ((Fin k → Bool) × (Fin k → R)) := by
  have hfst :
      (ProbComp.eval (randomOTSampler k R)).map (fun ans => ans 1) =
        ((ProbComp.eval (randomOTSampler k R)).map
          (fun ans => (ans 1, fun j => ans 0 j (!(ans 1).fst j)))).map Prod.fst := by
    rw [PMF.map_comp]
    rfl
  rw [hfst, eval_randomOTSampler_slot1_with_unchosen]
  exact @PMF.uniformOfFintype_prod_map_fst ((Fin k → Bool) × (Fin k → R)) (Fin k → R) _ _ _ _

/-! ### 2. Beaver (1995) Random-OT to Chosen-OT Protocol -/

/-- Communication schedule for Beaver's OT precomputation protocol: one call to `randomOTSpec k R`,
followed by masked choice bits `d` (`1 → 0`) and masked payload pairs `u` (`0 → 1`). -/
@[expose, reducible] def otPrecompSchedule (k : ℕ) (R : Type) : Schedule 2 (randomOTSpec k R) :=
  [.oracle () (Function.Embedding.refl (Fin 2)),
   .message 1 0 (Fin k → Bool),
   .message 0 1 (Fin k → Bool → R)]

/-- Receiver's round-1 masked choice bits `d j = c j ^^ b j`. -/
@[expose] def otPrecompMaskChoice {k : ℕ} (c b : Fin k → Bool) : Fin k → Bool :=
  fun j => c j ^^ b j

/-- Sender's round-2 masked message pairs `u j bit = m j bit + r j (bit ^^ d j)`. -/
@[expose] def otPrecompMaskPayload {k : ℕ} {R : Type} [AddCommGroup R]
    (m r : Fin k → Bool → R) (d : Fin k → Bool) : Fin k → Bool → R :=
  fun j bit => m j bit + r j (bit ^^ d j)

/-- Receiver's local output recovery `u j (c j) - rb j`. -/
@[expose] def otPrecompRecover {k : ℕ} {R : Type} [AddCommGroup R]
    (u : Fin k → Bool → R) (c : Fin k → Bool) (rb : Fin k → R) : Fin k → R :=
  fun j => u j (c j) - rb j

/-- Exact algebraic correctness of Beaver's online un-masking step. -/
theorem otPrecompRecover_eq {k : ℕ} {R : Type} [AddCommGroup R]
    (m r : Fin k → Bool → R) (c b : Fin k → Bool) :
    otPrecompRecover (otPrecompMaskPayload m r (otPrecompMaskChoice c b)) c
        (fun j => r j (b j)) =
      fun j => m j (c j) := by
  ext j
  simp only [otPrecompRecover, otPrecompMaskPayload, otPrecompMaskChoice, ← Bool.xor_assoc,
    Bool.xor_self, Bool.false_xor, add_sub_cancel_right]

private def otPrecompSteps (k : ℕ) (R : Type) [AddCommGroup R] :
    Steps (fun i => (batchOTSpec k R).Query () i × Unit)
      ((batchOTSpec k R).Answer ()) (otPrecompSchedule k R) :=
  .oracle (fun _ _ => ()) <|
  .message (fun st₁ =>
    let ((c, _), r₀Recv) := st₁
    let (b, _) := r₀Recv 1 rfl
    otPrecompMaskChoice c b) <|
  .message (fun st₀ =>
    let (((m, _), r₀Recv), dRecv) := st₀
    let r := r₀Recv 0 rfl
    let d := dRecv rfl
    otPrecompMaskPayload m r d) <|
  .done fun i =>
    match i with
    | ⟨0, _⟩ => fun _ => ()
    | ⟨1, _⟩ => fun st₁ =>
        let ((((c, _), r₀Recv), _), uRecv) := st₁
        let (_, rb) := r₀Recv 1 rfl
        let u := uRecv rfl
        otPrecompRecover u c rb

/-- Beaver's 2-party OT precomputation protocol realizing `batchOTFunctionality k R` in
`randomOTWorld k R`. -/
def otPrecompProtocol (k : ℕ) (R : Type) [AddCommGroup R] :
    Protocol 2 (randomOTSpec k R) (otPrecompSchedule k R)
      ((batchOTSpec k R).Query ()) (fun _ => Unit) ((batchOTSpec k R).Answer ()) where
  sampleCoins _ := pure ()
  steps := otPrecompSteps k R

private def otPrecompView0 {k : ℕ} {R : Type} [Zero R]
    (m r : Fin k → Bool → R) (d : Fin k → Bool) :
    PartyView ((batchOTSpec k R).Query ()) (fun _ => Unit) (otPrecompSchedule k R) 0 where
  input := m
  coins := ()
  received :=
    (Round.deliverOracle (spec := randomOTSpec k R) (op := ())
      (Function.Embedding.refl (Fin 2)) (randomOTAnswer r (fun _ => false)) 0,
     (Round.deliverMessage (spec := randomOTSpec k R) (sender := 1) (receiver := 0) d 0,
      (Round.deliverMessage (spec := randomOTSpec k R) (sender := 0) (receiver := 1)
        (fun _ _ => (0 : R)) 0, ())))

private def otPrecompView1 {k : ℕ} {R : Type} [Zero R]
    (c b : Fin k → Bool) (rb : Fin k → R) (u : Fin k → Bool → R) :
    PartyView ((batchOTSpec k R).Query ()) (fun _ => Unit) (otPrecompSchedule k R) 1 where
  input := c
  coins := ()
  received :=
    (Round.deliverOracle (spec := randomOTSpec k R) (op := ())
      (Function.Embedding.refl (Fin 2))
      (fun s => match s with | ⟨0, _⟩ => fun _ _ => (0 : R) | ⟨1, _⟩ => (b, rb)) 1,
     (Round.deliverMessage (spec := randomOTSpec k R) (sender := 1) (receiver := 0)
        (fun _ => false) 1,
      (Round.deliverMessage (spec := randomOTSpec k R) (sender := 0) (receiver := 1) u 1, ())))

private theorem otPrecompView0_eq {k : ℕ} {R : Type} [Zero R]
    (m r : Fin k → Bool → R) (b d : Fin k → Bool) (u : Fin k → Bool → R) :
    PartyView.mk (sc := otPrecompSchedule k R) m ()
        (Round.deliverOracle (spec := randomOTSpec k R) (op := ())
          (Function.Embedding.refl (Fin 2)) (randomOTAnswer r b) 0,
         (Round.deliverMessage (spec := randomOTSpec k R) (sender := 1) (receiver := 0) d 0,
          (Round.deliverMessage (spec := randomOTSpec k R) (sender := 0) (receiver := 1) u 0,
            ()))) =
      otPrecompView0 m r d := by
  refine PartyView.ext rfl rfl (Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ rfl)))
  · exact Round.received_oracle_ext fun s hs => by
      fin_cases s
      · rfl
      · have hcontra : (1 : ℕ) = 0 := congrArg Fin.val hs
        omega
  · exact Round.received_message_eq_of_ne (by decide) _ _

private theorem otPrecompView1_eq {k : ℕ} {R : Type} [Zero R]
    (c : Fin k → Bool) (r : Fin k → Bool → R) (b d : Fin k → Bool)
    (u : Fin k → Bool → R) :
    PartyView.mk (sc := otPrecompSchedule k R) c ()
        (Round.deliverOracle (spec := randomOTSpec k R) (op := ())
          (Function.Embedding.refl (Fin 2)) (randomOTAnswer r b) 1,
         (Round.deliverMessage (spec := randomOTSpec k R) (sender := 1) (receiver := 0) d 1,
          (Round.deliverMessage (spec := randomOTSpec k R) (sender := 0) (receiver := 1) u 1,
            ()))) =
      otPrecompView1 c b (fun j => r j (b j)) u := by
  refine PartyView.ext rfl rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl rfl)))
  · exact Round.received_oracle_ext fun s hs => by
      fin_cases s
      · have hcontra : (0 : ℕ) = 1 := congrArg Fin.val hs
        omega
      · rfl
  · exact Round.received_message_eq_of_ne (by decide) _ _

private theorem evalWith_otPrecompProtocol (k : ℕ) (R : Type)
    [AddCommGroup R] [Fintype R]
    (x : (i : Fin 2) → (batchOTSpec k R).Query () i) :
    (otPrecompProtocol k R).evalWith (randomOTWorld k R) x =
      (PMF.uniformOfFintype ((Fin k → Bool → R) × (Fin k → Bool))).map fun (r, b) =>
        let m : Fin k → Bool → R := x 0
        let c : Fin k → Bool := x 1
        let d := otPrecompMaskChoice c b
        let u := otPrecompMaskPayload m r d
        let views : (i : Fin 2) →
            PartyView ((batchOTSpec k R).Query ()) (fun _ => Unit) (otPrecompSchedule k R) i :=
          fun i => match i with
          | ⟨0, _⟩ => otPrecompView0 m r d
          | ⟨1, _⟩ => otPrecompView1 c b (fun j => r j (b j)) u
        (views, batchOTAnswer x) := by
  rw [Protocol.evalWith_eq]
  change (ProbComp.eval (OracleComp.pi (fun _ : Fin 2 => (pure () : ProbComp Unit)))).bind _ = _
  rw [ProbComp.eval_pi_pure, PMF.pure_bind]
  simp only [otPrecompProtocol, otPrecompSteps, otPrecompSchedule, randomOTWorld,
    Steps.evalWith_oracle, Steps.evalWith_message, Steps.evalWith_done,
    pmf_norm, eval_randomOTSampler_eq_map, PMF.bind_map]
  rw [PMF.map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨r, b⟩ _ => congrArg PMF.pure ?_
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases i
    · exact otPrecompView0_eq (x 0) r b _ _
    · exact otPrecompView1_eq (x 1) r b _ _
  · fin_cases i
    · rfl
    · exact otPrecompRecover_eq (x 0) r (x 1) b

/-- Output correctness of `otPrecompProtocol k R`: every execution in the support returns
`batchOTAnswer x`. -/
theorem output_otPrecompProtocol_of_mem_support (k : ℕ) (R : Type)
    [AddCommGroup R] [Fintype R]
    (x : (i : Fin 2) → (batchOTSpec k R).Query () i)
    {res : ((i : Fin 2) →
        PartyView ((batchOTSpec k R).Query ()) (fun _ => Unit) (otPrecompSchedule k R) i) ×
      ((i : Fin 2) → (batchOTSpec k R).Answer () i)}
    (hres : res ∈ ((otPrecompProtocol k R).evalWith (randomOTWorld k R) x).support) :
    res.snd = batchOTAnswer x := by
  rw [evalWith_otPrecompProtocol, PMF.mem_support_map_iff] at hres
  obtain ⟨_, _, rfl⟩ := hres
  rfl

/-- Static coalition simulator for `otPrecompProtocol k R`:
- `∅`: empty coalition view.
- `{0}`: draws fresh uniform `(r, d)`.
- `{1}`: draws fresh uniform `(b, rb, rnot)` and simulates `u` matching output `z` on `c` and
  `rnot` on `!c`.
- `{0, 1}`: draws fresh uniform `(r, b)` and runs the deterministic interaction on both inputs. -/
noncomputable def otPrecompSim (k : ℕ) (R : Type) [AddCommGroup R] [Fintype R]
    (I : Finset (Fin 2)) :
    CoalitionSimulator (otPrecompSchedule k R)
      ((batchOTSpec k R).Query ()) (fun _ => Unit) ((batchOTSpec k R).Answer ()) I :=
  fun xI yI =>
    if h0 : (0 : Fin 2) ∈ I then
      if h1 : (1 : Fin 2) ∈ I then do
        let r ← ProbComp.uniform (Fin k → Bool → R)
        let b ← ProbComp.uniform (Fin k → Bool)
        let m : Fin k → Bool → R := xI ⟨0, h0⟩
        let c : Fin k → Bool := xI ⟨1, h1⟩
        let d := otPrecompMaskChoice c b
        let u := otPrecompMaskPayload m r d
        return fun i =>
          match i with
          | ⟨⟨0, _⟩, _⟩ => otPrecompView0 m r d
          | ⟨⟨1, _⟩, _⟩ => otPrecompView1 c b (fun j => r j (b j)) u
      else do
        let r ← ProbComp.uniform (Fin k → Bool → R)
        let d ← ProbComp.uniform (Fin k → Bool)
        let m : Fin k → Bool → R := xI ⟨0, h0⟩
        return fun i =>
          match i with
          | ⟨⟨0, _⟩, _⟩ => otPrecompView0 m r d
          | ⟨⟨1, _⟩, hi1⟩ => absurd hi1 h1
    else
      if h1 : (1 : Fin 2) ∈ I then do
        let b ← ProbComp.uniform (Fin k → Bool)
        let rb ← ProbComp.uniform (Fin k → R)
        let rnot ← ProbComp.uniform (Fin k → R)
        let c : Fin k → Bool := xI ⟨1, h1⟩
        let z : Fin k → R := yI ⟨1, h1⟩
        let u : Fin k → Bool → R := fun j bit => if bit = c j then z j + rb j else rnot j
        return fun i =>
          match i with
          | ⟨⟨0, _⟩, hi0⟩ => absurd hi0 h0
          | ⟨⟨1, _⟩, _⟩ => otPrecompView1 c b rb u
      else
        pure fun i =>
          match i with
          | ⟨⟨0, _⟩, hi0⟩ => absurd hi0 h0
          | ⟨⟨1, _⟩, hi1⟩ => absurd hi1 h1

/-- Full 4-coalition perfect semi-honest privacy of `otPrecompProtocol k R` in
`randomOTWorld k R` realizing `batchOTFunctionality k R`. -/
theorem perfectSemiHonestPrivate_otPrecomp (k : ℕ) (R : Type) [AddCommGroup R] [Fintype R] :
    PerfectSemiHonestPrivate (otPrecompProtocol k R) (randomOTWorld k R)
      (batchOTFunctionality k R) (otPrecompSim k R) := by
  refine perfectSemiHonestPrivate_of_deterministic _ _ _ _ ?_
    (output_otPrecompProtocol_of_mem_support k R)
  intro I x
  by_cases h0 : (0 : Fin 2) ∈ I <;> by_cases h1 : (1 : Fin 2) ∈ I
  · rw [evalWith_otPrecompProtocol, PMF.map_comp]
    simp only [otPrecompSim, h0, ↓reduceDIte, h1, pmf_norm, bind_pure_comp,
      ProbComp.eval_uniform, PMF.uniformOfFintype_bind_map]
    refine PMF.map_congr_on_support _ _ _ fun ⟨r, b⟩ _ => funext fun ⟨i, _⟩ => ?_
    fin_cases i <;> rfl
  · let e : ((Fin k → Bool → R) × (Fin k → Bool)) ≃ ((Fin k → Bool → R) × (Fin k → Bool)) :=
      { toFun := fun (r, b) => (r, otPrecompMaskChoice (x 1) b)
        invFun := fun (r, d) => (r, otPrecompMaskChoice (x 1) d)
        left_inv := fun (r, b) => Prod.ext rfl (funext fun j => by
          simp only [otPrecompMaskChoice, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor])
        right_inv := fun (r, d) => Prod.ext rfl (funext fun j => by
          simp only [otPrecompMaskChoice, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]) }
    rw [evalWith_otPrecompProtocol, PMF.map_comp]
    simp only [otPrecompSim, h0, ↓reduceDIte, h1, pmf_norm, bind_pure_comp,
      ProbComp.eval_uniform, PMF.uniformOfFintype_bind_map]
    conv_lhs => rw [← PMF.uniformOfFintype_map_equiv e, PMF.map_comp]
    refine PMF.map_congr_on_support _ _ _ fun ⟨r, b⟩ _ => funext fun ⟨i, hi⟩ => ?_
    fin_cases i
    · rfl
    · exact absurd hi h1
  · let e := ((randomOTSplitEquiv k R).trans (Equiv.prodAssoc _ _ _)).trans
      ((Equiv.refl _).prodCongr
        ((Equiv.refl _).prodCongr (Equiv.addLeft fun j => x 0 j (!(x 1 j)))))
    rw [evalWith_otPrecompProtocol, PMF.map_comp]
    simp only [otPrecompSim, h0, ↓reduceDIte, h1, pmf_norm, bind_pure_comp,
      ProbComp.eval_uniform, PMF.uniformOfFintype_bind_map]
    conv_lhs => rw [← PMF.uniformOfFintype_map_equiv e, PMF.map_comp]
    refine PMF.map_congr_on_support _ _ _ fun ⟨r, b⟩ _ => funext fun ⟨i, hi⟩ => ?_
    fin_cases i
    · exact absurd hi h0
    · dsimp only [Function.comp_def, Finset.restrict, e, randomOTSplitEquiv, Equiv.trans_apply,
        Equiv.prodAssoc_apply, Equiv.prodCongr_apply, Equiv.refl_apply, Equiv.coe_addLeft,
        batchOTAnswer]
      congr 1
      ext j bit
      by_cases hbit : bit = x 1 j
      · simp only [hbit, ↓reduceIte, otPrecompMaskPayload, otPrecompMaskChoice, ← Bool.xor_assoc,
          Bool.xor_self, Bool.false_xor]
        rfl
      · have hnot : bit = !(x 1 j) := Bool.eq_not_of_ne hbit
        simp only [hnot, Bool.not_ne_self, ↓reduceIte, otPrecompMaskPayload, otPrecompMaskChoice,
          ← Bool.xor_assoc, Bool.not_xor_self, Bool.true_xor]
        rfl
  · rw [evalWith_otPrecompProtocol, PMF.map_comp]
    simp only [otPrecompSim, h0, ↓reduceDIte, h1, ProbComp.eval_pure]
    rw [← PMF.map_const (PMF.uniformOfFintype ((Fin k → Bool → R) × (Fin k → Bool))) _]
    refine PMF.map_congr_on_support _ _ _ fun _ _ => funext fun ⟨i, hi⟩ => ?_
    fin_cases i
    · exact absurd hi h0
    · exact absurd hi h1

end Cslib.Crypto.Protocols.MPC
