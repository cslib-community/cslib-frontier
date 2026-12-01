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
# Beaver Oblivious Transfer Precomputation (Random-OT and Random-COT)

This module formalizes Donald Beaver's oblivious transfer precomputation ("Precomputing Oblivious
Transfer", CRYPTO 1995) in `CslibFrontier.Crypto.Protocols.MPC`, reducing chosen batched 1-out-of-2
oblivious transfer (`batchOTFunctionality` from `CslibFrontier.Crypto.Protocols.MPC.BatchOT`,
[Goldreich2004], Section 7.3.2, Eq. 7.20, p. 640) and chosen correlated oblivious transfer to
single-use random correlations:

1. **Ideal Random Oblivious Transfer (`randomOTSpec`, `randomOTSampler`, `randomOTWorld`,
   `randomOTFunctionality`):** samples uniform sender pairs `r : Fin k → Bool → R` and uniform
   receiver choice bits `b : Fin k → Bool`, giving `r` to slot `0` and `(b, fun j => r j (b j))` to
   slot `1`, with exact marginal uniformity theorems (`eval_randomOTSampler_slot0`,
   `eval_randomOTSampler_slot1`, `eval_randomOTSampler_slot1_with_unchosen`).
2. **Beaver Random-OT to Chosen-OT Protocol (`otPrecompSchedule`, `otPrecompProtocol`,
   `otPrecompSim`, `perfectSemiHonestPrivate_otPrecomp`):** reduces `batchOTFunctionality k R` over
   any finite additive commutative group `R` to one call to `randomOTSpec k R` plus two online
   messages (`d = xor c b` from receiver `1 → 0`, and `u j bit = m j bit + r j (xor bit (d j))`
   from sender `0 → 1`), proved perfectly semi-honest private against all 4 static coalitions `I`.
3. **Random-COT to Chosen-COT Protocol (`cotSpec`, `cotWorld`, `chosenCOTFunctionality`,
   `cotPrecompSchedule`, `cotPrecompProtocol`, `cotPrecompSim`,
   `perfectSemiHonestPrivate_cotPrecomp`):** reduces chosen correlated oblivious transfer
   `(Δ, c) ↦ (t, fun j => t j + if c j then Δ j else 0)` over any finite `[AddCommGroup R]` to one
   random-COT correlation `(q, (b, q + b · Δ))` plus **one** receiver-to-sender bit vector
   `d = xor c b` (zero sender-to-receiver online communication), via conditional negation when
   `d j = true`, proved perfectly semi-honest private against all 4 static coalitions `I`.

## References

* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.2.2.1 (Definition 7.2.1, pp. 620–622), Section 7.3.2 (Eq. 7.20, p. 640), and
  Section 7.5.1.2 (Definition 7.5.1, pp. 696–697).
* D. Beaver, *Precomputing Oblivious Transfer*, CRYPTO 1995.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib.Probability Cslib.ProbComp

/-! ### 1. Ideal Random Oblivious Transfer Correlation -/

/-- Specification for `k` parallel 1-out-of-2 random oblivious transfers over `R`: slot `0`
(sender) receives pairs `Fin k → Bool → R`, and slot `1` (receiver) receives random choice bits
and selected values `(Fin k → Bool) × (Fin k → R)`. -/
@[reducible] def randomOTSpec (k : ℕ) (R : Type) : MultiOracleSpec where
  Op := Unit
  arity _ := 2
  Query _ _ := Unit
  Answer _ s := match s with | ⟨0, _⟩ => Fin k → Bool → R | ⟨1, _⟩ => (Fin k → Bool) × (Fin k → R)

/-- Answer tuple for `randomOTSpec k R` from sender pairs `r` and receiver bits `b`. -/
def randomOTAnswer {k : ℕ} {R : Type} (r : Fin k → Bool → R) (b : Fin k → Bool) :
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

/-- `randomOTSpec k R` as a two-party functionality. -/
noncomputable def randomOTFunctionality (k : ℕ) (R : Type) [Fintype R] [Nonempty R] :
    Functionality 2 ((randomOTSpec k R).Query ()) ((randomOTSpec k R).Answer ()) :=
  fun _ => randomOTSampler k R

private theorem eval_randomOTSampler_eq_map (k : ℕ) (R : Type) [Fintype R] [Nonempty R] :
    ProbComp.eval (randomOTSampler k R) =
      (PMF.uniformOfFintype ((Fin k → Bool → R) × (Fin k → Bool))).map
        (fun p => randomOTAnswer p.1 p.2) := by
  simp only [randomOTSampler, pmf_norm, bind_pure_comp, ProbComp.eval_uniform,
    PMF.uniformOfFintype_bind_map]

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
        (fun ans => (ans 1, fun j => ans 0 j (!(ans 1).1 j))) =
      PMF.uniformOfFintype (((Fin k → Bool) × (Fin k → R)) × (Fin k → R)) := by
  let e :
      ((Fin k → Bool → R) × (Fin k → Bool)) ≃
        (((Fin k → Bool) × (Fin k → R)) × (Fin k → R)) :=
    { toFun := fun (r, b) => ((b, fun j => r j (b j)), fun j => r j (!b j))
      invFun := fun ((b, rb), rnot) =>
        (fun j bit => if bit = b j then rb j else rnot j, b)
      left_inv := fun (r, b) => by
        ext j bit
        · by_cases hbit : bit = b j
          · simp only [hbit, ↓reduceIte]
          · have hnot : bit = !b j := by revert hbit; cases bit <;> cases b j <;> decide
            simp only [hnot, Bool.not_ne_self, ↓reduceIte]
        · rfl
      right_inv := fun ((b, rb), rnot) => by
        refine Prod.ext (Prod.ext rfl (funext fun j => ?_)) (funext fun j => ?_)
        · simp only [↓reduceIte]
        · have hne : (!b j) ≠ b j := Bool.not_ne_self (b j)
          simp only [hne, ↓reduceIte] }
  rw [eval_randomOTSampler_eq_map, PMF.map_comp]
  have hcomp :
      ((fun ans : (i : Fin 2) → (randomOTSpec k R).Answer () i =>
          (ans 1, fun j => ans 0 j (!(ans 1).1 j))) ∘
        fun p : (Fin k → Bool → R) × (Fin k → Bool) => randomOTAnswer p.1 p.2) =
        e := by
    funext ⟨r, b⟩
    rfl
  rw [hcomp]
  exact PMF.uniformOfFintype_map_equiv e

/-- Slot `1`'s marginal output `(b, fun j => r j (b j))` from `randomOTSampler k R` is uniform. -/
theorem eval_randomOTSampler_slot1 (k : ℕ) (R : Type) [Fintype R] [Nonempty R] :
    (ProbComp.eval (randomOTSampler k R)).map (fun ans => ans 1) =
      PMF.uniformOfFintype ((Fin k → Bool) × (Fin k → R)) := by
  have hfst :
      (ProbComp.eval (randomOTSampler k R)).map (fun ans => ans 1) =
        ((ProbComp.eval (randomOTSampler k R)).map
          (fun ans => (ans 1, fun j => ans 0 j (!(ans 1).1 j)))).map Prod.fst := by
    rw [PMF.map_comp]
    rfl
  rw [hfst, eval_randomOTSampler_slot1_with_unchosen]
  exact @PMF.uniformOfFintype_prod_map_fst ((Fin k → Bool) × (Fin k → R)) (Fin k → R) _ _ _ _

/-! ### 2. Beaver (1995) Random-OT to Chosen-OT Protocol -/

/-- Communication schedule for Beaver's OT precomputation protocol: one call to `randomOTSpec k R`,
followed by masked choice bits `d` (`1 → 0`) and masked payload pairs `u` (`0 → 1`). -/
@[reducible] def otPrecompSchedule (k : ℕ) (R : Type) : Schedule 2 (randomOTSpec k R) :=
  [.oracle () (Function.Embedding.refl (Fin 2)),
   .message 1 0 (Fin k → Bool),
   .message 0 1 (Fin k → Bool → R)]

/-- Receiver's round-1 masked choice bits `d j = xor (c j) (b j)`. -/
def otPrecompMaskChoice {k : ℕ} (c b : Fin k → Bool) : Fin k → Bool :=
  fun j => xor (c j) (b j)

/-- Sender's round-2 masked message pairs `u j bit = m j bit + r j (xor bit (d j))`. -/
def otPrecompMaskPayload {k : ℕ} {R : Type} [AddCommGroup R]
    (m r : Fin k → Bool → R) (d : Fin k → Bool) : Fin k → Bool → R :=
  fun j bit => m j bit + r j (xor bit (d j))

/-- Receiver's local output recovery `u j (c j) - rb j`. -/
def otPrecompRecover {k : ℕ} {R : Type} [AddCommGroup R]
    (u : Fin k → Bool → R) (c : Fin k → Bool) (rb : Fin k → R) : Fin k → R :=
  fun j => u j (c j) - rb j

/-- Key Boolean cancellation identity for Beaver's OT precomputation:
`xor x (xor x y) = y`. -/
theorem xor_cancel_left (x y : Bool) : xor x (xor x y) = y := by
  cases x <;> cases y <;> rfl

/-- Exact algebraic correctness of Beaver's online un-masking step. -/
theorem otPrecompRecover_eq {k : ℕ} {R : Type} [AddCommGroup R]
    (m r : Fin k → Bool → R) (c b : Fin k → Bool) :
    otPrecompRecover (otPrecompMaskPayload m r (otPrecompMaskChoice c b)) c
        (fun j => r j (b j)) =
      fun j => m j (c j) := by
  ext j
  simp only [otPrecompRecover, otPrecompMaskPayload, otPrecompMaskChoice, xor_cancel_left,
    add_sub_cancel_right]

/-- Local strategy steps for Beaver's OT precomputation protocol. -/
def otPrecompSteps (k : ℕ) (R : Type) [AddCommGroup R] :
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

/-- Canonical sender view for `otPrecompProtocol k R`. -/
def otPrecompView0 {k : ℕ} {R : Type} [Zero R]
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

/-- Canonical receiver view for `otPrecompProtocol k R`. -/
def otPrecompView1 {k : ℕ} {R : Type} [Zero R]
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
    res.2 = batchOTAnswer x := by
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
  refine perfectSemiHonestPrivate_of_deterministic _ _ _ _ ?_ ?_
  · intro I x
    by_cases h0 : (0 : Fin 2) ∈ I <;> by_cases h1 : (1 : Fin 2) ∈ I
    · -- Coalition `{0, 1}`
      rw [evalWith_otPrecompProtocol, PMF.map_comp]
      simp only [otPrecompSim, h0, ↓reduceDIte, h1, pmf_norm, bind_pure_comp,
        ProbComp.eval_uniform, PMF.uniformOfFintype_bind_map]
      refine PMF.map_congr_on_support _ _ _ fun ⟨r, b⟩ _ => ?_
      funext ⟨i, hiMem⟩
      fin_cases i <;> rfl
    · -- Coalition `{0}`
      let e : ((Fin k → Bool → R) × (Fin k → Bool)) ≃
          ((Fin k → Bool → R) × (Fin k → Bool)) :=
        { toFun := fun (r, b) => (r, otPrecompMaskChoice (x 1) b)
          invFun := fun (r, d) => (r, otPrecompMaskChoice (x 1) d)
          left_inv := fun (r, b) => by
            refine Prod.ext rfl (funext fun j => xor_cancel_left (x 1 j) (b j))
          right_inv := fun (r, d) => by
            refine Prod.ext rfl (funext fun j => xor_cancel_left (x 1 j) (d j)) }
      rw [evalWith_otPrecompProtocol, PMF.map_comp]
      simp only [otPrecompSim, h0, ↓reduceDIte, h1, pmf_norm, bind_pure_comp,
        ProbComp.eval_uniform, PMF.uniformOfFintype_bind_map]
      conv_lhs => rw [← PMF.uniformOfFintype_map_equiv e, PMF.map_comp]
      refine PMF.map_congr_on_support _ _ _ fun rb _ => ?_
      rcases rb with ⟨r, b⟩
      funext ⟨i, hiMem⟩
      fin_cases i
      · rfl
      · exact absurd hiMem h1
    · -- Coalition `{1}`
      let e : ((Fin k → Bool → R) × (Fin k → Bool)) ≃
          ((Fin k → Bool) × (Fin k → R) × (Fin k → R)) :=
        { toFun := fun (r, b) =>
            (b,
             fun j => r j (b j),
             fun j => x 0 j (!(x 1 j)) + r j (!(b j)))
          invFun := fun (b, rb, rnot) =>
            (fun j bit =>
              if bit = b j then rb j else rnot j - x 0 j (!(x 1 j)),
             b)
          left_inv := fun (r, b) => by
            refine Prod.ext (funext fun j => funext fun bit => ?_) rfl
            by_cases hbit : bit = b j
            · simp only [hbit, ↓reduceIte]
            · have hnot : bit = !(b j) := by revert hbit; cases bit <;> cases b j <;> decide
              simp only [hnot, Bool.not_ne_self, ↓reduceIte, add_sub_cancel_left]
          right_inv := fun (b, rb, rnot) => by
            refine Prod.ext rfl (Prod.ext (funext fun j => ?_) (funext fun j => ?_))
            · simp only [↓reduceIte]
            · have hne : (!(b j)) ≠ b j := Bool.not_ne_self (b j)
              simp only [hne, ↓reduceIte, add_sub_cancel] }
      rw [evalWith_otPrecompProtocol, PMF.map_comp]
      simp only [otPrecompSim, h0, ↓reduceDIte, h1, pmf_norm, bind_pure_comp,
        ProbComp.eval_uniform, PMF.uniformOfFintype_bind_map]
      conv_lhs => rw [← PMF.uniformOfFintype_map_equiv e, PMF.map_comp]
      refine PMF.map_congr_on_support _ _ _ fun rb _ => ?_
      rcases rb with ⟨r, b⟩
      funext ⟨i, hiMem⟩
      fin_cases i
      · exact absurd hiMem h0
      · dsimp only [Function.comp_def, Finset.restrict]
        simp only [batchOTAnswer]
        congr 1
        ext j bit
        by_cases hbit : bit = x 1 j
        · simp only [hbit, ↓reduceIte, otPrecompMaskPayload, otPrecompMaskChoice,
            xor_cancel_left]
          rfl
        · have hnot : bit = !(x 1 j) := by revert hbit; cases bit <;> cases x 1 j <;> decide
          have hxor : xor (!(x 1 j)) (otPrecompMaskChoice (x 1) b j) = !(b j) := by
            simp only [otPrecompMaskChoice]
            cases x 1 j <;> cases b j <;> rfl
          simp only [hnot, Bool.not_ne_self, ↓reduceIte, otPrecompMaskPayload, hxor]
          change _ = x 0 j (!(x 1 j)) + r j (!(b j))
          rfl
    · -- Coalition `∅`
      rw [evalWith_otPrecompProtocol, PMF.map_comp]
      simp only [otPrecompSim, h0, ↓reduceDIte, h1, ProbComp.eval_pure]
      have hconst :
          ((fun (rv : ((i : Fin 2) → PartyView ((batchOTSpec k R).Query ())
              (fun _ => Unit) (otPrecompSchedule k R) i) ×
              ((i : Fin 2) → (batchOTSpec k R).Answer () i)) => I.restrict rv.1) ∘
            fun (p : (Fin k → Bool → R) × (Fin k → Bool)) =>
              (fun i : Fin 2 => match i with
                | ⟨0, _⟩ => otPrecompView0 (x 0) p.1 (otPrecompMaskChoice (x 1) p.2)
                | ⟨1, _⟩ => otPrecompView1 (x 1) p.2 (fun j => p.1 j (p.2 j))
                    (otPrecompMaskPayload (x 0) p.1 (otPrecompMaskChoice (x 1) p.2)),
               batchOTAnswer x)) =
            Function.const ((Fin k → Bool → R) × (Fin k → Bool))
              (fun i : I => match i with
                | ⟨⟨0, _⟩, hi0⟩ => absurd hi0 h0
                | ⟨⟨1, _⟩, hi1⟩ => absurd hi1 h1) := by
        funext _ ⟨i, hiMem⟩
        fin_cases i
        · exact absurd hiMem h0
        · exact absurd hiMem h1
      rw [hconst, PMF.map_const]
  · intro x r hr
    exact output_otPrecompProtocol_of_mem_support k R x hr

/-! ### 3. Beaver Random-COT to Chosen-COT (One Online Message) -/

/-- Two-party input type family for Chosen-COT: sender `0` holds correlation vector
`Δ : Fin k → R`, and receiver `1` holds choice bits `c : Fin k → Bool`. -/
@[reducible] def COTInput (k : ℕ) (R : Type) : Fin 2 → Type
  | ⟨0, _⟩ => Fin k → R
  | ⟨1, _⟩ => Fin k → Bool

/-- Specification for `k` parallel Random Correlated Oblivious Transfers (`Random-COT`) over `R`:
slot `0` (sender) submits correlation offsets `Δ : Fin k → R` and receives uniform `q : Fin k → R`;
slot `1` (receiver) submits `()` and receives `(b, fun j => q j + if b j then Δ j else 0)`. -/
@[reducible] def cotSpec (k : ℕ) (R : Type) : MultiOracleSpec where
  Op := Unit
  arity _ := 2
  Query _ s := match s with | ⟨0, _⟩ => Fin k → R | ⟨1, _⟩ => Unit
  Answer _ s := match s with | ⟨0, _⟩ => Fin k → R | ⟨1, _⟩ => (Fin k → Bool) × (Fin k → R)

/-- Answer tuple for `cotSpec k R` from correlation `Δ`, base vector `q`, and bits `b`. -/
def cotAnswer {k : ℕ} {R : Type} [AddCommGroup R]
    (Δ q : Fin k → R) (b : Fin k → Bool) :
    (s : Fin 2) → (cotSpec k R).Answer () s
  | ⟨0, _⟩ => q
  | ⟨1, _⟩ => (b, fun j => q j + if b j then Δ j else 0)

/-- Ideal memoryless world for `cotSpec k R`. -/
noncomputable def cotWorld (k : ℕ) (R : Type) [AddCommGroup R] [Fintype R] :
    MultiOracleWorld (cotSpec k R) :=
  fun _ query => do
    let q ← ProbComp.uniform (Fin k → R)
    let b ← ProbComp.uniform (Fin k → Bool)
    return cotAnswer (query 0) q b

/-- Chosen-bit Correlated Oblivious Transfer (`Chosen-COT`) functionality: sender inputs
`Δ : Fin k → R`, receiver inputs `c : Fin k → Bool`, and the functionality samples uniform
`t : Fin k → R` and returns `t` to sender `0` and `fun j => t j + if c j then Δ j else 0` to
receiver `1`. -/
noncomputable def chosenCOTFunctionality (k : ℕ) (R : Type) [AddCommGroup R] [Fintype R] :
    Functionality 2 (COTInput k R) (fun _ => Fin k → R) :=
  fun x => do
    let t ← ProbComp.uniform (Fin k → R)
    let Δ : Fin k → R := x 0
    let c : Fin k → Bool := x 1
    return fun i => match i with
      | ⟨0, _⟩ => t
      | ⟨1, _⟩ => fun j => t j + if c j then Δ j else 0

/-- One-message schedule reducing `Chosen-COT` to `Random-COT`: one call to `cotSpec k R`
followed by a single receiver-to-sender bit vector `d = xor c b` (`0` sender-to-receiver
communication). -/
@[reducible] def cotPrecompSchedule (k : ℕ) (R : Type) : Schedule 2 (cotSpec k R) :=
  [.oracle () (Function.Embedding.refl (Fin 2)), .message 1 0 (Fin k → Bool)]

/-- Sender's conditional negation adjustment `if d j then -(q j + Δ j) else q j`. -/
def cotPrecompSenderOut {k : ℕ} {R : Type} [AddCommGroup R]
    (Δ q : Fin k → R) (d : Fin k → Bool) : Fin k → R :=
  fun j => if d j then -(q j + Δ j) else q j

/-- Receiver's conditional negation adjustment `if d j then -(w j) else w j`. -/
def cotPrecompReceiverOut {k : ℕ} {R : Type} [AddCommGroup R]
    (w : Fin k → R) (d : Fin k → Bool) : Fin k → R :=
  fun j => if d j then -(w j) else w j

/-- Exact algebraic correctness of the one-message Random-COT → Chosen-COT reduction over any
additive commutative group `R`. -/
theorem cotPrecomp_correct_algebra {k : ℕ} {R : Type} [AddCommGroup R]
    (Δ q : Fin k → R) (c b : Fin k → Bool) :
    cotPrecompReceiverOut (fun j => q j + if b j then Δ j else 0) (otPrecompMaskChoice c b) =
      fun j => cotPrecompSenderOut Δ q (otPrecompMaskChoice c b) j + if c j then Δ j else 0 := by
  ext j
  simp only [cotPrecompReceiverOut, cotPrecompSenderOut, otPrecompMaskChoice]
  by_cases hc : c j = true <;> by_cases hb : b j = true <;> simp only [hc, hb]
  · simp only [Bool.true_xor, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  · simp only [Bool.true_xor, Bool.not_false, ↓reduceIte, Bool.false_eq_true, add_zero]
    abel
  · simp only [Bool.false_xor, ↓reduceIte, Bool.false_eq_true, add_zero]
  · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte, add_zero]

/-- Local strategy steps for the Random-COT → Chosen-COT protocol. -/
def cotPrecompSteps (k : ℕ) (R : Type) [AddCommGroup R] :
    Steps (fun i => COTInput k R i × Unit) (fun _ => Fin k → R) (cotPrecompSchedule k R) :=
  .oracle (fun s =>
    match s with
    | ⟨0, _⟩ => fun (Δ, _) => Δ
    | ⟨1, _⟩ => fun _ => ()) <|
  .message (fun st₁ =>
    let ((c, _), r₀Recv) := st₁
    let (b, _) := r₀Recv 1 rfl
    otPrecompMaskChoice c b) <|
  .done fun i =>
    match i with
    | ⟨0, _⟩ => fun st₀ =>
        let (((Δ, _), r₀Recv), dRecv) := st₀
        cotPrecompSenderOut Δ (r₀Recv 0 rfl) (dRecv rfl)
    | ⟨1, _⟩ => fun st₁ =>
        let (((c, _), r₀Recv), _) := st₁
        let (b, w) := r₀Recv 1 rfl
        cotPrecompReceiverOut w (otPrecompMaskChoice c b)

/-- 1-message Beaver precomputation protocol realizing `chosenCOTFunctionality k R` in
`cotWorld k R`. -/
def cotPrecompProtocol (k : ℕ) (R : Type) [AddCommGroup R] :
    Protocol 2 (cotSpec k R) (cotPrecompSchedule k R)
      (COTInput k R) (fun _ => Unit) (fun _ => Fin k → R) where
  sampleCoins _ := pure ()
  steps := cotPrecompSteps k R

/-- Canonical sender view for `cotPrecompProtocol k R`. -/
def cotPrecompView0 {k : ℕ} {R : Type} [AddCommGroup R]
    (Δ q : Fin k → R) (d : Fin k → Bool) :
    PartyView (COTInput k R) (fun _ => Unit) (cotPrecompSchedule k R) 0 where
  input := Δ
  coins := ()
  received :=
    (Round.deliverOracle (spec := cotSpec k R) (op := ())
      (Function.Embedding.refl (Fin 2)) (cotAnswer Δ q (fun _ => false)) 0,
     (Round.deliverMessage (spec := cotSpec k R) (sender := 1) (receiver := 0) d 0, ()))

/-- Canonical receiver view for `cotPrecompProtocol k R`. -/
def cotPrecompView1 {k : ℕ} {R : Type} [Zero R]
    (c b : Fin k → Bool) (w : Fin k → R) :
    PartyView (COTInput k R) (fun _ => Unit) (cotPrecompSchedule k R) 1 where
  input := c
  coins := ()
  received :=
    (Round.deliverOracle (spec := cotSpec k R) (op := ())
      (Function.Embedding.refl (Fin 2))
      (fun s => match s with | ⟨0, _⟩ => fun _ => (0 : R) | ⟨1, _⟩ => (b, w)) 1,
     (Round.deliverMessage (spec := cotSpec k R) (sender := 1) (receiver := 0)
        (fun _ => false) 1, ()))

private theorem cotPrecompView0_eq {k : ℕ} {R : Type} [AddCommGroup R]
    (Δ q : Fin k → R) (b d : Fin k → Bool) :
    PartyView.mk (sc := cotPrecompSchedule k R) Δ ()
        (Round.deliverOracle (spec := cotSpec k R) (op := ())
          (Function.Embedding.refl (Fin 2)) (cotAnswer Δ q b) 0,
         (Round.deliverMessage (spec := cotSpec k R) (sender := 1) (receiver := 0) d 0, ())) =
      cotPrecompView0 Δ q d := by
  refine PartyView.ext rfl rfl (Prod.ext ?_ rfl)
  exact Round.received_oracle_ext fun s hs => by
    fin_cases s
    · rfl
    · have hcontra : (1 : ℕ) = 0 := congrArg Fin.val hs
      omega

private theorem cotPrecompView1_eq {k : ℕ} {R : Type} [AddCommGroup R]
    (Δ q : Fin k → R) (c b d : Fin k → Bool) :
    PartyView.mk (sc := cotPrecompSchedule k R) c ()
        (Round.deliverOracle (spec := cotSpec k R) (op := ())
          (Function.Embedding.refl (Fin 2)) (cotAnswer Δ q b) 1,
         (Round.deliverMessage (spec := cotSpec k R) (sender := 1) (receiver := 0) d 1, ())) =
      cotPrecompView1 c b (fun j => q j + if b j then Δ j else 0) := by
  refine PartyView.ext rfl rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
  · exact Round.received_oracle_ext fun s hs => by
      fin_cases s
      · have hcontra : (0 : ℕ) = 1 := congrArg Fin.val hs
        omega
      · rfl
  · exact Round.received_message_eq_of_ne (by decide) _ _

private theorem evalWith_cotPrecompProtocol (k : ℕ) (R : Type) [AddCommGroup R] [Fintype R]
    (x : (i : Fin 2) → COTInput k R i) :
    (cotPrecompProtocol k R).evalWith (cotWorld k R) x =
      (PMF.uniformOfFintype ((Fin k → R) × (Fin k → Bool))).map fun (q, b) =>
        let Δ : Fin k → R := x 0
        let c : Fin k → Bool := x 1
        let d := otPrecompMaskChoice c b
        let t := cotPrecompSenderOut Δ q d
        let out₁ := fun j => t j + if c j then Δ j else 0
        let views : (i : Fin 2) →
            PartyView (COTInput k R) (fun _ => Unit) (cotPrecompSchedule k R) i :=
          fun i => match i with
          | ⟨0, _⟩ => cotPrecompView0 Δ q d
          | ⟨1, _⟩ => cotPrecompView1 c b (fun j => q j + if b j then Δ j else 0)
        (views, fun i => match i with | ⟨0, _⟩ => t | ⟨1, _⟩ => out₁) := by
  rw [Protocol.evalWith_eq]
  change (ProbComp.eval (OracleComp.pi (fun _ : Fin 2 => (pure () : ProbComp Unit)))).bind _ = _
  rw [ProbComp.eval_pi_pure, PMF.pure_bind]
  simp only [cotPrecompProtocol, cotPrecompSteps, cotPrecompSchedule, cotWorld,
    Steps.evalWith_oracle, Steps.evalWith_message, Steps.evalWith_done,
    pmf_norm, bind_pure_comp, ProbComp.eval_uniform, PMF.uniformOfFintype_bind_map]
  rw [PMF.map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨q, b⟩ _ => congrArg PMF.pure ?_
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases i
    · exact cotPrecompView0_eq (x 0) q b _
    · exact cotPrecompView1_eq (x 0) q (x 1) b _
  · fin_cases i
    · rfl
    · exact cotPrecomp_correct_algebra (x 0) q (x 1) b

private theorem cotSenderOut_cancel_left {k : ℕ} {R : Type} [AddCommGroup R]
    (Δ q : Fin k → R) (d : Fin k → Bool) :
    (fun j => if d j then -(cotPrecompSenderOut Δ q d j) - Δ j
      else cotPrecompSenderOut Δ q d j) = q := by
  ext j
  dsimp only [cotPrecompSenderOut]
  cases hd : d j
  · simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte, neg_neg, add_sub_cancel_right]

private theorem cotSenderOut_cancel_right {k : ℕ} {R : Type} [AddCommGroup R]
    (Δ t : Fin k → R) (d : Fin k → Bool) :
    cotPrecompSenderOut Δ (fun j => if d j then -(t j) - Δ j else t j) d = t := by
  ext j
  dsimp only [cotPrecompSenderOut]
  cases hd : d j
  · simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte, sub_add_cancel, neg_neg]

/-- Output distribution correctness for `cotPrecompProtocol k R`. -/
theorem eval_output_cotPrecompProtocol (k : ℕ) (R : Type) [AddCommGroup R] [Fintype R]
    (x : (i : Fin 2) → COTInput k R i) :
    ((cotPrecompProtocol k R).evalWith (cotWorld k R) x).map Prod.snd =
      ProbComp.eval (chosenCOTFunctionality k R x) := by
  let Δ : Fin k → R := x 0
  let c : Fin k → Bool := x 1
  let e : ((Fin k → R) × (Fin k → Bool)) ≃ ((Fin k → R) × (Fin k → Bool)) :=
    { toFun := fun (q, b) =>
        (cotPrecompSenderOut Δ q (otPrecompMaskChoice c b), b)
      invFun := fun (t, b) =>
        let d := otPrecompMaskChoice c b
        (fun j => if d j then -(t j) - Δ j else t j, b)
      left_inv := fun (q, b) => Prod.ext (cotSenderOut_cancel_left Δ q _) rfl
      right_inv := fun (t, b) => Prod.ext (cotSenderOut_cancel_right Δ t _) rfl }
  rw [evalWith_cotPrecompProtocol, PMF.map_comp]
  have hid :
      ProbComp.eval (chosenCOTFunctionality k R x) =
        (PMF.uniformOfFintype ((Fin k → R) × (Fin k → Bool))).map
          (fun tb => fun i => match i with
            | ⟨0, _⟩ => tb.1
            | ⟨1, _⟩ => fun j => tb.1 j + if c j then Δ j else 0) := by
    simp only [chosenCOTFunctionality, pmf_norm, bind_pure_comp, ProbComp.eval_uniform]
    rw [← @PMF.uniformOfFintype_prod_map_fst (Fin k → R) (Fin k → Bool) _ _ _ _, PMF.map_comp]
    rfl
  rw [hid]
  conv_rhs => rw [← PMF.uniformOfFintype_map_equiv e, PMF.map_comp]
  refine PMF.map_congr_on_support _ _ _ fun qb _ => ?_
  rcases qb with ⟨q, b⟩
  rfl

/-- Static coalition simulator for `cotPrecompProtocol k R`. -/
noncomputable def cotPrecompSim (k : ℕ) (R : Type) [AddCommGroup R] [Fintype R]
    (I : Finset (Fin 2)) :
    CoalitionSimulator (cotPrecompSchedule k R)
      (COTInput k R) (fun _ => Unit) (fun _ => Fin k → R) I :=
  fun xI yI =>
    if h0 : (0 : Fin 2) ∈ I then
      if h1 : (1 : Fin 2) ∈ I then do
        let b ← ProbComp.uniform (Fin k → Bool)
        let Δ : Fin k → R := xI ⟨0, h0⟩
        let c : Fin k → Bool := xI ⟨1, h1⟩
        let t : Fin k → R := yI ⟨0, h0⟩
        let out₁ : Fin k → R := yI ⟨1, h1⟩
        let d := otPrecompMaskChoice c b
        let q : Fin k → R := fun j => if d j then -(t j) - Δ j else t j
        let w : Fin k → R := fun j => if d j then -(out₁ j) else out₁ j
        return fun i =>
          match i with
          | ⟨⟨0, _⟩, _⟩ => cotPrecompView0 Δ q d
          | ⟨⟨1, _⟩, _⟩ => cotPrecompView1 c b w
      else do
        let b ← ProbComp.uniform (Fin k → Bool)
        let Δ : Fin k → R := xI ⟨0, h0⟩
        let t : Fin k → R := yI ⟨0, h0⟩
        let q : Fin k → R := fun j => if b j then -(t j) - Δ j else t j
        return fun i =>
          match i with
          | ⟨⟨0, _⟩, _⟩ => cotPrecompView0 Δ q b
          | ⟨⟨1, _⟩, hi1⟩ => absurd hi1 h1
    else
      if h1 : (1 : Fin 2) ∈ I then do
        let b ← ProbComp.uniform (Fin k → Bool)
        let c : Fin k → Bool := xI ⟨1, h1⟩
        let out₁ : Fin k → R := yI ⟨1, h1⟩
        let d := otPrecompMaskChoice c b
        let w : Fin k → R := fun j => if d j then -(out₁ j) else out₁ j
        return fun i =>
          match i with
          | ⟨⟨0, _⟩, hi0⟩ => absurd hi0 h0
          | ⟨⟨1, _⟩, _⟩ => cotPrecompView1 c b w
      else
        pure fun i =>
          match i with
          | ⟨⟨0, _⟩, hi0⟩ => absurd hi0 h0
          | ⟨⟨1, _⟩, hi1⟩ => absurd hi1 h1

/-- Full 4-coalition perfect semi-honest privacy of `cotPrecompProtocol k R` in `cotWorld k R`
realizing `chosenCOTFunctionality k R`. -/
theorem perfectSemiHonestPrivate_cotPrecomp (k : ℕ) (R : Type) [AddCommGroup R] [Fintype R] :
    PerfectSemiHonestPrivate (cotPrecompProtocol k R) (cotWorld k R)
      (chosenCOTFunctionality k R) (cotPrecompSim k R) := by
  intro I x
  let Δ : Fin k → R := x 0
  let c : Fin k → Bool := x 1
  let eReal : ((Fin k → R) × (Fin k → Bool)) ≃ ((Fin k → R) × (Fin k → Bool)) :=
    { toFun := fun (q, b) =>
        (cotPrecompSenderOut Δ q (otPrecompMaskChoice c b), b)
      invFun := fun (t, b) =>
        let d := otPrecompMaskChoice c b
        (fun j => if d j then -(t j) - Δ j else t j, b)
      left_inv := fun (q, b) => Prod.ext (cotSenderOut_cancel_left Δ q _) rfl
      right_inv := fun (t, b) => Prod.ext (cotSenderOut_cancel_right Δ t _) rfl }
  have hreal :
      (cotPrecompProtocol k R).realJoint (cotWorld k R) I x =
        (PMF.uniformOfFintype ((Fin k → R) × (Fin k → Bool))).map fun (t, b) =>
          let d := otPrecompMaskChoice c b
          let q : Fin k → R := fun j => if d j then -(t j) - Δ j else t j
          let out₁ : Fin k → R := fun j => t j + if c j then Δ j else 0
          let w : Fin k → R := fun j => if d j then -(out₁ j) else out₁ j
          let views : (i : Fin 2) →
              PartyView (COTInput k R) (fun _ => Unit) (cotPrecompSchedule k R) i :=
            fun i => match i with
            | ⟨0, _⟩ => cotPrecompView0 Δ q d
            | ⟨1, _⟩ => cotPrecompView1 c b w
          (I.restrict views, fun i => match i with | ⟨0, _⟩ => t | ⟨1, _⟩ => out₁) := by
    rw [Protocol.realJoint, evalWith_cotPrecompProtocol, PMF.map_comp]
    conv_lhs => rw [← PMF.uniformOfFintype_map_equiv eReal.symm, PMF.map_comp]
    refine PMF.map_congr_on_support _ _ _ fun tb _ => ?_
    rcases tb with ⟨t, b⟩
    have hw :
        (fun j => (if otPrecompMaskChoice c b j then -(t j) - Δ j else t j) +
            if b j then Δ j else 0) =
          fun j => if otPrecompMaskChoice c b j then -(t j + if c j then Δ j else 0) else
            t j + if c j then Δ j else 0 := by
      ext j
      simp only [otPrecompMaskChoice]
      by_cases hc : c j = true <;> by_cases hb : b j = true <;> simp only [hc, hb]
      · simp only [Bool.true_xor, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      · simp only [Bool.true_xor, Bool.not_false, ↓reduceIte, Bool.false_eq_true, add_zero,
          sub_eq_add_neg, neg_add_rev]
        abel
      · simp only [Bool.false_xor, ↓reduceIte, Bool.false_eq_true, add_zero, sub_eq_add_neg]
        abel
      · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte, add_zero]
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · rcases i with ⟨i, hi⟩
      fin_cases i
      · rfl
      · dsimp only [Finset.restrict, Function.comp_def, Prod.map, eReal]
        congr 1
    · fin_cases i
      · exact cotSenderOut_cancel_right Δ t _
      · change (fun j => cotPrecompSenderOut Δ (fun j => if otPrecompMaskChoice c b j then
              -(t j) - Δ j else t j) (otPrecompMaskChoice c b) j + if c j then Δ j else 0) = _
        rw [cotSenderOut_cancel_right Δ t _]
  rw [hreal, eval_idealJoint]
  have hidealFun :
      ProbComp.eval (chosenCOTFunctionality k R x) =
        (PMF.uniformOfFintype (Fin k → R)).map
          (fun t => fun i : Fin 2 => match i with
            | ⟨0, _⟩ => t
            | ⟨1, _⟩ => fun j => t j + if x 1 j then x 0 j else 0) := by
    simp only [chosenCOTFunctionality, pmf_norm, bind_pure_comp, ProbComp.eval_uniform]
  rw [hidealFun, PMF.bind_map]
  by_cases h0 : (0 : Fin 2) ∈ I <;> by_cases h1 : (1 : Fin 2) ∈ I
  · -- Coalition `{0, 1}`
    simp only [cotPrecompSim, h0, ↓reduceDIte, h1, pmf_norm, bind_pure_comp,
      ProbComp.eval_uniform, PMF.map_comp, PMF.uniformOfFintype_bind_map]
    refine PMF.map_congr_on_support _ _ _ fun tb _ => ?_
    rcases tb with ⟨t, b⟩
    refine Prod.ext (funext fun ⟨i, hi⟩ => ?_) rfl
    fin_cases i <;> rfl
  · -- Coalition `{0}`
    let eB : (Fin k → Bool) ≃ (Fin k → Bool) :=
      { toFun := otPrecompMaskChoice c
        invFun := otPrecompMaskChoice c
        left_inv := fun b => funext fun j => xor_cancel_left (c j) (b j)
        right_inv := fun d => funext fun j => xor_cancel_left (c j) (d j) }
    simp only [cotPrecompSim, h0, ↓reduceDIte, h1, pmf_norm, bind_pure_comp,
      ProbComp.eval_uniform, PMF.map_comp]
    conv_lhs =>
      arg 2
      ext t
      dsimp only [Function.comp_def, Finset.restrict]
      rw [← PMF.uniformOfFintype_map_equiv eB, PMF.map_comp]
    rw [PMF.uniformOfFintype_bind_map]
    refine PMF.map_congr_on_support _ _ _ fun tb _ => ?_
    rcases tb with ⟨t, b⟩
    refine Prod.ext (funext fun ⟨i, hi⟩ => ?_) rfl
    fin_cases i
    · rfl
    · exact absurd hi h1
  · -- Coalition `{1}`
    simp only [cotPrecompSim, h0, ↓reduceDIte, h1, pmf_norm, bind_pure_comp,
      ProbComp.eval_uniform, PMF.map_comp, PMF.uniformOfFintype_bind_map]
    refine PMF.map_congr_on_support _ _ _ fun tb _ => ?_
    rcases tb with ⟨t, b⟩
    refine Prod.ext (funext fun ⟨i, hi⟩ => ?_) rfl
    fin_cases i
    · exact absurd hi h0
    · rfl
  · -- Coalition `∅`
    simp only [cotPrecompSim, h0, ↓reduceDIte, h1, ProbComp.eval_pure, PMF.pure_map]
    have hconst :
        (PMF.uniformOfFintype ((Fin k → R) × (Fin k → Bool))).map
            (fun tb : (Fin k → R) × (Fin k → Bool) =>
              let t := tb.1
              let b := tb.2
              let d := otPrecompMaskChoice c b
              let q : Fin k → R := fun j => if d j then -(t j) - Δ j else t j
              let out₁ : Fin k → R := fun j => t j + if c j then Δ j else 0
              let w : Fin k → R := fun j => if d j then -(out₁ j) else out₁ j
              let views : (i : Fin 2) →
                  PartyView (COTInput k R) (fun _ => Unit) (cotPrecompSchedule k R) i :=
                fun i => match i with
                | ⟨0, _⟩ => cotPrecompView0 Δ q d
                | ⟨1, _⟩ => cotPrecompView1 c b w
              (I.restrict views, fun i => match i with | ⟨0, _⟩ => t | ⟨1, _⟩ => out₁)) =
          ((PMF.uniformOfFintype ((Fin k → R) × (Fin k → Bool))).map Prod.fst).map
            (fun t =>
              (fun i : I => match i with
                | ⟨⟨0, _⟩, hi0⟩ => absurd hi0 h0
                | ⟨⟨1, _⟩, hi1⟩ => absurd hi1 h1,
               fun i : Fin 2 => match i with
                | ⟨0, _⟩ => t | ⟨1, _⟩ => fun j => t j + if c j then Δ j else 0)) := by
      rw [PMF.map_comp]
      refine PMF.map_congr_on_support _ _ _ fun tb _ => ?_
      rcases tb with ⟨t, b⟩
      refine Prod.ext (funext fun ⟨i, hi⟩ => ?_) rfl
      fin_cases i
      · exact absurd hi h0
      · exact absurd hi h1
    change (PMF.uniformOfFintype (Fin k → R)).map
        (fun t =>
          (fun i : I => match i with
            | ⟨⟨0, _⟩, hi0⟩ => absurd hi0 h0
            | ⟨⟨1, _⟩, hi1⟩ => absurd hi1 h1,
           fun i : Fin 2 => match i with
            | ⟨0, _⟩ => t | ⟨1, _⟩ => fun j => t j + if c j then Δ j else 0)) = _
    rw [← @PMF.uniformOfFintype_prod_map_fst (Fin k → R) (Fin k → Bool) _ _ _ _,
      ← hconst]

end Cslib.Crypto.Protocols.MPC
