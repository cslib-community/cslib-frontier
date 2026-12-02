/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.BatchOT
public import CslibFrontier.Crypto.Protocols.MPC.Composition
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Information-Theoretic 1-out-of-2 Oblivious Transfer Combiners

This module formalizes semi-honest information-theoretic oblivious transfer (OT) combiners in the
`CslibFrontier.Crypto.Protocols.MPC` hybrid-oracle framework over `batchOTFunctionality k R`:

1. **Leaky Candidate OT World (`OTLeakage`, `leakyBatchOTSpec`, `candidateOTAnswer`,
   `otBehaviorWorld`, `unleakOTProtocol`, `unleakOTSim`):**
   models candidate `k`-parallel 1-out-of-2 OT oracles indexed by `op : Op` that always return the
   correct chosen values `fun j => q 0 j (q 1 j)` to slot `1`, while optionally leaking the
   receiver's choice bits `q 1` to slot `0` (`receiverLeaky`), all sender message tables `q 0` to
   slot `1` (`senderLeaky`), or both (`bothLeaky`). `unleakOTProtocol` strips the leakage fields
   to realize `batchOTFunctionality k R` when the underlying oracle is `.ideal` (and against single
   corrupted parties when the uncorrupted direction is private).
2. **(1, 2)-Sender-Privacy Combiner (`senderOTCombiner`, `scLeakage`, `senderOTCombinerSim`,
   `perfectSemiHonestPrivate_senderOTCombiner`):**
   combines two candidate OTs (`op₀, op₁ : Op`) by additively splitting each message pair
   `m = r + (m - r)` and querying both candidates on the receiver's choice bits `c`. It realizes
   `otBehaviorWorld (fun _ => scLeakage (mode op₀) (mode op₁))` whenever at least one candidate is
   sender-private, and realizes `batchOTFunctionality k R` when both are also receiver-private.
3. **(1, 2)-Receiver-Privacy Combiner (`receiverOTCombiner`, `rcLeakage`, `receiverOTCombinerSim`,
   `perfectSemiHonestPrivate_receiverOTCombiner`):**
   combines two candidate OTs (`op₀, op₁ : Op`) over any finite additive commutative group `R` by
   splitting choice bits `c = xor b₀ b₁`, calling `op₀` twice with `b₀` and `op₁` once with `b₁`
   on independent uniform masks `(r₀₀, r₀₁, t)`, and sending the 4-entry masked table
   `fun u₀ u₁ j => m j (xor u₀ u₁) + (if u₁ then r₀₁ j u₀ else r₀₀ j u₀) + t j u₁`. It realizes
   `otBehaviorWorld (fun _ => rcLeakage (mode op₀) (mode op₁))` whenever both candidates are
   sender-private, hiding choice bits `c` whenever at least one candidate is receiver-private.
4. **Full (2, 3)-Robust OT Combiner (`rc3OTProtocol`, `robust23OTProtocol`,
   `robust23OTBatchProtocol`) and (1, 2)-Composition Counterexamples:**
   following Harnik, Kilian, Naor, Reingold, and Rosen (EUROCRYPT 2005) and Meier, Przydatek, and
   Wullschleger (TCC 2007), composing `receiverOTCombiner` into a 3-candidate receiver combiner
   `rc3OTProtocol` and replacing its 3 sub-oracles with pairwise `senderOTCombiner` calls on
   `(0, 1)`, `(1, 2)`, and `(2, 0)` yields `robust23OTBatchProtocol`, proved
   `PerfectSemiHonestPrivate` for `batchOTFunctionality k R` via
   `PerfectSemiHonestPrivate.compose` whenever at most 1 of the 3 candidates is non-`.ideal` (even
   `.bothLeaky`). Conversely, `rcOfSC_leaks_to_corrupt_sender` and
   `scOfRC_leaks_to_corrupt_receiver` prove that `2×2` compositions over only 2 candidates break
   privacy when the faulty candidate leaks in the opposite direction.

## References

* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.3.2 (Eq. 7.20, p. 640) and Section 7.5.2.1 (Theorem 7.5.7, pp. 702–703).
* D. Harnik, J. Kilian, M. Naor, O. Reingold, and A. Rosen, "On Robust Combiners for Oblivious
  Transfer", EUROCRYPT 2005.
* R. Meier, B. Przydatek, and J. Wullschleger, "Robust Combiners for Oblivious Transfer", TCC 2007.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.MPC

open Probability

/-! ### 1. Leaky Candidate OT Specification and Unwrapping -/

/-- Leakage profile of a functionally correct candidate OT oracle. -/
inductive OTLeakage where
  /-- Ideal OT: leaks nothing to either party. -/
  | ideal
  /-- Leaks all sender message tables `q 0` to the receiver (slot `1`). -/
  | senderLeaky
  /-- Leaks all receiver choice bits `q 1` to the sender (slot `0`). -/
  | receiverLeaky
  /-- Leaks both `q 1` to slot `0` and `q 0` to slot `1`. -/
  | bothLeaky
  deriving DecidableEq, Repr

/-- Whether `mode` hides unchosen sender inputs from the receiver (`slot 1`). -/
def OTLeakage.senderPrivate : OTLeakage → Bool
  | .ideal => true
  | .receiverLeaky => true
  | .senderLeaky => false
  | .bothLeaky => false

/-- Whether `mode` hides receiver choice bits from the sender (`slot 0`). -/
def OTLeakage.receiverPrivate : OTLeakage → Bool
  | .ideal => true
  | .senderLeaky => true
  | .receiverLeaky => false
  | .bothLeaky => false

/-- Multi-oracle specification for candidate `k`-parallel 1-out-of-2 OT oracles indexed by
`op : Op`, returning optional choice-bit leakage to slot `0` and chosen outputs paired with
optional full-table leakage to slot `1`. -/
@[reducible] def leakyBatchOTSpec (Op : Type) (k : ℕ) (L : Type) : MultiOracleSpec where
  Op := Op
  arity _ := 2
  Query _ := (batchOTSpec k L).Query ()
  Answer _ :=
    Fin.cases (Option (Fin k → Bool)) (fun _ => (Fin k → L) × Option (Fin k → Bool → L))

/-- Deterministic answer of a candidate OT oracle with leakage profile `mode`. -/
def candidateOTAnswer {k : ℕ} {L : Type} (mode : OTLeakage)
    (q : (s : Fin 2) → (batchOTSpec k L).Query () s) (s : Fin 2) :
    (leakyBatchOTSpec Unit k L).Answer () s :=
  let chosen : Fin k → L := fun j => q 0 j (q 1 j)
  let leak0 : Option (Fin k → Bool) := if mode.receiverPrivate then none else some (q 1)
  let leak1 : Option (Fin k → Bool → L) := if mode.senderPrivate then none else some (q 0)
  Fin.cases leak0 (fun _ => (chosen, leak1)) s

private theorem candidateOTAnswer_0 {k : ℕ} {L : Type} (mode : OTLeakage)
    (q : (s : Fin 2) → (batchOTSpec k L).Query () s) :
    candidateOTAnswer mode q 0 = if mode.receiverPrivate then none else some (q 1) := rfl

private theorem candidateOTAnswer_1 {k : ℕ} {L : Type} (mode : OTLeakage)
    (q : (s : Fin 2) → (batchOTSpec k L).Query () s) :
    candidateOTAnswer mode q 1 =
      (fun j => q 0 j (q 1 j), if mode.senderPrivate then none else some (q 0)) := rfl

/-- Memoryless candidate OT world with per-oracle leakage `mode : Op → OTLeakage`. -/
def otBehaviorWorld {Op : Type} (k : ℕ) (L : Type) (mode : Op → OTLeakage) :
    MultiOracleWorld (leakyBatchOTSpec Op k L) :=
  fun op q => pure (candidateOTAnswer (mode op) q)

/-- Single-round oracle schedule calling `op : Op` on parties `0` and `1`. -/
@[reducible] def singleOTSchedule (Op : Type) (op : Op) (k : ℕ) (L : Type) :
    Schedule 2 (leakyBatchOTSpec Op k L) :=
  [Round.oracle op (Function.Embedding.refl (Fin 2))]

/-- Shared query adapter forwarding party `s`'s state across `Function.Embedding.refl (Fin 2)`. -/
def singleOTQuery (k : ℕ) (L : Type) (s : Fin 2)
    (st : (batchOTSpec k L).Query () ((Function.Embedding.refl (Fin 2)) s) × Unit) :
    (batchOTSpec k L).Query () s :=
  let hrefl : (Function.Embedding.refl (Fin 2)) s = s := rfl
  hrefl ▸ st.fst

/-- Identity single-call wrapper passing queries straight through to candidate `op : Op`. -/
def singleLeakyOTProtocol (Op : Type) (op : Op) (k : ℕ) (L : Type) :
    Protocol 2 (leakyBatchOTSpec Op k L) (singleOTSchedule Op op k L)
      ((batchOTSpec k L).Query ()) (fun _ => Unit) ((leakyBatchOTSpec Unit k L).Answer ()) where
  sampleCoins _ := pure ()
  steps :=
    .oracle (singleOTQuery k L) <|
      .done fun i st =>
        let (_, ans) := st
        match i with
        | ⟨0, _⟩ => ans 0 rfl
        | ⟨1, _⟩ => ans 1 rfl

/-- Coalition simulator for `singleLeakyOTProtocol`. -/
def singleLeakyOTSim (Op : Type) (op : Op) (k : ℕ) (L : Type) (I : Finset (Fin 2)) :
    CoalitionSimulator (singleOTSchedule Op op k L)
      ((batchOTSpec k L).Query ()) (fun _ => Unit) ((leakyBatchOTSpec Unit k L).Answer ()) I :=
  fun xI yI =>
    pure fun i =>
      let recv : (Round.oracle (m := 2) (spec := leakyBatchOTSpec Op k L) op
          (Function.Embedding.refl (Fin 2))).Received i.val :=
        fun s hs => by
          rcases i with ⟨⟨i0, hilt⟩, hi⟩
          have hs' : s = ⟨i0, hilt⟩ := hs
          subst hs'
          exact yI ⟨⟨i0, hilt⟩, hi⟩
      ⟨xI i, (), (recv, ())⟩

private theorem evalWith_singleLeakyOTProtocol (Op : Type) (op : Op) (k : ℕ) (L : Type)
    (mode : Op → OTLeakage) (x : (s : Fin 2) → (batchOTSpec k L).Query () s) :
    (singleLeakyOTProtocol Op op k L).evalWith (otBehaviorWorld k L mode) x =
      PMF.pure
        (fun i : Fin 2 =>
          let recv : (Round.oracle (m := 2) (spec := leakyBatchOTSpec Op k L) op
              (Function.Embedding.refl (Fin 2))).Received i :=
            fun s hs => by
              have hs' : s = i := hs
              subst hs'
              exact candidateOTAnswer (mode op) x s
          ⟨x i, (), (recv, ())⟩,
         candidateOTAnswer (mode op) x) := by
  rw [Protocol.evalWith_eq]
  simp only [singleLeakyOTProtocol, singleOTSchedule, singleOTQuery, otBehaviorWorld,
    ProbComp.eval_pi_pure, PMF.pure_bind, Steps.evalWith_oracle, Steps.evalWith_done,
    ProbComp.eval_pure, PMF.pure_map]
  refine congrArg PMF.pure ?_
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · refine PartyView.ext rfl rfl (Prod.ext ?_ rfl)
    refine Round.received_oracle_ext fun s hs => ?_
    have hs' : s = i := hs
    subst hs'
    rfl
  · fin_cases i <;> rfl

/-- `singleLeakyOTProtocol Op op k L` trivially realizes `otBehaviorWorld k L mode op`. -/
theorem perfectSemiHonestPrivate_singleLeakyOT (Op : Type) (op : Op) (k : ℕ) (L : Type)
    (mode : Op → OTLeakage) :
    PerfectSemiHonestPrivate (singleLeakyOTProtocol Op op k L) (otBehaviorWorld k L mode)
      (fun q => otBehaviorWorld k L mode op q) (singleLeakyOTSim Op op k L) := by
  refine perfectSemiHonestPrivate_of_deterministic _ _ _ _ ?_ ?_
  · intro I x
    simp only [singleLeakyOTSim, evalWith_singleLeakyOTProtocol, ProbComp.eval_pure, PMF.pure_map]
    refine congrArg PMF.pure ?_
    funext ⟨⟨i0, hilt⟩, hi⟩
    refine PartyView.ext rfl rfl (Prod.ext ?_ rfl)
    refine Round.received_oracle_ext fun s hs => ?_
    have hs' : s = ⟨i0, hilt⟩ := hs
    subst hs'
    rfl
  · intro x r hr
    rw [evalWith_singleLeakyOTProtocol] at hr
    simp only [PMF.mem_support_iff, PMF.pure_apply, ne_eq, ite_eq_right_iff, one_ne_zero,
      imp_false, not_not] at hr
    exact congrArg Prod.snd hr

/-- Single-round protocol unwrapping an ideal `leakyBatchOTSpec` oracle into `batchOTFunctionality`
by discarding the auxiliary leakage slots. -/
def unleakOTProtocol (Op : Type) (op : Op) (k : ℕ) (L : Type) :
    Protocol 2 (leakyBatchOTSpec Op k L) (singleOTSchedule Op op k L)
      ((batchOTSpec k L).Query ()) (fun _ => Unit) ((batchOTSpec k L).Answer ()) where
  sampleCoins _ := pure ()
  steps :=
    .oracle (singleOTQuery k L) <|
      .done fun i st =>
        let (_, ans) := st
        match i with
        | ⟨0, _⟩ => ()
        | ⟨1, _⟩ => (ans 1 rfl).fst

/-- Coalition simulator for `unleakOTProtocol` when the underlying oracle does not leak to the
corrupted party. -/
def unleakOTSim (Op : Type) (op : Op) (k : ℕ) (L : Type) (I : Finset (Fin 2)) :
    CoalitionSimulator (singleOTSchedule Op op k L)
      ((batchOTSpec k L).Query ()) (fun _ => Unit) ((batchOTSpec k L).Answer ()) I :=
  fun xI yI =>
    pure fun i =>
      match i with
      | ⟨⟨0, _⟩, h0⟩ =>
        ⟨xI ⟨0, h0⟩, (),
          (fun s hs => by
            have hs' : s = 0 := hs
            subst hs'
            exact none, ())⟩
      | ⟨⟨1, _⟩, h1⟩ =>
        ⟨xI ⟨1, h1⟩, (),
          (fun s hs => by
            have hs' : s = 1 := hs
            subst hs'
            exact (yI ⟨1, h1⟩, none), ())⟩

private theorem evalWith_unleakOTProtocol (Op : Type) (op : Op) (k : ℕ) (L : Type)
    (mode : Op → OTLeakage) (x : (s : Fin 2) → (batchOTSpec k L).Query () s) :
    (unleakOTProtocol Op op k L).evalWith (otBehaviorWorld k L mode) x =
      PMF.pure
        (fun i : Fin 2 =>
          let recv : (Round.oracle (m := 2) (spec := leakyBatchOTSpec Op k L) op
              (Function.Embedding.refl (Fin 2))).Received i :=
            fun s hs => by
              have hs' : s = i := hs
              subst hs'
              exact candidateOTAnswer (mode op) x s
          ⟨x i, (), (recv, ())⟩,
         batchOTAnswer x) := by
  rw [Protocol.evalWith_eq]
  simp only [unleakOTProtocol, singleOTSchedule, singleOTQuery, otBehaviorWorld,
    ProbComp.eval_pi_pure, PMF.pure_bind, Steps.evalWith_oracle, Steps.evalWith_done,
    ProbComp.eval_pure, PMF.pure_map]
  refine congrArg PMF.pure ?_
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · refine PartyView.ext rfl rfl (Prod.ext ?_ rfl)
    refine Round.received_oracle_ext fun s hs => ?_
    have hs' : s = i := hs
    subst hs'
    rfl
  · fin_cases i <;> rfl

/-- When `mode op = .ideal`, `unleakOTProtocol` is fully `PerfectSemiHonestPrivate` for
`batchOTFunctionality k L`. -/
theorem perfectSemiHonestPrivate_unleakOT (Op : Type) (op : Op) (k : ℕ) (L : Type)
    (mode : Op → OTLeakage) (hideal : mode op = .ideal) :
    PerfectSemiHonestPrivate (unleakOTProtocol Op op k L) (otBehaviorWorld k L mode)
      (batchOTFunctionality k L) (unleakOTSim Op op k L) := by
  intro I x
  simp only [idealJoint, batchOTFunctionality, Functionality.ofDeterministic, unleakOTSim,
    pure_bind, ProbComp.eval_pure, Protocol.realJoint, evalWith_unleakOTProtocol, PMF.pure_map]
  refine congrArg PMF.pure (Prod.ext (funext fun ⟨i, hi⟩ => ?_) rfl)
  fin_cases i
  · refine PartyView.ext rfl rfl (Prod.ext ?_ rfl)
    refine Round.received_oracle_ext fun s hs => ?_
    have hs' : s = 0 := hs
    subst hs'
    simp only [candidateOTAnswer, hideal]
    rfl
  · refine PartyView.ext rfl rfl (Prod.ext ?_ rfl)
    refine Round.received_oracle_ext fun s hs => ?_
    have hs' : s = 1 := hs
    subst hs'
    simp only [candidateOTAnswer, hideal]
    rfl

/-- For coalition `{1}` (corrupted receiver), `unleakOTProtocol` simulates `batchOTFunctionality`
whenever `(mode op).senderPrivate = true` (even if `mode op = .receiverLeaky`). -/
theorem unleakOT_idealJoint_receiver {Op : Type} {op : Op} {k : ℕ} {L : Type}
    {mode : Op → OTLeakage} (hsp : (mode op).senderPrivate = true)
    (x : (s : Fin 2) → (batchOTSpec k L).Query () s) :
    ProbComp.eval (idealJoint (batchOTFunctionality k L) {1} (unleakOTSim Op op k L {1}) x) =
      (unleakOTProtocol Op op k L).realJoint (otBehaviorWorld k L mode) {1} x := by
  simp only [idealJoint, batchOTFunctionality, Functionality.ofDeterministic, unleakOTSim,
    pure_bind, ProbComp.eval_pure, Protocol.realJoint, evalWith_unleakOTProtocol, PMF.pure_map]
  refine congrArg PMF.pure (Prod.ext (funext fun ⟨i, hi⟩ => ?_) rfl)
  fin_cases i
  · exact absurd hi (by decide)
  · refine PartyView.ext rfl rfl (Prod.ext ?_ rfl)
    refine Round.received_oracle_ext fun s hs => ?_
    have hs' : s = 1 := hs
    subst hs'
    simp only [candidateOTAnswer, hsp, ↓reduceIte]
    rfl

/-- For coalition `{0}` (corrupted sender), `unleakOTProtocol` simulates `batchOTFunctionality`
whenever `(mode op).receiverPrivate = true` (even if `mode op = .senderLeaky`). -/
theorem unleakOT_idealJoint_sender {Op : Type} {op : Op} {k : ℕ} {L : Type}
    {mode : Op → OTLeakage} (hrp : (mode op).receiverPrivate = true)
    (x : (s : Fin 2) → (batchOTSpec k L).Query () s) :
    ProbComp.eval (idealJoint (batchOTFunctionality k L) {0} (unleakOTSim Op op k L {0}) x) =
      (unleakOTProtocol Op op k L).realJoint (otBehaviorWorld k L mode) {0} x := by
  simp only [idealJoint, batchOTFunctionality, Functionality.ofDeterministic, unleakOTSim,
    pure_bind, ProbComp.eval_pure, Protocol.realJoint, evalWith_unleakOTProtocol, PMF.pure_map]
  refine congrArg PMF.pure (Prod.ext (funext fun ⟨i, hi⟩ => ?_) rfl)
  fin_cases i
  · refine PartyView.ext rfl rfl (Prod.ext ?_ rfl)
    refine Round.received_oracle_ext fun s hs => ?_
    have hs' : s = 0 := hs
    subst hs'
    simp only [candidateOTAnswer, hrp, ↓reduceIte]
    rfl
  · exact absurd hi (by decide)

/-! ### 2. (1, 2)-Sender-Privacy OT Combiner -/

/-- Effective leakage of `senderOTCombiner` on two candidate leakage profiles `a, b` when at
least one is sender-private: sender-privacy is always preserved, while receiver-privacy holds iff
both `a` and `b` are receiver-private. -/
def scLeakage (a b : OTLeakage) : OTLeakage :=
  if a.receiverPrivate && b.receiverPrivate then .ideal else .receiverLeaky

theorem scLeakage_senderPrivate (a b : OTLeakage) : (scLeakage a b).senderPrivate = true := by
  unfold scLeakage
  cases a.receiverPrivate <;> cases b.receiverPrivate <;> rfl

theorem scLeakage_eq_ideal_iff (a b : OTLeakage) :
    scLeakage a b = .ideal ↔ a.receiverPrivate = true ∧ b.receiverPrivate = true := by
  unfold scLeakage
  cases ha : a.receiverPrivate <;> cases hb : b.receiverPrivate <;> simp

/-- Synchronous schedule of `senderOTCombiner`: call `op₀` then call `op₁`. -/
@[reducible] def senderOTSchedule (Op : Type) (op₀ op₁ : Op) (k : ℕ) (L : Type) :
    Schedule 2 (leakyBatchOTSpec Op k L) :=
  [ .oracle op₀ (Function.Embedding.refl (Fin 2)),
    .oracle op₁ (Function.Embedding.refl (Fin 2)) ]

/-- Party coin type family for `senderOTCombiner`: sender `0` samples an additive split mask
`r : Fin k → Bool → R`, receiver `1` is deterministic. -/
@[reducible] def senderOTCoins (k : ℕ) (R : Type) : Fin 2 → Type
  | ⟨0, _⟩ => Fin k → Bool → R
  | ⟨1, _⟩ => Unit

/-- Round-0 query map for `senderOTCombiner`: sender queries `op₀` on its pad `r`. -/
def senderOTQuery0 (k : ℕ) (R : Type) (s : Fin 2)
    (st : (batchOTSpec k R).Query () ((Function.Embedding.refl (Fin 2)) s) ×
      senderOTCoins k R ((Function.Embedding.refl (Fin 2)) s)) :
    (batchOTSpec k R).Query () s :=
  let hrefl : (Function.Embedding.refl (Fin 2)) s = s := rfl
  match s, hrefl ▸ st with
  | ⟨0, _⟩, (_, r) => r
  | ⟨1, _⟩, (c, _) => c

/-- Round-1 query map for `senderOTCombiner`: sender queries `op₁` on `m - r`. -/
def senderOTQuery1 {Op : Type} (op₀ : Op) (k : ℕ) (R : Type) [AddCommGroup R] (s : Fin 2)
    (st : ((batchOTSpec k R).Query () ((Function.Embedding.refl (Fin 2)) s) ×
      senderOTCoins k R ((Function.Embedding.refl (Fin 2)) s)) ×
      (Round.oracle (m := 2) (spec := leakyBatchOTSpec Op k R) op₀
        (Function.Embedding.refl (Fin 2))).Received ((Function.Embedding.refl (Fin 2)) s)) :
    (batchOTSpec k R).Query () s :=
  let hrefl : (Function.Embedding.refl (Fin 2)) s = s := rfl
  match s, hrefl ▸ st with
  | ⟨0, _⟩, ((m, r), _) => fun j bit => m j bit - r j bit
  | ⟨1, _⟩, ((c, _), _) => c

/-- Output map for `senderOTCombiner`: receiver sums the two candidate OT outputs. -/
def senderOTDone {Op : Type} (op₀ op₁ : Op) (k : ℕ) (R : Type) [AddCommGroup R] :
    (i : Fin 2) →
      ((((batchOTSpec k R).Query () i × senderOTCoins k R i) ×
        (Round.oracle (m := 2) (spec := leakyBatchOTSpec Op k R) op₀
          (Function.Embedding.refl (Fin 2))).Received i) ×
        (Round.oracle (m := 2) (spec := leakyBatchOTSpec Op k R) op₁
          (Function.Embedding.refl (Fin 2))).Received i) →
      (leakyBatchOTSpec Unit k R).Answer () i
  | ⟨0, _⟩ => fun st =>
    let ((_, r0), r1) := st
    let l0 : Option (Fin k → Bool) := r0 0 rfl
    let l1 : Option (Fin k → Bool) := r1 0 rfl
    l0 <|> l1
  | ⟨1, _⟩ => fun st =>
    let ((_, r0), r1) := st
    (fun j => (r0 1 rfl).fst j + (r1 1 rfl).fst j, none)

/-- Steps of `senderOTCombiner`: split sender input `m = r + (m - r)` across `op₀` and `op₁`
while passing choice bits `c` to both, combining outputs additively and propagating any slot-0
choice-bit leakage. -/
def senderOTSteps (Op : Type) (op₀ op₁ : Op) (k : ℕ) (R : Type) [AddCommGroup R] :
    Steps (fun i => (batchOTSpec k R).Query () i × senderOTCoins k R i)
      ((leakyBatchOTSpec Unit k R).Answer ()) (senderOTSchedule Op op₀ op₁ k R) :=
  @Steps.oracle 2 (leakyBatchOTSpec Op k R)
    (fun i => (batchOTSpec k R).Query () i × senderOTCoins k R i)
    ((leakyBatchOTSpec Unit k R).Answer ()) op₀ (Function.Embedding.refl (Fin 2))
    [Round.oracle op₁ (Function.Embedding.refl (Fin 2))] (senderOTQuery0 k R)
    (@Steps.oracle 2 (leakyBatchOTSpec Op k R) _ ((leakyBatchOTSpec Unit k R).Answer ())
      op₁ (Function.Embedding.refl (Fin 2)) [] (senderOTQuery1 op₀ k R)
      (Steps.done (senderOTDone op₀ op₁ k R)))

/-- (1, 2)-Sender-privacy OT combiner over `leakyBatchOTSpec Op k R`. -/
noncomputable def senderOTCombiner (Op : Type) (op₀ op₁ : Op) (k : ℕ) (R : Type)
    [AddCommGroup R] [Fintype R] :
    Protocol 2 (leakyBatchOTSpec Op k R) (senderOTSchedule Op op₀ op₁ k R)
      ((batchOTSpec k R).Query ()) (senderOTCoins k R)
      ((leakyBatchOTSpec Unit k R).Answer ()) where
  sampleCoins
    | ⟨0, _⟩ => ProbComp.uniform (Fin k → Bool → R)
    | ⟨1, _⟩ => pure ()
  steps := senderOTSteps Op op₀ op₁ k R

/-- Explicit party-`0` view in `senderOTCombiner`. -/
def senderOTView0 {Op : Type} {op₀ op₁ : Op} {k : ℕ} {R : Type} [AddCommGroup R]
    (m : (batchOTSpec k R).Query () 0) (r : Fin k → Bool → R)
    (l₀ l₁ : Option (Fin k → Bool)) :
    PartyView ((batchOTSpec k R).Query ()) (senderOTCoins k R)
      (senderOTSchedule Op op₀ op₁ k R) 0 where
  input := m
  coins := r
  received :=
    (Round.deliverOracle (spec := leakyBatchOTSpec Op k R) (op := op₀)
      (Function.Embedding.refl (Fin 2)) (Fin.cases l₀ (fun _ => (fun _ => 0, none))) 0,
     (Round.deliverOracle (spec := leakyBatchOTSpec Op k R) (op := op₁)
      (Function.Embedding.refl (Fin 2)) (Fin.cases l₁ (fun _ => (fun _ => 0, none))) 0,
      ()))

/-- Explicit party-`1` view in `senderOTCombiner`. -/
def senderOTView1 {Op : Type} {op₀ op₁ : Op} {k : ℕ} {R : Type}
    (c : (batchOTSpec k R).Query () 1) (z₀ z₁ : Fin k → R)
    (ml₀ ml₁ : Option (Fin k → Bool → R)) :
    PartyView ((batchOTSpec k R).Query ()) (senderOTCoins k R)
      (senderOTSchedule Op op₀ op₁ k R) 1 where
  input := c
  coins := ()
  received :=
    (Round.deliverOracle (spec := leakyBatchOTSpec Op k R) (op := op₀)
      (Function.Embedding.refl (Fin 2)) (Fin.cases none (fun _ => (z₀, ml₀))) 1,
     (Round.deliverOracle (spec := leakyBatchOTSpec Op k R) (op := op₁)
      (Function.Embedding.refl (Fin 2)) (Fin.cases none (fun _ => (z₁, ml₁))) 1,
      ()))

private theorem senderOTView0_eq {Op : Type} {op₀ op₁ : Op} {k : ℕ} {R : Type} [AddCommGroup R]
    (m : (batchOTSpec k R).Query () 0) (r : Fin k → Bool → R) (mode₀ mode₁ : OTLeakage)
    (q₀ : (s : Fin 2) → (batchOTSpec k R).Query () s)
    (q₁ : (s : Fin 2) → (batchOTSpec k R).Query () s)
    (l₀ l₁ : Option (Fin k → Bool))
    (hl₀ : (candidateOTAnswer mode₀ q₀ 0 : Option (Fin k → Bool)) = l₀)
    (hl₁ : (candidateOTAnswer mode₁ q₁ 0 : Option (Fin k → Bool)) = l₁) :
    PartyView.mk (sc := senderOTSchedule Op op₀ op₁ k R) m r
        (Round.deliverOracle (spec := leakyBatchOTSpec Op k R) (op := op₀)
          (Function.Embedding.refl (Fin 2)) (candidateOTAnswer mode₀ q₀) 0,
         (Round.deliverOracle (spec := leakyBatchOTSpec Op k R) (op := op₁)
          (Function.Embedding.refl (Fin 2)) (candidateOTAnswer mode₁ q₁) 0, ())) =
      senderOTView0 m r l₀ l₁ := by
  refine PartyView.ext rfl rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
  · exact Round.received_oracle_ext fun s hs => by
      fin_cases s
      · exact hl₀
      · have hcontra : (1 : ℕ) = 0 := congrArg Fin.val hs
        omega
  · exact Round.received_oracle_ext fun s hs => by
      fin_cases s
      · exact hl₁
      · have hcontra : (1 : ℕ) = 0 := congrArg Fin.val hs
        omega

private theorem senderOTView1_eq {Op : Type} {op₀ op₁ : Op} {k : ℕ} {R : Type}
    (c : (batchOTSpec k R).Query () 1) (mode₀ mode₁ : OTLeakage)
    (q₀ : (s : Fin 2) → (batchOTSpec k R).Query () s)
    (q₁ : (s : Fin 2) → (batchOTSpec k R).Query () s)
    (z₀ z₁ : Fin k → R) (ml₀ ml₁ : Option (Fin k → Bool → R))
    (hz₀ : (candidateOTAnswer mode₀ q₀ 1 : (Fin k → R) × Option (Fin k → Bool → R)) = (z₀, ml₀))
    (hz₁ : (candidateOTAnswer mode₁ q₁ 1 : (Fin k → R) × Option (Fin k → Bool → R)) =
      (z₁, ml₁)) :
    PartyView.mk (sc := senderOTSchedule Op op₀ op₁ k R) c ()
        (Round.deliverOracle (spec := leakyBatchOTSpec Op k R) (op := op₀)
          (Function.Embedding.refl (Fin 2)) (candidateOTAnswer mode₀ q₀) 1,
         (Round.deliverOracle (spec := leakyBatchOTSpec Op k R) (op := op₁)
          (Function.Embedding.refl (Fin 2)) (candidateOTAnswer mode₁ q₁) 1, ())) =
      senderOTView1 c z₀ z₁ ml₀ ml₁ := by
  refine PartyView.ext rfl rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
  · exact Round.received_oracle_ext fun s hs => by
      fin_cases s
      · have hcontra : (0 : ℕ) = 1 := congrArg Fin.val hs
        omega
      · exact hz₀
  · exact Round.received_oracle_ext fun s hs => by
      fin_cases s
      · have hcontra : (0 : ℕ) = 1 := congrArg Fin.val hs
        omega
      · exact hz₁

private theorem eval_pi_senderOTCoins (Op : Type) (op₀ op₁ : Op) (k : ℕ) (R : Type)
    [AddCommGroup R] [Fintype R] :
    ProbComp.eval (OracleComp.pi (senderOTCombiner Op op₀ op₁ k R).sampleCoins) =
      (PMF.uniformOfFintype (Fin k → Bool → R)).map (fun r (i : Fin 2) =>
        match i with | ⟨0, _⟩ => r | ⟨1, _⟩ => ()) := by
  rw [OracleComp.pi_succ]
  have h1 : ProbComp.eval (OracleComp.pi (fun j : Fin 1 =>
      (senderOTCombiner Op op₀ op₁ k R).sampleCoins j.succ)) =
      PMF.pure (fun j : Fin 1 => match j with | ⟨0, _⟩ => ()) := by
    rw [OracleComp.pi_succ]
    simp only [pmf_norm]
    have h0fin : (fun j : Fin 0 =>
        (senderOTCombiner Op op₀ op₁ k R).sampleCoins j.succ.succ) =
        fun j => pure (Fin.elim0 j) := funext fun j => Fin.elim0 j
    rw [h0fin, ProbComp.eval_pi_pure]
    have h0eval : (senderOTCombiner Op op₀ op₁ k R).sampleCoins (Fin.succ 0) = pure () := rfl
    rw [h0eval]
    simp only [ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map]
    refine congrArg PMF.pure (funext fun i => ?_)
    fin_cases i
    rfl
  have h0eq : (senderOTCombiner Op op₀ op₁ k R).sampleCoins 0 =
      ProbComp.uniform (Fin k → Bool → R) := rfl
  simp only [pmf_norm]
  rw [h0eq, h1]
  simp only [pmf_norm, ProbComp.eval_uniform]
  refine PMF.map_congr_on_support _ _ _ fun r _ => ?_
  funext i
  fin_cases i <;> rfl

private theorem evalWith_senderOTCombiner (Op : Type) (op₀ op₁ : Op) (k : ℕ) (R : Type)
    [AddCommGroup R] [Fintype R] (mode : Op → OTLeakage)
    (x : (s : Fin 2) → (batchOTSpec k R).Query () s) :
    (senderOTCombiner Op op₀ op₁ k R).evalWith (otBehaviorWorld k R mode) x =
      (PMF.uniformOfFintype (Fin k → Bool → R)).map fun r =>
        let m : Fin k → Bool → R := x 0
        let c : Fin k → Bool := x 1
        let m₀ : Fin k → Bool → R := r
        let m₁ : Fin k → Bool → R := fun j bit => m j bit - r j bit
        let l₀ : Option (Fin k → Bool) := if (mode op₀).receiverPrivate then none else some c
        let l₁ : Option (Fin k → Bool) := if (mode op₁).receiverPrivate then none else some c
        let ml₀ : Option (Fin k → Bool → R) :=
          if (mode op₀).senderPrivate then none else some m₀
        let ml₁ : Option (Fin k → Bool → R) :=
          if (mode op₁).senderPrivate then none else some m₁
        let z₀ : Fin k → R := fun j => m₀ j (c j)
        let z₁ : Fin k → R := fun j => m₁ j (c j)
        let views : (i : Fin 2) → PartyView ((batchOTSpec k R).Query ())
            (senderOTCoins k R) (senderOTSchedule Op op₀ op₁ k R) i :=
          fun i => match i with
          | ⟨0, _⟩ => senderOTView0 (x 0) r l₀ l₁
          | ⟨1, _⟩ => senderOTView1 (x 1) z₀ z₁ ml₀ ml₁
        (views, candidateOTAnswer (scLeakage (mode op₀) (mode op₁)) x) := by
  rw [Protocol.evalWith_eq, eval_pi_senderOTCoins, PMF.bind_map]
  simp only [senderOTCombiner, senderOTSteps, senderOTQuery0, senderOTQuery1,
    otBehaviorWorld, Steps.evalWith_oracle, Steps.evalWith_done, pmf_norm, ProbComp.eval_pure,
    PMF.pure_map]
  refine PMF.map_congr_on_support _ _ _ fun r _ => ?_
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases i
    · exact senderOTView0_eq (x 0) r (mode op₀) (mode op₁) _ _ _ _ rfl rfl
    · exact senderOTView1_eq (x 1) (mode op₀) (mode op₁) _ _ _ _ _ _ rfl rfl
  · fin_cases i
    · dsimp only [Function.Embedding.refl]
      simp only [Protocol.outputOfView, Steps.outputAt, senderOTDone, Round.deliverOracle]
      cases h0 : (mode op₀).receiverPrivate <;> cases h1 : (mode op₁).receiverPrivate <;>
        simp only [candidateOTAnswer_0, scLeakage, h0, h1, Bool.false_and, Bool.true_and,
          Bool.false_eq_true, ↓reduceIte] <;> rfl
    · dsimp only [Function.Embedding.refl]
      simp only [Protocol.outputOfView, Steps.outputAt, senderOTDone, Round.deliverOracle,
        Fin.mk_one, candidateOTAnswer_1, scLeakage_senderPrivate]
      refine Prod.ext (funext fun j => ?_) rfl
      change r j (x 1 j) + (x 0 j (x 1 j) - r j (x 1 j)) = x 0 j (x 1 j)
      abel

/-- Coalition simulator for `senderOTCombiner` parameterized by candidate leakages `mode₀, mode₁`.
When simulating `{1}`, branches on which candidate is sender-private (`mode₀` or `mode₁`). -/
noncomputable def senderOTCombinerSim (Op : Type) (op₀ op₁ : Op) (k : ℕ) (R : Type)
    [AddCommGroup R] [Fintype R] (mode₀ mode₁ : OTLeakage) (I : Finset (Fin 2)) :
    CoalitionSimulator (senderOTSchedule Op op₀ op₁ k R) ((batchOTSpec k R).Query ())
      (senderOTCoins k R) ((leakyBatchOTSpec Unit k R).Answer ()) I :=
  fun xI yI =>
    if h0 : (0 : Fin 2) ∈ I then
      if h1 : (1 : Fin 2) ∈ I then do
        let r ← ProbComp.uniform (Fin k → Bool → R)
        let m : Fin k → Bool → R := xI ⟨0, h0⟩
        let c : Fin k → Bool := xI ⟨1, h1⟩
        let l₀ : Option (Fin k → Bool) := if mode₀.receiverPrivate then none else some c
        let l₁ : Option (Fin k → Bool) := if mode₁.receiverPrivate then none else some c
        let ml₀ : Option (Fin k → Bool → R) := if mode₀.senderPrivate then none else some r
        let ml₁ : Option (Fin k → Bool → R) :=
          if mode₁.senderPrivate then none else some (fun j bit => m j bit - r j bit)
        return fun i =>
          match i with
          | ⟨⟨0, _⟩, _⟩ => senderOTView0 (xI ⟨0, h0⟩) r l₀ l₁
          | ⟨⟨1, _⟩, _⟩ =>
            senderOTView1 (xI ⟨1, h1⟩) (fun j => r j (c j))
              (fun j => m j (c j) - r j (c j)) ml₀ ml₁
      else do
        let r ← ProbComp.uniform (Fin k → Bool → R)
        let m := xI ⟨0, h0⟩
        let y₀ : Option (Fin k → Bool) := yI ⟨0, h0⟩
        let l₀ : Option (Fin k → Bool) := if mode₀.receiverPrivate then none else y₀
        let l₁ : Option (Fin k → Bool) := if mode₁.receiverPrivate then none else y₀
        return fun i =>
          match i with
          | ⟨⟨0, _⟩, _⟩ => senderOTView0 m r l₀ l₁
          | ⟨⟨1, _⟩, hi1⟩ => absurd hi1 h1
    else
      if h1 : (1 : Fin 2) ∈ I then
        if mode₀.senderPrivate then do
          let s ← ProbComp.uniform (Fin k → Bool → R)
          let c : Fin k → Bool := xI ⟨1, h1⟩
          let z : Fin k → R := (yI ⟨1, h1⟩).fst
          let ml₁ : Option (Fin k → Bool → R) := if mode₁.senderPrivate then none else some s
          return fun i =>
            match i with
            | ⟨⟨0, _⟩, hi0⟩ => absurd hi0 h0
            | ⟨⟨1, _⟩, _⟩ =>
              senderOTView1 (xI ⟨1, h1⟩) (fun j => z j - s j (c j)) (fun j => s j (c j)) none ml₁
        else do
          let r ← ProbComp.uniform (Fin k → Bool → R)
          let c : Fin k → Bool := xI ⟨1, h1⟩
          let z : Fin k → R := (yI ⟨1, h1⟩).fst
          return fun i =>
            match i with
            | ⟨⟨0, _⟩, hi0⟩ => absurd hi0 h0
            | ⟨⟨1, _⟩, _⟩ =>
              senderOTView1 (xI ⟨1, h1⟩) (fun j => r j (c j)) (fun j => z j - r j (c j))
                (some r) none
      else
        pure fun i =>
          match i with
          | ⟨⟨0, _⟩, hi0⟩ => absurd hi0 h0
          | ⟨⟨1, _⟩, hi1⟩ => absurd hi1 h1

/-- Full 4-coalition perfect semi-honest privacy of `senderOTCombiner` realizing
`otBehaviorWorld (fun _ => scLeakage (mode op₀) (mode op₁)) ()` whenever at least one candidate is
sender-private. -/
theorem perfectSemiHonestPrivate_senderOTCombiner (Op : Type) (op₀ op₁ : Op) (k : ℕ) (R : Type)
    [AddCommGroup R] [Fintype R] (mode : Op → OTLeakage)
    (hsp : (mode op₀).senderPrivate = true ∨ (mode op₁).senderPrivate = true) :
    PerfectSemiHonestPrivate (senderOTCombiner Op op₀ op₁ k R) (otBehaviorWorld k R mode)
      (fun x => otBehaviorWorld k R (fun _ => scLeakage (mode op₀) (mode op₁)) () x)
      (senderOTCombinerSim Op op₀ op₁ k R (mode op₀) (mode op₁)) := by
  refine perfectSemiHonestPrivate_of_deterministic _ _ _ _ ?_ ?_
  · intro I x
    by_cases h0 : (0 : Fin 2) ∈ I <;> by_cases h1 : (1 : Fin 2) ∈ I
    · -- Coalition `{0, 1}`
      rw [evalWith_senderOTCombiner, PMF.map_comp]
      simp only [senderOTCombinerSim, h0, ↓reduceDIte, h1, pmf_norm, bind_pure_comp,
        ProbComp.eval_uniform]
      refine PMF.map_congr_on_support _ _ _ fun r _ => ?_
      funext ⟨i, hi⟩
      fin_cases i <;> rfl
    · -- Coalition `{0}`
      rw [evalWith_senderOTCombiner, PMF.map_comp]
      simp only [senderOTCombinerSim, h0, ↓reduceDIte, h1, pmf_norm, ProbComp.eval_uniform,
        bind_pure_comp]
      refine PMF.map_congr_on_support _ _ _ fun r _ => ?_
      funext ⟨i, hi⟩
      fin_cases i
      · cases hr0 : (mode op₀).receiverPrivate <;> cases hr1 : (mode op₁).receiverPrivate <;>
          simp only [Finset.restrict, candidateOTAnswer_0, scLeakage, hr0, hr1,
            Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte] <;> rfl
      · exact absurd hi h1
    · -- Coalition `{1}`
      rw [evalWith_senderOTCombiner, PMF.map_comp]
      by_cases hsp0 : (mode op₀).senderPrivate = true
      · let e : (Fin k → Bool → R) ≃ (Fin k → Bool → R) :=
          { toFun := fun r j bit => x 0 j bit - r j bit
            invFun := fun s j bit => x 0 j bit - s j bit
            left_inv := fun r => funext fun j => funext fun bit => sub_sub_cancel _ _
            right_inv := fun s => funext fun j => funext fun bit => sub_sub_cancel _ _ }
        simp only [senderOTCombinerSim, h0, ↓reduceDIte, h1, hsp0, ↓reduceIte, pmf_norm,
          ProbComp.eval_uniform, bind_pure_comp]
        conv_lhs => rw [← PMF.uniformOfFintype_map_equiv e, PMF.map_comp]
        refine PMF.map_congr_on_support _ _ _ fun r _ => ?_
        funext ⟨i, hi⟩
        fin_cases i
        · exact absurd hi h0
        · have hz1 : (fun j => x 0 j (x 1 j) - (x 0 j (x 1 j) - r j (x 1 j))) =
              fun j => r j (x 1 j) := funext fun j => sub_sub_cancel _ _
          dsimp only [e, Equiv.coe_fn_mk, Finset.restrict, Function.comp_def]
          simp only [candidateOTAnswer_1, scLeakage_senderPrivate, ↓reduceIte]
          rw [hz1]
      · have hsp1 : (mode op₁).senderPrivate = true := hsp.resolve_left hsp0
        simp only [senderOTCombinerSim, h0, ↓reduceDIte, h1, hsp0, Bool.false_eq_true,
          ↓reduceIte, pmf_norm, ProbComp.eval_uniform, bind_pure_comp]
        refine PMF.map_congr_on_support _ _ _ fun r _ => ?_
        funext ⟨i, hi⟩
        fin_cases i
        · exact absurd hi h0
        · dsimp only [Finset.restrict]
          simp only [candidateOTAnswer_1, scLeakage_senderPrivate, hsp1, ↓reduceIte]
          rfl
    · -- Coalition `∅`
      rw [evalWith_senderOTCombiner, PMF.map_comp]
      simp only [senderOTCombinerSim, h0, ↓reduceDIte, h1, ProbComp.eval_pure]
      have hconst :
          ((fun rv : ((i : Fin 2) → PartyView ((batchOTSpec k R).Query ())
                (senderOTCoins k R) (senderOTSchedule Op op₀ op₁ k R) i) ×
                ((i : Fin 2) → (leakyBatchOTSpec Unit k R).Answer () i) => I.restrict rv.fst) ∘
              fun r =>
                (fun i => match i with
                  | ⟨0, _⟩ => senderOTView0 (x 0) r
                      (if (mode op₀).receiverPrivate then none else some (x 1))
                      (if (mode op₁).receiverPrivate then none else some (x 1))
                  | ⟨1, _⟩ => senderOTView1 (x 1) (fun j => r j (x 1 j))
                      (fun j => x 0 j (x 1 j) - r j (x 1 j))
                      (if (mode op₀).senderPrivate then none else some r)
                      (if (mode op₁).senderPrivate then none else
                        some fun j bit => x 0 j bit - r j bit),
                 candidateOTAnswer (scLeakage (mode op₀) (mode op₁)) x)) =
            Function.const (Fin k → Bool → R)
              (fun i : I => match i with
                | ⟨⟨0, _⟩, hi0⟩ => absurd hi0 h0
                | ⟨⟨1, _⟩, hi1⟩ => absurd hi1 h1) := by
        funext _ ⟨i, hi⟩
        fin_cases i
        · exact absurd hi h0
        · exact absurd hi h1
      rw [hconst, PMF.map_const]
  · intro x r hr
    rw [evalWith_senderOTCombiner] at hr
    simp only [PMF.mem_support_iff, PMF.map_apply, ne_eq] at hr
    have hex : ∃ a : Fin k → Bool → R,
        ((fun i : Fin 2 => match i with
            | ⟨0, _⟩ => senderOTView0 (x 0) a
                (if (mode op₀).receiverPrivate then none else some (x 1))
                (if (mode op₁).receiverPrivate then none else some (x 1))
            | ⟨1, _⟩ => senderOTView1 (x 1) (fun j => a j (x 1 j))
                (fun j => x 0 j (x 1 j) - a j (x 1 j))
                (if (mode op₀).senderPrivate then none else some a)
                (if (mode op₁).senderPrivate then none else
                  some fun j bit => x 0 j bit - a j bit),
           candidateOTAnswer (scLeakage (mode op₀) (mode op₁)) x)) = r := by
      by_contra hno
      apply hr
      rw [tsum_eq_zero_iff]
      intro a
      simp only [not_exists] at hno
      simp only [Ne.symm (hno a), ↓reduceIte]
    rcases hex with ⟨_, rfl⟩
    rfl

/-- Composed `(1, 2)`-sender-privacy combiner realizing `batchOTFunctionality k R`. -/
noncomputable def senderBatchOTCombiner (Op : Type) (op₀ op₁ : Op) (k : ℕ) (R : Type)
    [AddCommGroup R] [Fintype R] :=
  (unleakOTProtocol Unit () k R).compose (fun _ => senderOTCombiner Op op₀ op₁ k R)

/-- When at least one candidate is sender-private AND both are receiver-private,
`senderBatchOTCombiner` is fully `PerfectSemiHonestPrivate` for `batchOTFunctionality k R`. -/
theorem perfectSemiHonestPrivate_senderBatchOTCombiner (Op : Type) (op₀ op₁ : Op)
    (k : ℕ) (R : Type) [AddCommGroup R] [Fintype R] (mode : Op → OTLeakage)
    (hsp : (mode op₀).senderPrivate = true ∨ (mode op₁).senderPrivate = true)
    (hrp0 : (mode op₀).receiverPrivate = true) (hrp1 : (mode op₁).receiverPrivate = true) :
    PerfectSemiHonestPrivate (senderBatchOTCombiner Op op₀ op₁ k R) (otBehaviorWorld k R mode)
      (batchOTFunctionality k R)
      (composeSim (unleakOTProtocol Unit () k R) (unleakOTSim Unit () k R)
        (fun _ => senderOTCombinerSim Op op₀ op₁ k R (mode op₀) (mode op₁))) :=
  PerfectSemiHonestPrivate.compose
    (perfectSemiHonestPrivate_unleakOT Unit () k R (fun _ => scLeakage (mode op₀) (mode op₁))
      ((scLeakage_eq_ideal_iff _ _).mpr ⟨hrp0, hrp1⟩))
    (fun _ => perfectSemiHonestPrivate_senderOTCombiner Op op₀ op₁ k R mode hsp)

/-- Even if one candidate leaks to the sender (`receiverLeaky`), `senderOTCombiner` still
preserves sender privacy (`I = {1}`) against a corrupted receiver whenever at least one candidate
is sender-private. -/
theorem senderOTCombiner_receiverCorrupt_private (Op : Type) (op₀ op₁ : Op)
    (k : ℕ) (R : Type) [AddCommGroup R] [Fintype R] (mode : Op → OTLeakage)
    (hsp : (mode op₀).senderPrivate = true ∨ (mode op₁).senderPrivate = true)
    (x : (s : Fin 2) → (batchOTSpec k R).Query () s) :
    ProbComp.eval (idealJoint (fun q => otBehaviorWorld k R
        (fun _ => scLeakage (mode op₀) (mode op₁)) () q) {1}
        (senderOTCombinerSim Op op₀ op₁ k R (mode op₀) (mode op₁) {1}) x) =
      (senderOTCombiner Op op₀ op₁ k R).realJoint (otBehaviorWorld k R mode) {1} x :=
  perfectSemiHonestPrivate_senderOTCombiner Op op₀ op₁ k R mode hsp {1} x

/-! ### 3. (1, 2)-Receiver-Privacy OT Combiner -/

/-- Effective leakage of `receiverOTCombiner` on two candidate leakage profiles `a, b` when both
are sender-private: sender-privacy is always preserved, while receiver-privacy holds iff at least
one of `a` or `b` is receiver-private. -/
def rcLeakage (a b : OTLeakage) : OTLeakage :=
  if a.receiverPrivate || b.receiverPrivate then .ideal else .receiverLeaky

theorem rcLeakage_senderPrivate (a b : OTLeakage) : (rcLeakage a b).senderPrivate = true := by
  unfold rcLeakage
  cases a.receiverPrivate <;> cases b.receiverPrivate <;> rfl

theorem rcLeakage_eq_ideal_iff (a b : OTLeakage) :
    rcLeakage a b = .ideal ↔ a.receiverPrivate = true ∨ b.receiverPrivate = true := by
  unfold rcLeakage
  cases ha : a.receiverPrivate <;> cases hb : b.receiverPrivate <;> simp

/-- Synchronous schedule of `receiverOTCombiner`: call `op₀` twice, call `op₁` once, then send
the 4-entry masked payload table from sender `0` to receiver `1`. -/
@[reducible] def receiverOTSchedule (Op : Type) (op₀ op₁ : Op) (k : ℕ) (L : Type) :
    Schedule 2 (leakyBatchOTSpec Op k L) :=
  [ .oracle op₀ (Function.Embedding.refl (Fin 2)),
    .oracle op₀ (Function.Embedding.refl (Fin 2)),
    .oracle op₁ (Function.Embedding.refl (Fin 2)),
    .message 0 1 (Bool → Bool → Fin k → L) ]

/-- Party coin type family for `receiverOTCombiner`: sender `0` samples three independent random
pad tables `(r₀₀, r₀₁, t)`, receiver `1` samples one masking bit vector `b₀ : Fin k → Bool`. -/
@[reducible] def receiverOTCoins (k : ℕ) (R : Type) : Fin 2 → Type
  | ⟨0, _⟩ => (Fin k → Bool → R) × (Fin k → Bool → R) × (Fin k → Bool → R)
  | ⟨1, _⟩ => Fin k → Bool

/-- Sender's 4-entry masked table for `receiverOTCombiner`. -/
def receiverOTMaskTable {k : ℕ} {R : Type} [AddCommGroup R]
    (m r₀₀ r₀₁ t : Fin k → Bool → R) : Bool → Bool → Fin k → R :=
  fun u₀ u₁ j => m j (xor u₀ u₁) + (if u₁ then r₀₁ j u₀ else r₀₀ j u₀) + t j u₁

/-- Round-0 query map for `receiverOTCombiner`: sender queries `op₀` on pad table `r₀₀`. -/
def receiverOTQuery0 (k : ℕ) (R : Type) (s : Fin 2)
    (st : (batchOTSpec k R).Query () ((Function.Embedding.refl (Fin 2)) s) ×
      receiverOTCoins k R ((Function.Embedding.refl (Fin 2)) s)) :
    (batchOTSpec k R).Query () s :=
  let hrefl : (Function.Embedding.refl (Fin 2)) s = s := rfl
  match s, hrefl ▸ st with
  | ⟨0, _⟩, (_, (r₀₀, _, _)) => r₀₀
  | ⟨1, _⟩, (_, b₀) => b₀

/-- Round-1 query map for `receiverOTCombiner`: sender queries `op₀` on pad table `r₀₁`. -/
def receiverOTQuery1 {Op : Type} (op₀ : Op) (k : ℕ) (R : Type) (s : Fin 2)
    (st : ((batchOTSpec k R).Query () ((Function.Embedding.refl (Fin 2)) s) ×
      receiverOTCoins k R ((Function.Embedding.refl (Fin 2)) s)) ×
      (Round.oracle (m := 2) (spec := leakyBatchOTSpec Op k R) op₀
        (Function.Embedding.refl (Fin 2))).Received ((Function.Embedding.refl (Fin 2)) s)) :
    (batchOTSpec k R).Query () s :=
  let hrefl : (Function.Embedding.refl (Fin 2)) s = s := rfl
  match s, hrefl ▸ st with
  | ⟨0, _⟩, ((_, (_, r₀₁, _)), _) => r₀₁
  | ⟨1, _⟩, ((_, b₀), _) => b₀

/-- Round-2 query map for `receiverOTCombiner`: sender queries `op₁` on `t` and `b ⊕ b₀`. -/
def receiverOTQuery2 {Op : Type} (op₀ : Op) (k : ℕ) (R : Type) (s : Fin 2)
    (st : (((batchOTSpec k R).Query () ((Function.Embedding.refl (Fin 2)) s) ×
      receiverOTCoins k R ((Function.Embedding.refl (Fin 2)) s)) ×
      (Round.oracle (m := 2) (spec := leakyBatchOTSpec Op k R) op₀
        (Function.Embedding.refl (Fin 2))).Received ((Function.Embedding.refl (Fin 2)) s)) ×
      (Round.oracle (m := 2) (spec := leakyBatchOTSpec Op k R) op₀
        (Function.Embedding.refl (Fin 2))).Received ((Function.Embedding.refl (Fin 2)) s)) :
    (batchOTSpec k R).Query () s :=
  let hrefl : (Function.Embedding.refl (Fin 2)) s = s := rfl
  match s, hrefl ▸ st with
  | ⟨0, _⟩, (((_, (_, _, t)), _), _) => t
  | ⟨1, _⟩, (((c, b₀), _), _) => fun j => xor (c j) (b₀ j)

/-- Output map for `receiverOTCombiner`: receiver unmasks the selected table entry. -/
def receiverOTDone {Op : Type} (op₀ op₁ : Op) (k : ℕ) (R : Type) [AddCommGroup R] :
    (i : Fin 2) →
      (((((batchOTSpec k R).Query () i × receiverOTCoins k R i) ×
        (Round.oracle (m := 2) (spec := leakyBatchOTSpec Op k R) op₀
          (Function.Embedding.refl (Fin 2))).Received i) ×
        (Round.oracle (m := 2) (spec := leakyBatchOTSpec Op k R) op₀
          (Function.Embedding.refl (Fin 2))).Received i) ×
        (Round.oracle (m := 2) (spec := leakyBatchOTSpec Op k R) op₁
          (Function.Embedding.refl (Fin 2))).Received i) ×
        (Round.message (m := 2) (spec := leakyBatchOTSpec Op k R) 0 1
          (Bool → Bool → Fin k → R)).Received i →
      (leakyBatchOTSpec Unit k R).Answer () i
  | ⟨0, _⟩ => fun st =>
    let ((((_, rA0), rA1), rB), _) := st
    let a0 : Option (Fin k → Bool) := rA0 0 rfl
    let a1 : Option (Fin k → Bool) := rA1 0 rfl
    let l₀ : Option (Fin k → Bool) := a0 <|> a1
    let l₁ : Option (Fin k → Bool) := rB 0 rfl
    match l₀, l₁ with
    | some b₀, some b₁ => some (fun j => xor (b₀ j) (b₁ j))
    | _, _ => none
  | ⟨1, _⟩ => fun st =>
    let ((((stInit, rA0), rA1), rB), msg) := st
    let (c, b₀) := stInit
    let b₁ := fun j => xor (c j) (b₀ j)
    let z₀₀ := (rA0 1 rfl).fst
    let z₀₁ := (rA1 1 rfl).fst
    let z₁ := (rB 1 rfl).fst
    let table := msg rfl
    (fun j => table (b₀ j) (b₁ j) j - (if b₁ j then z₀₁ j else z₀₀ j) - z₁ j, none)

/-- Steps of `receiverOTCombiner`. -/
def receiverOTSteps (Op : Type) (op₀ op₁ : Op) (k : ℕ) (R : Type) [AddCommGroup R] :
    Steps (fun i => (batchOTSpec k R).Query () i × receiverOTCoins k R i)
      ((leakyBatchOTSpec Unit k R).Answer ()) (receiverOTSchedule Op op₀ op₁ k R) :=
  @Steps.oracle 2 (leakyBatchOTSpec Op k R)
    (fun i => (batchOTSpec k R).Query () i × receiverOTCoins k R i)
    ((leakyBatchOTSpec Unit k R).Answer ()) op₀ (Function.Embedding.refl (Fin 2))
    [Round.oracle op₀ (Function.Embedding.refl (Fin 2)),
      Round.oracle op₁ (Function.Embedding.refl (Fin 2)),
      Round.message 0 1 (Bool → Bool → Fin k → R)]
    (receiverOTQuery0 k R)
    (@Steps.oracle 2 (leakyBatchOTSpec Op k R) _ ((leakyBatchOTSpec Unit k R).Answer ())
      op₀ (Function.Embedding.refl (Fin 2))
      [Round.oracle op₁ (Function.Embedding.refl (Fin 2)),
        Round.message 0 1 (Bool → Bool → Fin k → R)]
      (receiverOTQuery1 op₀ k R)
      (@Steps.oracle 2 (leakyBatchOTSpec Op k R) _ ((leakyBatchOTSpec Unit k R).Answer ())
        op₁ (Function.Embedding.refl (Fin 2))
        [Round.message 0 1 (Bool → Bool → Fin k → R)]
        (receiverOTQuery2 op₀ k R)
        (@Steps.message 2 (leakyBatchOTSpec Op k R) _ ((leakyBatchOTSpec Unit k R).Answer ())
          0 1 (Bool → Bool → Fin k → R) []
          (fun st =>
            let (((stInit, _), _), _) := st
            let (m, (r₀₀, r₀₁, t)) := stInit
            receiverOTMaskTable m r₀₀ r₀₁ t)
          (Steps.done (receiverOTDone op₀ op₁ k R)))))

/-- (1, 2)-Receiver-privacy OT combiner over `leakyBatchOTSpec Op k R` for any finite additive
commutative group `R`. -/
noncomputable def receiverOTCombiner (Op : Type) (op₀ op₁ : Op) (k : ℕ) (R : Type)
    [AddCommGroup R] [Fintype R] :
    Protocol 2 (leakyBatchOTSpec Op k R) (receiverOTSchedule Op op₀ op₁ k R)
      ((batchOTSpec k R).Query ()) (receiverOTCoins k R)
      ((leakyBatchOTSpec Unit k R).Answer ()) where
  sampleCoins
    | ⟨0, _⟩ => ProbComp.uniform ((Fin k → Bool → R) × (Fin k → Bool → R) × (Fin k → Bool → R))
    | ⟨1, _⟩ => ProbComp.uniform (Fin k → Bool)
  steps := receiverOTSteps Op op₀ op₁ k R

/-- Explicit party-`0` view in `receiverOTCombiner`. -/
def receiverOTView0 {Op : Type} {op₀ op₁ : Op} {k : ℕ} {R : Type} [AddCommGroup R]
    (m : (batchOTSpec k R).Query () 0) (r₀₀ r₀₁ t : Fin k → Bool → R)
    (l₀ l'₀ l₁ : Option (Fin k → Bool)) :
    PartyView ((batchOTSpec k R).Query ()) (receiverOTCoins k R)
      (receiverOTSchedule Op op₀ op₁ k R) 0 where
  input := m
  coins := (r₀₀, r₀₁, t)
  received :=
    (Round.deliverOracle (spec := leakyBatchOTSpec Op k R) (op := op₀)
      (Function.Embedding.refl (Fin 2)) (Fin.cases l₀ (fun _ => (fun _ => 0, none))) 0,
     (Round.deliverOracle (spec := leakyBatchOTSpec Op k R) (op := op₀)
      (Function.Embedding.refl (Fin 2)) (Fin.cases l'₀ (fun _ => (fun _ => 0, none))) 0,
     (Round.deliverOracle (spec := leakyBatchOTSpec Op k R) (op := op₁)
      (Function.Embedding.refl (Fin 2)) (Fin.cases l₁ (fun _ => (fun _ => 0, none))) 0,
     (Round.deliverMessage (spec := leakyBatchOTSpec Op k R) (sender := 0) (receiver := 1)
        (fun _ _ _ => 0) 0, ()))))

/-- Explicit party-`1` view in `receiverOTCombiner`. -/
def receiverOTView1 {Op : Type} {op₀ op₁ : Op} {k : ℕ} {R : Type}
    (c : (batchOTSpec k R).Query () 1) (b₀ : Fin k → Bool) (z₀₀ z₀₁ z₁ : Fin k → R)
    (table : Bool → Bool → Fin k → R) :
    PartyView ((batchOTSpec k R).Query ()) (receiverOTCoins k R)
      (receiverOTSchedule Op op₀ op₁ k R) 1 where
  input := c
  coins := b₀
  received :=
    (Round.deliverOracle (spec := leakyBatchOTSpec Op k R) (op := op₀)
      (Function.Embedding.refl (Fin 2)) (Fin.cases none (fun _ => (z₀₀, none))) 1,
     (Round.deliverOracle (spec := leakyBatchOTSpec Op k R) (op := op₀)
      (Function.Embedding.refl (Fin 2)) (Fin.cases none (fun _ => (z₀₁, none))) 1,
     (Round.deliverOracle (spec := leakyBatchOTSpec Op k R) (op := op₁)
      (Function.Embedding.refl (Fin 2)) (Fin.cases none (fun _ => (z₁, none))) 1,
     (Round.deliverMessage (spec := leakyBatchOTSpec Op k R) (sender := 0) (receiver := 1)
        table 1, ()))))

private theorem receiverOTView0_eq {Op : Type} {op₀ op₁ : Op} {k : ℕ} {R : Type} [AddCommGroup R]
    (m : (batchOTSpec k R).Query () 0) (r₀₀ r₀₁ t : Fin k → Bool → R) (mode₀ mode₁ : OTLeakage)
    (qA0 qA1 qB : (s : Fin 2) → (batchOTSpec k R).Query () s)
    (table : Bool → Bool → Fin k → R)
    (l₀ l'₀ l₁ : Option (Fin k → Bool))
    (hl₀ : (candidateOTAnswer mode₀ qA0 0 : Option (Fin k → Bool)) = l₀)
    (hl'₀ : (candidateOTAnswer mode₀ qA1 0 : Option (Fin k → Bool)) = l'₀)
    (hl₁ : (candidateOTAnswer mode₁ qB 0 : Option (Fin k → Bool)) = l₁) :
    PartyView.mk (sc := receiverOTSchedule Op op₀ op₁ k R) m (r₀₀, r₀₁, t)
        (Round.deliverOracle (spec := leakyBatchOTSpec Op k R) (op := op₀)
          (Function.Embedding.refl (Fin 2)) (candidateOTAnswer mode₀ qA0) 0,
         (Round.deliverOracle (spec := leakyBatchOTSpec Op k R) (op := op₀)
          (Function.Embedding.refl (Fin 2)) (candidateOTAnswer mode₀ qA1) 0,
         (Round.deliverOracle (spec := leakyBatchOTSpec Op k R) (op := op₁)
          (Function.Embedding.refl (Fin 2)) (candidateOTAnswer mode₁ qB) 0,
         (Round.deliverMessage (spec := leakyBatchOTSpec Op k R) (sender := 0) (receiver := 1)
            table 0, ())))) =
      receiverOTView0 m r₀₀ r₀₁ t l₀ l'₀ l₁ := by
  refine PartyView.ext rfl rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))))
  · exact Round.received_oracle_ext fun s hs => by
      fin_cases s
      · exact hl₀
      · have hcontra : (1 : ℕ) = 0 := congrArg Fin.val hs
        omega
  · exact Round.received_oracle_ext fun s hs => by
      fin_cases s
      · exact hl'₀
      · have hcontra : (1 : ℕ) = 0 := congrArg Fin.val hs
        omega
  · exact Round.received_oracle_ext fun s hs => by
      fin_cases s
      · exact hl₁
      · have hcontra : (1 : ℕ) = 0 := congrArg Fin.val hs
        omega
  · exact Round.received_message_eq_of_ne (by decide : (0 : Fin 2) ≠ 1) _ _

private theorem receiverOTView1_eq {Op : Type} {op₀ op₁ : Op} {k : ℕ} {R : Type}
    (c : (batchOTSpec k R).Query () 1) (b₀ : Fin k → Bool) (mode₀ mode₁ : OTLeakage)
    (hsp0 : mode₀.senderPrivate = true) (hsp1 : mode₁.senderPrivate = true)
    (qA0 qA1 qB : (s : Fin 2) → (batchOTSpec k R).Query () s)
    (z₀₀ z₀₁ z₁ : Fin k → R) (table : Bool → Bool → Fin k → R)
    (hz₀₀ : (fun j => qA0 0 j (qA0 1 j)) = z₀₀)
    (hz₀₁ : (fun j => qA1 0 j (qA1 1 j)) = z₀₁)
    (hz₁ : (fun j => qB 0 j (qB 1 j)) = z₁) :
    PartyView.mk (sc := receiverOTSchedule Op op₀ op₁ k R) c b₀
        (Round.deliverOracle (spec := leakyBatchOTSpec Op k R) (op := op₀)
          (Function.Embedding.refl (Fin 2)) (candidateOTAnswer mode₀ qA0) 1,
         (Round.deliverOracle (spec := leakyBatchOTSpec Op k R) (op := op₀)
          (Function.Embedding.refl (Fin 2)) (candidateOTAnswer mode₀ qA1) 1,
         (Round.deliverOracle (spec := leakyBatchOTSpec Op k R) (op := op₁)
          (Function.Embedding.refl (Fin 2)) (candidateOTAnswer mode₁ qB) 1,
         (Round.deliverMessage (spec := leakyBatchOTSpec Op k R) (sender := 0) (receiver := 1)
            table 1, ())))) =
      receiverOTView1 c b₀ z₀₀ z₀₁ z₁ table := by
  refine PartyView.ext rfl rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl)))
  · exact Round.received_oracle_ext fun s hs => by
      fin_cases s
      · have hcontra : (0 : ℕ) = 1 := congrArg Fin.val hs
        omega
      · dsimp only [Round.deliverOracle, candidateOTAnswer, receiverOTView1]
        simp only [hsp0, hz₀₀, ↓reduceIte]
        rfl
  · exact Round.received_oracle_ext fun s hs => by
      fin_cases s
      · have hcontra : (0 : ℕ) = 1 := congrArg Fin.val hs
        omega
      · dsimp only [Round.deliverOracle, candidateOTAnswer, receiverOTView1]
        simp only [hsp0, hz₀₁, ↓reduceIte]
        rfl
  · exact Round.received_oracle_ext fun s hs => by
      fin_cases s
      · have hcontra : (0 : ℕ) = 1 := congrArg Fin.val hs
        omega
      · dsimp only [Round.deliverOracle, candidateOTAnswer, receiverOTView1]
        simp only [hsp1, hz₁, ↓reduceIte]
        rfl

private theorem eval_pi_receiverOTCoins (Op : Type) (op₀ op₁ : Op) (k : ℕ) (R : Type)
    [AddCommGroup R] [Fintype R] :
    ProbComp.eval (OracleComp.pi (receiverOTCombiner Op op₀ op₁ k R).sampleCoins) =
      (PMF.uniformOfFintype (receiverOTCoins k R 0 × receiverOTCoins k R 1)).map
        (fun p (i : Fin 2) => match i with | ⟨0, _⟩ => p.fst | ⟨1, _⟩ => p.snd) := by
  rw [OracleComp.pi_succ]
  have h1 : ProbComp.eval (OracleComp.pi (fun j : Fin 1 =>
      (receiverOTCombiner Op op₀ op₁ k R).sampleCoins j.succ)) =
      (PMF.uniformOfFintype (receiverOTCoins k R 1)).map
        (fun b (j : Fin 1) => match j with | ⟨0, _⟩ => b) := by
    rw [OracleComp.pi_succ]
    simp only [pmf_norm]
    have h0fin : (fun j : Fin 0 =>
        (receiverOTCombiner Op op₀ op₁ k R).sampleCoins j.succ.succ) =
        fun j => pure (Fin.elim0 j) := funext fun j => Fin.elim0 j
    rw [h0fin, ProbComp.eval_pi_pure]
    have h0eval : (receiverOTCombiner Op op₀ op₁ k R).sampleCoins (Fin.succ 0) =
        ProbComp.uniform (receiverOTCoins k R 1) := rfl
    have h0u : ProbComp.eval (ProbComp.uniform (receiverOTCoins k R 1)) =
        PMF.uniformOfFintype (receiverOTCoins k R 1) :=
      ProbComp.eval_uniform (receiverOTCoins k R 1)
    rw [h0eval, h0u]
    simp only [pmf_norm]
    refine PMF.map_congr_on_support _ _ _ fun b _ => ?_
    funext i
    fin_cases i
    rfl
  have h0eq : (receiverOTCombiner Op op₀ op₁ k R).sampleCoins 0 =
      ProbComp.uniform (receiverOTCoins k R 0) := rfl
  simp only [pmf_norm]
  rw [h0eq, h1]
  simp only [pmf_norm, ProbComp.eval_uniform, PMF.uniformOfFintype_bind_map]
  refine PMF.map_congr_on_support _ _ _ fun ab _ => ?_
  rcases ab with ⟨a, b⟩
  funext i
  fin_cases i <;> rfl

private theorem evalWith_receiverOTCombiner (Op : Type) (op₀ op₁ : Op) (k : ℕ) (R : Type)
    [AddCommGroup R] [Fintype R] (mode : Op → OTLeakage)
    (hsp0 : (mode op₀).senderPrivate = true) (hsp1 : (mode op₁).senderPrivate = true)
    (x : (s : Fin 2) → (batchOTSpec k R).Query () s) :
    (receiverOTCombiner Op op₀ op₁ k R).evalWith (otBehaviorWorld k R mode) x =
      (PMF.uniformOfFintype
          (((Fin k → Bool → R) × (Fin k → Bool → R) × (Fin k → Bool → R)) ×
            (Fin k → Bool))).map fun p =>
        let m : Fin k → Bool → R := x 0
        let c : Fin k → Bool := x 1
        let (r₀₀, r₀₁, t) := p.fst
        let b₀ := p.snd
        let b₁ : Fin k → Bool := fun j => xor (c j) (b₀ j)
        let l₀ : Option (Fin k → Bool) := if (mode op₀).receiverPrivate then none else some b₀
        let l₁ : Option (Fin k → Bool) := if (mode op₁).receiverPrivate then none else some b₁
        let z₀₀ : Fin k → R := fun j => r₀₀ j (b₀ j)
        let z₀₁ : Fin k → R := fun j => r₀₁ j (b₀ j)
        let z₁ : Fin k → R := fun j => t j (b₁ j)
        let table := receiverOTMaskTable m r₀₀ r₀₁ t
        let views : (i : Fin 2) → PartyView ((batchOTSpec k R).Query ())
            (receiverOTCoins k R) (receiverOTSchedule Op op₀ op₁ k R) i :=
          fun i => match i with
          | ⟨0, _⟩ => receiverOTView0 (x 0) r₀₀ r₀₁ t l₀ l₀ l₁
          | ⟨1, _⟩ => receiverOTView1 (x 1) b₀ z₀₀ z₀₁ z₁ table
        (views, candidateOTAnswer (rcLeakage (mode op₀) (mode op₁)) x) := by
  rw [Protocol.evalWith_eq, eval_pi_receiverOTCoins, PMF.bind_map]
  simp only [receiverOTCombiner, receiverOTSteps, receiverOTQuery0, receiverOTQuery1,
    receiverOTQuery2, otBehaviorWorld, Steps.evalWith_oracle,
    Steps.evalWith_message, Steps.evalWith_done, pmf_norm, ProbComp.eval_pure,
    PMF.pure_bind, PMF.pure_map]
  refine PMF.map_congr_on_support _ _ _ fun p _ => ?_
  rcases p with ⟨⟨r₀₀, r₀₁, t⟩, b₀⟩
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases i
    · exact receiverOTView0_eq (x 0) r₀₀ r₀₁ t (mode op₀) (mode op₁) _ _ _ _ _ _ _ rfl rfl rfl
    · exact receiverOTView1_eq (x 1) b₀ (mode op₀) (mode op₁) hsp0 hsp1 _ _ _ _ _ _ _ rfl rfl rfl
  · fin_cases i
    · dsimp only [Function.Embedding.refl]
      simp only [Protocol.outputOfView, Steps.outputAt, receiverOTDone, Round.deliverOracle,
        Function.Embedding.coeFn_mk, id_eq]
      by_cases hr0 : (mode op₀).receiverPrivate = true
      · simp only [candidateOTAnswer_0, rcLeakage, hr0, Bool.true_or, ↓reduceIte]
        rfl
      · by_cases hr1 : (mode op₁).receiverPrivate = true
        · simp only [candidateOTAnswer_0, rcLeakage, hr0, hr1, Bool.false_or, ↓reduceIte]
          rfl
        · simp only [candidateOTAnswer_0, rcLeakage, hr0, hr1, Bool.false_or, Bool.false_eq_true,
            ↓reduceIte]
          refine congrArg some (funext fun j => ?_)
          have hxor : xor (b₀ j) (xor (x 1 j) (b₀ j)) = x 1 j := by
            cases x 1 j <;> cases b₀ j <;> rfl
          exact hxor
    · dsimp only [Function.Embedding.refl]
      simp only [Protocol.outputOfView, Steps.outputAt, receiverOTDone, Round.deliverOracle,
        Round.deliverMessage, Function.Embedding.coeFn_mk, id_eq, Fin.mk_one, candidateOTAnswer_1,
        rcLeakage_senderPrivate]
      refine Prod.ext (funext fun j => ?_) rfl
      have hxor : xor (b₀ j) (xor (x 1 j) (b₀ j)) = x 1 j := by
        cases x 1 j <;> cases b₀ j <;> rfl
      change receiverOTMaskTable (x 0) r₀₀ r₀₁ t (b₀ j) (xor (x 1 j) (b₀ j)) j -
          (if xor (x 1 j) (b₀ j) then r₀₁ j (b₀ j) else r₀₀ j (b₀ j)) -
          t j (xor (x 1 j) (b₀ j)) =
        x 0 j (x 1 j)
      simp only [receiverOTMaskTable, hxor]
      abel

/-- Coalition simulator for `receiverOTCombiner` parameterized by candidate leakages `mode₀, mode₁`.
-/
noncomputable def receiverOTCombinerSim (Op : Type) (op₀ op₁ : Op) (k : ℕ) (R : Type)
    [AddCommGroup R] [Fintype R] (mode₀ mode₁ : OTLeakage) (I : Finset (Fin 2)) :
    CoalitionSimulator (receiverOTSchedule Op op₀ op₁ k R) ((batchOTSpec k R).Query ())
      (receiverOTCoins k R) ((leakyBatchOTSpec Unit k R).Answer ()) I :=
  fun xI yI =>
    if h0 : (0 : Fin 2) ∈ I then
      if h1 : (1 : Fin 2) ∈ I then do
        let (r₀₀, r₀₁, t) ← ProbComp.uniform
          ((Fin k → Bool → R) × (Fin k → Bool → R) × (Fin k → Bool → R))
        let b₀ ← ProbComp.uniform (Fin k → Bool)
        let m : Fin k → Bool → R := xI ⟨0, h0⟩
        let c : Fin k → Bool := xI ⟨1, h1⟩
        let b₁ : Fin k → Bool := fun j => xor (c j) (b₀ j)
        let l₀ : Option (Fin k → Bool) := if mode₀.receiverPrivate then none else some b₀
        let l₁ : Option (Fin k → Bool) := if mode₁.receiverPrivate then none else some b₁
        return fun i =>
          match i with
          | ⟨⟨0, _⟩, _⟩ => receiverOTView0 (xI ⟨0, h0⟩) r₀₀ r₀₁ t l₀ l₀ l₁
          | ⟨⟨1, _⟩, _⟩ => receiverOTView1 (xI ⟨1, h1⟩) b₀ (fun j => r₀₀ j (b₀ j))
              (fun j => r₀₁ j (b₀ j)) (fun j => t j (b₁ j)) (receiverOTMaskTable m r₀₀ r₀₁ t)
      else do
        let (r₀₀, r₀₁, t) ← ProbComp.uniform
          ((Fin k → Bool → R) × (Fin k → Bool → R) × (Fin k → Bool → R))
        let b ← ProbComp.uniform (Fin k → Bool)
        let m := xI ⟨0, h0⟩
        if mode₀.receiverPrivate then
          let l₁ : Option (Fin k → Bool) := if mode₁.receiverPrivate then none else some b
          return fun i =>
            match i with
            | ⟨⟨0, _⟩, _⟩ => receiverOTView0 m r₀₀ r₀₁ t none none l₁
            | ⟨⟨1, _⟩, hi1⟩ => absurd hi1 h1
        else if mode₁.receiverPrivate then
          return fun i =>
            match i with
            | ⟨⟨0, _⟩, _⟩ => receiverOTView0 m r₀₀ r₀₁ t (some b) (some b) none
            | ⟨⟨1, _⟩, hi1⟩ => absurd hi1 h1
        else
          let b₁ : Fin k → Bool :=
            match yI ⟨0, h0⟩ with
            | some c => fun j => xor (c j) (b j)
            | none => b
          return fun i =>
            match i with
            | ⟨⟨0, _⟩, _⟩ => receiverOTView0 m r₀₀ r₀₁ t (some b) (some b) (some b₁)
            | ⟨⟨1, _⟩, hi1⟩ => absurd hi1 h1
    else
      if h1 : (1 : Fin 2) ∈ I then do
        let (r₀₀, r₀₁, t) ← ProbComp.uniform
          ((Fin k → Bool → R) × (Fin k → Bool → R) × (Fin k → Bool → R))
        let b₀ ← ProbComp.uniform (Fin k → Bool)
        let c : Fin k → Bool := xI ⟨1, h1⟩
        let z : Fin k → R := (yI ⟨1, h1⟩).fst
        let mSim : Fin k → Bool → R := fun j bit => if bit = c j then z j else 0
        let b₁ : Fin k → Bool := fun j => xor (c j) (b₀ j)
        return fun i =>
          match i with
          | ⟨⟨0, _⟩, hi0⟩ => absurd hi0 h0
          | ⟨⟨1, _⟩, _⟩ => receiverOTView1 (xI ⟨1, h1⟩) b₀ (fun j => r₀₀ j (b₀ j))
              (fun j => r₀₁ j (b₀ j)) (fun j => t j (b₁ j)) (receiverOTMaskTable mSim r₀₀ r₀₁ t)
      else
        pure fun i =>
          match i with
          | ⟨⟨0, _⟩, hi0⟩ => absurd hi0 h0
          | ⟨⟨1, _⟩, hi1⟩ => absurd hi1 h1

/-- Full 4-coalition perfect semi-honest privacy of `receiverOTCombiner` realizing
`otBehaviorWorld (fun _ => rcLeakage (mode op₀) (mode op₁)) ()` whenever both candidates are
sender-private. -/
theorem perfectSemiHonestPrivate_receiverOTCombiner (Op : Type) (op₀ op₁ : Op) (k : ℕ) (R : Type)
    [AddCommGroup R] [Fintype R] (mode : Op → OTLeakage)
    (hsp0 : (mode op₀).senderPrivate = true) (hsp1 : (mode op₁).senderPrivate = true) :
    PerfectSemiHonestPrivate (receiverOTCombiner Op op₀ op₁ k R) (otBehaviorWorld k R mode)
      (fun x => otBehaviorWorld k R (fun _ => rcLeakage (mode op₀) (mode op₁)) () x)
      (receiverOTCombinerSim Op op₀ op₁ k R (mode op₀) (mode op₁)) := by
  refine perfectSemiHonestPrivate_of_deterministic _ _ _ _ ?_ ?_
  · intro I x
    by_cases h0 : (0 : Fin 2) ∈ I <;> by_cases h1 : (1 : Fin 2) ∈ I
    · -- Coalition `{0, 1}`
      rw [evalWith_receiverOTCombiner Op op₀ op₁ k R mode hsp0 hsp1, PMF.map_comp]
      simp only [receiverOTCombinerSim, h0, ↓reduceDIte, h1, pmf_norm, bind_pure_comp,
        ProbComp.eval_uniform, PMF.uniformOfFintype_bind_map]
      refine PMF.map_congr_on_support _ _ _ fun p _ => ?_
      rcases p with ⟨⟨r₀₀, r₀₁, t⟩, b₀⟩
      funext ⟨i, hi⟩
      fin_cases i <;> rfl
    · -- Coalition `{0}`
      rw [evalWith_receiverOTCombiner Op op₀ op₁ k R mode hsp0 hsp1, PMF.map_comp]
      by_cases hrp0 : (mode op₀).receiverPrivate = true
      · let e : (((Fin k → Bool → R) × (Fin k → Bool → R) × (Fin k → Bool → R)) ×
              (Fin k → Bool)) ≃
            (((Fin k → Bool → R) × (Fin k → Bool → R) × (Fin k → Bool → R)) ×
              (Fin k → Bool)) :=
          { toFun := fun (p, b₀) => (p, fun j => xor (x 1 j) (b₀ j))
            invFun := fun (p, b₁) => (p, fun j => xor (x 1 j) (b₁ j))
            left_inv := fun (p, b₀) => by
              refine Prod.ext rfl (funext fun j => ?_)
              cases hx : x 1 j <;> cases hb : b₀ j <;> simp [hx, hb]
            right_inv := fun (p, b₁) => by
              refine Prod.ext rfl (funext fun j => ?_)
              cases hx : x 1 j <;> cases hb : b₁ j <;> simp [hx, hb] }
        simp only [receiverOTCombinerSim, h0, ↓reduceDIte, h1, hrp0, ↓reduceIte, pmf_norm,
          bind_pure_comp, ProbComp.eval_uniform, PMF.uniformOfFintype_bind_map]
        conv_lhs => rw [← PMF.uniformOfFintype_map_equiv e, PMF.map_comp]
        refine PMF.map_congr_on_support _ _ _ fun p _ => ?_
        rcases p with ⟨⟨r₀₀, r₀₁, t⟩, b₀⟩
        funext ⟨i, hi⟩
        fin_cases i
        · dsimp only [Function.comp_def, Finset.restrict]
          rfl
        · exact absurd hi h1
      · by_cases hrp1 : (mode op₁).receiverPrivate = true
        · simp only [receiverOTCombinerSim, h0, ↓reduceDIte, h1, hrp0, Bool.false_eq_true,
            ↓reduceIte, hrp1, pmf_norm, bind_pure_comp, ProbComp.eval_uniform,
            PMF.uniformOfFintype_bind_map]
          refine PMF.map_congr_on_support _ _ _ fun p _ => ?_
          rcases p with ⟨⟨r₀₀, r₀₁, t⟩, b₀⟩
          funext ⟨i, hi⟩
          fin_cases i
          · dsimp only [Finset.restrict, Function.comp_def]
          · exact absurd hi h1
        · simp only [receiverOTCombinerSim, h0, ↓reduceDIte, h1, hrp0, Bool.false_eq_true,
            ↓reduceIte, hrp1, pmf_norm, bind_pure_comp, ProbComp.eval_uniform,
            PMF.uniformOfFintype_bind_map, rcLeakage]
          refine PMF.map_congr_on_support _ _ _ fun p _ => ?_
          rcases p with ⟨⟨r₀₀, r₀₁, t⟩, b₀⟩
          funext ⟨i, hi⟩
          fin_cases i
          · dsimp only [Finset.restrict, Function.comp_def]
            simp only [candidateOTAnswer, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
            rfl
          · exact absurd hi h1
    · -- Coalition `{1}`
      rw [evalWith_receiverOTCombiner Op op₀ op₁ k R mode hsp0 hsp1, PMF.map_comp]
      let e : (((Fin k → Bool → R) × (Fin k → Bool → R) × (Fin k → Bool → R)) ×
            (Fin k → Bool)) ≃
          (((Fin k → Bool → R) × (Fin k → Bool → R) × (Fin k → Bool → R)) ×
            (Fin k → Bool)) :=
        { toFun := fun ((r₀₀, r₀₁, t), b₀) =>
            let b₁ : Fin k → Bool := fun j => xor (x 1 j) (b₀ j)
            let δ : Fin k → R := fun j => x 0 j (!(x 1 j))
            let r₀₀' : Fin k → Bool → R := fun j bit =>
              if bit = !(b₀ j) then r₀₀ j bit + (if b₁ j then -(δ j) else δ j) else r₀₀ j bit
            let r₀₁' : Fin k → Bool → R := fun j bit =>
              if bit = !(b₀ j) then r₀₁ j bit + (if b₁ j then δ j else -(δ j)) else r₀₁ j bit
            let t' : Fin k → Bool → R := fun j bit =>
              if bit = !(b₁ j) then t j bit + δ j else t j bit
            ((r₀₀', r₀₁', t'), b₀)
          invFun := fun ((r₀₀, r₀₁, t), b₀) =>
            let b₁ : Fin k → Bool := fun j => xor (x 1 j) (b₀ j)
            let δ : Fin k → R := fun j => x 0 j (!(x 1 j))
            let r₀₀' : Fin k → Bool → R := fun j bit =>
              if bit = !(b₀ j) then r₀₀ j bit - (if b₁ j then -(δ j) else δ j) else r₀₀ j bit
            let r₀₁' : Fin k → Bool → R := fun j bit =>
              if bit = !(b₀ j) then r₀₁ j bit - (if b₁ j then δ j else -(δ j)) else r₀₁ j bit
            let t' : Fin k → Bool → R := fun j bit =>
              if bit = !(b₁ j) then t j bit - δ j else t j bit
            ((r₀₀', r₀₁', t'), b₀)
          left_inv := fun ((r₀₀, r₀₁, t), b₀) => by
            refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) rfl
            · refine funext fun j => funext fun bit => ?_
              dsimp only
              split_ifs <;> simp
            · refine funext fun j => funext fun bit => ?_
              dsimp only
              split_ifs <;> simp
            · refine funext fun j => funext fun bit => ?_
              dsimp only
              split_ifs <;> simp
          right_inv := fun ((r₀₀, r₀₁, t), b₀) => by
            refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) rfl
            · refine funext fun j => funext fun bit => ?_
              dsimp only
              split_ifs <;> simp
            · refine funext fun j => funext fun bit => ?_
              dsimp only
              split_ifs <;> simp
            · refine funext fun j => funext fun bit => ?_
              dsimp only
              split_ifs <;> simp }
      simp only [receiverOTCombinerSim, h0, ↓reduceDIte, h1, pmf_norm, bind_pure_comp,
        ProbComp.eval_uniform, PMF.uniformOfFintype_bind_map]
      conv_lhs => rw [← PMF.uniformOfFintype_map_equiv e, PMF.map_comp]
      refine PMF.map_congr_on_support _ _ _ fun p _ => ?_
      rcases p with ⟨⟨r₀₀, r₀₁, t⟩, b₀⟩
      funext ⟨i, hi⟩
      fin_cases i
      · exact absurd hi h0
      · dsimp only [e, Equiv.coe_fn_mk, Finset.restrict, Function.comp_def]
        simp only [candidateOTAnswer_1, rcLeakage_senderPrivate]
        have hne0 : ∀ j, (b₀ j) ≠ (!(b₀ j)) := fun j => (Bool.not_ne_self (b₀ j)).symm
        have hne1 : ∀ j, (xor (x 1 j) (b₀ j)) ≠ (!(xor (x 1 j) (b₀ j))) :=
          fun j => (Bool.not_ne_self _).symm
        have hz₀₀ :
            (fun j => if b₀ j = !(b₀ j) then r₀₀ j (b₀ j) +
                (if xor (x 1 j) (b₀ j) then -(x 0 j (!(x 1 j))) else x 0 j (!(x 1 j)))
              else r₀₀ j (b₀ j)) =
            fun j => r₀₀ j (b₀ j) :=
          funext fun j => ite_eq_right_iff.mpr fun h => absurd h (hne0 j)
        have hz₀₁ :
            (fun j => if b₀ j = !(b₀ j) then r₀₁ j (b₀ j) +
                (if xor (x 1 j) (b₀ j) then x 0 j (!(x 1 j)) else -(x 0 j (!(x 1 j))))
              else r₀₁ j (b₀ j)) =
            fun j => r₀₁ j (b₀ j) :=
          funext fun j => ite_eq_right_iff.mpr fun h => absurd h (hne0 j)
        have hz₁ :
            (fun j => if xor (x 1 j) (b₀ j) = !(xor (x 1 j) (b₀ j)) then
                t j (xor (x 1 j) (b₀ j)) + x 0 j (!(x 1 j))
              else t j (xor (x 1 j) (b₀ j))) =
            fun j => t j (xor (x 1 j) (b₀ j)) :=
          funext fun j => ite_eq_right_iff.mpr fun h => absurd h (hne1 j)
        have htable :
            receiverOTMaskTable (fun j bit => if bit = x 1 j then x 0 j (x 1 j) else 0)
              (fun j bit => if bit = !(b₀ j) then r₀₀ j bit +
                  (if xor (x 1 j) (b₀ j) then -(x 0 j (!(x 1 j))) else x 0 j (!(x 1 j)))
                else r₀₀ j bit)
              (fun j bit => if bit = !(b₀ j) then r₀₁ j bit +
                  (if xor (x 1 j) (b₀ j) then x 0 j (!(x 1 j)) else -(x 0 j (!(x 1 j))))
                else r₀₁ j bit)
              (fun j bit => if bit = !(xor (x 1 j) (b₀ j)) then t j bit + x 0 j (!(x 1 j))
                else t j bit) =
            receiverOTMaskTable (x 0) r₀₀ r₀₁ t := by
          ext u₀ u₁ j
          dsimp only [receiverOTMaskTable]
          cases u₀ <;> cases u₁ <;> cases b₀ j <;> cases x 1 j <;>
            simp only [Bool.true_xor, Bool.false_xor, Bool.not_true, Bool.not_false,
              Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, zero_add] <;>
            abel
        rw [hz₀₀, hz₀₁, hz₁, htable]
    · -- Coalition `∅`
      rw [evalWith_receiverOTCombiner Op op₀ op₁ k R mode hsp0 hsp1, PMF.map_comp]
      simp only [receiverOTCombinerSim, h0, ↓reduceDIte, h1, ProbComp.eval_pure]
      have hconst :
          ((fun rv : ((i : Fin 2) → PartyView ((batchOTSpec k R).Query ())
                (receiverOTCoins k R) (receiverOTSchedule Op op₀ op₁ k R) i) ×
                ((i : Fin 2) → (leakyBatchOTSpec Unit k R).Answer () i) => I.restrict rv.fst) ∘
              fun p : ((Fin k → Bool → R) × (Fin k → Bool → R) × (Fin k → Bool → R)) ×
                  (Fin k → Bool) =>
                (fun i => match i with
                  | ⟨0, _⟩ => receiverOTView0 (x 0) p.fst.fst p.fst.snd.fst p.fst.snd.snd
                      (if (mode op₀).receiverPrivate then none else some p.snd)
                      (if (mode op₀).receiverPrivate then none else some p.snd)
                      (if (mode op₁).receiverPrivate then none else
                        some fun j => xor (x 1 j) (p.snd j))
                  | ⟨1, _⟩ => receiverOTView1 (x 1) p.snd (fun j => p.fst.fst j (p.snd j))
                      (fun j => p.fst.snd.fst j (p.snd j))
                      (fun j => p.fst.snd.snd j (xor (x 1 j) (p.snd j)))
                      (receiverOTMaskTable (x 0) p.fst.fst p.fst.snd.fst p.fst.snd.snd),
                 candidateOTAnswer (rcLeakage (mode op₀) (mode op₁)) x)) =
            Function.const
              (((Fin k → Bool → R) × (Fin k → Bool → R) × (Fin k → Bool → R)) ×
                (Fin k → Bool))
              (fun i : I => match i with
                | ⟨⟨0, _⟩, hi0⟩ => absurd hi0 h0
                | ⟨⟨1, _⟩, hi1⟩ => absurd hi1 h1) := by
        funext _ ⟨i, hi⟩
        fin_cases i
        · exact absurd hi h0
        · exact absurd hi h1
      rw [hconst, PMF.map_const]
  · intro x r hr
    rw [evalWith_receiverOTCombiner Op op₀ op₁ k R mode hsp0 hsp1] at hr
    simp only [PMF.mem_support_iff, PMF.map_apply, ne_eq] at hr
    have hex : ∃ p : ((Fin k → Bool → R) × (Fin k → Bool → R) × (Fin k → Bool → R)) ×
          (Fin k → Bool),
        (fun q =>
          (fun i : Fin 2 => match i with
            | ⟨0, _⟩ => receiverOTView0 (x 0) q.fst.fst q.fst.snd.fst q.fst.snd.snd
                (if (mode op₀).receiverPrivate then none else some q.snd)
                (if (mode op₀).receiverPrivate then none else some q.snd)
                (if (mode op₁).receiverPrivate then none else some fun j => xor (x 1 j) (q.snd j))
            | ⟨1, _⟩ => receiverOTView1 (x 1) q.snd (fun j => q.fst.fst j (q.snd j))
                (fun j => q.fst.snd.fst j (q.snd j))
                (fun j => q.fst.snd.snd j (xor (x 1 j) (q.snd j)))
                (receiverOTMaskTable (x 0) q.fst.fst q.fst.snd.fst q.fst.snd.snd),
           candidateOTAnswer (rcLeakage (mode op₀) (mode op₁)) x)) p = r := by
      by_contra hno
      apply hr
      rw [tsum_eq_zero_iff]
      intro a
      simp only [not_exists] at hno
      simp only [Ne.symm (hno a), ↓reduceIte]
    rcases hex with ⟨_, rfl⟩
    rfl

/-- Composed `(1, 2)`-receiver-privacy combiner realizing `batchOTFunctionality k R`. -/
noncomputable def receiverBatchOTCombiner (Op : Type) (op₀ op₁ : Op) (k : ℕ) (R : Type)
    [AddCommGroup R] [Fintype R] :=
  (unleakOTProtocol Unit () k R).compose (fun _ => receiverOTCombiner Op op₀ op₁ k R)

/-- When both candidates are sender-private AND at least one is receiver-private,
`receiverBatchOTCombiner` is fully `PerfectSemiHonestPrivate` for `batchOTFunctionality k R`. -/
theorem perfectSemiHonestPrivate_receiverBatchOTCombiner (Op : Type) (op₀ op₁ : Op)
    (k : ℕ) (R : Type) [AddCommGroup R] [Fintype R] (mode : Op → OTLeakage)
    (hsp0 : (mode op₀).senderPrivate = true) (hsp1 : (mode op₁).senderPrivate = true)
    (hrp : (mode op₀).receiverPrivate = true ∨ (mode op₁).receiverPrivate = true) :
    PerfectSemiHonestPrivate (receiverBatchOTCombiner Op op₀ op₁ k R) (otBehaviorWorld k R mode)
      (batchOTFunctionality k R)
      (composeSim (unleakOTProtocol Unit () k R) (unleakOTSim Unit () k R)
        (fun _ => receiverOTCombinerSim Op op₀ op₁ k R (mode op₀) (mode op₁))) :=
  PerfectSemiHonestPrivate.compose
    (perfectSemiHonestPrivate_unleakOT Unit () k R (fun _ => rcLeakage (mode op₀) (mode op₁))
      ((rcLeakage_eq_ideal_iff _ _).mpr hrp))
    (fun _ => perfectSemiHonestPrivate_receiverOTCombiner Op op₀ op₁ k R mode hsp0 hsp1)

/-- Even when one candidate leaks sender inputs to receiver (`senderLeaky`), `receiverOTCombiner`
still hides choice bits against a corrupted sender (`I = {0}`) whenever at least one candidate is
receiver-private (and `senderPrivate` is only needed for `{1}`, shown here for any `mode` pair
whose slot-1 answers do not feed back into slot 0). -/
theorem receiverBatchOTCombiner_senderCorrupt_private (Op : Type) (op₀ op₁ : Op)
    (k : ℕ) (R : Type) [AddCommGroup R] [Fintype R] (mode : Op → OTLeakage)
    (hsp0 : (mode op₀).senderPrivate = true) (hsp1 : (mode op₁).senderPrivate = true)
    (hrp : (mode op₀).receiverPrivate = true ∨ (mode op₁).receiverPrivate = true)
    (x : (s : Fin 2) → (batchOTSpec k R).Query () s) :
    ProbComp.eval (idealJoint (batchOTFunctionality k R) {0}
        (composeSim (unleakOTProtocol Unit () k R) (unleakOTSim Unit () k R)
          (fun _ => receiverOTCombinerSim Op op₀ op₁ k R (mode op₀) (mode op₁)) {0}) x) =
      (receiverBatchOTCombiner Op op₀ op₁ k R).realJoint (otBehaviorWorld k R mode) {0} x :=
  perfectSemiHonestPrivate_receiverBatchOTCombiner Op op₀ op₁ k R mode hsp0 hsp1 hrp {0} x

/-! ### 4. Full (2, 3)-Robust OT Combiner and (1, 2)-Composition Counterexamples -/

/-- Subprotocol schedule family for `rc3OTProtocol`. -/
@[reducible] def rc3SubSchedule (k : ℕ) (L : Type) :
    Bool → Schedule 2 (leakyBatchOTSpec (Fin 3) k L)
  | false => receiverOTSchedule (Fin 3) 0 1 k L
  | true => singleOTSchedule (Fin 3) 2 k L

/-- Three-candidate receiver-privacy combiner built by composing `receiverOTCombiner` on `{0, 1}`
inside `receiverOTCombiner` against candidate `2`. -/
noncomputable def rc3OTProtocol (k : ℕ) (R : Type) [AddCommGroup R] [Fintype R] :=
  @Protocol.compose 2 (leakyBatchOTSpec Bool k R) (leakyBatchOTSpec (Fin 3) k R)
    (receiverOTSchedule Bool false true k R) (rc3SubSchedule k R)
    ((batchOTSpec k R).Query ()) (receiverOTCoins k R) ((leakyBatchOTSpec Unit k R).Answer ())
    (fun b => match b with | false => receiverOTCoins k R | true => fun _ => Unit)
    (receiverOTCombiner Bool false true k R)
    (fun b => match b with
      | false => receiverOTCombiner (Fin 3) 0 1 k R
      | true => singleLeakyOTProtocol (Fin 3) 2 k R)

/-- Resulting middle-oracle leakage for `rc3OTProtocol` when `cand : Bool → OTLeakage`
is `false ↦ rcLeakage (mode 0) (mode 1)` and `true ↦ mode 2`. -/
def rc3MidLeakage (mode : Fin 3 → OTLeakage) : Bool → OTLeakage
  | false => rcLeakage (mode 0) (mode 1)
  | true => mode 2

/-- Subprotocol schedule family for `robust23OTProtocol`. -/
@[reducible] def robust23SubSchedule (k : ℕ) (L : Type) :
    Fin 3 → Schedule 2 (leakyBatchOTSpec (Fin 3) k L)
  | ⟨0, _⟩ => senderOTSchedule (Fin 3) 0 1 k L
  | ⟨1, _⟩ => senderOTSchedule (Fin 3) 1 2 k L
  | ⟨2, _⟩ => senderOTSchedule (Fin 3) 2 0 k L

/-- Subprotocol family for `robust23OTProtocol`. -/
noncomputable def robust23Sub (k : ℕ) (R : Type) [AddCommGroup R] [Fintype R] :
    (i : Fin 3) → Protocol 2 (leakyBatchOTSpec (Fin 3) k R) (robust23SubSchedule k R i)
      ((batchOTSpec k R).Query ()) (senderOTCoins k R)
      ((leakyBatchOTSpec Unit k R).Answer ())
  | ⟨0, _⟩ => senderOTCombiner (Fin 3) 0 1 k R
  | ⟨1, _⟩ => senderOTCombiner (Fin 3) 1 2 k R
  | ⟨2, _⟩ => senderOTCombiner (Fin 3) 2 0 k R

/-- Simulator family for `robust23Sub`. -/
noncomputable def robust23SubSim (k : ℕ) (R : Type) [AddCommGroup R] [Fintype R]
    (mode : Fin 3 → OTLeakage) :
    (i : Fin 3) → (J : Finset (Fin 2)) →
      CoalitionSimulator (robust23SubSchedule k R i) ((batchOTSpec k R).Query ())
        (senderOTCoins k R) ((leakyBatchOTSpec Unit k R).Answer ()) J
  | ⟨0, _⟩ => senderOTCombinerSim (Fin 3) 0 1 k R (mode 0) (mode 1)
  | ⟨1, _⟩ => senderOTCombinerSim (Fin 3) 1 2 k R (mode 1) (mode 2)
  | ⟨2, _⟩ => senderOTCombinerSim (Fin 3) 2 0 k R (mode 2) (mode 0)

/-- Full `(2, 3)`-robust OT combiner (`RC₃ ∘ SC`) over `3` candidate OT oracles (`Fin 3`),
pairing `(0, 1)`, `(1, 2)`, and `(2, 0)` in `senderOTCombiner` and combining the 3 pairs with
`rc3OTProtocol`. -/
noncomputable def robust23OTProtocol (k : ℕ) (R : Type) [AddCommGroup R] [Fintype R] :=
  @Protocol.compose 2 (leakyBatchOTSpec (Fin 3) k R) (leakyBatchOTSpec (Fin 3) k R)
    _ (robust23SubSchedule k R) _ _ _ (fun _ => senderOTCoins k R)
    (rc3OTProtocol k R) (robust23Sub k R)

/-- Unwrapped `(2, 3)`-robust OT combiner realizing `batchOTFunctionality k R`. -/
noncomputable def robust23OTBatchProtocol (k : ℕ) (R : Type) [AddCommGroup R] [Fintype R] :=
  (unleakOTProtocol Unit () k R).compose (fun _ => robust23OTProtocol k R)

/-- Middle-layer leakage profile after running pairwise `senderOTCombiner` on `(0, 1)`, `(1, 2)`,
and `(2, 0)` from `mode : Fin 3 → OTLeakage`. -/
def scPairLeakage (mode : Fin 3 → OTLeakage) : Fin 3 → OTLeakage
  | ⟨0, _⟩ => scLeakage (mode 0) (mode 1)
  | ⟨1, _⟩ => scLeakage (mode 1) (mode 2)
  | ⟨2, _⟩ => scLeakage (mode 2) (mode 0)

/-- At-most-one-faulty predicate on 3 candidate OT oracles: at least 2 of the 3 candidates are
`.ideal`, while the single faulty oracle may be arbitrarily leaky (`bothLeaky`, `senderLeaky`, or
`receiverLeaky`). -/
def AtMostOneFaulty (mode : Fin 3 → OTLeakage) : Prop :=
  ∀ i j : Fin 3, i ≠ j → mode i = .ideal ∨ mode j = .ideal

/-- Whenever at most 1 of the 3 candidate OT oracles is faulty (even `.bothLeaky`),
`robust23OTBatchProtocol k R` achieves full 4-coalition `PerfectSemiHonestPrivate` realizing
`batchOTFunctionality k R`. -/
theorem perfectSemiHonestPrivate_robust23OTBatchProtocol (k : ℕ) (R : Type)
    [AddCommGroup R] [Fintype R] (mode : Fin 3 → OTLeakage)
    (hfault : AtMostOneFaulty mode) :
    ∃ S, PerfectSemiHonestPrivate (robust23OTBatchProtocol k R) (otBehaviorWorld k R mode)
      (batchOTFunctionality k R) S := by
  have h01 : (mode 0).senderPrivate = true ∨ (mode 1).senderPrivate = true := by
    rcases hfault 0 1 (by decide) with h | h
    · exact Or.inl (by simp only [h, OTLeakage.senderPrivate])
    · exact Or.inr (by simp only [h, OTLeakage.senderPrivate])
  have h12 : (mode 1).senderPrivate = true ∨ (mode 2).senderPrivate = true := by
    rcases hfault 1 2 (by decide) with h | h
    · exact Or.inl (by simp only [h, OTLeakage.senderPrivate])
    · exact Or.inr (by simp only [h, OTLeakage.senderPrivate])
  have h20 : (mode 2).senderPrivate = true ∨ (mode 0).senderPrivate = true := by
    rcases hfault 2 0 (by decide) with h | h
    · exact Or.inl (by simp only [h, OTLeakage.senderPrivate])
    · exact Or.inr (by simp only [h, OTLeakage.senderPrivate])
  have hmidSp : ∀ i : Fin 3, (scPairLeakage mode i).senderPrivate = true := by
    intro i
    fin_cases i <;> exact scLeakage_senderPrivate _ _
  have hmidIdeal :
      (rcLeakage (scPairLeakage mode 0) (scPairLeakage mode 1)).receiverPrivate = true ∨
        (scPairLeakage mode 2).receiverPrivate = true := by
    rcases hfault 0 1 (by decide) with h0 | h1
    · rcases hfault 1 2 (by decide) with h1' | h2
      · left
        have hs01 : (scPairLeakage mode 0).receiverPrivate = true := by
          simp [scPairLeakage, scLeakage, h0, h1', OTLeakage.receiverPrivate]
        simp only [rcLeakage, hs01, Bool.true_or, ↓reduceIte]
        rfl
      · right
        simp only [scPairLeakage, scLeakage, h2, h0, OTLeakage.receiverPrivate, Bool.and_self,
          ↓reduceIte]
    · rcases hfault 0 2 (by decide) with h0' | h2
      · left
        have hs01 : (scPairLeakage mode 0).receiverPrivate = true := by
          simp [scPairLeakage, scLeakage, h0', h1, OTLeakage.receiverPrivate]
        simp only [rcLeakage, hs01, Bool.true_or, ↓reduceIte]
        rfl
      · left
        have hs12 : (scPairLeakage mode 1).receiverPrivate = true := by
          simp [scPairLeakage, scLeakage, h1, h2, OTLeakage.receiverPrivate]
        simp only [rcLeakage, hs12, Bool.or_true, ↓reduceIte]
        rfl
  have hrcMidSp0 : (rc3MidLeakage (scPairLeakage mode) false).senderPrivate = true :=
    rcLeakage_senderPrivate _ _
  have hrcMidSp1 : (rc3MidLeakage (scPairLeakage mode) true).senderPrivate = true := hmidSp 2
  have hrcOutIdeal :
      rcLeakage (rc3MidLeakage (scPairLeakage mode) false)
        (rc3MidLeakage (scPairLeakage mode) true) = .ideal :=
    (rcLeakage_eq_ideal_iff _ _).mpr hmidIdeal
  have hrc3 : PerfectSemiHonestPrivate (rc3OTProtocol k R)
      (otBehaviorWorld k R (scPairLeakage mode))
      (fun x => otBehaviorWorld k R (fun _ => .ideal) () x)
      (@composeSim 2 (leakyBatchOTSpec Bool k R) (leakyBatchOTSpec (Fin 3) k R)
        (receiverOTSchedule Bool false true k R) (rc3SubSchedule k R)
        ((batchOTSpec k R).Query ()) (receiverOTCoins k R) ((leakyBatchOTSpec Unit k R).Answer ())
        (fun b => match b with | false => receiverOTCoins k R | true => fun _ => Unit)
        (receiverOTCombiner Bool false true k R)
        (receiverOTCombinerSim Bool false true k R
          (rc3MidLeakage (scPairLeakage mode) false)
          (rc3MidLeakage (scPairLeakage mode) true))
        (fun b => match b with
          | false => receiverOTCombinerSim (Fin 3) 0 1 k R
              (scPairLeakage mode 0) (scPairLeakage mode 1)
          | true => singleLeakyOTSim (Fin 3) 2 k R)) := by
    have houter := perfectSemiHonestPrivate_receiverOTCombiner Bool false true k R
      (rc3MidLeakage (scPairLeakage mode)) hrcMidSp0 hrcMidSp1
    rw [hrcOutIdeal] at houter
    refine PerfectSemiHonestPrivate.compose houter fun b => ?_
    cases b
    · exact perfectSemiHonestPrivate_receiverOTCombiner (Fin 3) 0 1 k R
        (scPairLeakage mode) (hmidSp 0) (hmidSp 1)
    · exact perfectSemiHonestPrivate_singleLeakyOT (Fin 3) 2 k R (scPairLeakage mode)
  have hS2 : ∀ i : Fin 3, PerfectSemiHonestPrivate (robust23Sub k R i)
      (otBehaviorWorld k R mode) (fun x => otBehaviorWorld k R (scPairLeakage mode) i x)
      (robust23SubSim k R mode i) := by
    intro i
    fin_cases i
    · exact perfectSemiHonestPrivate_senderOTCombiner (Fin 3) 0 1 k R mode h01
    · exact perfectSemiHonestPrivate_senderOTCombiner (Fin 3) 1 2 k R mode h12
    · exact perfectSemiHonestPrivate_senderOTCombiner (Fin 3) 2 0 k R mode h20
  have hrob := PerfectSemiHonestPrivate.compose hrc3 hS2
  exact ⟨_, PerfectSemiHonestPrivate.compose
    (perfectSemiHonestPrivate_unleakOT Unit () k R (fun _ => .ideal) rfl)
    (fun _ => hrob)⟩

/-- Direct `2×2` composition `RC(SC(false, true), SC(false, true))` over 2 candidate OT oracles. -/
noncomputable def rcOfSCProtocol (k : ℕ) (R : Type) [AddCommGroup R] [Fintype R] :=
  (unleakOTProtocol Unit () k R).compose fun _ =>
    (receiverOTCombiner Bool false true k R).compose (fun _ => senderOTCombiner Bool false true k R)

/-- Direct `2×2` composition `SC(RC(false, true), RC(false, true))` over 2 candidate OT oracles. -/
noncomputable def scOfRCProtocol (k : ℕ) (R : Type) [AddCommGroup R] [Fintype R] :=
  (unleakOTProtocol Unit () k R).compose fun _ =>
    (senderOTCombiner Bool false true k R).compose (fun _ => receiverOTCombiner Bool false true k R)

private def rcOfSCInput (c : Fin 1 → Bool) :
    (s : Fin 2) → (batchOTSpec 1 (ZMod 2)).Query () s :=
  Fin.cases (fun _ _ => 0) (fun _ => c)

private theorem realJoint_unleak_compose_eq {spec₂ : MultiOracleSpec}
    {sc₂ : Schedule 2 spec₂} {Coins₂ : Fin 2 → Type}
    (P₂ : Protocol 2 spec₂ sc₂ ((batchOTSpec 1 (ZMod 2)).Query ()) Coins₂
      ((leakyBatchOTSpec Unit 1 (ZMod 2)).Answer ()))
    (W₂ : MultiOracleWorld spec₂) (I : Finset (Fin 2))
    (x : (s : Fin 2) → (batchOTSpec 1 (ZMod 2)).Query () s) :
    (((unleakOTProtocol Unit () 1 (ZMod 2)).compose (fun _ => P₂)).realJoint W₂ I x).map
        Prod.fst =
      (((singleLeakyOTProtocol Unit () 1 (ZMod 2)).compose (fun _ => P₂)).realJoint W₂ I x).map
        Prod.fst := by
  simp only [Protocol.realJoint, Protocol.evalWith_eq, Protocol.compose, unleakOTProtocol,
    singleLeakyOTProtocol, Composition.Steps.compose, Steps.evalWith_mapState,
    Steps.evalWith_append, Steps.evalWith_done, Prod.map_apply, PMF.map_bind, PMF.map_comp,
    Function.comp_def]

private def unwrapChoiceLeak :
    (leakyBatchOTSpec Unit 1 (ZMod 2)).Answer () 0 → Option (Fin 1 → Bool) :=
  fun x => x

private theorem senderOTCombinerSim_rcOfSC
    (I : Finset (Fin 2)) (h0 : (0 : Fin 2) ∈ I) (h1 : (1 : Fin 2) ∉ I)
    (xI : (i : I) → (batchOTSpec 1 (ZMod 2)).Query () i.val)
    (yI : (i : I) → (leakyBatchOTSpec Unit 1 (ZMod 2)).Answer () i.val) :
    senderOTCombinerSim Bool false true 1 (ZMod 2) .receiverLeaky .ideal I xI yI = do
      let r ← ProbComp.uniform (Fin 1 → Bool → ZMod 2)
      return fun i =>
        match i with
        | ⟨⟨0, _⟩, _⟩ =>
          senderOTView0 (xI ⟨0, h0⟩) r (unwrapChoiceLeak (yI ⟨0, h0⟩)) none
        | ⟨⟨1, _⟩, hi1⟩ => absurd hi1 h1 := by
  simp only [senderOTCombinerSim, h0, h1, ↓reduceDIte, OTLeakage.receiverPrivate,
    Bool.false_eq_true, ↓reduceIte]
  rfl

private def rcOfSCExtractChoice :
    ((i : ({0} : Finset (Fin 2))) →
      PartyView ((batchOTSpec 1 (ZMod 2)).Query ())
        (Schedule.ComposedCoins (fun _ =>
          Schedule.ComposedCoins (fun _ => senderOTCoins 1 (ZMod 2))
            (receiverOTCoins 1 (ZMod 2)) (receiverOTSchedule Bool false true 1 (ZMod 2)))
          (fun _ => Unit) (singleOTSchedule Unit () 1 (ZMod 2)))
        (Schedule.compose
          (fun _ => Schedule.compose (fun _ => senderOTSchedule Bool false true 1 (ZMod 2))
            (receiverOTSchedule Bool false true 1 (ZMod 2)))
          (singleOTSchedule Unit () 1 (ZMod 2))) i.val) → Option Bool :=
  fun v =>
    let (r0, _, _, _, r4, _, _, ()) := (v ⟨0, Finset.mem_singleton_self 0⟩).received
    let ml0 : Option (Fin 1 → Bool) := r0 0 rfl
    let ml1 : Option (Fin 1 → Bool) := r4 0 rfl
    match ml0, ml1 with
    | some b0, some b1 => some (xor (b0 0) (b1 0))
    | _, _ => none

private theorem rcOfSC_extractChoice (c : Fin 1 → Bool) :
    ∀ y ∈ (((rcOfSCProtocol 1 (ZMod 2)).realJoint
        (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .ideal else .receiverLeaky)) {0}
        (rcOfSCInput c)).map (rcOfSCExtractChoice ∘ Prod.fst)).support,
      y = some (c 0) := by
  have hsp : (if false then OTLeakage.ideal else OTLeakage.receiverLeaky).senderPrivate = true ∨
      (if true then OTLeakage.ideal else OTLeakage.receiverLeaky).senderPrivate = true := by
    simp [OTLeakage.senderPrivate]
  have hsc := perfectSemiHonestPrivate_senderOTCombiner Bool false true 1 (ZMod 2)
    (fun b => if b then .ideal else .receiverLeaky) hsp
  have hscLeak : scLeakage (if false then OTLeakage.ideal else OTLeakage.receiverLeaky)
      (if true then OTLeakage.ideal else OTLeakage.receiverLeaky) = .receiverLeaky := by
    simp [scLeakage, OTLeakage.receiverPrivate]
  rw [hscLeak] at hsc
  have hrc := perfectSemiHonestPrivate_receiverOTCombiner Bool false true 1 (ZMod 2)
    (fun _ => .receiverLeaky) (by decide) (by decide)
  have hrcLeak : rcLeakage OTLeakage.receiverLeaky OTLeakage.receiverLeaky = .receiverLeaky := by
    simp [rcLeakage, OTLeakage.receiverPrivate]
  rw [hrcLeak] at hrc
  have hsingle := PerfectSemiHonestPrivate.compose
    (perfectSemiHonestPrivate_singleLeakyOT Unit () 1 (ZMod 2) (fun _ => .receiverLeaky))
    (fun _ => PerfectSemiHonestPrivate.compose hrc (fun _ => hsc))
  intro y hy
  rw [← PMF.map_comp, rcOfSCProtocol, realJoint_unleak_compose_eq, PMF.map_comp,
    ← hsingle {0} (rcOfSCInput c)] at hy
  obtain ⟨res, hres, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
  have hsub0 : (0 : Fin 2) ∈
      Composition.subCoalition (Function.Embedding.refl (Fin 2)) {0} := by
    simp [Composition.mem_subCoalition]
  have hsub1 : (1 : Fin 2) ∉
      Composition.subCoalition (Function.Embedding.refl (Fin 2)) {0} := by
    simp [Composition.mem_subCoalition]
  have hsub00 : (0 : Fin 2) ∈ Composition.subCoalition (Function.Embedding.refl (Fin 2))
      (Composition.subCoalition (Function.Embedding.refl (Fin 2)) {0}) := by
    simp [Composition.mem_subCoalition]
  have hsub01 : (1 : Fin 2) ∉ Composition.subCoalition (Function.Embedding.refl (Fin 2))
      (Composition.subCoalition (Function.Embedding.refl (Fin 2)) {0}) := by
    simp [Composition.mem_subCoalition]
  simp only [idealJoint, composeSim, singleLeakyOTSim, singleLeakyOTProtocol, otBehaviorWorld,
    Composition.expandSimSteps, Finset.restrict_def, Fin.mk_zero, receiverOTCombinerSim,
    receiverOTCombiner, receiverOTSteps, senderOTCombinerSim_rcOfSC _ hsub00 hsub01,
    hsub0, hsub1, ↓reduceDIte, OTLeakage.receiverPrivate, Bool.false_eq_true, ↓reduceIte,
    pmf_norm, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.pure_bind] at hres
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hres
  rcases hres with ⟨⟨_, _, _⟩, -, b₀, -, _, -, _, -, _, -, rfl⟩
  change some (xor (b₀ 0) (xor (c 0) (b₀ 0))) = some (c 0)
  cases c 0 <;> cases b₀ 0 <;> rfl

/-- Counterexample: `RC(SC(false, true), SC(false, true))` fails receiver privacy (`I = {0}`) when
candidate `false` is `.receiverLeaky` and candidate `true` is `.ideal`: sender `0`'s view leaks
choice-bit shares `b₀, b₀, b₁` across the 3 `SC` calls (`xor b₀ b₁ = x 1`), distinguishing `x 1 = 0`
from `x 1 = 1` despite identical `{0}`-inputs and outputs. -/
theorem rcOfSC_leaks_to_corrupt_sender :
    ¬ ∃ S, PerfectSemiHonestPrivate (rcOfSCProtocol 1 (ZMod 2))
      (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .ideal else .receiverLeaky))
      (batchOTFunctionality 1 (ZMod 2)) S := by
  rintro ⟨S, hS⟩
  let cFalse : Fin 1 → Bool := fun _ => false
  let cTrue : Fin 1 → Bool := fun _ => true
  have hideal :
      ProbComp.eval
          (idealJoint (batchOTFunctionality 1 (ZMod 2)) {0} (S {0}) (rcOfSCInput cFalse)) =
        ProbComp.eval
          (idealJoint (batchOTFunctionality 1 (ZMod 2)) {0} (S {0}) (rcOfSCInput cTrue)) := by
    have hx :
        ({0} : Finset (Fin 2)).restrict (rcOfSCInput cFalse) =
          ({0} : Finset (Fin 2)).restrict (rcOfSCInput cTrue) := by
      funext ⟨i, hi⟩
      fin_cases i
      · rfl
      · exact absurd hi (by decide)
    have hout : batchOTAnswer (rcOfSCInput cFalse) = batchOTAnswer (rcOfSCInput cTrue) := by
      funext s
      fin_cases s <;> rfl
    simp only [idealJoint, batchOTFunctionality, Functionality.ofDeterministic, pure_bind,
      hx, hout]
  have hreal :
      (rcOfSCProtocol 1 (ZMod 2)).realJoint
          (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .ideal else .receiverLeaky)) {0}
          (rcOfSCInput cFalse) =
        (rcOfSCProtocol 1 (ZMod 2)).realJoint
          (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .ideal else .receiverLeaky)) {0}
          (rcOfSCInput cTrue) := by
    rw [← hS {0} (rcOfSCInput cFalse), ← hS {0} (rcOfSCInput cTrue), hideal]
  have hmemF : ∃ y, y ∈ (((rcOfSCProtocol 1 (ZMod 2)).realJoint
      (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .ideal else .receiverLeaky)) {0}
      (rcOfSCInput cFalse)).map (rcOfSCExtractChoice ∘ Prod.fst)).support :=
    PMF.support_nonempty _
  obtain ⟨y, hyF⟩ := hmemF
  have hyT : y ∈ (((rcOfSCProtocol 1 (ZMod 2)).realJoint
      (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .ideal else .receiverLeaky)) {0}
      (rcOfSCInput cTrue)).map (rcOfSCExtractChoice ∘ Prod.fst)).support := by
    rw [← hreal]
    exact hyF
  have hFeq : y = some false := rcOfSC_extractChoice cFalse y hyF
  have hTeq : y = some true := rcOfSC_extractChoice cTrue y hyT
  have hcontra : (some false : Option Bool) = some true := hFeq.symm.trans hTeq
  exact absurd hcontra (by decide)

private def scOfRCInput (m : Fin 1 → Bool → ZMod 2) :
    (s : Fin 2) → (batchOTSpec 1 (ZMod 2)).Query () s :=
  Fin.cases m (fun _ _ => false)

private theorem evalWith_embed_refl {m : ℕ} {spec : MultiOracleSpec}
    (Outer : Fin m → Type) {State_k Out_k : Fin m → Type} {sc : Schedule m spec}
    (steps : Steps State_k Out_k sc) (W : MultiOracleWorld spec)
    (out : (i : Fin m) → Outer i)
    (st_k : (i : Fin m) → (s : Fin m) → (Function.Embedding.refl (Fin m) s = i) → State_k s) :
    (Composition.Steps.embed (Function.Embedding.refl (Fin m)) Outer steps).evalWith W
        (fun i => (out i, st_k i)) =
      (steps.evalWith W (fun s => st_k s s rfl)).map
        (Composition.pushScheduleReceived (Function.Embedding.refl (Fin m)) sc) := by
  induction steps generalizing out with
  | done _ =>
    simp only [Composition.Steps.embed, Steps.evalWith_done, Composition.pushScheduleReceived,
      PMF.pure_map]
  | @message _ _ s₀ r₀ Msg _ send next ih =>
    simp only [Composition.Steps.embed, Steps.evalWith_message, Steps.evalWith_mapState]
    let msg := send (st_k (Function.Embedding.refl (Fin m) s₀) s₀ rfl)
    have hmsg : send (st_k s₀ s₀ rfl) = msg := rfl
    rw [ih out (fun i s hs => (st_k i s hs,
      Composition.pullRoundReceived (Function.Embedding.refl (Fin m)) (.message s₀ r₀ Msg) hs
        (Round.deliverMessage msg i)))]
    simp only [PMF.map_comp]
    refine congrArg₂ PMF.map ?_ (congrArg (next.evalWith W) ?_)
    · funext r_tail i
      simp only [Function.comp_apply, Composition.pushScheduleReceived,
        Composition.pushRoundReceived]
      exact Prod.ext (Round.received_message_ext fun _ => hmsg.symm) rfl
    · funext s
      exact Prod.ext rfl (Round.received_message_ext fun _ => hmsg.symm)
  | @oracle _ _ op subParties _ query next ih =>
    simp only [Composition.Steps.embed, Steps.evalWith_oracle, Steps.evalWith_mapState,
      PMF.map_bind]
    refine congrArg (ProbComp.eval _).bind (funext fun ans => ?_)
    rw [ih out (fun i s hs => (st_k i s hs,
      Composition.pullRoundReceived (Function.Embedding.refl (Fin m)) (.oracle op subParties) hs
        (Round.deliverOracle (subParties.trans (Function.Embedding.refl (Fin m))) ans i)))]
    simp only [PMF.map_comp]
    refine congrArg₂ PMF.map ?_ (congrArg (next.evalWith W) ?_)
    · funext r_tail i
      simp only [Function.comp_apply, Composition.pushScheduleReceived,
        Composition.pushRoundReceived]
      exact Prod.ext (Round.received_oracle_ext fun _ _ => rfl) rfl
    · funext s
      exact Prod.ext rfl (Round.received_oracle_ext fun _ _ => rfl)

private theorem outputAt_embed_refl {m : ℕ} {spec : MultiOracleSpec}
    (Outer : Fin m → Type) {State_k Out_k : Fin m → Type} {sc : Schedule m spec}
    (steps : Steps State_k Out_k sc) (i : Fin m) (out_i : Outer i)
    (st_k_i : (s : Fin m) → (Function.Embedding.refl (Fin m) s = i) → State_k s)
    (recv_i : Schedule.Received (sc.map (Round.embed (Function.Embedding.refl (Fin m)))) i) :
    (Composition.Steps.embed (Function.Embedding.refl (Fin m)) Outer steps).outputAt
        i (out_i, st_k_i) recv_i =
      (out_i, fun s hs =>
        steps.outputAt s (st_k_i s hs)
          (Composition.pullScheduleReceived (Function.Embedding.refl (Fin m)) sc hs recv_i)) := by
  induction steps with
  | done _ =>
    cases recv_i
    rfl
  | message _ _ ih =>
    rcases recv_i with ⟨r_head, r_tail⟩
    simpa only [Composition.Steps.embed, Steps.outputAt, Steps.outputAt_mapState,
      Composition.pullScheduleReceived] using ih _ r_tail
  | oracle _ _ ih =>
    rcases recv_i with ⟨r_head, r_tail⟩
    simpa only [Composition.Steps.embed, Steps.outputAt, Steps.outputAt_mapState,
      Composition.pullScheduleReceived] using ih _ r_tail

private theorem evalWith_receiverOTSteps_senderLeaky
    (m : (batchOTSpec 1 (ZMod 2)).Query () 0) (r₀₀ r₀₁ t : Fin 1 → Bool → ZMod 2)
    (c : (batchOTSpec 1 (ZMod 2)).Query () 1) (b₀ : Fin 1 → Bool) :
    ∃ r,
      (receiverOTSteps Bool false true 1 (ZMod 2)).evalWith
          (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .ideal else .senderLeaky))
          (fun i : Fin 2 => match i with
            | ⟨0, _⟩ => (m, (r₀₀, r₀₁, t))
            | ⟨1, _⟩ => (c, b₀)) = PMF.pure r ∧
        let (r0, r1, r2, msg, ()) := r 1
        r0 1 rfl = (fun j => r₀₀ j (b₀ j), some r₀₀) ∧
          r1 1 rfl = (fun j => r₀₁ j (b₀ j), some r₀₁) ∧
          r2 1 rfl = (fun j => t j (xor (c j) (b₀ j)), none) ∧
          msg rfl = receiverOTMaskTable m r₀₀ r₀₁ t := by
  simp only [receiverOTSteps, receiverOTQuery0, receiverOTQuery1, receiverOTQuery2,
    otBehaviorWorld, Steps.evalWith_oracle, Steps.evalWith_message, Steps.evalWith_done,
    pmf_norm, ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

private def scOfRCExtractUnchosen :
    ((i : ({1} : Finset (Fin 2))) →
      PartyView ((batchOTSpec 1 (ZMod 2)).Query ())
        (Schedule.ComposedCoins (fun _ =>
          Schedule.ComposedCoins (fun _ => receiverOTCoins 1 (ZMod 2))
            (senderOTCoins 1 (ZMod 2)) (senderOTSchedule Bool false true 1 (ZMod 2)))
          (fun _ => Unit) (singleOTSchedule Unit () 1 (ZMod 2)))
        (Schedule.compose
          (fun _ => Schedule.compose (fun _ => receiverOTSchedule Bool false true 1 (ZMod 2))
            (senderOTSchedule Bool false true 1 (ZMod 2)))
          (singleOTSchedule Unit () 1 (ZMod 2))) i.val) → Option (ZMod 2) :=
  fun v =>
    let v1 := v ⟨1, Finset.mem_singleton_self 1⟩
    let ((), (subOuter, ())) := v1.coins
    let ((), (slot0, slot1, ())) := subOuter 1 rfl
    let b₀A : Fin 1 → Bool := slot0 1 rfl
    let b₀B : Fin 1 → Bool := slot1 1 rfl
    let (rA0, rA1, rA2, msgA, rB0, rB1, rB2, msgB, ()) := v1.received
    let pA0 : (Fin 1 → ZMod 2) × Option (Fin 1 → Bool → ZMod 2) := rA0 1 rfl
    let pA1 : (Fin 1 → ZMod 2) × Option (Fin 1 → Bool → ZMod 2) := rA1 1 rfl
    let pA2 : (Fin 1 → ZMod 2) × Option (Fin 1 → Bool → ZMod 2) := rA2 1 rfl
    let tableA := msgA rfl
    let pB0 : (Fin 1 → ZMod 2) × Option (Fin 1 → Bool → ZMod 2) := rB0 1 rfl
    let pB1 : (Fin 1 → ZMod 2) × Option (Fin 1 → Bool → ZMod 2) := rB1 1 rfl
    let pB2 : (Fin 1 → ZMod 2) × Option (Fin 1 → Bool → ZMod 2) := rB2 1 rfl
    let tableB := msgB rfl
    match pA0.snd, pA1.snd, pB0.snd, pB1.snd with
    | some r₀₀A, some r₀₁A, some r₀₀B, some r₀₁B =>
      let mA1 : ZMod 2 :=
        tableA (!(b₀A 0)) (b₀A 0) 0 -
          (if b₀A 0 then r₀₁A 0 (!(b₀A 0)) else r₀₀A 0 (!(b₀A 0))) - pA2.fst 0
      let mB1 : ZMod 2 :=
        tableB (!(b₀B 0)) (b₀B 0) 0 -
          (if b₀B 0 then r₀₁B 0 (!(b₀B 0)) else r₀₀B 0 (!(b₀B 0))) - pB2.fst 0
      some (mA1 + mB1)
    | _, _, _, _ => none

private theorem scOfRC_extractUnchosen (m : Fin 1 → Bool → ZMod 2) :
    ∀ y ∈ (((scOfRCProtocol 1 (ZMod 2)).realJoint
        (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .ideal else .senderLeaky)) {1}
        (scOfRCInput m)).map (scOfRCExtractUnchosen ∘ Prod.fst)).support,
      y = some (m 0 true) := by
  intro y hy
  obtain ⟨res, hres, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
  rw [Protocol.realJoint] at hres
  obtain ⟨out, hout, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hres
  rw [Protocol.evalWith_eq, PMF.mem_support_bind_iff] at hout
  obtain ⟨coins, _, hstep⟩ := hout
  rw [PMF.mem_support_map_iff] at hstep
  obtain ⟨recv, hrecv, rfl⟩ := hstep
  clear hy hres
  rcases hc0 : coins 0 with ⟨⟨⟩, subO0, ⟨⟩⟩
  rcases hsO0 : subO0 0 rfl with ⟨r, slot00, slot01, ⟨⟩⟩
  rcases h00 : slot00 0 rfl with ⟨r₀₀A, r₀₁A, tA⟩
  rcases h01 : slot01 0 rfl with ⟨r₀₀B, r₀₁B, tB⟩
  rcases hc1 : coins 1 with ⟨⟨⟩, subO1, ⟨⟩⟩
  rcases hsO1 : subO1 1 rfl with ⟨⟨⟩, slot10, slot11, ⟨⟩⟩
  let b₀A : Fin 1 → Bool := slot10 1 rfl
  let b₀B : Fin 1 → Bool := slot11 1 rfl
  obtain ⟨rA, hrA_eq, hrA0, hrA1, hrA2, hrAmsg⟩ :=
    evalWith_receiverOTSteps_senderLeaky r r₀₀A r₀₁A tA (fun _ => false) b₀A
  obtain ⟨rB, hrB_eq, hrB0, hrB1, hrB2, hrBmsg⟩ :=
    evalWith_receiverOTSteps_senderLeaky (fun j bit => m j bit - r j bit)
      r₀₀B r₀₁B tB (fun _ => false) b₀B
  have hstA :
      (fun s : Fin 2 =>
        (senderOTQuery0 1 (ZMod 2) s
            (singleOTQuery 1 (ZMod 2) s (scOfRCInput m s, (coins s).fst),
              Prod.fst (Prod.fst (Prod.snd (coins s)) s rfl)),
          Prod.fst (Prod.snd (Prod.fst (Prod.snd (coins s)) s rfl)) s rfl)) =
      fun s : Fin 2 => match s with
        | ⟨0, _⟩ => (r, (r₀₀A, r₀₁A, tA))
        | ⟨1, _⟩ => ((fun _ => false), b₀A) := by
    funext s
    fin_cases s
    · change (senderOTQuery0 1 (ZMod 2) 0
          (singleOTQuery 1 (ZMod 2) 0 (scOfRCInput m 0, (coins 0).fst),
            Prod.fst (Prod.fst (Prod.snd (coins 0)) 0 rfl)),
          Prod.fst (Prod.snd (Prod.fst (Prod.snd (coins 0)) 0 rfl)) 0 rfl) =
        (r, (r₀₀A, r₀₁A, tA))
      rw [hc0]
      dsimp only
      rw [hsO0]
      dsimp only
      rw [h00]
      rfl
    · change (senderOTQuery0 1 (ZMod 2) 1
          (singleOTQuery 1 (ZMod 2) 1 (scOfRCInput m 1, (coins 1).fst),
            Prod.fst (Prod.fst (Prod.snd (coins 1)) 1 rfl)),
          Prod.fst (Prod.snd (Prod.fst (Prod.snd (coins 1)) 1 rfl)) 1 rfl) =
        ((fun _ => false), b₀A)
      rw [hc1]
      dsimp only
      rw [hsO1]
      rfl
  have hstB :
      ∀ recvA : (s : Fin 2) →
        (Round.oracle (m := 2) (spec := leakyBatchOTSpec Bool 1 (ZMod 2))
          false (Function.Embedding.refl (Fin 2))).Received s,
      (fun s : Fin 2 =>
        (senderOTQuery1 false 1 (ZMod 2) s
            ((singleOTQuery 1 (ZMod 2) s (scOfRCInput m s, (coins s).fst),
              Prod.fst (Prod.fst (Prod.snd (coins s)) s rfl)), recvA s),
          Prod.fst (Prod.snd (Prod.snd (Prod.fst (Prod.snd (coins s)) s rfl))) s rfl)) =
      fun s : Fin 2 => match s with
        | ⟨0, _⟩ => ((fun j bit => m j bit - r j bit), (r₀₀B, r₀₁B, tB))
        | ⟨1, _⟩ => ((fun _ => false), b₀B) := by
    intro recvA
    funext s
    fin_cases s
    · change (senderOTQuery1 false 1 (ZMod 2) 0
          ((singleOTQuery 1 (ZMod 2) 0 (scOfRCInput m 0, (coins 0).fst),
            Prod.fst (Prod.fst (Prod.snd (coins 0)) 0 rfl)), recvA 0),
          Prod.fst (Prod.snd (Prod.snd (Prod.fst (Prod.snd (coins 0)) 0 rfl))) 0 rfl) =
        ((fun j bit => m j bit - r j bit), (r₀₀B, r₀₁B, tB))
      rw [hc0]
      dsimp only
      rw [hsO0]
      dsimp only
      rw [h01]
      rfl
    · change (senderOTQuery1 false 1 (ZMod 2) 1
          ((singleOTQuery 1 (ZMod 2) 1 (scOfRCInput m 1, (coins 1).fst),
            Prod.fst (Prod.fst (Prod.snd (coins 1)) 1 rfl)), recvA 1),
          Prod.fst (Prod.snd (Prod.snd (Prod.fst (Prod.snd (coins 1)) 1 rfl))) 1 rfl) =
        ((fun _ => false), b₀B)
      rw [hc1]
      dsimp only
      rw [hsO1]
      rfl
  simp only [scOfRCProtocol, Protocol.compose, unleakOTProtocol,
    Composition.Steps.compose, Steps.evalWith_append, Steps.evalWith_mapState,
    Steps.evalWith_done, PMF.pure_map] at hrecv
  rw [evalWith_embed_refl] at hrecv
  simp only [senderOTCombiner, senderOTSteps, receiverOTCombiner, Composition.Steps.compose,
    Steps.evalWith_append, Steps.evalWith_mapState, Steps.evalWith_done,
    PMF.map_bind, PMF.pure_map] at hrecv
  simp only [evalWith_embed_refl, Steps.outputAt_mapState, outputAt_embed_refl] at hrecv
  erw [hstA, hrA_eq] at hrecv
  simp only [PMF.pure_map, PMF.pure_bind] at hrecv
  erw [hstB, hrB_eq] at hrecv
  simp only [PMF.pure_map, PMF.pure_bind] at hrecv
  rw [PMF.mem_support_pure_iff] at hrecv
  dsimp only [Function.comp_def, Prod.map, Finset.restrict_def, scOfRCExtractUnchosen]
  rw [hrecv]
  dsimp only [Schedule.compose, senderOTSchedule, receiverOTSchedule, List.map,
    List.cons_append, List.nil_append, HAppend.hAppend, Append.append, List.append,
    Composition.pushScheduleReceived, Composition.pushRoundReceived, Schedule.Received.append]
  erw [hrA0, hrA1, hrA2, hrAmsg, hrB0, hrB1, hrB2, hrBmsg]
  dsimp only
  have hb0A_eq :
      ∀ h : Function.Embedding.refl (Fin 2) 1 = 1,
        Prod.fst (Prod.snd (Prod.fst (Prod.snd (coins 1)) 1 h)) 1 h = b₀A := by
    intro _
    rw [hc1]
    dsimp only
    rw [hsO1]
  have hb0B_eq :
      ∀ h : Function.Embedding.refl (Fin 2) 1 = 1,
        Prod.fst (Prod.snd (Prod.snd (Prod.fst (Prod.snd (coins 1)) 1 h))) 1 h = b₀B := by
    intro _
    rw [hc1]
    dsimp only
    rw [hsO1]
  erw [hb0A_eq, hb0B_eq]
  refine congrArg some ?_
  simp only [receiverOTMaskTable,
    show ∀ b : Bool, xor (!b) b = true from fun b => by cases b <;> rfl,
    show ∀ b : Bool, xor false b = b from fun b => by cases b <;> rfl]
  abel

/-- Counterexample: `SC(RC(false, true), RC(false, true))` fails sender privacy (`I = {1}`) when
candidate `false` is `.senderLeaky` and candidate `true` is `.ideal`. -/
theorem scOfRC_leaks_to_corrupt_receiver :
    ¬ ∃ S, PerfectSemiHonestPrivate (scOfRCProtocol 1 (ZMod 2))
      (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .ideal else .senderLeaky))
      (batchOTFunctionality 1 (ZMod 2)) S := by
  rintro ⟨S, hS⟩
  let m₀ : Fin 1 → Bool → ZMod 2 := fun _ bit => if bit then 0 else 0
  let m₁ : Fin 1 → Bool → ZMod 2 := fun _ bit => if bit then 1 else 0
  have hideal :
      ProbComp.eval
          (idealJoint (batchOTFunctionality 1 (ZMod 2)) {1} (S {1}) (scOfRCInput m₀)) =
        ProbComp.eval
          (idealJoint (batchOTFunctionality 1 (ZMod 2)) {1} (S {1}) (scOfRCInput m₁)) := by
    have hx :
        ({1} : Finset (Fin 2)).restrict (scOfRCInput m₀) =
          ({1} : Finset (Fin 2)).restrict (scOfRCInput m₁) := by
      funext ⟨i, hi⟩
      fin_cases i
      · exact absurd hi (by decide)
      · rfl
    have hout : batchOTAnswer (scOfRCInput m₀) = batchOTAnswer (scOfRCInput m₁) := by
      funext s
      fin_cases s <;> rfl
    simp only [idealJoint, batchOTFunctionality, Functionality.ofDeterministic, pure_bind,
      hx, hout]
  have hreal :
      (scOfRCProtocol 1 (ZMod 2)).realJoint
          (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .ideal else .senderLeaky)) {1}
          (scOfRCInput m₀) =
        (scOfRCProtocol 1 (ZMod 2)).realJoint
          (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .ideal else .senderLeaky)) {1}
          (scOfRCInput m₁) := by
    rw [← hS {1} (scOfRCInput m₀), ← hS {1} (scOfRCInput m₁), hideal]
  have hmem0 : ∃ y, y ∈ (((scOfRCProtocol 1 (ZMod 2)).realJoint
      (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .ideal else .senderLeaky)) {1}
      (scOfRCInput m₀)).map (scOfRCExtractUnchosen ∘ Prod.fst)).support :=
    PMF.support_nonempty _
  obtain ⟨y, hy0⟩ := hmem0
  have hy1 : y ∈ (((scOfRCProtocol 1 (ZMod 2)).realJoint
      (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .ideal else .senderLeaky)) {1}
      (scOfRCInput m₁)).map (scOfRCExtractUnchosen ∘ Prod.fst)).support := by
    rw [← hreal]
    exact hy0
  have h0eq : y = some (0 : ZMod 2) := scOfRC_extractUnchosen m₀ y hy0
  have h1eq : y = some (1 : ZMod 2) := scOfRC_extractUnchosen m₁ y hy1
  have hcontra : (some (0 : ZMod 2)) = some 1 := h0eq.symm.trans h1eq
  exact absurd hcontra (by decide)

end Cslib.Crypto.Protocols.MPC
