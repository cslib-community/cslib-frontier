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
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Information-Theoretic 1-out-of-2 Oblivious Transfer Combiners

This module formalizes semi-honest information-theoretic oblivious transfer (OT) combiners in the
`Cslib.Crypto.Protocols.MPC` hybrid-oracle framework over `batchOTFunctionality k R`:

## Main definitions

* `OTLeakage`, `OTLeakage.senderPrivate`, `OTLeakage.receiverPrivate`, `leakyBatchOTSpec`,
  `candidateOTAnswer`, `otBehaviorWorld`: leaky candidate `k`-parallel 1-out-of-2 OT oracle
  interface where each candidate `op : Op` returns correct chosen messages while optionally
  leaking choice bits (`receiverLeaky`), full sender tables (`senderLeaky`), or both (`bothLeaky`).
* `unleakOTProtocol`, `unleakOTSim`: single-call wrapper stripping the leakage fields to realize
  `batchOTFunctionality k R`.
* `senderOTCombiner`, `senderBatchOTCombiner`, `scLeakage`, `senderOTCombinerSim`:
  `(1, 2)`-sender-privacy combiner via additive message splitting `m = r + (m - r)`.
* `ReceiverOTSenderCoins`, `receiverOTCombiner`, `receiverBatchOTCombiner`, `rcLeakage`,
  `receiverOTCombinerSim`: `(1, 2)`-receiver-privacy combiner over any finite additive commutative
  group `R` via choice-bit splitting `c = xor b₀ b₁` and a 4-entry masked table.
* `robust23OTBatchProtocol`, `AtMostOneFaulty`: `(2, 3)`-robust OT combiner tolerating up to one
  arbitrary (`.senderLeaky`, `.receiverLeaky`, or `.bothLeaky`) candidate fault.
* `rcOfSCProtocol`, `scOfRCProtocol`: direct `2×2` compositions `RC(SC, SC)` and `SC(RC, RC)`.

## Main results

* `perfectSemiHonestPrivate_unleakOT`: baseline simulation lemma for `unleakOTProtocol`.
* `perfectSemiHonestPrivate_senderOTCombiner`, `perfectSemiHonestPrivate_senderBatchOTCombiner`:
  sender-privacy combiner security.
* `perfectSemiHonestPrivate_receiverOTCombiner`, `perfectSemiHonestPrivate_receiverBatchOTCombiner`:
  receiver-privacy combiner security.
* `perfectSemiHonestPrivate_robust23OTBatchProtocol`: full 4-coalition `PerfectSemiHonestPrivate`
  realizing `batchOTFunctionality k R` whenever `AtMostOneFaulty mode` holds.
* `rcOfSC_leaks_to_corrupt_sender`, `scOfRC_leaks_to_corrupt_receiver`,
  `senderBatchOTCombiner_leaks_to_corrupt_receiver`: counterexamples showing that
  `senderBatchOTCombiner` fails when neither candidate is sender-private and that the direct
  `2×2` compositions `rcOfSCProtocol` and `scOfRCProtocol` fail privacy when a faulty candidate
  leaks in the opposite direction.

## Scope

`OTLeakage` models functionally-correct passive/semi-honest candidate OT oracles under
`PerfectSemiHonestPrivate`: malicious/active output corruption, adaptive corruption, and
computational/PPT OT combiners are out of scope. No section or theorem numbers from the OT
combiner papers are claimed.

## References

* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.3.2 (Eq. 7.20, p. 640) and Section 7.5.2.1 (Theorem 7.5.7, pp. 702–703).
* D. Harnik, J. Kilian, M. Naor, O. Reingold, and A. Rosen, "On Robust Combiners for Oblivious
  Transfer", EUROCRYPT 2005.
* R. Meier, B. Przydatek, and J. Wullschleger, "Robust Combiners for Oblivious Transfer", TCC 2007.
-/

public section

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
@[expose] def OTLeakage.senderPrivate : OTLeakage → Bool
  | .ideal => true
  | .receiverLeaky => true
  | .senderLeaky => false
  | .bothLeaky => false

/-- Whether `mode` hides receiver choice bits from the sender (`slot 0`). -/
@[expose] def OTLeakage.receiverPrivate : OTLeakage → Bool
  | .ideal => true
  | .senderLeaky => true
  | .receiverLeaky => false
  | .bothLeaky => false

/-- Multi-oracle specification for candidate `k`-parallel 1-out-of-2 OT oracles indexed by
`op : Op`, returning optional choice-bit leakage to slot `0` and chosen outputs paired with
optional full-table leakage to slot `1`. -/
@[expose, reducible] def leakyBatchOTSpec (Op : Type) (k : ℕ) (L : Type) : MultiOracleSpec where
  Op := Op
  arity _ := 2
  Query _ := (batchOTSpec k L).Query ()
  Answer _ :=
    Fin.cases (Option (Fin k → Bool)) (fun _ => (Fin k → L) × Option (Fin k → Bool → L))

/-- Deterministic answer of a candidate OT oracle with leakage profile `mode`. -/
@[expose] def candidateOTAnswer {k : ℕ} {L : Type} (mode : OTLeakage)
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
@[expose] def otBehaviorWorld {Op : Type} (k : ℕ) (L : Type) (mode : Op → OTLeakage) :
    MultiOracleWorld (leakyBatchOTSpec Op k L) :=
  fun op q => pure (candidateOTAnswer (mode op) q)

/-- Single-round oracle schedule calling `op : Op` on parties `0` and `1`. -/
@[expose, reducible] def singleOTSchedule (Op : Type) (op : Op) (k : ℕ) (L : Type) :
    Schedule 2 (leakyBatchOTSpec Op k L) :=
  [Round.oracle op (Function.Embedding.refl (Fin 2))]

/-- Shared query adapter forwarding party `s`'s state across `Function.Embedding.refl (Fin 2)`. -/
@[expose] def singleOTQuery (k : ℕ) (L : Type) (s : Fin 2)
    (st : (batchOTSpec k L).Query () ((Function.Embedding.refl (Fin 2)) s) × Unit) :
    (batchOTSpec k L).Query () s :=
  let hrefl : (Function.Embedding.refl (Fin 2)) s = s := rfl
  hrefl ▸ st.fst

/-- Identity single-call wrapper passing queries straight through to candidate `op : Op`. -/
@[expose] def singleLeakyOTProtocol (Op : Type) (op : Op) (k : ℕ) (L : Type) :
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
private def singleLeakyOTSim (Op : Type) (op : Op) (k : ℕ) (L : Type) (I : Finset (Fin 2)) :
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

private theorem singleOT_view_ext {Op : Type} {op : Op} {k : ℕ} {L : Type}
    (mode : Op → OTLeakage) (x : (s : Fin 2) → (batchOTSpec k L).Query () s)
    {Out : Fin 2 → Type}
    (outf : (i : Fin 2) →
      PartyView ((batchOTSpec k L).Query ()) (fun _ => Unit) (singleOTSchedule Op op k L) i →
      Out i)
    (ansf : (i : Fin 2) → Out i)
    (hans : ∀ i : Fin 2,
      outf i ⟨x i, (), ((fun s (hs : (Function.Embedding.refl (Fin 2)) s = i) =>
        Eq.rec (motive := fun x _ => (Function.Embedding.refl (Fin 2)) s = x →
          (leakyBatchOTSpec Op k L).Answer op s)
          (fun _ => candidateOTAnswer (mode op) x s) hs hs :
        (Round.oracle (m := 2) (spec := leakyBatchOTSpec Op k L) op
          (Function.Embedding.refl (Fin 2))).Received i), ())⟩ = ansf i) :
    (fun i : Fin 2 =>
        (⟨x i, (),
          (Round.deliverOracle (m := 2) (spec := leakyBatchOTSpec Op k L) (op := op)
            (Function.Embedding.refl (Fin 2))
            (candidateOTAnswer (mode op)
              (fun s => x ((Function.Embedding.refl (Fin 2)) s))) i,
           ())⟩ :
          PartyView ((batchOTSpec k L).Query ()) (fun _ => Unit)
            (singleOTSchedule Op op k L) i),
      fun i : Fin 2 =>
        outf i ⟨x i, (),
          (Round.deliverOracle (m := 2) (spec := leakyBatchOTSpec Op k L) (op := op)
            (Function.Embedding.refl (Fin 2))
            (candidateOTAnswer (mode op)
              (fun s => x ((Function.Embedding.refl (Fin 2)) s))) i,
           ())⟩) =
      (fun i : Fin 2 =>
        (⟨x i, (),
          ((fun s (hs : (Function.Embedding.refl (Fin 2)) s = i) =>
            Eq.rec (motive := fun x _ => (Function.Embedding.refl (Fin 2)) s = x →
              (leakyBatchOTSpec Op k L).Answer op s)
              (fun _ => candidateOTAnswer (mode op) x s) hs hs :
            (Round.oracle (m := 2) (spec := leakyBatchOTSpec Op k L) op
              (Function.Embedding.refl (Fin 2))).Received i),
           ())⟩ :
          PartyView ((batchOTSpec k L).Query ()) (fun _ => Unit)
            (singleOTSchedule Op op k L) i),
       ansf) := by
  have hrecv (i : Fin 2) :
      (Round.deliverOracle (m := 2) (spec := leakyBatchOTSpec Op k L) (op := op)
        (Function.Embedding.refl (Fin 2))
        (candidateOTAnswer (mode op)
          (fun s => x ((Function.Embedding.refl (Fin 2)) s))) i :
        (Round.oracle (m := 2) (spec := leakyBatchOTSpec Op k L) op
          (Function.Embedding.refl (Fin 2))).Received i) =
        fun s (hs : (Function.Embedding.refl (Fin 2)) s = i) =>
          Eq.rec (motive := fun x _ => (Function.Embedding.refl (Fin 2)) s = x →
            (leakyBatchOTSpec Op k L).Answer op s)
            (fun _ => candidateOTAnswer (mode op) x s) hs hs := by
    refine Round.received_oracle_ext fun s hs => ?_
    subst hs
    rfl
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · exact PartyView.ext rfl rfl (Prod.ext (hrecv i) rfl)
  · have hview :
        (⟨x i, (),
          (Round.deliverOracle (m := 2) (spec := leakyBatchOTSpec Op k L) (op := op)
            (Function.Embedding.refl (Fin 2))
            (candidateOTAnswer (mode op)
              (fun s => x ((Function.Embedding.refl (Fin 2)) s))) i,
           ())⟩ :
          PartyView ((batchOTSpec k L).Query ()) (fun _ => Unit)
            (singleOTSchedule Op op k L) i) =
          ⟨x i, (), ((fun s (hs : (Function.Embedding.refl (Fin 2)) s = i) =>
            Eq.rec (motive := fun x _ => (Function.Embedding.refl (Fin 2)) s = x →
              (leakyBatchOTSpec Op k L).Answer op s)
              (fun _ => candidateOTAnswer (mode op) x s) hs hs :
            (Round.oracle (m := 2) (spec := leakyBatchOTSpec Op k L) op
              (Function.Embedding.refl (Fin 2))).Received i), ())⟩ :=
      PartyView.ext rfl rfl (Prod.ext (hrecv i) rfl)
    exact (congrArg (outf i) hview).trans (hans i)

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
  refine congrArg PMF.pure (singleOT_view_ext mode x _ _ fun i => ?_)
  fin_cases i <;> rfl

/-- `singleLeakyOTProtocol Op op k L` trivially realizes `otBehaviorWorld k L mode op`. -/
private theorem perfectSemiHonestPrivate_singleLeakyOT (Op : Type) (op : Op) (k : ℕ) (L : Type)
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
@[expose] def unleakOTProtocol (Op : Type) (op : Op) (k : ℕ) (L : Type) :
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
@[expose] def unleakOTSim (Op : Type) (op : Op) (k : ℕ) (L : Type) (I : Finset (Fin 2)) :
    CoalitionSimulator (singleOTSchedule Op op k L)
      ((batchOTSpec k L).Query ()) (fun _ => Unit) ((batchOTSpec k L).Answer ()) I :=
  fun xI yI =>
    pure fun i =>
      match i with
      | ⟨⟨0, _⟩, h0⟩ =>
        ⟨xI ⟨0, h0⟩, (),
          (fun s (hs : Function.Embedding.refl (Fin 2) s = 0) =>
            cast (congrArg ((leakyBatchOTSpec Op k L).Answer op) hs.symm)
              (none : (leakyBatchOTSpec Op k L).Answer op 0), ())⟩
      | ⟨⟨1, _⟩, h1⟩ =>
        ⟨xI ⟨1, h1⟩, (),
          (fun s (hs : Function.Embedding.refl (Fin 2) s = 1) =>
            cast (congrArg ((leakyBatchOTSpec Op k L).Answer op) hs.symm)
              ((yI ⟨1, h1⟩, none) : (leakyBatchOTSpec Op k L).Answer op 1), ())⟩

/-- Exact joint view-and-output evaluation of `unleakOTProtocol` under `otBehaviorWorld`. -/
theorem evalWith_unleakOTProtocol (Op : Type) (op : Op) (k : ℕ) (L : Type)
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
  refine congrArg PMF.pure (singleOT_view_ext mode x _ _ fun i => ?_)
  fin_cases i <;> rfl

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

/-! ### 2. (1, 2)-Sender-Privacy OT Combiner -/

/-- Effective leakage of `senderOTCombiner` on two candidate leakage profiles `a, b` when at
least one is sender-private: sender-privacy is always preserved, while receiver-privacy holds iff
both `a` and `b` are receiver-private. -/
@[expose] def scLeakage (a b : OTLeakage) : OTLeakage :=
  if a.receiverPrivate && b.receiverPrivate then .ideal else .receiverLeaky

theorem scLeakage_senderPrivate (a b : OTLeakage) : (scLeakage a b).senderPrivate = true := by
  unfold scLeakage
  cases a.receiverPrivate <;> cases b.receiverPrivate <;> rfl

theorem scLeakage_eq_ideal_iff (a b : OTLeakage) :
    scLeakage a b = .ideal ↔ a.receiverPrivate = true ∧ b.receiverPrivate = true := by
  unfold scLeakage
  cases ha : a.receiverPrivate <;> cases hb : b.receiverPrivate <;> simp

/-- Synchronous schedule of `senderOTCombiner`: call `op₀` then call `op₁`. -/
@[expose, reducible] def senderOTSchedule (Op : Type) (op₀ op₁ : Op) (k : ℕ) (L : Type) :
    Schedule 2 (leakyBatchOTSpec Op k L) :=
  [ .oracle op₀ (Function.Embedding.refl (Fin 2)),
    .oracle op₁ (Function.Embedding.refl (Fin 2)) ]

/-- Party coin type family for `senderOTCombiner`: sender `0` samples an additive split mask
`r : Fin k → Bool → R`, receiver `1` is deterministic. -/
@[expose, reducible] def senderOTCoins (k : ℕ) (R : Type) : Fin 2 → Type
  | ⟨0, _⟩ => Fin k → Bool → R
  | ⟨1, _⟩ => Unit

/-- Round-0 query map for `senderOTCombiner`: sender queries `op₀` on its pad `r`. -/
@[expose] def senderOTQuery0 (k : ℕ) (R : Type) (s : Fin 2)
    (st : (batchOTSpec k R).Query () ((Function.Embedding.refl (Fin 2)) s) ×
      senderOTCoins k R ((Function.Embedding.refl (Fin 2)) s)) :
    (batchOTSpec k R).Query () s :=
  let hrefl : (Function.Embedding.refl (Fin 2)) s = s := rfl
  match s, hrefl ▸ st with
  | ⟨0, _⟩, (_, r) => r
  | ⟨1, _⟩, (c, _) => c

/-- Round-1 query map for `senderOTCombiner`: sender queries `op₁` on `m - r`. -/
@[expose] def senderOTQuery1 {Op : Type} (op₀ : Op) (k : ℕ) (R : Type) [AddCommGroup R]
    (s : Fin 2)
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
@[expose] def senderOTDone {Op : Type} (op₀ op₁ : Op) (k : ℕ) (R : Type) [AddCommGroup R] :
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
@[expose] def senderOTSteps (Op : Type) (op₀ op₁ : Op) (k : ℕ) (R : Type) [AddCommGroup R] :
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
@[expose] noncomputable def senderOTCombiner (Op : Type) (op₀ op₁ : Op) (k : ℕ) (R : Type)
    [AddCommGroup R] [Fintype R] :
    Protocol 2 (leakyBatchOTSpec Op k R) (senderOTSchedule Op op₀ op₁ k R)
      ((batchOTSpec k R).Query ()) (senderOTCoins k R)
      ((leakyBatchOTSpec Unit k R).Answer ()) where
  sampleCoins
    | ⟨0, _⟩ => ProbComp.uniform (Fin k → Bool → R)
    | ⟨1, _⟩ => pure ()
  steps := senderOTSteps Op op₀ op₁ k R

/-- Sender's canonical `PartyView` in `senderOTCombiner` for pad `r` and slot-0 leakages
`l₀, l₁`. -/
@[expose] def senderOTView0 {Op : Type} {op₀ op₁ : Op} {k : ℕ} {R : Type} [AddCommGroup R]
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

/-- Receiver's canonical `PartyView` in `senderOTCombiner` for chosen outputs `z₀, z₁` and
optional slot-1 sender-table leakages `ml₀, ml₁`. -/
@[expose] def senderOTView1 {Op : Type} {op₀ op₁ : Op} {k : ℕ} {R : Type}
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

private theorem deliverOracle_0_eq {Op : Type} {op : Op} {k : ℕ} {R : Type} [AddCommGroup R]
    (mode : OTLeakage) (q : (s : Fin 2) → (batchOTSpec k R).Query () s)
    (l : Option (Fin k → Bool))
    (hl : (candidateOTAnswer mode q 0 : Option (Fin k → Bool)) = l) :
    Round.deliverOracle (spec := leakyBatchOTSpec Op k R) (op := op)
        (Function.Embedding.refl (Fin 2)) (candidateOTAnswer mode q) 0 =
      Round.deliverOracle (spec := leakyBatchOTSpec Op k R) (op := op)
        (Function.Embedding.refl (Fin 2)) (Fin.cases l (fun _ => (fun _ => 0, none))) 0 :=
  Round.received_oracle_ext fun s hs => by
    fin_cases s
    · exact hl
    · have hcontra : (1 : ℕ) = 0 := congrArg Fin.val hs
      omega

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
      senderOTView0 m r l₀ l₁ :=
  PartyView.ext rfl rfl (Prod.ext (deliverOracle_0_eq mode₀ q₀ l₀ hl₀)
    (Prod.ext (deliverOracle_0_eq mode₁ q₁ l₁ hl₁) rfl))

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
  rw [OracleComp.pi_succ, OracleComp.pi_succ, OracleComp.pi_zero]
  simp only [senderOTCombiner, Fin.succ_zero_eq_one, pmf_norm, ProbComp.eval_uniform]
  refine PMF.map_congr_on_support _ _ _ fun r _ => ?_
  funext i
  fin_cases i <;> rfl

/-- Exact joint view-and-output evaluation of `senderOTCombiner` under `otBehaviorWorld`. -/
theorem evalWith_senderOTCombiner (Op : Type) (op₀ op₁ : Op) (k : ℕ) (R : Type)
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
@[expose] noncomputable def senderOTCombinerSim (Op : Type) (op₀ op₁ : Op) (k : ℕ) (R : Type)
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
      refine PMF.map_congr_on_support _ _ _ fun r _ => funext fun ⟨i, hi⟩ => by fin_cases i <;> rfl
    · -- Coalition `{0}`
      rw [evalWith_senderOTCombiner, PMF.map_comp]
      simp only [senderOTCombinerSim, h0, ↓reduceDIte, h1, pmf_norm, ProbComp.eval_uniform,
        bind_pure_comp]
      refine PMF.map_congr_on_support _ _ _ fun r _ => funext fun ⟨i, hi⟩ => by
        fin_cases i
        · cases hr0 : (mode op₀).receiverPrivate <;> cases hr1 : (mode op₁).receiverPrivate <;>
            simp only [Finset.restrict, candidateOTAnswer_0, scLeakage, hr0, hr1,
              Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte] <;> rfl
        · exact absurd hi h1
    · -- Coalition `{1}`
      rw [evalWith_senderOTCombiner, PMF.map_comp]
      by_cases hsp0 : (mode op₀).senderPrivate = true
      · let m : Fin k → Bool → R := x 0
        simp only [senderOTCombinerSim, h0, ↓reduceDIte, h1, hsp0, ↓reduceIte, pmf_norm,
          ProbComp.eval_uniform, bind_pure_comp]
        relabel_uniform ← (fun r : Fin k → Bool → R => m - r) with r
        funext ⟨i, hi⟩
        fin_cases i
        · exact absurd hi h0
        · simp only [Finset.restrict, candidateOTAnswer_1, scLeakage_senderPrivate, ↓reduceIte]
          rw [show (fun j => x 0 j (x 1 j) - (m - r) j (x 1 j)) = fun j => r j (x 1 j) from
            funext fun j => sub_sub_cancel _ _]
          rfl
      · have hsp1 : (mode op₁).senderPrivate = true := hsp.resolve_left hsp0
        simp only [senderOTCombinerSim, h0, ↓reduceDIte, h1, hsp0, Bool.false_eq_true,
          ↓reduceIte, pmf_norm, ProbComp.eval_uniform, bind_pure_comp]
        refine PMF.map_congr_on_support _ _ _ fun r _ => funext fun ⟨i, hi⟩ => by
          fin_cases i
          · exact absurd hi h0
          · simp only [Finset.restrict, candidateOTAnswer_1, scLeakage_senderPrivate, hsp1,
              ↓reduceIte]
            rfl
    · -- Coalition `∅`
      rw [evalWith_senderOTCombiner, PMF.map_comp]
      simp only [senderOTCombinerSim, h0, ↓reduceDIte, h1, ProbComp.eval_pure]
      refine ((PMF.map_congr_on_support _ _ (Function.const _ _) fun r _ =>
        funext fun ⟨i, hi⟩ => by
          fin_cases i <;> [exact absurd hi h0; exact absurd hi h1]).trans
        (PMF.map_const _ _)).symm
  · intro x r hr
    rw [evalWith_senderOTCombiner] at hr
    supp_cases hr with ⟨_, -, rfl⟩
    rfl

/-- Composed `(1, 2)`-sender-privacy combiner realizing `batchOTFunctionality k R`. -/
@[expose] noncomputable def senderBatchOTCombiner (Op : Type) (op₀ op₁ : Op) (k : ℕ) (R : Type)
    [AddCommGroup R] [Fintype R] :
    Protocol 2 (leakyBatchOTSpec Op k R)
      (Schedule.compose (fun _ => senderOTSchedule Op op₀ op₁ k R)
        (singleOTSchedule Unit () k R))
      ((batchOTSpec k R).Query ())
      (Schedule.ComposedCoins (fun _ => senderOTCoins k R) (fun _ => Unit)
        (singleOTSchedule Unit () k R))
      ((batchOTSpec k R).Answer ()) :=
  (unleakOTProtocol Unit () k R).compose (fun _ => senderOTCombiner Op op₀ op₁ k R)

/-- When at least one candidate is sender-private AND both are receiver-private,
`senderBatchOTCombiner` is fully `PerfectSemiHonestPrivate` for `batchOTFunctionality k R`. -/
theorem perfectSemiHonestPrivate_senderBatchOTCombiner (Op : Type) (op₀ op₁ : Op)
    (k : ℕ) (R : Type) [AddCommGroup R] [Fintype R] (mode : Op → OTLeakage)
    (hsp : (mode op₀).senderPrivate = true ∨ (mode op₁).senderPrivate = true)
    (hrp0 : (mode op₀).receiverPrivate = true) (hrp1 : (mode op₁).receiverPrivate = true) :
    PerfectSemiHonestPrivate (senderBatchOTCombiner Op op₀ op₁ k R) (otBehaviorWorld k R mode)
      (batchOTFunctionality k R)
      (fun I => composeSim (unleakOTProtocol Unit () k R) (unleakOTSim Unit () k R I)
        (fun _ => senderOTCombinerSim Op op₀ op₁ k R (mode op₀) (mode op₁))) :=
  PerfectSemiHonestPrivate.compose
    (perfectSemiHonestPrivate_unleakOT Unit () k R (fun _ => scLeakage (mode op₀) (mode op₁))
      ((scLeakage_eq_ideal_iff _ _).mpr ⟨hrp0, hrp1⟩))
    (fun _ => perfectSemiHonestPrivate_senderOTCombiner Op op₀ op₁ k R mode hsp)

/-! ### 3. (1, 2)-Receiver-Privacy OT Combiner -/

/-- Effective leakage of `receiverOTCombiner` on two candidate leakage profiles `a, b` when both
are sender-private: sender-privacy is always preserved, while receiver-privacy holds iff at least
one of `a` or `b` is receiver-private. -/
@[expose] def rcLeakage (a b : OTLeakage) : OTLeakage :=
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
@[expose, reducible] def receiverOTSchedule (Op : Type) (op₀ op₁ : Op) (k : ℕ) (L : Type) :
    Schedule 2 (leakyBatchOTSpec Op k L) :=
  [ .oracle op₀ (Function.Embedding.refl (Fin 2)),
    .oracle op₀ (Function.Embedding.refl (Fin 2)),
    .oracle op₁ (Function.Embedding.refl (Fin 2)),
    .message 0 1 (Bool → Bool → Fin k → L) ]

/-- Sender `0`'s three independent additive pad tables `(r₀₀, r₀₁, t)` for
`receiverOTCombiner`. -/
@[ext] structure ReceiverOTSenderCoins (k : ℕ) (R : Type) where
  /-- Mask table for choice bit `0` in the first `op₀` call. -/
  r₀₀ : Fin k → Bool → R
  /-- Mask table for choice bit `1` in the second `op₀` call. -/
  r₀₁ : Fin k → Bool → R
  /-- Mask table for the third call `op₁` on masked bit `b₁ = c ⊕ b₀`. -/
  t : Fin k → Bool → R

noncomputable instance {k : ℕ} {R : Type} [Fintype R] : Fintype (ReceiverOTSenderCoins k R) :=
  Fintype.ofEquiv ((Fin k → Bool → R) × (Fin k → Bool → R) × (Fin k → Bool → R))
    { toFun := fun (r₀₀, r₀₁, t) => ⟨r₀₀, r₀₁, t⟩
      invFun := fun s => (s.r₀₀, s.r₀₁, s.t)
      left_inv := fun (_, _, _) => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

instance {k : ℕ} {R : Type} [Nonempty R] : Nonempty (ReceiverOTSenderCoins k R) :=
  ⟨⟨fun _ _ => Classical.arbitrary R, fun _ _ => Classical.arbitrary R,
    fun _ _ => Classical.arbitrary R⟩⟩

/-- Party coin type family for `receiverOTCombiner`: sender `0` samples `ReceiverOTSenderCoins`,
and receiver `1` samples one masking bit vector `b₀ : Fin k → Bool`. -/
@[expose, reducible] def receiverOTCoins (k : ℕ) (R : Type) : Fin 2 → Type
  | ⟨0, _⟩ => ReceiverOTSenderCoins k R
  | ⟨1, _⟩ => Fin k → Bool

/-- Masked 4-entry garbled OT lookup table sent from sender to receiver in
`receiverOTCombiner`. -/
@[expose] def receiverOTMaskTable {k : ℕ} {R : Type} [AddCommGroup R]
    (m r₀₀ r₀₁ t : Fin k → Bool → R) : Bool → Bool → Fin k → R :=
  fun u₀ u₁ j => m j (xor u₀ u₁) + (if u₁ then r₀₁ j u₀ else r₀₀ j u₀) + t j u₁

/-- Round-0 query map for `receiverOTCombiner`: sender queries `op₀` on `r₀₀` and receiver queries
on `b₀`. -/
@[expose] def receiverOTQuery0 (k : ℕ) (R : Type) (s : Fin 2)
    (st : (batchOTSpec k R).Query () ((Function.Embedding.refl (Fin 2)) s) ×
      receiverOTCoins k R ((Function.Embedding.refl (Fin 2)) s)) :
    (batchOTSpec k R).Query () s :=
  let hrefl : (Function.Embedding.refl (Fin 2)) s = s := rfl
  match s, hrefl ▸ st with
  | ⟨0, _⟩, (_, pads) => pads.r₀₀
  | ⟨1, _⟩, (_, b₀) => b₀

/-- Round-1 query map for `receiverOTCombiner`: sender queries `op₀` on `r₀₁` and receiver queries
on `b₀`. -/
@[expose] def receiverOTQuery1 {Op : Type} (op₀ : Op) (k : ℕ) (R : Type) (s : Fin 2)
    (st : ((batchOTSpec k R).Query () ((Function.Embedding.refl (Fin 2)) s) ×
      receiverOTCoins k R ((Function.Embedding.refl (Fin 2)) s)) ×
      (Round.oracle (m := 2) (spec := leakyBatchOTSpec Op k R) op₀
        (Function.Embedding.refl (Fin 2))).Received ((Function.Embedding.refl (Fin 2)) s)) :
    (batchOTSpec k R).Query () s :=
  let hrefl : (Function.Embedding.refl (Fin 2)) s = s := rfl
  match s, hrefl ▸ st with
  | ⟨0, _⟩, ((_, pads), _) => pads.r₀₁
  | ⟨1, _⟩, ((_, b₀), _) => b₀

/-- Round-2 query map for `receiverOTCombiner`: sender queries `op₁` on `t` and receiver queries on
`c ⊕ b₀`. -/
@[expose] def receiverOTQuery2 {Op : Type} (op₀ : Op) (k : ℕ) (R : Type) (s : Fin 2)
    (st : (((batchOTSpec k R).Query () ((Function.Embedding.refl (Fin 2)) s) ×
      receiverOTCoins k R ((Function.Embedding.refl (Fin 2)) s)) ×
      (Round.oracle (m := 2) (spec := leakyBatchOTSpec Op k R) op₀
        (Function.Embedding.refl (Fin 2))).Received ((Function.Embedding.refl (Fin 2)) s)) ×
      (Round.oracle (m := 2) (spec := leakyBatchOTSpec Op k R) op₀
        (Function.Embedding.refl (Fin 2))).Received ((Function.Embedding.refl (Fin 2)) s)) :
    (batchOTSpec k R).Query () s :=
  let hrefl : (Function.Embedding.refl (Fin 2)) s = s := rfl
  match s, hrefl ▸ st with
  | ⟨0, _⟩, (((_, pads), _), _) => pads.t
  | ⟨1, _⟩, (((c, b₀), _), _) => fun j => xor (c j) (b₀ j)

/-- Output map for `receiverOTCombiner`: receiver unmasks the selected table entry. -/
@[expose] def receiverOTDone {Op : Type} (op₀ op₁ : Op) (k : ℕ) (R : Type) [AddCommGroup R] :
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
@[expose] def receiverOTSteps (Op : Type) (op₀ op₁ : Op) (k : ℕ) (R : Type) [AddCommGroup R] :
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
            let (m, pads) := stInit
            receiverOTMaskTable m pads.r₀₀ pads.r₀₁ pads.t)
          (Steps.done (receiverOTDone op₀ op₁ k R)))))

/-- (1, 2)-Receiver-privacy OT combiner over `leakyBatchOTSpec Op k R` for any finite additive
commutative group `R`. -/
@[expose] noncomputable def receiverOTCombiner (Op : Type) (op₀ op₁ : Op) (k : ℕ) (R : Type)
    [AddCommGroup R] [Fintype R] :
    Protocol 2 (leakyBatchOTSpec Op k R) (receiverOTSchedule Op op₀ op₁ k R)
      ((batchOTSpec k R).Query ()) (receiverOTCoins k R)
      ((leakyBatchOTSpec Unit k R).Answer ()) where
  sampleCoins
    | ⟨0, _⟩ => ProbComp.uniform (ReceiverOTSenderCoins k R)
    | ⟨1, _⟩ => ProbComp.uniform (Fin k → Bool)
  steps := receiverOTSteps Op op₀ op₁ k R

/-- Sender's canonical `PartyView` in `receiverOTCombiner` for pads `pads` and slot-0 leakages
`l₀, l'₀, l₁`. -/
@[expose] def receiverOTView0 {Op : Type} {op₀ op₁ : Op} {k : ℕ} {R : Type} [AddCommGroup R]
    (m : (batchOTSpec k R).Query () 0) (pads : ReceiverOTSenderCoins k R)
    (l₀ l'₀ l₁ : Option (Fin k → Bool)) :
    PartyView ((batchOTSpec k R).Query ()) (receiverOTCoins k R)
      (receiverOTSchedule Op op₀ op₁ k R) 0 where
  input := m
  coins := pads
  received :=
    (Round.deliverOracle (spec := leakyBatchOTSpec Op k R) (op := op₀)
      (Function.Embedding.refl (Fin 2)) (Fin.cases l₀ (fun _ => (fun _ => 0, none))) 0,
     (Round.deliverOracle (spec := leakyBatchOTSpec Op k R) (op := op₀)
      (Function.Embedding.refl (Fin 2)) (Fin.cases l'₀ (fun _ => (fun _ => 0, none))) 0,
     (Round.deliverOracle (spec := leakyBatchOTSpec Op k R) (op := op₁)
      (Function.Embedding.refl (Fin 2)) (Fin.cases l₁ (fun _ => (fun _ => 0, none))) 0,
     (Round.deliverMessage (spec := leakyBatchOTSpec Op k R) (sender := 0) (receiver := 1)
        (fun _ _ _ => 0) 0, ()))))

/-- Receiver's canonical `PartyView` in `receiverOTCombiner` for split bit `b₀`, received words
`z₀₀, z₀₁, z₁`, and masked table `table`. -/
@[expose] def receiverOTView1 {Op : Type} {op₀ op₁ : Op} {k : ℕ} {R : Type}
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
    (m : (batchOTSpec k R).Query () 0) (pads : ReceiverOTSenderCoins k R) (mode₀ mode₁ : OTLeakage)
    (qA0 qA1 qB : (s : Fin 2) → (batchOTSpec k R).Query () s)
    (table : Bool → Bool → Fin k → R)
    (l₀ l'₀ l₁ : Option (Fin k → Bool))
    (hl₀ : (candidateOTAnswer mode₀ qA0 0 : Option (Fin k → Bool)) = l₀)
    (hl'₀ : (candidateOTAnswer mode₀ qA1 0 : Option (Fin k → Bool)) = l'₀)
    (hl₁ : (candidateOTAnswer mode₁ qB 0 : Option (Fin k → Bool)) = l₁) :
    PartyView.mk (sc := receiverOTSchedule Op op₀ op₁ k R) m pads
        (Round.deliverOracle (spec := leakyBatchOTSpec Op k R) (op := op₀)
          (Function.Embedding.refl (Fin 2)) (candidateOTAnswer mode₀ qA0) 0,
         (Round.deliverOracle (spec := leakyBatchOTSpec Op k R) (op := op₀)
          (Function.Embedding.refl (Fin 2)) (candidateOTAnswer mode₀ qA1) 0,
         (Round.deliverOracle (spec := leakyBatchOTSpec Op k R) (op := op₁)
          (Function.Embedding.refl (Fin 2)) (candidateOTAnswer mode₁ qB) 0,
         (Round.deliverMessage (spec := leakyBatchOTSpec Op k R) (sender := 0) (receiver := 1)
            table 0, ())))) =
      receiverOTView0 m pads l₀ l'₀ l₁ :=
  PartyView.ext rfl rfl (Prod.ext (deliverOracle_0_eq mode₀ qA0 l₀ hl₀)
    (Prod.ext (deliverOracle_0_eq mode₀ qA1 l'₀ hl'₀)
      (Prod.ext (deliverOracle_0_eq mode₁ qB l₁ hl₁)
        (Prod.ext (Round.received_message_eq_of_ne (by decide : (0 : Fin 2) ≠ 1) _ _) rfl))))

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
      (PMF.uniformOfFintype (ReceiverOTSenderCoins k R × (Fin k → Bool))).map
        (fun p (i : Fin 2) => match i with | ⟨0, _⟩ => p.fst | ⟨1, _⟩ => p.snd) := by
  rw [OracleComp.pi_succ, OracleComp.pi_succ, OracleComp.pi_zero]
  simp only [receiverOTCombiner, Fin.succ_zero_eq_one, pmf_norm, ProbComp.eval_uniform]
  relabel_uniform (Equiv.refl (ReceiverOTSenderCoins k R × (Fin k → Bool))) with ab
  exact congrArg PMF.pure (funext fun i => by fin_cases i <;> rfl)

/-- Exact joint view-and-output evaluation of `receiverOTCombiner` under `otBehaviorWorld`
when both candidates are sender-private. -/
theorem evalWith_receiverOTCombiner (Op : Type) (op₀ op₁ : Op) (k : ℕ) (R : Type)
    [AddCommGroup R] [Fintype R] (mode : Op → OTLeakage)
    (hsp0 : (mode op₀).senderPrivate = true) (hsp1 : (mode op₁).senderPrivate = true)
    (x : (s : Fin 2) → (batchOTSpec k R).Query () s) :
    (receiverOTCombiner Op op₀ op₁ k R).evalWith (otBehaviorWorld k R mode) x =
      (PMF.uniformOfFintype (ReceiverOTSenderCoins k R × (Fin k → Bool))).map fun p =>
        let m : Fin k → Bool → R := x 0
        let c : Fin k → Bool := x 1
        let pads := p.fst
        let b₀ := p.snd
        let b₁ : Fin k → Bool := fun j => xor (c j) (b₀ j)
        let l₀ : Option (Fin k → Bool) := if (mode op₀).receiverPrivate then none else some b₀
        let l₁ : Option (Fin k → Bool) := if (mode op₁).receiverPrivate then none else some b₁
        let z₀₀ : Fin k → R := fun j => pads.r₀₀ j (b₀ j)
        let z₀₁ : Fin k → R := fun j => pads.r₀₁ j (b₀ j)
        let z₁ : Fin k → R := fun j => pads.t j (b₁ j)
        let table := receiverOTMaskTable m pads.r₀₀ pads.r₀₁ pads.t
        let views : (i : Fin 2) → PartyView ((batchOTSpec k R).Query ())
            (receiverOTCoins k R) (receiverOTSchedule Op op₀ op₁ k R) i :=
          fun i => match i with
          | ⟨0, _⟩ => receiverOTView0 (x 0) pads l₀ l₀ l₁
          | ⟨1, _⟩ => receiverOTView1 (x 1) b₀ z₀₀ z₀₁ z₁ table
        (views, candidateOTAnswer (rcLeakage (mode op₀) (mode op₁)) x) := by
  rw [Protocol.evalWith_eq, eval_pi_receiverOTCoins, PMF.bind_map]
  simp only [receiverOTCombiner, receiverOTSteps, receiverOTQuery0, receiverOTQuery1,
    receiverOTQuery2, otBehaviorWorld, Steps.evalWith_oracle,
    Steps.evalWith_message, Steps.evalWith_done, pmf_norm, ProbComp.eval_pure,
    PMF.pure_bind, PMF.pure_map]
  refine PMF.map_congr_on_support _ _ _ fun p _ => ?_
  rcases p with ⟨pads, b₀⟩
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases i
    · exact receiverOTView0_eq (x 0) pads (mode op₀) (mode op₁) _ _ _ _ _ _ _ rfl rfl rfl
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
      change receiverOTMaskTable (x 0) pads.r₀₀ pads.r₀₁ pads.t (b₀ j) (xor (x 1 j) (b₀ j)) j -
          (if xor (x 1 j) (b₀ j) then pads.r₀₁ j (b₀ j) else pads.r₀₀ j (b₀ j)) -
          pads.t j (xor (x 1 j) (b₀ j)) =
        x 0 j (x 1 j)
      simp only [receiverOTMaskTable, hxor]
      abel

/-- Coalition simulator for `receiverOTCombiner` parameterized by candidate leakages `mode₀, mode₁`.
-/
@[expose] noncomputable def receiverOTCombinerSim (Op : Type) (op₀ op₁ : Op) (k : ℕ) (R : Type)
    [AddCommGroup R] [Fintype R] (mode₀ mode₁ : OTLeakage) (I : Finset (Fin 2)) :
    CoalitionSimulator (receiverOTSchedule Op op₀ op₁ k R) ((batchOTSpec k R).Query ())
      (receiverOTCoins k R) ((leakyBatchOTSpec Unit k R).Answer ()) I :=
  fun xI yI =>
    if h0 : (0 : Fin 2) ∈ I then
      if h1 : (1 : Fin 2) ∈ I then do
        let pads ← ProbComp.uniform (ReceiverOTSenderCoins k R)
        let b₀ ← ProbComp.uniform (Fin k → Bool)
        let m : Fin k → Bool → R := xI ⟨0, h0⟩
        let c : Fin k → Bool := xI ⟨1, h1⟩
        let b₁ : Fin k → Bool := fun j => xor (c j) (b₀ j)
        let l₀ : Option (Fin k → Bool) := if mode₀.receiverPrivate then none else some b₀
        let l₁ : Option (Fin k → Bool) := if mode₁.receiverPrivate then none else some b₁
        return fun i =>
          match i with
          | ⟨⟨0, _⟩, _⟩ => receiverOTView0 (xI ⟨0, h0⟩) pads l₀ l₀ l₁
          | ⟨⟨1, _⟩, _⟩ => receiverOTView1 (xI ⟨1, h1⟩) b₀ (fun j => pads.r₀₀ j (b₀ j))
              (fun j => pads.r₀₁ j (b₀ j)) (fun j => pads.t j (b₁ j))
              (receiverOTMaskTable m pads.r₀₀ pads.r₀₁ pads.t)
      else do
        let pads ← ProbComp.uniform (ReceiverOTSenderCoins k R)
        let b ← ProbComp.uniform (Fin k → Bool)
        let m := xI ⟨0, h0⟩
        if mode₀.receiverPrivate then
          let l₁ : Option (Fin k → Bool) := if mode₁.receiverPrivate then none else some b
          return fun i =>
            match i with
            | ⟨⟨0, _⟩, _⟩ => receiverOTView0 m pads none none l₁
            | ⟨⟨1, _⟩, hi1⟩ => absurd hi1 h1
        else if mode₁.receiverPrivate then
          return fun i =>
            match i with
            | ⟨⟨0, _⟩, _⟩ => receiverOTView0 m pads (some b) (some b) none
            | ⟨⟨1, _⟩, hi1⟩ => absurd hi1 h1
        else
          let b₁ : Fin k → Bool :=
            match yI ⟨0, h0⟩ with
            | some c => fun j => xor (c j) (b j)
            | none => b
          return fun i =>
            match i with
            | ⟨⟨0, _⟩, _⟩ => receiverOTView0 m pads (some b) (some b) (some b₁)
            | ⟨⟨1, _⟩, hi1⟩ => absurd hi1 h1
    else
      if h1 : (1 : Fin 2) ∈ I then do
        let pads ← ProbComp.uniform (ReceiverOTSenderCoins k R)
        let b₀ ← ProbComp.uniform (Fin k → Bool)
        let c : Fin k → Bool := xI ⟨1, h1⟩
        let z : Fin k → R := (yI ⟨1, h1⟩).fst
        let mSim : Fin k → Bool → R := fun j bit => if bit = c j then z j else 0
        let b₁ : Fin k → Bool := fun j => xor (c j) (b₀ j)
        return fun i =>
          match i with
          | ⟨⟨0, _⟩, hi0⟩ => absurd hi0 h0
          | ⟨⟨1, _⟩, _⟩ => receiverOTView1 (xI ⟨1, h1⟩) b₀ (fun j => pads.r₀₀ j (b₀ j))
              (fun j => pads.r₀₁ j (b₀ j)) (fun j => pads.t j (b₁ j))
              (receiverOTMaskTable mSim pads.r₀₀ pads.r₀₁ pads.t)
      else
        pure fun i =>
          match i with
          | ⟨⟨0, _⟩, hi0⟩ => absurd hi0 h0
          | ⟨⟨1, _⟩, hi1⟩ => absurd hi1 h1

private def receiverOTShift {k : ℕ} {R : Type} [AddCommGroup R]
    (c : Fin k → Bool) (δ : Fin k → R) (b₀ : Fin k → Bool) (s : ReceiverOTSenderCoins k R) :
    ReceiverOTSenderCoins k R where
  r₀₀ j bit :=
    if bit = !(b₀ j) then s.r₀₀ j bit + (if xor (c j) (b₀ j) then -(δ j) else δ j)
    else s.r₀₀ j bit
  r₀₁ j bit :=
    if bit = !(b₀ j) then s.r₀₁ j bit + (if xor (c j) (b₀ j) then δ j else -(δ j))
    else s.r₀₁ j bit
  t j bit :=
    if bit = !(xor (c j) (b₀ j)) then s.t j bit + δ j else s.t j bit

private def receiverOTShiftEquiv {k : ℕ} {R : Type} [AddCommGroup R]
    (m : Fin k → Bool → R) (c : Fin k → Bool) :
    (ReceiverOTSenderCoins k R × (Fin k → Bool)) ≃
      (ReceiverOTSenderCoins k R × (Fin k → Bool)) :=
  let δ : Fin k → R := fun j => m j (!(c j))
  { toFun := fun (s, b₀) => (receiverOTShift c δ b₀ s, b₀)
    invFun := fun (s, b₀) => (receiverOTShift c (-δ) b₀ s, b₀)
    left_inv := fun (s, b₀) => by
      ext j bit <;> dsimp only [receiverOTShift, Pi.neg_apply] <;> split_ifs <;> abel
    right_inv := fun (s, b₀) => by
      ext j bit <;> dsimp only [receiverOTShift, Pi.neg_apply] <;> split_ifs <;> abel }

private theorem receiverOTShift_chosen {k : ℕ} {R : Type} [AddCommGroup R]
    (c : Fin k → Bool) (δ : Fin k → R) (b₀ : Fin k → Bool) (s : ReceiverOTSenderCoins k R) :
    (fun j => (receiverOTShift c δ b₀ s).r₀₀ j (b₀ j)) = (fun j => s.r₀₀ j (b₀ j)) ∧
      (fun j => (receiverOTShift c δ b₀ s).r₀₁ j (b₀ j)) = (fun j => s.r₀₁ j (b₀ j)) ∧
      (fun j => (receiverOTShift c δ b₀ s).t j (xor (c j) (b₀ j))) =
        (fun j => s.t j (xor (c j) (b₀ j))) := by
  refine ⟨funext fun j => ?_, funext fun j => ?_, funext fun j => ?_⟩ <;>
    simp [receiverOTShift]

private theorem receiverOTMaskTable_shift {k : ℕ} {R : Type} [AddCommGroup R]
    (m : Fin k → Bool → R) (c b₀ : Fin k → Bool) (s : ReceiverOTSenderCoins k R) :
    let sh := receiverOTShift c (fun j => m j (!(c j))) b₀ s
    receiverOTMaskTable (fun j bit => if bit = c j then m j (c j) else 0) sh.r₀₀ sh.r₀₁ sh.t =
      receiverOTMaskTable m s.r₀₀ s.r₀₁ s.t := by
  intro sh
  ext u₀ u₁ j
  dsimp only [receiverOTMaskTable, sh, receiverOTShift]
  cases u₀ <;> cases u₁ <;> cases b₀ j <;> cases c j <;> simp <;> abel

private def receiverOTFlipEquiv {k : ℕ} {R : Type} (c : Fin k → Bool) :
    (ReceiverOTSenderCoins k R × (Fin k → Bool)) ≃
      (ReceiverOTSenderCoins k R × (Fin k → Bool)) :=
  Equiv.prodCongr (Equiv.refl _)
    { toFun := fun b₀ j => xor (c j) (b₀ j)
      invFun := fun b₁ j => xor (c j) (b₁ j)
      left_inv := fun b₀ => funext fun j => by
        dsimp only; cases hx : c j <;> cases hb : b₀ j <;> simp
      right_inv := fun b₁ => funext fun j => by
        dsimp only; cases hx : c j <;> cases hb : b₁ j <;> simp }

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
      refine PMF.map_congr_on_support _ _ _ fun ⟨pads, b₀⟩ _ =>
        funext fun ⟨i, hi⟩ => by fin_cases i <;> rfl
    · -- Coalition `{0}`
      rw [evalWith_receiverOTCombiner Op op₀ op₁ k R mode hsp0 hsp1, PMF.map_comp]
      by_cases hrp0 : (mode op₀).receiverPrivate = true
      · simp only [receiverOTCombinerSim, h0, ↓reduceDIte, h1, hrp0, ↓reduceIte, pmf_norm,
          bind_pure_comp, ProbComp.eval_uniform, PMF.uniformOfFintype_bind_map]
        relabel_uniform ← (receiverOTFlipEquiv (x 1)) with p
        funext ⟨i, hi⟩
        fin_cases i
        · rfl
        · exact absurd hi h1
      · by_cases hrp1 : (mode op₁).receiverPrivate = true <;>
          simp only [receiverOTCombinerSim, h0, ↓reduceDIte, h1, hrp0, hrp1, Bool.false_eq_true,
            ↓reduceIte, pmf_norm, bind_pure_comp, ProbComp.eval_uniform,
            PMF.uniformOfFintype_bind_map, rcLeakage, Bool.false_or] <;>
          exact PMF.map_congr_on_support _ _ _ fun ⟨pads, b₀⟩ _ => funext fun ⟨i, hi⟩ => by
            fin_cases i
            · rfl
            · exact absurd hi h1
    · -- Coalition `{1}`
      rw [evalWith_receiverOTCombiner Op op₀ op₁ k R mode hsp0 hsp1, PMF.map_comp]
      simp only [receiverOTCombinerSim, h0, ↓reduceDIte, h1, pmf_norm, bind_pure_comp,
        ProbComp.eval_uniform, PMF.uniformOfFintype_bind_map]
      relabel_uniform ← (receiverOTShiftEquiv (x 0) (x 1)) with p
      funext ⟨i, hi⟩
      fin_cases i
      · exact absurd hi h0
      · obtain ⟨hz0, hz1, hzt⟩ :=
          receiverOTShift_chosen (x 1) (fun j => x 0 j (!(x 1 j))) p.2 p.1
        dsimp only [receiverOTShiftEquiv, Equiv.coe_fn_mk, Finset.restrict]
        simp only [candidateOTAnswer_1, rcLeakage_senderPrivate]
        rw [hz0, hz1, hzt, receiverOTMaskTable_shift (x 0) (x 1) p.2 p.1]
    · -- Coalition `∅`
      rw [evalWith_receiverOTCombiner Op op₀ op₁ k R mode hsp0 hsp1, PMF.map_comp]
      simp only [receiverOTCombinerSim, h0, ↓reduceDIte, h1, ProbComp.eval_pure]
      refine ((PMF.map_congr_on_support _ _ (Function.const _ _) fun p _ =>
        funext fun ⟨i, hi⟩ => by
          fin_cases i <;> [exact absurd hi h0; exact absurd hi h1]).trans
        (PMF.map_const _ _)).symm
  · intro x r hr
    rw [evalWith_receiverOTCombiner Op op₀ op₁ k R mode hsp0 hsp1] at hr
    supp_cases hr with ⟨_, -, rfl⟩
    rfl

/-- Composed `(1, 2)`-receiver-privacy combiner realizing `batchOTFunctionality k R`. -/
@[expose] noncomputable def receiverBatchOTCombiner (Op : Type) (op₀ op₁ : Op) (k : ℕ) (R : Type)
    [AddCommGroup R] [Fintype R] :
    Protocol 2 (leakyBatchOTSpec Op k R)
      (Schedule.compose (fun _ => receiverOTSchedule Op op₀ op₁ k R)
        (singleOTSchedule Unit () k R))
      ((batchOTSpec k R).Query ())
      (Schedule.ComposedCoins (fun _ => receiverOTCoins k R) (fun _ => Unit)
        (singleOTSchedule Unit () k R))
      ((batchOTSpec k R).Answer ()) :=
  (unleakOTProtocol Unit () k R).compose (fun _ => receiverOTCombiner Op op₀ op₁ k R)

/-- When both candidates are sender-private AND at least one is receiver-private,
`receiverBatchOTCombiner` is fully `PerfectSemiHonestPrivate` for `batchOTFunctionality k R`. -/
theorem perfectSemiHonestPrivate_receiverBatchOTCombiner (Op : Type) (op₀ op₁ : Op)
    (k : ℕ) (R : Type) [AddCommGroup R] [Fintype R] (mode : Op → OTLeakage)
    (hsp0 : (mode op₀).senderPrivate = true) (hsp1 : (mode op₁).senderPrivate = true)
    (hrp : (mode op₀).receiverPrivate = true ∨ (mode op₁).receiverPrivate = true) :
    PerfectSemiHonestPrivate (receiverBatchOTCombiner Op op₀ op₁ k R) (otBehaviorWorld k R mode)
      (batchOTFunctionality k R)
      (fun I => composeSim (unleakOTProtocol Unit () k R) (unleakOTSim Unit () k R I)
        (fun _ => receiverOTCombinerSim Op op₀ op₁ k R (mode op₀) (mode op₁))) :=
  PerfectSemiHonestPrivate.compose
    (perfectSemiHonestPrivate_unleakOT Unit () k R (fun _ => rcLeakage (mode op₀) (mode op₁))
      ((rcLeakage_eq_ideal_iff _ _).mpr hrp))
    (fun _ => perfectSemiHonestPrivate_receiverOTCombiner Op op₀ op₁ k R mode hsp0 hsp1)

/-! ### 4. Full (2, 3)-Robust OT Combiner and (1, 2)-Composition Counterexamples -/

/-- Schedule for `rc3OTProtocol`: one `receiverOTSchedule` on candidates `0, 1` followed by one
direct `singleOTSchedule` on candidate `2`. -/
@[expose, reducible] def rc3SubSchedule (k : ℕ) (L : Type) :
    Bool → Schedule 2 (leakyBatchOTSpec (Fin 3) k L)
  | false => receiverOTSchedule (Fin 3) 0 1 k L
  | true => singleOTSchedule (Fin 3) 2 k L

/-- Outer `(1, 3)`-receiver-privacy protocol composing `receiverOTCombiner` over candidates `0, 1`
and `singleLeakyOTProtocol` on candidate `2`. -/
@[expose] noncomputable def rc3OTProtocol (k : ℕ) (R : Type) [AddCommGroup R] [Fintype R] :
    Protocol 2 (leakyBatchOTSpec (Fin 3) k R)
      (Schedule.compose (rc3SubSchedule k R) (receiverOTSchedule Bool false true k R))
      ((batchOTSpec k R).Query ())
      (Schedule.ComposedCoins
        (fun b => Bool.casesOn b (receiverOTCoins k R) (fun _ => Unit))
        (receiverOTCoins k R) (receiverOTSchedule Bool false true k R))
      ((leakyBatchOTSpec Unit k R).Answer ()) :=
  @Protocol.compose 2 (leakyBatchOTSpec Bool k R) (leakyBatchOTSpec (Fin 3) k R)
    (receiverOTSchedule Bool false true k R) (rc3SubSchedule k R)
    ((batchOTSpec k R).Query ()) (receiverOTCoins k R) ((leakyBatchOTSpec Unit k R).Answer ())
    (fun b => match b with | false => receiverOTCoins k R | true => fun _ => Unit)
    (receiverOTCombiner Bool false true k R)
    (fun b => match b with
      | false => receiverOTCombiner (Fin 3) 0 1 k R
      | true => singleLeakyOTProtocol (Fin 3) 2 k R)

private def rc3MidLeakage (mode : Fin 3 → OTLeakage) : Bool → OTLeakage
  | false => rcLeakage (mode 0) (mode 1)
  | true => mode 2

/-- Schedule for `robust23OTProtocol`: three pairwise `senderOTSchedule` instances over `{0,1}`,
`{1,2}`, and `{2,0}`. -/
@[expose, reducible] def robust23SubSchedule (k : ℕ) (L : Type) :
    Fin 3 → Schedule 2 (leakyBatchOTSpec (Fin 3) k L)
  | ⟨0, _⟩ => senderOTSchedule (Fin 3) 0 1 k L
  | ⟨1, _⟩ => senderOTSchedule (Fin 3) 1 2 k L
  | ⟨2, _⟩ => senderOTSchedule (Fin 3) 2 0 k L

/-- Pairwise `(1, 2)`-sender-privacy subprotocols for `robust23OTProtocol`. -/
@[expose] noncomputable def robust23Sub (k : ℕ) (R : Type) [AddCommGroup R] [Fintype R] :
    (i : Fin 3) → Protocol 2 (leakyBatchOTSpec (Fin 3) k R) (robust23SubSchedule k R i)
      ((batchOTSpec k R).Query ()) (senderOTCoins k R)
      ((leakyBatchOTSpec Unit k R).Answer ())
  | ⟨0, _⟩ => senderOTCombiner (Fin 3) 0 1 k R
  | ⟨1, _⟩ => senderOTCombiner (Fin 3) 1 2 k R
  | ⟨2, _⟩ => senderOTCombiner (Fin 3) 2 0 k R

private noncomputable def robust23SubSim (k : ℕ) (R : Type) [AddCommGroup R] [Fintype R]
    (mode : Fin 3 → OTLeakage) :
    (i : Fin 3) → (J : Finset (Fin 2)) →
      CoalitionSimulator (robust23SubSchedule k R i) ((batchOTSpec k R).Query ())
        (senderOTCoins k R) ((leakyBatchOTSpec Unit k R).Answer ()) J
  | ⟨0, _⟩ => senderOTCombinerSim (Fin 3) 0 1 k R (mode 0) (mode 1)
  | ⟨1, _⟩ => senderOTCombinerSim (Fin 3) 1 2 k R (mode 1) (mode 2)
  | ⟨2, _⟩ => senderOTCombinerSim (Fin 3) 2 0 k R (mode 2) (mode 0)

/-- Inner `(2, 3)`-robust leaky OT combiner before stripping outer leakage via
`unleakOTProtocol`. -/
@[expose] noncomputable def robust23OTProtocol (k : ℕ) (R : Type) [AddCommGroup R] [Fintype R] :
    Protocol 2 (leakyBatchOTSpec (Fin 3) k R)
      (Schedule.compose (robust23SubSchedule k R)
        (Schedule.compose (rc3SubSchedule k R) (receiverOTSchedule Bool false true k R)))
      ((batchOTSpec k R).Query ())
      (Schedule.ComposedCoins (fun _ => senderOTCoins k R)
        (Schedule.ComposedCoins
          (fun b => Bool.casesOn b (receiverOTCoins k R) (fun _ => Unit))
          (receiverOTCoins k R) (receiverOTSchedule Bool false true k R))
        (Schedule.compose (rc3SubSchedule k R) (receiverOTSchedule Bool false true k R)))
      ((leakyBatchOTSpec Unit k R).Answer ()) :=
  @Protocol.compose 2 (leakyBatchOTSpec (Fin 3) k R) (leakyBatchOTSpec (Fin 3) k R)
    _ (robust23SubSchedule k R) _ _ _ (fun _ => senderOTCoins k R)
    (rc3OTProtocol k R) (robust23Sub k R)

/-- Unwrapped `(2, 3)`-robust OT combiner realizing `batchOTFunctionality k R`. -/
@[expose] noncomputable def robust23OTBatchProtocol (k : ℕ) (R : Type)
    [AddCommGroup R] [Fintype R] :
    Protocol 2 (leakyBatchOTSpec (Fin 3) k R)
      (Schedule.compose
        (fun _ =>
          Schedule.compose (robust23SubSchedule k R)
            (Schedule.compose (rc3SubSchedule k R)
              (receiverOTSchedule Bool false true k R)))
        (singleOTSchedule Unit () k R))
      ((batchOTSpec k R).Query ())
      (Schedule.ComposedCoins
        (fun _ =>
          Schedule.ComposedCoins (fun _ => senderOTCoins k R)
            (Schedule.ComposedCoins
              (fun b => Bool.casesOn b (receiverOTCoins k R) (fun _ => Unit))
              (receiverOTCoins k R)
              (receiverOTSchedule Bool false true k R))
            (Schedule.compose (rc3SubSchedule k R)
              (receiverOTSchedule Bool false true k R)))
        (fun _ => Unit)
        (singleOTSchedule Unit () k R))
      ((batchOTSpec k R).Answer ()) :=
  (unleakOTProtocol Unit () k R).compose (fun _ => robust23OTProtocol k R)

private def scPairLeakage (mode : Fin 3 → OTLeakage) : Fin 3 → OTLeakage
  | ⟨0, _⟩ => scLeakage (mode 0) (mode 1)
  | ⟨1, _⟩ => scLeakage (mode 1) (mode 2)
  | ⟨2, _⟩ => scLeakage (mode 2) (mode 0)

/-- At-most-one-faulty predicate on 3 candidate OT oracles: at least 2 of the 3 candidates are
`.ideal`, while the single faulty oracle may be arbitrarily leaky (`bothLeaky`, `senderLeaky`, or
`receiverLeaky`). -/
@[expose] def AtMostOneFaulty (mode : Fin 3 → OTLeakage) : Prop :=
  ∀ i j : Fin 3, i ≠ j → mode i = .ideal ∨ mode j = .ideal

private theorem senderPrivate_or_of_atMostOneFaulty {mode : Fin 3 → OTLeakage}
    (hfault : AtMostOneFaulty mode) {i j : Fin 3} (hij : i ≠ j) :
    (mode i).senderPrivate = true ∨ (mode j).senderPrivate = true := by
  rcases hfault i j hij with h | h
  · exact Or.inl (by simp only [h, OTLeakage.senderPrivate])
  · exact Or.inr (by simp only [h, OTLeakage.senderPrivate])

/-- Whenever at most 1 of the 3 candidate OT oracles is faulty (even `.bothLeaky`),
`robust23OTBatchProtocol k R` achieves full 4-coalition `PerfectSemiHonestPrivate` realizing
`batchOTFunctionality k R`. -/
theorem perfectSemiHonestPrivate_robust23OTBatchProtocol (k : ℕ) (R : Type)
    [AddCommGroup R] [Fintype R] (mode : Fin 3 → OTLeakage)
    (hfault : AtMostOneFaulty mode) :
    ∃ S, PerfectSemiHonestPrivate (robust23OTBatchProtocol k R) (otBehaviorWorld k R mode)
      (batchOTFunctionality k R) S := by
  have h01 := senderPrivate_or_of_atMostOneFaulty hfault (by decide : (0 : Fin 3) ≠ 1)
  have h12 := senderPrivate_or_of_atMostOneFaulty hfault (by decide : (1 : Fin 3) ≠ 2)
  have h20 := senderPrivate_or_of_atMostOneFaulty hfault (by decide : (2 : Fin 3) ≠ 0)
  have hmidSp : ∀ i : Fin 3, (scPairLeakage mode i).senderPrivate = true := fun i => by
    fin_cases i <;> exact scLeakage_senderPrivate _ _
  have hmidIdeal :
      (rcLeakage (scPairLeakage mode 0) (scPairLeakage mode 1)).receiverPrivate = true ∨
        (scPairLeakage mode 2).receiverPrivate = true := by
    rcases hfault 0 1 (by decide) with h0 | h1
    · rcases hfault 1 2 (by decide) with h1 | h2 <;>
        simp [scPairLeakage, scLeakage, rcLeakage, *, OTLeakage.receiverPrivate]
    · rcases hfault 0 2 (by decide) with h0 | h2 <;>
        simp [scPairLeakage, scLeakage, rcLeakage, *, OTLeakage.receiverPrivate]
  have hrcOutIdeal :
      rcLeakage (rc3MidLeakage (scPairLeakage mode) false)
        (rc3MidLeakage (scPairLeakage mode) true) = .ideal :=
    (rcLeakage_eq_ideal_iff _ _).mpr hmidIdeal
  have hrc3 : ∃ S3, PerfectSemiHonestPrivate (rc3OTProtocol k R)
      (otBehaviorWorld k R (scPairLeakage mode))
      (fun x => otBehaviorWorld k R (fun _ => .ideal) () x) S3 := by
    have houter := perfectSemiHonestPrivate_receiverOTCombiner Bool false true k R
      (rc3MidLeakage (scPairLeakage mode)) (rcLeakage_senderPrivate _ _) (hmidSp 2)
    rw [hrcOutIdeal] at houter
    let rc3SubSim : (op : (leakyBatchOTSpec Bool k R).Op) →
        (J : Finset (Fin ((leakyBatchOTSpec Bool k R).arity op))) →
        CoalitionSimulator (rc3SubSchedule k R op) ((leakyBatchOTSpec Bool k R).Query op)
          (match (motive := (b : (leakyBatchOTSpec Bool k R).Op) →
              Fin ((leakyBatchOTSpec Bool k R).arity b) → Type) op with
            | false => receiverOTCoins k R
            | true => fun _ => Unit)
          ((leakyBatchOTSpec Bool k R).Answer op) J
      | false => receiverOTCombinerSim (Fin 3) 0 1 k R
          (scPairLeakage mode 0) (scPairLeakage mode 1)
      | true => singleLeakyOTSim (Fin 3) 2 k R
    refine ⟨_, PerfectSemiHonestPrivate.compose (S₂ := rc3SubSim) houter fun b => ?_⟩
    cases b
    · exact perfectSemiHonestPrivate_receiverOTCombiner (Fin 3) 0 1 k R
        (scPairLeakage mode) (hmidSp 0) (hmidSp 1)
    · exact perfectSemiHonestPrivate_singleLeakyOT (Fin 3) 2 k R (scPairLeakage mode)
  obtain ⟨S3, hS3⟩ := hrc3
  have hS2 : ∀ i : Fin 3, PerfectSemiHonestPrivate (robust23Sub k R i)
      (otBehaviorWorld k R mode) (fun x => otBehaviorWorld k R (scPairLeakage mode) i x)
      (robust23SubSim k R mode i) := fun i => by
    fin_cases i
    · exact perfectSemiHonestPrivate_senderOTCombiner (Fin 3) 0 1 k R mode h01
    · exact perfectSemiHonestPrivate_senderOTCombiner (Fin 3) 1 2 k R mode h12
    · exact perfectSemiHonestPrivate_senderOTCombiner (Fin 3) 2 0 k R mode h20
  exact ⟨_, PerfectSemiHonestPrivate.compose
    (perfectSemiHonestPrivate_unleakOT Unit () k R (fun _ => .ideal) rfl)
    (fun _ => PerfectSemiHonestPrivate.compose hS3 hS2)⟩

/-- Direct `2×2` composition `RC(SC(false, true), SC(false, true))` over 2 candidate OT oracles. -/
@[expose] noncomputable def rcOfSCProtocol (k : ℕ) (R : Type) [AddCommGroup R] [Fintype R] :
    Protocol 2 (leakyBatchOTSpec Bool k R)
      (Schedule.compose
        (fun _ => Schedule.compose (fun _ => senderOTSchedule Bool false true k R)
          (receiverOTSchedule Bool false true k R))
        (singleOTSchedule Unit () k R))
      ((batchOTSpec k R).Query ())
      (Schedule.ComposedCoins (fun _ =>
        Schedule.ComposedCoins (fun _ => senderOTCoins k R)
          (receiverOTCoins k R) (receiverOTSchedule Bool false true k R))
        (fun _ => Unit) (singleOTSchedule Unit () k R))
      ((batchOTSpec k R).Answer ()) :=
  (unleakOTProtocol Unit () k R).compose fun _ =>
    (receiverOTCombiner Bool false true k R).compose (fun _ => senderOTCombiner Bool false true k R)

/-- Direct `2×2` composition `SC(RC(false, true), RC(false, true))` over 2 candidate OT oracles. -/
@[expose] noncomputable def scOfRCProtocol (k : ℕ) (R : Type) [AddCommGroup R] [Fintype R] :
    Protocol 2 (leakyBatchOTSpec Bool k R)
      (Schedule.compose
        (fun _ => Schedule.compose (fun _ => receiverOTSchedule Bool false true k R)
          (senderOTSchedule Bool false true k R))
        (singleOTSchedule Unit () k R))
      ((batchOTSpec k R).Query ())
      (Schedule.ComposedCoins (fun _ =>
        Schedule.ComposedCoins (fun _ => receiverOTCoins k R)
          (senderOTCoins k R) (senderOTSchedule Bool false true k R))
        (fun _ => Unit) (singleOTSchedule Unit () k R))
      ((batchOTSpec k R).Answer ()) :=
  (unleakOTProtocol Unit () k R).compose fun _ =>
    (senderOTCombiner Bool false true k R).compose (fun _ => receiverOTCombiner Bool false true k R)

/-- Sender-zeros input tuple for `rcOfSCProtocol 1 (ZMod 2)` parameterized by choice bit `c`. -/
@[expose] def rcOfSCInput (c : Fin 1 → Bool) :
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

/-- Explicit corrupt-sender extractor recovering receiver choice bit `c 0` from the leaked
views of `rcOfSCProtocol 1 (ZMod 2)`. -/
@[expose] def rcOfSCExtractChoice :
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

/-- On every supported corrupt-sender view of `rcOfSCProtocol 1 (ZMod 2)` when candidate `false` is
`.receiverLeaky`, `rcOfSCExtractChoice` recovers `some (c 0)`. -/
theorem rcOfSC_extractChoice (c : Fin 1 → Bool) :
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
  supp_cases hy with ⟨res, hres, rfl⟩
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
  supp_cases hres with ⟨_, b₀, _, _, _, rfl⟩
  change some (xor (b₀ 0) (xor (c 0) (b₀ 0))) = some (c 0)
  cases c 0 <;> cases b₀ 0 <;> rfl

private theorem idealJoint_batchOT_eq_of_eq {spec : MultiOracleSpec}
    {sc : Schedule 2 spec} {Coins : Fin 2 → Type} {I : Finset (Fin 2)}
    (sim : CoalitionSimulator sc ((batchOTSpec 1 (ZMod 2)).Query ()) Coins
      ((batchOTSpec 1 (ZMod 2)).Answer ()) I)
    {x₀ x₁ : (s : Fin 2) → (batchOTSpec 1 (ZMod 2)).Query () s}
    (hx : I.restrict x₀ = I.restrict x₁) (hout : batchOTAnswer x₀ = batchOTAnswer x₁) :
    ProbComp.eval (idealJoint (batchOTFunctionality 1 (ZMod 2)) I sim x₀) =
      ProbComp.eval (idealJoint (batchOTFunctionality 1 (ZMod 2)) I sim x₁) := by
  simp only [idealJoint, batchOTFunctionality, Functionality.ofDeterministic, pure_bind, hx, hout]

private theorem not_perfectSemiHonestPrivate_of_distinguisher
    {spec : MultiOracleSpec} {sc : Schedule 2 spec} {Coins : Fin 2 → Type}
    {P : Protocol 2 spec sc ((batchOTSpec 1 (ZMod 2)).Query ()) Coins
      ((batchOTSpec 1 (ZMod 2)).Answer ())}
    {W : MultiOracleWorld spec} {I : Finset (Fin 2)}
    {x₀ x₁ : (s : Fin 2) → (batchOTSpec 1 (ZMod 2)).Query () s}
    (hx : I.restrict x₀ = I.restrict x₁)
    (hout : batchOTAnswer x₀ = batchOTAnswer x₁)
    {α : Type}
    (extract : ((i : I) → PartyView ((batchOTSpec 1 (ZMod 2)).Query ()) Coins sc i.val) → α)
    {a₀ a₁ : α} (hne : a₀ ≠ a₁)
    (hext₀ : ∀ y ∈ ((P.realJoint W I x₀).map (extract ∘ Prod.fst)).support, y = a₀)
    (hext₁ : ∀ y ∈ ((P.realJoint W I x₁).map (extract ∘ Prod.fst)).support, y = a₁) :
    ¬ ∃ S, PerfectSemiHonestPrivate P W (batchOTFunctionality 1 (ZMod 2)) S := by
  rintro ⟨S, hS⟩
  have hideal := idealJoint_batchOT_eq_of_eq (S I) hx hout
  have hreal : P.realJoint W I x₀ = P.realJoint W I x₁ := by
    rw [← hS I x₀, ← hS I x₁, hideal]
  obtain ⟨y, hy₀⟩ := PMF.support_nonempty ((P.realJoint W I x₀).map (extract ∘ Prod.fst))
  have hy₁ : y ∈ ((P.realJoint W I x₁).map (extract ∘ Prod.fst)).support := by
    rwa [← hreal]
  exact hne ((hext₀ y hy₀).symm.trans (hext₁ y hy₁))

/-- Counterexample: `RC(SC(false, true), SC(false, true))` fails receiver privacy (`I = {0}`) when
candidate `false` is `.receiverLeaky` and candidate `true` is `.ideal`: sender `0`'s view leaks
choice-bit shares `b₀, b₀, b₁` across the 3 `SC` calls (`xor b₀ b₁ = x 1`), distinguishing `x 1 = 0`
from `x 1 = 1` despite identical `{0}`-inputs and outputs. -/
theorem rcOfSC_leaks_to_corrupt_sender :
    ¬ ∃ S, PerfectSemiHonestPrivate (rcOfSCProtocol 1 (ZMod 2))
      (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .ideal else .receiverLeaky))
      (batchOTFunctionality 1 (ZMod 2)) S := by
  refine not_perfectSemiHonestPrivate_of_distinguisher
    (I := {0}) (x₀ := rcOfSCInput fun _ => false) (x₁ := rcOfSCInput fun _ => true)
    (funext fun ⟨i, hi⟩ => by fin_cases i <;> [exact rfl; exact absurd hi (by decide)])
    (funext fun s => by fin_cases s <;> rfl)
    rcOfSCExtractChoice (a₀ := some false) (a₁ := some true) (by decide)
    (rcOfSC_extractChoice _) (rcOfSC_extractChoice _)

/-- Receiver-false input tuple for batch OT over `ZMod 2` parameterized by sender table `m`. -/
@[expose] def scOfRCInput (m : Fin 1 → Bool → ZMod 2) :
    (s : Fin 2) → (batchOTSpec 1 (ZMod 2)).Query () s :=
  Fin.cases m (fun _ _ => false)

/-- Any two `scOfRCInput` tuples induce the same corrupt-receiver input restriction `{1}`. -/
theorem scOfRCInput_restrict_one (m₀ m₁ : Fin 1 → Bool → ZMod 2) :
    ({1} : Finset (Fin 2)).restrict (scOfRCInput m₀) =
      ({1} : Finset (Fin 2)).restrict (scOfRCInput m₁) := by
  funext ⟨i, hi⟩
  fin_cases i
  · exact absurd hi (by decide)
  · rfl

/-- When `m₀ 0 false = m₁ 0 false`, `batchOTAnswer` agrees on `scOfRCInput m₀` and
`scOfRCInput m₁`. -/
theorem scOfRCInput_answer_eq (m₀ m₁ : Fin 1 → Bool → ZMod 2)
    (h0 : m₀ 0 false = m₁ 0 false) :
    batchOTAnswer (scOfRCInput m₀) = batchOTAnswer (scOfRCInput m₁) := by
  funext s
  fin_cases s
  · rfl
  · funext j
    fin_cases j
    exact h0

private theorem realJoint_step_of_mem_support {spec : MultiOracleSpec} {sc : Schedule 2 spec}
    {Coins : Fin 2 → Type} {In Out : Fin 2 → Type}
    (P : Protocol 2 spec sc In Coins Out) {W : MultiOracleWorld spec} {I : Finset (Fin 2)}
    {x : (i : Fin 2) → In i} {α : Type}
    (f : ((i : I) → PartyView In Coins sc i.val) → α) {y : α}
    (hy : y ∈ ((P.realJoint W I x).map (f ∘ Prod.fst)).support) :
    ∃ (coins : (i : Fin 2) → Coins i)
      (recv : (i : Fin 2) → Schedule.Received sc i),
      recv ∈ (P.steps.evalWith W (fun i => (x i, coins i))).support ∧
        y = f (fun i => ⟨x i.val, coins i.val, recv i.val⟩) := by
  supp_cases hy with ⟨res, hres, rfl⟩
  rw [Protocol.realJoint] at hres
  supp_cases hres with ⟨out, hout, rfl⟩
  rw [Protocol.evalWith_eq] at hout
  supp_cases hout with ⟨coins, _, recv, hrecv, rfl⟩
  exact ⟨coins, recv, hrecv, rfl⟩

private theorem not_perfectSemiHonestPrivate_of_unchosen_extract
    {spec : MultiOracleSpec} {sc : Schedule 2 spec} {Coins : Fin 2 → Type}
    (P : Protocol 2 spec sc ((batchOTSpec 1 (ZMod 2)).Query ()) Coins
      ((batchOTSpec 1 (ZMod 2)).Answer ()))
    (W : MultiOracleWorld spec)
    (extract :
      ((i : ({1} : Finset (Fin 2))) →
        PartyView ((batchOTSpec 1 (ZMod 2)).Query ()) Coins sc i.val) → Option (ZMod 2))
    (hext : ∀ m : Fin 1 → Bool → ZMod 2,
      ∀ y ∈ ((P.realJoint W {1} (scOfRCInput m)).map (extract ∘ Prod.fst)).support,
        y = some (m 0 true)) :
    ¬ ∃ S, PerfectSemiHonestPrivate P W (batchOTFunctionality 1 (ZMod 2)) S :=
  not_perfectSemiHonestPrivate_of_distinguisher
    (I := {1})
    (x₀ := scOfRCInput (fun _ bit => if bit then 0 else 0))
    (x₁ := scOfRCInput (fun _ bit => if bit then 1 else 0))
    (scOfRCInput_restrict_one _ _) (scOfRCInput_answer_eq _ _ rfl)
    extract (a₀ := some 0) (a₁ := some 1) (by decide) (hext _) (hext _)

/-- Explicit corrupt-receiver extractor recovering the unchosen sender message `m 0 true` in
`senderBatchOTCombiner`. -/
@[expose] def senderBatchExtractUnchosen :
    ((i : ({1} : Finset (Fin 2))) →
      PartyView ((batchOTSpec 1 (ZMod 2)).Query ())
        (Schedule.ComposedCoins (fun _ => senderOTCoins 1 (ZMod 2)) (fun _ => Unit)
          (singleOTSchedule Unit () 1 (ZMod 2)))
        (Schedule.compose (fun _ => senderOTSchedule Bool false true 1 (ZMod 2))
          (singleOTSchedule Unit () 1 (ZMod 2))) i.val) → Option (ZMod 2) :=
  fun v =>
    let (r0, r1, ()) := (v ⟨1, Finset.mem_singleton_self 1⟩).received
    let p0 : (Fin 1 → ZMod 2) × Option (Fin 1 → Bool → ZMod 2) := r0 1 rfl
    let p1 : (Fin 1 → ZMod 2) × Option (Fin 1 → Bool → ZMod 2) := r1 1 rfl
    match p0.snd, p1.snd with
    | some t0, some t1 => some (t0 0 true + t1 0 true)
    | _, _ => none

/-- Whenever both candidates fail sender privacy, `senderBatchExtractUnchosen` recovers
`some (m 0 true)` on every supported corrupt-receiver view of `senderBatchOTCombiner`. -/
theorem senderBatchOTCombiner_extractUnchosen (mode : Bool → OTLeakage)
    (hsp0 : (mode false).senderPrivate = false) (hsp1 : (mode true).senderPrivate = false)
    (m : Fin 1 → Bool → ZMod 2) :
    ∀ y ∈ (((senderBatchOTCombiner Bool false true 1 (ZMod 2)).realJoint
        (otBehaviorWorld 1 (ZMod 2) mode) {1}
        (scOfRCInput m)).map (senderBatchExtractUnchosen ∘ Prod.fst)).support,
      y = some (m 0 true) := by
  intro y hy
  obtain ⟨coins, recv, hrecv, rfl⟩ := realJoint_step_of_mem_support _ senderBatchExtractUnchosen hy
  simp only [senderBatchOTCombiner, Protocol.compose, unleakOTProtocol, senderOTCombiner,
    senderOTSteps, Composition.Steps.compose, Composition.Steps.embed, Steps.evalWith_append,
    Steps.evalWith_mapState, Steps.evalWith_oracle, Steps.evalWith_done, otBehaviorWorld,
    ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map] at hrecv
  supp_cases hrecv
  dsimp only [Function.comp_def, Prod.map, Finset.restrict_def, senderBatchExtractUnchosen]
  simp only [Schedule.Received.append, Round.deliverOracle, candidateOTAnswer, hsp0, hsp1,
    Bool.false_eq_true, ↓reduceIte]
  let r : Fin 1 → Bool → ZMod 2 := (coins 0).snd.fst 0 rfl
  change some (r 0 true + (m 0 true - r 0 true)) = some (m 0 true)
  refine congrArg some ?_
  abel

/-- Counterexample: `senderBatchOTCombiner` fails sender privacy (`I = {1}`) whenever neither
candidate is sender-private (e.g., both `.senderLeaky` or `.bothLeaky`), since the corrupted
receiver recovers both additive share tables `r` and `m - r`. -/
theorem senderBatchOTCombiner_leaks_to_corrupt_receiver (mode : Bool → OTLeakage)
    (hsp0 : (mode false).senderPrivate = false) (hsp1 : (mode true).senderPrivate = false) :
    ¬ ∃ S, PerfectSemiHonestPrivate (senderBatchOTCombiner Bool false true 1 (ZMod 2))
      (otBehaviorWorld 1 (ZMod 2) mode) (batchOTFunctionality 1 (ZMod 2)) S :=
  not_perfectSemiHonestPrivate_of_unchosen_extract _ _ senderBatchExtractUnchosen
    (senderBatchOTCombiner_extractUnchosen mode hsp0 hsp1)

/-- Helper extracting the unchosen sender message in a single `receiverOTCombiner` sub-call
from corrupt receiver coins `b₀`, candidate oracle answers, and masked table `table`. -/
@[expose] def receiverUnchosenAt (b₀ : Fin 1 → Bool)
    (p0 p1 p2 : (Fin 1 → ZMod 2) × Option (Fin 1 → Bool → ZMod 2))
    (table : Bool → Bool → Fin 1 → ZMod 2) : Option (ZMod 2) :=
  match p0.snd, p1.snd with
  | some r₀₀, some r₀₁ =>
    some (table (!(b₀ 0)) (b₀ 0) 0 -
      (if b₀ 0 then r₀₁ 0 (!(b₀ 0)) else r₀₀ 0 (!(b₀ 0))) - p2.fst 0)
  | _, _ => none

private def receiverViewUnchosen
    (v1 : PartyView ((batchOTSpec 1 (ZMod 2)).Query ()) (receiverOTCoins 1 (ZMod 2))
      (receiverOTSchedule Bool false true 1 (ZMod 2)) 1) : Option (ZMod 2) :=
  let (r0, r1, r2, msg, ()) := v1.received
  receiverUnchosenAt v1.coins (r0 1 rfl) (r1 1 rfl) (r2 1 rfl) (msg rfl)

private theorem realJoint_receiverOTCombiner_senderLeaky_extractUnchosen
    (m : Fin 1 → Bool → ZMod 2) (J : Finset (Fin 2)) (h1 : (1 : Fin 2) ∈ J)
    {v : (s : J) → PartyView ((batchOTSpec 1 (ZMod 2)).Query ()) (receiverOTCoins 1 (ZMod 2))
      (receiverOTSchedule Bool false true 1 (ZMod 2)) s.val}
    {ans : (s : Fin 2) → (leakyBatchOTSpec Unit 1 (ZMod 2)).Answer () s}
    (hv : (v, ans) ∈ ((receiverOTCombiner Bool false true 1 (ZMod 2)).realJoint
        (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .ideal else .senderLeaky)) J
        (scOfRCInput m)).support) :
    receiverViewUnchosen (v ⟨1, h1⟩) = some (m 0 true) := by
  rw [Protocol.realJoint, Protocol.evalWith_eq, eval_pi_receiverOTCoins, PMF.bind_map] at hv
  supp_cases hv with ⟨⟨views, out⟩, hout, hveq⟩
  obtain ⟨⟨pads, b₀⟩, hrecv⟩ := hout
  dsimp only [Function.comp_apply] at hrecv
  supp_cases hrecv with ⟨recv, hrecv, hres⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hveq
  obtain ⟨rfl, rfl⟩ := hres
  simp only [receiverOTCombiner, receiverOTSteps, receiverOTQuery0, receiverOTQuery1,
    receiverOTQuery2, otBehaviorWorld, Steps.evalWith_oracle, Steps.evalWith_message,
    Steps.evalWith_done, pmf_norm, ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map] at hrecv
  supp_cases hrecv
  dsimp only [Finset.restrict_def, receiverViewUnchosen, receiverUnchosenAt, Round.deliverOracle,
    Round.deliverMessage, Function.Embedding.refl, Function.Embedding.coeFn_mk, id_eq]
  simp only [candidateOTAnswer_1, OTLeakage.senderPrivate, Bool.false_eq_true, ↓reduceIte,
    show scOfRCInput m 0 = m from rfl, show scOfRCInput m 1 = (fun _ => false) from rfl,
    receiverOTMaskTable, show ∀ b : Bool, xor (!b) b = true from by decide,
    show ∀ b : Bool, xor false b = b from by decide]
  exact congrArg some (by abel)

/-- Explicit corrupt-receiver extractor recovering the unchosen sender message `m 0 true` in
`scOfRCProtocol 1 (ZMod 2)`. -/
@[expose] def scOfRCExtractUnchosen :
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
    let (rA0, rA1, rA2, msgA, rB0, rB1, rB2, msgB, ()) := v1.received
    match receiverUnchosenAt (slot0 1 rfl) (rA0 1 rfl) (rA1 1 rfl) (rA2 1 rfl) (msgA rfl),
          receiverUnchosenAt (slot1 1 rfl) (rB0 1 rfl) (rB1 1 rfl) (rB2 1 rfl) (msgB rfl) with
    | some mA1, some mB1 => some (mA1 + mB1)
    | _, _ => none

/-- When candidate `false` is `.senderLeaky` and `true` is `.ideal`, `scOfRCExtractUnchosen`
recovers `some (m 0 true)` on every supported corrupt-receiver view of `scOfRCProtocol`. -/
theorem scOfRC_extractUnchosen (m : Fin 1 → Bool → ZMod 2) (y : Option (ZMod 2))
    (hy : y ∈ (((scOfRCProtocol 1 (ZMod 2)).realJoint
        (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .ideal else .senderLeaky)) {1}
        (scOfRCInput m)).map (scOfRCExtractUnchosen ∘ Prod.fst)).support) :
    y = some (m 0 true) := by
  supp_cases hy with ⟨⟨vTop, yTop⟩, hTop, rfl⟩
  rw [scOfRCProtocol, Protocol.realJoint_compose_eq_kernelRun] at hTop
  simp only [unleakOTProtocol, ProbComp.eval_pi_pure, PMF.pure_bind, Composition.kernelRun,
    pmf_norm] at hTop
  supp_cases hTop with ⟨⟨vMid, ansMid⟩, hMid, rfl, rfl⟩
  rw [show (fun s => singleOTQuery 1 (ZMod 2) s
      (scOfRCInput m ((Function.Embedding.refl (Fin 2)) s), ())) = scOfRCInput m from
    funext fun s => by fin_cases s <;> rfl] at hMid
  rw [Protocol.realJoint_compose_eq_kernelRun, eval_pi_senderOTCoins, PMF.bind_map] at hMid
  simp only [senderOTCombiner, senderOTSteps, Composition.kernelRun, pmf_norm] at hMid
  supp_cases hMid with ⟨r, ⟨vA, ansA⟩, hA, ⟨vB, ansB⟩, hB, rfl, rfl⟩
  have hqA : (fun s => senderOTQuery0 1 (ZMod 2) s
      (scOfRCInput m ((Function.Embedding.refl (Fin 2)) s),
        (fun i : Fin 2 => match i with | ⟨0, _⟩ => r | ⟨1, _⟩ => ())
          ((Function.Embedding.refl (Fin 2)) s))) = scOfRCInput r :=
    funext fun s => by fin_cases s <;> rfl
  have hqB : (fun s => senderOTQuery1 false 1 (ZMod 2) s
      ((scOfRCInput m ((Function.Embedding.refl (Fin 2)) s),
        (fun i : Fin 2 => match i with | ⟨0, _⟩ => r | ⟨1, _⟩ => ())
          ((Function.Embedding.refl (Fin 2)) s)),
        Round.deliverOracle (spec := leakyBatchOTSpec Bool 1 (ZMod 2)) (op := false)
          (Function.Embedding.refl (Fin 2)) ansA ((Function.Embedding.refl (Fin 2)) s))) =
      scOfRCInput (fun j bit => m j bit - r j bit) :=
    funext fun s => by fin_cases s <;> rfl
  rw [hqA] at hA
  rw [hqB] at hB
  have h1Sub : (1 : Fin 2) ∈ Composition.subCoalition (Function.Embedding.refl (Fin 2))
      (Composition.subCoalition (Function.Embedding.refl (Fin 2)) {1}) := by
    simp [Composition.mem_subCoalition]
  have hExtA := realJoint_receiverOTCombiner_senderLeaky_extractUnchosen r _ h1Sub hA
  have hExtB := realJoint_receiverOTCombiner_senderLeaky_extractUnchosen
    (fun j bit => m j bit - r j bit) _ h1Sub hB
  change (match receiverViewUnchosen (vA ⟨1, h1Sub⟩), receiverViewUnchosen (vB ⟨1, h1Sub⟩) with
    | some mA1, some mB1 => some (mA1 + mB1)
    | _, _ => none) = some (m 0 true)
  rw [hExtA, hExtB]
  exact congrArg some (by abel)

/-- Counterexample: `SC(RC(false, true), RC(false, true))` fails sender privacy (`I = {1}`) when
candidate `false` is `.senderLeaky` and candidate `true` is `.ideal`. -/
theorem scOfRC_leaks_to_corrupt_receiver :
    ¬ ∃ S, PerfectSemiHonestPrivate (scOfRCProtocol 1 (ZMod 2))
      (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .ideal else .senderLeaky))
      (batchOTFunctionality 1 (ZMod 2)) S :=
  not_perfectSemiHonestPrivate_of_unchosen_extract _ _ scOfRCExtractUnchosen scOfRC_extractUnchosen

end Cslib.Crypto.Protocols.MPC
