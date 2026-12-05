/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.SharedMul
public import CslibFrontier.Crypto.Protocols.MPC.Advantage
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.FinCases

/-!
# Concrete Security and Attacks for Multi-Party Shared Multiplication

Resource-indexed concrete semi-honest privacy (`Game.IndistinguishableWithin`), output-sum
correctness (`Game.SuccWithin`), and sharpness/counterexample breaks for
`CslibFrontier/Crypto/Protocols/MPC/SharedMul.lean`:

1. **Concrete `0`-error semi-honest coalition privacy (`multiPartyMulRealGame`,
   `multiPartyMulIdealGame`):** lifts `perfectSemiHonestPrivate_multiPartyMul` via
   `MPC.PerfectSemiHonestPrivate.semiHonestAdvantage_eq_zero` to exact `0`-error
   `Game.IndistinguishableWithin` for any coalition `I` (specifically proper coalitions
   `I ≠ Finset.univ`) over arbitrary `{Within}` (`indistinguishableWithin_multiPartyMul`,
   `indistinguishableWithin_multiPartyMul_of_proper`,
   `indistinguishableWithin_multiPartyMul_same_product`).
2. **Concrete `0`-error product-sum correctness:** `multiPartyMulIncorrectGame` proves exact
   `0`-error `Game.SuccWithin` for the output sum equation
   `(∑ i, y i) = (∑ i, a_i) * (∑ i, b_i)` (`succWithin_multiPartyMulIncorrectGame_zero`).
3. **Concrete `= 1` leakage breaks (full coalition & deterministic zero-coin world):**
   - `fullCoalitionMulInputDistinguisher` recovers honest party `j`'s input from
     `I = Finset.univ` views with exact advantage `1` even when two input vectors produce the exact
     same product (`not_indistinguishableWithin_multiPartyMul_fullCoalition`);
   - `detZeroSharedMulWorld` replaces uniform 2-party oracle coins with deterministic `0` coins,
     leaking `pairTarget x i₀ j₀` through `pairTargetDistinguisher` even for singleton proper
     coalitions (`I = {i₀}`) with exact advantage `1` across same-product inputs
     (`not_indistinguishableWithin_detZeroMul_pairTarget`).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.multiPartyMulRealGame`,
  `Cslib.Crypto.Protocols.MPC.multiPartyMulIdealGame`: concrete joint view-and-output
  distinguishing games for `multiPartyMulProtocol m`.
* `Cslib.Crypto.Protocols.MPC.multiPartyMulIncorrectGame`: concrete `0`-error product correctness
  game.
* `Cslib.Crypto.Protocols.MPC.fullCoalitionMulInputDistinguisher`,
  `Cslib.Crypto.Protocols.MPC.detZeroSharedMulWorld`,
  `Cslib.Crypto.Protocols.MPC.detZeroMulRealGame`,
  `Cslib.Crypto.Protocols.MPC.extractPairReceivedAt`,
  `Cslib.Crypto.Protocols.MPC.pairTargetDistinguisher`: full-coalition and deterministic-zero-coin
  break constructions.

## Main results

* `Cslib.Crypto.Protocols.MPC.indistinguishableWithin_multiPartyMul`,
  `Cslib.Crypto.Protocols.MPC.indistinguishableWithin_multiPartyMul_of_proper`,
  `Cslib.Crypto.Protocols.MPC.indistinguishableWithin_multiPartyMul_same_product`: concrete
  `0`-error semi-honest privacy and proper-coalition input hiding over arbitrary `{Within}`.
* `Cslib.Crypto.Protocols.MPC.succWithin_multiPartyMulIncorrectGame_zero`: exact `0`-error
  product-sum correctness.
* `Cslib.Crypto.Protocols.MPC.not_indistinguishableWithin_multiPartyMul_fullCoalition`,
  `Cslib.Crypto.Protocols.MPC.not_indistinguishableWithin_detZeroMul_pairTarget`: exact `= 1`
  leakage refutations over arbitrary `{Within}`.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib.Probability Cslib.ProbComp Cslib.Crypto
open MultiPartyMul
open scoped ENNReal NNReal

section PrivacyAndCorrectness

/-- Concrete real joint view-and-output distinguishing game for `multiPartyMulProtocol m` on static
coalition `I` and input tuple `x`. -/
@[expose] noncomputable def multiPartyMulRealGame (m : ℕ) (I : Finset (Fin m))
    (x : Fin m → Bool × Bool)
    (D : ((i : I) → PartyView (fun _ => Bool × Bool) (fun _ => Unit)
      (multiPartyMulSchedule m) i.val) × (Fin m → Bool) → ProbComp Bool)
    (_n : ℕ) : Game :=
  ((multiPartyMulProtocol m).realJoint (sharedMulWorld 2) I x).bind fun res => ProbComp.eval (D res)

/-- Concrete ideal joint view-and-output distinguishing game for `sharedMulFunctionality m` with
simulator `multiPartyMulSim m I` on input tuple `x`. -/
@[expose] noncomputable def multiPartyMulIdealGame (m : ℕ) [NeZero m] (I : Finset (Fin m))
    (x : Fin m → Bool × Bool)
    (D : ((i : I) → PartyView (fun _ => Bool × Bool) (fun _ => Unit)
      (multiPartyMulSchedule m) i.val) × (Fin m → Bool) → ProbComp Bool)
    (_n : ℕ) : Game :=
  ProbComp.eval (idealJoint (sharedMulFunctionality m) I (multiPartyMulSim m I) x >>= D)

/-- **Concrete `0`-error semi-honest privacy of `multiPartyMulProtocol`**: over arbitrary
`{Within}`, `multiPartyMulRealGame` and `multiPartyMulIdealGame` have distinguishing advantage
`0`. -/
theorem indistinguishableWithin_multiPartyMul (m : ℕ) [NeZero m] (I : Finset (Fin m))
    (x : Fin m → Bool × Bool) {Resource : Type*}
    (Within : ℕ → Resource →
      (((i : I) → PartyView (fun _ => Bool × Bool) (fun _ => Unit)
        (multiPartyMulSchedule m) i.val) × (Fin m → Bool) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (multiPartyMulRealGame m I x) (multiPartyMulIdealGame m I x)
      Within (fun _ _ => 0) := by
  intro _ _ D _
  have hzero := (perfectSemiHonestPrivate_multiPartyMul m).semiHonestAdvantage_eq_zero I x D
  rw [semiHonestAdvantage, Game.advantage_comm] at hzero
  exact hzero.le

/-- **Concrete `0`-error proper-coalition privacy**: specialization to proper coalitions
`I ≠ Finset.univ`. -/
theorem indistinguishableWithin_multiPartyMul_of_proper (m : ℕ) [NeZero m]
    {I : Finset (Fin m)} (_hI : I ≠ Finset.univ) (x : Fin m → Bool × Bool) {Resource : Type*}
    (Within : ℕ → Resource →
      (((i : I) → PartyView (fun _ => Bool × Bool) (fun _ => Unit)
        (multiPartyMulSchedule m) i.val) × (Fin m → Bool) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (multiPartyMulRealGame m I x) (multiPartyMulIdealGame m I x)
      Within (fun _ _ => 0) :=
  indistinguishableWithin_multiPartyMul m I x Within

/-- **Concrete `0`-error input privacy across equal-product inputs**: any two input tuples agreeing
on `I` and yielding the same product `(∑ i, a_i) * (∑ i, b_i)` are `0`-indistinguishable under
`multiPartyMulRealGame` over arbitrary `{Within}` (including proper `I ≠ Finset.univ`). -/
theorem indistinguishableWithin_multiPartyMul_same_product (m : ℕ) [NeZero m]
    {I : Finset (Fin m)} {x x' : Fin m → Bool × Bool}
    (hI_in : ∀ i : I, x i.val = x' i.val)
    (hprod : (∑ i : Fin m, (x i).1) * (∑ i : Fin m, (x i).2) =
      (∑ i : Fin m, (x' i).1) * (∑ i : Fin m, (x' i).2))
    {Resource : Type*}
    (Within : ℕ → Resource →
      (((i : I) → PartyView (fun _ => Bool × Bool) (fun _ => Unit)
        (multiPartyMulSchedule m) i.val) × (Fin m → Bool) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (multiPartyMulRealGame m I x) (multiPartyMulRealGame m I x')
      Within (fun _ _ => 0) := by
  have hideal :
      multiPartyMulIdealGame m I x = multiPartyMulIdealGame m I x' := by
    funext D _
    have hrest : I.restrict x = I.restrict x' := funext fun i => hI_in i
    have hfun : sharedMulFunctionality m x = sharedMulFunctionality m x' := by
      simp only [sharedMulFunctionality, hprod]
    simp only [multiPartyMulIdealGame, idealJoint, hrest, hfun]
  have h1 := indistinguishableWithin_multiPartyMul m I x Within
  have h2 := (indistinguishableWithin_multiPartyMul m I x' Within).symm
  rw [hideal] at h1
  simpa using h1.trans h2

/-- Concrete product-sum correctness game checking whether `multiPartyMulProtocol m`'s outputs
fail to sum to `(∑ i, (x i).1) * (∑ i, (x i).2)`. -/
@[expose] noncomputable def multiPartyMulIncorrectGame (m : ℕ)
    (x : Fin m → Bool × Bool) (A : (Fin m → Bool) → ProbComp Bool) (_n : ℕ) : Game :=
  ((multiPartyMulProtocol m).evalWith (sharedMulWorld 2) x).bind fun res =>
    if (∑ i : Fin m, res.2 i) = (∑ i : Fin m, (x i).1) * (∑ i : Fin m, (x i).2) then
      PMF.pure false
    else
      ProbComp.eval (A res.2)

/-- **Concrete `0`-error product-sum correctness**: over arbitrary `{Within}`,
`multiPartyMulProtocol` never outputs incorrect product shares. -/
theorem succWithin_multiPartyMulIncorrectGame_zero (m : ℕ) (x : Fin m → Bool × Bool)
    {Resource : Type*} (Within : ℕ → Resource → ((Fin m → Bool) → ProbComp Bool) → Prop) :
    Game.SuccWithin (multiPartyMulIncorrectGame m x) Within (fun _ _ => 0) := by
  intro _ _ A _
  have hzero : multiPartyMulIncorrectGame m x A 0 = PMF.pure false := by
    simp only [multiPartyMulIncorrectGame, evalWith_multiPartyMulProtocol, pmf_norm,
      sum_realOut, ↓reduceIte, PMF.bind_const]
  change Game.succProbability (multiPartyMulIncorrectGame m x A 0) ≤ 0
  rw [hzero]
  simp [Game.succProbability]

end PrivacyAndCorrectness

section Attacks

/-- Full-coalition (`I = Finset.univ`) distinguisher checking party `j`'s recorded input in
`PartyView.input`. -/
@[expose] def fullCoalitionMulInputDistinguisher (m : ℕ) (j : Fin m) (target : Bool × Bool)
    (res : ((i : (Finset.univ : Finset (Fin m))) →
      PartyView (fun _ => Bool × Bool) (fun _ => Unit) (multiPartyMulSchedule m) i.val) ×
      (Fin m → Bool)) : ProbComp Bool :=
  pure (decide ((res.1 ⟨j, Finset.mem_univ j⟩).input = target))

/-- **Exact `= 1` full-coalition input leakage**: when `I = Finset.univ`,
`fullCoalitionMulInputDistinguisher` separates any `x, x'` differing at `x j ≠ x' j` (even when
their total products match!) with advantage `1` over arbitrary `{Within}`. -/
theorem not_indistinguishableWithin_multiPartyMul_fullCoalition (m : ℕ)
    (j : Fin m) {x x' : Fin m → Bool × Bool} (hne : x j ≠ x' j) {Resource : Type*}
    {Within : ℕ → Resource →
      (((i : (Finset.univ : Finset (Fin m))) →
        PartyView (fun _ => Bool × Bool) (fun _ => Unit) (multiPartyMulSchedule m) i.val) ×
        (Fin m → Bool) → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {res : Resource}
    (hD : Within n res (fullCoalitionMulInputDistinguisher m j (x j)))
    (hε : ε n res < 1) :
    ¬ Game.IndistinguishableWithin (multiPartyMulRealGame m Finset.univ x)
      (multiPartyMulRealGame m Finset.univ x') Within ε := by
  intro hind
  have heval : ∀ y : Fin m → Bool × Bool,
      multiPartyMulRealGame m Finset.univ y (fullCoalitionMulInputDistinguisher m j (x j)) n =
        PMF.pure (decide (y j = x j)) := by
    intro y
    simp only [multiPartyMulRealGame, Protocol.realJoint, evalWith_multiPartyMulProtocol, pmf_norm]
    refine (congrArg ((PMF.uniformOfFintype (OrderedPair m → Bool)).bind ·)
      (funext fun r => ?_)).trans (PMF.bind_const _ _)
    simp only [fullCoalitionMulInputDistinguisher, ProbComp.eval_pure, viewOfRow, Prod.map_apply,
      Finset.restrict_def]
    rfl
  have hg1 := heval x
  have hg2 := heval x'
  simp only [decide_true] at hg1
  simp only [hne.symm, decide_false] at hg2
  have hadv := hind n res (fullCoalitionMulInputDistinguisher m j (x j)) hD
  have h1 : (1 : ℝ≥0) ≤ ε n res := by
    rw [hg1, hg2, Game.advantage_pure_true_left] at hadv
    simpa [Game.failProbability] using hadv
  exact not_lt_of_ge h1 hε

/-- Deterministic zero-coin 2-party shared-multiplication world returning `0` to party `0` and
`(a₀ + a₁) * (b₀ + b₁)` to party `1`. -/
@[expose] def detZeroSharedMulWorld : MultiOracleWorld (sharedMulSpec 2) :=
  fun _ q => pure (Fin.cases false (fun _ => ((q 0).1 + (q 1).1) * ((q 0).2 + (q 1).2)))

private theorem evalWith_pairsSteps_detZero {m : ℕ} {L : List (OrderedPair m)} (hL : L.Nodup)
    (st : Fin m → (Bool × Bool) × Bool) :
    (pairsSteps L).evalWith detZeroSharedMulWorld st =
      PMF.pure (deliverCoins (fun j => (st j).1) (fun _ => false) L) := by
  induction L generalizing st with
  | nil => simp [pairsSteps, deliverCoins]
  | cons p L ih =>
    rw [List.nodup_cons] at hL
    have hans :
        ProbComp.eval (detZeroSharedMulWorld () (fun s => (st (pairEmbedding p s)).1)) =
          PMF.pure (pairAnswer (fun j => (st j).1) p false) := by
      simp only [detZeroSharedMulWorld, ProbComp.eval_pure]
      refine congrArg PMF.pure (funext fun s => ?_)
      fin_cases s
      · dsimp [detZeroSharedMulWorld, pairAnswer]
        rw [show (0 : Fin 2) = Fin.castLE (Nat.le_succ 1) 0 from rfl, completeShares_castLE]
      · dsimp [detZeroSharedMulWorld, pairAnswer, pairTarget]
        rw [show (1 : Fin 2) = ⊤ from rfl, completeShares_top, BooleanRing.sub_eq_add,
          Fin.sum_univ_one]
        change _ = _ + (0 : Bool)
        exact (add_zero _).symm
    have hupd := deliverCoins_update_of_not_mem (fun j => (st j).1) (fun _ => false) hL.1 false
    have hzero : Function.update (fun _ : OrderedPair m => false) p false = fun _ => false :=
      Function.update_eq_self p (fun _ : OrderedPair m => false)
    rw [hzero] at hupd
    simp only [pairsSteps, Steps.evalWith_oracle, Steps.evalWith_mapState, hans, ih hL.2,
      pmf_norm]
    refine congrArg PMF.pure (funext fun i => Prod.ext rfl ?_)
    exact congrFun hupd.symm i

private theorem evalWith_multiPartyMulProtocol_detZero (m : ℕ) (x : Fin m → Bool × Bool) :
    (multiPartyMulProtocol m).evalWith detZeroSharedMulWorld x =
      PMF.pure (fun i => viewOfRow i (x i) (matrixOfCoins x (fun _ => false) i),
        realOut x (fun _ => false)) := by
  rw [Protocol.evalWith_eq]
  change (ProbComp.eval (OracleComp.pi (fun _ : Fin m => (pure () : ProbComp Unit)))).bind _ = _
  rw [ProbComp.eval_pi_pure, PMF.pure_bind]
  simp only [multiPartyMulProtocol, Steps.evalWith_mapState,
    evalWith_pairsSteps_detZero (nodup_orderedPairs m), pmf_norm]
  refine congrArg PMF.pure (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · refine PartyView.ext rfl rfl ?_
    exact deliverCoins_eq_receivedScheduleOfRow x (fun _ => false) (orderedPairs m) i
  · change (multiPartyMulProtocol m).outputOfView i
        ⟨x i, (), deliverCoins x (fun _ => false) (orderedPairs m) i⟩ = _
    rw [outputOfView_multiPartyMulProtocol, deliverCoins_eq_receivedScheduleOfRow,
      sumReceivedShares_receivedScheduleOfRow i (matrixOfCoins x (fun _ => false) i)
        (matrixOfCoins_self x (fun _ => false) i)]
    rfl

/-- Concrete game executing `multiPartyMulProtocol m` inside the deterministic zero-coin oracle
world `detZeroSharedMulWorld`. -/
@[expose] noncomputable def detZeroMulRealGame (m : ℕ) (I : Finset (Fin m))
    (x : Fin m → Bool × Bool)
    (D : ((i : I) → PartyView (fun _ => Bool × Bool) (fun _ => Unit)
      (multiPartyMulSchedule m) i.val) × (Fin m → Bool) → ProbComp Bool)
    (_n : ℕ) : Game :=
  ((multiPartyMulProtocol m).realJoint detZeroSharedMulWorld I x).bind fun res =>
    ProbComp.eval (D res)

/-- Extract party `i`'s received oracle share for ordered pair `p` from a `pairsSchedule L`
transcript. -/
@[expose] def extractPairReceivedAt {m : ℕ} :
    (L : List (OrderedPair m)) → OrderedPair m → (i : Fin m) → (pairsSchedule L).Received i → Bool
  | [], _, _, _ => false
  | q :: L, p, i, r =>
    if q = p then extractPairShare q i r.1 else extractPairReceivedAt L p i r.2

private theorem extractPairReceivedAt_receivedScheduleOfRow {m : ℕ} {L : List (OrderedPair m)}
    (hL : L.Nodup) {p : OrderedPair m} (hp : p ∈ L) (i : Fin m) (row_i : Fin m → Bool) :
    extractPairReceivedAt L p i (receivedScheduleOfRow i row_i L) =
      extractPairShare p i (receivedPairOfRow p i row_i) := by
  induction L with
  | nil => simp at hp
  | cons q L ih =>
    rw [List.nodup_cons] at hL
    rw [List.mem_cons] at hp
    rcases hp with rfl | hpL
    · simp [extractPairReceivedAt, receivedScheduleOfRow]
    · have hne : q ≠ p := fun h => hL.1 (h ▸ hpL)
      simp [extractPairReceivedAt, receivedScheduleOfRow, hne, ih hL.2 hpL]

private theorem mem_orderedPairs {m : ℕ} (p : OrderedPair m) : p ∈ orderedPairs m := by
  simp only [orderedPairs, List.mem_flatMap, List.mem_finRange, List.mem_filterMap, true_and]
  exact ⟨p.first, p.second, by simp [p.first_lt_second]⟩

/-- Distinguisher reading corrupted party `i₀`'s share from pair `⟨(j₀, i₀), hj⟩` in
`orderedPairs m` and testing equality with `target`. -/
@[expose] def pairTargetDistinguisher {m : ℕ} (I : Finset (Fin m)) {j₀ i₀ : Fin m}
    (hj : j₀ < i₀) (hi₀ : i₀ ∈ I) (target : Bool)
    (res : ((i : I) → PartyView (fun _ => Bool × Bool) (fun _ => Unit)
      (multiPartyMulSchedule m) i.val) × (Fin m → Bool)) : ProbComp Bool :=
  pure (decide
    (extractPairReceivedAt (orderedPairs m) ⟨(j₀, i₀), hj⟩ i₀
      (res.1 ⟨i₀, hi₀⟩).received = target))

/-- **Exact `= 1` deterministic zero-coin leakage break**: in `detZeroSharedMulWorld`, even for a
proper coalition `I` containing `i₀`, `pairTargetDistinguisher` recovers `pairTarget x i₀ j₀` with
advantage `1`, separating any two input tuples with `pairTarget x i₀ j₀ ≠ pairTarget x' i₀ j₀`
(even with identical global product and identical `I`-inputs) over arbitrary `{Within}`. -/
theorem not_indistinguishableWithin_detZeroMul_pairTarget {m : ℕ} {I : Finset (Fin m)}
    {j₀ i₀ : Fin m} (hj : j₀ < i₀) (hi₀ : i₀ ∈ I) {x x' : Fin m → Bool × Bool}
    (hne : pairTarget x i₀ j₀ ≠ pairTarget x' i₀ j₀) {Resource : Type*}
    {Within : ℕ → Resource →
      (((i : I) → PartyView (fun _ => Bool × Bool) (fun _ => Unit)
        (multiPartyMulSchedule m) i.val) × (Fin m → Bool) → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {res : Resource}
    (hD : Within n res (pairTargetDistinguisher I hj hi₀ (pairTarget x i₀ j₀)))
    (hε : ε n res < 1) :
    ¬ Game.IndistinguishableWithin (detZeroMulRealGame m I x) (detZeroMulRealGame m I x')
      Within ε := by
  intro hind
  have heval : ∀ y : Fin m → Bool × Bool,
      detZeroMulRealGame m I y (pairTargetDistinguisher I hj hi₀ (pairTarget x i₀ j₀)) n =
        PMF.pure (decide (pairTarget y i₀ j₀ = pairTarget x i₀ j₀)) := by
    intro y
    have hnot : ¬ i₀ < j₀ := not_lt_of_gt hj
    have hji : j₀ ≠ i₀ := ne_of_lt hj
    simp only [detZeroMulRealGame, Protocol.realJoint, evalWith_multiPartyMulProtocol_detZero,
      pmf_norm, pairTargetDistinguisher, ProbComp.eval_pure, viewOfRow, Prod.map_apply,
      Finset.restrict_def]
    rw [extractPairReceivedAt_receivedScheduleOfRow (nodup_orderedPairs m)
      (mem_orderedPairs ⟨(j₀, i₀), hj⟩), extractPairShare_receivedPairOfRow]
    simp only [matrixOfCoins, hji, hnot, hj, OrderedPair.first, ↓reduceIte, ↓reduceDIte]
    change PMF.pure (decide ((0 : Bool) + ((0 : Bool) + pairTarget y i₀ j₀) =
      pairTarget x i₀ j₀)) = _
    rw [zero_add, zero_add]
  have hg1 := heval x
  have hg2 := heval x'
  simp only [decide_true] at hg1
  simp only [hne.symm, decide_false] at hg2
  have hadv := hind n res (pairTargetDistinguisher I hj hi₀ (pairTarget x i₀ j₀)) hD
  have h1 : (1 : ℝ≥0) ≤ ε n res := by
    rw [hg1, hg2, Game.advantage_pure_true_left] at hadv
    simpa [Game.failProbability] using hadv
  exact not_lt_of_ge h1 hε

end Attacks

end Cslib.Crypto.Protocols.MPC
