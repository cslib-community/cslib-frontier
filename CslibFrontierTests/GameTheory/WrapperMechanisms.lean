/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.GameTheory.Mechanism.Approximation.Wrapper
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Checked tests for wrapper mechanisms and undominated-strategy implementation (NRTV Ch. 12 §12.5)

Non-vacuous client examples and boundary witnesses for
`CslibFrontier.GameTheory.Mechanism.Approximation.Wrapper`:

* `SingleValuePlayer` evaluation, upward closure, normalization, and `IsFeasibleAlloc` positive
  and negative instances;
* a three-bidder overlapping known single-minded (`KSM-PROC`) auction with `v_max = 4` running
  multiple rounds of bid doubling and winner switching, verifying exact execution, Lemma 12.38
  (`termRound = 3 ≤ 5`), Proposition 12.41 (dominant strategy and power-of-two tie behavior), and
  the intermediate game-theoretic step `ksmProc_isDominantStrategyImpl_of_alg`;
* a three-bidder, four-item multi-minded single-value (`1-CA-PROC`) auction (`√4 = 2`) exercising
  bundle shrinking, `GREEDY` blocking, first-time shrink disjointness, winner replacement, and
  retirement, verifying exact execution (`termRound = 3 ≤ 5`), an explicit out-of-`D` strategy
  **strictly weakly dominated** (`WeaklyDominates`, with explicit strict-improvement opponent
  profile) by `dominateOneCaStrategy`, Lemma 12.47, Claim 12.50, and the intermediate step
  `oneCaProc_isVeryWeaklyDominatedClassImpl`;
* tight `v_max = 1` boundary tests showing `termRound = 1 = 2 * 0 + 1` is sharp for Lemma 12.38,
  alongside the checked `m = 100` unit-value welfare-collapse counterexample proving that
  `stSilent ∉ oneCaStrategyClass` is dominant (hence `IsUndominated`) and refuting
  `IsUndominatedImpl` for `oneCaProc` at `c = 13 + 8 * √100 = 93 < 100`;
* a checked `p.value = 3 > 1` forced-loss boundary witness (`N = Fin 2, M = Fin 1`) exhibiting an
  explicit `stForced ∉ oneCaStrategyClass` that is dominant (hence `IsUndominated`) and therefore
  not strictly weakly dominated by `dominateOneCaStrategy`;
* a positive non-vacuous witness of genuine `WrapperProc.IsUndominatedImpl` (2-bidder overlapping
  `KSM-PROC` with `v = 3`), exercising strict `WeaklyDominates` on an out-of-`D` strategy and
  applying `WrapperProc.IsUndominatedImpl.approx_of_isUndominated`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GameTheory.WrapperMechanisms

open Cslib.GameTheory.Mechanism.Wrapper

/-- Helper to evaluate `Finset.sort` on small concrete finite sets. -/
private theorem finset_sort_eq {α : Type*} {s : Finset α} {r : α → α → Prop}
    {dr : DecidableRel r} {ht : IsTrans α r} {ha : Std.Antisymm r} {htot : Std.Total r}
    (l : List α) (hnodup : l.Nodup) (hmem : ∀ x, x ∈ s ↔ x ∈ l) (hpair : l.Pairwise r) :
    @Finset.sort α s r dr ht ha htot = l :=
  ((List.perm_ext_iff_of_nodup (s.sort_nodup r) hnodup).2 fun x => by
    rw [Finset.mem_sort, hmem]).eq_of_pairwise
    (fun _ _ _ _ h1 h2 => ha.antisymm _ _ h1 h2) (s.pairwise_sort r) hpair

private theorem termRound_eq {N M Strat : Type*} [Fintype N] [DecidableEq N]
    {P : WrapperProc N M Strat} {σ : N → Strat} {k : ℕ}
    (hk : TerminatedAt P σ k) (hprev : ∀ j < k, ¬ TerminatedAt P σ j) :
    termRound P σ = k :=
  Nat.le_antisymm (termRound_le_of_terminatedAt hk)
    (not_lt.1 fun hlt => hprev _ hlt (termRound_spec ⟨k, hk⟩))

private theorem utility_of_mem_winners {N M Strat : Type*} [Fintype N] [DecidableEq N]
    {P : WrapperProc N M Strat} {σ : N → Strat} {p : SingleValuePlayer M} {i : N} {k : ℕ}
    (hT : TerminatedAt P σ k) (hJ : termRound P σ = k)
    (hi : i ∈ (wrapperState P σ k).winners) :
    P.utility σ p i =
      p.eval ((wrapperState P σ k).bundle i) - ((wrapperState P σ k).val i : ℝ) := by
  classical
  simp [WrapperProc.utility, WrapperProc.alloc, WrapperProc.payment,
    show Terminates P σ from ⟨k, hT⟩, hJ, hi]

private theorem utility_of_notMem_winners {N M Strat : Type*} [Fintype N] [DecidableEq N]
    {P : WrapperProc N M Strat} {σ : N → Strat} {p : SingleValuePlayer M} {i : N} {k : ℕ}
    (hT : TerminatedAt P σ k) (hJ : termRound P σ = k)
    (hi : i ∉ (wrapperState P σ k).winners) :
    P.utility σ p i = 0 := by
  classical
  simp [WrapperProc.utility, WrapperProc.alloc, WrapperProc.payment,
    show Terminates P σ from ⟨k, hT⟩, hJ, hi]

private theorem wrapperState_succ_eq_mk {N M Strat : Type*} [Fintype N] [DecidableEq N]
    {P : WrapperProc N M Strat} {σ : N → Strat} {k : ℕ} {st : WrapperState N M}
    {past : List (WrapperState N M)} {W' L' : Finset N} {b' : N → Finset M} {v' : N → ℕ}
    (hst : wrapperState P σ k = st)
    (hproc : P.proc σ past st = (W', b')) (hpast : (wrapperRunHist P σ k).2 = past)
    (hnt : st.winners ∪ st.losers ≠ Finset.univ)
    (hv : ∀ i, (if i ∈ W' ∪ st.losers then st.val i
      else if P.chooseDouble (σ i) past st W' b' then 2 * st.val i else 0) = v' i)
    (hL : ∀ i, v' i = 0 ↔ i ∈ L') :
    wrapperState P σ (k + 1) = ⟨v', b', W', L'⟩ := by
  change wrapperNext P σ (wrapperRunHist P σ k).2 (wrapperState P σ k) = _
  rw [hst, hpast, wrapperNext, ite_eq_right hnt, hproc]
  simp only [WrapperState.mk.injEq]
  refine ⟨funext hv, trivial, trivial, Finset.ext fun i => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hv i, hL i]

private theorem double_decide_spec (v k : ℕ) :
    ((k : ℝ) < 2 * (v : ℝ) → decide (2 * v < k) = false) ∧
      (2 * (v : ℝ) < (k : ℝ) → decide (2 * v < k) = true) := by
  have hiff : 2 * v < k ↔ 2 * (v : ℝ) < (k : ℝ) := by exact_mod_cast Iff.rfl
  exact ⟨fun h => decide_eq_false (hiff.not.2 (not_lt.2 h.le)),
    fun h => decide_eq_true (hiff.2 h)⟩

/-! ### 1. Basic `SingleValuePlayer` and `IsFeasibleAlloc` witnesses -/

private def multiMindedPlayer : SingleValuePlayer (Fin 4) where
  value := 4
  desired := {s | ({0, 1} : Finset (Fin 4)) ⊆ s ∨ ({2, 3} : Finset (Fin 4)) ⊆ s}
  one_le_value := by norm_num
  empty_not_mem := by
    rintro (h | h)
    · exact absurd (h (by decide : (0 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)))) (by decide)
    · exact absurd (h (by decide : (2 : Fin 4) ∈ ({2, 3} : Finset (Fin 4)))) (by decide)
  desired_nonempty := ⟨{0, 1}, Or.inl Finset.Subset.rfl⟩
  upward_closed := by
    intro s t hs hst
    rcases hs with h | h
    · exact Or.inl (h.trans hst)
    · exact Or.inr (h.trans hst)

example : multiMindedPlayer.eval {0, 1} = 4 :=
  multiMindedPlayer.eval_of_mem (Or.inl Finset.Subset.rfl)

example : multiMindedPlayer.eval {2, 3} = 4 :=
  multiMindedPlayer.eval_of_mem (Or.inr Finset.Subset.rfl)

example : multiMindedPlayer.eval {0, 2} = 0 := by
  apply multiMindedPlayer.eval_of_not_mem
  rintro (h | h)
  · exact absurd (h (by decide : (1 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)))) (by decide)
  · exact absurd (h (by decide : (3 : Fin 4) ∈ ({2, 3} : Finset (Fin 4)))) (by decide)

example : multiMindedPlayer.eval ∅ = 0 := multiMindedPlayer.eval_empty

private def goodAlloc : Fin 2 → Finset (Fin 4)
  | 0 => {0, 1}
  | 1 => {2, 3}

private def badAlloc : Fin 2 → Finset (Fin 4)
  | 0 => {0, 1}
  | 1 => {1, 2}

example : IsFeasibleAlloc goodAlloc := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · decide
  · decide
  · exact (hij rfl).elim

example : ¬ IsFeasibleAlloc badAlloc := by
  intro h
  have hd : Disjoint (badAlloc 0) (badAlloc 1) := h (by decide)
  exact Finset.disjoint_left.1 hd (by decide : (1 : Fin 4) ∈ badAlloc 0) (by decide)

/-! ### 2. Concrete KSM auction (`Wrapper + KSM-PROC`, Lemma 12.38 & Theorem 12.45) -/

private def ksmBundle : Fin 3 → Finset (Fin 3)
  | 0 => {0, 1}
  | 1 => {1, 2}
  | 2 => {0, 2}

private theorem ksmBundle_nonempty (i : Fin 3) : (ksmBundle i).Nonempty := by
  fin_cases i <;> decide

private noncomputable def ksmVal : Fin 3 → ℝ
  | 0 => 4
  | 1 => 3
  | 2 => 3 / 2

private theorem ksmVal_ge_one (i : Fin 3) : 1 ≤ ksmVal i := by
  fin_cases i <;> norm_num [ksmVal]

private theorem ksmVal_le_four (i : Fin 3) : ksmVal i ≤ 4 := by
  fin_cases i <;> norm_num [ksmVal]

/-- Exact maximum-single-bidder algorithm for pairwise-overlapping bundles (`1`-approximation). -/
private noncomputable def ksmMaxAlg (w : Fin 3 → ℝ) : Finset (Fin 3) := by
  classical
  exact if w 1 ≤ w 0 ∧ w 2 ≤ w 0 then {0} else if w 2 ≤ w 1 then {1} else {2}

private theorem ksmMaxAlg_feas (w : Fin 3 → ℝ) (_ : ∀ i, 0 ≤ w i) :
    (ksmMaxAlg w : Set (Fin 3)).PairwiseDisjoint ksmBundle := by
  classical
  unfold ksmMaxAlg
  split_ifs <;> simp only [Finset.coe_singleton, Set.pairwiseDisjoint_singleton]

private theorem ksmMaxAlg_approx (w : Fin 3 → ℝ) (hw : ∀ i, 0 ≤ w i) (W : Finset (Fin 3))
    (hpw : (W : Set (Fin 3)).PairwiseDisjoint ksmBundle) :
    ∑ i ∈ W, w i ≤ 1 * ∑ i ∈ ksmMaxAlg w, w i := by
  classical
  rw [one_mul]
  have hcard : W.card ≤ 1 := by
    by_contra hgt
    obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.1 (Nat.lt_of_not_ge hgt)
    have hd : Disjoint (ksmBundle a) (ksmBundle b) := hpw ha hb hne
    fin_cases a <;> fin_cases b
    · exact hne rfl
    · exact Finset.disjoint_left.1 hd (by decide : (1 : Fin 3) ∈ ksmBundle 0) (by decide)
    · exact Finset.disjoint_left.1 hd (by decide : (0 : Fin 3) ∈ ksmBundle 0) (by decide)
    · exact Finset.disjoint_left.1 hd (by decide : (1 : Fin 3) ∈ ksmBundle 1) (by decide)
    · exact hne rfl
    · exact Finset.disjoint_left.1 hd (by decide : (2 : Fin 3) ∈ ksmBundle 1) (by decide)
    · exact Finset.disjoint_left.1 hd (by decide : (0 : Fin 3) ∈ ksmBundle 2) (by decide)
    · exact Finset.disjoint_left.1 hd (by decide : (2 : Fin 3) ∈ ksmBundle 2) (by decide)
    · exact hne rfl
  have hmax : ∀ i : Fin 3, w i ≤ ∑ k ∈ ksmMaxAlg w, w k := by
    intro i
    unfold ksmMaxAlg
    split_ifs with h1 h2
    · rw [Finset.sum_singleton]
      match i with
      | 0 => exact le_rfl
      | 1 => exact h1.1
      | 2 => exact h1.2
    · rw [Finset.sum_singleton]
      push Not at h1
      match i with
      | 0 =>
        by_cases h01 : w 1 ≤ w 0
        · linarith [h1 h01, h2]
        · linarith
      | 1 => exact le_rfl
      | 2 => exact h2
    · rw [Finset.sum_singleton]
      push Not at h1 h2
      match i with
      | 0 =>
        by_cases h01 : w 1 ≤ w 0
        · linarith [h1 h01]
        · linarith
      | 1 => linarith
      | 2 => exact le_rfl
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hcard with h0 | h1
  · rw [Finset.card_eq_zero.1 h0, Finset.sum_empty]
    exact Finset.sum_nonneg fun i _ => hw i
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h1
    rw [Finset.sum_singleton]
    exact hmax i

/-- Computable natural-number KSM strategy equivalent to `ksmDominantStrategy` on `ksmVal`. -/
private def ksmCompStrat (i : Fin 3) : KsmStrategy (Fin 3) (Fin 3) :=
  fun _ st _ _ =>
    match i with
    | 0 => decide (2 * st.val 0 < 4)
    | 1 => decide (2 * st.val 1 < 3)
    | 2 => decide (4 * st.val 2 < 3)

private theorem ksmCompStrat_eq_dominant (i : Fin 3) :
    ksmCompStrat i = ksmDominantStrategy i (ksmVal i) := by
  funext past st W' s'
  classical
  match i with
  | ⟨0, _⟩ =>
    change decide (2 * st.val 0 < 4) = decide (2 * (st.val 0 : ℝ) < 4)
    apply Bool.eq_iff_iff.2
    simp only [decide_eq_true_eq]
    constructor <;> intro h
    · have : ((2 * st.val 0 : ℕ) : ℝ) < (4 : ℕ) := by exact_mod_cast h
      push_cast at this; linarith
    · have : ((2 * st.val 0 : ℕ) : ℝ) < (4 : ℕ) := by push_cast; linarith
      exact_mod_cast this
  | ⟨1, _⟩ =>
    change decide (2 * st.val 1 < 3) = decide (2 * (st.val 1 : ℝ) < 3)
    apply Bool.eq_iff_iff.2
    simp only [decide_eq_true_eq]
    constructor <;> intro h
    · have : ((2 * st.val 1 : ℕ) : ℝ) < (3 : ℕ) := by exact_mod_cast h
      push_cast at this; linarith
    · have : ((2 * st.val 1 : ℕ) : ℝ) < (3 : ℕ) := by push_cast; linarith
      exact_mod_cast this
  | ⟨2, _⟩ =>
    change decide (4 * st.val 2 < 3) = decide (2 * (st.val 2 : ℝ) < 3 / 2)
    apply Bool.eq_iff_iff.2
    simp only [decide_eq_true_eq]
    constructor <;> intro h
    · have : ((4 * st.val 2 : ℕ) : ℝ) < (3 : ℕ) := by exact_mod_cast h
      push_cast at this; linarith
    · have : ((4 * st.val 2 : ℕ) : ℝ) < (3 : ℕ) := by push_cast; linarith
      exact_mod_cast this

/-- Game-theoretic KSM wrapper step (`ksmProc_isDominantStrategyImpl_of_alg`) instantiated on our
3-bidder KSM auction with `v_max = 4` (`c = 1`, factor `1 + 2 * (2 * Nat.log 2 4 + 1) * 1 = 11`). -/
example :
    let players := fun i =>
      SingleValuePlayer.singleMinded (ksmBundle i) (ksmBundle_nonempty i) (ksmVal i)
        (ksmVal_ge_one i)
    (ksmProc ksmBundle ksmMaxAlg).IsDominantStrategyImpl players
      (fun i => ksmDominantStrategy i (ksmVal i)) 11 := by
  have h := ksmProc_isDominantStrategyImpl_of_alg ksmBundle ksmBundle_nonempty ksmVal ksmVal_ge_one
    ksmVal_le_four (c := 1) (by norm_num) ksmMaxAlg_feas ksmMaxAlg_approx
  have hlog : Nat.log 2 ⌊(4 : ℝ)⌋₊ = 2 := by
    have hf : ⌊(4 : ℝ)⌋₊ = 4 := by norm_num
    rw [hf]; decide
  simpa only [hlog, Nat.cast_ofNat, mul_one,
    show (1 : ℝ) + 2 * (2 * 2 + 1) = 11 by norm_num] using h

/-- **Proposition 12.41** power-of-two tie witness: at `v = 4` and `st.val 0 = 2`,
`ksmDominantStrategy` retires (`false`) since `4 / 2 ≤ 2 ≤ 4`. -/
example (past : List (WrapperState (Fin 3) (Fin 3))) (W' : Finset (Fin 3))
    (s' : Fin 3 → Finset (Fin 3)) :
    let st : WrapperState (Fin 3) (Fin 3) := ⟨fun _ => 2, ksmBundle, ∅, ∅⟩
    ksmDominantStrategy (0 : Fin 3) 4 past st W' s' = false := by
  intro st
  rw [ksmDominantStrategy_retire_iff (0 : Fin 3) past st W' s' (by norm_num [st])]
  norm_num [st]

private theorem univ_sort_fin3 :
    (Finset.univ : Finset (Fin 3)).sort (· ≤ ·) = [0, 1, 2] :=
  finset_sort_eq [0, 1, 2] (by decide)
    (fun x => by fin_cases x <;> decide) (by decide)

private theorem ksmExtendPareto_singleton (L : Finset (Fin 3)) (w : Fin 3) :
    ksmExtendPareto ksmBundle L {w} = {w} := by
  have hno : ∀ a : Fin 3,
      ¬ (a ∉ L ∧ a ∉ ({w} : Finset (Fin 3)) ∧
          ∀ k ∈ ({w} : Finset (Fin 3)), Disjoint (ksmBundle a) (ksmBundle k)) := by
    intro a ⟨_, hnw, hd⟩
    have hdw : Disjoint (ksmBundle a) (ksmBundle w) := hd w (Finset.mem_singleton_self w)
    fin_cases a <;> fin_cases w
    · exact hnw (Finset.mem_singleton_self _)
    · exact Finset.disjoint_left.1 hdw (by decide : (1 : Fin 3) ∈ ksmBundle 0) (by decide)
    · exact Finset.disjoint_left.1 hdw (by decide : (0 : Fin 3) ∈ ksmBundle 0) (by decide)
    · exact Finset.disjoint_left.1 hdw (by decide : (1 : Fin 3) ∈ ksmBundle 1) (by decide)
    · exact hnw (Finset.mem_singleton_self _)
    · exact Finset.disjoint_left.1 hdw (by decide : (2 : Fin 3) ∈ ksmBundle 1) (by decide)
    · exact Finset.disjoint_left.1 hdw (by decide : (0 : Fin 3) ∈ ksmBundle 2) (by decide)
    · exact Finset.disjoint_left.1 hdw (by decide : (2 : Fin 3) ∈ ksmBundle 2) (by decide)
    · exact hnw (Finset.mem_singleton_self _)
  rw [ksmExtendPareto, univ_sort_fin3]
  simp only [List.foldl_cons, List.foldl_nil, hno 0, hno 1, hno 2, ↓reduceIte]

/-- Exact multi-round trace of `Wrapper + KSM-PROC` on the 3-bidder overlapping auction:
terminates at `J = 3 ≤ 5 = 2 * Nat.log 2 4 + 1` with winner `{0}` paying `2` and welfare `4`. -/
example :
    let P := ksmProc ksmBundle ksmMaxAlg
    let σ := fun i => ksmDominantStrategy (M := Fin 3) i (ksmVal i)
    ¬ TerminatedAt P σ 0 ∧
    ¬ TerminatedAt P σ 1 ∧
    ¬ TerminatedAt P σ 2 ∧
    TerminatedAt P σ 3 ∧
    termRound P σ = 3 ∧
    (wrapperState P σ 3).winners = {0} ∧
    (wrapperState P σ 3).losers = {1, 2} ∧
    (wrapperState P σ 3).val 0 = 2 := by
  classical
  set P := ksmProc ksmBundle ksmMaxAlg
  have hσ : (fun i => ksmDominantStrategy (M := Fin 3) i (ksmVal i)) = ksmCompStrat :=
    funext fun i => (ksmCompStrat_eq_dominant i).symm
  rw [hσ]
  -- Helper to characterize `ksmProc.proc` on any state with at least one positive bid.
  have hst0 : wrapperState P ksmCompStrat 0 = ⟨fun _ => 1, ksmBundle, ∅, ∅⟩ := rfl
  have h0T : ¬ TerminatedAt P ksmCompStrat 0 := by
    rw [TerminatedAt, hst0]; decide
  have hst1 : wrapperState P ksmCompStrat 1 =
      ⟨![1, 2, 0], ksmBundle, {0}, {2}⟩ := by
    have hstep : wrapperState P ksmCompStrat 1 =
        wrapperNext P ksmCompStrat [] (wrapperState P ksmCompStrat 0) := rfl
    rw [hstep, hst0, wrapperNext]
    have hnt : (∅ : Finset (Fin 3)) ∪ ∅ ≠ Finset.univ := by decide
    simp only [hnt, ↓reduceIte, P, ksmProc, ksmMaxAlg, Nat.cast_one, le_refl, and_self]
    have hf : (({0} : Finset (Fin 3)).filter fun i => 0 < (1 : ℕ)) = {0} := by decide
    simp only [hf, Finset.sum_empty, Finset.sum_singleton, Nat.zero_le, ↓reduceIte,
      ksmExtendPareto_singleton, WrapperState.mk.injEq]
    refine ⟨?_, trivial, trivial, ?_⟩
    · funext i; fin_cases i <;> decide
    · ext i; fin_cases i <;> decide
  have h1T : ¬ TerminatedAt P ksmCompStrat 1 := by
    rw [TerminatedAt, hst1]; decide
  have hst2 : wrapperState P ksmCompStrat 2 =
      ⟨![2, 2, 0], ksmBundle, {1}, {2}⟩ := by
    have hstep : wrapperState P ksmCompStrat 2 =
        wrapperNext P ksmCompStrat (wrapperRunHist P ksmCompStrat 1).2
          (wrapperState P ksmCompStrat 1) := rfl
    rw [hstep, hst1, wrapperNext]
    have hnt : ({0} : Finset (Fin 3)) ∪ {2} ≠ Finset.univ := by decide
    simp only [hnt, ↓reduceIte, P, ksmProc, ksmMaxAlg]
    have hmax1 :
        (if ((![1, 2, 0] : Fin 3 → ℕ) 1 : ℝ) ≤ ((![1, 2, 0] : Fin 3 → ℕ) 0 : ℝ) ∧
            ((![1, 2, 0] : Fin 3 → ℕ) 2 : ℝ) ≤ ((![1, 2, 0] : Fin 3 → ℕ) 0 : ℝ)
         then ({0} : Finset (Fin 3))
         else if ((![1, 2, 0] : Fin 3 → ℕ) 2 : ℝ) ≤ ((![1, 2, 0] : Fin 3 → ℕ) 1 : ℝ)
         then {1} else {2}) = {1} := by norm_num
    simp only [hmax1]
    have hf : (({1} : Finset (Fin 3)).filter fun i => 0 < (![1, 2, 0] : Fin 3 → ℕ) i) = {1} := by
      decide
    simp only [hf, Finset.sum_singleton, Matrix.cons_val_zero, Matrix.cons_val_one,
      show (1 : ℕ) ≤ 2 by decide, ↓reduceIte, ksmExtendPareto_singleton, WrapperState.mk.injEq]
    refine ⟨?_, trivial, trivial, ?_⟩
    · funext i; fin_cases i <;> decide
    · ext i; fin_cases i <;> decide
  have h2T : ¬ TerminatedAt P ksmCompStrat 2 := by
    rw [TerminatedAt, hst2]; decide
  have hst3 : wrapperState P ksmCompStrat 3 =
      ⟨![2, 0, 0], ksmBundle, {0}, {1, 2}⟩ := by
    have hstep : wrapperState P ksmCompStrat 3 =
        wrapperNext P ksmCompStrat (wrapperRunHist P ksmCompStrat 2).2
          (wrapperState P ksmCompStrat 2) := rfl
    rw [hstep, hst2, wrapperNext]
    have hnt : ({1} : Finset (Fin 3)) ∪ {2} ≠ Finset.univ := by decide
    simp only [hnt, ↓reduceIte, P, ksmProc, ksmMaxAlg]
    have hmax0 :
        (if ((![2, 2, 0] : Fin 3 → ℕ) 1 : ℝ) ≤ ((![2, 2, 0] : Fin 3 → ℕ) 0 : ℝ) ∧
            ((![2, 2, 0] : Fin 3 → ℕ) 2 : ℝ) ≤ ((![2, 2, 0] : Fin 3 → ℕ) 0 : ℝ)
         then ({0} : Finset (Fin 3))
         else if ((![2, 2, 0] : Fin 3 → ℕ) 2 : ℝ) ≤ ((![2, 2, 0] : Fin 3 → ℕ) 1 : ℝ)
         then {1} else {2}) = {0} := by norm_num
    simp only [hmax0]
    have hf : (({0} : Finset (Fin 3)).filter fun i => 0 < (![2, 2, 0] : Fin 3 → ℕ) i) = {0} := by
      decide
    simp only [hf, Finset.sum_singleton, Matrix.cons_val_zero, Matrix.cons_val_one,
      le_refl, ↓reduceIte, ksmExtendPareto_singleton, WrapperState.mk.injEq]
    refine ⟨?_, trivial, trivial, ?_⟩
    · funext i; fin_cases i <;> decide
    · ext i; fin_cases i <;> decide
  have h3T : TerminatedAt P ksmCompStrat 3 := by
    rw [TerminatedAt, hst3]; decide
  have hJ : termRound P ksmCompStrat = 3 :=
    termRound_eq h3T fun
      | 0, _ => h0T
      | 1, _ => h1T
      | 2, _ => h2T
      | _ + 3, hj => absurd hj (by omega)
  exact ⟨h0T, h1T, h2T, h3T, hJ, by rw [hst3], by rw [hst3], by rw [hst3]; rfl⟩

/-! ### 3. Concrete multi-minded `1-CA-PROC` auction (weak dominance & Theorem 12.51) -/

private def oneCaPlayers : Fin 3 → SingleValuePlayer (Fin 4)
  | 0 => multiMindedPlayer
  | 1 => SingleValuePlayer.singleMinded {0, 1} (by decide) 3 (by norm_num)
  | 2 => SingleValuePlayer.singleMinded {2, 3} (by decide) 2 (by norm_num)

private theorem oneCaPlayers_le_four (i : Fin 3) : (oneCaPlayers i).value ≤ 4 := by
  fin_cases i <;> norm_num [oneCaPlayers, multiMindedPlayer, SingleValuePlayer.singleMinded]

/-- Explicit computable strategies in `oneCaStrategyClass` for `oneCaPlayers`. -/
private def oneCaGoodStrat : Fin 3 → OneCaStrategy (Fin 3) (Fin 4)
  | 0 =>
    { shrink := fun view =>
        if IsValidShrink view.currentGreedy view.currentBundles (view.state.bundle 0) {0, 1} then
          some {0, 1}
        else if IsValidShrink view.currentGreedy view.currentBundles (view.state.bundle 0) {2, 3}
          then some {2, 3}
        else none
      double := fun _ st _ _ => decide (2 * st.val 0 < 4) }
  | 1 =>
    { shrink := fun view =>
        if IsValidShrink view.currentGreedy view.currentBundles (view.state.bundle 1) {0, 1} then
          some {0, 1}
        else none
      double := fun _ st _ _ => decide (2 * st.val 1 < 3) }
  | 2 =>
    { shrink := fun view =>
        if IsValidShrink view.currentGreedy view.currentBundles (view.state.bundle 2) {2, 3} then
          some {2, 3}
        else none
      double := fun _ st _ _ => decide (2 * st.val 2 < 2) }

private theorem sqrt_fin4 : Nat.sqrt (Fintype.card (Fin 4)) = 2 := by
  rw [Fintype.card_fin]
  exact (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm

private theorem oneCaGoodStrat_mem (i : Fin 3) :
    oneCaGoodStrat i ∈ oneCaStrategyClass (oneCaPlayers i) i := by
  match i with
  | 0 =>
    refine ⟨?_, ?_, fun _ st _ _ => double_decide_spec (st.val 0) 4⟩
    · intro view b hsh _
      simp only [oneCaGoodStrat] at hsh
      split_ifs at hsh <;> cases hsh
      · exact Or.inl Finset.Subset.rfl
      · exact Or.inr Finset.Subset.rfl
    · intro view _ ⟨b, hvb, hdes⟩
      rcases hdes with h01 | h23
      · have hv01 : IsValidShrink view.currentGreedy view.currentBundles
            (view.state.bundle 0) {0, 1} :=
          ⟨by decide, h01.trans hvb.2.1, by rw [sqrt_fin4]; decide⟩
        exact ⟨{0, 1}, by simp only [oneCaGoodStrat, hv01, ↓reduceIte], hv01,
          Or.inl Finset.Subset.rfl⟩
      · have hv23 : IsValidShrink view.currentGreedy view.currentBundles
            (view.state.bundle 0) {2, 3} :=
          ⟨by decide, h23.trans hvb.2.1, by rw [sqrt_fin4]; decide⟩
        by_cases hv01 : IsValidShrink view.currentGreedy view.currentBundles
            (view.state.bundle 0) {0, 1}
        · exact ⟨{0, 1}, by simp only [oneCaGoodStrat, hv01, ↓reduceIte], hv01,
            Or.inl Finset.Subset.rfl⟩
        · exact ⟨{2, 3}, by simp only [oneCaGoodStrat, hv01, hv23, ↓reduceIte], hv23,
            Or.inr Finset.Subset.rfl⟩
  | 1 =>
    refine ⟨?_, ?_, fun _ st _ _ => double_decide_spec (st.val 1) 3⟩
    · intro view b hsh _
      simp only [oneCaGoodStrat] at hsh
      split_ifs at hsh; cases hsh; exact Finset.Subset.rfl
    · intro view _ ⟨b, hvb, hdes⟩
      have hv01 : IsValidShrink view.currentGreedy view.currentBundles
          (view.state.bundle 1) {0, 1} :=
        ⟨by decide, hdes.trans hvb.2.1, by rw [sqrt_fin4]; decide⟩
      exact ⟨{0, 1}, by simp only [oneCaGoodStrat, hv01, ↓reduceIte], hv01, Finset.Subset.rfl⟩
  | 2 =>
    refine ⟨?_, ?_, fun _ st _ _ => double_decide_spec (st.val 2) 2⟩
    · intro view b hsh _
      simp only [oneCaGoodStrat] at hsh
      split_ifs at hsh; cases hsh; exact Finset.Subset.rfl
    · intro view _ ⟨b, hvb, hdes⟩
      have hv23 : IsValidShrink view.currentGreedy view.currentBundles
          (view.state.bundle 2) {2, 3} :=
        ⟨by decide, hdes.trans hvb.2.1, by rw [sqrt_fin4]; decide⟩
      exact ⟨{2, 3}, by simp only [oneCaGoodStrat, hv23, ↓reduceIte], hv23, Finset.Subset.rfl⟩

private theorem subset_freeItems_iff {N M : Type*} [Fintype M] [DecidableEq M]
    {b : Finset M} {A : Finset N} {s : N → Finset M} :
    b ⊆ freeItems A s ↔ ∀ a ∈ A, Disjoint b (s a) := by
  simp only [freeItems, Finset.subset_sdiff, Finset.subset_univ, true_and,
    Finset.disjoint_biUnion_right]

private theorem isValidShrink_fin34_iff {G : Finset (Fin 3)} {s : Fin 3 → Finset (Fin 4)}
    {cur b : Finset (Fin 4)} :
    IsValidShrink G s cur b ↔
      b.Nonempty ∧ (∀ a ∈ G, Disjoint b (s a)) ∧ b ⊆ cur ∧ b.card ≤ 2 := by
  simp only [IsValidShrink, Finset.subset_inter_iff, subset_freeItems_iff, sqrt_fin4, and_assoc]

private theorem oneCaStep_noop_fin34 {σ : Fin 3 → OneCaStrategy (Fin 3) (Fin 4)}
    {past : List (WrapperState (Fin 3) (Fin 4))} {st : WrapperState (Fin 3) (Fin 4)}
    {acc : OneCaAcc (Fin 3) (Fin 4)} {i : Fin 3}
    (hpick : oneCaPickBundle σ past st acc i = acc.bundles i)
    (hbig : ¬ (acc.bundles i).card ≤ 2) :
    oneCaStep σ past st acc i = acc := by
  simp only [oneCaStep, hpick, Function.update_eq_self, sqrt_fin4, hbig, ↓reduceIte]

private theorem oneCaStep_small_fin34 {σ : Fin 3 → OneCaStrategy (Fin 3) (Fin 4)}
    {past : List (WrapperState (Fin 3) (Fin 4))} {st : WrapperState (Fin 3) (Fin 4)}
    {acc : OneCaAcc (Fin 3) (Fin 4)} {i : Fin 3} {b : Finset (Fin 4)}
    {b' : Fin 3 → Finset (Fin 4)} {w' m' g' : Finset (Fin 3)}
    (hpick : oneCaPickBundle σ past st acc i = b)
    (hupd : Function.update acc.bundles i b = b') (hcard : b.card ≤ 2)
    (hw : (if ∀ a ∈ acc.wSet, Disjoint b (b' a) then insert i acc.wSet else acc.wSet) = w')
    (hm : (if ∀ a ∈ acc.mSet, Disjoint b (b' a) then insert i acc.mSet else acc.mSet) = m')
    (hg : (if ∀ a ∈ acc.gSet, Disjoint b (b' a) then insert i acc.gSet else acc.gSet) = g') :
    oneCaStep σ past st acc i = ⟨w', m', g', b'⟩ := by
  simp only [oneCaStep, hpick, hupd, sqrt_fin4, hcard, ↓reduceIte, subset_freeItems_iff,
    hw, hm, hg]

private theorem singleton0_notMem_desired :
    ({0} : Finset (Fin 4)) ∉ (oneCaPlayers 0).desired := by
  rintro (h | h)
  · exact absurd (h (by decide : (1 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)))) (by decide)
  · exact absurd (h (by decide : (2 : Fin 4) ∈ ({2, 3} : Finset (Fin 4)))) (by decide)

/-- Exact multi-round trace of `Wrapper + 1-CA-PROC` on the 3-bidder, 4-item multi-minded auction:
* Round 0: bidders `0` and `2` first-time-shrink to disjoint bundles `{0, 1}` and `{2, 3}` and win
  `W₁ = {0, 2}`, while bidder `1` is blocked by `GREEDY` and doubles to `val 1 = 2`.
* Round 1: bidder `1` shrinks to `{0, 1}` and replaces bidder `0` (`W₂ = {1, 2}`), while bidder `0`
  doubles to `val 0 = 2`.
* Round 2: bidder `0` ties `W₂ = {1, 2}` and retires (`val 0 = 0`), terminating at `J = 3 ≤ 5`. -/
example :
    (wrapperState oneCaProc oneCaGoodStrat 1).winners = {0, 2} ∧
    (wrapperState oneCaProc oneCaGoodStrat 1).bundle 0 = {0, 1} ∧
    (wrapperState oneCaProc oneCaGoodStrat 1).bundle 2 = {2, 3} ∧
    (wrapperState oneCaProc oneCaGoodStrat 1).val 1 = 2 ∧
    (wrapperState oneCaProc oneCaGoodStrat 2).winners = {1, 2} ∧
    (wrapperState oneCaProc oneCaGoodStrat 2).bundle 1 = {0, 1} ∧
    (wrapperState oneCaProc oneCaGoodStrat 2).val 0 = 2 ∧
    ¬ TerminatedAt oneCaProc oneCaGoodStrat 2 ∧
    TerminatedAt oneCaProc oneCaGoodStrat 3 ∧
    termRound oneCaProc oneCaGoodStrat = 3 ∧
    (wrapperState oneCaProc oneCaGoodStrat 3).winners = {1, 2} ∧
    (wrapperState oneCaProc oneCaGoodStrat 3).losers = {0} := by
  let st0 : WrapperState (Fin 3) (Fin 4) := ⟨fun _ => 1, fun _ => Finset.univ, ∅, ∅⟩
  let b01 : Fin 3 → Finset (Fin 4) := ![{0, 1}, Finset.univ, Finset.univ]
  let b02 : Fin 3 → Finset (Fin 4) := ![{0, 1}, Finset.univ, {2, 3}]
  let b12 : Fin 3 → Finset (Fin 4) := ![{0, 1}, {0, 1}, {2, 3}]
  let st1 : WrapperState (Fin 3) (Fin 4) := ⟨![1, 2, 1], b02, {0, 2}, ∅⟩
  let st2 : WrapperState (Fin 3) (Fin 4) := ⟨![2, 2, 1], b12, {1, 2}, ∅⟩
  have hst0 : wrapperState oneCaProc oneCaGoodStrat 0 = st0 := by
    simp only [wrapperState, wrapperRunHist, initState, oneCaProc_initBundle, st0]
  have h0T : ¬ TerminatedAt oneCaProc oneCaGoodStrat 0 := by
    rw [TerminatedAt, hst0]
    decide
  -- Round 0 → 1: active order is `[0, 1, 2]`.
  have hst1 : wrapperState oneCaProc oneCaGoodStrat 1 = st1 := by
    have hproc : oneCaProc.proc oneCaGoodStrat [] st0 = ({0, 2}, b02) := by
      rw [oneCaProc_proc_of_order oneCaGoodStrat [] st0 (iMax := 0) (tl := [1, 2])
        (by decide) (fun x => by fin_cases x <;> decide) (by decide)]
      have h0 : oneCaStep oneCaGoodStrat [] st0 ⟨∅, {0}, ∅, st0.bundle⟩ 0 =
          ⟨{0}, {0}, {0}, b01⟩ := by
        have hv : IsValidShrink (∅ : Finset (Fin 3)) st0.bundle (st0.bundle 0) {0, 1} :=
          isValidShrink_fin34_iff.2 (by decide)
        exact oneCaStep_small_fin34 (b := {0, 1})
          (by simp [oneCaPickBundle, oneCaGoodStrat, st0, hv])
          (funext fun i => by fin_cases i <;> rfl) (by decide) (by decide) (by decide) (by decide)
      have h1 : oneCaStep oneCaGoodStrat [] st0 ⟨{0}, {0}, {0}, b01⟩ 1 =
          ⟨{0}, {0}, {0}, b01⟩ := by
        have hv : ¬ IsValidShrink ({0} : Finset (Fin 3)) b01 Finset.univ {0, 1} :=
          mt isValidShrink_fin34_iff.1 (by decide)
        exact oneCaStep_noop_fin34 (by simp [oneCaPickBundle, oneCaGoodStrat, st0, b01, hv])
          (by decide)
      have h2 : oneCaStep oneCaGoodStrat [] st0 ⟨{0}, {0}, {0}, b01⟩ 2 =
          ⟨{0, 2}, {0, 2}, {0, 2}, b02⟩ := by
        have hv : IsValidShrink ({0} : Finset (Fin 3)) b01 Finset.univ {2, 3} :=
          isValidShrink_fin34_iff.2 (by decide)
        exact oneCaStep_small_fin34 (b := {2, 3})
          (by simp [oneCaPickBundle, oneCaGoodStrat, st0, b01, hv])
          (funext fun i => by fin_cases i <;> rfl) (by decide) (by decide) (by decide) (by decide)
      rw [List.foldl_cons, h0, List.foldl_cons, h1, List.foldl_cons, h2, List.foldl_nil]
      simp only [le_refl, and_self, ↓reduceIte]
    exact wrapperState_succ_eq_mk hst0 hproc rfl (by decide)
      (fun i => by
        simp only [oneCaProc_chooseDouble]
        fin_cases i <;> decide)
      (fun i => by fin_cases i <;> decide)
  have h1T : ¬ TerminatedAt oneCaProc oneCaGoodStrat 1 := by
    rw [TerminatedAt, hst1]
    decide
  -- Round 1 → 2: active order is `[1, 0, 2]` since `val 1 = 2 > 1`.
  have hst2 : wrapperState oneCaProc oneCaGoodStrat 2 = st2 := by
    set past1 := (wrapperRunHist oneCaProc oneCaGoodStrat 1).2
    have hproc : oneCaProc.proc oneCaGoodStrat past1 st1 = ({1, 2}, b12) := by
      rw [oneCaProc_proc_of_order oneCaGoodStrat past1 st1 (iMax := 1) (tl := [0, 2])
        (by decide) (fun x => by fin_cases x <;> decide) (by decide)]
      have h1 : oneCaStep oneCaGoodStrat past1 st1 ⟨{0, 2}, {1}, ∅, b02⟩ 1 =
          ⟨{0, 2}, {1}, {1}, b12⟩ := by
        have hv : IsValidShrink (∅ : Finset (Fin 3)) b02 (b02 1) {0, 1} :=
          isValidShrink_fin34_iff.2 (by decide)
        exact oneCaStep_small_fin34 (b := {0, 1})
          (by simp [oneCaPickBundle, oneCaGoodStrat, st1, hv])
          (funext fun i => by fin_cases i <;> rfl) (by decide) (by decide) (by decide) (by decide)
      have h0 : oneCaStep oneCaGoodStrat past1 st1 ⟨{0, 2}, {1}, {1}, b12⟩ 0 =
          ⟨{0, 2}, {1}, {1}, b12⟩ :=
        oneCaStep_small_fin34 (b := {0, 1}) (by simp [oneCaPickBundle, st1, b12])
          (Function.update_eq_self 0 b12) (by decide) (by decide) (by decide) (by decide)
      have h2 : oneCaStep oneCaGoodStrat past1 st1 ⟨{0, 2}, {1}, {1}, b12⟩ 2 =
          ⟨{0, 2}, {1, 2}, {1, 2}, b12⟩ :=
        oneCaStep_small_fin34 (b := {2, 3}) (by simp [oneCaPickBundle, st1, b12])
          (Function.update_eq_self 2 b12) (by decide) (by decide) (by decide) (by decide)
      rw [List.foldl_cons, h1, List.foldl_cons, h0, List.foldl_cons, h2, List.foldl_nil]
      exact Prod.ext (by decide) rfl
    exact wrapperState_succ_eq_mk hst1 hproc rfl (by decide)
      (fun i => by
        simp only [oneCaProc_chooseDouble]
        fin_cases i <;> decide)
      (fun i => by fin_cases i <;> decide)
  have h2T : ¬ TerminatedAt oneCaProc oneCaGoodStrat 2 := by
    rw [TerminatedAt, hst2]
    decide
  -- Round 2 → 3: active order is `[0, 1, 2]`, `W = {1, 2}` wins tie, bidder `0` retires.
  have hst3 : wrapperState oneCaProc oneCaGoodStrat 3 = ⟨![0, 2, 1], b12, {1, 2}, {0}⟩ := by
    set past2 := (wrapperRunHist oneCaProc oneCaGoodStrat 2).2
    have hproc : oneCaProc.proc oneCaGoodStrat past2 st2 = ({1, 2}, b12) := by
      rw [oneCaProc_proc_of_order oneCaGoodStrat past2 st2 (iMax := 0) (tl := [1, 2])
        (by decide) (fun x => by fin_cases x <;> decide) (by decide)]
      have h0 : oneCaStep oneCaGoodStrat past2 st2 ⟨{1, 2}, {0}, ∅, b12⟩ 0 =
          ⟨{1, 2}, {0}, {0}, b12⟩ := by
        have hv : IsValidShrink (∅ : Finset (Fin 3)) b12 {0, 1} {0, 1} :=
          isValidShrink_fin34_iff.2 (by decide)
        exact oneCaStep_small_fin34 (b := {0, 1})
          (by simp [oneCaPickBundle, oneCaGoodStrat, st2, show b12 0 = {0, 1} from rfl, hv])
          (Function.update_eq_self 0 b12) (by decide) (by decide) (by decide) (by decide)
      have h1 : oneCaStep oneCaGoodStrat past2 st2 ⟨{1, 2}, {0}, {0}, b12⟩ 1 =
          ⟨{1, 2}, {0}, {0}, b12⟩ :=
        oneCaStep_small_fin34 (b := {0, 1}) (by simp [oneCaPickBundle, st2, b12])
          (Function.update_eq_self 1 b12) (by decide) (by decide) (by decide) (by decide)
      have h2 : oneCaStep oneCaGoodStrat past2 st2 ⟨{1, 2}, {0}, {0}, b12⟩ 2 =
          ⟨{1, 2}, {0, 2}, {0, 2}, b12⟩ :=
        oneCaStep_small_fin34 (b := {2, 3}) (by simp [oneCaPickBundle, st2, b12])
          (Function.update_eq_self 2 b12) (by decide) (by decide) (by decide) (by decide)
      rw [List.foldl_cons, h0, List.foldl_cons, h1, List.foldl_cons, h2, List.foldl_nil]
      exact Prod.ext (by decide) rfl
    exact wrapperState_succ_eq_mk hst2 hproc rfl (by decide)
      (fun i => by
        simp only [oneCaProc_chooseDouble]
        fin_cases i <;> decide)
      (fun i => by fin_cases i <;> decide)
  have h3T : TerminatedAt oneCaProc oneCaGoodStrat 3 := by
    rw [TerminatedAt, hst3]
    decide
  have hJ : termRound oneCaProc oneCaGoodStrat = 3 :=
    termRound_eq h3T fun
      | 0, _ => h0T
      | 1, _ => h1T
      | 2, _ => h2T
      | _ + 3, hj => absurd hj (by omega)
  exact ⟨congrArg (·.winners) hst1, congrArg (·.bundle 0) hst1, congrArg (·.bundle 2) hst1,
    congrArg (·.val 1) hst1, congrArg (·.winners) hst2, congrArg (·.bundle 1) hst2,
    congrArg (·.val 0) hst2, h2T, h3T, hJ, congrArg (·.winners) hst3, congrArg (·.losers) hst3⟩

/-- An out-of-`D` strategy for bidder `0` that shrinks to the undesired singleton `{0}` and always
doubles. -/
private def badOneCaStrat : OneCaStrategy (Fin 3) (Fin 4) where
  shrink := fun _ => some {0}
  double := fun _ _ _ _ => true

example : badOneCaStrat ∉ oneCaStrategyClass (oneCaPlayers 0) 0 := by
  intro hmem
  let st : WrapperState (Fin 3) (Fin 4) := initState (fun _ => Finset.univ)
  let view : OneCaShrinkView (Fin 3) (Fin 4) := ⟨[], st, ∅, {0}, ∅, st.bundle⟩
  have hval : IsValidShrink view.currentGreedy view.currentBundles (view.state.bundle 0) {0} :=
    ⟨by decide, by decide, by rw [sqrt_fin4]; decide⟩
  exact singleton0_notMem_desired (hmem.1 view {0} rfl hval)

/-- Strict weak dominance (`WeaklyDominates`, with explicit strict-improvement opponent profile)
of `dominateOneCaStrategy` over `badOneCaStrat`, and the intermediate step
`oneCaProc_isVeryWeaklyDominatedClassImpl` instantiated on `oneCaPlayers`
(`v_max = 4`, `m = 4`, `√4 = 2`, factor `1 + 2 * 5 * 6 * (3 + 2 * 2) = 421`). -/
example :
    dominateOneCaStrategy (oneCaPlayers 0) 0 badOneCaStrat ∈
      oneCaStrategyClass (oneCaPlayers 0) 0 ∧
    (oneCaProc (N := Fin 3) (M := Fin 4)).WeaklyDominates (oneCaPlayers 0) 0
      (dominateOneCaStrategy (oneCaPlayers 0) 0 badOneCaStrat) badOneCaStrat ∧
    (oneCaProc (N := Fin 3) (M := Fin 4)).IsVeryWeaklyDominatedClassImpl oneCaPlayers
      (fun i => oneCaStrategyClass (oneCaPlayers i) i) 421 := by
  refine ⟨dominateOneCaStrategy_mem (oneCaPlayers 0) 0 badOneCaStrat, ?_, ?_⟩
  · -- Prove genuine strict weak dominance: `≤` everywhere plus `<` against silent opponents.
    refine ⟨dominateOneCaStrategy_veryWeaklyDominates (oneCaPlayers 0) 0 badOneCaStrat, ?_⟩
    let stSilent : OneCaStrategy (Fin 3) (Fin 4) := ⟨fun _ => none, fun _ _ _ _ => false⟩
    let σOpp : Fin 3 → OneCaStrategy (Fin 3) (Fin 4) := fun _ => stSilent
    refine ⟨σOpp, ?_⟩
    set P := oneCaProc (N := Fin 3) (M := Fin 4)
    let st0 : WrapperState (Fin 3) (Fin 4) := ⟨fun _ => 1, fun _ => Finset.univ, ∅, ∅⟩
    let b0 : Fin 3 → Finset (Fin 4) := ![{0}, Finset.univ, Finset.univ]
    have hstep_silent : ∀ (σ' : Fin 3 → OneCaStrategy (Fin 3) (Fin 4))
        (acc : OneCaAcc (Fin 3) (Fin 4)) (i : Fin 3),
        i ≠ 0 → σ' i = stSilent → acc.bundles i = Finset.univ →
        oneCaStep σ' [] st0 acc i = acc := fun σ' acc i _ hσ hbi =>
      oneCaStep_noop_fin34 (by simp [oneCaPickBundle, st0, hσ, stSilent])
        (hbi.symm ▸ by decide)
    -- Under `badOneCaStrat`, bidder `0` shrinks to `{0}` and wins it at price `1` (`utility = -1`).
    set σBad := Function.update σOpp 0 badOneCaStrat
    have hst0 : wrapperState P σBad 0 = st0 := by
      simp only [wrapperState, wrapperRunHist, initState, P, oneCaProc_initBundle, st0]
    have h0T : ¬ TerminatedAt P σBad 0 := by
      rw [TerminatedAt, hst0]
      decide
    have hst1 : wrapperState P σBad 1 = ⟨![1, 0, 0], b0, {0}, {1, 2}⟩ := by
      have hproc : P.proc σBad [] st0 = ({0}, b0) := by
        rw [oneCaProc_proc_of_order σBad [] st0 (iMax := 0) (tl := [1, 2])
          (by decide) (fun x => by fin_cases x <;> decide) (by decide)]
        have hv0 : IsValidShrink (∅ : Finset (Fin 3)) st0.bundle (st0.bundle 0) {0} :=
          isValidShrink_fin34_iff.2 (by decide)
        have h0 : oneCaStep σBad [] st0 ⟨∅, {0}, ∅, st0.bundle⟩ 0 = ⟨{0}, {0}, {0}, b0⟩ :=
          oneCaStep_small_fin34 (b := {0})
            (by simp [oneCaPickBundle, st0, σBad, badOneCaStrat, hv0])
            (funext fun i => by fin_cases i <;> rfl) (by decide) (by decide) (by decide) (by decide)
        rw [List.foldl_cons, h0, List.foldl_cons,
          hstep_silent σBad _ 1 (by decide) (by simp [σBad, σOpp]) rfl, List.foldl_cons,
          hstep_silent σBad _ 2 (by decide) (by simp [σBad, σOpp]) rfl, List.foldl_nil]
        simp only [le_refl, and_self, ↓reduceIte]
      exact wrapperState_succ_eq_mk hst0 hproc rfl (by decide)
        (fun i => by
          simp only [P, oneCaProc_chooseDouble]
          fin_cases i <;> simp [st0, σBad, σOpp, stSilent])
        (fun i => by fin_cases i <;> decide)
    have h1T : TerminatedAt P σBad 1 := by
      rw [TerminatedAt, hst1]
      decide
    have hJ : termRound P σBad = 1 :=
      termRound_eq h1T fun j hj => (Nat.lt_one_iff.1 hj) ▸ h0T
    have hutil_bad : P.utility σBad (oneCaPlayers 0) 0 = -1 := by
      rw [utility_of_mem_winners h1T hJ (by simp [hst1]), hst1]
      simp only [b0, Matrix.cons_val_zero,
        (oneCaPlayers 0).eval_of_not_mem singleton0_notMem_desired]
      norm_num
    -- `dominateOneCaStrategy` stays silent and wins `Finset.univ` at price `1` (`utility = 3`).
    set σDom := Function.update σOpp 0 (dominateOneCaStrategy (oneCaPlayers 0) 0 badOneCaStrat)
    have hst0' : wrapperState P σDom 0 = st0 := by
      simp only [wrapperState, wrapperRunHist, initState, P, oneCaProc_initBundle, st0]
    have h0T' : ¬ TerminatedAt P σDom 0 := by
      rw [TerminatedAt, hst0']
      decide
    have hst1' : wrapperState P σDom 1 = ⟨![1, 0, 0], st0.bundle, {0}, {1, 2}⟩ := by
      have hproc : P.proc σDom [] st0 = ({0}, st0.bundle) := by
        rw [oneCaProc_proc_of_order σDom [] st0 (iMax := 0) (tl := [1, 2])
          (by decide) (fun x => by fin_cases x <;> decide) (by decide)]
        have hdom_sh : (dominateOneCaStrategy (oneCaPlayers 0) 0 badOneCaStrat).shrink
            ⟨[], st0, ∅, {0}, ∅, st0.bundle⟩ = none := by
          classical
          have hnotLis : ¬ IsLoserIfSilent (oneCaPlayers 0) 0 ⟨[], st0, ∅, {0}, ∅, st0.bundle⟩ :=
            fun h => h.2.2.1 (Finset.mem_singleton_self 0)
          simp only [dominateOneCaStrategy, badOneCaStrat, singleton0_notMem_desired, and_false,
            ↓reduceIte, hnotLis]
        have h0 : oneCaStep σDom [] st0 ⟨∅, {0}, ∅, st0.bundle⟩ 0 =
            ⟨∅, {0}, ∅, st0.bundle⟩ :=
          oneCaStep_noop_fin34 (by simp [oneCaPickBundle, st0, σDom, hdom_sh]) (by decide)
        rw [List.foldl_cons, h0, List.foldl_cons,
          hstep_silent σDom _ 1 (by decide) (by simp [σDom, σOpp]) rfl, List.foldl_cons,
          hstep_silent σDom _ 2 (by decide) (by simp [σDom, σOpp]) rfl, List.foldl_nil]
        exact Prod.ext (by decide) rfl
      exact wrapperState_succ_eq_mk hst0' hproc rfl (by decide)
        (fun i => by
          simp only [P, oneCaProc_chooseDouble]
          fin_cases i <;> simp [st0, σDom, σOpp, stSilent])
        (fun i => by fin_cases i <;> decide)
    have h1T' : TerminatedAt P σDom 1 := by
      rw [TerminatedAt, hst1']
      decide
    have hJ' : termRound P σDom = 1 :=
      termRound_eq h1T' fun j hj => (Nat.lt_one_iff.1 hj) ▸ h0T'
    have hutil_dom : P.utility σDom (oneCaPlayers 0) 0 = 3 := by
      rw [utility_of_mem_winners h1T' hJ' (by simp [hst1']), hst1']
      simp only [st0, Matrix.cons_val_zero,
        (oneCaPlayers 0).eval_of_mem (oneCaPlayers 0).univ_mem]
      norm_num [oneCaPlayers, multiMindedPlayer]
    linarith
  · have h := oneCaProc_isVeryWeaklyDominatedClassImpl oneCaPlayers oneCaPlayers_le_four
    have hlog : Nat.log 2 ⌊(4 : ℝ)⌋₊ = 2 := by
      rw [show ⌊(4 : ℝ)⌋₊ = 4 by norm_num]
      decide
    have hsqrt : Real.sqrt (Fintype.card (Fin 4) : ℝ) = 2 := by
      rw [Fintype.card_fin, show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simpa only [hlog, hsqrt, Nat.cast_ofNat,
      show (1 : ℝ) + 2 * (2 * 2 + 1) * (2 * 2 + 2) * (3 + 2 * 2) = 421 by norm_num] using h

/-! ### 4. Tight `v_max = 1` boundary test -/

private def unitPlayers : Fin 2 → SingleValuePlayer (Fin 2)
  | 0 => SingleValuePlayer.singleMinded {0, 1} (by decide) 1 le_rfl
  | 1 => SingleValuePlayer.singleMinded {0, 1} (by decide) 1 le_rfl

private def unitStrat : Fin 2 → OneCaStrategy (Fin 2) (Fin 2) := fun i =>
  { shrink := fun _ => none
    double := fun _ st _ _ => decide (2 * st.val i < 1) }

private theorem unitStrat_mem (i : Fin 2) : unitStrat i ∈ oneCaStrategyClass (unitPlayers i) i := by
  refine ⟨fun _ _ hsh _ => by simp only [unitStrat, reduceCtorEq] at hsh, ?_, ?_⟩
  · intro _ _ ⟨b, hvb, hdes⟩
    have hdes' : ({0, 1} : Finset (Fin 2)) ⊆ b := by fin_cases i <;> exact hdes
    have hcard : ({0, 1} : Finset (Fin 2)).card ≤ b.card := Finset.card_le_card hdes'
    have hle : b.card ≤ Nat.sqrt (Fintype.card (Fin 2)) := hvb.2.2
    have h1 : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
    have h2 : Nat.sqrt (Fintype.card (Fin 2)) = 1 := by
      rw [Fintype.card_fin]
      exact (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm
    omega
  · intro _ st _ _
    have hval : (unitPlayers i).value = 1 := by fin_cases i <;> rfl
    simpa only [unitStrat, hval, Nat.cast_one] using double_decide_spec (st.val i) 1

/-- At `v_max = 1` (`Nat.log 2 ⌊1⌋₊ = 0`), Lemma 12.38 gives the sharp bound `termRound ≤ 1`:
our 2-bidder `unitPlayers` instance does not terminate at `j = 0` and terminates at `j = 1`,
with bidder `0` winning `{0, 1}` and bidder `1` retiring immediately. Moreover, the intermediate
very-weak-dominance step `oneCaProc_isVeryWeaklyDominatedClassImpl` yields `13 + 8 * √2` (note
this does NOT establish genuine `IsUndominatedImpl`, which fails at `v_max = 1` as witnessed
below). -/
example :
    2 * Nat.log 2 ⌊(1 : ℝ)⌋₊ + 1 = 1 ∧
    ¬ TerminatedAt oneCaProc unitStrat 0 ∧
    TerminatedAt oneCaProc unitStrat 1 ∧
    termRound oneCaProc unitStrat = 1 ∧
    (wrapperState oneCaProc unitStrat 1).winners = {0} ∧
    (wrapperState oneCaProc unitStrat 1).losers = {1} ∧
    (oneCaProc (N := Fin 2) (M := Fin 2)).IsVeryWeaklyDominatedClassImpl unitPlayers
      (fun i => oneCaStrategyClass (unitPlayers i) i) (13 + 8 * Real.sqrt 2) := by
  have hlog : Nat.log 2 ⌊(1 : ℝ)⌋₊ = 0 := by
    have hf : ⌊(1 : ℝ)⌋₊ = 1 := by norm_num
    rw [hf]; decide
  have hsqrt2 : Nat.sqrt (Fintype.card (Fin 2)) = 1 := by
    rw [Fintype.card_fin]
    exact (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm
  have hst0 : wrapperState oneCaProc unitStrat 0 =
      ⟨fun _ => 1, fun _ => Finset.univ, ∅, ∅⟩ := by
    simp only [wrapperState, wrapperRunHist, initState, oneCaProc_initBundle]
  have h0 : ¬ TerminatedAt oneCaProc unitStrat 0 := by
    rw [TerminatedAt, hst0]; decide
  have hst1 : wrapperState oneCaProc unitStrat 1 =
      ⟨![1, 0], fun _ => Finset.univ, {0}, {1}⟩ := by
    have hstep : wrapperState oneCaProc unitStrat 1 =
        wrapperNext oneCaProc unitStrat [] (wrapperState oneCaProc unitStrat 0) := rfl
    rw [hstep, hst0, wrapperNext]
    have hnt : (∅ : Finset (Fin 2)) ∪ ∅ ≠ Finset.univ := by decide
    simp only [hnt, ↓reduceIte]
    have hproc : oneCaProc.proc unitStrat [] ⟨fun _ => 1, fun _ => Finset.univ, ∅, ∅⟩ =
        ({0}, fun _ => Finset.univ) := by
      rw [oneCaProc_proc_of_order unitStrat [] _ (iMax := 0) (tl := [1])
        (by decide) (fun x => by fin_cases x <;> decide) (by decide)]
      simp only [List.foldl_cons, List.foldl_nil, oneCaStep, oneCaPickBundle, unitStrat,
        Finset.notMem_empty, ↓reduceIte, hsqrt2, Function.update_eq_self,
        show ¬ (Finset.univ : Finset (Fin 2)).card ≤ 1 by decide,
        Finset.sum_empty, Finset.sum_singleton, show ¬ (1 : ℕ) ≤ 0 by decide, false_and,
        Nat.zero_le]
    simp only [hproc, oneCaProc_chooseDouble, WrapperState.mk.injEq]
    refine ⟨?_, trivial, trivial, ?_⟩
    · funext i; fin_cases i <;> decide
    · ext i; fin_cases i <;> decide
  have h1 : TerminatedAt oneCaProc unitStrat 1 := by
    rw [TerminatedAt, hst1]; decide
  have hJ : termRound oneCaProc unitStrat = 1 :=
    termRound_eq h1 fun j hj => (Nat.lt_one_iff.1 hj) ▸ h0
  have himpl : (oneCaProc (N := Fin 2) (M := Fin 2)).IsVeryWeaklyDominatedClassImpl unitPlayers
      (fun i => oneCaStrategyClass (unitPlayers i) i) (13 + 8 * Real.sqrt 2) := by
    have h := oneCaProc_isVeryWeaklyDominatedClassImpl unitPlayers (v_max := 1) fun i => by
      fin_cases i <;> rfl
    have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by rw [Fintype.card_fin]; norm_num
    rw [hlog, hcard] at h
    convert h using 1
    ring
  exact ⟨by rw [hlog], h0, h1, hJ, by rw [hst1], by rw [hst1], himpl⟩

/-- **Unit-value `m = 100` welfare-collapse counterexample**: on `N = M = Fin 100` with
single-minded unit-value players desiring `{i}` at value `1`, `stSilent` lies outside
`oneCaStrategyClass (players 1) 1` yet is genuinely undominated, and `oneCaProc` cannot achieve
`IsUndominatedImpl` for ANY strategy family `D` with the Theorem 12.51 factor `93 = 13 + 8 * √100`
(separating `IsUndominatedImpl` from `IsVeryWeaklyDominatedClassImpl`). -/
example (D : Fin 100 → Set (OneCaStrategy (Fin 100) (Fin 100))) :
    let players : Fin 100 → SingleValuePlayer (Fin 100) := fun i =>
      SingleValuePlayer.singleMinded {i} (Finset.singleton_nonempty i) 1 le_rfl
    let stSilent : OneCaStrategy (Fin 100) (Fin 100) := ⟨fun _ => none, fun _ _ _ _ => false⟩
    stSilent ∉ oneCaStrategyClass (players 1) 1 ∧
    ¬ (oneCaProc (N := Fin 100) (M := Fin 100)).IsUndominatedImpl players D
      (1 + 2 * (2 * (Nat.log 2 ⌊(1 : ℝ)⌋₊ : ℝ) + 1) * (2 * (Nat.log 2 ⌊(1 : ℝ)⌋₊ : ℝ) + 2) *
        (3 + 2 * Real.sqrt (Fintype.card (Fin 100)))) := by
  intro players stSilent
  constructor
  · intro hmem
    let st0 : WrapperState (Fin 100) (Fin 100) := initState (fun _ => Finset.univ)
    let view : OneCaShrinkView (Fin 100) (Fin 100) := ⟨[], st0, ∅, {0}, ∅, st0.bundle⟩
    have hsqrt100 : Nat.sqrt (Fintype.card (Fin 100)) = 10 := by
      rw [Fintype.card_fin]
      exact (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm
    have hlis : IsLoserIfSilent (players 1) 1 view := by
      refine ⟨by norm_num [players, SingleValuePlayer.singleMinded, view, st0, initState],
        Finset.notMem_empty _, by simp [view], Finset.notMem_empty _, ?_⟩
      rintro ⟨hcard, _⟩
      rw [hsqrt100] at hcard
      simp only [view, st0, initState, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    have hval1 : IsValidShrink view.currentGreedy view.currentBundles
        (view.state.bundle 1) {1} := by
      refine ⟨Finset.singleton_nonempty 1, ?_, ?_⟩
      · simp only [view, st0, initState, freeItems, Finset.biUnion_empty, Finset.sdiff_empty,
          Finset.inter_self]
        exact Finset.subset_univ _
      · rw [Finset.card_singleton, hsqrt100]; omega
    obtain ⟨_, hsh, _, _⟩ := hmem.2.1 view hlis ⟨{1}, hval1, Finset.Subset.rfl⟩
    simp only [stSilent, reduceCtorEq] at hsh
  · have hlog : Nat.log 2 ⌊(1 : ℝ)⌋₊ = 0 := by
      have hf : ⌊(1 : ℝ)⌋₊ = 1 := by norm_num
      rw [hf]; decide
    have hsqrt : Real.sqrt (Fintype.card (Fin 100) : ℝ) = 10 := by
      rw [Fintype.card_fin]
      rw [show ((100 : ℕ) : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hlt : 1 + 2 * (2 * (Nat.log 2 ⌊(1 : ℝ)⌋₊ : ℝ) + 1) *
        (2 * (Nat.log 2 ⌊(1 : ℝ)⌋₊ : ℝ) + 2) *
        (3 + 2 * Real.sqrt (Fintype.card (Fin 100))) < ((100 : ℕ) : ℝ) := by
      rw [hlog, hsqrt]; norm_num
    exact oneCaProc_not_isUndominatedImpl_unit (by omega : 2 ≤ 100) D hlt

/-- Game-theoretic KSM wrapper step at `v_max = 1` gives the non-vacuous factor `1 + 2 * 1 * 1 = 3`
(using the exact max-bidder algorithm over two overlapping unit-value bidders). -/
example :
    let bundle : Fin 2 → Finset (Fin 2) := fun _ => {0, 1}
    let v : Fin 2 → ℝ := fun _ => 1
    let alg : (Fin 2 → ℝ) → Finset (Fin 2) := fun w => by
      classical exact if w 1 ≤ w 0 then {0} else {1}
    let players := fun i => SingleValuePlayer.singleMinded (bundle i) (by decide) (v i) le_rfl
    (ksmProc bundle alg).IsDominantStrategyImpl players
      (fun i => ksmDominantStrategy i (v i)) 3 := by
  intro bundle v alg players
  have hlog : Nat.log 2 ⌊(1 : ℝ)⌋₊ = 0 := by
    have hf : ⌊(1 : ℝ)⌋₊ = 1 := by norm_num
    rw [hf]; decide
  have h := ksmProc_isDominantStrategyImpl_of_alg bundle (fun _ => by decide) v (fun _ => le_rfl)
    (v_max := 1) (fun _ => le_rfl) (alg := alg) (c := 1) (by norm_num)
    (fun w _ => by
      classical
      simp only [alg]
      split_ifs <;> simp only [Finset.coe_singleton, Set.pairwiseDisjoint_singleton])
    (fun w hw W hpw => by
      classical
      rw [one_mul]
      have hcard : W.card ≤ 1 := by
        by_contra hgt
        obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.1 (Nat.lt_of_not_ge hgt)
        have hd : Disjoint (bundle a) (bundle b) := hpw ha hb hne
        exact Finset.disjoint_left.1 hd (by decide : (0 : Fin 2) ∈ bundle a) (by decide)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hcard with h0 | h1
      · rw [Finset.card_eq_zero.1 h0, Finset.sum_empty]
        exact Finset.sum_nonneg fun i _ => hw i
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h1
        rw [Finset.sum_singleton]
        simp only [alg]
        split_ifs with h01
        · rw [Finset.sum_singleton]
          match i with
          | 0 => exact le_rfl
          | 1 => exact h01
        · rw [Finset.sum_singleton]
          match i with
          | 0 => linarith
          | 1 => exact le_rfl)
  simpa only [hlog, Nat.cast_zero, mul_zero, zero_add, mul_one,
    show (1 : ℝ) + 2 = 3 by norm_num] using h

/-! ### 5. Forced-loss boundary witness for `p.value = 3 > 1` (`N = Fin 2, M = Fin 1`) -/

private theorem fin1_nonempty_eq_univ {s : Finset (Fin 1)} (hs : s.Nonempty) : s = Finset.univ :=
  Finset.eq_univ_iff_forall.2 fun x => by
    obtain ⟨y, hy⟩ := hs
    rwa [Subsingleton.elim x y]

private theorem oneCaStep_fin1 (σ : Fin 2 → OneCaStrategy (Fin 2) (Fin 1))
    (past : List (WrapperState (Fin 2) (Fin 1))) (st : WrapperState (Fin 2) (Fin 1))
    (acc : OneCaAcc (Fin 2) (Fin 1)) (i : Fin 2)
    (hb : acc.bundles = fun _ => Finset.univ) :
    oneCaPickBundle σ past st acc i = Finset.univ := by
  dsimp only [oneCaPickBundle]
  split_ifs with hW
  · simp only [hb]
  · cases (σ i).shrink ⟨past, st, acc.wSet, acc.mSet, acc.gSet, acc.bundles⟩ with
    | none => simp only [hb]
    | some b =>
      dsimp only
      split_ifs with hval
      · exact fin1_nonempty_eq_univ hval.1
      · simp only [hb]

private theorem oneCaStep_fin1_eq (σ : Fin 2 → OneCaStrategy (Fin 2) (Fin 1))
    (past : List (WrapperState (Fin 2) (Fin 1))) (st : WrapperState (Fin 2) (Fin 1))
    (acc : OneCaAcc (Fin 2) (Fin 1)) (i : Fin 2)
    (hb : acc.bundles = fun _ => Finset.univ) :
    oneCaStep σ past st acc i =
      ⟨if acc.wSet = ∅ then {i} else acc.wSet,
       if acc.mSet = ∅ then {i} else acc.mSet,
       if acc.gSet = ∅ then {i} else acc.gSet,
       fun _ => Finset.univ⟩ := by
  have hpk := oneCaStep_fin1 σ past st acc i hb
  have hupd : Function.update acc.bundles i Finset.univ = fun _ => Finset.univ := by
    rw [hb]; funext x; by_cases hx : x = i <;> simp [hx]
  have hfree_iff : ∀ A : Finset (Fin 2),
      ((Finset.univ : Finset (Fin 1)) ⊆ freeItems A (fun _ => Finset.univ)) ↔ A = ∅ := by
    intro A
    refine ⟨fun hsub => by_contra fun hne => ?_, fun hA => by simp [hA, freeItems]⟩
    obtain ⟨a, ha⟩ := Finset.ne_empty_iff_nonempty.1 hne
    have := hsub (Finset.mem_univ (0 : Fin 1))
    simp only [freeItems, Finset.mem_sdiff, Finset.mem_biUnion] at this
    exact this.2 ⟨a, ha, Finset.mem_univ 0⟩
  have hcard : (Finset.univ : Finset (Fin 1)).card ≤ Nat.sqrt (Fintype.card (Fin 1)) := by
    simp
  simp only [oneCaStep, hpk, hupd, hcard, ↓reduceIte, hfree_iff]
  congr 1 <;> split_ifs with h <;> simp [h]

private theorem oneCaProc_fin1_of_order (σ : Fin 2 → OneCaStrategy (Fin 2) (Fin 1))
    (past : List (WrapperState (Fin 2) (Fin 1))) (st : WrapperState (Fin 2) (Fin 1))
    (hb : st.bundle = fun _ => Finset.univ) (iMax : Fin 2) (tl : List (Fin 2))
    (hnodup : (iMax :: tl).Nodup)
    (hmem : ∀ x, x ∈ iMax :: tl ↔ 0 < st.val x)
    (hpair : (iMax :: tl).Pairwise fun a b => st.val b < st.val a ∨ (st.val b = st.val a ∧ a ≤ b)) :
    let W₁ : Finset (Fin 2) := if st.winners = ∅ then {iMax} else st.winners
    (oneCaProc (N := Fin 2) (M := Fin 1)).proc σ past st =
      (if st.val iMax ≤ ∑ k ∈ W₁, st.val k then W₁ else {iMax}, fun _ => Finset.univ) := by
  intro W₁
  rw [oneCaProc_proc_of_order σ past st hnodup (fun x => by simp [hmem]) hpair]
  have hfold_noop : ∀ (xs : List (Fin 2)) (acc : OneCaAcc (Fin 2) (Fin 1)),
      acc.wSet ≠ ∅ → acc.mSet ≠ ∅ → acc.gSet ≠ ∅ → acc.bundles = (fun _ => Finset.univ) →
      xs.foldl (oneCaStep σ past st) acc = acc := by
    intro xs
    induction xs with
    | nil => intro _ _ _ _ _; rfl
    | cons a l ih =>
      intro acc hw hm hg hbu
      cases acc
      simp only at hw hm hg hbu
      subst hbu
      rw [List.foldl_cons, oneCaStep_fin1_eq σ past st _ a rfl, ite_eq_right hw, ite_eq_right hm,
        ite_eq_right hg]
      exact ih _ hw hm hg rfl
  have hne_s : ({iMax} : Finset (Fin 2)) ≠ ∅ := (Finset.singleton_nonempty iMax).ne_empty
  have hstep1 : oneCaStep σ past st ⟨st.winners, {iMax}, ∅, st.bundle⟩ iMax =
      ⟨W₁, {iMax}, {iMax}, fun _ => Finset.univ⟩ := by
    rw [oneCaStep_fin1_eq σ past st _ iMax hb]
    simp only [W₁, hne_s, ↓reduceIte]
  have hW₁_ne : W₁ ≠ ∅ := by
    dsimp only [W₁]; split_ifs with h
    · exact hne_s
    · exact h
  rw [List.foldl_cons, hstep1, hfold_noop tl _ hW₁_ne hne_s hne_s rfl]
  simp only [Finset.sum_singleton, le_refl, and_self, ↓reduceIte]

/-- Even for non-power-of-two `p.value = 3 > 1` (`N = Fin 2, M = Fin 1`), retiring at the reachable
forced-loss state `val = [1, 2], W₂ = {1}` (`st.val 0 = 1 < 3 / 2`) yields a strategy `stForced`
outside `oneCaStrategyClass p0 0` that is nonetheless a **dominant** (hence genuinely undominated)
strategy, so `dominateOneCaStrategy` does NOT strictly weakly dominate `stForced`. -/
example :
    let p0 : SingleValuePlayer (Fin 1) :=
      SingleValuePlayer.singleMinded {0} (by decide) 3 (by norm_num)
    let stForced : OneCaStrategy (Fin 2) (Fin 1) :=
      { shrink := fun _ => none
        double := fun _ st W' _ =>
          if st.val 0 = 1 ∧ st.val 1 = 2 ∧ W' = {1} then false
          else decide (2 * st.val 0 < 3) }
    stForced ∉ oneCaStrategyClass p0 0 ∧
    (oneCaProc (N := Fin 2) (M := Fin 1)).IsDominantStrategy p0 0 stForced ∧
    (oneCaProc (N := Fin 2) (M := Fin 1)).IsUndominated p0 0 stForced ∧
    ¬ (oneCaProc (N := Fin 2) (M := Fin 1)).WeaklyDominates p0 0
        (dominateOneCaStrategy p0 0 stForced) stForced := by
  intro p0 stForced
  set P := oneCaProc (N := Fin 2) (M := Fin 1)
  have hnotMem : stForced ∉ oneCaStrategyClass p0 0 := by
    intro hmem
    let st : WrapperState (Fin 2) (Fin 1) := ⟨![1, 2], fun _ => Finset.univ, {0}, ∅⟩
    have htrue := (hmem.2.2 [] st {1} (fun _ => Finset.univ)).2 (by norm_num [p0, st,
      SingleValuePlayer.singleMinded])
    simp only [stForced, st, Matrix.cons_val_zero, Matrix.cons_val_one, and_self, ↓reduceIte,
      Bool.false_eq_true] at htrue
  have hproc0 : ∀ (σ : Fin 2 → OneCaStrategy (Fin 2) (Fin 1)),
      P.proc σ [] ⟨fun _ => 1, fun _ => Finset.univ, ∅, ∅⟩ = ({0}, fun _ => Finset.univ) :=
    fun σ => by
    rw [oneCaProc_fin1_of_order σ [] _ rfl 0 [1] (by decide) (fun x => by fin_cases x <;> decide)
      (by decide)]
    exact Prod.ext (by decide) rfl
  have hproc1 : ∀ (σ : Fin 2 → OneCaStrategy (Fin 2) (Fin 1)) past,
      P.proc σ past ⟨![1, 2], fun _ => Finset.univ, {0}, ∅⟩ = ({1}, fun _ => Finset.univ) :=
    fun σ past => by
      rw [oneCaProc_fin1_of_order σ past _ rfl 1 [0] (by decide)
        (fun x => by fin_cases x <;> decide) (by decide)]
      exact Prod.ext (by decide) rfl
  have hproc2 : ∀ (σ : Fin 2 → OneCaStrategy (Fin 2) (Fin 1)) past,
      P.proc σ past ⟨![2, 2], fun _ => Finset.univ, {1}, ∅⟩ = ({1}, fun _ => Finset.univ) :=
    fun σ past => by
      rw [oneCaProc_fin1_of_order σ past _ rfl 0 [1] (by decide)
        (fun x => by fin_cases x <;> decide) (by decide)]
      exact Prod.ext (by decide) rfl
  have hdom : P.IsDominantStrategy p0 0 stForced := by
    intro st σ
    set σ₁ := Function.update σ 0 st
    set σ₂ := Function.update σ 0 stForced
    have hst0_eq : ∀ σ' : Fin 2 → OneCaStrategy (Fin 2) (Fin 1),
        wrapperState P σ' 0 = ⟨fun _ => 1, fun _ => Finset.univ, ∅, ∅⟩ := fun _ => by
      simp only [wrapperState, wrapperRunHist, initState, P, oneCaProc_initBundle]
    have h0T : ∀ σ', ¬ TerminatedAt P σ' 0 := fun σ' => by rw [TerminatedAt, hst0_eq σ']; decide
    have hσ1_eq : σ₁ 1 = σ 1 := Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0) st σ
    have hσ2_eq : σ₂ 1 = σ 1 := Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0) stForced σ
    cases h1ch : (σ 1).double [] ⟨fun _ => 1, fun _ => Finset.univ, ∅, ∅⟩ {0}
        (fun _ => Finset.univ) with
    | false =>
      have hst1_eq : ∀ σ', σ' 1 = σ 1 →
          wrapperState P σ' 1 = ⟨![1, 0], fun _ => Finset.univ, {0}, {1}⟩ := fun σ' h1 =>
        wrapperState_succ_eq_mk (hst0_eq σ') (hproc0 σ') rfl (by decide)
          (Fin.forall_fin_two.2 ⟨by simp,
            by simp [P, oneCaProc_chooseDouble, h1, h1ch, -Finset.univ_unique]⟩)
          (fun i => by fin_cases i <;> decide)
      have h1_1 := hst1_eq σ₁ hσ1_eq
      have h1_2 := hst1_eq σ₂ hσ2_eq
      have hT1 : TerminatedAt P σ₁ 1 := by rw [TerminatedAt, h1_1]; decide
      have hT2 : TerminatedAt P σ₂ 1 := by rw [TerminatedAt, h1_2]; decide
      have hJ1 := termRound_eq hT1 fun j hj => (Nat.lt_one_iff.1 hj) ▸ h0T σ₁
      have hJ2 := termRound_eq hT2 fun j hj => (Nat.lt_one_iff.1 hj) ▸ h0T σ₂
      rw [utility_of_mem_winners hT1 hJ1 (by rw [h1_1]; simp),
        utility_of_mem_winners hT2 hJ2 (by rw [h1_2]; simp), h1_1, h1_2]
    | true =>
      have hst1_eq : ∀ σ', σ' 1 = σ 1 →
          wrapperState P σ' 1 = ⟨![1, 2], fun _ => Finset.univ, {0}, ∅⟩ := fun σ' h1 =>
        wrapperState_succ_eq_mk (hst0_eq σ') (hproc0 σ') rfl (by decide)
          (Fin.forall_fin_two.2 ⟨by simp,
            by simp [P, oneCaProc_chooseDouble, h1, h1ch, -Finset.univ_unique]⟩)
          (fun i => by fin_cases i <;> decide)
      have h1_1 := hst1_eq σ₁ hσ1_eq
      have h1_2 := hst1_eq σ₂ hσ2_eq
      have h1T_1 : ¬ TerminatedAt P σ₁ 1 := by rw [TerminatedAt, h1_1]; decide
      have h1T_2 : ¬ TerminatedAt P σ₂ 1 := by rw [TerminatedAt, h1_2]; decide
      have hst2_2 : wrapperState P σ₂ 2 = ⟨![0, 2], fun _ => Finset.univ, {1}, {0}⟩ :=
        wrapperState_succ_eq_mk h1_2 (hproc1 σ₂ _) rfl (by decide)
          (Fin.forall_fin_two.2
            ⟨by simp [P, oneCaProc_chooseDouble, σ₂, stForced, -Finset.univ_unique], by simp⟩)
          (fun i => by fin_cases i <;> decide)
      have h2T_2 : TerminatedAt P σ₂ 2 := by rw [TerminatedAt, hst2_2]; decide
      have hJ2 := termRound_eq h2T_2 fun
        | 0, _ => h0T σ₂
        | 1, _ => h1T_2
        | _ + 2, hj => absurd hj (by omega)
      rw [utility_of_notMem_winners h2T_2 hJ2 (by rw [hst2_2]; decide)]
      set past1 := (wrapperRunHist P σ₁ 1).2
      cases hst1 : st.double past1 ⟨![1, 2], fun _ => Finset.univ, {0}, ∅⟩ {1}
          (fun _ => Finset.univ) with
      | false =>
        have hst2_1 : wrapperState P σ₁ 2 = ⟨![0, 2], fun _ => Finset.univ, {1}, {0}⟩ :=
          wrapperState_succ_eq_mk h1_1 (hproc1 σ₁ past1) rfl (by decide)
            (Fin.forall_fin_two.2
              ⟨by simp [P, oneCaProc_chooseDouble, σ₁, hst1, -Finset.univ_unique], by simp⟩)
            (fun i => by fin_cases i <;> decide)
        have h2T_1 : TerminatedAt P σ₁ 2 := by rw [TerminatedAt, hst2_1]; decide
        have hJ1 := termRound_eq h2T_1 fun
          | 0, _ => h0T σ₁
          | 1, _ => h1T_1
          | _ + 2, hj => absurd hj (by omega)
        rw [utility_of_notMem_winners h2T_1 hJ1 (by rw [hst2_1]; decide)]
      | true =>
        have hst2_1 : wrapperState P σ₁ 2 = ⟨![2, 2], fun _ => Finset.univ, {1}, ∅⟩ :=
          wrapperState_succ_eq_mk h1_1 (hproc1 σ₁ past1) rfl (by decide)
            (Fin.forall_fin_two.2
              ⟨by simp [P, oneCaProc_chooseDouble, σ₁, hst1, -Finset.univ_unique], by simp⟩)
            (fun i => by fin_cases i <;> decide)
        have h2T_1 : ¬ TerminatedAt P σ₁ 2 := by rw [TerminatedAt, hst2_1]; decide
        set past2 := (wrapperRunHist P σ₁ 2).2
        cases hst2 : st.double past2 ⟨![2, 2], fun _ => Finset.univ, {1}, ∅⟩ {1}
            (fun _ => Finset.univ) with
        | false =>
          have hst3_1 : wrapperState P σ₁ 3 = ⟨![0, 2], fun _ => Finset.univ, {1}, {0}⟩ :=
            wrapperState_succ_eq_mk hst2_1 (hproc2 σ₁ past2) rfl (by decide)
              (Fin.forall_fin_two.2
                ⟨by simp [P, oneCaProc_chooseDouble, σ₁, hst2, -Finset.univ_unique], by simp⟩)
              (fun i => by fin_cases i <;> decide)
          have h3T_1 : TerminatedAt P σ₁ 3 := by rw [TerminatedAt, hst3_1]; decide
          have hJ1 := termRound_eq h3T_1 fun
            | 0, _ => h0T σ₁
            | 1, _ => h1T_1
            | 2, _ => h2T_1
            | _ + 3, hj => absurd hj (by omega)
          rw [utility_of_notMem_winners h3T_1 hJ1 (by rw [hst3_1]; decide)]
        | true =>
          have hst3_1 : wrapperState P σ₁ 3 = ⟨![4, 2], fun _ => Finset.univ, {1}, ∅⟩ :=
            wrapperState_succ_eq_mk hst2_1 (hproc2 σ₁ past2) rfl (by decide)
              (Fin.forall_fin_two.2
                ⟨by simp [P, oneCaProc_chooseDouble, σ₁, hst2, -Finset.univ_unique], by simp⟩)
              (fun i => by fin_cases i <;> decide)
          -- Combined invariant for `k ≥ 3`: bundles stay `univ`, zero bids lie in `losers`, and
          -- player `0` either has bid `≥ 4` or has bid `0` and is not a winner.
          have hinv : ∀ k, 3 ≤ k →
              (wrapperState P σ₁ k).bundle = (fun _ => Finset.univ) ∧
              (∀ i, (wrapperState P σ₁ k).val i = 0 → i ∈ (wrapperState P σ₁ k).losers) ∧
              (((wrapperState P σ₁ k).val 0 = 0 ∧ 0 ∉ (wrapperState P σ₁ k).winners) ∨
                4 ≤ (wrapperState P σ₁ k).val 0) := by
            intro k hk
            induction k, hk using Nat.le_induction with
            | base =>
              refine ⟨by rw [hst3_1], fun i hi => by rw [hst3_1] at hi; fin_cases i <;> simp at hi,
                Or.inr (by rw [hst3_1]; decide)⟩
            | succ m hm ih =>
              rcases ih with ⟨hb, hlos, h0⟩
              by_cases htm : TerminatedAt P σ₁ m
              · have heq : wrapperState P σ₁ (m + 1) = wrapperState P σ₁ m := by
                  simp only [wrapperState, wrapperRunHist, wrapperNext, TerminatedAt] at htm ⊢
                  simp only [htm, ↓reduceIte]
                rw [heq]; exact ⟨hb, hlos, h0⟩
              · set st_m := wrapperState P σ₁ m
                set past_m := (wrapperRunHist P σ₁ m).2
                have hproc_prop : (P.proc σ₁ past_m st_m).2 = (fun _ => Finset.univ) ∧
                    (0 ∉ st_m.winners → st_m.val 0 = 0 → 0 ∉ (P.proc σ₁ past_m st_m).1) := by
                  by_cases h0p : 0 < st_m.val 0 <;> by_cases h1p : 0 < st_m.val 1
                  · by_cases hge : st_m.val 1 ≤ st_m.val 0
                    · rw [oneCaProc_fin1_of_order σ₁ past_m st_m hb 0 [1] (by decide)
                        (fun x => by fin_cases x <;> simp [h0p, h1p])
                        (List.pairwise_pair.2 (by
                          rcases lt_or_eq_of_le hge with hlt | heq
                          · exact Or.inl hlt
                          · exact Or.inr ⟨heq, by decide⟩))]
                      exact ⟨rfl, fun _ h0z => absurd h0z h0p.ne'⟩
                    · rw [oneCaProc_fin1_of_order σ₁ past_m st_m hb 1 [0] (by decide)
                        (fun x => by fin_cases x <;> simp [h0p, h1p])
                        (List.pairwise_pair.2 (Or.inl (Nat.lt_of_not_ge hge)))]
                      exact ⟨rfl, fun _ h0z => absurd h0z h0p.ne'⟩
                  · rw [oneCaProc_fin1_of_order σ₁ past_m st_m hb 0 [] (by decide)
                      (fun x => by fin_cases x <;> simp [h0p, h1p]) (List.pairwise_singleton _ _)]
                    exact ⟨rfl, fun _ h0z => absurd h0z h0p.ne'⟩
                  · rw [oneCaProc_fin1_of_order σ₁ past_m st_m hb 1 [] (by decide)
                      (fun x => by fin_cases x <;> simp [h0p, h1p]) (List.pairwise_singleton _ _)]
                    refine ⟨rfl, fun hnw _ => ?_⟩
                    dsimp only
                    split_ifs <;> simp [hnw]
                  · exfalso; apply htm
                    rw [TerminatedAt, Finset.eq_univ_iff_forall]
                    intro i
                    exact Finset.mem_union_right _ (hlos i
                      (by rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> omega))
                have hst_next : wrapperState P σ₁ (m + 1) = wrapperNext P σ₁ past_m st_m := rfl
                rw [hst_next, wrapperNext,
                  ite_eq_right (show st_m.winners ∪ st_m.losers ≠ Finset.univ from htm)]
                refine ⟨hproc_prop.1, fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩, ?_⟩
                rcases h0 with ⟨h0z, hnw⟩ | h4
                · left
                  have hnw' := hproc_prop.2 hnw h0z
                  have h0l : (0 : Fin 2) ∈ st_m.losers := hlos 0 h0z
                  exact ⟨by simp [h0l, h0z], hnw'⟩
                · dsimp only
                  split_ifs with h1 h2
                  · exact Or.inr h4
                  · exact Or.inr (by omega)
                  · exact Or.inl ⟨rfl, fun hw => h1 (Finset.mem_union_left _ hw)⟩
          classical
          simp only [WrapperProc.utility, WrapperProc.alloc, WrapperProc.payment]
          split_ifs with hT hW
          · have hJ_ge3 : 3 ≤ termRound P σ₁ := not_lt.1 fun hlt => by
              have hsp := termRound_spec hT
              match h : termRound P σ₁ with
              | 0 =>
                rw [h] at hsp
                exact h0T σ₁ hsp
              | 1 =>
                rw [h] at hsp
                exact h1T_1 hsp
              | 2 =>
                rw [h] at hsp
                exact h2T_1 hsp
              | _ + 3 => omega
            rcases (hinv (termRound P σ₁) hJ_ge3).2.2 with ⟨_, hnw⟩ | h4
            · exact absurd hW hnw
            · have h4R : (4 : ℝ) ≤ ((wrapperState P σ₁ (termRound P σ₁)).val 0 : ℝ) := by
                exact_mod_cast h4
              have heval : p0.eval ((wrapperState P σ₁ (termRound P σ₁)).bundle 0) ≤ 3 :=
                p0.eval_le_value _
              linarith
          · simp
          · simp
  exact ⟨hnotMem, hdom, hdom.isUndominated, fun h => hdom.isUndominated ⟨_, h⟩⟩

/-! ### 6. Positive non-vacuous `WrapperProc.IsUndominatedImpl` witness (`KSM-PROC`) -/

private def ksm2Bundle : Fin 2 → Finset (Fin 2) := fun _ => {0, 1}

private noncomputable def ksm2Alg (w : Fin 2 → ℝ) : Finset (Fin 2) := by
  classical exact if w 1 ≤ w 0 then {0} else {1}

private theorem ksm2Alg_feas (w : Fin 2 → ℝ) (_ : ∀ i, 0 ≤ w i) :
    (ksm2Alg w : Set (Fin 2)).PairwiseDisjoint ksm2Bundle := by
  classical
  simp only [ksm2Alg]
  split_ifs <;> simp only [Finset.coe_singleton, Set.pairwiseDisjoint_singleton]

private theorem ksm2Extend_singleton (L : Finset (Fin 2)) (w : Fin 2) :
    ksmExtendPareto ksm2Bundle L {w} = {w} := by
  have huniv2 : (Finset.univ : Finset (Fin 2)).sort (· ≤ ·) = [0, 1] :=
    finset_sort_eq [0, 1] (by decide) (fun x => by fin_cases x <;> decide) (by decide)
  have hno : ∀ a : Fin 2, ¬ (a ∉ L ∧ a ∉ ({w} : Finset (Fin 2)) ∧
      ∀ k ∈ ({w} : Finset (Fin 2)), Disjoint (ksm2Bundle a) (ksm2Bundle k)) := by
    intro a ⟨_, hnw, hd⟩
    have hdw := hd w (Finset.mem_singleton_self w)
    exact Finset.disjoint_left.1 hdw (by simp [ksm2Bundle] : (0 : Fin 2) ∈ ksm2Bundle a)
      (by simp [ksm2Bundle])
  rw [ksmExtendPareto, huniv2]
  simp only [List.foldl_cons, List.foldl_nil, hno 0, hno 1, ↓reduceIte]

private theorem ksm2_proc0 (σ : Fin 2 → KsmStrategy (Fin 2) (Fin 2))
    (past : List (WrapperState (Fin 2) (Fin 2))) :
    (ksmProc ksm2Bundle ksm2Alg).proc σ past ⟨fun _ => 1, ksm2Bundle, ∅, ∅⟩ =
      ({0}, ksm2Bundle) := by
  classical
  simp only [ksmProc, ksm2Alg, Nat.cast_one, le_refl, ↓reduceIte]
  have hf : (({0} : Finset (Fin 2)).filter fun i => 0 < (1 : ℕ)) = {0} := by decide
  simp only [hf, Finset.sum_empty, Finset.sum_singleton, Nat.zero_le, ↓reduceIte,
    ksm2Extend_singleton]

private theorem ksm2_proc12 (σ : Fin 2 → KsmStrategy (Fin 2) (Fin 2))
    (past : List (WrapperState (Fin 2) (Fin 2))) :
    (ksmProc ksm2Bundle ksm2Alg).proc σ past ⟨![1, 2], ksm2Bundle, {0}, ∅⟩ =
      ({1}, ksm2Bundle) := by
  classical
  simp only [ksmProc, ksm2Alg]
  have hm : (if ((![1, 2] : Fin 2 → ℕ) 1 : ℝ) ≤ ((![1, 2] : Fin 2 → ℕ) 0 : ℝ)
      then ({0} : Finset (Fin 2)) else {1}) = {1} := by norm_num
  simp only [hm]
  have hf : (({1} : Finset (Fin 2)).filter fun i => 0 < (![1, 2] : Fin 2 → ℕ) i) = {1} := by
    decide
  simp only [hf, Finset.sum_singleton, Matrix.cons_val_zero, Matrix.cons_val_one,
    show (1 : ℕ) ≤ 2 by decide, ↓reduceIte, ksm2Extend_singleton]

private theorem ksm2_proc22 (σ : Fin 2 → KsmStrategy (Fin 2) (Fin 2))
    (past : List (WrapperState (Fin 2) (Fin 2))) :
    (ksmProc ksm2Bundle ksm2Alg).proc σ past ⟨![2, 2], ksm2Bundle, {1}, ∅⟩ =
      ({0}, ksm2Bundle) := by
  classical
  simp only [ksmProc, ksm2Alg]
  have hm : (if ((![2, 2] : Fin 2 → ℕ) 1 : ℝ) ≤ ((![2, 2] : Fin 2 → ℕ) 0 : ℝ)
      then ({0} : Finset (Fin 2)) else {1}) = {0} := by norm_num
  simp only [hm]
  have hf : (({0} : Finset (Fin 2)).filter fun i => 0 < (![2, 2] : Fin 2 → ℕ) i) = {0} := by
    decide
  simp only [hf, Finset.sum_singleton, Matrix.cons_val_zero, Matrix.cons_val_one,
    le_refl, ↓reduceIte, ksm2Extend_singleton]

private theorem ksm2_proc24 (σ : Fin 2 → KsmStrategy (Fin 2) (Fin 2))
    (past : List (WrapperState (Fin 2) (Fin 2))) :
    (ksmProc ksm2Bundle ksm2Alg).proc σ past ⟨![2, 4], ksm2Bundle, {0}, ∅⟩ =
      ({1}, ksm2Bundle) := by
  classical
  simp only [ksmProc, ksm2Alg]
  have hm : (if ((![2, 4] : Fin 2 → ℕ) 1 : ℝ) ≤ ((![2, 4] : Fin 2 → ℕ) 0 : ℝ)
      then ({0} : Finset (Fin 2)) else {1}) = {1} := by norm_num
  simp only [hm]
  have hf : (({1} : Finset (Fin 2)).filter fun i => 0 < (![2, 4] : Fin 2 → ℕ) i) = {1} := by
    decide
  simp only [hf, Finset.sum_singleton, Matrix.cons_val_zero, Matrix.cons_val_one,
    show (2 : ℕ) ≤ 4 by decide, ↓reduceIte, ksm2Extend_singleton]

private def ksm2Players : Fin 2 → SingleValuePlayer (Fin 2) := fun _ =>
  SingleValuePlayer.singleMinded {0, 1} (by decide) 3 (by norm_num)

private theorem ksm2Players_eval (i : Fin 2) : (ksm2Players i).eval (ksm2Bundle i) = 3 :=
  (ksm2Players i).eval_of_mem Finset.Subset.rfl

private theorem ksmProc_chooseDouble {N M : Type*} [Fintype N] [LinearOrder N]
    [DecidableEq M] (b : N → Finset M) (alg : (N → ℝ) → Finset N)
    (s : KsmStrategy N M) (past : List (WrapperState N M)) (st : WrapperState N M)
    (W' : Finset N) (s' : N → Finset M) :
    (ksmProc b alg).chooseDouble s past st W' s' = s past st W' s' := rfl

private def ksm2AlwaysRetire : KsmStrategy (Fin 2) (Fin 2) := fun _ _ _ _ => false

private theorem wrapperRunHist_length {N M Strat : Type*} [Fintype N] [DecidableEq N]
    (P : WrapperProc N M Strat) (σ : N → Strat) (j : ℕ) :
    (wrapperRunHist P σ j).2.length = j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [wrapperRunHist, ih]

private theorem ksm2_ret0_lt (s : KsmStrategy (Fin 2) (Fin 2))
    (hs0 : s [] ⟨fun _ => 1, ksm2Bundle, ∅, ∅⟩ {0} ksm2Bundle = false) :
    let P := ksmProc ksm2Bundle ksm2Alg
    P.utility (Function.update (fun _ : Fin 2 => ksm2AlwaysRetire) 1 s) (ksm2Players 1) 1 <
      P.utility (Function.update (fun _ : Fin 2 => ksm2AlwaysRetire) 1
        (ksmDominantStrategy (M := Fin 2) 1 3)) (ksm2Players 1) 1 := by
  intro P
  set σA : Fin 2 → KsmStrategy (Fin 2) (Fin 2) :=
    Function.update (fun _ : Fin 2 => ksm2AlwaysRetire) 1 s
  set σB : Fin 2 → KsmStrategy (Fin 2) (Fin 2) :=
    Function.update (fun _ : Fin 2 => ksm2AlwaysRetire) 1 (ksmDominantStrategy (M := Fin 2) 1 3)
  have h0A : ¬ TerminatedAt P σA 0 := by
    rw [TerminatedAt]; simp only [wrapperState, wrapperRunHist, initState]; decide
  have h0B : ¬ TerminatedAt P σB 0 := by
    rw [TerminatedAt]; simp only [wrapperState, wrapperRunHist, initState]; decide
  have h1A : wrapperState P σA 1 = ⟨![1, 0], ksm2Bundle, {0}, {1}⟩ :=
    wrapperState_succ_eq_mk (show wrapperState P σA 0 = ⟨fun _ => 1, ksm2Bundle, ∅, ∅⟩ from rfl)
      (ksm2_proc0 σA []) rfl (by decide)
      (Fin.forall_fin_two.2 ⟨by simp, by simp [P, ksmProc_chooseDouble, σA, hs0]⟩)
      (fun i => by fin_cases i <;> decide)
  have h1TA : TerminatedAt P σA 1 := by rw [TerminatedAt, h1A]; decide
  have hJA := termRound_eq h1TA fun j hj => (Nat.lt_one_iff.1 hj) ▸ h0A
  have huA : P.utility σA (ksm2Players 1) 1 = 0 :=
    utility_of_notMem_winners h1TA hJA (by rw [h1A]; decide)
  have hstar0 : ksmDominantStrategy (M := Fin 2) 1 3 []
      ⟨fun _ => 1, ksm2Bundle, ∅, ∅⟩ {0} ksm2Bundle = true := by
    classical
    simp only [ksmDominantStrategy, decide_eq_true_eq]
    norm_num
  have h1B : wrapperState P σB 1 = ⟨![1, 2], ksm2Bundle, {0}, ∅⟩ :=
    wrapperState_succ_eq_mk (show wrapperState P σB 0 = ⟨fun _ => 1, ksm2Bundle, ∅, ∅⟩ from rfl)
      (ksm2_proc0 σB []) rfl (by decide)
      (Fin.forall_fin_two.2 ⟨by simp, by simp [P, ksmProc_chooseDouble, σB, hstar0]⟩)
      (fun i => by fin_cases i <;> decide)
  have h1TB : ¬ TerminatedAt P σB 1 := by rw [TerminatedAt, h1B]; decide
  have h2B : wrapperState P σB 2 = ⟨![0, 2], ksm2Bundle, {1}, {0}⟩ :=
    wrapperState_succ_eq_mk h1B (ksm2_proc12 σB _) rfl (by decide)
      (Fin.forall_fin_two.2 ⟨by simp [P, ksmProc_chooseDouble, σB, ksm2AlwaysRetire], by simp⟩)
      (fun i => by fin_cases i <;> decide)
  have h2TB : TerminatedAt P σB 2 := by rw [TerminatedAt, h2B]; decide
  have hJB := termRound_eq h2TB fun
    | 0, _ => h0B
    | 1, _ => h1TB
    | _ + 2, hj => absurd hj (by omega)
  have huB : P.utility σB (ksm2Players 1) 1 = 1 := by
    rw [utility_of_mem_winners h2TB hJB (by rw [h2B]; simp), h2B]
    simp only [ksm2Players_eval, Matrix.cons_val_one]
    norm_num
  rw [huA, huB]; norm_num

private theorem ksm2_not_double2 (σ : Fin 2 → KsmStrategy (Fin 2) (Fin 2))
    (hst1 : wrapperState (ksmProc ksm2Bundle ksm2Alg) σ 1 = ⟨![1, 2], ksm2Bundle, {0}, ∅⟩)
    (hst2 : wrapperState (ksmProc ksm2Bundle ksm2Alg) σ 2 = ⟨![2, 2], ksm2Bundle, {1}, ∅⟩)
    (hopt1 : ∀ τ, (ksmProc ksm2Bundle ksm2Alg).utility
        (Function.update τ 1 (ksmDominantStrategy (M := Fin 2) 1 3)) (ksm2Players 1) 1 ≤
      (ksmProc ksm2Bundle ksm2Alg).utility (Function.update τ 1 (σ 1)) (ksm2Players 1) 1) :
    σ 1 (wrapperRunHist (ksmProc ksm2Bundle ksm2Alg) σ 2).2
      ⟨![2, 2], ksm2Bundle, {1}, ∅⟩ {0} ksm2Bundle = false := by
  set P := ksmProc ksm2Bundle ksm2Alg
  set past2 := (wrapperRunHist P σ 2).2
  by_contra hne
  have h1t : σ 1 past2 ⟨![2, 2], ksm2Bundle, {1}, ∅⟩ {0} ksm2Bundle = true :=
    Bool.eq_true_of_not_eq_false hne
  let s0Ret : KsmStrategy (Fin 2) (Fin 2) := fun past st W' s' =>
    if past.length ≤ 1 then σ 0 past st W' s' else false
  let τ : Fin 2 → KsmStrategy (Fin 2) (Fin 2) := fun _ => s0Ret
  set σBad : Fin 2 → KsmStrategy (Fin 2) (Fin 2) := Function.update τ 1 (σ 1)
  have hσBad0 : σBad 0 = s0Ret := Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1) (σ 1) τ
  have hσBad1 : σBad 1 = σ 1 := Function.update_self 1 (σ 1) τ
  have hst1' : wrapperRunHist P σBad 1 = wrapperRunHist P σ 1 := by
    change (wrapperNext P σBad [] (wrapperState P σBad 0), [wrapperState P σBad 0]) =
      (wrapperNext P σ [] (wrapperState P σ 0), [wrapperState P σ 0])
    have h0 : wrapperState P σBad 0 = ⟨fun _ => 1, ksm2Bundle, ∅, ∅⟩ := rfl
    have h0' : wrapperState P σ 0 = ⟨fun _ => 1, ksm2Bundle, ∅, ∅⟩ := rfl
    have hnt : (∅ : Finset (Fin 2)) ∪ ∅ ≠ Finset.univ := by decide
    refine Prod.ext ?_ rfl
    rw [h0, h0', wrapperNext, wrapperNext, ite_eq_right hnt, ite_eq_right hnt,
      show P.proc σBad [] _ = ({0}, ksm2Bundle) from ksm2_proc0 σBad [],
      show P.proc σ [] _ = ({0}, ksm2Bundle) from ksm2_proc0 σ []]
    simp only [WrapperState.mk.injEq]
    refine ⟨funext (Fin.forall_fin_two.2 ⟨rfl, by simp only [hσBad1]⟩), trivial, trivial,
      Finset.ext (Fin.forall_fin_two.2 ⟨Iff.rfl, by simp only [Finset.mem_filter, hσBad1]⟩)⟩
  have hst2' : wrapperRunHist P σBad 2 = wrapperRunHist P σ 2 := by
    change (wrapperNext P σBad (wrapperRunHist P σBad 1).2 (wrapperRunHist P σBad 1).1,
        (wrapperRunHist P σBad 1).1 :: (wrapperRunHist P σBad 1).2) =
      (wrapperNext P σ (wrapperRunHist P σ 1).2 (wrapperRunHist P σ 1).1,
        (wrapperRunHist P σ 1).1 :: (wrapperRunHist P σ 1).2)
    rw [hst1']
    refine Prod.ext ?_ rfl
    have hcur1 : (wrapperRunHist P σ 1).1 = ⟨![1, 2], ksm2Bundle, {0}, ∅⟩ := hst1
    have hnt : ({0} : Finset (Fin 2)) ∪ ∅ ≠ Finset.univ := by decide
    have hlen1 : (wrapperRunHist P σ 1).2.length = 1 := wrapperRunHist_length P σ 1
    rw [hcur1, wrapperNext, wrapperNext, ite_eq_right hnt, ite_eq_right hnt,
      show P.proc σBad _ _ = ({1}, ksm2Bundle) from ksm2_proc12 σBad _,
      show P.proc σ _ _ = ({1}, ksm2Bundle) from ksm2_proc12 σ _]
    have hcd0 : P.chooseDouble (σBad 0) (wrapperRunHist P σ 1).2
        ⟨![1, 2], ksm2Bundle, {0}, ∅⟩ {1} ksm2Bundle =
        P.chooseDouble (σ 0) (wrapperRunHist P σ 1).2
        ⟨![1, 2], ksm2Bundle, {0}, ∅⟩ {1} ksm2Bundle := by
      rw [hσBad0]
      simp only [P, ksmProc_chooseDouble, s0Ret, hlen1, le_refl, ↓reduceIte]
    simp only [WrapperState.mk.injEq]
    refine ⟨funext (Fin.forall_fin_two.2 ⟨by simp only [hcd0], by simp only [hσBad1]⟩),
      trivial, trivial,
      Finset.ext (Fin.forall_fin_two.2
        ⟨by simp only [Finset.mem_filter, hcd0], by simp only [Finset.mem_filter, hσBad1]⟩)⟩
  have hcur2 : wrapperState P σBad 2 = ⟨![2, 2], ksm2Bundle, {1}, ∅⟩ :=
    (congrArg Prod.fst hst2').trans hst2
  have hp2 : (wrapperRunHist P σBad 2).2 = past2 := congrArg Prod.snd hst2'
  have hst3' : wrapperState P σBad 3 = ⟨![2, 4], ksm2Bundle, {0}, ∅⟩ :=
    wrapperState_succ_eq_mk hcur2 (ksm2_proc22 σBad past2) hp2 (by decide)
      (Fin.forall_fin_two.2 ⟨by simp, by simp [P, ksmProc_chooseDouble, hσBad1, h1t]⟩)
      (fun i => by fin_cases i <;> decide)
  set past3 := (wrapperRunHist P σBad 3).2
  have hlen3 : past3.length = 3 := wrapperRunHist_length P σBad 3
  have hst4' : wrapperState P σBad 4 = ⟨![0, 4], ksm2Bundle, {1}, {0}⟩ :=
    wrapperState_succ_eq_mk hst3' (ksm2_proc24 σBad past3) rfl (by decide)
      (Fin.forall_fin_two.2 ⟨by simp [P, ksmProc_chooseDouble, hσBad0, s0Ret, hlen3], by simp⟩)
      (fun i => by fin_cases i <;> decide)
  have h0T' : ¬ TerminatedAt P σBad 0 := by
    rw [TerminatedAt]; simp only [wrapperState, wrapperRunHist, initState]; decide
  have h1T' : ¬ TerminatedAt P σBad 1 := by
    rw [TerminatedAt, show wrapperState P σBad 1 = ⟨![1, 2], ksm2Bundle, {0}, ∅⟩ from
      (congrArg Prod.fst hst1').trans hst1]; decide
  have h2T' : ¬ TerminatedAt P σBad 2 := by rw [TerminatedAt, hcur2]; decide
  have h3T' : ¬ TerminatedAt P σBad 3 := by rw [TerminatedAt, hst3']; decide
  have h4T' : TerminatedAt P σBad 4 := by rw [TerminatedAt, hst4']; decide
  have hJ' := termRound_eq h4T' fun
    | 0, _ => h0T'
    | 1, _ => h1T'
    | 2, _ => h2T'
    | 3, _ => h3T'
    | _ + 4, hj => absurd hj (by omega)
  have huBad : P.utility σBad (ksm2Players 1) 1 = -1 := by
    rw [utility_of_mem_winners h4T' hJ' (by rw [hst4']; simp), hst4']
    simp only [ksm2Players_eval, Matrix.cons_val_one]
    norm_num
  have hret : P.utility (Function.update τ 1 ksm2AlwaysRetire) (ksm2Players 1) 1 = 0 := by
    set σR : Fin 2 → KsmStrategy (Fin 2) (Fin 2) := Function.update τ 1 ksm2AlwaysRetire
    have h0R : ¬ TerminatedAt P σR 0 := by
      rw [TerminatedAt]; simp only [wrapperState, wrapperRunHist, initState]; decide
    have h1R : wrapperState P σR 1 = ⟨![1, 0], ksm2Bundle, {0}, {1}⟩ :=
      wrapperState_succ_eq_mk (show wrapperState P σR 0 = ⟨fun _ => 1, ksm2Bundle, ∅, ∅⟩ from rfl)
        (ksm2_proc0 σR []) rfl (by decide)
        (Fin.forall_fin_two.2 ⟨by simp, by simp [P, ksmProc_chooseDouble, σR, ksm2AlwaysRetire]⟩)
        (fun i => by fin_cases i <;> decide)
    have h1TR : TerminatedAt P σR 1 := by rw [TerminatedAt, h1R]; decide
    exact utility_of_notMem_winners h1TR
      (termRound_eq h1TR fun j hj => (Nat.lt_one_iff.1 hj) ▸ h0R) (by rw [h1R]; decide)
  have hdom1 : P.utility (Function.update τ 1 ksm2AlwaysRetire) (ksm2Players 1) 1 ≤
      P.utility (Function.update τ 1 (ksmDominantStrategy (M := Fin 2) 1 3)) (ksm2Players 1) 1 :=
    ksmDominantStrategy_isDominant ksm2Bundle ksm2Alg ksm2Alg_feas 1
      (ksm2Players 1) Finset.Subset.rfl ksm2AlwaysRetire τ
  have hopt_bad : P.utility (Function.update τ 1 (ksmDominantStrategy (M := Fin 2) 1 3))
      (ksm2Players 1) 1 ≤ P.utility σBad (ksm2Players 1) 1 := hopt1 τ
  linarith

/-- Positive non-vacuous witness of genuine `WrapperProc.IsUndominatedImpl`: on a 2-bidder
overlapping KSM auction with `v₀ = v₁ = 3`, letting `D i` be the payoff-optimal strategies for
player `i`, `ksm2AlwaysRetire` lies outside `D 1` and is **strictly weakly dominated**
(`WeaklyDominates`) by `ksmDominantStrategy 1 3 ∈ D 1`, while every profile in `D` (hence every
profile of genuinely undominated strategies by `IsUndominatedImpl.approx_of_isUndominated`)
terminates feasibly and achieves `1`-approximation (`socialWelfare = optWelfare = 3`). -/
example :
    let P := ksmProc ksm2Bundle ksm2Alg
    let σStar : Fin 2 → KsmStrategy (Fin 2) (Fin 2) := fun i => ksmDominantStrategy i 3
    let D : Fin 2 → Set (KsmStrategy (Fin 2) (Fin 2)) := fun i =>
      {st | ∀ σ, P.utility (Function.update σ i (σStar i)) (ksm2Players i) i ≤
        P.utility (Function.update σ i st) (ksm2Players i) i}
    ksm2AlwaysRetire ∉ D 1 ∧
    P.WeaklyDominates (ksm2Players 1) 1 (σStar 1) ksm2AlwaysRetire ∧
    P.IsUndominatedImpl ksm2Players D 1 ∧
    (Terminates P σStar ∧ IsFeasibleAlloc (P.alloc σStar) ∧
      optWelfare ksm2Players ≤ 1 * P.socialWelfare σStar ksm2Players) := by
  intro P σStar D
  have hdom : ∀ i : Fin 2, P.IsDominantStrategy (ksm2Players i) i (σStar i) := fun i =>
    ksmDominantStrategy_isDominant ksm2Bundle ksm2Alg ksm2Alg_feas i (ksm2Players i)
      Finset.Subset.rfl
  have huniv_pair : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have hnotD1 : ksm2AlwaysRetire ∉ D 1 := fun hmem =>
    (ksm2_ret0_lt ksm2AlwaysRetire rfl).not_ge (hmem fun _ => ksm2AlwaysRetire)
  have hwdom : P.WeaklyDominates (ksm2Players 1) 1 (σStar 1) ksm2AlwaysRetire :=
    ⟨hdom 1 ksm2AlwaysRetire, ⟨fun _ => ksm2AlwaysRetire, ksm2_ret0_lt ksm2AlwaysRetire rfl⟩⟩
  have hopt_le3 : optWelfare ksm2Players ≤ 3 := by
    obtain ⟨alloc, hfeas, hEq⟩ := exists_feasibleAlloc_eq_optWelfareOn
      (Finset.univ : Finset (Fin 2)) (fun i => (ksm2Players i).value)
      (fun i => (ksm2Players i).desired)
    change optWelfareOn Finset.univ _ _ ≤ 3
    rw [← hEq]
    classical
    simp only [welfareOn, huniv_pair, Finset.sum_pair (show (0 : Fin 2) ≠ 1 by decide)]
    split_ifs with h0 h1
    · exfalso
      exact Finset.disjoint_left.1 (hfeas (by decide : (0 : Fin 2) ≠ 1))
        (h0 (by decide : (0 : Fin 2) ∈ ({0, 1} : Finset (Fin 2))))
        (h1 (by decide : (0 : Fin 2) ∈ ({0, 1} : Finset (Fin 2))))
    · norm_num [ksm2Players, SingleValuePlayer.singleMinded]
    · norm_num [ksm2Players, SingleValuePlayer.singleMinded]
    · norm_num
  have hwin_ok : ∀ {σ k} {w : Fin 2} {v : Fin 2 → ℕ} {L : Finset (Fin 2)},
      wrapperState P σ k = ⟨v, ksm2Bundle, {w}, L⟩ → TerminatedAt P σ k → termRound P σ = k →
      Terminates P σ ∧ IsFeasibleAlloc (P.alloc σ) ∧
        optWelfare ksm2Players ≤ 1 * P.socialWelfare σ ksm2Players := by
    intro σ k w v L hstk hkT hJ
    refine ⟨⟨k, hkT⟩, fun a b hab => ?_, ?_⟩
    · classical
      simp only [WrapperProc.alloc, show Terminates P σ from ⟨k, hkT⟩, ↓reduceIte, hJ, hstk,
        Finset.mem_singleton]
      fin_cases a <;> fin_cases b <;> fin_cases w <;> first | exact (hab rfl).elim | simp
    · have hSW : P.socialWelfare σ ksm2Players = 3 := by
        classical
        simp only [WrapperProc.socialWelfare, WrapperProc.alloc,
          show Terminates P σ from ⟨k, hkT⟩, ↓reduceIte, hJ, hstk, huniv_pair,
          Finset.sum_pair (show (0 : Fin 2) ≠ 1 by decide), Finset.mem_singleton]
        fin_cases w <;> simp [ksm2Players_eval]
      rw [hSW, one_mul]; exact hopt_le3
  have himpl : P.IsUndominatedImpl ksm2Players D 1 := by
    refine ⟨fun σ hσ => ?_, fun i st hnot => ⟨σStar i, fun _ => le_rfl, hdom i st, ?_⟩⟩
    · have h0T : ¬ TerminatedAt P σ 0 := by
        rw [TerminatedAt]; simp only [wrapperState, wrapperRunHist, initState]; decide
      have h1true : σ 1 [] ⟨fun _ => 1, ksm2Bundle, ∅, ∅⟩ {0} ksm2Bundle = true := by
        cases h : σ 1 [] ⟨fun _ => 1, ksm2Bundle, ∅, ∅⟩ {0} ksm2Bundle
        · exact absurd (hσ 1 fun _ => ksm2AlwaysRetire) (ksm2_ret0_lt (σ 1) h).not_ge
        · rfl
      have hst1 : wrapperState P σ 1 = ⟨![1, 2], ksm2Bundle, {0}, ∅⟩ :=
        wrapperState_succ_eq_mk (show wrapperState P σ 0 = ⟨fun _ => 1, ksm2Bundle, ∅, ∅⟩ from rfl)
          (ksm2_proc0 σ []) rfl (by decide)
          (Fin.forall_fin_two.2 ⟨by simp, by simp [P, ksmProc_chooseDouble, h1true]⟩)
          (fun i => by fin_cases i <;> decide)
      have h1T : ¬ TerminatedAt P σ 1 := by rw [TerminatedAt, hst1]; decide
      set past1 := (wrapperRunHist P σ 1).2
      cases h0ch : σ 0 past1 ⟨![1, 2], ksm2Bundle, {0}, ∅⟩ {1} ksm2Bundle with
      | false =>
        have hst2 : wrapperState P σ 2 = ⟨![0, 2], ksm2Bundle, {1}, {0}⟩ :=
          wrapperState_succ_eq_mk hst1 (ksm2_proc12 σ past1) rfl (by decide)
            (Fin.forall_fin_two.2 ⟨by simp [P, ksmProc_chooseDouble, h0ch], by simp⟩)
            (fun i => by fin_cases i <;> decide)
        have h2T : TerminatedAt P σ 2 := by rw [TerminatedAt, hst2]; decide
        exact hwin_ok hst2 h2T (termRound_eq h2T fun
          | 0, _ => h0T
          | 1, _ => h1T
          | _ + 2, hj => absurd hj (by omega))
      | true =>
        have hst2 : wrapperState P σ 2 = ⟨![2, 2], ksm2Bundle, {1}, ∅⟩ :=
          wrapperState_succ_eq_mk hst1 (ksm2_proc12 σ past1) rfl (by decide)
            (Fin.forall_fin_two.2 ⟨by simp [P, ksmProc_chooseDouble, h0ch], by simp⟩)
            (fun i => by fin_cases i <;> decide)
        have h2T : ¬ TerminatedAt P σ 2 := by rw [TerminatedAt, hst2]; decide
        set past2 := (wrapperRunHist P σ 2).2
        have h1false : σ 1 past2 ⟨![2, 2], ksm2Bundle, {1}, ∅⟩ {0} ksm2Bundle = false :=
          ksm2_not_double2 σ hst1 hst2 (hσ 1)
        have hst3 : wrapperState P σ 3 = ⟨![2, 0], ksm2Bundle, {0}, {1}⟩ :=
          wrapperState_succ_eq_mk hst2 (ksm2_proc22 σ past2) rfl (by decide)
            (Fin.forall_fin_two.2 ⟨by simp, by simp [P, ksmProc_chooseDouble, h1false]⟩)
            (fun i => by fin_cases i <;> decide)
        have h3T : TerminatedAt P σ 3 := by rw [TerminatedAt, hst3]; decide
        exact hwin_ok hst3 h3T (termRound_eq h3T fun
          | 0, _ => h0T
          | 1, _ => h1T
          | 2, _ => h2T
          | _ + 3, hj => absurd hj (by omega))
    · simp only [D, Set.mem_ofPred_eq, not_forall, not_le] at hnot
      exact hnot
  exact ⟨hnotD1, hwdom, himpl,
    himpl.approx_of_isUndominated fun i => (hdom i).isUndominated⟩

end CslibFrontierTests.GameTheory.WrapperMechanisms
