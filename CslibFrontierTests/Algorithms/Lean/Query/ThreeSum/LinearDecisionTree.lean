/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Algorithms.Lean.Query.ThreeSum.LinearDecisionTree
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Witness Regression Tests for Deterministic Linear Decision Trees

Concrete positive, negative, and boundary witnesses exercising every headline theorem of
`CslibFrontier.Algorithms.Lean.Query.ThreeSum.LinearDecisionTree`:
* Pure-`ℕ` dyadic-midpoint Fredman sorting (`fredmanSort`) with an explicit 3-element permutation
  family (strict subset of `S_3`), including a tied-value witness exercising lexicographic index
  tie-breaking, `mem_realizableLexPerms`, `card_realizableLexPerms_le`, and
  `countQueries_fredmanSort_realizable_le`.
* Zaslavsky ternary hyperplane-arrangement sign-pattern counting (`card_ternarySignPatterns_le`,
  `zaslavskyCount_eq_sum`, `zaslavskyCount_le_pow`).
* 4-linear Real 3-set 3SUM (`realThreeSetSum4Linear`) and distinct-position Real/Integer 3SUM
  (`realThreeSum4Linear`), including a fractional real witness, duplicate-value (`a, a, -2a`) and
  three-zero (`![0, 0, 0]`) positive cases, and the two-zero (`![0, 0, 1]`) negative trap.
* 4-linear Real/Integer Convolution-3SUM (`realThreeArrayConv3Sum4Linear`, `realConv3Sum4Linear`).
* Even `k`-linear (`realEvenKSum`, `k = 4`) and odd `(2k - 2)`-linear (`realOddKSum`, `k = 5`)
  Real `k`-SUM, plus `n = 0` / `n = 1` boundary checks across all six decision trees
  (`rEven ≥ 2` for `realEvenKSum`, all `rOdd` for `realOddKSum`).
-/

public section

namespace CslibFrontierTests.Algorithms.Lean.Query.ThreeSum.LinearDecisionTree

open Cslib.Query.ThreeSum

/-! ### Section 1: Fredman Sorting & Zaslavsky Arrangement Concrete Witnesses -/

private lemma lexRankPerm_eq_of_iff {n r m : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    (f : Fin m → LinearQuery n r) (x : Fin n → G) (π : Equiv.Perm (Fin m))
    (hiff : ∀ a b : Fin m, lexLt f x a b ↔ π a < π b) :
    lexRankPerm f x = π := by
  ext i
  have h1 : ∀ a b : Fin m, lexRankPerm f x a < lexRankPerm f x b ↔ π a < π b :=
    fun a b => (lexRankPerm_lt_iff f x a b).trans (hiff a b)
  have hcard_eq :
      (Finset.univ.filter fun b : Fin m => lexRankPerm f x b < lexRankPerm f x i).card =
      (Finset.univ.filter fun b : Fin m => π b < π i).card := by
    congr 1; ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h1 b i
  have hcard_perm : ∀ (σ : Equiv.Perm (Fin m)) (u : Fin m),
      (Finset.univ.filter fun b : Fin m => σ b < σ u).card = (σ u).val := by
    intro σ u
    have hbij : (Finset.univ.filter fun b : Fin m => σ b < σ u).card =
        (Finset.univ.filter fun c : Fin m => c < σ u).card := by
      refine Finset.card_bij (fun b _ => σ b) ?_ ?_ ?_
      · intro b hb; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩
      · intro b₁ _ b₂ _ heq; exact σ.injective heq
      · intro c hc
        have hc' : σ (σ.symm c) < σ u := by
          simpa only [Equiv.apply_symm_apply] using (Finset.mem_filter.mp hc).2
        exact ⟨σ.symm c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'⟩,
          Equiv.apply_symm_apply σ c⟩
    rw [hbij]
    have hfin : (Finset.univ.filter fun c : Fin m => c < σ u).card =
        (Finset.range (σ u).val).card := by
      refine Finset.card_bij (fun c _ => c.val) ?_ ?_ ?_
      · intro c hc; exact Finset.mem_range.mpr (Finset.mem_filter.mp hc).2
      · intro c₁ _ c₂ _ heq; exact Fin.ext heq
      · intro k hk
        exact ⟨⟨k, lt_trans (Finset.mem_range.mp hk) (σ u).isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩
    rw [hfin, Finset.card_range]
  rw [hcard_perm, hcard_perm] at hcard_eq
  exact hcard_eq

/-- Witness for `eval_fredmanSort` and `countQueries_fredmanSort_le` on an explicit 3-element
permutation family (strict subset of `S_3`) with input `![5, 2, 8]`. -/
theorem witness_fredmanSort_small :
    let forms : Fin 3 → LinearQuery 3 1 := fun i => LinearQuery.coord i
    let fam : Finset (Equiv.Perm (Fin 3)) :=
      {Equiv.refl (Fin 3), Equiv.swap 0 1, Equiv.swap 1 2}
    let inp : Fin 3 → ℤ := ![5, 2, 8]
    let out := (fredmanSort forms fam).eval (honestLinearOracle inp)
    out.Pairwise (lexLt forms inp) ∧
    out.Perm (List.finRange 3) ∧
    (fredmanSort forms fam).countQueries (honestLinearOracle inp) ≤ 5 := by
  intro forms fam inp out
  have hperm_eq : lexRankPerm forms inp = Equiv.swap 0 1 :=
    lexRankPerm_eq_of_iff forms inp (Equiv.swap 0 1) fun a b => by
      fin_cases a <;> fin_cases b <;>
        simp only [lexLt, forms, inp, LinearQuery.eval_coord] <;> decide
  have hmem : lexRankPerm forms inp ∈ fam := by
    rw [hperm_eq]
    simp only [fam, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hev := eval_fredmanSort forms fam inp hmem
  have hq := countQueries_fredmanSort_le forms fam inp hmem
  have hcard_le : fam.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by decide)) 1)
  have hlog_le : Nat.log 2 fam.card ≤ 1 := by
    have h1 := Nat.log_mono_right (b := 2) hcard_le
    have h2 : Nat.log 2 3 < 2 :=
      (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega)).mpr (by omega)
    omega
  exact ⟨hev.1, hev.2, by omega⟩

/-- Witness for `eval_fredmanSort`, `countQueries_fredmanSort_le`, `mem_realizableLexPerms`,
`card_realizableLexPerms_le`, and `countQueries_fredmanSort_realizable_le` on tied input
`![5, 2, 5]`, exercising lexicographic index tie-breaking (`0 < 2`). -/
theorem witness_fredmanSort_ties :
    let forms : Fin 3 → LinearQuery 3 1 := fun i => LinearQuery.coord i
    let fam : Finset (Equiv.Perm (Fin 3)) :=
      {Equiv.refl (Fin 3), Equiv.swap 0 1, Equiv.swap 1 2}
    let inp : Fin 3 → ℤ := ![5, 2, 5]
    let out := (fredmanSort forms fam).eval (honestLinearOracle inp)
    out.Pairwise (lexLt forms inp) ∧
    out.Perm (List.finRange 3) ∧
    (fredmanSort forms fam).countQueries (honestLinearOracle inp) ≤ 5 ∧
    Equiv.swap (0 : Fin 3) 1 ∈ realizableLexPerms ℝ forms ∧
    (realizableLexPerms ℝ forms).card ≤ zaslavskyCount (Nat.choose 3 2) 3 ∧
    (fredmanSort forms (realizableLexPerms ℝ forms)).countQueries
      (honestLinearOracle fun i => (inp i : ℝ)) ≤ 16 := by
  intro forms fam inp out
  have hperm_eq : lexRankPerm forms inp = Equiv.swap 0 1 :=
    lexRankPerm_eq_of_iff forms inp (Equiv.swap 0 1) fun a b => by
      fin_cases a <;> fin_cases b <;>
        simp only [lexLt, forms, inp, LinearQuery.eval_coord] <;> decide
  have hmem : lexRankPerm forms inp ∈ fam := by
    rw [hperm_eq]
    simp only [fam, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hev := eval_fredmanSort forms fam inp hmem
  have hq := countQueries_fredmanSort_le forms fam inp hmem
  have hcard_le : fam.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by decide)) 1)
  have hlog_le : Nat.log 2 fam.card ≤ 1 := by
    have h1 := Nat.log_mono_right (b := 2) hcard_le
    have h2 : Nat.log 2 3 < 2 :=
      (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega)).mpr (by omega)
    omega
  have hreal : Equiv.swap (0 : Fin 3) 1 ∈ realizableLexPerms ℝ forms := by
    rw [mem_realizableLexPerms]
    refine ⟨fun i => (inp i : ℝ), lexRankPerm_eq_of_iff forms _ (Equiv.swap 0 1) fun a b => ?_⟩
    fin_cases a <;> fin_cases b <;>
      simp only [lexLt, forms, inp, LinearQuery.eval_coord, Int.cast_lt, Int.cast_inj] <;> decide
  have hsupp : ∀ (i : Fin 3) (j : Fin 3), j ∉ (Finset.univ : Finset (Fin 3)) →
      (forms i).weights j = 0 := fun _ _ h => absurd (Finset.mem_univ _) h
  have hcard_real : (realizableLexPerms ℝ forms).card ≤ zaslavskyCount (Nat.choose 3 2) 3 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      card_realizableLexPerms_le ℝ forms Finset.univ hsupp
  have hq_real : (fredmanSort forms (realizableLexPerms ℝ forms)).countQueries
      (honestLinearOracle fun i => (inp i : ℝ)) ≤ 16 := by
    have h := countQueries_fredmanSort_realizable_le ℝ forms Finset.univ hsupp
      (fun i => (inp i : ℝ))
    simp only [Finset.card_univ, Fintype.card_fin] at h
    exact h.trans (by decide)
  exact ⟨hev.1, hev.2, by omega, hreal, hcard_real, hq_real⟩

/-- Witness for `zaslavskyCount_eq_sum`, `zaslavskyCount_le_pow`, and `card_ternarySignPatterns_le`
on 3 homogeneous forms in `ℝ^2` with an explicit realized sign pattern `![.gt, .gt, .lt]`. -/
theorem witness_zaslavsky_arrangement :
    let v : Fin 3 → Fin 2 → ℝ := ![![1, 0], ![0, 1], ![1, -1]]
    zaslavskyCount 3 2 = 19 ∧
    zaslavskyCount 3 2 ≤ (2 * 3 + 1) ^ 2 ∧
    (ternarySignPatterns v).card ≤ 19 ∧
    (![Ordering.gt, Ordering.gt, Ordering.lt] : Fin 3 → Ordering) ∈ ternarySignPatterns v := by
  intro v
  have hz : zaslavskyCount 3 2 = 19 := by
    rw [zaslavskyCount_eq_sum]
    decide
  have hpow : zaslavskyCount 3 2 ≤ (2 * 3 + 1) ^ 2 := zaslavskyCount_le_pow 3 2
  have hcard : (ternarySignPatterns v).card ≤ 19 := by
    rw [← hz]
    exact card_ternarySignPatterns_le v
  have hmem : (![Ordering.gt, Ordering.gt, Ordering.lt] : Fin 3 → Ordering) ∈
      ternarySignPatterns v := by
    rw [mem_ternarySignPatterns]
    refine ⟨![1, 2], ?_⟩
    funext i
    fin_cases i
    · unfold signPattern
      rw [Fin.sum_univ_two]
      exact compare_gt_iff_gt.mpr (by dsimp only [v]; norm_num)
    · unfold signPattern
      rw [Fin.sum_univ_two]
      exact compare_gt_iff_gt.mpr (by dsimp only [v]; norm_num)
    · unfold signPattern
      rw [Fin.sum_univ_two]
      exact compare_lt_iff_lt.mpr (by dsimp only [v]; norm_num)
  exact ⟨hz, hpow, hcard, hmem⟩

/-! ### Section 2: 4-Linear Real & Integer 3SUM Concrete Witnesses -/

/-- Witness for `eval_realThreeSetSum4Linear` (positive + negative) and
`countQueries_realThreeSetSum4Linear_le` on `n = 3`. -/
theorem witness_realThreeSetSum4Linear :
    let A : Fin 3 → ℝ := ![1, 4, 7]
    let B : Fin 3 → ℝ := ![2, -5, 9]
    let C : Fin 3 → ℝ := ![10, 1, -6]
    let pos : Fin 3 → ℝ := ![1, 2, 3]
    (realThreeSetSum4Linear 3).eval (honestLinearOracle (concat3 A B C)) = true ∧
    (realThreeSetSum4Linear 3).eval (honestLinearOracle (concat3 pos pos pos)) = false ∧
    ((realThreeSetSum4Linear 3).countQueries (honestLinearOracle (concat3 A B C)) : ℝ) ≤
      24 * (3 : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.logb 2 ((3 : ℝ) + 2)) := by
  intro A B C pos
  refine ⟨?_, ?_, countQueries_realThreeSetSum4Linear_le A B C⟩
  · rw [eval_realThreeSetSum4Linear]
    refine ⟨1, 1, 1, ?_⟩
    simp only [A, B, C, Fin.isValue, Matrix.cons_val_one]
    norm_num
  · refine Bool.eq_false_iff.mpr fun h => ?_
    rw [eval_realThreeSetSum4Linear] at h
    obtain ⟨i, j, k, hsum⟩ := h
    have hpos_ge : ∀ t : Fin 3, (1 : ℝ) ≤ pos t := by
      intro t; fin_cases t <;> dsimp only [pos] <;> norm_num
    linarith [hpos_ge i, hpos_ge j, hpos_ge k]

/-- Witness for `eval_realThreeSum4Linear` (fractional real triple), `eval_realThreeSum4Linear_int`
(distinct values, duplicate `a, a, -2a`, the `![0, 0, 0]` three-zero positive case, and the
`![0, 0, 1]` two-zero negative trap), and `countQueries_realThreeSum4Linear_le`. -/
theorem witness_realThreeSum4Linear :
    let xReal : Fin 3 → ℝ := ![1 / 2, 1 / 2, -1]
    let xPos : Fin 4 → ℤ := ![5, -2, -3, 10]
    let xDup : Fin 4 → ℤ := ![3, 3, -6, 1]
    let xZeros : Fin 3 → ℤ := ![0, 0, 0]
    let xTrap : Fin 3 → ℤ := ![0, 0, 1]
    (realThreeSum4Linear 3).eval (honestLinearOracle xReal) = true ∧
    (realThreeSum4Linear 4).eval (honestLinearOracle fun i => (xPos i : ℝ)) = true ∧
    (realThreeSum4Linear 4).eval (honestLinearOracle fun i => (xDup i : ℝ)) = true ∧
    (realThreeSum4Linear 3).eval (honestLinearOracle fun i => (xZeros i : ℝ)) = true ∧
    (realThreeSum4Linear 3).eval (honestLinearOracle fun i => (xTrap i : ℝ)) = false ∧
    ((realThreeSum4Linear 4).countQueries (honestLinearOracle fun i => (xPos i : ℝ)) : ℝ) ≤
      24 * (4 : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.logb 2 ((4 : ℝ) + 2)) := by
  intro xReal xPos xDup xZeros xTrap
  refine ⟨?_, ?_, ?_, ?_, ?_, countQueries_realThreeSum4Linear_le _⟩
  · rw [eval_realThreeSum4Linear]
    refine ⟨0, 1, 2, by decide, by decide, by decide, ?_⟩
    dsimp only [xReal]
    norm_num
  · rw [eval_realThreeSum4Linear_int]
    exact ⟨0, 1, 2, by decide, by decide, by decide, by decide⟩
  · rw [eval_realThreeSum4Linear_int]
    exact ⟨0, 1, 2, by decide, by decide, by decide, by decide⟩
  · rw [eval_realThreeSum4Linear_int]
    exact ⟨0, 1, 2, by decide, by decide, by decide, by decide⟩
  · refine Bool.eq_false_iff.mpr fun h => ?_
    rw [eval_realThreeSum4Linear_int] at h
    obtain ⟨i, j, k, hij, hjk, hik, hsum⟩ := h
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first
      | exact hij rfl
      | exact hjk rfl
      | exact hik rfl
      | (dsimp only [xTrap] at hsum; norm_num at hsum)

/-! ### Section 3: 4-Linear Real & Integer Convolution-3SUM Concrete Witnesses -/

/-- Witness for `eval_realConv3Sum4Linear_int` (positive), `eval_realConv3Sum4Linear` (negative),
`eval_realThreeArrayConv3Sum4Linear` (positive + negative), `countQueries_realConv3Sum4Linear_le`,
and `countQueries_realThreeArrayConv3Sum4Linear_le`. -/
theorem witness_realConv3Sum4Linear :
    let seq : ℕ → ℤ := fun i =>
      if i = 0 then 2 else if i = 1 then 3 else if i = 2 then 7 else 10
    let noSeq : Fin 3 → ℝ := ![1, 1, 1]
    let A : Fin 3 → ℝ := ![2, 5, 8]
    let B : Fin 3 → ℝ := ![1, 4, 9]
    let C : Fin 3 → ℝ := ![0, 0, 9]
    (realConv3Sum4Linear 4).eval (honestLinearOracle fun i : Fin 4 => (seq i.val : ℝ)) = true ∧
    (realConv3Sum4Linear 3).eval (honestLinearOracle noSeq) = false ∧
    (realThreeArrayConv3Sum4Linear 3).eval (honestLinearOracle (concat3 A B C)) = true ∧
    (realThreeArrayConv3Sum4Linear 3).eval (honestLinearOracle (concat3 noSeq noSeq noSeq)) =
      false ∧
    ((realConv3Sum4Linear 4).countQueries
        (honestLinearOracle fun i : Fin 4 => (seq i.val : ℝ)) : ℝ) ≤
      20 * (4 : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.logb 2 ((4 : ℝ) + 2)) ∧
    ((realThreeArrayConv3Sum4Linear 3).countQueries (honestLinearOracle (concat3 A B C)) : ℝ) ≤
      20 * (3 : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.logb 2 ((3 : ℝ) + 2)) := by
  intro seq noSeq A B C
  have h1 : ∀ t : Fin 3, noSeq t = 1 := fun t => by fin_cases t <;> rfl
  refine ⟨?_, ?_, ?_, ?_, countQueries_realConv3Sum4Linear_le _,
    countQueries_realThreeArrayConv3Sum4Linear_le A B C⟩
  · rw [eval_realConv3Sum4Linear_int]
    exact ⟨1, 2, by omega, rfl⟩
  · refine Bool.eq_false_iff.mpr fun h => ?_
    rw [eval_realConv3Sum4Linear] at h
    obtain ⟨i, j, hij, hsum⟩ := h
    rw [h1, h1, h1] at hsum
    norm_num at hsum
  · rw [eval_realThreeArrayConv3Sum4Linear]
    refine ⟨1, 1, by omega, ?_⟩
    simp only [A, B, C, Fin.isValue, Matrix.cons_val_one]
    norm_num
  · refine Bool.eq_false_iff.mpr fun h => ?_
    rw [eval_realThreeArrayConv3Sum4Linear] at h
    obtain ⟨i, j, hij, hsum⟩ := h
    rw [h1, h1, h1] at hsum
    norm_num at hsum

/-! ### Section 4: Even & Odd Real `k`-SUM Concrete Witnesses -/

/-- Witness for `eval_realEvenKSum` (`k = 4`, positive + negative) and
`countQueries_realEvenKSum_le` (`≤ ((2 * 2) ^ 2 + 4 * 2 + 6) * 2 ^ 2 = 120` 4-linear queries). -/
theorem witness_realEvenKSum :
    let A : Fin (2 * 2) → Fin 2 → ℝ := ![![1, 10], ![2, 20], ![3, 30], ![-6, 40]]
    let B : Fin (2 * 2) → Fin 2 → ℝ := fun _ _ => 1
    (realEvenKSum 2 2).eval (honestLinearOracle (concatK A)) = true ∧
    (realEvenKSum 2 2).eval (honestLinearOracle (concatK B)) = false ∧
    (realEvenKSum 2 2).countQueries (honestLinearOracle (concatK A)) ≤ 120 := by
  intro A B
  refine ⟨?_, ?_, ?_⟩
  · rw [eval_realEvenKSum 2 2 A]
    refine ⟨fun _ => 0, ?_⟩
    change ∑ t : Fin 4, A t 0 = 0
    rw [Fin.sum_univ_four]
    dsimp only [A]
    norm_num
  · refine Bool.eq_false_iff.mpr fun h => ?_
    rw [eval_realEvenKSum 2 2 B] at h
    obtain ⟨idx, hsum⟩ := h
    simp only [B] at hsum
    norm_num at hsum
  · exact (countQueries_realEvenKSum_le (r := 2) (n := 2) (by omega) A).trans
      (by omega)

/-- Witness for `eval_realOddKSum` (`k = 5`, positive + negative) and `countQueries_realOddKSum_le`
(8-linear decision tree). -/
theorem witness_realOddKSum :
    let A : Fin (2 * 2 + 1) → Fin 2 → ℝ := ![![1, 10], ![2, 20], ![3, 30], ![4, 40], ![-10, 50]]
    let B : Fin (2 * 2 + 1) → Fin 2 → ℝ := fun _ _ => 1
    (realOddKSum 2 2).eval (honestLinearOracle (concatK A)) = true ∧
    (realOddKSum 2 2).eval (honestLinearOracle (concatK B)) = false ∧
    ((realOddKSum 2 2).countQueries (honestLinearOracle (concatK A)) : ℝ) ≤
      (32 * (2 : ℝ) ^ 2 + 24) * (2 : ℝ) ^ ((2 * (2 : ℕ) + 1 : ℝ) / 2) *
        Real.sqrt (Real.logb 2 ((2 : ℝ) + 2)) := by
  intro A B
  refine ⟨?_, ?_, countQueries_realOddKSum_le (r := 2) (n := 2) A⟩
  · rw [eval_realOddKSum (r := 2) (n := 2) (by omega) A]
    refine ⟨fun _ => 0, ?_⟩
    change ∑ t : Fin 5, A t 0 = 0
    rw [Fin.sum_univ_five]
    dsimp only [A]
    norm_num
  · refine Bool.eq_false_iff.mpr fun h => ?_
    rw [eval_realOddKSum (r := 2) (n := 2) (by omega) B] at h
    obtain ⟨idx, hsum⟩ := h
    simp only [B] at hsum
    norm_num at hsum

/-- Boundary witness exercising the `n = 0` and `n = 1` query bounds across all six 3SUM,
Convolution-3SUM, and `k`-SUM decision trees (`realThreeSetSum4Linear`, `realThreeSum4Linear`,
`realThreeArrayConv3Sum4Linear`, `realConv3Sum4Linear`, `realEvenKSum` for all `rEven ≥ 2`,
and `realOddKSum` for all `rOdd`). -/
theorem witness_small_n_boundaries (rEven rOdd : ℕ) (hrEven : 2 ≤ rEven)
    (A0 B0 C0 : Fin 0 → ℝ) (A1 B1 C1 : Fin 1 → ℝ)
    (E0 : Fin (2 * rEven) → Fin 0 → ℝ) (E1 : Fin (2 * rEven) → Fin 1 → ℝ)
    (O0 : Fin (2 * rOdd + 1) → Fin 0 → ℝ) (O1 : Fin (2 * rOdd + 1) → Fin 1 → ℝ) :
    (realThreeSetSum4Linear 0).countQueries (honestLinearOracle (concat3 A0 B0 C0)) = 0 ∧
    (realThreeSum4Linear 0).countQueries (honestLinearOracle A0) = 0 ∧
    (realThreeArrayConv3Sum4Linear 0).countQueries (honestLinearOracle (concat3 A0 B0 C0)) = 0 ∧
    (realConv3Sum4Linear 0).countQueries (honestLinearOracle A0) = 0 ∧
    (realEvenKSum rEven 0).countQueries (honestLinearOracle (concatK E0)) = 0 ∧
    (realOddKSum rOdd 0).countQueries (honestLinearOracle (concatK O0)) = 0 ∧
    ((realThreeSetSum4Linear 1).countQueries (honestLinearOracle (concat3 A1 B1 C1)) : ℝ) ≤
      24 * (1 : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.logb 2 ((1 : ℝ) + 2)) ∧
    ((realThreeSum4Linear 1).countQueries (honestLinearOracle A1) : ℝ) ≤
      24 * (1 : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.logb 2 ((1 : ℝ) + 2)) ∧
    ((realThreeArrayConv3Sum4Linear 1).countQueries
        (honestLinearOracle (concat3 A1 B1 C1)) : ℝ) ≤
      20 * (1 : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.logb 2 ((1 : ℝ) + 2)) ∧
    ((realConv3Sum4Linear 1).countQueries (honestLinearOracle A1) : ℝ) ≤
      20 * (1 : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.logb 2 ((1 : ℝ) + 2)) ∧
    (realEvenKSum rEven 1).countQueries (honestLinearOracle (concatK E1)) ≤
      (2 * rEven) ^ 2 + 4 * rEven + 6 ∧
    ((realOddKSum rOdd 1).countQueries (honestLinearOracle (concatK O1)) : ℝ) ≤
      (32 * (rOdd : ℝ) ^ 2 + 24) * (1 : ℝ) ^ ((2 * (rOdd : ℝ) + 1) / 2) *
        Real.sqrt (Real.logb 2 ((1 : ℝ) + 2)) := by
  have h0a := countQueries_realThreeSetSum4Linear_le A0 B0 C0
  have h0b := countQueries_realThreeSum4Linear_le A0
  have h0ac := countQueries_realThreeArrayConv3Sum4Linear_le A0 B0 C0
  have h0c := countQueries_realConv3Sum4Linear_le A0
  have h0e := countQueries_realEvenKSum_le hrEven E0
  have h0o := countQueries_realOddKSum_le O0
  have hexp_ne : (2 * (rOdd : ℝ) + 1) / 2 ≠ 0 := by
    have : (0 : ℝ) ≤ rOdd := Nat.cast_nonneg rOdd
    linarith
  simp only [Nat.cast_zero, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0), mul_zero,
    zero_mul] at h0a h0b h0ac h0c
  simp only [Nat.zero_pow (by omega : 0 < rEven), mul_zero] at h0e
  simp only [Nat.cast_zero, Real.zero_rpow hexp_ne, mul_zero, zero_mul] at h0o
  refine ⟨Nat.eq_zero_of_le_zero (by exact_mod_cast h0a),
    Nat.eq_zero_of_le_zero (by exact_mod_cast h0b),
    Nat.eq_zero_of_le_zero (by exact_mod_cast h0ac),
    Nat.eq_zero_of_le_zero (by exact_mod_cast h0c),
    Nat.eq_zero_of_le_zero h0e,
    Nat.eq_zero_of_le_zero (by exact_mod_cast h0o),
    by simpa only [Nat.cast_one] using countQueries_realThreeSetSum4Linear_le A1 B1 C1,
    by simpa only [Nat.cast_one] using countQueries_realThreeSum4Linear_le A1,
    by simpa only [Nat.cast_one] using countQueries_realThreeArrayConv3Sum4Linear_le A1 B1 C1,
    by simpa only [Nat.cast_one] using countQueries_realConv3Sum4Linear_le A1,
    by simpa only [one_pow, mul_one] using countQueries_realEvenKSum_le hrEven E1,
    by simpa only [Nat.cast_one] using countQueries_realOddKSum_le O1⟩

/-- Non-vacuous check for `realizableLexPerms` over `ℤ`. -/
example (q : LinearQuery 2 1) :
    Equiv.refl (Fin 1) ∈ realizableLexPerms ℤ (fun _ : Fin 1 => q) := by
  refine mem_realizableLexPerms.mpr ⟨0, ?_⟩
  apply Equiv.ext
  intro a
  exact Subsingleton.elim _ _

/-- Non-vacuous computability check for `zaslavskyCount`. -/
example : zaslavskyCount 2 2 = 9 := by decide

/-- Non-vacuous check for `countQueries_realOddKSum_le` at `r = 0`. -/
example (A0 : Fin 1 → Fin 2 → ℝ) :
    ((realOddKSum 0 2).countQueries (honestLinearOracle (concatK A0)) : ℝ) ≤
      (32 * (0 : ℝ) ^ 2 + 24) * (2 : ℝ) ^ ((2 * (0 : ℕ) + 1 : ℝ) / 2) *
        Real.sqrt (Real.logb 2 ((2 : ℝ) + 2)) := by
  simpa using countQueries_realOddKSum_le (r := 0) (n := 2) A0

/-- Non-vacuous check for `@[expose]` and general-oracle `weakenLinear`. -/
example (q : LinearQuery 2 1) :
    (weakenLinear (Nat.le_succ 1) (LinearSignQuery.askM q)).eval
      (fun | .ask _ => Ordering.lt) = Ordering.lt ∧
    (weakenLinear (Nat.le_succ 1) (LinearSignQuery.askM q)).countQueries
      (fun | .ask _ => Ordering.lt) = 1 := by
  refine ⟨?_, ?_⟩
  · rw [eval_weakenLinear_oracle]
    rfl
  · rw [countQueries_weakenLinear_oracle]
    rfl

/-- Transparency check that `@[expose] weakenLinear` unfolds on `LinearSignQuery.askM`. -/
example (q : LinearQuery 2 1) :
    weakenLinear (Nat.le_succ 1) (LinearSignQuery.askM q) =
      LinearSignQuery.askM (q.weaken (Nat.le_succ 1)) := by
  unfold weakenLinear
  rfl

end CslibFrontierTests.Algorithms.Lean.Query.ThreeSum.LinearDecisionTree
