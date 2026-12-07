/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.GurvitsMixedDiscriminant
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete witnesses for `GurvitsMixedDiscriminant`

Non-vacuous client tests exercising every regime of `GurvitsMixedDiscriminant`:

1. Non-commuting `3 × 3` doubly stochastic positive semidefinite tuple certifying
   `Matrix.IsDoublyStochasticPSD`, non-commutativity `Q 0 * Q 1 ≠ Q 1 * Q 0`, Bapat's conjecture
   `2 / 9 ≤ mixedDiscriminant Q`, and Friedland's strict `exp (-3) < mixedDiscriminant Q`.
2. Exact tightness at uniform PSD tuples `n⁻¹ • 1` (`n = 3, 4`).
3. Non-integer real-weighted `3 × 3` (`k = 3, n = 3`, `6 ≤ 27 / 4`) and strictly sparse `4 × 4`
   (`k = 3, n = 4`, exact column support `ncard = 3`, `8 ≤ perm`) matrices certifying
   `Matrix.sharp_schrijver_permanent_lower_bound_real`.
4. Division-free Voorhoeve–Gurvits and two-sided Schrijver–Brégman pincers on `2 × 2` multigraphs,
   `K_{3, 3}` (simultaneous lower and upper equality), and the `4 × 4` crown graph `K_{4, 4} \ M`.
5. Indefinite symmetric matrix `diag(1, -1, 0)` (`¬ PosSemidef`), signed column `![1, -1, 0]`, and
   non-commuting positive definite `3 × 3` pair `(noncommQ 0 + 1, noncommQ 1 + 1)` certifying
   `Matrix.mixedDiscriminant_alexandrov_fenchel`, `Matrix.permanent_alexandrov_fenchel`, and
   `Matrix.mixedDiscriminant_pair_logConcave`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GurvitsMixedDiscriminant

/-! ### 1. Non-commuting `3 × 3` doubly stochastic PSD tuple -/

private noncomputable def noncommQ : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => Matrix.of ![![3 / 4, 1 / 4, 0], ![1 / 4, 1 / 4, 0], ![0, 0, 0]]
  | 1 => Matrix.of ![![0, 0, 0], ![0, 1 / 4, 1 / 4], ![0, 1 / 4, 3 / 4]]
  | 2 => Matrix.of ![![1 / 4, -1 / 4, 0], ![-1 / 4, 1 / 2, -1 / 4], ![0, -1 / 4, 1 / 4]]

private theorem noncommQ_isDoublyStochasticPSD : Matrix.IsDoublyStochasticPSD noncommQ := by
  refine ⟨fun j => ?_, fun j => ?_, ?_⟩
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
    · rw [Matrix.isHermitian_iff_isSymm]
      ext i k
      fin_cases j <;> fin_cases i <;> fin_cases k <;> simp [noncommQ]
    · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Pi.star_apply, star_trivial]
      fin_cases j
      · simp only [noncommQ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        nlinarith [sq_nonneg (v 0), sq_nonneg (v 0 + v 1)]
      · simp only [noncommQ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        nlinarith [sq_nonneg (v 1 + v 2), sq_nonneg (v 2)]
      · simp only [noncommQ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 1 - v 2)]
  · fin_cases j <;> simp [Matrix.trace, Fin.sum_univ_three, noncommQ] <;> norm_num
  · ext i k
    simp only [Fin.sum_univ_three, Matrix.add_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases k <;> simp [noncommQ] <;> norm_num

private theorem noncommQ_not_comm : noncommQ 0 * noncommQ 1 ≠ noncommQ 1 * noncommQ 0 := by
  intro h
  have h02 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 2) h
  simp only [Matrix.mul_apply, Fin.sum_univ_three, noncommQ, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h02
  norm_num at h02

example : Matrix.IsDoublyStochasticPSD noncommQ ∧
    noncommQ 0 * noncommQ 1 ≠ noncommQ 1 * noncommQ 0 ∧
    (2 / 9 : ℝ) ≤ Matrix.mixedDiscriminant noncommQ ∧
    Real.exp (-3 : ℝ) < Matrix.mixedDiscriminant noncommQ := by
  refine ⟨noncommQ_isDoublyStochasticPSD, noncommQ_not_comm, ?_, ?_⟩
  · have h := Matrix.factorial_div_pow_le_mixedDiscriminant noncommQ_isDoublyStochasticPSD
    norm_num [Nat.factorial] at h
    exact h
  · simpa only [Nat.cast_ofNat] using
      Matrix.exp_neg_lt_mixedDiscriminant (by decide) noncommQ_isDoublyStochasticPSD

/-! ### 2. Exact tightness at uniform PSD tuples -/

example :
    Matrix.mixedDiscriminant (fun _ : Fin 3 => (3 : ℝ)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
      2 / 9 ∧
    Matrix.mixedDiscriminant (fun _ : Fin 4 => (4 : ℝ)⁻¹ • (1 : Matrix (Fin 4) (Fin 4) ℝ)) =
      3 / 32 := by
  have h3 := Matrix.mixedDiscriminant_uniformPSD 3
  have h4 := Matrix.mixedDiscriminant_uniformPSD 4
  norm_num [Nat.factorial] at h3 h4 ⊢
  exact ⟨h3, h4⟩

/-! ### 3. Real-weighted non-integer sparse Schrijver witnesses (`k = 3`, `n = 3, 4`) -/

private noncomputable def realCubic3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![3 / 2, 1, 1 / 2], ![1 / 2, 3 / 2, 1], ![1, 1 / 2, 3 / 2]]

example :
    realCubic3 0 0 = 3 / 2 ∧
      (6 : ℝ) ≤ realCubic3.permanent ∧
      realCubic3.permanent = 27 / 4 := by
  have hnn : ∀ i j : Fin 3, 0 ≤ realCubic3 i j := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [realCubic3] <;> norm_num
  have hrow : ∀ i : Fin 3, ∑ j : Fin 3, realCubic3 i j = (3 : ℕ) := fun i => by
    fin_cases i <;> simp [realCubic3, Fin.sum_univ_three] <;> norm_num
  have hcol : ∀ j : Fin 3, ∑ i : Fin 3, realCubic3 i j = (3 : ℕ) := fun j => by
    fin_cases j <;> simp [realCubic3, Fin.sum_univ_three] <;> norm_num
  have hsupp : ∀ j : Fin 3, {i : Fin 3 | realCubic3 i j ≠ 0}.ncard ≤ 3 := fun j =>
    (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq (by simp)
  have hsharp := Matrix.sharp_schrijver_permanent_lower_bound_real (k := 3) (by decide)
    (by decide) hnn hrow hcol hsupp
  norm_num [Nat.factorial] at hsharp
  refine ⟨by simp [realCubic3], hsharp, ?_⟩
  rw [Matrix.permanent]
  have hcard : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
       Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} := by decide
  rw [hcard]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [Fin.prod_univ_three, realCubic3, Matrix.of_apply, Equiv.Perm.one_apply,
    Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide,
    show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide,
    show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

private noncomputable def realSparse4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![0, 3 / 2, 1, 1 / 2],
      ![1 / 2, 0, 3 / 2, 1],
      ![1, 1 / 2, 0, 3 / 2],
      ![3 / 2, 1, 1 / 2, 0]]

-- Strictly sparse (`k = 3 < n = 4`), non-integer witness where `ncard = 3` is binding and
-- `sharp_schrijver_permanent_lower_bound_real` gives `3! * (4 / 3) ^ 1 = 8 ≤ perm`.
example :
    realSparse4 0 1 = 3 / 2 ∧
      (∀ j : Fin 4, {i : Fin 4 | realSparse4 i j ≠ 0}.ncard = 3) ∧
      (8 : ℝ) ≤ realSparse4.permanent := by
  have hnn : ∀ i j : Fin 4, 0 ≤ realSparse4 i j := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [realSparse4] <;> norm_num
  have hrow : ∀ i : Fin 4, ∑ j : Fin 4, realSparse4 i j = (3 : ℕ) := fun i => by
    fin_cases i <;> simp [realSparse4, Fin.sum_univ_four] <;> norm_num
  have hcol : ∀ j : Fin 4, ∑ i : Fin 4, realSparse4 i j = (3 : ℕ) := fun j => by
    fin_cases j <;> simp [realSparse4, Fin.sum_univ_four] <;> norm_num
  have hsupp_eq : ∀ j : Fin 4, {i : Fin 4 | realSparse4 i j ≠ 0}.ncard = 3 := by
    intro j
    have hset : {i : Fin 4 | realSparse4 i j ≠ 0} = ↑(Finset.univ.erase j) := by
      ext i
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
      fin_cases i <;> fin_cases j <;> simp [realSparse4]
    rw [hset, Set.ncard_coe_finset]
    fin_cases j <;> decide
  have hsharp := Matrix.sharp_schrijver_permanent_lower_bound_real (k := 3) (by decide)
    (by decide) hnn hrow hcol (fun j => (hsupp_eq j).le)
  norm_num [Nat.factorial] at hsharp
  exact ⟨by simp [realSparse4], hsupp_eq, hsharp⟩

/-! ### 4. Voorhoeve–Gurvits and cubic bipartite permanent pincers -/

private def multi2 : Matrix (Fin 2) (Fin 2) ℕ := !![2, 1; 1, 2]
private def k33 : Matrix (Fin 3) (Fin 3) ℕ := Matrix.of fun _ _ => 1
private def crown4 : Matrix (Fin 4) (Fin 4) ℕ := Matrix.of fun i j => if i ≠ j then 1 else 0

-- `n = 2` multigraph `!![2, 1; 1, 2]`: `perm = 5` and `9 * 4 ^ 0 = 9 ≤ 10 = 2 * 3 ^ 0 * 5`.
example : multi2.permanent = 5 ∧ 9 * 4 ^ (2 - 2) ≤ 2 * 3 ^ (2 - 2) * multi2.permanent := by
  have hrow : ∀ i : Fin 2, ∑ j : Fin 2, multi2 i j = 3 := fun i => by fin_cases i <;> decide
  have hcol : ∀ j : Fin 2, ∑ i : Fin 2, multi2 i j = 3 := fun j => by fin_cases j <;> decide
  exact ⟨by decide, Matrix.voorhoeve_gurvits_permanent_lower_bound_nat (by decide) hrow hcol⟩

-- Simultaneous lower and upper equality on `K_{3, 3}` (`perm = 6`: `36 = 36` and `216 = 216`).
example : k33.permanent = 6 ∧
    9 * 4 ^ (3 - 2) = 2 * 3 ^ (3 - 2) * k33.permanent ∧
    k33.permanent ^ 3 = 6 ^ 3 ∧
    (9 * 4 ^ (3 - 2) ≤ 2 * 3 ^ (3 - 2) * k33.permanent ∧ k33.permanent ^ 3 ≤ 6 ^ 3) := by
  have h01 : ∀ i j : Fin 3, k33 i j ≤ 1 := fun i j => by fin_cases i <;> fin_cases j <;> decide
  have hrow : ∀ i : Fin 3, ∑ j : Fin 3, k33 i j = 3 := fun i => by fin_cases i <;> decide
  have hcol : ∀ j : Fin 3, ∑ i : Fin 3, k33 i j = 3 := fun j => by fin_cases j <;> decide
  exact ⟨by decide, by decide, by decide,
    Matrix.cubic_bipartite_permanent_pincer (by decide) h01 hrow hcol⟩

-- `crown4` (`K_{4, 4} \ M`, `perm = 9`): `144 ≤ 162` and `729 ≤ 1296`.
example : crown4.permanent = 9 ∧
    (9 * 4 ^ (4 - 2) ≤ 2 * 3 ^ (4 - 2) * crown4.permanent ∧ crown4.permanent ^ 3 ≤ 6 ^ 4) := by
  have h01 : ∀ i j : Fin 4, crown4 i j ≤ 1 := fun i j => by fin_cases i <;> fin_cases j <;> decide
  have hrow : ∀ i : Fin 4, ∑ j : Fin 4, crown4 i j = 3 := fun i => by fin_cases i <;> decide
  have hcol : ∀ j : Fin 4, ∑ i : Fin 4, crown4 i j = 3 := fun j => by fin_cases j <;> decide
  exact ⟨by decide, Matrix.cubic_bipartite_permanent_pincer (by decide) h01 hrow hcol⟩

/-! ### 5. Alexandrov–Fenchel, signed permanent, & mixed discriminant log-concavity witnesses -/

private def indefA : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, -1, 0]

example : indefA.IsSymm ∧ ¬indefA.PosSemidef ∧
    Matrix.mixedDiscriminant (Fin.snoc (Fin.snoc
        (fun _ : Fin 1 => (1 : Matrix (Fin 3) (Fin 3) ℝ)) indefA) indefA) *
      Matrix.mixedDiscriminant (Fin.snoc (Fin.snoc
        (fun _ : Fin 1 => (1 : Matrix (Fin 3) (Fin 3) ℝ)) 1) 1) ≤
      (Matrix.mixedDiscriminant (Fin.snoc (Fin.snoc
        (fun _ : Fin 1 => (1 : Matrix (Fin 3) (Fin 3) ℝ)) indefA) 1)) ^ 2 := by
  refine ⟨Matrix.isSymm_diagonal _, ?_, ?_⟩
  · intro hpsd
    have hdiag := Matrix.posSemidef_diagonal_iff.mp hpsd 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hdiag
    linarith
  · exact Matrix.mixedDiscriminant_alexandrov_fenchel
      (fun _ : Fin 1 => (1 : Matrix (Fin 3) (Fin 3) ℝ))
      (fun _ => Matrix.PosSemidef.one)
      (Matrix.isSymm_diagonal _)
      Matrix.PosSemidef.one

example :
    (Matrix.of fun i j : Fin 3 =>
        (Fin.snoc (Fin.snoc (fun _ : Fin 1 => (![1, 1, 1] : Fin 3 → ℝ))
          ![1, -1, 0]) ![1, -1, 0] : Fin 3 → Fin 3 → ℝ) j i).permanent *
      (Matrix.of fun i j : Fin 3 =>
        (Fin.snoc (Fin.snoc (fun _ : Fin 1 => (![1, 1, 1] : Fin 3 → ℝ))
          ![1, 1, 1]) ![1, 1, 1] : Fin 3 → Fin 3 → ℝ) j i).permanent ≤
      (Matrix.of fun i j : Fin 3 =>
        (Fin.snoc (Fin.snoc (fun _ : Fin 1 => (![1, 1, 1] : Fin 3 → ℝ))
          ![1, -1, 0]) ![1, 1, 1] : Fin 3 → Fin 3 → ℝ) j i).permanent ^ 2 :=
  Matrix.permanent_alexandrov_fenchel
    (fun _ => ![1, 1, 1])
    (fun _ i => by fin_cases i <;> norm_num)
    ![1, -1, 0]
    (fun i => by fin_cases i <;> norm_num)

-- Non-commuting positive definite `3 × 3` pair certifying `mixedDiscriminant_pair_logConcave`
-- at both interior indices `r = 1` (`D_0 * D_2 ≤ D_1 ^ 2`) and `r = 2` (`D_1 * D_3 ≤ D_2 ^ 2`)
-- with strictly positive endpoint discriminants `0 < D_0` and `0 < D_3`.
example :
    let A : Matrix (Fin 3) (Fin 3) ℝ := noncommQ 0 + 1
    let B : Matrix (Fin 3) (Fin 3) ℝ := noncommQ 1 + 1
    A * B ≠ B * A ∧
      0 < Matrix.mixedDiscriminant (fun _ : Fin 3 => B) ∧
      0 < Matrix.mixedDiscriminant (fun _ : Fin 3 => A) ∧
      Matrix.mixedDiscriminant (fun j : Fin 3 => if j.val < 1 - 1 then A else B) *
          Matrix.mixedDiscriminant (fun j : Fin 3 => if j.val < 1 + 1 then A else B) ≤
        (Matrix.mixedDiscriminant (fun j : Fin 3 => if j.val < 1 then A else B)) ^ 2 ∧
      Matrix.mixedDiscriminant (fun j : Fin 3 => if j.val < 2 - 1 then A else B) *
          Matrix.mixedDiscriminant (fun j : Fin 3 => if j.val < 2 + 1 then A else B) ≤
        (Matrix.mixedDiscriminant (fun j : Fin 3 => if j.val < 2 then A else B)) ^ 2 := by
  dsimp only
  set A : Matrix (Fin 3) (Fin 3) ℝ := noncommQ 0 + 1
  set B : Matrix (Fin 3) (Fin 3) ℝ := noncommQ 1 + 1
  have hA_pd : A.PosDef :=
    Matrix.PosDef.posSemidef_add (noncommQ_isDoublyStochasticPSD.1 0) Matrix.PosDef.one
  have hB_pd : B.PosDef :=
    Matrix.PosDef.posSemidef_add (noncommQ_isDoublyStochasticPSD.1 1) Matrix.PosDef.one
  refine ⟨?_, ?_, ?_,
    Matrix.mixedDiscriminant_pair_logConcave (by decide) (by decide)
      hA_pd.posSemidef hB_pd.posSemidef,
    Matrix.mixedDiscriminant_pair_logConcave (by decide) (by decide)
      hA_pd.posSemidef hB_pd.posSemidef⟩
  · intro h
    have h02 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 2) h
    simp only [A, B, Matrix.mul_apply, Fin.sum_univ_three, Matrix.add_apply, Matrix.one_apply,
      noncommQ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h02
    norm_num at h02
  · rw [Matrix.mixedDiscriminant_const]
    exact mul_pos (by norm_num [Nat.factorial]) hB_pd.det_pos
  · rw [Matrix.mixedDiscriminant_const]
    exact mul_pos (by norm_num [Nat.factorial]) hA_pd.det_pos

end CslibFrontierTests.GurvitsMixedDiscriminant
