/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.LinearAlgebra.BirkhoffVonNeumannMajorizationAndPerronFrobenius
import Mathlib.Tactic.TypeStar

set_option linter.privateModule false

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron.Tests

open Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron
open scoped BigOperators Matrix

/-! ### 1. Birkhoff–von Neumann polytope and extreme points -/

private theorem test_isDoublyStochasticMat_closure :
    let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let A : Matrix (Fin 2) (Fin 2) ℚ := ![![(1 / 2 : ℚ), 1 / 2], ![1 / 2, 1 / 2]]
    let B : Matrix (Fin 2) (Fin 2) ℚ := ![![(3 / 4 : ℚ), 1 / 4], ![1 / 4, 3 / 4]]
    IsDoublyStochasticMat (σ.toPEquiv.toMatrix : Matrix (Fin 2) (Fin 2) ℚ) ∧
    IsDoublyStochasticMat Aᵀ ∧
    IsDoublyStochasticMat (A * B) ∧
    IsDoublyStochasticMat ((1 / 3 : ℚ) • A + (1 - 1 / 3 : ℚ) • B) := by
  dsimp only
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let A : Matrix (Fin 2) (Fin 2) ℚ := ![![(1 / 2 : ℚ), 1 / 2], ![1 / 2, 1 / 2]]
  let B : Matrix (Fin 2) (Fin 2) ℚ := ![![(3 / 4 : ℚ), 1 / 4], ![1 / 4, 3 / 4]]
  have hA : IsDoublyStochasticMat A := by
    refine ⟨fun i j => by fin_cases i <;> fin_cases j <;> norm_num [A],
      fun i => by fin_cases i <;> simp [A, Fin.sum_univ_two] <;> norm_num,
      fun j => by fin_cases j <;> simp [A, Fin.sum_univ_two] <;> norm_num⟩
  have hB : IsDoublyStochasticMat B := by
    refine ⟨fun i j => by fin_cases i <;> fin_cases j <;> norm_num [B],
      fun i => by fin_cases i <;> simp [B, Fin.sum_univ_two] <;> norm_num,
      fun j => by fin_cases j <;> simp [B, Fin.sum_univ_two] <;> norm_num⟩
  exact ⟨isDoublyStochasticMat_permMatrix σ,
    isDoublyStochasticMat_transpose hA,
    isDoublyStochasticMat_mul_mem hA hB,
    isDoublyStochasticMat_convex_mem hA hB (t := (1 / 3 : ℚ)) (by norm_num) (by norm_num)⟩

private theorem test_birkhoff_von_neumann_iff :
    let A : Matrix (Fin 2) (Fin 2) ℚ := ![![(1 / 2 : ℚ), 1 / 2], ![1 / 2, 1 / 2]]
    let Bad : Matrix (Fin 2) (Fin 2) ℚ := ![![(2 : ℚ), 0], ![0, 1]]
    (∃ (k : ℕ) (c : Fin k → ℚ) (σ : Fin k → Equiv.Perm (Fin 2)),
      1 ≤ k ∧ k ≤ 2 ∧ Function.Injective σ ∧ (∀ r, 0 < c r) ∧ (∑ r, c r = 1) ∧
      A = ∑ r, c r • ((σ r).toPEquiv.toMatrix : Matrix (Fin 2) (Fin 2) ℚ)) ∧
    ¬ (∃ (k : ℕ) (c : Fin k → ℚ) (σ : Fin k → Equiv.Perm (Fin 2)),
      1 ≤ k ∧ k ≤ (2 - 1) ^ 2 + 1 ∧ Function.Injective σ ∧ (∀ r, 0 < c r) ∧ (∑ r, c r = 1) ∧
      Bad = ∑ r, c r • ((σ r).toPEquiv.toMatrix : Matrix (Fin 2) (Fin 2) ℚ)) := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℚ := ![![(1 / 2 : ℚ), 1 / 2], ![1 / 2, 1 / 2]]
  let Bad : Matrix (Fin 2) (Fin 2) ℚ := ![![(2 : ℚ), 0], ![0, 1]]
  have hA : IsDoublyStochasticMat A := by
    refine ⟨fun i j => by fin_cases i <;> fin_cases j <;> norm_num [A],
      fun i => by fin_cases i <;> simp [A, Fin.sum_univ_two] <;> norm_num,
      fun j => by fin_cases j <;> simp [A, Fin.sum_univ_two] <;> norm_num⟩
  have hBad : ¬ IsDoublyStochasticMat Bad := by
    rintro ⟨_, hrow, _⟩
    have h0 := hrow 0
    simp [Bad, Fin.sum_univ_two] at h0
  exact ⟨(birkhoff_von_neumann_iff A).mp hA, fun h => hBad ((birkhoff_von_neumann_iff Bad).mpr h)⟩

private theorem test_extremePoints_isDoublyStochasticMat_eq_perm :
    let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let A : Matrix (Fin 2) (Fin 2) ℚ := ![![(1 / 2 : ℚ), 1 / 2], ![1 / 2, 1 / 2]]
    ((σ.toPEquiv.toMatrix : Matrix (Fin 2) (Fin 2) ℚ) ∈
      Set.extremePoints ℚ {M : Matrix (Fin 2) (Fin 2) ℚ | IsDoublyStochasticMat M}) ∧
    (A ∉ Set.extremePoints ℚ {M : Matrix (Fin 2) (Fin 2) ℚ | IsDoublyStochasticMat M}) := by
  dsimp only
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let A : Matrix (Fin 2) (Fin 2) ℚ := ![![(1 / 2 : ℚ), 1 / 2], ![1 / 2, 1 / 2]]
  have heq := extremePoints_isDoublyStochasticMat_eq_perm (F := ℚ) (n := 2)
  rw [heq]
  refine ⟨⟨σ, rfl⟩, ?_⟩
  rintro ⟨τ, hτ⟩
  have h00 := congrFun (congrFun hτ 0) 0
  simp only [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq,
    Matrix.cons_val_zero] at h00
  split_ifs at h00 <;> norm_num at h00

/-! ### 2. Majorization, Hardy–Littlewood–Pólya, Karamata, Schur, Muirhead, and AM–GM -/

private theorem test_hardy_littlewood_polya_majorization :
    let x : Fin 2 → ℚ := ![(3 : ℚ), 1]
    let y : Fin 2 → ℚ := ![(2 : ℚ), 2]
    (∃ M : Matrix (Fin 2) (Fin 2) ℚ, IsDoublyStochasticMat M ∧ y = M *ᵥ x) ∧
    IsTTransformChain x y ∧
    ¬ IsTTransformChain y x := by
  dsimp only
  let x : Fin 2 → ℚ := ![(3 : ℚ), 1]
  let y : Fin 2 → ℚ := ![(2 : ℚ), 2]
  let A : Matrix (Fin 2) (Fin 2) ℚ := ![![(1 / 2 : ℚ), 1 / 2], ![1 / 2, 1 / 2]]
  have hA : IsDoublyStochasticMat A := by
    refine ⟨fun i j => by fin_cases i <;> fin_cases j <;> norm_num [A],
      fun i => by fin_cases i <;> simp [A, Fin.sum_univ_two] <;> norm_num,
      fun j => by fin_cases j <;> simp [A, Fin.sum_univ_two] <;> norm_num⟩
  have hAx : y = A *ᵥ x := by
    funext i
    fin_cases i <;> simp [A, x, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hds : ∃ M : Matrix (Fin 2) (Fin 2) ℚ, IsDoublyStochasticMat M ∧ y = M *ᵥ x := ⟨A, hA, hAx⟩
  have hmaj : VecMajorizes x y := (vecMajorizes_iff_exists_doublyStochastic x y).mpr hds
  have hchain : IsTTransformChain x y := (vecMajorizes_iff_isTTransformChain x y).mp hmaj
  have hnot_maj : ¬ VecMajorizes y x := by
    intro hmaj'
    have h0 := hmaj'.left 0
    have hsortx : x ∘ Tuple.sortDesc x = x := by
      have hx_anti : Antitone (x ∘ (1 : Equiv.Perm (Fin 2))) := fun i j hij => by
        fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢
      exact Tuple.unique_antitone (Tuple.antitone_sortDesc x) hx_anti
    have hsorty : y ∘ Tuple.sortDesc y = y := by
      have hy_anti : Antitone (y ∘ (1 : Equiv.Perm (Fin 2))) := fun i j hij => by
        fin_cases i <;> fin_cases j <;> simp [y] at hij ⊢
      exact Tuple.unique_antitone (Tuple.antitone_sortDesc y) hy_anti
    rw [hsortx, hsorty, Fin.sum_univ_two, Fin.sum_univ_two] at h0
    have h10 : ¬ ((1 : Fin 2) ≤ 0) := by decide
    simp only [le_refl, ↓reduceIte, h10, add_zero, x, y, Matrix.cons_val_zero] at h0
    norm_num at h0
  exact ⟨hds, hchain, fun hc => hnot_maj ((vecMajorizes_iff_isTTransformChain y x).mpr hc)⟩

private theorem test_sq_convexOn : ConvexOn ℚ Set.univ (fun t : ℚ => t ^ 2) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hdiff : (a * u ^ 2 + b * v ^ 2) - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
    have hb_eq : b = 1 - a := by linarith
    rw [hb_eq]
    ring
  have hnn : 0 ≤ a * b * (u - v) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  linarith

private theorem test_karamata_majorization :
    let x : Fin 2 → ℚ := ![(3 : ℚ), 1]
    let y : Fin 2 → ℚ := ![(2 : ℚ), 2]
    ∑ i : Fin 2, (y i) ^ 2 ≤ ∑ i : Fin 2, (x i) ^ 2 := by
  intro x y
  have hmaj : VecMajorizes x y := by
    let A : Matrix (Fin 2) (Fin 2) ℚ := ![![(1 / 2 : ℚ), 1 / 2], ![1 / 2, 1 / 2]]
    refine (vecMajorizes_iff_exists_doublyStochastic x y).mpr
      ⟨A, ⟨fun i j => by fin_cases i <;> fin_cases j <;> norm_num [A],
        fun i => by fin_cases i <;> simp [A, Fin.sum_univ_two] <;> norm_num,
        fun j => by fin_cases j <;> simp [A, Fin.sum_univ_two] <;> norm_num⟩, ?_⟩
    funext i
    fin_cases i <;> simp [A, x, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  exact (karamata_majorization_iff x y).mp hmaj (fun t => t ^ 2) test_sq_convexOn

private theorem test_schur_convex_sum_and_pinch :
    let x : Fin 2 → ℚ := ![(3 : ℚ), 1]
    let Φ : (Fin 2 → ℚ) → ℚ := fun z => ∑ i : Fin 2, (z i) ^ 2
    IsSchurConvexFn Φ ∧
    (∀ (z : Fin 2 → ℚ) (σ : Equiv.Perm (Fin 2)), Φ (fun i => z (σ i)) = Φ z) ∧
    Φ (tTransformMat (0 : Fin 2) 1 (1 / 3 : ℚ) *ᵥ x) ≤ Φ x := by
  intro x Φ
  have hschur : IsSchurConvexFn Φ := isSchurConvexFn_sum_of_convexOn (n := 2) test_sq_convexOn
  have ⟨hsym, hpinch⟩ := (isSchurConvexFn_iff_symm_pinch Φ).mp hschur
  exact ⟨hschur, hsym, hpinch x 0 1 (1 / 3 : ℚ) (by norm_num) (by norm_num)⟩

private theorem test_muirhead_and_am_gm :
    let a : Fin 2 → ℕ := ![2, 0]
    let b : Fin 2 → ℕ := ![1, 1]
    (∀ x : Fin 2 → ℚ, (∀ i, 0 < x i) → muirheadSymSum b x ≤ muirheadSymSum a x) ∧
    (muirheadSymSum b ![(0 : ℚ), 3] ≤ muirheadSymSum a ![(0 : ℚ), 3]) ∧
    ((∏ i : Fin 2, (![(1 : ℚ), 4] i)) * (2 : ℚ) ^ 2 < (∑ i : Fin 2, ![(1 : ℚ), 4] i) ^ 2) ∧
    ((∏ i : Fin 2, (![(3 : ℚ), 3] i)) * (2 : ℚ) ^ 2 = (∑ i : Fin 2, ![(3 : ℚ), 3] i) ^ 2) := by
  dsimp only
  let a : Fin 2 → ℕ := ![2, 0]
  let b : Fin 2 → ℕ := ![1, 1]
  have hmaj : VecMajorizes (fun i : Fin 2 => (a i : ℚ)) (fun i : Fin 2 => (b i : ℚ)) := by
    let A : Matrix (Fin 2) (Fin 2) ℚ := ![![(1 / 2 : ℚ), 1 / 2], ![1 / 2, 1 / 2]]
    refine (vecMajorizes_iff_exists_doublyStochastic _ _).mpr
      ⟨A, ⟨fun i j => by fin_cases i <;> fin_cases j <;> norm_num [A],
        fun i => by fin_cases i <;> simp [A, Fin.sum_univ_two] <;> norm_num,
        fun j => by fin_cases j <;> simp [A, Fin.sum_univ_two] <;> norm_num⟩, ?_⟩
    funext i
    fin_cases i <;> simp [A, a, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hx1 : ∀ i : Fin 2, 0 ≤ (![(1 : ℚ), 4] i) := fun i => by fin_cases i <;> norm_num
  have hx2 : ∀ i : Fin 2, 0 ≤ (![(3 : ℚ), 3] i) := fun i => by fin_cases i <;> norm_num
  refine ⟨(muirhead_symmetric_ineq_iff (F := ℚ) a b).mpr hmaj,
    muirhead_symmetric_ineq_of_nonneg hmaj (x := ![(0 : ℚ), 3])
      (fun i => by fin_cases i <;> norm_num),
    lt_of_le_of_ne (ordered_field_am_gm hx1) fun h => ?_,
    (ordered_field_am_gm_eq_iff hx2).mpr fun i j => by fin_cases i <;> fin_cases j <;> rfl⟩
  have h01 := (ordered_field_am_gm_eq_iff hx1).mp h 0 1
  norm_num at h01

/-! ### 3. Quadratic norm, Levy–Desplanques, Gershgorin, and Fiedler–Pták `M`-matrices -/

private theorem test_quadraticNegOne_norm :
    let z : QuadraticAlgebra ℚ (-1) 0 := ⟨3, 4⟩
    let zs : Fin 2 → QuadraticAlgebra ℚ (-1) 0 := ![⟨3, 4⟩, ⟨0, 5⟩]
    let rs : Fin 2 → ℚ := ![5, 5]
    0 ≤ QuadraticAlgebra.norm z ∧
    QuadraticAlgebra.norm (∑ j : Fin 2, zs j) ≤ (∑ j : Fin 2, rs j) ^ 2 := by
  dsimp only
  let z : QuadraticAlgebra ℚ (-1) 0 := ⟨3, 4⟩
  let zs : Fin 2 → QuadraticAlgebra ℚ (-1) 0 := ![⟨3, 4⟩, ⟨0, 5⟩]
  let rs : Fin 2 → ℚ := ![5, 5]
  exact ⟨quadraticNegOne_norm_nonneg z,
    quadraticNegOne_norm_sum_le zs rs
      (fun j => by fin_cases j <;> norm_num [rs])
      (fun j => by
        fin_cases j <;> simp [zs, rs, QuadraticAlgebra.norm_def] <;> norm_num)⟩

private theorem eval_charpoly_fin_two {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) (t : R) :
    M.charpoly.eval t = (t - M 0 0) * (t - M 1 1) - M 0 1 * M 1 0 := by
  rw [Matrix.eval_charpoly, Matrix.det_fin_two]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, ↓reduceIte,
    h01, h10, zero_sub, neg_mul, mul_neg, neg_neg]

private theorem test_levy_desplanques_and_gershgorin :
    let A : Matrix (Fin 2) (Fin 2) ℚ := ![![(3 : ℚ), 1], ![1, 3]]
    let B : Matrix (Fin 2) (Fin 2) ℚ := ![![(2 : ℚ), 1], ![1, 2]]
    IsUnit A ∧
    IsUnit (A.map (algebraMap ℚ (QuadraticAlgebra ℚ (-1) 0))) ∧
    0 < A.det ∧
    (∃ i : Fin 2, |(3 : ℚ) - B i i| ≤ ∑ j ∈ (Finset.univ : Finset (Fin 2)).erase i, |B i j|) ∧
    (∃ i : Fin 2,
      QuadraticAlgebra.norm
        (algebraMap ℚ (QuadraticAlgebra ℚ (-1) 0) 3 -
          algebraMap ℚ (QuadraticAlgebra ℚ (-1) 0) (B i i)) ≤
        (∑ j ∈ (Finset.univ : Finset (Fin 2)).erase i, |B i j|) ^ 2) := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℚ := ![![(3 : ℚ), 1], ![1, 3]]
  let B : Matrix (Fin 2) (Fin 2) ℚ := ![![(2 : ℚ), 1], ![1, 2]]
  have hdiag : ∀ i : Fin 2, ∑ j ∈ (Finset.univ : Finset (Fin 2)).erase i, |A i j| < A i i := by
    intro i
    fin_cases i
    · change ∑ j ∈ (Finset.univ : Finset (Fin 2)).erase (0 : Fin 2), |A 0 j| < A 0 0
      have her : (Finset.univ : Finset (Fin 2)).erase (0 : Fin 2) = {1} := by decide
      rw [her]; simp [A]
    · change ∑ j ∈ (Finset.univ : Finset (Fin 2)).erase (1 : Fin 2), |A 1 j| < A 1 1
      have her : (Finset.univ : Finset (Fin 2)).erase (1 : Fin 2) = {0} := by decide
      rw [her]; simp [A]
  have hdiag_abs : ∀ i : Fin 2, ∑ j ∈ (Finset.univ : Finset (Fin 2)).erase i, |A i j| < |A i i| :=
    fun i => lt_of_lt_of_le (hdiag i) (le_abs_self _)
  have ⟨hunitA, hunitAC⟩ := levy_desplanques_isUnit hdiag_abs
  have hB3 : B.charpoly.eval (3 : ℚ) = 0 := by
    rw [eval_charpoly_fin_two]
    simp [B]
    norm_num
  have hB3C : (B.charpoly.map (algebraMap ℚ (QuadraticAlgebra ℚ (-1) 0))).eval
      (algebraMap ℚ (QuadraticAlgebra ℚ (-1) 0) 3) = 0 := by
    rw [Polynomial.eval_map_apply, hB3, map_zero]
  exact ⟨hunitA, hunitAC, levy_desplanques_det_pos_of_diag_dom hdiag,
    gershgorin_disc_real B hB3, gershgorin_disc_quadratic B hB3C⟩

private theorem test_fiedler_ptak_mMatrix :
    let A : Matrix (Fin 2) (Fin 2) ℚ := ![![(0 : ℚ), 1], ![1, 0]]
    IsUnit ((2 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ) - A) ∧
    (∀ i j : Fin 2, 0 ≤ ((2 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ) - A)⁻¹ i j) ∧
    (∀ k : Fin 2, 0 < sylvesterLeadingMinor ((2 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ) - A) k) ∧
    0 < (((2 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ) - A).submatrix
      (fun i : Fin ({(1 : Fin 2)} : Finset (Fin 2)).card =>
        (({(1 : Fin 2)} : Finset (Fin 2)).orderIsoOfFin rfl i).val)
      (fun j : Fin ({(1 : Fin 2)} : Finset (Fin 2)).card =>
        (({(1 : Fin 2)} : Finset (Fin 2)).orderIsoOfFin rfl j).val)).det := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℚ := ![![(0 : ℚ), 1], ![1, 0]]
  have hA : ∀ i j : Fin 2, 0 ≤ A i j := fun i j => by
    fin_cases i <;> fin_cases j <;> norm_num [A]
  have hx : ∃ x : Fin 2 → ℚ, (∀ i, 0 < x i) ∧ ∀ i, (A *ᵥ x) i < (2 : ℚ) * x i := by
    refine ⟨![(1 : ℚ), 1], fun i => by fin_cases i <;> norm_num, fun i => ?_⟩
    fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have ⟨hunit, hinv⟩ := (fiedler_ptak_mMatrix_inv_nonneg_iff hA (2 : ℚ)).mpr hx
  have hsylv := (fiedler_ptak_mMatrix_sylvester_iff hA (2 : ℚ)).mp hx
  exact ⟨hunit, hinv, hsylv, fiedler_ptak_mMatrix_principal_det_pos hA (2 : ℚ) hsylv {1}⟩

/-! ### 4. Artin–Schreier real closure, Euler–Lagrange splitting, & Perron–Frobenius -/

private theorem test_realClosed_and_perron_frobenius_all :
    ∃ (R : Type) (instF : Field R) (instL : LinearOrder R),
      letI : Field R := instF
      letI : LinearOrder R := instL
      ∃ (hSOR : IsStrictOrderedRing R) (hRC : IsRealClosed R),
        letI : IsStrictOrderedRing R := hSOR
        letI : IsRealClosed R := hRC
        let A : Matrix (Fin 2) (Fin 2) R := ![![1, 2], ![2, 1]]
        let B : Matrix (Fin 2) (Fin 2) R := ![![1, 1], ![2, 1]]
        let C : Matrix (Fin 2) (Fin 2) R := ![![2, 0], ![1, 1]]
        (principalMinorRootFinset A).Nonempty ∧
        perronFrobeniusRoot (by decide : 1 ≤ 2) A = 3 ∧
        A.charpoly.eval (3 : R) = 0 ∧
        (0 : R) < 3 ∧
        (IsUnit ((4 : R) • (1 : Matrix (Fin 2) (Fin 2) R) - A) ∧
          ∀ i j : Fin 2, 0 < ((4 : R) • (1 : Matrix (Fin 2) (Fin 2) R) - A)⁻¹ i j) ∧
        (∃! v : Fin 2 → R, (∀ i, 0 < v i) ∧ (∑ i, v i = 1) ∧ A *ᵥ v = (3 : R) • v) ∧
        0 < A.charpoly.derivative.eval (3 : R) ∧
        ¬ (((Polynomial.X : Polynomial R) - Polynomial.C (3 : R)) ^ 2 ∣ A.charpoly) ∧
        (∀ u w : Fin 2 → R, A *ᵥ u = (3 : R) • u → w ≠ 0 → A *ᵥ w = (3 : R) • w →
          ∃ c : R, u = c • w) ∧
        perronFrobeniusRoot (by decide : 1 ≤ 2) B < 3 ∧
        QuadraticAlgebra.norm (algebraMap R (QuadraticAlgebra R (-1) 0) (-1)) ≤ (3 : R) ^ 2 ∧
        QuadraticAlgebra.norm (algebraMap R (QuadraticAlgebra R (-1) 0) (-1)) < (3 : R) ^ 2 ∧
        (((Polynomial.X : Polynomial R) ^ 2 + 1).map
          (algebraMap R (QuadraticAlgebra R (-1) 0))).Splits ∧
        0 ≤ perronFrobeniusRoot (by decide : 1 ≤ 2) C ∧
        C.charpoly.eval (perronFrobeniusRoot (by decide : 1 ≤ 2) C) = 0 ∧
        (∃ v : Fin 2 → R, v ≠ 0 ∧ (∀ i, 0 ≤ v i) ∧
          C *ᵥ v = perronFrobeniusRoot (by decide : 1 ≤ 2) C • v) ∧
        QuadraticAlgebra.norm (algebraMap R (QuadraticAlgebra R (-1) 0) 2) ≤
          perronFrobeniusRoot (by decide : 1 ≤ 2) C ^ 2 := by
  rcases exists_isRealClosed_algExt ℚ with ⟨R, instF, instL, hSOR, hRC, ι, hord, _halg⟩
  let _ : Field R := instF
  let _ : LinearOrder R := instL
  let _ : IsStrictOrderedRing R := hSOR
  let _ : IsRealClosed R := hRC
  have _hι_lt : ι 0 < ι 1 := by
    refine lt_of_le_of_ne ((hord 0 1).mp (by norm_num)) fun h => ?_
    have hle : (1 : ℚ) ≤ 0 := (hord 1 0).mpr h.symm.le
    norm_num at hle
  let A : Matrix (Fin 2) (Fin 2) R := ![![1, 2], ![2, 1]]
  let B : Matrix (Fin 2) (Fin 2) R := ![![1, 1], ![2, 1]]
  let C : Matrix (Fin 2) (Fin 2) R := ![![2, 0], ![1, 1]]
  have hApos : ∀ i j : Fin 2, 0 < A i j := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [A]
  have hAirr : IsIrreducibleNonnegMat A :=
    ⟨fun i j => (hApos i j).le, fun i j => ⟨1, by rw [pow_one]; exact hApos i j⟩⟩
  have hB0 : ∀ i j : Fin 2, 0 ≤ B i j := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [B]
  have hBA : ∀ i j : Fin 2, B i j ≤ A i j := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [A, B]
  have hBne : B ≠ A := fun h => by
    have h01 := congrFun (congrFun h 0) 1
    simp [A, B] at h01
  have hC0 : ∀ i j : Fin 2, 0 ≤ C i j := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [C]
  have hneA := principalMinorRootFinset_nonempty (by decide : 1 ≤ 2) A
  have hu_eig : A *ᵥ (![(1 : R), 1]) = (3 : R) • ![(1 : R), 1] := by
    funext i
    fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hu_ne : (![(1 : R), 1]) ≠ 0 := fun h => by
    have h0 := congrFun h 0
    simp at h0
  have hρA_eq : perronFrobeniusRoot (by decide : 1 ≤ 2) A = 3 :=
    (perron_frobenius_irreducible_nonneg_eigenvalue_eq (by decide : 1 ≤ 2) hAirr
      (fun i => by fin_cases i <;> exact zero_le_one) hu_ne hu_eig).symm
  have ⟨hcharA, hρposA, hresA⟩ :=
    perron_frobenius_irreducible_root_and_resolvent (by decide : 1 ≤ 2) hAirr
  have hv_uniq := perron_frobenius_irreducible_eigenvector_existsUnique (by decide : 1 ≤ 2) hAirr
  have ⟨hderivA, hnsqA, hgeomA⟩ := perron_frobenius_irreducible_simple (by decide : 1 ≤ 2) hAirr
  have hres4 := hresA 4 (by rw [hρA_eq]; linarith [zero_lt_one (α := R)])
  have hstrictB : perronFrobeniusRoot (by decide : 1 ≤ 2) B < 3 := by
    rw [← hρA_eq]
    exact perron_frobenius_strict_mono (by decide : 1 ≤ 2) hAirr hB0 hBA hBne
  have hcw := perron_frobenius_collatz_wielandt (by decide : 1 ≤ 2) hAirr
    (x := ![(1 : R), 1]) (fun i => by fin_cases i <;> exact zero_lt_one)
  have _hcw_bounds := hcw.left.trans hcw.right.left
  have _hcw_min := hcw.right.right.left.mpr (by rw [hρA_eq]; exact hu_eig)
  have _hcw_max := hcw.right.right.right.mpr (by rw [hρA_eq]; exact hu_eig)
  have hAm1 : A.charpoly.eval (-1 : R) = 0 := by
    rw [eval_charpoly_fin_two]
    simp [A]
    ring
  have hAm1C : (A.charpoly.map (algebraMap R (QuadraticAlgebra R (-1) 0))).eval
      (algebraMap R (QuadraticAlgebra R (-1) 0) (-1)) = 0 := by
    rw [Polynomial.eval_map_apply, hAm1, map_zero]
  have hdom_m1 : QuadraticAlgebra.norm (algebraMap R (QuadraticAlgebra R (-1) 0) (-1)) ≤
      (3 : R) ^ 2 := by
    have h := perron_frobenius_spectral_dominance (by decide : 1 ≤ 2) hAirr hAm1C
    rwa [hρA_eq] at h
  have hne_m1 : algebraMap R (QuadraticAlgebra R (-1) 0) (-1) ≠
      algebraMap R (QuadraticAlgebra R (-1) 0) (perronFrobeniusRoot (by decide : 1 ≤ 2) A) := by
    intro h
    have hre := congrArg QuadraticAlgebra.re h
    simp only [← QuadraticAlgebra.C_eq_algebraMap, QuadraticAlgebra.re_C, hρA_eq] at hre
    linarith [zero_lt_one (α := R)]
  have hgap_m1 : QuadraticAlgebra.norm (algebraMap R (QuadraticAlgebra R (-1) 0) (-1)) <
      (3 : R) ^ 2 := by
    have h := perron_frobenius_pos_spectral_gap (by decide : 1 ≤ 2) hApos hAm1C hne_m1
    rwa [hρA_eq] at h
  have hsplits := isRealClosed_quadraticNegOne_splits ((Polynomial.X : Polynomial R) ^ 2 + 1)
  have ⟨hCnn, hCchar, hCv, hCdom⟩ := nonneg_perron_root_spec (by decide : 1 ≤ 2) hC0
  have hC2 : C.charpoly.eval (2 : R) = 0 := by
    rw [eval_charpoly_fin_two]
    simp [C]
  have hC2C : (C.charpoly.map (algebraMap R (QuadraticAlgebra R (-1) 0))).eval
      (algebraMap R (QuadraticAlgebra R (-1) 0) 2) = 0 := by
    rw [Polynomial.eval_map_apply, hC2, map_zero]
  refine ⟨R, instF, instL, hSOR, hRC, hneA, hρA_eq, ?_, ?_, hres4, ?_, ?_, ?_, ?_,
    hstrictB, hdom_m1, hgap_m1, hsplits, hCnn, hCchar, hCv, hCdom _ hC2C⟩
  · rwa [hρA_eq] at hcharA
  · have h := hρposA (Or.inl le_rfl); rwa [hρA_eq] at h
  · rwa [hρA_eq] at hv_uniq
  · rwa [hρA_eq] at hderivA
  · rwa [hρA_eq] at hnsqA
  · rwa [hρA_eq] at hgeomA

/-! ### 5. Axiom audits for 100% of public declarations (`47 / 47`) -/

/-- info: 'Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron.IsDoublyStochasticMat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsDoublyStochasticMat

/-- info: 'Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron.isDoublyStochasticMat_permMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isDoublyStochasticMat_permMatrix

/-- info: 'Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron.isDoublyStochasticMat_transpose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isDoublyStochasticMat_transpose

/-- info: 'Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron.isDoublyStochasticMat_mul_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isDoublyStochasticMat_mul_mem

/-- info: 'Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron.isDoublyStochasticMat_convex_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isDoublyStochasticMat_convex_mem

/-- info: 'Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron.birkhoff_von_neumann_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms birkhoff_von_neumann_iff

/-- info: 'Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron.extremePoints_isDoublyStochasticMat_eq_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms extremePoints_isDoublyStochasticMat_eq_perm

/-- info: 'Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron.VecMajorizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VecMajorizes

/-- info: 'Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron.tTransformMat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tTransformMat

/-- info: 'Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron.IsTTransformChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsTTransformChain

/-- info: 'Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron.IsSchurConvexFn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsSchurConvexFn

/-- info: 'Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron.muirheadSymSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms muirheadSymSum

/-- info: 'Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron.vecMajorizes_iff_exists_doublyStochastic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vecMajorizes_iff_exists_doublyStochastic

/-- info: 'Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron.vecMajorizes_iff_isTTransformChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vecMajorizes_iff_isTTransformChain

/-- info: 'Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron.karamata_majorization_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms karamata_majorization_iff

/-- info: 'Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron.isSchurConvexFn_sum_of_convexOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isSchurConvexFn_sum_of_convexOn

/-- info: 'Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron.isSchurConvexFn_iff_symm_pinch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isSchurConvexFn_iff_symm_pinch

/-- info: 'Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron.muirhead_symmetric_ineq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms muirhead_symmetric_ineq_iff

/-- info: 'Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron.muirhead_symmetric_ineq_of_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms muirhead_symmetric_ineq_of_nonneg

/-- info: 'Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron.ordered_field_am_gm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ordered_field_am_gm

/-- info: 'Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron.ordered_field_am_gm_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ordered_field_am_gm_eq_iff

/-- info: 'Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron.instFactSqNeNegOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms instFactSqNeNegOne

/-- info: 'Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron.quadraticNegOne_norm_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quadraticNegOne_norm_nonneg

/-- info: 'Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron.quadraticNegOne_norm_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quadraticNegOne_norm_sum_le

/-- info: 'Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron.levy_desplanques_isUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms levy_desplanques_isUnit

/-- info: 'Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron.levy_desplanques_det_pos_of_diag_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms levy_desplanques_det_pos_of_diag_dom

/-- info: 'Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron.gershgorin_disc_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gershgorin_disc_real

/-- info: 'Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron.gershgorin_disc_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gershgorin_disc_quadratic

/-- info: 'Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron.sylvesterLeadingMinor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sylvesterLeadingMinor

/-- info: 'Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron.fiedler_ptak_mMatrix_inv_nonneg_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiedler_ptak_mMatrix_inv_nonneg_iff

/-- info: 'Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron.fiedler_ptak_mMatrix_sylvester_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiedler_ptak_mMatrix_sylvester_iff

/-- info: 'Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron.fiedler_ptak_mMatrix_principal_det_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiedler_ptak_mMatrix_principal_det_pos

/-- info: 'Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron.isRealClosed_quadraticNegOne_splits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isRealClosed_quadraticNegOne_splits

/-- info: 'Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron.exists_isRealClosed_algExt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_isRealClosed_algExt

/-- info: 'Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron.IsIrreducibleNonnegMat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsIrreducibleNonnegMat

/-- info: 'Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron.principalMinorRootFinset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms principalMinorRootFinset

/-- info: 'Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron.principalMinorRootFinset_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms principalMinorRootFinset_nonempty

/-- info: 'Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron.perronFrobeniusRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms perronFrobeniusRoot

/-- info: 'Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron.perron_frobenius_irreducible_root_and_resolvent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms perron_frobenius_irreducible_root_and_resolvent

/-- info: 'Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron.perron_frobenius_irreducible_eigenvector_existsUnique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms perron_frobenius_irreducible_eigenvector_existsUnique

/-- info: 'Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron.perron_frobenius_irreducible_nonneg_eigenvalue_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms perron_frobenius_irreducible_nonneg_eigenvalue_eq

/-- info: 'Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron.perron_frobenius_irreducible_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms perron_frobenius_irreducible_simple

/-- info: 'Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron.perron_frobenius_collatz_wielandt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms perron_frobenius_collatz_wielandt

/-- info: 'Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron.perron_frobenius_spectral_dominance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms perron_frobenius_spectral_dominance

/-- info: 'Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron.perron_frobenius_pos_spectral_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms perron_frobenius_pos_spectral_gap

/-- info: 'Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron.perron_frobenius_strict_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms perron_frobenius_strict_mono

/-- info: 'Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron.nonneg_perron_root_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonneg_perron_root_spec

end Cslib.LinearAlgebra.BirkhoffMajorizationAndPerron.Tests
