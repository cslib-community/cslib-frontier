/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Probability.MatrixBernstein

/-!
# Tests for Matrix Bernstein Inequalities

Concrete finite-support Hermitian matrix witnesses instantiating `matrix_bernstein_tail`,
`matrix_bernstein_abs_tail`, and `tropp_master_mgf` on `1 × 1` Rademacher sums and `2 × 2`
zero-variance boundary cases.
-/

namespace CslibFrontierTests.Probability.MatrixBernstein

open Cslib.Probability PMF
open scoped ComplexOrder

/-- Two independent `1 × 1` Rademacher Hermitian matrices (`±I₁`) under uniform `PMF Bool`:
zero mean, spectral norm bound `L = 1`, variance parameter `v = 2`, giving concrete tail bounds
`≤ exp (-3/14)` (one-sided) and `≤ 2 * exp (-3/14)` (two-sided) at `t = 1`. -/
example :
    let p : ∀ _ : Fin 2, PMF Bool := fun _ => PMF.uniformOfFintype Bool
    let X : ∀ _ : Fin 2, Bool → Matrix (Fin 1) (Fin 1) ℂ :=
      fun _ b => if b then 1 else -1
    have hX : ∀ k b, (X k b).IsHermitian := fun _ b => by
      cases b <;> simp [X, Matrix.IsHermitian]
    ((pi p).toOuterMeasure { ω | ∃ i : Fin 1,
      (1 : ℝ) ≤ (isHermitian_finset_sum Finset.univ (fun k => X k (ω k))
        (fun k _ => hX k (ω k))).eigenvalues i }).toReal ≤ Real.exp (-3 / 14) ∧
    ((pi p).toOuterMeasure { ω | ∃ i : Fin 1,
      (1 : ℝ) ≤ |(isHermitian_finset_sum Finset.univ (fun k => X k (ω k))
        (fun k _ => hX k (ω k))).eigenvalues i| }).toReal ≤ 2 * Real.exp (-3 / 14) := by
  intro p X hX
  have hmean : ∀ k : Fin 2, ∑ b : Bool, (p k b).toReal • X k b = 0 := fun k => by
    have hpb (b : Bool) : (p k b).toReal = 1 / 2 := by simp [p, PMF.uniformOfFintype_apply]
    simp [X, hpb]
  have hbound : ∀ (k : Fin 2) (b : Bool) (i : Fin 1), |(hX k b).eigenvalues i| ≤ 1 := by
    intro k b i
    have heig := (hX k b).eigenvalues_eq i
    have hnorm : ‖(hX k b).eigenvectorBasis i‖ = 1 :=
      (hX k b).eigenvectorBasis.orthonormal.1 i
    have hdot : (star ((hX k b).eigenvectorBasis i).ofLp ⬝ᵥ
        ((hX k b).eigenvectorBasis i).ofLp) = (1 : ℂ) := by
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
        hnorm]
      norm_num
    cases b
    · have hval : (hX k false).eigenvalues i = -1 := by
        simpa [X, Matrix.neg_mulVec, Matrix.one_mulVec, hdot] using heig
      rw [hval]
      norm_num
    · have hval : (hX k true).eigenvalues i = 1 := by
        simpa [X, Matrix.one_mulVec, hdot] using heig
      rw [hval]
      norm_num
  have hvar : ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) -
      ∑ k : Fin 2, ∑ b : Bool, (p k b).toReal • (X k b * X k b)).PosSemidef := by
    have hpb (k : Fin 2) (b : Bool) : (p k b).toReal = 1 / 2 := by
      simp [p, PMF.uniformOfFintype_apply]
    have hsq (k : Fin 2) (b : Bool) : X k b * X k b = 1 := by cases b <;> simp [X]
    have hzero : (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) -
        ∑ k : Fin 2, ∑ b : Bool, (p k b).toReal • (X k b * X k b) = 0 := by
      simp only [hpb, hsq, Fin.sum_univ_two, Fintype.sum_bool]
      ext i j
      fin_cases i
      fin_cases j
      simp
      ring
    rw [hzero]
    exact Matrix.PosSemidef.zero
  have h1 := matrix_bernstein_tail p X hX hmean (L := 1) (v := 2) (t := 1)
    (by norm_num) (by norm_num) (by norm_num) hbound hvar
  have h2 := matrix_bernstein_abs_tail p X hX hmean (L := 1) (v := 2) (t := 1)
    (by norm_num) (by norm_num) (by norm_num) hbound hvar
  have hexp : -((1 : ℝ) ^ 2 / 2) / (2 + 1 * 1 / 3) = -3 / 14 := by norm_num
  rw [hexp] at h1 h2
  simp only [Fintype.card_fin, Nat.cast_one, one_mul, mul_one] at h1 h2
  exact ⟨h1, h2⟩

/-- Zero-variance `2 × 2` boundary witness for `matrix_bernstein_tail` and `tropp_master_mgf`:
when `X = 0`, the tail at `t = 1` with `L = 1, v = 0` is bounded by `2 * exp (-3 / 2)` and the
trace MGF inequality is tight at `2 ≤ 2`. -/
example :
    let p : ∀ _ : Fin 1, PMF Unit := fun _ => PMF.pure ()
    let X : ∀ _ : Fin 1, Unit → Matrix (Fin 2) (Fin 2) ℂ := fun _ _ => 0
    have hX : ∀ k a, (X k a).IsHermitian := fun _ _ => Matrix.isHermitian_zero
    ((pi p).toOuterMeasure { ω | ∃ i : Fin 2,
      (1 : ℝ) ≤ (isHermitian_finset_sum Finset.univ (fun k => X k (ω k))
        (fun k _ => hX k (ω k))).eigenvalues i }).toReal ≤ 2 * Real.exp (-3 / 2) ∧
    ∑ ω : ∀ _ : Fin 1, Unit, (pi p ω).toReal * (matExp (∑ k, X k (ω k))).trace.re ≤
      (matExp (∑ k, matLog (∑ a, (p k a).toReal • matExp (X k a)))).trace.re := by
  intro p X hX
  have htail := matrix_bernstein_tail p X hX (fun _ => by simp [X]) (L := 1) (v := 0) (t := 1)
    (by norm_num) le_rfl (by norm_num)
    (fun k a i => by
      have heig : (hX k a).eigenvalues i = 0 := by
        simpa [X] using (hX k a).eigenvalues_eq i
      rw [heig]
      norm_num)
    (by simp [X, Matrix.PosSemidef.zero])
  have hexp : -((1 : ℝ) ^ 2 / 2) / (0 + 1 * 1 / 3) = -3 / 2 := by norm_num
  rw [hexp] at htail
  simp only [Fintype.card_fin, Nat.cast_ofNat] at htail
  exact ⟨htail, tropp_master_mgf p X hX⟩

end CslibFrontierTests.Probability.MatrixBernstein
