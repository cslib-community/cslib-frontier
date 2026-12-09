/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Foundations.AlgebraicGeometry.AlgebraicSard

/-! # Tests for the algebraic Sard theorem for polynomial maps -/

namespace CslibFrontierTests.Foundations.AlgebraicGeometry.AlgebraicSard

open MvPolynomial

-- Characteristic-zero algebraic Sard over ℚ for the fold map (x, y) ↦ (x, y ^ 2):
-- the annihilating polynomial vanishes on every critical value (t, 0).
example : ∃ H : MvPolynomial (Fin 2) ℚ, H ≠ 0 ∧ ∀ t : ℚ, eval ![t, 0] H = 0 := by
  let f : Fin 2 → MvPolynomial (Fin 2) ℚ := ![X 0, X 1 ^ 2]
  obtain ⟨H, hHne, hH⟩ := exists_nonzero_poly_vanishing_on_jacobianCriticalValues f
  refine ⟨H, hHne, fun t => ?_⟩
  have hcrit : ¬ Function.Surjective ((jacobianMatrix f).map (eval ![t, 0])).mulVec :=
    fun hsurj => by
      obtain ⟨v, hv⟩ := hsurj ![0, 1]
      have h1 := congrFun hv 1
      simp [jacobianMatrix, f, Matrix.mulVec, dotProduct, pderiv_X] at h1
  have hval : (fun j : Fin 2 => eval ![t, 0] (f j)) = ![t, 0] := by
    ext j; fin_cases j <;> simp [f]
  simpa only [hval] using hH ![t, 0] hcrit

-- Classical Sard empty-interior consequence over ℝ.
example (f : Fin 2 → MvPolynomial (Fin 3) ℝ) : interior (criticalValues f) = ∅ :=
  interior_criticalValues_eq_empty f

-- Arbitrarily small regular shift of X₀² inside (-1, 1) avoids the critical value 0.
example : ∃ δ : Fin 1 → ℝ, (∀ i, (-1 : ℝ) < δ i ∧ δ i < 1) ∧ δ 0 ≠ 0 ∧
    IsRegularFamily fun i : Fin 1 => (![X 0 ^ 2] : Fin 1 → MvPolynomial (Fin 1) ℝ) i - C (δ i) := by
  obtain ⟨δ, hbox, hreg⟩ := exists_regular_shift (![X 0 ^ 2] : Fin 1 → MvPolynomial (Fin 1) ℝ)
    (fun _ => -1) (fun _ => 1) fun _ => by norm_num
  refine ⟨δ, hbox, fun h0 => ?_, hreg⟩
  obtain ⟨v, hv⟩ := hreg Finset.univ 0 (fun i _ => by fin_cases i; simp [h0]) (fun _ => 1)
  have h1 := congrFun hv ⟨0, Finset.mem_univ 0⟩
  rw [fderiv_tuple_apply (f := fun j : (Finset.univ : Finset (Fin 1)) =>
    (![X 0 ^ 2] : Fin 1 → MvPolynomial (Fin 1) ℝ) j.val - C (δ j.val))] at h1
  simp at h1

/--
info: 'MvPolynomial.exists_nonzero_poly_vanishing_on_jacobianCriticalValues' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_nonzero_poly_vanishing_on_jacobianCriticalValues

/--
info: 'MvPolynomial.exists_nonzero_poly_vanishing_on_criticalValues' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_nonzero_poly_vanishing_on_criticalValues

/--
info: 'MvPolynomial.interior_criticalValues_eq_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms interior_criticalValues_eq_empty

/--
info: 'MvPolynomial.exists_regular_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_regular_shift

end CslibFrontierTests.Foundations.AlgebraicGeometry.AlgebraicSard
