/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Probability.Fooling.ModCompositePolyPRG.FourierGrowth

/-!
# Tests for Fourier growth bounds for low-degree modular polynomials

Concrete witnesses on composite moduli (`m = 6 = 2 * 3` and `m = 15 = 3 * 5`) exercising
`modLowDegree`, `iterDeriv` carry behavior, `exists_poly_eval_eq_of_le_minFac`,
`sum_stdAddChar_truncMod`, `levelOneNorm_modLowDegree_le`, and `levelOneNorm_bool_lowDegree_le`.
-/

namespace CslibFrontierTests.Probability.Fooling.ModCompositePolyPRG.FourierGrowth

open Cslib.Probability.ModCompositePolyPRG Cslib.BitString Finset
open scoped BigOperators

/-- Concrete degree-2 polynomial over `ZMod 6` (`m = 2 * 3`, composite):
`P(x) = lift(x₀) * lift(x₁) + 2 * lift(x₀) + 1`. Verifies non-constant evaluation, non-constant
2nd iterated `ZMod 2`-derivative (illustrating mod-2 carries in `ZMod 6` that differ by a multiple
of `p = 2`), and the `levelOneNorm_modLowDegree_le` Fourier growth bound at level `k = 1`. -/
example :
    let P : (Fin 2 → ZMod 2) → ZMod 6 :=
      fun x => liftMod 2 6 (x 0) * liftMod 2 6 (x 1) + 2 * liftMod 2 6 (x 0) + 1
    let y : Fin 2 → Fin 2 → ZMod 2 := ![![1, 0], ![0, 1]]
    P ∈ modLowDegree 2 6 (Fin 2) 2 ∧
      P ![0, 0] = 1 ∧ P ![1, 0] = 3 ∧ P ![1, 1] = 4 ∧
      iterDeriv y P ![0, 0] = 1 ∧ iterDeriv y P ![1, 0] = 5 ∧
      levelOneNorm 2 (fun x => ZMod.stdAddChar (P x)) 1 ≤ ((2 : ℝ) ^ (2 * 6 ^ 2 * 2)) ^ 1 := by
  intro P y
  have : Fact (1 < 6) := ⟨by decide⟩
  have hP : P ∈ modLowDegree 2 6 (Fin 2) 2 := by
    rw [mem_modLowDegree_iff]
    refine ⟨MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.C 2 * MvPolynomial.X 0 +
      MvPolynomial.C 1, ?_, fun x => by simp [P]⟩
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by
        rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X])
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by
        rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
        omega)
  have h00 : P ![0, 0] = 1 := by decide
  have h10 : P ![1, 0] = 3 := by decide
  have h11 : P ![1, 1] = 4 := by decide
  have hd0 : iterDeriv y P ![0, 0] = 1 := by
    rw [iterDeriv_succ, iterDeriv_succ, iterDeriv_zero]
    decide
  have hd1 : iterDeriv y P ![1, 0] = 5 := by
    rw [iterDeriv_succ, iterDeriv_succ, iterDeriv_zero]
    decide
  exact ⟨hP, h00, h10, h11, hd0, hd1,
    (levelOneNorm_modLowDegree_le 6 (by decide)).2 2 le_rfl (by decide) 2 (Fin 2) P hP 1⟩

/-- Concrete odd-composite modulus `m = 15 = 3 * 5` (`m.minFac = 3`) witnesses:
1. Short-interval interpolation (`p = 3 ≤ Nat.minFac 15`) represents `a ↦ a² + 1` in `ZMod 15`
   by a univariate polynomial of degree `≤ 2`.
2. Truncated character sum `∑ u : ZMod 3, e₂(1 * truncMod 3 2 u) = 1 = 3 - 2`.
3. Boolean-cube degree-2 polynomial `x ↦ bitVal (x₀) * bitVal (x₁)` mod `15` satisfies
   `levelOneNorm_bool_lowDegree_le` at level `k = 1`. -/
example :
    (∃ Q : Polynomial (ZMod 15), Q.natDegree ≤ 2 ∧
        ∀ a : ZMod 3, Q.eval (a.val : ZMod 15) = ((a.val ^ 2 + 1 : ℕ) : ZMod 15)) ∧
      (∑ u : ZMod 3, ZMod.stdAddChar ((1 : ZMod 2) * truncMod 3 2 u) = (1 : ℂ)) ∧
      (∑ S : Finset (Fin 2) with #S = 1,
        ‖((2 : ℂ) ^ Fintype.card (Fin 2))⁻¹ *
          ∑ x : Fin 2 → Bool,
            ZMod.stdAddChar (bitVal (ZMod 15) (x 0) * bitVal (ZMod 15) (x 1)) * chi ℂ S x‖ ≤
        ((2 : ℝ) ^ (2 * 15 ^ 2 * 2)) ^ 1) := by
  have h15 : 3 ≤ Nat.minFac 15 := by
    have hp := Nat.minFac_prime (by decide : 15 ≠ 1)
    have hd := Nat.minFac_dvd 15
    have hne : Nat.minFac 15 ≠ 2 := fun h => by
      have : 2 ∣ 15 := h ▸ hd
      omega
    have := hp.two_le
    omega
  have hinterp := exists_poly_eval_eq_of_le_minFac (m := 15) (p := 3) h15
    (fun a : ZMod 3 => ((a.val ^ 2 + 1 : ℕ) : ZMod 15))
  have htrunc : ∑ u : ZMod 3, ZMod.stdAddChar ((1 : ZMod 2) * truncMod 3 2 u) = (1 : ℂ) := by
    simpa using sum_stdAddChar_truncMod (p := 3) (r := 2) (by decide) (by decide : (1 : ZMod 2) ≠ 0)
  have hP : (fun x : Fin 2 → Bool => bitVal (ZMod 15) (x 0) * bitVal (ZMod 15) (x 1)) ∈
      lowDegree (ZMod 15) (Fin 2) 2 := by
    have hm : monomial (ZMod 15) ({0, 1} : Finset (Fin 2)) ∈ lowDegree (ZMod 15) (Fin 2) 2 :=
      Submodule.subset_span ⟨{0, 1}, by decide, rfl⟩
    convert hm using 1
    funext x
    simp [monomial]
  exact ⟨hinterp, htrunc, levelOneNorm_bool_lowDegree_le (m := 15) (by decide) hP 1⟩

end CslibFrontierTests.Probability.Fooling.ModCompositePolyPRG.FourierGrowth
