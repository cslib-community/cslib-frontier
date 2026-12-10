/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Arithmetic.BorderROABP
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum

/-!
# Strict-`module` tests for `BorderROABP`

Covers `@[expose]` boundary unfolding of `IsBorderROABPInOrder`, `IsBorderROABP`,
`IsAnyOrderBorderROABP`, `borderROABPVarCount`, `borderROABPHardPoly`; genuine `X⁻¹`-pole,
degree-`4 > δ = 1` border `ROABP` debordering witnesses over `ZMod 2` and `ℚ`; hitting-set tests;
and concrete `2 ^ (n / 2)` lower-bound checks over `ZMod 2` and `ℚ`.
-/

set_option linter.privateModule false

open scoped LaurentSeries Polynomial

open MvPolynomial Cslib.Circuits.Arithmetic

namespace CslibFrontierTests.Computability.Circuit.Arithmetic.BorderROABP

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ### 1. Genuine `X⁻¹`-pole, degree-`4` border `ROABP` approximating `1 + X_0 * X_1` -/

private noncomputable def poleHighDegMatrices (K : Type*) [Field K] :
    Fin 2 → Matrix (Fin 2) (Fin 2) K⸨X⸩[X]
  | 0 => Matrix.of
      ![![1, Polynomial.C (HahnSeries.single (-1 : ℤ) (1 : K)) * Polynomial.X], ![0, 0]]
  | 1 => Matrix.of ![![1, 0],
      ![Polynomial.C (HahnSeries.single (1 : ℤ) (1 : K)) * Polynomial.X +
        Polynomial.C (HahnSeries.single (2 : ℤ) (1 : K)) * Polynomial.X ^ 4, 0]]

private theorem isBorderROABPInOrder_poleHighDeg (K : Type*) [Field K] :
    IsBorderROABPInOrder (K := K) 2 [0, 1] (1 + X 0 * X 1 : MvPolynomial (Fin 2) K) := by
  refine ⟨by decide, poleHighDegMatrices K, 0, 0, ?_⟩
  have hprod : roabpProd (poleHighDegMatrices K) [0, 1] 0 0 =
      1 + X 0 * X 1 + HahnSeries.single (1 : ℤ) (1 : K) • (X 0 * X 1 ^ 4) := by
    simp only [roabpProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, poleHighDegMatrices,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_one, map_add, map_mul,
      map_pow, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq]
    have h1 : HahnSeries.single (-1 : ℤ) (1 : K) * HahnSeries.single (1 : ℤ) (1 : K) = 1 := by
      rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one, HahnSeries.single_zero_one]
    have h2 : HahnSeries.single (-1 : ℤ) (1 : K) * HahnSeries.single (2 : ℤ) (1 : K) =
        HahnSeries.single (1 : ℤ) (1 : K) := by
      rw [HahnSeries.single_mul_single, mul_one]
      norm_num
    calc (1 + (C (HahnSeries.single (-1 : ℤ) (1 : K)) * X 0) *
          (C (HahnSeries.single (1 : ℤ) (1 : K)) * X 1 +
            C (HahnSeries.single (2 : ℤ) (1 : K)) * X 1 ^ 4) : MvPolynomial (Fin 2) K⸨X⸩)
        = 1 + (C (HahnSeries.single (-1 : ℤ) 1 * HahnSeries.single 1 1) * (X 0 * X 1) +
            C (HahnSeries.single (-1 : ℤ) 1 * HahnSeries.single 2 1) * (X 0 * X 1 ^ 4)) := by
          simp only [map_mul]
          ring
      _ = 1 + X 0 * X 1 + HahnSeries.single (1 : ℤ) (1 : K) • (X 0 * X 1 ^ 4) := by
          rw [h1, h2, map_one, one_mul, smul_eq_C_mul, add_assoc]
  intro d i hi
  rw [hprod, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_smul_apply,
      smul_eq_mul,
    HahnSeries.coeff_add,
    show ((HahnSeries.single (1 : ℤ) (1 : K) *
        (X 0 * X 1 ^ 4 : MvPolynomial (Fin 2) K⸨X⸩).coeff d).coeff i) = 0 by
      have hsupp : (X 0 * X 1 ^ 4 : MvPolynomial (Fin 2) K⸨X⸩).coeff d =
          if Finsupp.single 0 1 + 4 • Finsupp.single 1 1 = d then 1 else 0 := by
        rw [X, X, monomial_pow, monomial_mul_monomial, one_pow, one_mul, coeff_monomial]
      rw [hsupp]
      split_ifs
      · simp only [mul_one, HahnSeries.coeff_single, ite_eq_right_iff]
        intro h; omega
      · simp,
    add_zero]
  have heq : (1 + X 0 * X 1 : MvPolynomial (Fin 2) K⸨X⸩) =
      MvPolynomial.map (HahnSeries.C : K →+* K⸨X⸩) (1 + X 0 * X 1) := by
    simp [map_add, map_mul]
  rw [heq]
  exact approximates_map_C _ d i hi

private theorem concrete_debordering_and_hittingSet :
    (∃ (M₀ : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 2)[X]) (s₀ t₀ : Fin 2),
      (∀ i s t, (M₀ i s t).natDegree ≤ 1) ∧
      (1 + X 0 * X 1 : MvPolynomial (Fin 2) (ZMod 2)) = roabpProd M₀ [0, 1] s₀ t₀) ∧
    (IsROABP 2 1 (1 + X 0 * X 1 : MvPolynomial (Fin 2) ℚ)) ∧
    (∃ x ∈ roabpHittingSet ℚ 2 2 1, eval x (1 + X 0 * X 1 : MvPolynomial (Fin 2) ℚ) ≠ 0) ∧
    (∃ x ∈ anyOrderHittingSet ℚ 2 2, eval x (1 + X 0 * X 1 : MvPolynomial (Fin 2) ℚ) ≠ 0) := by
  have hdeg2 : ∀ i : Fin 2, (1 + X 0 * X 1 : MvPolynomial (Fin 2) (ZMod 2)).degreeOf i ≤ 1 :=
    fun i => by fin_cases i <;>
      refine (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le (by simp) ?_) <;>
      refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_ <;>
      simp [MvPolynomial.degreeOf_X]
  have hdegQ : ∀ i : Fin 2, (1 + X 0 * X 1 : MvPolynomial (Fin 2) ℚ).degreeOf i ≤ 1 :=
    fun i => by fin_cases i <;>
      refine (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le (by simp) ?_) <;>
      refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_ <;>
      simp [MvPolynomial.degreeOf_X]
  have hneQ : (1 + X 0 * X 1 : MvPolynomial (Fin 2) ℚ) ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : ℚ))) h0
    simp at this
  have hanyQ : IsAnyOrderBorderROABP 2 (1 + X 0 * X 1 : MvPolynomial (Fin 2) ℚ) := by
    rw [isAnyOrderBorderROABP_iff_isAnyOrderROABP]
    intro l hl hfull
    let Mex : Fin 2 → Matrix (Fin 2) (Fin 2) ℚ[X]
      | 0 => Matrix.of ![![1, Polynomial.X], ![0, 0]]
      | 1 => Matrix.of ![![1, 0], ![Polynomial.X, 0]]
    have h01 : (1 + X 0 * X 1 : MvPolynomial (Fin 2) ℚ) = roabpProd Mex [0, 1] 0 0 := by
      simp [roabpProd, Mex, Matrix.mul_apply, Fin.sum_univ_two]
    have h10 : (1 + X 0 * X 1 : MvPolynomial (Fin 2) ℚ) =
        roabpProd (fun i => Mex (1 - i)) [1, 0] 0 0 := by
      simp [roabpProd, Mex, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l'⟩⟩⟩
    · exact absurd (hfull 0) (by simp)
    · have ha0 := hfull 0
      have ha1 := hfull 1
      fin_cases a <;> simp at ha0 ha1
    · fin_cases a <;> fin_cases b
      · simp at hl
      · exact ⟨Mex, 0, 0, h01⟩
      · exact ⟨fun i => Mex (1 - i), 0, 0, h10⟩
      · simp at hl
    · fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at hl
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨M₀, s₀, t₀, hM₀, hfeq⟩ :=
      exists_exact_roabp_of_isBorderROABPInOrder hdeg2 (isBorderROABPInOrder_poleHighDeg (ZMod 2))
    exact ⟨M₀, s₀, t₀, hM₀, hfeq⟩
  · exact (isBorderROABP_iff_isROABP hdegQ).1 ⟨[0, 1], isBorderROABPInOrder_poleHighDeg ℚ⟩
  · exact isHittingSet_roabpHittingSet_border ℚ 2 2 1 _
      ⟨hdegQ, ⟨[0, 1], isBorderROABPInOrder_poleHighDeg ℚ⟩⟩ hneQ
  · exact isHittingSet_anyOrderHittingSet_border_roabp ℚ 2 2 _ ⟨hdegQ, hanyQ⟩ hneQ

/-! ### 2. Characteristic-free `2 ^ (n / 2)` lower bounds over `ZMod 2` and `ℚ` -/

example (w : ℕ) (h : IsBorderROABP w (borderROABPHardPoly (ZMod 2) 4)) : 4 ≤ w := by
  simpa using two_pow_half_le_width_of_isBorderROABP h

example (w : ℕ) (h : IsBorderROABP w (borderROABPHardPoly ℚ 4)) : 4 ≤ w := by
  simpa using two_pow_half_le_width_of_isBorderROABP h

example (w : ℕ) (h : IsBorderROABP w (borderROABPHardPoly ℚ 1)) : 1 ≤ w := by
  simpa using two_pow_half_le_width_of_isBorderROABP h

end CslibFrontierTests.Computability.Circuit.Arithmetic.BorderROABP
