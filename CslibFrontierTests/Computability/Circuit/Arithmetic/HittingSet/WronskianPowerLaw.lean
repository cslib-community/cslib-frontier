/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.WronskianPowerLaw
public import Mathlib.Algebra.Field.ZMod

/-!
# Tests for degree-bounded polynomial Wronskians and Newman–Slater impossibility

Client-test module for
`CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.WronskianPowerLaw` exercising:
1. `wronskian_ne_zero_of_natDegree_le` over characteristic `0` (`ℚ`, `![1, X, X ^ 2]`) and positive
   characteristic (`ZMod 5`, `![1, X, X ^ 3]` with `N = 3 < 5`), plus the sharp boundary contrast
   over `ZMod 2` where `![1, X ^ 2]` is linearly independent yet its Wronskian vanishes
   (`N = p = 2`).
2. `pow_sub_dvd_iterate_derivative_pow` over `ℕ`, `ℚ`, and `ZMod 5`.
3. `powerOmit`, `wronskian_powerOmit_dvd_wronskian_powerOmit`, `prod_pow_dvd_wronskian_powerOmit`,
   and `natDegree_wronskian_powerOmit_add_le` on the concrete Pythagorean polynomial square identity
   `(X ^ 2 - 1) ^ 2 + (2 * X) ^ 2 - (X ^ 2 + 1) ^ 2 = 0` over both `ℚ` and the non-field
   commutative ring `ℤ` (`m = 2, d = 2`).
4. `newmanSlaterWronskian_impossible` at `m = 2, d = 3` (polynomial Fermat cubic impossibility) over
   both `ℚ` and `ZMod 7` (`d * D = 6 < 7`), and at the boundary `m = 1, d = 1` over `ℚ`.
-/

public section

namespace CslibFrontierTests.WronskianPowerLaw

open Cslib.Circuits.Arithmetic Cslib.ForMathlib.Derivation Finset
open scoped Polynomial

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Over `ℚ`, `![1, X, X ^ 2]` is linearly independent of degree `≤ 2`, hence has nonzero
Wronskian. -/
theorem witness_wronskian_ne_zero_rat :
    wronskian (Polynomial.derivative' (R := ℚ)) (![1, Polynomial.X, Polynomial.X ^ 2] :
      Fin 3 → ℚ[X]) ≠ 0 := by
  have hli : LinearIndependent ℚ (![1, Polynomial.X, Polynomial.X ^ 2] : Fin 3 → ℚ[X]) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrArg (fun p : ℚ[X] => p.coeff 0) hg
    have h1 := congrArg (fun p : ℚ[X] => p.coeff 1) hg
    have h2 := congrArg (fun p : ℚ[X] => p.coeff 2) hg
    simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Polynomial.coeff_add, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_zero,
      OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff, ↓reduceIte, mul_one, mul_zero,
      add_zero, zero_add] at h0 h1 h2
    fin_cases i <;> assumption
  refine wronskian_ne_zero_of_natDegree_le (N := 2) _ hli (fun j => ?_) (Or.inl ringChar.eq_zero)
  fin_cases j <;> simp

/-- Over `ZMod 5`, `![1, X, X ^ 3]` has degree `≤ 3 < 5`, hence has nonzero Wronskian. -/
theorem witness_wronskian_ne_zero_zmod5 :
    wronskian (Polynomial.derivative' (R := ZMod 5)) (![1, Polynomial.X, Polynomial.X ^ 3] :
      Fin 3 → (ZMod 5)[X]) ≠ 0 := by
  have hli : LinearIndependent (ZMod 5)
      (![1, Polynomial.X, Polynomial.X ^ 3] : Fin 3 → (ZMod 5)[X]) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrArg (fun p : (ZMod 5)[X] => p.coeff 0) hg
    have h1 := congrArg (fun p : (ZMod 5)[X] => p.coeff 1) hg
    have h3 := congrArg (fun p : (ZMod 5)[X] => p.coeff 3) hg
    simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Polynomial.coeff_add, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_zero,
      OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff, ↓reduceIte, mul_one, mul_zero,
      add_zero, zero_add] at h0 h1 h3
    fin_cases i <;> assumption
  have hchar : 3 < ringChar (ZMod 5) := by
    rw [ZMod.ringChar_zmod_n]
    decide
  refine wronskian_ne_zero_of_natDegree_le (N := 3) _ hli (fun j => ?_) (Or.inr hchar)
  fin_cases j <;> simp

/-- Sharpness boundary over `ZMod 2`: `![1, X ^ 2]` is linearly independent, yet its Wronskian
vanishes because `N = 2 = ringChar (ZMod 2)`. -/
theorem witness_wronskian_zero_boundary_zmod2 :
    LinearIndependent (ZMod 2) (![1, Polynomial.X ^ 2] : Fin 2 → (ZMod 2)[X]) ∧
    wronskian (Polynomial.derivative' (R := ZMod 2)) (![1, Polynomial.X ^ 2] :
      Fin 2 → (ZMod 2)[X]) = 0 := by
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrArg (fun p : (ZMod 2)[X] => p.coeff 0) hg
    have h2 := congrArg (fun p : (ZMod 2)[X] => p.coeff 2) hg
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Polynomial.coeff_add, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X_pow, Polynomial.coeff_zero, OfNat.zero_ne_ofNat, OfNat.ofNat_ne_zero,
      ↓reduceIte, mul_one, mul_zero, add_zero, zero_add] at h0 h2
    fin_cases i <;> assumption
  · have h2 : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
    simp [wronskian, Derivation.wronskianMatrix, Matrix.det_fin_two, h2]

/-- Concrete power-derivative divisibility over `ℕ` (comm semiring), `ℚ`, and `ZMod 5`. -/
theorem witness_pow_sub_dvd_iterate_derivative_pow :
    ((Polynomial.X + 1 : ℕ[X]) ^ 3 ∣ Polynomial.derivative^[2] ((Polynomial.X + 1 : ℕ[X]) ^ 5)) ∧
    ((Polynomial.X + 1 : ℚ[X]) ^ 3 ∣ Polynomial.derivative^[2] ((Polynomial.X + 1 : ℚ[X]) ^ 5)) ∧
    ((Polynomial.X + 1 : (ZMod 5)[X]) ^ 3 ∣
      Polynomial.derivative^[2] ((Polynomial.X + 1 : (ZMod 5)[X]) ^ 5)) :=
  ⟨pow_sub_dvd_iterate_derivative_pow (Polynomial.X + 1 : ℕ[X]) 2 5,
    pow_sub_dvd_iterate_derivative_pow (Polynomial.X + 1 : ℚ[X]) 2 5,
    pow_sub_dvd_iterate_derivative_pow (Polynomial.X + 1 : (ZMod 5)[X]) 2 5⟩

/-- Concrete Pythagorean polynomial square identity `(X^2 - 1)^2 + (2 X)^2 - (X^2 + 1)^2 = 0`
(`m = 2, d = 2`) over `ℚ`, exercising `wronskian_powerOmit_dvd_wronskian_powerOmit`,
`prod_pow_dvd_wronskian_powerOmit`, and `natDegree_wronskian_powerOmit_add_le`. -/
theorem witness_pythagorean_wronskian_bounds :
    let c : Fin 3 → ℚ := ![1, 1, -1]
    let u : Fin 3 → ℚ[X] := ![Polynomial.X ^ 2 - 1, 2 * Polynomial.X, Polynomial.X ^ 2 + 1]
    let W (a : Fin 3) : ℚ[X] := wronskian (Polynomial.derivative' (R := ℚ)) (powerOmit 2 c u a)
    (W 0 ∣ W 2) ∧
    ((∏ i : Fin 2, u ((2 : Fin 3).succAbove i)) ^ 1 ∣ W 2) ∧
    ((W 2).natDegree + 1 ≤ 2 * ∑ j : Fin 2, (u ((2 : Fin 3).succAbove j)).natDegree) := by
  let c : Fin 3 → ℚ := ![1, 1, -1]
  let u : Fin 3 → ℚ[X] := ![Polynomial.X ^ 2 - 1, 2 * Polynomial.X, Polynomial.X ^ 2 + 1]
  have hsum : ∑ j : Fin 3, Polynomial.C (c j) * (u j) ^ 2 = 0 := by
    simp only [Fin.sum_univ_three, c, u, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, map_one, map_neg, one_mul]
    ring
  have hli2 : LinearIndependent ℚ (powerOmit 2 c u 2) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrArg (Polynomial.eval 0) hg
    have h1 := congrArg (Polynomial.eval 1) hg
    have hs0 : (2 : Fin 3).succAbove 0 = 0 := by decide
    have hs1 : (2 : Fin 3).succAbove 1 = 1 := by decide
    simp only [Fin.sum_univ_two, Fin.isValue, powerOmit, hs0, hs1, c, u, Matrix.cons_val_zero,
      Matrix.cons_val_one, Polynomial.smul_eq_C_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_zero] at h0 h1
    norm_num at h0 h1
    fin_cases i <;> assumption
  have hW2ne : wronskian (Polynomial.derivative' (R := ℚ)) (powerOmit 2 c u 2) ≠ 0 := by
    refine wronskian_ne_zero_of_natDegree_le (N := 4) _ hli2 (fun j => ?_)
      (Or.inl ringChar.eq_zero)
    have hs0 : (2 : Fin 3).succAbove 0 = 0 := by decide
    have hs1 : (2 : Fin 3).succAbove 1 = 1 := by decide
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, powerOmit, hs0, c, u, Matrix.cons_val_zero, map_one,
        one_mul]
      refine Polynomial.natDegree_pow_le.trans ?_
      have hdeg : (Polynomial.X ^ 2 - 1 : ℚ[X]).natDegree ≤ 2 :=
        (Polynomial.natDegree_sub_le _ _).trans (by simp)
      omega
    · simp only [Fin.mk_one, Fin.isValue, powerOmit, hs1, c, u, Matrix.cons_val_one,
        Matrix.cons_val_zero, map_one, one_mul]
      refine Polynomial.natDegree_pow_le.trans ?_
      have hdeg : (2 * Polynomial.X : ℚ[X]).natDegree ≤ 1 :=
        Polynomial.natDegree_mul_le.trans (by simp)
      omega
  refine ⟨wronskian_powerOmit_dvd_wronskian_powerOmit hsum 2 0,
    prod_pow_dvd_wronskian_powerOmit c u 2,
    natDegree_wronskian_powerOmit_add_le 2 hW2ne⟩

/-- The same Pythagorean polynomial square identity over the non-field commutative ring `ℤ`,
exercising `[CommRing F]` generality of `wronskian_powerOmit_dvd_wronskian_powerOmit`,
`prod_pow_dvd_wronskian_powerOmit`, and `natDegree_wronskian_powerOmit_add_le`. -/
theorem witness_pythagorean_wronskian_bounds_int :
    let c : Fin 3 → ℤ := ![1, 1, -1]
    let u : Fin 3 → ℤ[X] := ![Polynomial.X ^ 2 - 1, 2 * Polynomial.X, Polynomial.X ^ 2 + 1]
    let W (a : Fin 3) : ℤ[X] := wronskian (Polynomial.derivative' (R := ℤ)) (powerOmit 2 c u a)
    (W 0 ∣ W 2) ∧
    ((∏ i : Fin 2, u ((2 : Fin 3).succAbove i)) ^ 1 ∣ W 2) ∧
    ((W 2).natDegree + 1 ≤ 2 * ∑ j : Fin 2, (u ((2 : Fin 3).succAbove j)).natDegree) := by
  let c : Fin 3 → ℤ := ![1, 1, -1]
  let u : Fin 3 → ℤ[X] := ![Polynomial.X ^ 2 - 1, 2 * Polynomial.X, Polynomial.X ^ 2 + 1]
  have hsum : ∑ j : Fin 3, Polynomial.C (c j) * (u j) ^ 2 = 0 := by
    simp only [Fin.sum_univ_three, c, u, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, map_one, map_neg, one_mul]
    ring
  have hW2ne : wronskian (Polynomial.derivative' (R := ℤ)) (powerOmit 2 c u 2) ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval (2 : ℤ)) h0
    have hs0 : (2 : Fin 3).succAbove 0 = 0 := by decide
    have hs1 : (2 : Fin 3).succAbove 1 = 1 := by decide
    simp [wronskian, Derivation.wronskianMatrix, Matrix.det_fin_two,
      powerOmit, hs0, hs1, c, u] at hev
  refine ⟨wronskian_powerOmit_dvd_wronskian_powerOmit hsum 2 0,
    prod_pow_dvd_wronskian_powerOmit c u 2,
    natDegree_wronskian_powerOmit_add_le 2 hW2ne⟩

/-- Concrete Newman–Slater polynomial Fermat cubic impossibility (`m = 2, d = 3`) over `ℚ` and over
`ZMod 7` (for degree bound `D = 2`, where `d * D = 6 < 7`). -/
theorem witness_newmanSlater_cubic_impossible :
    (∀ (u : Fin 3 → ℚ[X]),
      (∃ a, 1 ≤ (u a).natDegree) →
      (∀ q : ℚ[X], Irreducible q → ∃ b, ¬ q ∣ u b) →
      (u 0) ^ 3 + (u 1) ^ 3 - (u 2) ^ 3 = 0 →
      (∀ a, LinearIndependent ℚ (powerOmit 3 ![1, 1, -1] u a)) → False) ∧
    (∀ (u : Fin 3 → (ZMod 7)[X]),
      (∀ j, (u j).natDegree ≤ 2) → (∃ a, 1 ≤ (u a).natDegree) →
      (∀ q : (ZMod 7)[X], Irreducible q → ∃ b, ¬ q ∣ u b) →
      (u 0) ^ 3 + (u 1) ^ 3 - (u 2) ^ 3 = 0 →
      (∀ a, LinearIndependent (ZMod 7) (powerOmit 3 ![1, 1, -1] u a)) → False) := by
  constructor
  · intro u hpos hcop hfermat hmin
    have hsum : ∑ j : Fin 3, Polynomial.C ((![1, 1, -1] : Fin 3 → ℚ) j) * (u j) ^ 3 = 0 := by
      simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, map_one, map_neg, one_mul, neg_one_mul]
      rw [← sub_eq_add_neg]
      exact hfermat
    exact newmanSlaterWronskian_impossible (m := 2) (d := 3)
      (D := max (u 0).natDegree (max (u 1).natDegree (u 2).natDegree))
      (by decide) (by decide) (fun j => by fin_cases j <;> simp) hpos hcop
      (Or.inl ringChar.eq_zero) hsum hmin
  · intro u hD hpos hcop hfermat hmin
    have hsum : ∑ j : Fin 3, Polynomial.C ((![1, 1, -1] : Fin 3 → ZMod 7) j) * (u j) ^ 3 = 0 := by
      simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, map_one, map_neg, one_mul, neg_one_mul]
      rw [← sub_eq_add_neg]
      exact hfermat
    have hchar : 3 * 2 < ringChar (ZMod 7) := by
      rw [ZMod.ringChar_zmod_n]
      decide
    exact newmanSlaterWronskian_impossible (m := 2) (d := 3) (D := 2)
      (by decide) (by decide) hD hpos hcop (Or.inr hchar) hsum hmin

/-- Boundary Newman–Slater impossibility at `m = 1, d = 1` over `ℚ` (where
`max 1 ((m + 1) * (m - 1)) = 1`): two coprime polynomials, not both constant, cannot satisfy
`u 0 - u 1 = 0` with linearly independent omissions. -/
theorem witness_newmanSlater_boundary_m1_d1 (u : Fin 2 → ℚ[X])
    (hpos : ∃ a, 1 ≤ (u a).natDegree)
    (hcop : ∀ q : ℚ[X], Irreducible q → ∃ b, ¬ q ∣ u b)
    (heq : u 0 - u 1 = 0)
    (hmin : ∀ a, LinearIndependent ℚ (powerOmit 1 ![1, -1] u a)) : False := by
  have hsum : ∑ j : Fin 2, Polynomial.C ((![1, -1] : Fin 2 → ℚ) j) * (u j) ^ 1 = 0 := by
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_one, map_neg, one_mul, neg_one_mul, pow_one]
    rw [← sub_eq_add_neg]
    exact heq
  exact newmanSlaterWronskian_impossible (m := 1) (d := 1)
    (D := max (u 0).natDegree (u 1).natDegree)
    (by decide) (by decide) (fun j => by fin_cases j <;> simp) hpos hcop
    (Or.inl ringChar.eq_zero) hsum hmin

end CslibFrontierTests.WronskianPowerLaw
