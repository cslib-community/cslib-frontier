/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Polynomial.CoeffNorm1
import Mathlib.Data.List.GetD

/-!
# Coefficients of univariate binomial products

After substituting powers of one variable the Vandermonde factors are differences of
two monomials. A table of signed integers updates their coefficients by shifted
subtraction [OpenAI2026HamiltonianPermanent, Theorem 11.2].

## Main definitions

* `Cslib.Circuits.PackedCoefficient.update`: shifted subtraction for one factor.
* `Cslib.Circuits.PackedCoefficient.table`: the executable product table.
* `Cslib.Circuits.PackedCoefficient.binomial`: the polynomial represented by one factor.

## Main results

* `Cslib.Circuits.PackedCoefficient.table_getD`: entries through the cutoff equal the formal
  product coefficients.
* `Cslib.Circuits.PackedCoefficient.length_table`: the table contains one entry per degree through
  the cutoff.
* `Cslib.Circuits.PackedCoefficient.natAbs_getD_table_le`: the absolute values are at most two to
  the number of factors.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 11][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.PackedCoefficient

open Polynomial

/-- Multiply the coefficient table by `X^p - X^n`, retaining degrees through `S`. -/
@[expose] def update (S : ℕ) (f : ℕ × ℕ) (t : List ℤ) : List ℤ :=
  (List.range (S + 1)).map fun k =>
    (if f.1 ≤ k then t.getD (k - f.1) 0 else 0) -
      (if f.2 ≤ k then t.getD (k - f.2) 0 else 0)

/-- All coefficients through degree `S` of a product of binomials, starting at one. -/
@[expose] def table (S : ℕ) (fs : List (ℕ × ℕ)) : List ℤ :=
  fs.foldr (update S) ((List.range (S + 1)).map fun k => if k = 0 then 1 else 0)

/-- The polynomial represented by one pair of exponents. -/
@[expose] noncomputable def binomial (f : ℕ × ℕ) : Polynomial ℤ := X ^ f.1 - X ^ f.2

/-- The executable table gives the coefficients of the formal product. -/
theorem table_getD (fs : List (ℕ × ℕ)) {k S : ℕ} (hk : k ≤ S) :
    (table S fs).getD k 0 = ((fs.map binomial).prod).coeff k := by
  induction fs generalizing k with
  | nil =>
    rw [List.getD_eq_getElem _ _ (by simp [table]; omega)]
    simp [table, Polynomial.coeff_one]
  | cons f fs ih =>
    change (update S f (table S fs)).getD k 0 = _
    rw [List.getD_eq_getElem _ _ (by simp [update]; omega)]
    simp only [update, List.getElem_map, List.getElem_range, List.map_cons, List.prod_cons,
      binomial, sub_mul, coeff_sub, coeff_X_pow_mul']
    rw [ih (by omega : k - f.1 ≤ S), ih (by omega : k - f.2 ≤ S)]

@[simp] theorem length_table (S : ℕ) (fs : List (ℕ × ℕ)) : (table S fs).length = S + 1 := by
  cases fs <;> simp [table, update]

/-- The absolute value of a table entry is bounded by two to the number of factors. -/
theorem natAbs_getD_table_le (S : ℕ) (fs : List (ℕ × ℕ)) (k : ℕ) :
    ((table S fs).getD k 0).natAbs ≤ 2 ^ fs.length := by
  by_cases h : k ≤ S
  · rw [table_getD _ h]
    apply (natAbs_coeff_le_coeffNorm1 ..).trans
    induction fs with
    | nil => simp
    | cons f fs ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
      refine (coeffNorm1_mul_le _ _).trans (Nat.mul_le_mul ?_ ih)
      have hp (j : ℕ) : ((Polynomial.X : Polynomial ℤ) ^ j).coeffNorm1 ≤ 1 := by
        simpa using coeffNorm1_pow_le (Polynomial.X : Polynomial ℤ) j
      exact (coeffNorm1_sub_le _ _).trans (Nat.add_le_add (hp _) (hp _))
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    simp

end Cslib.Circuits.PackedCoefficient
