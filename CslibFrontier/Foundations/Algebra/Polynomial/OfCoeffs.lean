/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, next to `Mathlib/Algebra/Polynomial/OfFn.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Data.List.GetD

/-!
# Polynomials from coefficient lists

`Polynomial.ofCoeffs l` is the polynomial `∑ lᵢ X ^ i` with coefficient list `l`, constant term
first. It is Mathlib's `Polynomial.ofFn` at the length of `l` (`Polynomial.ofCoeffs_eq_ofFn`), so
its coefficients come from `Polynomial.ofFn_coeff_eq_val_of_lt`. It is defined by recursion on the
list, `ofCoeffs (a :: l) = C a + X * ofCoeffs l`, because `ofFn` needs decidable equality on the
coefficients and `ofCoeffs` does not.

The list arithmetic here (padding with zeros, scaling, entrywise difference) is what the
Berlekamp–Massey algorithm of `CslibFrontier.Foundations.Algebra.Polynomial.BerlekampMassey` runs
on. Binary polynomials (`Cslib.polyOfBits`), the message polynomials of polynomial hashing, the
coefficient polynomial of the polynomial-evaluation MAC and the moduli of Galois-ring arithmetic
(`Cslib.GaloisRingArith.monicOf`) are stated through `ofCoeffs`.

## Main definitions

* `Polynomial.ofCoeffs`: the polynomial with a given coefficient list.
* `Polynomial.subCoeffs`: the entrywise difference of two coefficient lists.

## Main results

* `Polynomial.ofCoeffs_eq_ofFn`, `Polynomial.coeff_ofCoeffs`: the coefficients.
* `Polynomial.ofCoeffs_append`, `Polynomial.ofCoeffs_subCoeffs`: list operations.
* `Polynomial.ofCoeffs_eq_sum`: the polynomial as a sum of monomials.
* `Polynomial.monic_ofCoeffs_append_one`: a coefficient list ending in `1` gives a monic
  polynomial of degree its length minus one.
-/

public section

namespace Polynomial

variable {R : Type*} [Semiring R]

/-- The polynomial `∑ lᵢ X ^ i` with coefficient list `l`, constant term first. -/
@[expose] noncomputable def ofCoeffs : List R → R[X]
  | [] => 0
  | a :: l => C a + X * ofCoeffs l

@[simp] theorem ofCoeffs_nil : ofCoeffs ([] : List R) = 0 := rfl

theorem ofCoeffs_cons (a : R) (l : List R) : ofCoeffs (a :: l) = C a + X * ofCoeffs l := rfl

/-- `ofCoeffs l` is Mathlib's `ofFn` at the length of `l`. -/
theorem ofCoeffs_eq_ofFn [DecidableEq R] (l : List R) : ofCoeffs l = ofFn l.length l.get := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    ext i
    rw [ofCoeffs_cons, ih, coeff_add, coeff_C]
    cases i with
    | zero => simp
    | succ i =>
      simp only [coeff_X_mul, Nat.add_one_ne_zero, ↓reduceIte, zero_add]
      by_cases hi : i < l.length
      · rw [ofFn_coeff_eq_val_of_lt _ hi, ofFn_coeff_eq_val_of_lt _ (by simpa using hi)]
        rfl
      · rw [ofFn_coeff_eq_zero_of_ge _ (by omega), ofFn_coeff_eq_zero_of_ge _ (by simp; omega)]

/-- Coefficient `i` of `ofCoeffs l` is entry `i` of `l`, or `0` past its end. -/
theorem coeff_ofCoeffs (l : List R) (i : ℕ) : (ofCoeffs l).coeff i = l.getD i 0 := by
  classical
  rw [ofCoeffs_eq_ofFn]
  by_cases hi : i < l.length
  · rw [ofFn_coeff_eq_val_of_lt _ hi, List.getD_eq_getElem _ _ hi]
    rfl
  · rw [ofFn_coeff_eq_zero_of_ge _ (by omega), List.getD_eq_default _ _ (by omega)]

/-- `ofCoeffs l` has degree less than the length of `l`. -/
theorem degree_ofCoeffs_lt (l : List R) : (ofCoeffs l).degree < l.length := by
  classical
  rw [ofCoeffs_eq_ofFn]
  exact ofFn_degree_lt _

theorem natDegree_ofCoeffs_le (l : List R) : (ofCoeffs l).natDegree ≤ l.length - 1 :=
  natDegree_le_iff_coeff_eq_zero.2 fun i hi => by
    rw [coeff_ofCoeffs, List.getD_eq_default _ _ (by exact_mod_cast (by omega : _))]

/-- Coefficient lists of the same length with the same polynomial are equal. -/
theorem ofCoeffs_injective_of_length_eq {l l' : List R} (hlen : l.length = l'.length)
    (h : ofCoeffs l = ofCoeffs l') : l = l' :=
  List.ext_getElem hlen fun i hi hi' => by
    have := congrArg (·.coeff i) h
    simpa only [coeff_ofCoeffs, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi'] using
      this

/-- Concatenating coefficient lists shifts the second polynomial by `X ^ l.length`. -/
theorem ofCoeffs_append (l l' : List R) :
    ofCoeffs (l ++ l') = ofCoeffs l + X ^ l.length * ofCoeffs l' := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.cons_append, ofCoeffs_cons, ofCoeffs_cons, ih, List.length_cons, pow_succ', mul_add,
      add_assoc, mul_assoc]

theorem ofCoeffs_singleton (a : R) : ofCoeffs [a] = C a := by
  rw [ofCoeffs_cons, ofCoeffs_nil, mul_zero, add_zero]

theorem ofCoeffs_append_singleton (l : List R) (a : R) :
    ofCoeffs (l ++ [a]) = ofCoeffs l + C a * X ^ l.length := by
  rw [ofCoeffs_append, ofCoeffs_singleton, X_pow_mul]

theorem ofCoeffs_replicate_append (k : ℕ) (l : List R) :
    ofCoeffs (List.replicate k 0 ++ l) = X ^ k * ofCoeffs l := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, List.cons_append, ofCoeffs_cons, ih, map_zero,
      zero_add, pow_succ', mul_assoc]

@[simp] theorem ofCoeffs_replicate_zero (k : ℕ) : ofCoeffs (List.replicate k (0 : R)) = 0 := by
  simpa using ofCoeffs_replicate_append k ([] : List R)

theorem ofCoeffs_map_mul (c : R) (l : List R) :
    ofCoeffs (l.map (c * ·)) = C c * ofCoeffs l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, ofCoeffs_cons, ofCoeffs_cons, ih, C_mul, mul_add, ← mul_assoc, ← mul_assoc,
      X_mul_C]

/-- **`ofCoeffs` as a sum of monomials**, up to the length of the list. -/
theorem ofCoeffs_eq_sum (l : List R) :
    ofCoeffs l = ∑ i ∈ Finset.range l.length, C (l.getD i 0) * X ^ i := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [ofCoeffs_cons, ih, List.length_cons, Finset.sum_range_succ', Finset.mul_sum, add_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ',
      ← mul_assoc, X_mul_C]

/-- **A coefficient list ending in `1`** gives a monic polynomial whose degree is the number of
the other coefficients. -/
theorem monic_ofCoeffs_append_one [Nontrivial R] (l : List R) :
    (ofCoeffs (l ++ [1])).Monic ∧ (ofCoeffs (l ++ [1])).natDegree = l.length := by
  have hlt := degree_ofCoeffs_lt l
  rw [ofCoeffs_append_singleton, map_one, one_mul, add_comm]
  refine ⟨monic_X_pow_add hlt, ?_⟩
  rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

section Ring

variable {R : Type*} [Ring R]

/-- The difference of two coefficient lists, entry by entry, padding the shorter with zeros. -/
@[expose] def subCoeffs : List R → List R → List R
  | [], m => m.map (-·)
  | a :: l, [] => a :: l
  | a :: l, b :: m => (a - b) :: subCoeffs l m

theorem ofCoeffs_map_neg (l : List R) : ofCoeffs (l.map (-·)) = -ofCoeffs l := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, ofCoeffs_cons, ofCoeffs_cons, ih, map_neg, mul_neg, neg_add]

theorem ofCoeffs_subCoeffs (l m : List R) :
    ofCoeffs (subCoeffs l m) = ofCoeffs l - ofCoeffs m := by
  induction l generalizing m with
  | nil => rw [subCoeffs, ofCoeffs_map_neg, ofCoeffs_nil, zero_sub]
  | cons a l ih =>
    cases m with
    | nil => simp [subCoeffs]
    | cons b m =>
      rw [subCoeffs, ofCoeffs_cons, ih, ofCoeffs_cons, ofCoeffs_cons, map_sub, mul_sub,
        sub_add_sub_comm]

end Ring

end Polynomial
