/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib, beside `Mathlib/Algebra/MvPolynomial/Basic.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Sum

/-!
# Coefficients of translated monomials

Translating each variable of the monomial `∏ i, X i ^ n i` by a point `a` gives
`∏ i, (X i + C (a i)) ^ n i`. Its coefficients are products of binomial coefficients, as for
`Polynomial.coeff_X_add_C_pow` in one variable. In characteristic `p`, Lucas's theorem shows that
the coefficient at the exponent `p - 1` in every variable keeps exactly the monomials whose
exponents are all congruent to `p - 1` modulo `p`. The point `a` may have zero coordinates.

## Main results

* `MvPolynomial.coeff_prod_X_add_C_pow`: every coefficient of `∏ i, (X i + C (a i)) ^ n i`.
* `MvPolynomial.coeff_prod_X_add_C_pow_char`: in characteristic `p`, the coefficient at
  `p - 1` in every variable is `∏ i, a i ^ (n i - (p - 1))` if `n i % p = p - 1` for every `i`,
  and `0` otherwise.

## References

In [OpenAI2026HamiltonianPermanent], Section 18.1 (p. 72), the operator `Λ_q` keeps the exponents
congruent to `q - 1` in every ambient coordinate, and the proof of Lemma 18.2 (pp. 72–73) reads
the coefficient at `y ^ ((q - 1) • 1)` in coordinates `y` vanishing at the point of the curve.
`MvPolynomial.coeff_prod_X_add_C_pow_char` is this computation for a monomial, the translation
`X = a + y` and `q = p`: the coefficient is nonzero only on the exponent class that `Λ_p` keeps.

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 18.1 (p. 72)
  and proof of Lemma 18.2 (pp. 72–73)][OpenAI2026HamiltonianPermanent]
-/

public section

namespace MvPolynomial

open Finset

variable {ι K : Type*} [Fintype ι] [CommSemiring K]

/-- The coefficients of a translated monomial: the multivariate form of
`Polynomial.coeff_X_add_C_pow`. -/
theorem coeff_prod_X_add_C_pow (a : ι → K) (n : ι → ℕ) (d : ι →₀ ℕ) :
    (∏ i, (X i + C (a i)) ^ n i).coeff d = ∏ i, a i ^ (n i - d i) * (n i).choose (d i) := by
  classical
  have hterm (i : ι) (k : ℕ) :
      X i ^ k * C (a i) ^ (n i - k) * ((n i).choose k : MvPolynomial ι K) =
        C (a i ^ (n i - k) * (n i).choose k) * X i ^ k := by
    simp only [map_mul, map_pow, map_natCast]
    ring
  have hd (v : ι → ℕ) : d = (Finsupp.indicator univ fun i _ => v i) ↔ ⇑d = v := by
    simp [DFunLike.ext_iff, funext_iff]
  simp_rw [add_pow, hterm, prod_univ_sum, coeff_sum, prod_mul_distrib, ← map_prod C, coeff_C_mul,
    coeff_prod_X_pow, hd, mul_ite, mul_one, mul_zero, sum_ite_eq]
  rw [← prod_mul_distrib, ite_eq_left_iff]
  intro h
  obtain ⟨i, hi⟩ : ∃ i, n i < d i := by simpa [Fintype.mem_piFinset, Nat.lt_succ_iff] using h
  exact (prod_eq_zero (mem_univ i) (by simp [Nat.choose_eq_zero_of_lt hi])).symm

/-- In characteristic `p`, the coefficient of a translated monomial at the exponent `p - 1` in
every variable vanishes unless every exponent `n i` is congruent to `p - 1` modulo `p`. -/
theorem coeff_prod_X_add_C_pow_char (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    (a : ι → K) (n : ι → ℕ) :
    (∏ i, (X i + C (a i)) ^ n i).coeff (Finsupp.indicator univ fun (_ : ι) _ => p - 1) =
      if ∀ i, n i % p = p - 1 then ∏ i, a i ^ (n i - (p - 1)) else 0 := by
  have hlt : p - 1 < p := Nat.sub_one_lt hp.out.ne_zero
  have hb (m : ℕ) : (m.choose (p - 1) : K) = if m % p = p - 1 then 1 else 0 := by
    rw [CharP.natCast_eq_natCast' K p Choose.choose_modEq_choose_mod_mul_choose_div_nat,
      Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt, Nat.choose_zero_right, mul_one]
    split_ifs with h
    · simp [h]
    · have := Nat.mod_lt m hp.out.pos
      simp [Nat.choose_eq_zero_of_lt (by omega : m % p < p - 1)]
  simp [coeff_prod_X_add_C_pow, Finsupp.indicator_of_mem (mem_univ _), hb, mul_ite, prod_ite_zero]

end MvPolynomial
