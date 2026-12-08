/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib, character sums on a finite torus)

public import CslibFrontier.Init
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Recovering Laurent coefficients from a finite torus

Let `k` be a finite field. The characters `z ↦ ∏ i, z i ^ m i` of the torus `ι → kˣ` are
orthogonal, so the coefficient at `j` of a finitely supported family of Laurent coefficients
`V : (ι → ℤ) →₀ k` is recovered from the evaluations of `V` on the torus, provided no other
exponent of the support is congruent to `j` modulo `|kˣ|` in every coordinate. This holds when
every exponent of the support differs from `j` by less than `|kˣ|` in each coordinate, which
also covers negative exponents.

## Main definitions

* `FiniteField.torusMonomial`: the Laurent monomial `∏ i, z i ^ m i` at a torus point.
* `FiniteField.torusEval`: the evaluation of a Laurent coefficient family at a torus point.

## Main results

* `FiniteField.sum_zpow_units`: `∑ x : kˣ, x ^ d` is `-1` if `|kˣ| ∣ d` and `0` otherwise.
* `FiniteField.sum_torusMonomial`: the corresponding sum over the torus.
* `FiniteField.coeff_eq_sum_torusEval_of_box`: coefficient extraction from torus evaluations.

The polynomial analogue over the whole field is `MvPolynomial.coeff_eq_signed_sum_eval`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 18.3,
  proof of Lemma 18.1][OpenAI2026HamiltonianPermanent]
-/

public section

namespace FiniteField

variable {k ι : Type*} [Field k] [Fintype k] [DecidableEq k] [Fintype ι] [DecidableEq ι]

/-- Orthogonality of all integer powers of units of a finite field. -/
theorem sum_zpow_units (d : ℤ) :
    (∑ x : kˣ, ((x ^ d : kˣ) : k)) = if (Fintype.card kˣ : ℤ) ∣ d then -1 else 0 := by
  classical
  let χ : kˣ →* k := (Units.coeHom k).comp (zpowGroupHom d)
  have hχ : χ = 1 ↔ (Fintype.card kˣ : ℤ) ∣ d := by
    rw [← Nat.card_eq_fintype_card, ← IsCyclic.exponent_eq_card,
      Group.exponent_dvd_iff_forall_zpow_eq_one, DFunLike.ext_iff]
    simp [χ, Units.ext_iff]
  change (∑ x, χ x) = _
  rw [sum_hom_units, hχ]
  split_ifs
  · simp [Fintype.card_units, Nat.cast_sub Fintype.card_pos]
  · simp

/-- The Laurent monomial of exponent `m` evaluated at a tuple of units. -/
@[expose] def torusMonomial (z : ι → kˣ) (m : ι → ℤ) : k := ∏ i, ((z i ^ m i : kˣ) : k)

/-- The character sum on a finite torus splits into one-dimensional character sums. -/
theorem sum_torusMonomial (m : ι → ℤ) [Decidable (∀ i, (Fintype.card kˣ : ℤ) ∣ m i)] :
    (∑ z : ι → kˣ, torusMonomial z m) =
      if ∀ i, (Fintype.card kˣ : ℤ) ∣ m i then (-1) ^ Fintype.card ι else 0 := by
  classical
  unfold torusMonomial
  rw [← Fintype.prod_sum (fun i (x : kˣ) => ((x ^ m i : kˣ) : k))]
  simp_rw [sum_zpow_units]
  split_ifs with h
  · simp [h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- The evaluation at a torus point of a finitely supported multivariate Laurent coefficient
family. -/
@[expose] noncomputable def torusEval (V : (ι → ℤ) →₀ k) (z : ι → kˣ) : k :=
  ∑ m ∈ V.support, V m * torusMonomial z m

/-- Coefficient extraction on a finite torus: if every exponent in the support of `V` differs
from `j` by less than `|kˣ|` in each coordinate, the evaluations of `V` weighted by the inverse
character for `j` sum to `(-1) ^ |ι|` times the coefficient at `j`. -/
theorem coeff_eq_sum_torusEval_of_box (V : (ι → ℤ) →₀ k) (j : ι → ℤ)
    (hbox : ∀ m ∈ V.support, ∀ i, (m i - j i).natAbs < Fintype.card kˣ) :
    V j = (-1) ^ Fintype.card ι * ∑ z : ι → kˣ, torusEval V z * torusMonomial z (-j) := by
  classical
  have hmul (z : ι → kˣ) (m : ι → ℤ) :
      torusMonomial z m * torusMonomial z (-j) = torusMonomial z (m - j) := by
    simp only [torusMonomial, ← Finset.prod_mul_distrib, ← Units.val_mul, ← zpow_add,
      Pi.neg_apply, Pi.sub_apply, sub_eq_add_neg]
  have hdiag (m) (hm : m ∈ V.support) : (∀ i, (Fintype.card kˣ : ℤ) ∣ (m - j) i) ↔ m = j :=
    ⟨fun h => funext fun i =>
      sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h i) (hbox m hm i)),
     by rintro rfl; simp⟩
  simp only [torusEval, Finset.sum_mul, mul_assoc, hmul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_torusMonomial]
  rw [Finset.sum_congr rfl fun m hm => by rw [if_congr (hdiag m hm) rfl rfl]]
  by_cases hj : j ∈ V.support
  · rw [Finset.sum_eq_single_of_mem j hj fun m _ hm => by simp [hm], ite_eq_left rfl,
      mul_left_comm, ← mul_pow]
    simp
  · simp_all

end FiniteField
