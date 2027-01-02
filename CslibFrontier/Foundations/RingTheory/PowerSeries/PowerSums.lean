/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination

/-!
# Power sums and logarithmic derivatives of power series

Let `σ = ∏ (1 - β_j X) ^ m_j` and let `S` be the power series whose coefficient at `ℓ ≥ 1` is the
weighted power sum `∑ m_j β_j ^ ℓ` and whose constant coefficient is zero. Newton's identities say
`σ S = -X σ'`. The same relation holds for a ratio of two such products and the difference of
their power sums [Roth2006], §10.2. Mathlib's `MvPolynomial.mul_esymm_eq_sum` is the version for
elementary symmetric polynomials.

A sequence `f` with `f 0 = 1` and a sequence `S` of power sums determine each other up to any index
below which the positive integers are invertible. This is how a syndrome determines the ratio of
two error-locator polynomials in the Lee metric.

## Main definitions

* `Cslib.ForMathlib.PowerSeries.powerSumSeries`: the series of weighted power sums.
* `Cslib.ForMathlib.PowerSeries.IsNewtonPair`: Newton's recursion below a given index.
* `Cslib.ForMathlib.PowerSeries.newtonCoeff`: the solution of the recursion for given power sums.

## Main results

* `derivative_eq_of_mul_eq`: the derivative of a quotient, without division.
* `prod_mul_powerSumSeries`: Newton's identities, with multiplicities.
* `ratio_mul_powerSumSeries`: Newton's identities for a ratio of two products.
* `isNewtonPair_of_mul_eq`: the coefficient form.
* `IsNewtonPair.eq_of_eq`, `IsNewtonPair.powerSum_eq_of_eq`: each sequence determines the other.

## References

* [R. M. Roth, *Introduction to Coding Theory*, Lemmas 10.1–10.3, pp. 300–302][Roth2006]
-/

public section

namespace Cslib.ForMathlib.PowerSeries

open _root_.PowerSeries Finset

variable {R ι κ : Type*} [CommRing R]

/-- **Derivative of a quotient** [Roth2006], Lemma 10.1, p. 300: if `f = a / b` with `b` invertible
then `b ^ 2 f' = a' b - a b'`. -/
theorem derivative_eq_of_mul_eq {a b f : R⟦X⟧} (h : f * b = a) :
    b ^ 2 * d⁄dX f = d⁄dX a * b - a * d⁄dX b := by
  subst h
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

/-- The power series without constant term whose coefficient at `ℓ ≥ 1` is the weighted power sum
`∑ j ∈ s, m j * β j ^ ℓ`. -/
noncomputable def powerSumSeries (s : Finset ι) (m : ι → ℕ) (β : ι → R) : R⟦X⟧ :=
  mk fun ℓ => if ℓ = 0 then 0 else ∑ j ∈ s, (m j : R) * β j ^ ℓ

theorem coeff_powerSumSeries (s : Finset ι) (m : ι → ℕ) (β : ι → R) (ℓ : ℕ) :
    coeff ℓ (powerSumSeries s m β) =
      if ℓ = 0 then 0 else ∑ j ∈ s, (m j : R) * β j ^ ℓ := by
  rw [powerSumSeries, coeff_mk]

private theorem one_sub_mul_geometric (b : R) :
    (1 - C b * X) * mk (fun ℓ => if ℓ = 0 then 0 else b ^ ℓ) = C b * X := by
  ext n
  rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, coeff_C_mul]
  rcases n with _ | n
  · simp
  · rw [coeff_succ_X_mul, coeff_mk, coeff_mk, coeff_X]
    rcases n with _ | n
    · simp
    · simp [pow_succ']

private theorem pow_mul_geometric (b : R) (m : ℕ) :
    (1 - C b * X) ^ m * (C (m : R) * mk (fun ℓ => if ℓ = 0 then 0 else b ^ ℓ)) =
      -(X * d⁄dX ((1 - C b * X) ^ m)) := by
  rw [derivative_pow, map_sub, derivative_one, derivative_C_mul_X]
  rcases m with _ | m
  · simp
  · rw [Nat.add_sub_cancel, pow_succ, map_natCast]
    linear_combination ((m + 1 : ℕ) : R⟦X⟧) * (1 - C b * X) ^ m * one_sub_mul_geometric b

/-- **Newton's identities** [Roth2006], Lemma 10.2, p. 301: if `σ = ∏ (1 - β_j X) ^ m_j` and `S`
is the series of the power sums `∑ m_j β_j ^ ℓ` for `ℓ ≥ 1`, then `σ S = -X σ'`. The book has all
multiplicities equal to one and nonzero `β_j` in a field. -/
theorem prod_mul_powerSumSeries (s : Finset ι) (m : ι → ℕ) (β : ι → R) :
    (∏ j ∈ s, (1 - C (β j) * X) ^ m j) * powerSumSeries s m β =
      -(X * d⁄dX (∏ j ∈ s, (1 - C (β j) * X) ^ m j)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : powerSumSeries ∅ m β = 0 := by ext n; simp [coeff_powerSumSeries]
    simp [this]
  | insert a s ha ih =>
    have hS : powerSumSeries (insert a s) m β =
        C (m a : R) * mk (fun ℓ => if ℓ = 0 then 0 else β a ^ ℓ) + powerSumSeries s m β := by
      ext n
      rw [map_add, coeff_C_mul, coeff_mk, coeff_powerSumSeries, coeff_powerSumSeries]
      split_ifs
      · simp
      · rw [sum_insert ha]
    rw [prod_insert ha, hS, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    linear_combination (∏ j ∈ s, (1 - C (β j) * X) ^ m j) * pow_mul_geometric (β a) (m a) +
      (1 - C (β a) * X) ^ m a * ih

/-- **Newton's identities for a ratio** [Roth2006], Lemma 10.3, pp. 301–302: if
`ψ = ∏ (1 - β_j X) ^ m_j / ∏ (1 - γ_j X) ^ k_j` and `S` is the series of the differences
`∑ m_j β_j ^ ℓ - ∑ k_j γ_j ^ ℓ` for `ℓ ≥ 1`, then `ψ S = -X ψ'`. -/
theorem ratio_mul_powerSumSeries (s : Finset ι) (t : Finset κ) (m : ι → ℕ) (k : κ → ℕ)
    (β : ι → R) (γ : κ → R) {ψ : R⟦X⟧}
    (h : ψ * ∏ j ∈ t, (1 - C (γ j) * X) ^ k j = ∏ j ∈ s, (1 - C (β j) * X) ^ m j) :
    ψ * (powerSumSeries s m β - powerSumSeries t k γ) = -(X * d⁄dX ψ) := by
  have hu : IsUnit (∏ j ∈ t, (1 - C (γ j) * X) ^ k j) := by
    rw [isUnit_iff_constantCoeff]
    simp
  apply hu.mul_right_cancel
  have h1 := prod_mul_powerSumSeries s m β
  have h2 := prod_mul_powerSumSeries t k γ
  rw [← h, Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
  linear_combination h1 - ψ * h2

/-! ### The recursion on coefficients -/

/-- Newton's recursion `∑_{ℓ < i} f_ℓ S_{i - ℓ} = -i f_i` for the indices `0 < i < N`. -/
@[expose] def IsNewtonPair (f S : ℕ → R) (N : ℕ) : Prop :=
  ∀ i, 0 < i → i < N → ∑ ℓ ∈ range i, f ℓ * S (i - ℓ) = -(i * f i)

/-- The relation `f S = -X f'` is Newton's recursion on the coefficients, when `S` has no constant
term. -/
theorem isNewtonPair_of_mul_eq {f S : R⟦X⟧} (h0 : coeff 0 S = 0)
    (h : f * S = -(X * d⁄dX f)) (N : ℕ) :
    IsNewtonPair (fun i => coeff i f) (fun i => coeff i S) N := by
  intro i hi _
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have h1 := congrArg (coeff (i + 1)) h
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => coeff a f * coeff b S), sum_range_succ, Nat.sub_self, h0, mul_zero, add_zero,
    map_neg, coeff_succ_X_mul, coeff_derivative] at h1
  rw [Nat.succ_eq_add_one, h1]
  push_cast
  ring

namespace IsNewtonPair

variable {f g S T : ℕ → R} {N : ℕ}

/-- Equal power sums give equal coefficients, as long as the positive integers below the bound
are regular. -/
theorem eq_of_eq (hf : IsNewtonPair f S N) (hg : IsNewtonPair g T N) (h0 : f 0 = g 0)
    (hST : ∀ ℓ, 0 < ℓ → ℓ < N → S ℓ = T ℓ) (hN : ∀ i : ℕ, 0 < i → i < N → IsLeftRegular (i : R)) :
    ∀ i < N, f i = g i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact h0
    have h1 := hf i hi0 hi
    rw [sum_congr rfl fun ℓ hℓ => by
      rw [ih ℓ (mem_range.1 hℓ) ((mem_range.1 hℓ).trans hi),
        hST (i - ℓ) (Nat.sub_pos_of_lt (mem_range.1 hℓ)) ((Nat.sub_le _ _).trans_lt hi)],
      hg i hi0 hi] at h1
    exact (hN i hi0 hi (neg_injective h1)).symm

/-- Equal coefficients, starting with `1`, give equal power sums. -/
theorem powerSum_eq_of_eq (hf : IsNewtonPair f S N) (hg : IsNewtonPair g T N) (h1 : f 0 = 1)
    (hfg : ∀ i < N, f i = g i) : ∀ ℓ, 0 < ℓ → ℓ < N → S ℓ = T ℓ := by
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | _ ℓ ih =>
    intro hℓ0 hℓ
    have h := (hf ℓ hℓ0 hℓ).trans (hfg ℓ hℓ ▸ (hg ℓ hℓ0 hℓ).symm)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hℓ0.ne'
    rw [Nat.succ_eq_add_one, sum_range_succ', sum_range_succ',
      sum_congr rfl fun i hi => by
        have := mem_range.1 hi
        rw [hfg (i + 1) (by omega), ih (k + 1 - (i + 1)) (by omega) (by omega) (by omega)],
      ← hfg 0 (by omega), h1, one_mul, one_mul] at h
    exact add_left_cancel h

end IsNewtonPair

/-! ### Solving the recursion -/

section Field

variable {K : Type*} [Field K]

/-- The solution of Newton's recursion with first term `1` and power sums `S`:
`f_i = -(1 / i) ∑_{ℓ < i} f_ℓ S_{i - ℓ}`, [Roth2006], (10.12), p. 308. Only the values of `S` at
positive indices are used. -/
noncomputable def newtonCoeff (S : ℕ → K) : ℕ → K
  | 0 => 1
  | i + 1 => -((i + 1 : ℕ) : K)⁻¹ * ∑ ℓ : Fin (i + 1), newtonCoeff S ℓ * S (i + 1 - ℓ)

@[simp]
theorem newtonCoeff_zero (S : ℕ → K) : newtonCoeff S 0 = 1 := by rw [newtonCoeff]

/-- `newtonCoeff` solves the recursion below any bound on which the positive integers are nonzero
in the field. -/
theorem isNewtonPair_newtonCoeff (S : ℕ → K) {N : ℕ}
    (hN : ∀ i : ℕ, 0 < i → i < N → (i : K) ≠ 0) : IsNewtonPair (newtonCoeff S) S N := by
  intro i hi0 hi
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0.ne'
  rw [Nat.succ_eq_add_one, newtonCoeff, ← mul_assoc, mul_neg, mul_inv_cancel₀ (hN _ hi0 hi),
    neg_one_mul, neg_neg, Finset.sum_range]

end Field

end Cslib.ForMathlib.PowerSeries
