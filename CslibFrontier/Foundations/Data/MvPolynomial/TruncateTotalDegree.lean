/-
Copyright (c) 2026 Vincent Palma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma
-/

module
-- upstream: candidate (Mathlib, total-degree truncation)

public import CslibFrontier.Init
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Truncating multivariate polynomials by total degree

`MvPolynomial.truncateTotalDegree D p` retains the monomials of `p` of total degree at most `D`.
Its linear-map interface `MvPolynomial.truncateTotalDegreeₗ D` projects onto Mathlib's submodule
`MvPolynomial.restrictTotalDegree V R D` and fixes every polynomial in that submodule.

Truncation commutes with multiplication by `p` when each monomial of the other factor either
stays below the cutoff after multiplication or starts above it. This gap criterion does not
require a domain or additive inverses.

## Main definitions

* `MvPolynomial.truncateTotalDegree`: computable truncation by total degree.
* `MvPolynomial.truncateTotalDegreeₗ`: the corresponding linear map.
* `MvPolynomial.subsetDegree`: degree of a monomial in a finite subset of variables.
* `MvPolynomial.subsetLowPart`: computable truncation by degree in a finite subset of variables.

## Main results

* `MvPolynomial.totalDegree_truncateTotalDegree_le`: the cutoff bounds the resulting degree.
* `MvPolynomial.truncateTotalDegree_eq_self_iff`: truncation fixes precisely the polynomials
  whose total degree is at most the cutoff.
* `MvPolynomial.range_truncateTotalDegreeₗ`: the range is the existing bounded-degree submodule.
* `MvPolynomial.truncateTotalDegree_smul`, `MvPolynomial.truncateTotalDegree_C_mul`,
  `MvPolynomial.map_truncateTotalDegree`: truncation commutes with scalar multiplication,
  constant-polynomial multiplication, and coefficient-ring base change.
* `MvPolynomial.truncateTotalDegree_mul_of_gap`: multiplication commutes with truncation under
  a gap in the degrees of the second factor's monomials.
* `MvPolynomial.subsetLowPart_univ`: subset truncation on `Finset.univ` is `truncateTotalDegree`.
* `MvPolynomial.finrank_restrictTotalDegree`: the polynomials in `n` variables of total degree at
  most `N` span a free module of rank `(N + n).choose n`.
-/

public section

namespace MvPolynomial

variable {V R : Type*} [CommSemiring R]

/-- Retain the monomials of total degree at most `D`. -/
def truncateTotalDegree (D : ℕ) (p : MvPolynomial V R) : MvPolynomial V R :=
  AddMonoidAlgebra.ofCoeff (p.coeff.filter fun m => m.degree ≤ D)

/-- Total-degree truncation as an `R`-linear map. -/
noncomputable def truncateTotalDegreeₗ (D : ℕ) : MvPolynomial V R →ₗ[R] MvPolynomial V R :=
  (AddMonoidAlgebra.coeffLinearEquiv R).symm.toLinearMap ∘ₗ Submodule.subtype _ ∘ₗ
    Finsupp.restrictDom R R {m : V →₀ ℕ | m.degree ≤ D} ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

/-- The linear map agrees with computable truncation. -/
@[simp] theorem truncateTotalDegreeₗ_apply (D : ℕ) (p : MvPolynomial V R) :
    truncateTotalDegreeₗ D p = truncateTotalDegree D p := by rfl

/-- Truncation leaves a coefficient unchanged precisely below the cutoff. -/
@[simp] theorem coeff_truncateTotalDegree (D : ℕ) (p : MvPolynomial V R) (m : V →₀ ℕ) :
    (truncateTotalDegree D p).coeff m = if m.degree ≤ D then p.coeff m else 0 := by rfl

/-- The support of a truncation is the corresponding filtered support. -/
theorem support_truncateTotalDegree (D : ℕ) (p : MvPolynomial V R) :
    (truncateTotalDegree D p).support = p.support.filter (fun m => m.degree ≤ D) := by rfl

/-- Truncation does not increase the number of monomials. -/
theorem card_support_truncateTotalDegree_le (D : ℕ) (p : MvPolynomial V R) :
    (truncateTotalDegree D p).support.card ≤ p.support.card :=
  Finset.card_filter_le _ _

/-- Truncation has total degree at most the cutoff. -/
theorem totalDegree_truncateTotalDegree_le (D : ℕ) (p : MvPolynomial V R) :
    (truncateTotalDegree D p).totalDegree ≤ D := by
  rw [totalDegree, support_truncateTotalDegree, Finset.sup_le_iff]
  exact fun m hm => (Finset.mem_filter.mp hm).2

/-- Truncation fixes every polynomial whose total degree is at most the cutoff. -/
theorem truncateTotalDegree_eq_self {D : ℕ} {p : MvPolynomial V R} (h : p.totalDegree ≤ D) :
    truncateTotalDegree D p = p := by
  ext m
  rw [coeff_truncateTotalDegree]
  split_ifs with hm
  · rfl
  · exact (coeff_eq_zero_of_totalDegree_lt (h.trans_lt (lt_of_not_ge hm))).symm

/-- Truncation fixes precisely the polynomials whose total degree is at most the cutoff. -/
@[simp] theorem truncateTotalDegree_eq_self_iff (D : ℕ) (p : MvPolynomial V R) :
    truncateTotalDegree D p = p ↔ p.totalDegree ≤ D :=
  ⟨fun h => h ▸ totalDegree_truncateTotalDegree_le D p, truncateTotalDegree_eq_self⟩

/-- Applying the same truncation twice has the same effect as applying it once. -/
@[simp] theorem truncateTotalDegree_idem (D : ℕ) (p : MvPolynomial V R) :
    truncateTotalDegree D (truncateTotalDegree D p) = truncateTotalDegree D p :=
  truncateTotalDegree_eq_self (totalDegree_truncateTotalDegree_le D p)

/-- The range of truncation is Mathlib's submodule of polynomials of bounded total degree. -/
theorem range_truncateTotalDegreeₗ (D : ℕ) :
    LinearMap.range (truncateTotalDegreeₗ (V := V) (R := R) D) = restrictTotalDegree V R D := by
  ext p
  exact ⟨fun ⟨q, hq⟩ =>
      hq ▸ (mem_restrictTotalDegree _ _ _).2 (totalDegree_truncateTotalDegree_le D q),
    fun hp => ⟨p, truncateTotalDegree_eq_self ((mem_restrictTotalDegree _ _ _).1 hp)⟩⟩

/-- Truncation preserves the constant polynomial `1`. -/
@[simp] theorem truncateTotalDegree_one (D : ℕ) :
    truncateTotalDegree D (1 : MvPolynomial V R) = 1 :=
  truncateTotalDegree_eq_self (by simp)

/-- Truncating zero gives zero. -/
@[simp] theorem truncateTotalDegree_zero (D : ℕ) :
    truncateTotalDegree D (0 : MvPolynomial V R) = 0 :=
  map_zero (truncateTotalDegreeₗ D)

/-- Truncation commutes with finite sums. -/
theorem truncateTotalDegree_sum {ι : Type*} (D : ℕ) (s : Finset ι)
    (p : ι → MvPolynomial V R) :
    truncateTotalDegree D (∑ i ∈ s, p i) = ∑ i ∈ s, truncateTotalDegree D (p i) :=
  map_sum (truncateTotalDegreeₗ D) p s

/-- Total-degree truncation commutes with scalar multiplication. -/
theorem truncateTotalDegree_smul (D : ℕ) (c : R) (p : MvPolynomial V R) :
    truncateTotalDegree D (c • p) = c • truncateTotalDegree D p := by
  simpa only [truncateTotalDegreeₗ_apply] using map_smul (truncateTotalDegreeₗ D) c p

/-- Total-degree truncation commutes with multiplication by a constant polynomial. -/
theorem truncateTotalDegree_C_mul (D : ℕ) (c : R) (p : MvPolynomial V R) :
    truncateTotalDegree D (C c * p) = C c * truncateTotalDegree D p := by
  simpa only [C_mul'] using truncateTotalDegree_smul D c p

/-- Total-degree truncation commutes with coefficient-ring base change. -/
theorem map_truncateTotalDegree {S : Type*} [CommSemiring S] (φ : R →+* S) (D : ℕ)
    (p : MvPolynomial V R) :
    map φ (truncateTotalDegree D p) = truncateTotalDegree D (map φ p) := by
  ext m
  simp only [coeff_map, coeff_truncateTotalDegree, apply_ite φ, map_zero]

/-- Truncation commutes with multiplication when no monomial of the second factor can cross
the cutoff. The hypothesis uses the total degree of the first factor, so it remains sufficient
over semirings with zero divisors or cancellation of coefficients. -/
theorem truncateTotalDegree_mul_of_gap (D : ℕ) (p q : MvPolynomial V R)
    (hgap : ∀ m ∈ q.support, m.degree + p.totalDegree ≤ D ∨ D < m.degree) :
    truncateTotalDegree D (p * q) = p * truncateTotalDegree D q := by
  classical
  ext m
  rw [coeff_truncateTotalDegree, coeff_mul, coeff_mul]
  have hdeg {a b : V →₀ ℕ} (hab : (a, b) ∈ Finset.antidiagonal m) :
      m.degree = a.degree + b.degree := by
    rw [← Finset.mem_antidiagonal.mp hab, map_add]
  by_cases hm : m.degree ≤ D
  · rw [ite_eq_left hm]
    exact Finset.sum_congr rfl fun ⟨a, b⟩ hab => by
      have hb : b.degree ≤ D := by have := hdeg hab; omega
      rw [coeff_truncateTotalDegree, ite_eq_left hb]
  · rw [ite_eq_right hm]
    refine (Finset.sum_eq_zero fun ⟨a, b⟩ hab => ?_).symm
    by_cases ha : p.coeff a = 0
    · simp [ha]
    by_cases hb : q.coeff b = 0
    · simp [hb]
    have ha' : a.degree ≤ p.totalDegree := le_totalDegree (mem_support_iff.mpr ha)
    have hgap' := hgap b (mem_support_iff.mpr hb)
    have hb' : ¬b.degree ≤ D := by have := hdeg hab; omega
    simp [hb']

/-! ### Truncation by degree in a subset of variables -/

/-- Degree of a monomial `s : V →₀ ℕ` in a finite subset of variables `S`. -/
@[expose] def subsetDegree (S : Finset V) (s : V →₀ ℕ) : ℕ :=
  ∑ i ∈ S, s i

/-- On `Finset.univ`, `subsetDegree` equals the total monomial degree. -/
@[simp] theorem subsetDegree_univ [Fintype V] (s : V →₀ ℕ) :
    subsetDegree Finset.univ s = s.degree := by
  rw [subsetDegree, Finsupp.degree_apply]
  exact (Finset.sum_subset (Finset.subset_univ _)
    fun _ _ hi => Finsupp.notMem_support_iff.1 hi).symm

/-- Computable truncation of `p` to monomials of degree at most `d` in the variable subset `S`. -/
def subsetLowPart (S : Finset V) (d : ℕ) (p : MvPolynomial V R) : MvPolynomial V R :=
  AddMonoidAlgebra.ofCoeff (p.coeff.filter fun s => subsetDegree S s ≤ d)

/-- Subset truncation retains coefficients precisely when the `S`-degree is at most `d`. -/
@[simp] theorem coeff_subsetLowPart (S : Finset V) (d : ℕ) (p : MvPolynomial V R) (s : V →₀ ℕ) :
    (subsetLowPart S d p).coeff s = if subsetDegree S s ≤ d then p.coeff s else 0 := by
  rfl

/-- Subset truncation on `Finset.univ` equals `truncateTotalDegree`. -/
@[simp] theorem subsetLowPart_univ [Fintype V] (d : ℕ) (p : MvPolynomial V R) :
    subsetLowPart Finset.univ d p = truncateTotalDegree d p := by
  ext s
  rw [coeff_subsetLowPart, coeff_truncateTotalDegree, subsetDegree_univ]

section Dimension

open Module

/-- The polynomials in `n` variables of total degree at most `N` have dimension
`(N + n).choose n`. -/
theorem finrank_restrictTotalDegree (R σ : Type*) [CommSemiring R] [StrongRankCondition R]
    [Fintype σ] (N : ℕ) :
    finrank R (restrictTotalDegree σ R N) = (N + Fintype.card σ).choose (Fintype.card σ) := by
  classical
  rw [restrictTotalDegree, finrank_eq_nat_card_basis (basisRestrictSupport R _)]
  have hs : {s : σ →₀ ℕ | (s.sum fun _ e => e) ≤ N} =
      (((Finset.range (N + 1)).biUnion ((Finset.univ : Finset σ).finsuppAntidiag ·) :
        Finset (σ →₀ ℕ)) : Set (σ →₀ ℕ)) := by
    ext s
    simp [Finset.mem_finsuppAntidiag, Finsupp.sum_fintype]
  rw [hs, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_biUnion]
  · simp only [Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ]
    rw [Nat.sum_range_multichoose]
  · intro a _ b _ hab
    exact Finset.disjoint_left.2 fun s ha hb => hab <|
      (Finset.mem_finsuppAntidiag.1 ha).1.symm.trans (Finset.mem_finsuppAntidiag.1 hb).1

end Dimension

end MvPolynomial
