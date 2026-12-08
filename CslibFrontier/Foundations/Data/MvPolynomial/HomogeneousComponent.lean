/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew, Edward Lockhart
-/

module
-- upstream: candidate (Mathlib, homogeneous components of products)

public import CslibFrontier.Init
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Homogeneous components of products

This file proves product rules for homogeneous components of multivariate polynomials,
expressing `MvPolynomial.homogeneousComponent e (P * Q)` as the antidiagonal sum of component
products, specializing to products with a homogeneous factor, and identifying the degree-`k`
component of `∏ j, (1 + g j)` for degree-`1` forms `g j` with the `k`-th elementary symmetric
polynomial.

## Main results

* `MvPolynomial.homogeneousComponent_mul_eq_sum`: the degree-`e` homogeneous component of `P * Q`
  is the antidiagonal sum of `homogeneousComponent ab.1 P * homogeneousComponent ab.2 Q`.
* `MvPolynomial.homogeneousComponent_mul_of_isHomogeneous_lt`,
  `MvPolynomial.homogeneousComponent_mul_of_isHomogeneous_ge`: degree-`d` component of `P * Q`
  when `P` is homogeneous of degree `r`.
* `MvPolynomial.homogeneousComponent_prod_one_add`: degree-`k` component of `∏ j, (1 + g j)` for
  degree-`1` homogeneous polynomials `g j`.
-/

public section

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R]

/-- The component of degree `e` of a product is the sum of the products of the components of
degrees adding up to `e`. -/
theorem homogeneousComponent_mul_eq_sum (P Q : MvPolynomial σ R) (e : ℕ) :
    homogeneousComponent e (P * Q) =
      ∑ ab ∈ Finset.antidiagonal e, homogeneousComponent ab.1 P * homogeneousComponent ab.2 Q := by
  classical
  let _ := MvPolynomial.gradedAlgebra (σ := σ) (R := R)
  have key (φ : MvPolynomial σ R) (i : ℕ) :
      ((DirectSum.decompose (homogeneousSubmodule σ R) φ i : MvPolynomial σ R)) =
        homogeneousComponent i φ :=
    decomposition.decompose'_apply φ i
  have h := DirectSum.coe_mul_apply_eq_sum_antidiagonal (homogeneousSubmodule σ R)
    (DirectSum.decompose (homogeneousSubmodule σ R) P)
    (DirectSum.decompose (homogeneousSubmodule σ R) Q) e
  rw [← DirectSum.decompose_mul] at h
  simpa only [key] using h

/-- If `P` is homogeneous of degree `r` and `d < r`, then `homogeneousComponent d (P * Q) = 0`. -/
theorem homogeneousComponent_mul_of_isHomogeneous_lt {P Q : MvPolynomial σ R} {r d : ℕ}
    (hP : P.IsHomogeneous r) (hdr : d < r) :
    homogeneousComponent d (P * Q) = 0 := by
  rw [← sum_homogeneousComponent Q, Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [homogeneousComponent_of_mem (hP.mul (homogeneousComponent_isHomogeneous i Q))]
  exact ite_eq_right (by omega)

/-- If `P` is homogeneous of degree `r` and `r ≤ d`, then
`homogeneousComponent d (P * Q) = P * homogeneousComponent (d - r) Q`. -/
theorem homogeneousComponent_mul_of_isHomogeneous_ge {P Q : MvPolynomial σ R} {r d : ℕ}
    (hP : P.IsHomogeneous r) (hrd : r ≤ d) :
    homogeneousComponent d (P * Q) = P * homogeneousComponent (d - r) Q := by
  nth_rw 1 [← sum_homogeneousComponent Q]
  rw [Finset.mul_sum, map_sum]
  have hterm : ∀ i ∈ Finset.range (Q.totalDegree + 1),
      homogeneousComponent d (P * homogeneousComponent i Q) =
        if d - r = i then P * homogeneousComponent i Q else 0 := by
    intro i _
    rw [homogeneousComponent_of_mem (hP.mul (homogeneousComponent_isHomogeneous i Q))]
    have hiff : d = r + i ↔ d - r = i := by omega
    simp only [hiff]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  split_ifs with hmem
  · rfl
  · rw [Finset.mem_range] at hmem
    rw [homogeneousComponent_eq_zero (d - r) Q (by omega), mul_zero]

/-- The degree-`k` homogeneous component of `∏ j : ι, (1 + g j)`, where each `g j` is
homogeneous of degree `1`, is the `k`-th elementary symmetric polynomial in the `g j`. -/
theorem homogeneousComponent_prod_one_add {ι : Type*} [Fintype ι]
    {g : ι → MvPolynomial σ R} (hg : ∀ j, (g j).IsHomogeneous 1) (k : ℕ) :
    homogeneousComponent k (∏ j : ι, (1 + g j)) = (Finset.univ.val.map g).esymm k := by
  classical
  have hexp : (∏ j : ι, (1 + g j)) = ∑ s ∈ Finset.univ.powerset, ∏ j ∈ s, g j := by
    have h1 : (∏ j : ι, (1 + g j)) = ∏ j : ι, (g j + 1) :=
      Finset.prod_congr rfl fun j _ => add_comm _ _
    rw [h1, Finset.prod_add]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp
  rw [hexp, map_sum, Finset.esymm_map_val]
  have hterm : ∀ s ∈ Finset.univ.powerset,
      homogeneousComponent k (∏ j ∈ s, g j) = if s.card = k then ∏ j ∈ s, g j else 0 := by
    intro s _
    have hs : (∏ j ∈ s, g j).IsHomogeneous s.card := by
      simpa using IsHomogeneous.prod s g (fun _ => 1) fun j _ => hg j
    rw [homogeneousComponent_of_mem hs]
    simp only [eq_comm]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.powersetCard_eq_filter]

end MvPolynomial
