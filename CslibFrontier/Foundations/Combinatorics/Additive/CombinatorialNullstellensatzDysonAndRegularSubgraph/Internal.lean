/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Finsupp.Weight

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Ring

/-!
# Shared Top-Degree Product Stability for Polynomial-Method Submodules

Internal Layer-A helpers shared privately by `AlonFurediAndPermanent` (to drop constant terms from
products of affine linear forms in Alon's Permanent Lemma) and `Dyson` (to strip forbidden
differences from the Dyson grid polynomial). Sibling modules import this module privately so
clients of `CombinatorialNullstellensatzDysonAndRegularSubgraph` do not see it in the public API.
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Combinatorics.CombinatorialNullstellensatz.Internal

open scoped BigOperators

universe u

private theorem coeff_mul_eq_zero_of_left_vanish {R : Type u} [CommRing R] {σ : Type*}
    {p q : MvPolynomial σ R} {d₁ d₂ : ℕ} (hq : q.totalDegree ≤ d₂)
    (hp : ∀ m : σ →₀ ℕ, d₁ ≤ m.degree → p.coeff m = 0)
    {m : σ →₀ ℕ} (hm : d₁ + d₂ ≤ m.degree) : (p * q).coeff m = 0 := by
  classical
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun uv huv => ?_
  by_cases hq0 : q.coeff uv.snd = 0
  · rw [hq0, mul_zero]
  · have hqdeg : uv.snd.degree ≤ d₂ := by
      rw [Finsupp.degree_apply]
      exact (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hq0)).trans hq
    have hsum : uv.fst.degree + uv.snd.degree = m.degree := by
      rw [← map_add, Finset.mem_antidiagonal.mp huv]
    rw [hp uv.fst (by omega), zero_mul]

/-- If `p x` and `q x` have total degree at most `d x` and agree on all coefficients of degree at
least `d x` for every `x ∈ s`, then `∏ x ∈ s, p x` and `∏ x ∈ s, q x` agree on all coefficients of
degree at least `∑ x ∈ s, d x`. -/
theorem coeff_prod_eq_of_top_degree_eq {R : Type u} [CommRing R] {ι σ : Type*}
    (s : Finset ι) (p q : ι → MvPolynomial σ R) (d : ι → ℕ)
    (hp : ∀ x ∈ s, (p x).totalDegree ≤ d x) (hq : ∀ x ∈ s, (q x).totalDegree ≤ d x)
    (hdiff : ∀ x ∈ s, ∀ m : σ →₀ ℕ, d x ≤ m.degree → (p x).coeff m = (q x).coeff m) :
    ∀ m : σ →₀ ℕ, (∑ x ∈ s, d x) ≤ m.degree →
      (∏ x ∈ s, p x).coeff m = (∏ x ∈ s, q x).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro m _
    rfl
  | @insert a t hat ih =>
    intro m hm
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    rw [Finset.sum_insert hat] at hm
    have hsplit : p a * (∏ x ∈ t, p x) - q a * (∏ x ∈ t, q x) =
        (p a - q a) * (∏ x ∈ t, p x) + (∏ x ∈ t, p x - ∏ x ∈ t, q x) * q a := by ring
    refine sub_eq_zero.mp ?_
    change (p a * ∏ x ∈ t, p x - q a * ∏ x ∈ t, q x).coeff m = 0
    rw [hsplit]
    simp only [AddMonoidAlgebra.coeff_add, add_apply]
    have hPt : (∏ x ∈ t, p x).totalDegree ≤ ∑ x ∈ t, d x :=
      (MvPolynomial.totalDegree_finsetProd t p).trans
        (Finset.sum_le_sum fun x hx => hp x (Finset.mem_insert_of_mem hx))
    have h1 : ((p a - q a) * ∏ x ∈ t, p x).coeff m = 0 :=
      coeff_mul_eq_zero_of_left_vanish hPt (fun k hk =>
        sub_eq_zero.mpr (hdiff a (Finset.mem_insert_self a t) k hk)) hm
    have h2 : ((∏ x ∈ t, p x - ∏ x ∈ t, q x) * q a).coeff m = 0 :=
      coeff_mul_eq_zero_of_left_vanish (hq a (Finset.mem_insert_self a t))
        (fun k hk => sub_eq_zero.mpr (ih
          (fun x hx => hp x (Finset.mem_insert_of_mem hx))
          (fun x hx => hq x (Finset.mem_insert_of_mem hx))
          (fun x hx => hdiff x (Finset.mem_insert_of_mem hx)) k hk))
        (by omega)
    rw [h1, h2, add_zero]

/-- Two multivariate polynomials whose difference has total degree strictly below `d` have equal
coefficients at every monomial of degree at least `d`. -/
theorem coeff_eq_of_totalDegree_sub_lt {R : Type u} [CommRing R] {σ : Type*}
    {p q : MvPolynomial σ R} {d : ℕ} (hdeg : (p - q).totalDegree < d)
    {m : σ →₀ ℕ} (hm : d ≤ m.degree) : p.coeff m = q.coeff m :=
  sub_eq_zero.mp <| MvPolynomial.coeff_eq_zero_of_totalDegree_lt (by
    rw [← Finsupp.degree_apply]
    exact hdeg.trans_le hm)

/-- On a finite index type `Fin n`, `d.degree` equals `∑ i : Fin n, d i`. -/
theorem finsupp_degree_eq_sum_univ {n : ℕ} (d : Fin n →₀ ℕ) :
    d.degree = ∑ i : Fin n, d i :=
  Finsupp.sum_fintype d (fun _ k => k) (fun _ => rfl)

end Cslib.Combinatorics.CombinatorialNullstellensatz.Internal
