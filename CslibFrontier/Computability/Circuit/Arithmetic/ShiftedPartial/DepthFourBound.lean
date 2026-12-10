/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Border
public import CslibFrontier.Computability.Circuit.Arithmetic.SigmaPi
public import CslibFrontier.Computability.Circuit.Arithmetic.ShiftedPartial.Basic
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shifted partial derivative upper bounds for sums of powers and depth-four formulas

This module proves characteristic-free upper bounds on the shifted partial derivative dimension
`shiftedPartialDim` for products and powers of bounded-degree polynomials, greedy factor grouping
at a fixed degree sum `D`, and unbounded-fan-in depth-four `ΣΠΣΠ^{[t]}` arithmetic formulas
(`SPFormula`) and their Laurent-series border approximations (`Approximates`)
[KayalSaptharishi2014], [Saptharishi2026Survey].

## Main definitions

* `Cslib.Circuits.Arithmetic.SPFormula.formalDegree`: syntactic formal degree of an `SPFormula`.
* `Cslib.Circuits.Arithmetic.SPFormula.HasBottomProdFanInLe`: predicate asserting that every
  product-depth-`1` product gate has fan-in at most `t`.

## Main results

* `Cslib.Circuits.Arithmetic.mvHasseDeriv_prod_mem_span`: generalized Hasse–Leibniz rule over a
  `Finset`.
* `Cslib.Circuits.Arithmetic.shiftedPartialDim_prod_le_min`,
  `Cslib.Circuits.Arithmetic.shiftedPartialDim_prod_le`: product-of-low-degree upper bound on
  `Γ_{k, ℓ}`.
* `Cslib.Circuits.Arithmetic.shiftedPartialDim_pow_le`,
  `Cslib.Circuits.Arithmetic.shiftedPartialDim_sum_pow_le`: Kayal's upper bound for powers and
  sums of powers of degree-`≤ t` polynomials.
* `Cslib.Circuits.Arithmetic.exists_grouped_prod_le_deg`: greedy factor grouping reducing factor
  count to at most `2 * D / (t + 1) + 1`.
* `Cslib.Circuits.Arithmetic.shiftedPartialDim_sum_prod_le`,
  `Cslib.Circuits.Arithmetic.shiftedPartialDim_sum_prod_deg_le`,
  `Cslib.Circuits.Arithmetic.SPFormula.border_shiftedPartialDim_le`, and
  `Cslib.Circuits.Arithmetic.SPFormula.shiftedPartialDim_le_depth4`:
  depth-four `ΣΠΣΠ^{[t]}` upper bounds for explicit formulas and border approximations.

## References

* [N. Kayal, R. Saptharishi, *A Selection of Lower Bounds for Arithmetic
  Circuits*][KayalSaptharishi2014]
* [R. Saptharishi, *A survey of lower bounds in arithmetic circuit
  complexity*][Saptharishi2026Survey]
-/

public section

namespace Cslib.Circuits.Arithmetic

open Finset MvPolynomial Cslib.Combinatorics.Kakeya
open scoped LaurentSeries

/-! ### 1. Generalized Hasse–Leibniz rule and product bounds -/

section ProductBounds

private theorem finset_sum_degree_eq {σ ι : Type*} (s : Finset ι) (β : ι → (σ →₀ ℕ)) :
    (∑ j ∈ s, β j).degree = ∑ j ∈ s, (β j).degree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, ih]

private theorem finsupp_eq_zero_of_degree_eq_zero {σ : Type*} {α : σ →₀ ℕ}
    (h : α.degree = 0) : α = 0 := by
  ext x
  rw [Finsupp.coe_zero, Pi.zero_apply]
  by_cases hx : x ∈ α.support
  · have hle : α x ≤ α.degree := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx
    omega
  · exact Finsupp.notMem_support_iff.mp hx

private theorem totalDegree_finset_prod_le {R : Type*} [CommSemiring R] {σ ι : Type*}
    (s : Finset ι) (g : ι → MvPolynomial σ R) :
    (∏ j ∈ s, g j).totalDegree ≤ ∑ j ∈ s, (g j).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

/-- **Generalized Hasse–Leibniz product rule**: `mvHasseDeriv α (∏ j ∈ s, Q j)` lies in the
`R`-span of `∏ j ∈ s, mvHasseDeriv (β j) (Q j)` over tuples `β` supported on `s` summing to `α`. -/
theorem mvHasseDeriv_prod_mem_span {R : Type*} [CommSemiring R] {σ ι : Type*}
    (s : Finset ι) (Q : ι → MvPolynomial σ R) (α : σ →₀ ℕ) :
    mvHasseDeriv α (∏ j ∈ s, Q j) ∈
      Submodule.span R
        ((fun β : ι → (σ →₀ ℕ) => ∏ j ∈ s, mvHasseDeriv (β j) (Q j)) ''
          { β : ι → (σ →₀ ℕ) | (∀ j ∉ s, β j = 0) ∧ ∑ j ∈ s, β j = α }) := by
  classical
  induction s using Finset.induction_on generalizing α with
  | empty =>
    by_cases hα : α = 0
    · subst hα
      simp only [Finset.prod_empty, mvHasseDeriv_zero_order]
      exact Submodule.subset_span ⟨fun _ => 0, ⟨fun _ _ => rfl, by simp⟩, by simp⟩
    · have hdeg : (1 : MvPolynomial σ R).totalDegree < α.sum (fun _ k => k) := by
        rw [MvPolynomial.totalDegree_one]
        by_contra h0
        exact hα (finsupp_eq_zero_of_degree_eq_zero (Nat.eq_zero_of_not_pos h0))
      rw [Finset.prod_empty, mvHasseDeriv_eq_zero_of_totalDegree_lt hdeg]
      exact Submodule.zero_mem _
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, mvHasseDeriv_mul]
    refine Submodule.sum_mem _ fun p hp => ?_
    replace hp : p.1 + p.2 = α := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    refine Submodule.span_induction
      (p := fun f _ => mvHasseDeriv p.1 (Q a) * f ∈ Submodule.span R _)
      ?_ (by rw [mul_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ hu hv => by rw [mul_add]; exact Submodule.add_mem _ hu hv)
      (fun c _ _ hu => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c hu) (ih p.2)
    rintro _ ⟨β, ⟨hβout, hβsum⟩, rfl⟩
    let β' : ι → (σ →₀ ℕ) := Function.update β a p.1
    have hβ'_out : ∀ j ∉ insert a s, β' j = 0 := fun j hj => by
      have hja : j ≠ a := fun h => hj (h ▸ Finset.mem_insert_self a s)
      have hjs : j ∉ s := fun h => hj (Finset.mem_insert_of_mem h)
      simp [β', Function.update_of_ne hja, hβout j hjs]
    have hβ'_sum : ∑ j ∈ insert a s, β' j = α := by
      have hrest : ∑ j ∈ s, β' j = ∑ j ∈ s, β j :=
        Finset.sum_congr rfl fun j hj =>
          Function.update_of_ne (fun (h : j = a) => ha (h ▸ hj)) p.1 β
      rw [Finset.sum_insert ha, hrest, hβsum]
      simp [β', hp]
    have hprod : ∏ j ∈ insert a s, mvHasseDeriv (β' j) (Q j) =
        mvHasseDeriv p.1 (Q a) * ∏ j ∈ s, mvHasseDeriv (β j) (Q j) := by
      have hrest : ∏ j ∈ s, mvHasseDeriv (β' j) (Q j) = ∏ j ∈ s, mvHasseDeriv (β j) (Q j) :=
        Finset.prod_congr rfl fun j hj => by
          rw [show β' j = β j from Function.update_of_ne (fun (h : j = a) => ha (h ▸ hj)) p.1 β]
      rw [Finset.prod_insert ha, hrest]
      simp [β']
    rw [← hprod]
    exact Submodule.subset_span ⟨β', ⟨hβ'_out, hβ'_sum⟩, rfl⟩

private theorem product_generator_span {F : Type*} [Field F] {σ : Type*} [Fintype σ]
    [DecidableEq σ] {a t : ℕ} {Q : Fin a → MvPolynomial σ F}
    (hQ : ∀ j : Fin a, (Q j).totalDegree ≤ t) (k ℓ : ℕ)
    (α γ : σ →₀ ℕ) (hα : α.degree = k) (hγ : γ.degree ≤ ℓ)
    (β : Fin a → (σ →₀ ℕ)) (hβsum : ∑ j : Fin a, β j = α) :
    MvPolynomial.monomial γ (1 : F) * ∏ j : Fin a, mvHasseDeriv (β j) (Q j) ∈
      Submodule.span F
        (Set.range fun p :
            ((Finset.univ : Finset (Fin a)).powersetCard (min a k) ×
              ((Finset.range (ℓ + k * (t - 1) + 1)).biUnion
                ((Finset.univ : Finset σ).finsuppAntidiag ·))) =>
          MvPolynomial.monomial p.2.val (1 : F) *
            ∏ j ∈ (Finset.univ : Finset (Fin a)) \ p.1.val, Q j) := by
  classical
  let r := min a k
  let M := ℓ + k * (t - 1)
  let S₀ : Finset (Fin a) := Finset.univ.filter fun j => β j ≠ 0
  have hS₀_k : S₀.card ≤ k := by
    calc
      S₀.card = ∑ _j ∈ S₀, 1 := by simp
      _ ≤ ∑ j ∈ S₀, (β j).degree := Finset.sum_le_sum fun j hj => by
          by_contra h0
          exact (Finset.mem_filter.mp hj).2 (finsupp_eq_zero_of_degree_eq_zero (by omega))
      _ ≤ ∑ j : Fin a, (β j).degree := Finset.sum_le_sum_of_subset (Finset.subset_univ S₀)
      _ = k := by rw [← finset_sum_degree_eq Finset.univ β, hβsum, hα]
  obtain ⟨S, hS₀S, hScard⟩ := Finset.exists_superset_card_eq
    (le_min ((Finset.card_le_univ S₀).trans_eq (Fintype.card_fin a)) hS₀_k)
    (by rw [Fintype.card_fin a]; exact min_le_left a k)
  have hβ_out : ∀ j ∈ (Finset.univ : Finset (Fin a)) \ S, β j = 0 := fun j hj => by
    by_contra hne
    exact (Finset.mem_sdiff.mp hj).2 (hS₀S (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩))
  have hsplit : ∏ j : Fin a, mvHasseDeriv (β j) (Q j) =
      (∏ j ∈ S, mvHasseDeriv (β j) (Q j)) * ∏ j ∈ (Finset.univ : Finset (Fin a)) \ S, Q j := by
    rw [← Finset.prod_sdiff (Finset.subset_univ S), mul_comm]
    exact congrArg _ (Finset.prod_congr rfl fun j hj => by
      rw [hβ_out j hj, mvHasseDeriv_zero_order])
  rw [hsplit, ← mul_assoc]
  let H : MvPolynomial σ F := MvPolynomial.monomial γ (1 : F) * ∏ j ∈ S, mvHasseDeriv (β j) (Q j)
  change H * ∏ j ∈ (Finset.univ : Finset (Fin a)) \ S, Q j ∈ _
  by_cases hkill : ∃ j ∈ S, (Q j).totalDegree < (β j).degree
  · obtain ⟨j, hjS, hjlt⟩ := hkill
    have hH0 : H = 0 := by
      dsimp only [H]
      rw [Finset.prod_eq_zero hjS (mvHasseDeriv_eq_zero_of_totalDegree_lt hjlt), mul_zero]
    rw [hH0, zero_mul]
    exact Submodule.zero_mem _
  · push Not at hkill
    have hβ_sum_S : ∑ j ∈ S, (β j).degree = k := by
      have htot := Finset.sum_sdiff (Finset.subset_univ S) (f := fun j => (β j).degree)
      have hrest : ∑ j ∈ (Finset.univ : Finset (Fin a)) \ S, (β j).degree = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [hβ_out j hj, map_zero]
      rw [hrest, zero_add] at htot
      rw [htot, ← finset_sum_degree_eq Finset.univ β, hβsum, hα]
    have hsum_add : ∑ j ∈ S, (t - (β j).degree) + k = r * t := by
      calc
        ∑ j ∈ S, (t - (β j).degree) + k = ∑ j ∈ S, ((t - (β j).degree) + (β j).degree) := by
            rw [← hβ_sum_S, ← Finset.sum_add_distrib]
        _ = ∑ _j ∈ S, t :=
            Finset.sum_congr rfl fun j hj => Nat.sub_add_cancel ((hkill j hj).trans (hQ j))
        _ = r * t := by rw [Finset.sum_const, smul_eq_mul, hScard]
    have hHdeg : H.totalDegree ≤ M := by
      have hγdeg : (MvPolynomial.monomial γ (1 : F)).totalDegree ≤ ℓ := by
        rw [MvPolynomial.totalDegree_monomial _ one_ne_zero]; exact hγ
      have hPdeg : (∏ j ∈ S, mvHasseDeriv (β j) (Q j)).totalDegree ≤
          ∑ j ∈ S, (t - (β j).degree) :=
        (totalDegree_finset_prod_le S _).trans (Finset.sum_le_sum fun j _ =>
          (totalDegree_mvHasseDeriv_le (β j) (Q j)).trans (Nat.sub_le_sub_right (hQ j) _))
      have hrt : r * t ≤ k * t := Nat.mul_le_mul_right t (min_le_right a k)
      have hkt : k * t - k = k * (t - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
      have hmul_deg : H.totalDegree ≤ (MvPolynomial.monomial γ (1 : F)).totalDegree +
          (∏ j ∈ S, mvHasseDeriv (β j) (Q j)).totalDegree := MvPolynomial.totalDegree_mul _ _
      omega
    have hHsum : H = ∑ δ ∈ H.support, H.coeff δ • MvPolynomial.monomial δ (1 : F) := by
      conv_lhs => rw [H.as_sum]
      exact Finset.sum_congr rfl fun δ _ => by rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hHsum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun δ hδ => ?_
    rw [smul_mul_assoc]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have hδdeg : δ.degree ≤ M := (MvPolynomial.le_totalDegree hδ).trans hHdeg
    exact ⟨(⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩⟩,
      ⟨δ, Finset.mem_biUnion.mpr ⟨δ.degree, Finset.mem_range.mpr (Nat.lt_succ_of_le hδdeg),
        Finset.mem_finsuppAntidiag.mpr ⟨by rw [← Finsupp.degree_eq_sum], Finset.subset_univ _⟩⟩⟩),
      rfl⟩

/-- **Product-of-low-degree upper bound on `Γ_{k, ℓ}`**: if `Q₀, …, Q_{a-1} ∈ F[σ]` each have
total degree at most `t`, then
`Γ_{k, ℓ}(∏ j, Q j) ≤ choose a (min a k) * choose (|σ| + ℓ + k * (t - 1)) |σ|`. -/
theorem shiftedPartialDim_prod_le_min {F : Type*} [Field F] {σ : Type*} [Fintype σ]
    {a t : ℕ} {Q : Fin a → MvPolynomial σ F} (hQ : ∀ j : Fin a, (Q j).totalDegree ≤ t)
    (k ℓ : ℕ) :
    shiftedPartialDim F k ℓ (∏ j : Fin a, Q j) ≤
      Nat.choose a (min a k) *
        Nat.choose (Fintype.card σ + (ℓ + k * (t - 1))) (Fintype.card σ) := by
  classical
  rcases Nat.eq_zero_or_pos t with rfl | _
  · have hdeg0 : (∏ j : Fin a, Q j).totalDegree = 0 := by
      have hle := (totalDegree_finset_prod_le Finset.univ Q).trans
        (Finset.sum_le_sum fun j _ => hQ j)
      simpa using hle
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa [hdeg0] using shiftedPartialDim_le_card_monomials (F := F) 0 ℓ (∏ j : Fin a, Q j)
    · rw [shiftedPartialDim_eq_zero_of_totalDegree_lt (by omega)]
      exact Nat.zero_le _
  · let r := min a k
    let M := ℓ + k * (t - 1)
    let Sset := (Finset.univ : Finset (Fin a)).powersetCard r
    let Dset := (Finset.range (M + 1)).biUnion ((Finset.univ : Finset σ).finsuppAntidiag ·)
    let g : Sset × Dset → MvPolynomial σ F := fun p =>
      MvPolynomial.monomial p.2.val (1 : F) * ∏ j ∈ (Finset.univ : Finset (Fin a)) \ p.1.val, Q j
    let G : Finset (MvPolynomial σ F) := Finset.univ.image g
    have hsub : shiftedPartialSpace F k ℓ (∏ j : Fin a, Q j) ≤
        Submodule.span F (G : Set (MvPolynomial σ F)) := by
      rw [shiftedPartialSpace, Submodule.span_le]
      rintro _ ⟨α, γ, hα, hγ, rfl⟩
      refine Submodule.span_induction
        (p := fun f _ =>
          MvPolynomial.monomial γ (1 : F) * f ∈ Submodule.span F (G : Set (MvPolynomial σ F)))
        ?_ (by rw [mul_zero]; exact Submodule.zero_mem _)
        (fun _ _ _ _ hu hv => by rw [mul_add]; exact Submodule.add_mem _ hu hv)
        (fun c _ _ hu => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c hu)
        (mvHasseDeriv_prod_mem_span (Finset.univ : Finset (Fin a)) Q α)
      rintro _ ⟨β, ⟨_, hβsum⟩, rfl⟩
      simpa [G] using product_generator_span hQ k ℓ α γ hα hγ β hβsum
    calc
      shiftedPartialDim F k ℓ (∏ j : Fin a, Q j)
        ≤ Module.finrank F (Submodule.span F (G : Set (MvPolynomial σ F))) :=
          Submodule.finrank_mono hsub
      _ ≤ G.card := by simpa using finrank_span_le_card (R := F) (G : Set (MvPolynomial σ F))
      _ ≤ Fintype.card (Sset × Dset) := by
          simpa [G, Fintype.card_coe] using Finset.card_image_le (s := Finset.univ) (f := g)
      _ = Nat.choose a r * Nat.choose (Fintype.card σ + M) (Fintype.card σ) := by
          rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
            Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            card_biUnion_finsuppAntidiag]

/-- Product-of-low-degree upper bound on `Γ_{k, ℓ}` when `k ≤ a`. -/
theorem shiftedPartialDim_prod_le {F : Type*} [Field F] {σ : Type*} [Fintype σ]
    {a t : ℕ} {Q : Fin a → MvPolynomial σ F} (hQ : ∀ j : Fin a, (Q j).totalDegree ≤ t)
    {k : ℕ} (hk : k ≤ a) (ℓ : ℕ) :
    shiftedPartialDim F k ℓ (∏ j : Fin a, Q j) ≤
      Nat.choose a k *
        Nat.choose (Fintype.card σ + (ℓ + k * (t - 1))) (Fintype.card σ) := by
  simpa [min_eq_right hk] using shiftedPartialDim_prod_le_min hQ k ℓ

end ProductBounds

/-! ### 2. Kayal's power and sum-of-powers upper bounds -/

section PowerBounds

/-- **Kayal's power upper bound**: for any `Q ∈ F[σ]` of total degree at most `t` and any
`m, k, ℓ ∈ ℕ`, `Γ_{k, ℓ}(Q^m) ≤ choose (|σ| + ℓ + k * (t - 1)) |σ|`. -/
theorem shiftedPartialDim_pow_le {F : Type*} [Field F] {σ : Type*} [Fintype σ]
    {t : ℕ} {Q : MvPolynomial σ F} (hQ : Q.totalDegree ≤ t) (m k ℓ : ℕ) :
    shiftedPartialDim F k ℓ (Q ^ m) ≤
      Nat.choose (Fintype.card σ + (ℓ + k * (t - 1))) (Fintype.card σ) := by
  classical
  rcases Nat.eq_zero_or_pos t with rfl | _
  · have hdeg0 : (Q ^ m).totalDegree = 0 := by
      have hle := (MvPolynomial.totalDegree_pow Q m).trans (Nat.mul_le_mul_left m hQ)
      omega
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa [hdeg0] using shiftedPartialDim_le_card_monomials (F := F) 0 ℓ (Q ^ m)
    · rw [shiftedPartialDim_eq_zero_of_totalDegree_lt (by omega)]
      exact Nat.zero_le _
  · let r := min m k
    let M := ℓ + k * (t - 1)
    let Dset := (Finset.range (M + 1)).biUnion ((Finset.univ : Finset σ).finsuppAntidiag ·)
    let g : Dset → MvPolynomial σ F := fun δ => MvPolynomial.monomial δ.val (1 : F) * Q ^ (m - r)
    let G : Finset (MvPolynomial σ F) := Finset.univ.image g
    have hQm : Q ^ m = ∏ _j : Fin m, Q := by simp
    have hsub : shiftedPartialSpace F k ℓ (Q ^ m) ≤
        Submodule.span F (G : Set (MvPolynomial σ F)) := by
      rw [hQm, shiftedPartialSpace, Submodule.span_le]
      rintro _ ⟨α, γ, hα, hγ, rfl⟩
      refine Submodule.span_induction
        (p := fun f _ =>
          MvPolynomial.monomial γ (1 : F) * f ∈ Submodule.span F (G : Set (MvPolynomial σ F)))
        ?_ (by rw [mul_zero]; exact Submodule.zero_mem _)
        (fun _ _ _ _ hu hv => by rw [mul_add]; exact Submodule.add_mem _ hu hv)
        (fun c _ _ hu => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c hu)
        (mvHasseDeriv_prod_mem_span (Finset.univ : Finset (Fin m)) (fun _ => Q) α)
      rintro _ ⟨β, ⟨_, hβsum⟩, rfl⟩
      have hmem_prod := product_generator_span (fun _ : Fin m => hQ) k ℓ α γ hα hγ β hβsum
      refine (Submodule.span_le.mpr ?_) hmem_prod
      rintro _ ⟨⟨S, δ⟩, rfl⟩
      have hpow : ∏ _j ∈ (Finset.univ : Finset (Fin m)) \ S.val, Q = Q ^ (m - r) := by
        rw [Finset.prod_const, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
          Fintype.card_fin, (Finset.mem_powersetCard.mp S.property).2]
      refine Submodule.subset_span ?_
      simp only [G, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
      exact ⟨δ, by dsimp [g]; rw [hpow]⟩
    calc
      shiftedPartialDim F k ℓ (Q ^ m)
        ≤ Module.finrank F (Submodule.span F (G : Set (MvPolynomial σ F))) :=
          Submodule.finrank_mono hsub
      _ ≤ G.card := by simpa using finrank_span_le_card (R := F) (G : Set (MvPolynomial σ F))
      _ ≤ Fintype.card Dset := by
          simpa [G, Fintype.card_coe] using Finset.card_image_le (s := Finset.univ) (f := g)
      _ = Nat.choose (Fintype.card σ + M) (Fintype.card σ) := by
          rw [Fintype.card_coe, card_biUnion_finsuppAntidiag]

/-- **Kayal's sum-of-powers upper bound**:
`Γ_{k, ℓ}(∑ i ∈ s, c i • Q i ^ m i) ≤ s.card * choose (|σ| + ℓ + k * (t - 1)) |σ|`. -/
theorem shiftedPartialDim_sum_pow_le {F : Type*} [Field F] {σ : Type*} [Fintype σ]
    {ι : Type*} (s : Finset ι) (c : ι → F) (Q : ι → MvPolynomial σ F) (m : ι → ℕ)
    {t : ℕ} (hQ : ∀ i ∈ s, (Q i).totalDegree ≤ t) (k ℓ : ℕ) :
    shiftedPartialDim F k ℓ (∑ i ∈ s, c i • Q i ^ m i) ≤
      s.card * Nat.choose (Fintype.card σ + (ℓ + k * (t - 1))) (Fintype.card σ) := by
  calc
    shiftedPartialDim F k ℓ (∑ i ∈ s, c i • Q i ^ m i)
      ≤ ∑ i ∈ s, shiftedPartialDim F k ℓ (c i • Q i ^ m i) := shiftedPartialDim_sum_le s k ℓ _
    _ ≤ ∑ i ∈ s, shiftedPartialDim F k ℓ (Q i ^ m i) :=
        Finset.sum_le_sum fun i _ => Submodule.finrank_mono (shiftedPartialSpace_smul_le k ℓ _ _)
    _ ≤ ∑ _i ∈ s, Nat.choose (Fintype.card σ + (ℓ + k * (t - 1))) (Fintype.card σ) :=
        Finset.sum_le_sum fun i hi => shiftedPartialDim_pow_le (hQ i hi) (m i) k ℓ
    _ = s.card * Nat.choose (Fintype.card σ + (ℓ + k * (t - 1))) (Fintype.card σ) := by
        simp [Finset.sum_const]

end PowerBounds

/-! ### 3. Greedy factor grouping and sum-of-products bounds -/

section GreedyGrouping

private theorem list_split_two {α : Type*} (L : List α) {i j : ℕ}
    (hj : j < L.length) (hij : i < j) :
    L = L.take i ++ L[i] :: ((L.drop (i + 1)).take (j - i - 1)) ++ L[j] :: L.drop (j + 1) := by
  have hi_take : i < (L.take j).length := by rw [List.length_take, min_eq_left hj.le]; exact hij
  have htake_j : L.take j = L.take i ++ L[i] :: (L.drop (i + 1)).take (j - i - 1) := by
    conv_lhs => rw [← List.take_append_drop i (L.take j)]
    rw [List.take_take, min_eq_left hij.le, ← List.cons_getElem_drop_succ (h := hi_take),
      List.getElem_take, List.drop_take, show j - (i + 1) = j - i - 1 by omega]
  rw [← htake_j, List.cons_getElem_drop_succ, List.take_append_drop]

/-- **Greedy factor grouping**: given `t ≥ 1` and a list `L` of polynomials of degree `≤ t`
with degree sum `≤ D`, greedily merging pairs whose degree sum is `≤ t` yields `L'` with
`L'.prod = L.prod`, every element of degree `≤ t`, and `L'.length ≤ 2 * D / (t + 1) + 1`. -/
theorem exists_grouped_prod_le_deg {R : Type*} [CommSemiring R] {σ : Type*}
    {t D : ℕ} (ht : 1 ≤ t) (L : List (MvPolynomial σ R))
    (hL : ∀ Q ∈ L, Q.totalDegree ≤ t)
    (hD : (L.map MvPolynomial.totalDegree).sum ≤ D) :
    ∃ L' : List (MvPolynomial σ R),
      L'.prod = L.prod ∧
      (∀ Q ∈ L', Q.totalDegree ≤ t) ∧
      L'.length ≤ 2 * D / (t + 1) + 1 := by
  classical
  by_cases hpair : L.Pairwise fun a b => t < a.totalDegree + b.totalDegree
  · by_cases hlen : L.length ≤ 1
    · exact ⟨L, rfl, hL, hlen.trans (Nat.le_add_left 1 _)⟩
    · have hne : ∀ (i j : Fin L.length), i ≠ j →
          t + 1 ≤ L[i.val].totalDegree + L[j.val].totalDegree := fun i j hij => by
        rcases lt_or_gt_of_ne hij with hlt | hlt
        · exact List.pairwise_iff_getElem.mp hpair i j i.isLt j.isLt hlt
        · rw [add_comm L[i.val].totalDegree]
          exact List.pairwise_iff_getElem.mp hpair j i j.isLt i.isLt hlt
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin L.length,
          ∀ j ∈ (Finset.univ : Finset (Fin L.length)).erase i₀,
            t + 1 ≤ 2 * L[j.val].totalDegree := by
        by_cases hex : ∃ i₀ : Fin L.length, L[i₀.val].totalDegree ≤ t / 2
        · obtain ⟨i₀, hi₀⟩ := hex
          refine ⟨i₀, fun j hj => ?_⟩
          have := hne j i₀ (Finset.ne_of_mem_erase hj)
          omega
        · push Not at hex
          refine ⟨⟨0, by omega⟩, fun j _ => ?_⟩
          have := hex j
          omega
      have hsum_fin : ∑ j : Fin L.length, L[j.val].totalDegree =
          (L.map MvPolynomial.totalDegree).sum := by
        rw [← List.sum_ofFn]
        congr 1
        exact List.ext_getElem (by simp) (by simp)
      have hmul : (L.length - 1) * (t + 1) ≤ 2 * D := by
        calc
          (L.length - 1) * (t + 1)
            = ∑ _j ∈ (Finset.univ : Finset (Fin L.length)).erase i₀, (t + 1) := by
              rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
                Finset.card_univ, Fintype.card_fin]
          _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin L.length)).erase i₀, 2 * L[j.val].totalDegree :=
              Finset.sum_le_sum hi₀
          _ ≤ ∑ j : Fin L.length, 2 * L[j.val].totalDegree :=
              Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
          _ = 2 * (L.map MvPolynomial.totalDegree).sum := by rw [← Finset.mul_sum, hsum_fin]
          _ ≤ 2 * D := Nat.mul_le_mul_left 2 hD
      have hdiv : L.length - 1 ≤ 2 * D / (t + 1) :=
        (Nat.le_div_iff_mul_le (by omega)).mpr hmul
      exact ⟨L, rfl, hL, by omega⟩
  · rw [List.pairwise_iff_getElem] at hpair
    push Not at hpair
    obtain ⟨i, j, _, hj, hij, hdeg_ij⟩ := hpair
    let a := L[i]
    let b := L[j]
    let pre := L.take i
    let mid := (L.drop (i + 1)).take (j - i - 1)
    let post := L.drop (j + 1)
    have hsplit : L = pre ++ a :: mid ++ b :: post := list_split_two L hj hij
    let L₁ : List (MvPolynomial σ R) := (a * b) :: (pre ++ mid ++ post)
    have hlen₁ : L₁.length < L.length := by
      have hlenL : L.length = pre.length + mid.length + post.length + 2 := by
        conv_lhs => rw [hsplit]
        simp only [List.length_append, List.length_cons]
        omega
      simp only [L₁, List.length_cons, List.length_append]
      omega
    have hL₁_deg : ∀ Q ∈ L₁, Q.totalDegree ≤ t := fun Q hQ => by
      simp only [L₁, List.mem_cons, List.mem_append] at hQ
      rcases hQ with rfl | hrest
      · exact (MvPolynomial.totalDegree_mul a b).trans hdeg_ij
      · refine hL Q (hsplit ▸ ?_)
        simp only [List.mem_append, List.mem_cons]
        tauto
    have hL₁_sum : (L₁.map MvPolynomial.totalDegree).sum ≤ D := by
      have hsum_split : (L.map MvPolynomial.totalDegree).sum =
          (pre.map MvPolynomial.totalDegree).sum + a.totalDegree +
          (mid.map MvPolynomial.totalDegree).sum + b.totalDegree +
          (post.map MvPolynomial.totalDegree).sum := by
        conv_lhs => rw [hsplit]
        simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
        omega
      have hab := MvPolynomial.totalDegree_mul a b
      simp only [L₁, List.map_cons, List.map_append, List.sum_cons, List.sum_append]
      omega
    obtain ⟨L', hL'prod, hL'deg, hL'len⟩ := exists_grouped_prod_le_deg ht L₁ hL₁_deg hL₁_sum
    refine ⟨L', ?_, hL'deg, hL'len⟩
    rw [hL'prod, hsplit]
    simp only [L₁, List.prod_cons, List.prod_append]
    ac_rfl
termination_by L.length

/-- **Sum-of-products shifted partial derivative bound** with uniform factor-count bound `a`. -/
theorem shiftedPartialDim_sum_prod_le {F : Type*} [Field F] {σ : Type*} [Fintype σ]
    {ι : Type*} (s : Finset ι) (c : ι → F) (L : ι → List (MvPolynomial σ F))
    {a t k : ℕ} (ha : ∀ i ∈ s, (L i).length ≤ a)
    (hdeg : ∀ i ∈ s, ∀ Q ∈ L i, Q.totalDegree ≤ t) (hk : k ≤ a) (ℓ : ℕ) :
    shiftedPartialDim F k ℓ (∑ i ∈ s, c i • (L i).prod) ≤
      s.card * Nat.choose a k *
        Nat.choose (Fintype.card σ + (ℓ + k * (t - 1))) (Fintype.card σ) := by
  calc
    shiftedPartialDim F k ℓ (∑ i ∈ s, c i • (L i).prod)
      ≤ ∑ i ∈ s, shiftedPartialDim F k ℓ (c i • (L i).prod) := shiftedPartialDim_sum_le s k ℓ _
    _ ≤ ∑ i ∈ s, shiftedPartialDim F k ℓ (L i).prod :=
        Finset.sum_le_sum fun i _ => Submodule.finrank_mono (shiftedPartialSpace_smul_le k ℓ _ _)
    _ ≤ ∑ _i ∈ s, Nat.choose a k *
          Nat.choose (Fintype.card σ + (ℓ + k * (t - 1))) (Fintype.card σ) := by
        refine Finset.sum_le_sum fun i hi => ?_
        let L' : List (MvPolynomial σ F) := L i ++ List.replicate (a - (L i).length) 1
        have hlen : L'.length = a := by
          have := ha i hi
          simp only [L', List.length_append, List.length_replicate]
          omega
        have hprod : (L i).prod = ∏ j : Fin a, L'[j.val] := by
          have h1 : (L i).prod = L'.prod := by simp [L', List.prod_append, List.prod_replicate]
          rw [h1, ← Fin.prod_univ_getElem L']
          exact Fintype.prod_equiv (finCongr hlen) _ _ fun _ => rfl
        have hdeg' : ∀ j : Fin a, L'[j.val].totalDegree ≤ t := fun j => by
          have hjmem : L'[j.val] ∈ L' := List.getElem_mem _
          simp only [L', List.mem_append, List.mem_replicate] at hjmem
          rcases hjmem with hmem | ⟨_, heq⟩
          · exact hdeg i hi _ hmem
          · rw [heq]; simp
        rw [hprod]
        exact shiftedPartialDim_prod_le hdeg' hk ℓ
    _ = s.card * Nat.choose a k *
          Nat.choose (Fintype.card σ + (ℓ + k * (t - 1))) (Fintype.card σ) := by
        simp [Finset.sum_const, mul_assoc]

/-- **Sum-of-products shifted partial derivative bound** via greedy grouping at degree sum `D`. -/
theorem shiftedPartialDim_sum_prod_deg_le {F : Type*} [Field F] {σ : Type*} [Fintype σ]
    {ι : Type*} (s : Finset ι) (c : ι → F) (L : ι → List (MvPolynomial σ F))
    {D t k : ℕ} (ht : 1 ≤ t) (hdeg : ∀ i ∈ s, ∀ Q ∈ L i, Q.totalDegree ≤ t)
    (hD : ∀ i ∈ s, ((L i).map MvPolynomial.totalDegree).sum ≤ D)
    (hk : k ≤ 2 * D / (t + 1) + 1) (ℓ : ℕ) :
    shiftedPartialDim F k ℓ (∑ i ∈ s, c i • (L i).prod) ≤
      s.card * Nat.choose (2 * D / (t + 1) + 1) k *
        Nat.choose (Fintype.card σ + (ℓ + k * (t - 1))) (Fintype.card σ) := by
  classical
  have hgrp : ∀ i : ι, ∃ L' : List (MvPolynomial σ F),
      (i ∈ s → L'.prod = (L i).prod ∧ (∀ Q ∈ L', Q.totalDegree ≤ t) ∧
        L'.length ≤ 2 * D / (t + 1) + 1) := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨L', h1, h2, h3⟩ := exists_grouped_prod_le_deg ht (L i) (hdeg i hi) (hD i hi)
      exact ⟨L', fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨[], fun h => False.elim (hi h)⟩
  choose L' hL' using hgrp
  have hsum_eq : (∑ i ∈ s, c i • (L i).prod) = ∑ i ∈ s, c i • (L' i).prod :=
    Finset.sum_congr rfl fun i hi => by rw [(hL' i hi).1]
  rw [hsum_eq]
  exact shiftedPartialDim_sum_prod_le s c L' (fun i hi => (hL' i hi).2.2)
    (fun i hi => (hL' i hi).2.1) hk ℓ

end GreedyGrouping

/-! ### 4. Depth-four `SPFormula` and border approximation bounds -/

namespace SPFormula

open Cslib.Circuits

/-- Syntactic formal degree of an unbounded-fan-in `SPFormula`: `1` at input variables, `0` at
constants, maximum over children at sum gates, and sum over children at product gates. -/
@[expose] def formalDegree {K : Type*} {n : ℕ} : SPFormula K n → ℕ
  | .input _ => 1
  | .gate (.const _) _ => 0
  | .gate (.add m _) G => (Finset.univ : Finset (Fin m)).sup fun j => formalDegree (G j)
  | .gate (.mul m) G => ∑ j : Fin m, formalDegree (G j)

/-- Predicate asserting that every product-depth-`1` product gate inside `F` has arity at most
`t`. -/
@[expose] def HasBottomProdFanInLe {K : Type*} {n : ℕ} (t : ℕ) : SPFormula K n → Prop
  | .input _ => True
  | .gate (.const _) _ => True
  | .gate (.add _ _) G => ∀ j, HasBottomProdFanInLe t (G j)
  | .gate (.mul m) G =>
      ((SPFormula.mul G).productDepth = 1 → m ≤ t) ∧ ∀ j, HasBottomProdFanInLe t (G j)

/-- Total degree of the polynomial computed by an `SPFormula` is at most its `formalDegree`. -/
theorem totalDegree_polynomial_le_formalDegree {K : Type*} [CommSemiring K]
    {n : ℕ} (F : SPFormula K n) :
    (SPFormula.polynomial F).totalDegree ≤ formalDegree F := by
  induction F with
  | input i => exact MvPolynomial.totalDegree_X_le i
  | gate op G ih =>
    cases op with
    | const a =>
      have hEq : Formula.gate (SigmaPiOp.const a) G = SPFormula.const a := by
        congr 1; funext j; exact Fin.elim0 j
      rw [hEq]
      simp [formalDegree]
    | add m c =>
      change (SPFormula.add c G).polynomial.totalDegree ≤ formalDegree (SPFormula.add c G)
      total_degree [SPFormula.polynomial_add]
      exact Finset.le_sup (f := fun j => formalDegree (G j)) (Finset.mem_univ ‹_›)
    | mul m =>
      change (SPFormula.mul G).polynomial.totalDegree ≤ formalDegree (SPFormula.mul G)
      total_degree [SPFormula.polynomial_mul]

private theorem formalDegree_le_one_of_productDepth_zero {K : Type*} {n : ℕ} :
    ∀ (F : SPFormula K n), SPFormula.productDepth F = 0 → formalDegree F ≤ 1
  | .input _, _ => le_rfl
  | .gate (.const _) _, _ => Nat.zero_le 1
  | .gate (.add _ c) G, hd => by
    change (SPFormula.add c G).productDepth = 0 at hd
    refine Finset.sup_le fun j _ => ?_
    have hle : SPFormula.productDepth (G j) ≤ (SPFormula.add c G).productDepth := by
      rw [SPFormula.productDepth_add]
      exact Finset.le_sup (f := fun i => SPFormula.productDepth (G i)) (Finset.mem_univ j)
    exact formalDegree_le_one_of_productDepth_zero (G j) (by omega)
  | .gate (.mul _) G, hd => by
    change (SPFormula.mul G).productDepth = 0 at hd
    rw [SPFormula.productDepth_mul] at hd
    omega

private theorem formalDegree_le_of_productDepth_le_one {K : Type*} {n t : ℕ} (ht : 1 ≤ t) :
    ∀ (F : SPFormula K n), SPFormula.productDepth F ≤ 1 →
      HasBottomProdFanInLe t F → formalDegree F ≤ t
  | .input _, _, _ => ht
  | .gate (.const _) _, _, _ => Nat.zero_le t
  | .gate (.add _ c) G, hd, hf => by
    refine Finset.sup_le fun j _ => ?_
    have hj1 : SPFormula.productDepth (G j) ≤ 1 :=
      le_trans (Finset.le_sup (f := fun i => SPFormula.productDepth (G i)) (Finset.mem_univ j)) hd
    exact formalDegree_le_of_productDepth_le_one ht (G j) hj1 (hf j)
  | .gate (.mul m) G, hd, hf => by
    change (SPFormula.mul G).productDepth ≤ 1 at hd
    have hge1 : 1 ≤ (SPFormula.mul G).productDepth := by rw [SPFormula.productDepth_mul]; omega
    have hm : m ≤ t := hf.1 (le_antisymm hd hge1)
    have hchild0 : ∀ j : Fin m, SPFormula.productDepth (G j) = 0 := fun j => by
      have hle : SPFormula.productDepth (G j) + 1 ≤ (SPFormula.mul G).productDepth := by
        rw [SPFormula.productDepth_mul]
        exact Nat.add_le_add_right
          (Finset.le_sup (f := fun i => SPFormula.productDepth (G i)) (Finset.mem_univ j)) 1
      omega
    calc
      ∑ j : Fin m, formalDegree (G j)
        ≤ ∑ _j : Fin m, 1 :=
          Finset.sum_le_sum fun j _ => formalDegree_le_one_of_productDepth_zero (G j) (hchild0 j)
      _ = m := by simp
      _ ≤ t := hm

/-- Every `SPFormula` of product-depth at most `2` and bottom product fan-in at most `t ≥ 1`
computes a sum of at most `F.nodeCount` scalar-weighted products of polynomials of degree `≤ t`,
whose degree sums are at most `F.formalDegree`. -/
theorem exists_sum_prod_of_productDepth_le_two {K : Type*} [CommSemiring K]
    {n t : ℕ} (ht : 1 ≤ t) :
    ∀ (F : SPFormula K n), SPFormula.productDepth F ≤ 2 → HasBottomProdFanInLe t F →
      ∃ (N : ℕ) (c : Fin N → K) (L : Fin N → List (MvPolynomial (Fin n) K)),
        N ≤ F.nodeCount ∧
        SPFormula.polynomial F = ∑ i : Fin N, c i • (L i).prod ∧
        (∀ i : Fin N, ∀ Q ∈ L i, Q.totalDegree ≤ t) ∧
        (∀ i : Fin N, ((L i).map MvPolynomial.totalDegree).sum ≤ formalDegree F)
  | .input idx, _, _ => by
    refine ⟨1, fun _ => 1, fun _ => [MvPolynomial.X idx], by simp, by simp, ?_, ?_⟩
    · intro _ Q hQ
      simp only [List.mem_singleton] at hQ
      subst hQ
      exact (MvPolynomial.totalDegree_X_le idx).trans ht
    · intro _
      simpa [formalDegree] using MvPolynomial.totalDegree_X_le (R := K) idx
  | .gate (.const x) G, _, _ => by
    have hEq : Formula.gate (SigmaPiOp.const x) G = SPFormula.const x := by
      congr 1; funext j; exact Fin.elim0 j
    refine ⟨1, fun _ => x, fun _ => [], by rw [hEq]; simp, ?_, by simp, by simp⟩
    rw [hEq]
    simp [MvPolynomial.smul_eq_C_mul]
  | .gate (.add m c) G, hd, hf => by
    have hchild : ∀ j : Fin m, ∃ (N : ℕ) (cj : Fin N → K)
        (Lj : Fin N → List (MvPolynomial (Fin n) K)),
        N ≤ (G j).nodeCount ∧
        SPFormula.polynomial (G j) = ∑ i : Fin N, cj i • (Lj i).prod ∧
        (∀ i : Fin N, ∀ Q ∈ Lj i, Q.totalDegree ≤ t) ∧
        (∀ i : Fin N, ((Lj i).map MvPolynomial.totalDegree).sum ≤ formalDegree (G j)) :=
      fun j => exists_sum_prod_of_productDepth_le_two ht (G j)
        (le_trans (Finset.le_sup (f := fun i => SPFormula.productDepth (G i)) (Finset.mem_univ j))
          hd) (hf j)
    choose Nj cj Lj hN_le hpoly hdeg hsumdeg using hchild
    let N := ∑ j : Fin m, Nj j
    let eIdx : Fin N ≃ Σ j : Fin m, Fin (Nj j) := finSigmaFinEquiv.symm
    refine ⟨N, fun idx => c (eIdx idx).1 * cj (eIdx idx).1 (eIdx idx).2,
      fun idx => Lj (eIdx idx).1 (eIdx idx).2, ?_, ?_,
      fun idx Q hQ => hdeg (eIdx idx).1 (eIdx idx).2 Q hQ, fun idx => ?_⟩
    · rw [Formula.nodeCount_gate]
      exact (Finset.sum_le_sum fun j _ => hN_le j).trans (Nat.le_succ _)
    · change (SPFormula.add c G).polynomial = _
      rw [SPFormula.polynomial_add]
      have hsum_sig : (∑ idx : Fin N, (c (eIdx idx).1 * cj (eIdx idx).1 (eIdx idx).2) •
          (Lj (eIdx idx).1 (eIdx idx).2).prod) =
          ∑ p : (Σ j : Fin m, Fin (Nj j)), (c p.1 * cj p.1 p.2) • (Lj p.1 p.2).prod :=
        Fintype.sum_equiv eIdx _ _ fun _ => rfl
      rw [hsum_sig, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hpoly j, ← MvPolynomial.smul_eq_C_mul, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ => smul_smul _ _ _
    · exact (hsumdeg (eIdx idx).1 (eIdx idx).2).trans
        (Finset.le_sup (f := fun j => formalDegree (G j)) (Finset.mem_univ (eIdx idx).1))
  | .gate (.mul m) G, hd, hf => by
    change (SPFormula.mul G).productDepth ≤ 2 at hd
    have hchild_deg : ∀ j : Fin m, formalDegree (G j) ≤ t := fun j => by
      have hle : SPFormula.productDepth (G j) + 1 ≤ (SPFormula.mul G).productDepth := by
        rw [SPFormula.productDepth_mul]
        exact Nat.add_le_add_right
          (Finset.le_sup (f := fun i => SPFormula.productDepth (G i)) (Finset.mem_univ j)) 1
      exact formalDegree_le_of_productDepth_le_one ht (G j) (by omega) (hf.2 j)
    let L₀ := List.ofFn fun j : Fin m => SPFormula.polynomial (G j)
    refine ⟨1, fun _ => 1, fun _ => L₀, Formula.nodeCount_pos _, ?_, ?_, ?_⟩
    · change (SPFormula.mul G).polynomial = _
      rw [SPFormula.polynomial_mul]
      simp [L₀, List.prod_ofFn]
    · intro _ Q hQ
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hQ
      exact (totalDegree_polynomial_le_formalDegree (G j)).trans (hchild_deg j)
    · intro _
      simp only [L₀, List.map_ofFn, List.sum_ofFn]
      exact Finset.sum_le_sum fun j _ => totalDegree_polynomial_le_formalDegree (G j)

/-- **Depth-four `ΣΠΣΠ^{[t]}` shifted partial derivative upper bound** for formulas of formal
degree at most `D`, using greedy grouping to reduce top fan-in to `2 * D / (t + 1) + 1`. -/
theorem shiftedPartialDim_le_depth4
    {K : Type*} [Field K] {n t D k ℓ : ℕ}
    (ht : 1 ≤ t) {F : SPFormula K n}
    (hd : SPFormula.productDepth F ≤ 2) (hf : HasBottomProdFanInLe t F) (hD : formalDegree F ≤ D)
    (hk : k ≤ 2 * D / (t + 1) + 1) :
    shiftedPartialDim K k ℓ (SPFormula.polynomial F) ≤
      F.nodeCount * Nat.choose (2 * D / (t + 1) + 1) k *
        Nat.choose (n + (ℓ + k * (t - 1))) n := by
  obtain ⟨N, c, L, hN, hpoly, hdeg, hsum⟩ := exists_sum_prod_of_productDepth_le_two ht F hd hf
  rw [hpoly]
  have hbound := shiftedPartialDim_sum_prod_deg_le (Finset.univ : Finset (Fin N)) c L ht
    (fun i _ => hdeg i) (fun i _ => (hsum i).trans hD) hk ℓ
  simp only [Finset.card_univ, Fintype.card_fin] at hbound
  exact hbound.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hN))

/-- **Border depth-four `ΣΠΣΠ^{[t]}` shifted partial derivative upper bound**: if an `SPFormula`
over `K⸨X⸩` of product-depth `≤ 2`, bottom product fan-in `≤ t`, and formal degree `≤ D`
border-approximates `P ∈ K[x₀, …, x_{n-1}]`, then `Γ_{k, ℓ}^K(P)` satisfies the same bound. -/
theorem border_shiftedPartialDim_le {K : Type*} [Field K] {n t D k ℓ : ℕ}
    (ht : 1 ≤ t) {F : SPFormula K⸨X⸩ n}
    (hd : SPFormula.productDepth F ≤ 2) (hf : HasBottomProdFanInLe t F) (hD : formalDegree F ≤ D)
    (hk : k ≤ 2 * D / (t + 1) + 1) {P : MvPolynomial (Fin n) K}
    (happrox : Approximates (SPFormula.polynomial F) P) :
    shiftedPartialDim K k ℓ P ≤
      F.nodeCount * Nat.choose (2 * D / (t + 1) + 1) k *
        Nat.choose (n + (ℓ + k * (t - 1))) n :=
  (Approximates.shiftedPartialDim_le k ℓ happrox).trans
    (shiftedPartialDim_le_depth4 ht hd hf hD hk)

end SPFormula

end Cslib.Circuits.Arithmetic
