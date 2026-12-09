/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Dimension-counting consequences of rank–nullity and Grassmann's formula

Ergonomic corollaries of `LinearMap.finrank_range_add_finrank_ker`,
`Submodule.finrank_sup_add_finrank_inf_eq`, and `LinearIndependent.fintype_card_le_finrank` for
finite-dimensional vector spaces, modules, and submodules.

## Main results

* `Submodule.exists_mem_ne_zero_of_finrank_pos`: a submodule of positive `finrank` contains a
  nonzero vector.
* `LinearMap.finrank_add_finrank_ker_of_surjective`: for a surjective linear map `f : V →ₗ[K] V₂`,
  `finrank K V₂ + finrank K (ker f) = finrank K V`.
* `LinearMap.finrank_le_finrank_add_finrank_ker`: for any linear map `f : V →ₗ[K] V₂` between
  finite-dimensional spaces, `finrank K V ≤ finrank K V₂ + finrank K (ker f)`.
* `LinearMap.exists_ne_zero_apply_eq_zero_of_finrank_lt`: a linear map `f : V →ₗ[K] V₂` with
  `finrank K V₂ < finrank K V` has a nonzero kernel vector.
* `Submodule.finrank_sup_eq_add_of_disjoint`: disjoint finite-dimensional submodules satisfy
  `finrank K (p ⊔ q) = finrank K p + finrank K q`.
* `Submodule.exists_linearRelation_of_finrank_lt_card`: more than `finrank K W` vectors in a
  finite-dimensional submodule `W` satisfy a nontrivial linear relation.
-/

public section

/-- A submodule of positive `finrank` contains a nonzero vector. -/
theorem Submodule.exists_mem_ne_zero_of_finrank_pos {K V : Type*} [Semiring K] [Nontrivial K]
    [AddCommMonoid V] [Module K V] {p : Submodule K V} (h : 0 < Module.finrank K p) :
    ∃ x ∈ p, x ≠ 0 :=
  Submodule.exists_mem_ne_zero_of_ne_bot fun hb => by
    rw [hb, finrank_bot] at h
    exact Nat.lt_irrefl 0 h

/-- For a surjective linear map `f : V →ₗ[K] V₂`, codomain dimension plus kernel dimension equals
domain dimension. -/
theorem LinearMap.finrank_add_finrank_ker_of_surjective {K V V₂ : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [Module.Finite K V] [AddCommGroup V₂] [Module K V₂]
    {f : V →ₗ[K] V₂} (hf : Function.Surjective f) :
    Module.finrank K V₂ + Module.finrank K (LinearMap.ker f) = Module.finrank K V := by
  have h := f.finrank_range_add_finrank_ker
  rwa [LinearMap.range_eq_top.mpr hf, finrank_top] at h

/-- For any linear map `f : V →ₗ[K] V₂` between finite-dimensional spaces, domain dimension is at
most codomain dimension plus kernel dimension. -/
theorem LinearMap.finrank_le_finrank_add_finrank_ker {K V V₂ : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup V₂] [Module K V₂] [Module.Finite K V₂] (f : V →ₗ[K] V₂) :
    Module.finrank K V ≤ Module.finrank K V₂ + Module.finrank K (LinearMap.ker f) :=
  f.finrank_range_add_finrank_ker ▸ Nat.add_le_add_right (LinearMap.range f).finrank_le _

/-- A linear map `f : V →ₗ[K] V₂` whose codomain has strictly smaller dimension than its domain has
a nonzero kernel vector. -/
theorem LinearMap.exists_ne_zero_apply_eq_zero_of_finrank_lt {K V V₂ : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup V₂] [Module K V₂] [Module.Finite K V₂]
    {f : V →ₗ[K] V₂} (h : Module.finrank K V₂ < Module.finrank K V) :
    ∃ x : V, x ≠ 0 ∧ f x = 0 :=
  let ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (ker_ne_bot_of_finrank_lt h)
  ⟨x, hne, hx⟩

/-- Disjoint finite-dimensional submodules satisfy
`finrank K (p ⊔ q) = finrank K p + finrank K q`. -/
theorem Submodule.finrank_sup_eq_add_of_disjoint {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] {p q : Submodule K V} [Module.Finite K p] [Module.Finite K q]
    (h : Disjoint p q) :
    Module.finrank K ↥(p ⊔ q) = Module.finrank K p + Module.finrank K q := by
  have h1 := finrank_sup_add_finrank_inf_eq p q
  rwa [h.eq_bot, finrank_bot, add_zero] at h1

/-- Any finite family of more than `finrank K W` vectors in a finite submodule `W` over a ring with
the strong rank condition satisfies a nontrivial linear relation. -/
theorem Submodule.exists_linearRelation_of_finrank_lt_card {K V ι : Type*} [Ring K]
    [StrongRankCondition K] [AddCommGroup V] [Module K V] [Fintype ι] {W : Submodule K V}
    [Module.Finite K W] (v : ι → V) (hv : ∀ i, v i ∈ W)
    (h : Module.finrank K W < Fintype.card ι) :
    ∃ c : ι → K, (∑ i, c i • v i = 0) ∧ ∃ i, c i ≠ 0 := by
  have hnot : ¬ LinearIndependent K (fun i => (⟨v i, hv i⟩ : W)) := fun hli =>
    h.not_ge hli.fintype_card_le_finrank
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hnot
  refine ⟨c, ?_, i, hi⟩
  simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero] using
    congrArg Subtype.val hc
