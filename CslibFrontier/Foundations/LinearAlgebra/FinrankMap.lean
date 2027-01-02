/-
Copyright (c) 2026 Daniel M. Borkhus, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel M. Borkhus, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, finrank form of `LinearMap.rank_map_add_rank_inf_ker`)

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Rank–nullity for the restriction of a linear map to a submodule

`Cslib.ForMathlib.LinearMap.finrank_map_add_finrank_inf_ker` is the `Module.finrank` form of
Mathlib's `LinearMap.rank_map_add_rank_inf_ker`: for a linear map `f` over a ring satisfying
`HasRankNullity` and `StrongRankCondition` (in particular any field or integral domain such as
`ℤ`) and a finitely generated submodule `p`, `dim f(p) + dim (p ∩ ker f) = dim p`. Mathlib has only
the cardinal-valued versions (`LinearMap.rank_map_add_rank_inf_ker`,
`LinearMap.lift_rank_map_add_rank_inf_ker`).

## Main results

* `Cslib.ForMathlib.LinearMap.finrank_map_add_finrank_inf_ker`: rank–nullity for `f` restricted to
  `p`.
* `Cslib.ForMathlib.LinearMap.finrank_range_le_finrank_map_add_codim`: range–codimension bound
  `dim (range f) ≤ dim (f '' p) + (dim M - dim p)`.
* `Cslib.ForMathlib.LinearMap.finrank_comap_of_le_range`: preimage dimension formula
  `dim (q.comap f) = dim q + dim (ker f)` whenever `q ≤ range f`.
-/

public section

namespace Cslib.ForMathlib.LinearMap

universe u

variable {K : Type*} {M : Type u} {N : Type*}
  [Ring K] [HasRankNullity.{u} K] [StrongRankCondition K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- Rank–nullity on a finitely generated submodule: `dim f(p) + dim (p ∩ ker f) = dim p`. -/
theorem finrank_map_add_finrank_inf_ker (f : M →ₗ[K] N) (p : Submodule K M)
    [Module.Finite K p] :
    Module.finrank K (p.map f) + Module.finrank K ↥(p ⊓ LinearMap.ker f) =
      Module.finrank K p := by
  have h := (f.domRestrict p).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq p, Submodule.map_comap_subtype] at h
  exact h

/-- Range–codimension bound: for a linear map `f : M →ₗ[K] N` and a submodule `p ≤ M`,
`dim (range f) ≤ dim (p.map f) + (dim M - dim p)`. -/
theorem finrank_range_le_finrank_map_add_codim [Module.Finite K M]
    (f : M →ₗ[K] N) (p : Submodule K M) [Module.Finite K p] [Module.Finite K (LinearMap.ker f)] :
    Module.finrank K (LinearMap.range f) ≤
      Module.finrank K (p.map f) + (Module.finrank K M - Module.finrank K p) := by
  have hrn := f.finrank_range_add_finrank_ker
  have hp := finrank_map_add_finrank_inf_ker f p
  have hker : Module.finrank K ↥(p ⊓ LinearMap.ker f) ≤ Module.finrank K (LinearMap.ker f) :=
    Submodule.finrank_mono inf_le_right
  omega

/-- Preimage dimension formula: for a linear map `f : M →ₗ[K] N` and a submodule `q ≤ range f`,
`dim (q.comap f) = dim q + dim (ker f)`. -/
theorem finrank_comap_of_le_range (f : M →ₗ[K] N) {q : Submodule K N}
    (hq : q ≤ LinearMap.range f) [Module.Finite K (q.comap f)] :
    Module.finrank K (q.comap f) =
      Module.finrank K q + Module.finrank K (LinearMap.ker f) := by
  have hmap : (q.comap f).map f = q := Submodule.map_comap_eq_self hq
  have hker : LinearMap.ker f ≤ q.comap f := fun x hx => by
    simp [Submodule.mem_comap, LinearMap.mem_ker.mp hx]
  have hrn := finrank_map_add_finrank_inf_ker f (q.comap f)
  rw [hmap, inf_eq_right.mpr hker] at hrn
  exact hrn.symm

end Cslib.ForMathlib.LinearMap
