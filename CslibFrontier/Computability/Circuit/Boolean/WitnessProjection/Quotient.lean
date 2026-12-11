/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Reducing the ordinary inputs modulo witness directions

For the interface `x + M y`, ranging over witnesses translates the range of `M` by `x`.
Choose coordinates on that range and on its quotient. A linear section of the quotient
picks an origin for each translate, and the range coordinates run over the whole translate.

## Main results

* `Cslib.Circuits.Boolean.WitnessProjection.exists_normalization` splits the interface into
  ordinary and witness coordinates whose total number is the interface dimension.
-/

public section

namespace Cslib.Circuits.Boolean.WitnessProjection

/-- Compress an input `x` to coordinates `q x` in the quotient by the witness directions.
A test accepts some `x + M y` exactly when it accepts one of the corresponding points with
witness coordinates in the range of `M`. -/
theorem exists_normalization {K : Type*} [DivisionRing K] {m N : ℕ}
    (M : (Fin m → K) →ₗ[K] (Fin N → K)) (f : (Fin N → K) → K) :
    ∃ r D : ℕ, r + D = N ∧
      ∃ (q : (Fin N → K) →ₗ[K] (Fin D → K))
        (a : (Fin D → K) × (Fin r → K) →ₗ[K] (Fin N → K)),
        ∀ x, (∃ y, f (x + M y) = 1) ↔ ∃ v, f (a (q x, v)) = 1 := by
  let R := LinearMap.range M
  let B := (Module.finBasis K R).equivFun
  let T := (Module.finBasis K ((Fin N → K) ⧸ R)).equivFun
  obtain ⟨u, hu⟩ := R.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr R.mkQ_surjective)
  let q := T.toLinearMap.comp R.mkQ
  let s := u.comp T.symm.toLinearMap
  let a := s.coprod (R.subtype.comp B.symm.toLinearMap)
  refine ⟨_, _, ?_, q, a, fun x => ?_⟩
  · rw [Nat.add_comm, Submodule.finrank_quotient_add_finrank, Module.finrank_pi,
      Fintype.card_fin]
  have hs : R.mkQ (s (q x)) = R.mkQ x := by
    change R.mkQ (u (T.symm (T (R.mkQ x)))) = _
    rw [LinearEquiv.symm_apply_apply, ← LinearMap.comp_apply, hu, LinearMap.id_apply]
  obtain ⟨p, hp⟩ := (Submodule.Quotient.eq R).mp hs
  have origin : s (q x) = x + M p := sub_eq_iff_eq_add'.mp hp.symm
  constructor
  · rintro ⟨y, hy⟩
    let z : R := ⟨M (y - p), LinearMap.mem_range_self M _⟩
    refine ⟨B z, ?_⟩
    change f (s (q x) + (B.symm (B z)).val) = 1
    rw [LinearEquiv.symm_apply_apply, origin, add_assoc]
    change f (x + (M p + M (y - p))) = 1
    rwa [← map_add, add_sub_cancel]
  · rintro ⟨v, hv⟩
    obtain ⟨y, hy⟩ := (B.symm v).property
    refine ⟨p + y, ?_⟩
    rw [map_add, ← add_assoc, ← origin, hy]
    exact hv

end Cslib.Circuits.Boolean.WitnessProjection
