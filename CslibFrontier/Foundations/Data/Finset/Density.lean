/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/Finset/Density.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Density
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators

/-!
# Densities under relabelling and in products

Relabelling a finite type by an equivalence does not change the density of an event: for
`e : α ≃ β`, the density of `{a | p (e a)}` in `α` equals the density of `{b | p b}` in `β`
(`Fintype.dens_filter_comp_equiv`). This is the form needed to reindex uniform seeds or
sample spaces; Mathlib's `Finset.dens_map_equiv` states the same invariance for the image of a
finset. In a finite product of finite types, the density of a product of finsets is the product of
their densities (`Fintype.dens_piFinset`).

## Main results

* `Fintype.dens_filter_comp_equiv`: relabelling the sample space by an equivalence preserves the
  density of an event.
* `Fintype.dens_piFinset`: the density of a product of finsets is the product of their densities.
-/

public section

open Finset

namespace Fintype

/-- Relabelling the sample space by an equivalence does not change the density of an event. -/
theorem dens_filter_comp_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (p : β → Prop)
    [DecidablePred p] : dens {a | p (e a)} = dens {b | p b} := by
  rw [← dens_map_equiv e, map_filter, map_univ_equiv]
  simp only [Function.comp_def, Equiv.apply_symm_apply]

/-- The density of a product of finsets is the product of their densities: independent uniform
coordinates meet their conditions with the product of the probabilities. -/
theorem dens_piFinset {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (t : ∀ i, Finset (α i)) : dens (piFinset t) = ∏ i, dens (t i) := by
  simp only [dens_eq_card_div_card, card_piFinset, card_pi, Nat.cast_prod, Finset.prod_div_distrib]

end Fintype
