/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/Finset/Density.lean`)

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Density

/-!
# Density of an event under relabelling

Relabelling a finite type by an equivalence does not change the density of an event: for
`e : α ≃ β`, the density of `{a | p (e a)}` in `α` equals the density of `{b | p b}` in `β`
(`Fintype.dens_filter_comp_equiv`). This is the form needed to reindex uniform seeds or
sample spaces; Mathlib's `Finset.dens_map_equiv` states the same invariance for the image of a
finset.

## Main results

* `Fintype.dens_filter_comp_equiv`: relabelling the sample space by an equivalence preserves the
  density of an event.
-/

public section

open Finset

namespace Fintype

/-- Relabelling the sample space by an equivalence does not change the density of an event. -/
theorem dens_filter_comp_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (p : β → Prop)
    [DecidablePred p] : dens {a | p (e a)} = dens {b | p b} := by
  rw [← dens_map_equiv e, map_filter, map_univ_equiv]
  simp only [Function.comp_def, Equiv.apply_symm_apply]

open scoped Classical in
/-- If at most half of a nonempty finite type fails `p`, then `Fintype.card α ≤ 2 * #{a | p a}`.
-/
theorem card_le_two_mul_card_filter_of_dens_not_le_half {α : Type*} [Fintype α] [Nonempty α]
    (p : α → Prop) (hdens : (Finset.univ.filter fun a => ¬ p a).dens ≤ 1 / 2) :
    Fintype.card α ≤ 2 * #{a : α | p a} := by
  have hsum : #{a : α | p a} + #{a : α | ¬ p a} = Fintype.card α := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]
  rw [Finset.dens_eq_card_div_card, div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)] at hdens
  have h2 : (2 : ℚ≥0) ≠ 0 := two_ne_zero
  have hmul : (2 : ℚ≥0) * (#{a : α | ¬ p a} : ℚ≥0) ≤ (Fintype.card α : ℚ≥0) := by
    calc (2 : ℚ≥0) * (#{a : α | ¬ p a} : ℚ≥0)
        ≤ (2 : ℚ≥0) * (1 / 2 * (Fintype.card α : ℚ≥0)) :=
          mul_le_mul_of_nonneg_left hdens (zero_le : (0 : ℚ≥0) ≤ 2)
      _ = (Fintype.card α : ℚ≥0) := by rw [← mul_assoc, mul_one_div_cancel h2, one_mul]
  have hbad : 2 * #{a : α | ¬ p a} ≤ Fintype.card α := by
    exact_mod_cast hmul
  omega

end Fintype
