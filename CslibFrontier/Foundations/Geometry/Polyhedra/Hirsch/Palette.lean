/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Tags

/-!
# Hirsch construction: `Palette`

Formalizes the `Palette` stage of [OpenAI2026Hirsch] on top of `Cslib.Polyhedra`.

## Main definitions

* `PaletteTheorem`.

## Main results

* `numerical_of_palette`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Palette` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

namespace Cslib.Polyhedra.Hirsch.Layer

/-- Definition `PaletteTheorem` in the `Palette` stage of [OpenAI2026Hirsch]. -/
def PaletteTheorem : Prop :=
  ∀ m : ℕ, 0 < m → ∀ threshold : ℕ, ∃ b D : ℕ, 2 ≤ b ∧ threshold ≤ b ∧
    ∀ k, 0 < k → Nonempty ((World.free (b ^ m * (k + 2))).Emissions (Fin b) D)

/-- Theorem `numerical_of_palette` in the `Palette` stage of [OpenAI2026Hirsch]. -/
theorem numerical_of_palette (input : PaletteTheorem) : NumericalLayers := by
  intro rate
  let r := 3 * rate
  let X := Player (2 ^ r)
  obtain ⟨b, D, hb, ht, hs⟩ := input (r + 1) (by omega) (2 * Fintype.card X * factor X r)
  let V := Fintype.card (Labels (Fin b) X r b)
  have he : V = b * (Fintype.card X * (factor X r * b)) := by simp [V]
  have hv : 0 < V := by
    have hi : 0 < Fintype.card X := Fintype.card_pos
    rw [he]
    unfold factor
    positivity
  have hh : 2 * V ≤ b ^ 3 := by
    calc
      _ = (2 * Fintype.card X * factor X r) * b ^ 2 := by rw [he]; ring
      _ ≤ b * b ^ 2 := Nat.mul_le_mul_right _ ht
      _ = _ := by ring
  have hr : (2 * V) ^ rate ≤ b ^ (r + 1) := by
    apply (Nat.pow_le_pow_left hh rate).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
  let code := tagCode (Fin b) (arena (2 ^ r)) (show b ^ (r + 1) ≤ b ^ (r + 1) from le_rfl)
  refine ⟨b ^ (r + 1), V, (2 * (D + 1) + 1) ^ V, hb.trans (Nat.le_self_pow (by omega) _), hv, hr,
    code, fun k hk => ?_⟩
  obtain ⟨p⟩ := hs k hk
  exact Bundles.sequence (tag_separates _ _) p (World.full_free _)

end Cslib.Polyhedra.Hirsch.Layer
