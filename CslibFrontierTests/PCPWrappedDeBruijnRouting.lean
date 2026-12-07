/-
Copyright (c) 2026 Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Daniel M. Borkhus
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PCP.WrappedDeBruijnRouting

/-! Checked clients for routes and wires on the wrapped de Bruijn graph. -/

set_option linter.privateModule false

namespace CslibFrontierTests.PCPWrappedDeBruijnRouting

open Cslib.PCP

/-- One-bit words and two layers. Routes that follow the zero edge keep the word and move to the
next layer. -/
abbrev V : Type := WrappedDeBruijnVertex 0 1

/-- The switch setting that always takes the zero edge. -/
def zeroDir : V → ZMod 2 := fun _ => 0

/-- The two sources, one for each word, in layer zero. -/
def src : Bool → V := fun b => (![if b then 1 else 0], 0)

-- A route leaves its layer one step at a time and wraps around after two steps.
example : wrappedDeBruijnRoute zeroDir (src true) 2 = (![1], 0) := by decide

-- Routes that start in different layers can meet at different steps, so the layer hypothesis of
-- `eq_of_wrappedDeBruijnRoute_eq` cannot be dropped.
example : ∃ v u : V, v.2 ≠ u.2 ∧
    wrappedDeBruijnRoute zeroDir v 1 = wrappedDeBruijnRoute zeroDir u 0 := by
  decide

-- The zero routes from the two sources are injective at every step up to one, so wires on their
-- first step let the two sources take different colors.
example : ∃ color : V → Bool, color (src false) = false ∧ color (src true) = true ∧
    ∀ v, (wrappedDeBruijnWireInstance Bool 0 1 fun v => if v.2 = 0 then some 0 else none).Valid
      color v := by
  obtain ⟨color, hsrc, hvalid⟩ := exists_color_wrappedDeBruijnWireInstance
    (A := Bool) (wire := fun v => if v.2 = 0 then some 0 else none) (dir := zeroDir)
    (src := src) (t := 1) le_rfl (by decide) (by decide) (by decide) (by decide) id
  exact ⟨color, hsrc false, hsrc true, hvalid⟩

-- Two wires that enter one vertex force equal colors, so source colors are not free without the
-- injectivity hypothesis of `exists_color_wrappedDeBruijnWireInstance`.
example (color : V → Bool)
    (hvalid : ∀ v, (wrappedDeBruijnWireInstance Bool 0 1
      fun v => if v.2 = 0 then some (if v.1 0 = 0 then 0 else 1) else none).Valid color v) :
    color (src false) = color (src true) := by
  have h0 := color_wrappedDeBruijnSuccessor_eq (hvalid (src false)) (d := 0) (by decide)
  have h1 := color_wrappedDeBruijnSuccessor_eq (hvalid (src true)) (d := 1) (by decide)
  have hmeet : wrappedDeBruijnSuccessor 0 (src false) = wrappedDeBruijnSuccessor 1 (src true) := by
    decide
  rw [← h0, ← h1, hmeet]

end CslibFrontierTests.PCPWrappedDeBruijnRouting
