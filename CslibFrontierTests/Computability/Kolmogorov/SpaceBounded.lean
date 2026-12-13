/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Kolmogorov.SpaceBounded

/-!
# Tests for space-bounded and conditional space-bounded Kolmogorov complexity

Representative `module` client checking computable decidability, zero-step and zero-space
boundaries, antitonicity, convergence to plain complexity, incompressibility across all space
budgets, and exact membership and cardinality bounds for `condSpaceTargetSet`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Kolmogorov.SpaceBounded

open Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod

/-- Computable decidability of the space-bounded threshold predicates. -/
example (s k : ℕ) (x y : List Bool) : Bool :=
  decide (spaceBounded s x ≤ k) && decide (condSpaceBounded s x y ≤ k)

/-- Zero-step boundary: `universalTMRunForSpace s p 0` always returns `none`. -/
example (s : ℕ) (p : List Bool) : universalTMRunForSpace s p 0 = none :=
  universalTMRunForSpace_zero s p

/-- Finiteness and antitonicity at the `s = 0` space boundary. -/
example (s : ℕ) (x : List Bool) :
    plain x ≤ spaceBounded s x ∧ spaceBounded s x ≤ spaceBounded 0 x ∧ spaceBounded 0 x ≠ ⊤ :=
  ⟨plain_le_spaceBounded s x, spaceBounded_antitone x (Nat.zero_le s), spaceBounded_ne_top 0 x⟩

/-- Unconditional incompressibility at length `8` across all space budgets simultaneously. -/
example : ∃ x : List Bool, x.length = 8 ∧ ∀ s : ℕ, (8 : ℕ∞) ≤ spaceBounded s x :=
  exists_length_eq_forall_le_spaceBounded 8

/-- Every 8-bit length admits a string incompressible at all space budgets simultaneously, and
hence excluded from `condSpaceTargetSet s 7 y 8` for every space budget `s`. -/
example (y : List Bool) :
    ∃ x : Cslib.BitString 8, ∀ s : ℕ, x ∉ condSpaceTargetSet s 7 y 8 := by
  obtain ⟨l, hl, hincomp⟩ := exists_length_eq_forall_le_condSpaceBounded y 8
  let x : Cslib.BitString 8 := fun i => l.get (i.cast hl.symm)
  refine ⟨x, fun s hmem => ?_⟩
  have hof : List.ofFn x = l :=
    List.ext_getElem (by simp [hl]) fun i h1 _ => by
      simp only [List.getElem_ofFn, x]
      simp
  have hle : condSpaceBounded s l y ≤ (7 : ℕ) := hof ▸ mem_condSpaceTargetSet_iff.mp hmem
  have h8 : ((8 : ℕ) : ℕ∞) ≤ (7 : ℕ) := (hincomp s).trans hle
  exact absurd (WithTop.coe_le_coe.mp h8) (by decide)

/-- Target-set cardinality is strictly below `2 ^ (k + 1)`. -/
example (s : ℕ) (y : List Bool) : (condSpaceTargetSet s 3 y 5).card < 16 :=
  card_condSpaceTargetSet_lt s 3 y 5

end CslibFrontierTests.Computability.Kolmogorov.SpaceBounded
