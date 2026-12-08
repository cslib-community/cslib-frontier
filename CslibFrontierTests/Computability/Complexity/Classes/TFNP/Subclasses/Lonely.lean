/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.Lonely

/-!
# Tests for the Involution (`Lonely`) Characterization and `PPA`-Completeness
-/

open Cslib.Complexity

namespace CslibFrontierTests.Computability.Complexity.Classes.TFNP.Subclasses.Lonely

/-- End-to-end check exercising `Lonely_searchComplete`, `isTotalSearch_Lonely`, and `exists_lonely`
on the concrete `2`-bit coordinate-swap involution `[b₀, b₁] ↦ [b₁, b₀]` (which fixes `[false,
false]` and pairs `[false, true] ↔ [true, false]`, leaving `[true, true]` as the unique non-zero
lonely fixed point). -/
example :
    SearchComplete @PPA encLonely Lonely ∧ IsTotalSearch Lonely ∧
      ∃ u : List Bool, u = [true, true] ∧
        lonelyRel (fun _ : Unit => 2) (fun (_, v) => v.reverse) () u := by
  refine ⟨Lonely_searchComplete, isTotalSearch_Lonely, ?_⟩
  obtain ⟨u, hlen, hlon⟩ := exists_lonely (α := Unit) (n := fun _ => 2)
    (I := fun (_, v) => v.reverse) (a := ()) (by decide) (fun _ hv => by simp [hv])
  refine ⟨u, ?_, hlen, hlon⟩
  match u, hlen with
  | [b₀, b₁], _ =>
    cases b₀ <;> cases b₁
    · simp [isLonelyPartner, zeroVertex] at hlon
    · simp [isLonelyPartner, zeroVertex] at hlon
    · simp [isLonelyPartner, zeroVertex] at hlon
    · rfl

end CslibFrontierTests.Computability.Complexity.Classes.TFNP.Subclasses.Lonely
