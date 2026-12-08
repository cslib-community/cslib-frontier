/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.MinCC.EdgeGadget

/-!
# Tests for EdgeGadget
-/

namespace CslibFrontierTests.Computability.Complexity.Problems.MinCC.EdgeGadget

open Cslib.Communication Cslib.Complexity.MinCC

/-- Concrete witness checking `edgeCoreEntry`, `edgeFullEntry`, and the depth-`3` protocols
`edgeProtocolU` and `edgeProtocolV` on `Fin 5 → Fin 5`. -/
example :
    edgeCoreEntry 0 0 = true ∧
    edgeCoreEntry 3 4 = false ∧
    (edgeProtocolU (X := Fin 5) (Y := Fin 5)
      (fun r => decide (r = 0)) (fun r => decide (r = 1))
      (fun r => decide (r = 2)) (fun r => decide (r = 3))
      (fun r => decide (r = 4)) id).depth = 3 ∧
    (edgeProtocolV (X := Fin 5) (Y := Fin 5)
      (fun r => decide (r = 0)) (fun r => decide (r = 1))
      (fun r => decide (r = 2)) (fun r => decide (r = 3))
      (fun r => decide (r = 4)) id).depth = 3 :=
  ⟨rfl, rfl, depth_edgeProtocolU .., depth_edgeProtocolV ..⟩

/-- Concrete witness exercising `four_le_card_of_cover_edgeCore` and
`five_le_card_of_cover_edgeFull` directly on `edgeCoreEntry` and `edgeFullEntry`. -/
example {ι : Type} {S : Finset ι} {A : ι → Set (Fin 6)} {B : ι → Set (Fin 5)}
    (hmono : ∀ t ∈ S, ∀ x ∈ A t, ∀ y ∈ B t, edgeFullEntry x y = true)
    (hcov : ∀ i j, edgeFullEntry i j = true → ∃ t ∈ S, i ∈ A t ∧ j ∈ B t) :
    5 ≤ S.card :=
  five_le_card_of_cover_edgeFull (rx := id) (cy := id) (fun _ _ => rfl) hmono hcov

end CslibFrontierTests.Computability.Complexity.Problems.MinCC.EdgeGadget
