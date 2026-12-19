/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/
module

public import CslibFrontier.Foundations.Combinatorics.Sunflowers.Exponential

public section

open Cslib.Combinatorics.Sunflowers Cslib.PartyTensor

namespace Cslib.Tests.Sunflowers

/-- Concrete rainbow subfamily check on all 2-subsets of `Fin 3`. -/
example :
    let F : Finset (Finset (Fin 3)) := {({0, 1} : Finset (Fin 3)), {0, 2}, {1, 2}}
    ∃ (c : Fin 3 → Fin 2) (G : Finset (Finset (Fin 3))),
      G ⊆ F ∧ (∀ A ∈ G, Function.Bijective fun x : A => c x.val) ∧
      F.card * (2 : ℕ).factorial ≤ G.card * 2 ^ 2 :=
  let F : Finset (Finset (Fin 3)) := {({0, 1} : Finset (Fin 3)), {0, 2}, {1, 2}}
  exists_rainbow_subfamily (k := 2) (by decide) F (by decide)

/-- Binary pair-name characterization on concrete 2-bit words. -/
example (p : BinaryDirection 2) (x y : BinaryWord 2) :
    pairName p x = pairName p y ↔ x = y ∨ p.val = x + y :=
  pairName_eq_iff p x y

/-- The exact number of 2-bit binary words and nonzero directions. -/
example : Fintype.card (BinaryWord 2) = 4 ∧ Fintype.card (BinaryDirection 2) = 3 := by
  simp

/-- Every two-anchor rule at `r = 3` (`n = 1`) admits working planar `RuleSites` and a strictly
positive comparison deficit. -/
example :
    0 < placementWidth (Finset.univ : Finset (PlacementSite 1)) -
      ∑ g : Fin 3, placementWidth (siteFiber g) :=
  placement_deficit_pos 1

/-- Working `RuleSites` witness for the satellite-pair anchor rule at `n = 2` (`r = 4`). -/
example :
    ∃ d : RuleSites (n := 2) ⟨2, 3, 0⟩, d.Works placementWidth :=
  exists_rule_sites ⟨2, 3, 0⟩ (mem_anchorRules.mpr
    (IsAnchorRule.satellites 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)))

/-- `Device.unit` has zero cost and preserves the unit tensor entry on every control. -/
example (φ : AdditiveSpectralPoint ℂ (Fin 2)) (c : Fin 2 → Fin 3) :
    (Device.unit (Fin 2) (Fin 3)).cost φ = 0 ∧
      (Device.unit (Fin 2) (Fin 3)).out c = (1 : PartyTensor ℂ (Fin 2)).entry :=
  ⟨Device.cost_unit φ, Device.out_unit c⟩

/-- External-module API smoke check for the conditional exponential sunflower theorem returning
`Cslib.ContainsSunflower`. -/
example [DecidableEq Plane] (P : PlanarMeanWidthSpace) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (k : ℕ) (α : Type) [DecidableEq α] (F : Finset (Finset α)),
      (∀ A ∈ F, A.card = k) → C ^ k < F.card → Cslib.ContainsSunflower 3 F :=
  containsSunflower_exponential_of_planarMeanWidthSpace P 3 (by decide)

end Cslib.Tests.Sunflowers
