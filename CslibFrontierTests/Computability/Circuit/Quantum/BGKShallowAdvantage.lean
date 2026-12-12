/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Quantum.BGKShallowAdvantage

/-!
# Tests for `CslibFrontier.Computability.Circuit.Quantum.BGKShallowAdvantage`

Strict-`module` client tests exercising the 1D 2-track magic-square tag encoding, symplectic sign
invariance, depth-4 1D-local and depth-6 coherent `QNC⁰` quantum circuits, and bounded light-cone
and De Morgan Boolean circuit lower bounds.
-/

namespace CslibFrontierTests.Computability.Circuit.Quantum.BGKShallowAdvantage

open Cslib.Quantum

/-- Concrete 3-bit encoding and site-tag placement check on `N = 3` sites. -/
example :
    bgkQubits 3 = 10 ∧
    bgkInputTag 3 0 2 1 2 0 = .alice 1 ∧
    bgkInputTag 3 0 2 1 2 1 = .path ∧
    bgkInputTag 3 0 2 1 2 2 = .bob 2 ∧
    bgkTagEquiv.symm (bgkTagEquiv (.alice 1)) = .alice 1 ∧
    bgkEncodeTags 3 (bgkInputTag 3 0 2 1 2) ⟨3, by omega⟩ = true := by
  refine ⟨rfl, ?_, ?_, ?_, bgkTagEquiv.symm_apply_apply _, ?_⟩
  · simp [bgkInputTag]
  · simp [bgkInputTag]
  · simp [bgkInputTag]
  · simp [bgkEncodeTags, bgkInputTag, bgkTagEquiv]

/-- Non-vacuity and impossibility witness for bounded light-cone functions and De Morgan circuits:
a constant function on `N = 6` sites has light-cone `0`, average win rate `≤ 8 / 9`, and fails on
some valid input; and any exact De Morgan circuit on `N = 18` sites has depth at least `2`. -/
example :
    let C : (Fin 6 → BGKSiteTag) → (Fin (bgkQubits 6) → Bool) := fun _ _ => false
    HasLightCone 0 C ∧
    bgkAvgWin 6 C ≤ 8 / 9 ∧
    (∃ (i₁ i₂ : Fin 6) (r c : Fin 3), i₁ < i₂ ∧
      bgkAccepts 6 i₁ i₂ r c (C (bgkInputTag 6 i₁ i₂ r c)) = false) ∧
    ∀ (c : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature (3 * 18) (bgkQubits 18)),
      (∀ (i₁ i₂ : Fin 18), i₁ < i₂ → ∀ r c' : Fin 3,
        bgkAccepts 18 i₁ i₂ r c'
          (c.eval Cslib.Circuits.Boolean.interpretation
            (bgkEncodeTags 18 (bgkInputTag 18 i₁ i₂ r c'))) = true) →
      2 ≤ c.depth := by
  intro C
  have hcone : HasLightCone 0 C := ⟨fun _ => ∅, fun _ => by simp, fun _ _ _ _ => rfl⟩
  refine ⟨hcone, ?_, bgk_lightCone_not_exact (by decide) hcone, fun c hexact => ?_⟩
  · have havg := bgk_lightCone_avg_win_le (N := 6) (L := 0) (by decide) hcone
    norm_num at havg
    exact havg
  · have hN := bgk_booleanCircuit_depth_lower_bound c hexact
    by_contra hlt
    have hd : c.depth = 0 ∨ c.depth = 1 := by omega
    rcases hd with hd | hd <;> simp [hd] at hN

end CslibFrontierTests.Computability.Circuit.Quantum.BGKShallowAdvantage
