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

/-- Concrete downstream check of `bgkAccepts`, `bgkValidPairs`, `card_bgkValidPairs`, `bgkAvgWin`,
`bgkAvgWin_nonneg`, `bgkAvgWin_le_one`, and `bgkAvgWin_eq_one_of_forall`. -/
example :
    let C₀ : (Fin 2 → BGKSiteTag) → (Fin (bgkQubits 2) → Bool) := fun _ _ => false
    let Cwin : (Fin 2 → BGKSiteTag) → (Fin (bgkQubits 2) → Bool) := fun τ q =>
      match τ 0, τ 1 with
      | .alice r, .bob c =>
          decide (q = bgkTrackQubit 2 0 (bgkSitePos 2 1) ∧ r = 2 ∧ c = 2)
      | _, _ => false
    bgkAccepts 2 0 1 0 0 (fun _ => false) = true ∧
    bgkAccepts 2 0 1 2 2 (fun _ => false) = false ∧
    (bgkValidPairs 3).card = 3 ∧
    0 ≤ bgkAvgWin 2 C₀ ∧
    bgkAvgWin 2 C₀ ≤ 1 ∧
    bgkAvgWin 2 C₀ = 8 / 9 ∧
    bgkAvgWin 2 Cwin = 1 := by
  intro C₀ Cwin
  refine ⟨by decide, by decide, ?_, bgkAvgWin_nonneg 2 C₀, bgkAvgWin_le_one 2 C₀, ?_, ?_⟩
  · have h := card_bgkValidPairs 3
    omega
  · have hnum :
        ((bgkValidPairs 2 ×ˢ (Finset.univ : Finset (Fin 3 × Fin 3))).filter fun
            ⟨⟨i₁, i₂⟩, ⟨r, c⟩⟩ =>
              bgkAccepts 2 i₁ i₂ r c (C₀ (bgkInputTag 2 i₁ i₂ r c)) = true).card = 8 := by
      decide
    have hv : (bgkValidPairs 2).card = 1 := by decide
    unfold bgkAvgWin
    rw [hnum, hv]
    norm_num
  · refine bgkAvgWin_eq_one_of_forall (by decide) fun i₁ i₂ r c hlt => ?_
    fin_cases i₁ <;> fin_cases i₂
    · exact absurd hlt (by decide)
    · fin_cases r <;> fin_cases c <;> simp only [Cwin, bgkInputTag] <;> decide
    · exact absurd hlt (by decide)
    · exact absurd hlt (by decide)

/-- Concrete downstream check of `bgkLayeredCircuit`, `bgkSiteLayer4`, `bgkCoherentLayeredCircuit`,
`bgkEvenSiteGate`, `SimulatesOn`, `bgkFrameX_eq_xor_boundary_even`, and
`bgkSympInner_pauliFrame_xor`. -/
example :
    let zA : Fin (bgkQubits 3) → Bool := fun q => decide (q = bgkTrackQubit 3 0 ⟨2, by decide⟩)
    let zB : Fin (bgkQubits 3) → Bool := fun q => decide (q = bgkTrackQubit 3 1 ⟨3, by decide⟩)
    (bgkLayeredCircuit 2 (bgkInputTag 2 0 1 0 0)).length = 4 ∧
    (bgkSiteLayer4 2 (bgkInputTag 2 0 1 0 0) 0).length = 3 ∧
    (bgkCoherentLayeredCircuit 2).length = 6 ∧
    bgkEvenSiteGate .off = 1 ∧
    SimulatesOn 2 (bgkEncodeTags 2 (bgkInputTag 2 0 1 0 0)) [] [] ∧
    bgkFrameX 3 0 2 0 (fun w => zA w ^^ zB w) = true ∧
    bgkSympInner 1 2 (bgkPauliFrame 3 0 2 (fun w => zA w ^^ zB w)) =
      (bgkSympInner 1 2 (bgkPauliFrame 3 0 2 zA) ^^
       bgkSympInner 1 2 (bgkPauliFrame 3 0 2 zB)) := by
  intro zA zB
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, bgkSympInner_pauliFrame_xor 3 0 2 1 2 fun _ => rfl⟩
  · intro y x hx
    simp only [Circuit.matrix_nil, OneMemClass.coe_one, Matrix.one_apply]
    by_cases hyx : y = x
    · subst hyx; simp [hx]
    · rw [ite_eq_right hyx]
      split_ifs with hyin hyw
      · exfalso; apply hyx
        funext j
        by_cases hj : j.val < 6
        · have hjEq : j = bgkInEmb 2 ⟨j.val, hj⟩ := Fin.ext (by simp [bgkInEmb])
          rw [hjEq]
          exact congrFun (hyin.trans hx.symm) ⟨j.val, hj⟩
        · have hq : j.val - 6 < bgkQubits 2 := by
            have := j.isLt
            simp [bgkQubits] at *
            omega
          have hjEq : j = bgkWorkEmb 2 ⟨j.val - 6, hq⟩ :=
            Fin.ext (by simp [bgkWorkEmb]; omega)
          rw [hjEq]
          exact congrFun hyw ⟨j.val - 6, hq⟩
      · rfl
      · rfl
  · rw [bgkFrameX_eq_xor_boundary_even 3 (by decide : (0 : Fin 3) < 2) 0]
    decide

end CslibFrontierTests.Computability.Circuit.Quantum.BGKShallowAdvantage
