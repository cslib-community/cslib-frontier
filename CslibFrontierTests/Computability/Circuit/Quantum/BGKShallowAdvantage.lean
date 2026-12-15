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
and `bgkAvgWin_eq_one_of_forall`. -/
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
    bgkAvgWin 2 C₀ = 8 / 9 ∧
    bgkAvgWin 2 Cwin = 1 := by
  intro C₀ Cwin
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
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

/-- Concrete downstream gate-inspection and Pauli-frame checks for `bgkLayeredCircuit`,
`bgkCoherentLayeredCircuit`, and `bgkFrameX_eq_xor_boundary_even`. -/
example :
    let zA : Fin (bgkQubits 3) → Bool := fun q => decide (q = bgkTrackQubit 3 0 ⟨2, by decide⟩)
    let zB : Fin (bgkQubits 3) → Bool := fun q => decide (q = bgkTrackQubit 3 1 ⟨3, by decide⟩)
    (∃ L₀ L₁ L₂ L₃, bgkLayeredCircuit 2 (bgkInputTag 2 0 1 0 0) = [L₀, L₁, L₂, L₃] ∧
      ⟨1, Gate.hadamard, wire1 ⟨0, by decide⟩⟩ ∈ L₀ ∧
      ⟨2, Gate.cz, wire2 (bgkTrackQubit 2 0 ⟨0, by decide⟩)
        (bgkTrackQubit 2 0 ⟨1, by decide⟩) (by decide)⟩ ∈ L₁ ∧
      ⟨2, Gate.swap * place (wire1 1) Gate.hadamard, wire2 (bgkTrackQubit 2 0 (bgkSitePos 2 1))
        (bgkTrackQubit 2 1 (bgkSitePos 2 1)) (by decide)⟩ ∈ L₃) ∧
    (∃ L0 ∈ (bgkCoherentLayeredCircuit 2).take 3,
      ⟨1, Gate.hadamard, wire1 (bgkWorkEmb 2 ⟨0, by decide⟩)⟩ ∈ L0) ∧
    (∃ (gs : Fin 2 → Gate (3 + 2)) (ws : Fin 2 → Fin (3 + 2) ↪ Fin (3 * 2 + bgkQubits 2)),
      (bgkCoherentLayeredCircuit 2)[3]? =
        some ((List.finRange 2).map fun s => ⟨3 + 2, gs s, ws s⟩) ∧
      ws 1 ⟨4, by decide⟩ = bgkWorkEmb 2 (bgkTrackQubit 2 1 (bgkSitePos 2 1)) ∧
      ((gs 1 : Matrix (Fin (3 + 2) → Bool) (Fin (3 + 2) → Bool) ℂ)
          ![false, false, true, true, false] ![false, false, true, false, true] =
        (Gate.swap * place (wire1 (1 : Fin 2)) Gate.hadamard :
          Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) ![true, false] ![false, true])) ∧
    (∃ L4, (bgkCoherentLayeredCircuit 2)[4]? = some L4 ∧
      ⟨2, Gate.controlled Gate.hadamard, wire2 (bgkInEmb 2 0)
        (bgkWorkEmb 2 (bgkTrackQubit 2 0 ⟨1, by decide⟩)) (by decide)⟩ ∈ L4) ∧
    bgkFrameX 3 0 2 0 (fun w => zA w ^^ zB w) = true := by
  intro zA zB
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [bgkLayeredCircuit_eq]
    refine ⟨_, _, _, _, rfl, ?_, ?_, ?_⟩
    · exact List.mem_map.2 ⟨⟨0, by decide⟩, List.mem_finRange ⟨0, by decide⟩, rfl⟩
    · exact List.mem_append_left _ (List.mem_map.2 ⟨0, List.mem_finRange 0, rfl⟩)
    · refine List.mem_flatMap.2 ⟨1, List.mem_finRange 1, ?_⟩
      simp [bgkInputTag]
  · rw [bgkCoherentLayeredCircuit_take_three, bgkLayeredCircuit_eq]
    exact ⟨_, List.mem_cons_self, List.mem_map.2
      ⟨⟨1, Gate.hadamard, wire1 ⟨0, by decide⟩⟩,
        List.mem_map.2 ⟨⟨0, by decide⟩, List.mem_finRange ⟨0, by decide⟩, rfl⟩, rfl⟩⟩
  · obtain ⟨gs, ws, hL3, -, hwork, hmat⟩ := bgkCoherentLayeredCircuit_layer3 2
    refine ⟨gs, ws, hL3, hwork 1 1, ?_⟩
    have hctrl : (fun i : Fin 3 => (![false, false, true, true, false] : Fin (3 + 2) → Bool)
        ⟨i.val, by omega⟩) =
        fun i : Fin 3 => (![false, false, true, false, true] : Fin (3 + 2) → Bool)
        ⟨i.val, by omega⟩ := funext fun i => by fin_cases i <;> rfl
    have htag : bgkTagEquiv.symm (fun i : Fin 3 =>
        (![false, false, true, false, true] : Fin (3 + 2) → Bool) ⟨i.val, by omega⟩) =
        BGKSiteTag.bob 0 :=
      bgkTagEquiv.symm_apply_eq.2 (funext fun i => by fin_cases i <;> rfl)
    have hL : (fun j : Fin 2 => (![false, false, true, true, false] : Fin (3 + 2) → Bool)
        ⟨3 + j.val, by omega⟩) = ![true, false] := funext fun j => by fin_cases j <;> rfl
    have hR : (fun j : Fin 2 => (![false, false, true, false, true] : Fin (3 + 2) → Bool)
        ⟨3 + j.val, by omega⟩) = ![false, true] := funext fun j => by fin_cases j <;> rfl
    rw [hmat, ite_eq_left hctrl, htag, hL, hR]
    simp only [Submonoid.coe_mul]
  · refine ⟨_, bgkCoherentLayeredCircuit_oddLayer 2 0, List.mem_map.2 ⟨0, List.mem_finRange 0, ?_⟩⟩
    rfl
  · rw [bgkFrameX_eq_xor_boundary_even 3 (by decide : (0 : Fin 3) < 2) 0]
    decide

end CslibFrontierTests.Computability.Circuit.Quantum.BGKShallowAdvantage
