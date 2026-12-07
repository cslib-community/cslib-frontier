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

/-- Concrete symplectic row and column zero-sum invariance witnesses for a non-zero Pauli frame. -/
example :
    let f : Bool × Bool × Bool × Bool := (true, false, true, true)
    ((bgkSympInner 2 0 f ^^ bgkSympInner 2 1 f) ^^ bgkSympInner 2 2 f) = false ∧
    ((bgkSympInner 0 2 f ^^ bgkSympInner 1 2 f) ^^ bgkSympInner 2 2 f) = false :=
  ⟨bgkSympInner_row_xor 2 _, bgkSympInner_col_xor 2 _⟩

/-- Concrete depth-4 1D-local and depth-6 coherent `QNC⁰` exact-success witnesses at `N = 2`. -/
example :
    let τ := bgkInputTag 2 0 1 2 2
    (bgkLayeredCircuit 2 τ).length = 4 ∧
    (∀ L ∈ bgkLayeredCircuit 2 τ, IsDisjointLayer L) ∧
    (bgkCoherentLayeredCircuit 2).length = 6 ∧
    (∀ L ∈ bgkCoherentLayeredCircuit 2, ∀ g ∈ L, g.arity ≤ 5) ∧
    (Circuit.measure (bgkCircuit 2 τ) (fun _ => false)).toOuterMeasure
      {z | bgkAccepts 2 0 1 2 2 z = true} = 1 ∧
    (Circuit.measure (bgkCoherentCircuit 2)
        (glue (bgkInEmb 2) (bgkEncodeTags 2 τ) (fun _ => false))).toOuterMeasure
      {y | bgkAccepts 2 0 1 2 2 (y ∘ bgkWorkEmb 2) = true} = 1 :=
  ⟨bgkLayeredCircuit_depth 2 _,
   bgkLayeredCircuit_disjoint 2 _,
   bgkCoherentLayeredCircuit_depth 2,
   bgkCoherentLayeredCircuit_gate_arity 2,
   bgkCircuit_measure_accepts_eq_one 2 (by decide) 2 2,
   bgkCoherentCircuit_measure_accepts_eq_one 2 (by decide) 2 2⟩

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
