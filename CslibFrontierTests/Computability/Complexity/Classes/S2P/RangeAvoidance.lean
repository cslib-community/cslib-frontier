/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.S2P.RangeAvoidance
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-!
# Tests for `S2P.RangeAvoidance`

Concrete witnesses exercising `validLeaf1`, `validLeaf2`, `leafBit1`, `leafBit2`,
`inRangeViaG1_sound`, `avoidSelectBits_spec`, `computableInPolyTime_avoidSelectBits`, and
`rangeAvoidance_sv_FS2P` on length-doubling maps and De Morgan circuits.
-/

namespace CslibFrontierTests.S2PRangeAvoidance

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Turing.MultiTapeTM

/-- Concrete positive and negative witnesses for `validLeaf1`, `validLeaf2`, `leafBit1`, `leafBit2`,
and `inRangeViaG1_sound` at `N = 1`. -/
example (r₁ y : List Bool) (hIn : inRangeViaG1 (fun x => x ++ x) 1 r₁ y = true) :
    let C : List Bool → List Bool := fun x => x ++ x
    let d := HistreeDesc.inRange [false]
    validLeaf1 1 [false, true, true, false] = true ∧
    validLeaf1 1 [false, true, true, true] = false ∧
    validLeaf1 1 [false, true, false] = false ∧
    validLeaf2 1 [false, true, false, false] = true ∧
    validLeaf2 1 [true, false, false, false] = false ∧
    validLeaf2 1 [false, true, false, true] = false ∧
    leafBit1 C 1 [false, false, false, false] d = true ∧
    leafBit1 C 1 [false, true, false, false] d = false ∧
    leafBit2 C 1 [false] [false, false, false, true] d = true ∧
    (∃ x : List Bool, x.length = 1 ∧ C x = y) := by
  intro C d
  have hC : ∀ x : List Bool, x.length = 1 → (C x).length = 2 * 1 := by
    intro x hx; simp [C, hx]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_, inRangeViaG1_sound hC r₁ y hIn⟩
  unfold leafBit2
  by_cases h : inRangeViaG1 C 1 [false] [false, true] = true
  · obtain ⟨x, hx, hCx⟩ := inRangeViaG1_sound hC [false] [false, true] h
    rcases x with _ | ⟨b, _ | _⟩
    · simp at hx
    · cases b <;> simp [C] at hCx
    · simp at hx
  · simp [validLeaf2, Bool.eq_false_iff.2 h]

/-- Concrete two-tree range-avoidance witness on the doubling map `C x := x ++ x` (`N = 1`):
`avoidSelectBits_spec` yields a canonical witness `w*` of length `avoidWitnessLen 1` and a 2-bit
non-image `y*` (`y* ≠ [false, false]` and `y* ≠ [true, true]`) selected symmetrically against an
arbitrary challenger `w'`, and `avoidSelectBits` runs in polynomial time on `C`. -/
example :
    let C : List Bool → List Bool := fun x => x ++ x
    (∃ wstar ystar : List Bool,
      wstar.length = avoidWitnessLen 1 ∧
      ystar.length = 2 ∧
      ystar ≠ [false, false] ∧ ystar ≠ [true, true] ∧
      ∀ w' : List Bool,
        avoidSelectBits C 1 wstar w' = ystar ∧ avoidSelectBits C 1 w' wstar = ystar) ∧
    ComputableInPolyTime (fun p : List Bool × List Bool => avoidSelectBits C 1 p.1 p.2)
      (encProd encBits encBits) encBits := by
  intro C
  have hC : ∀ x : List Bool, x.length = 1 → (C x).length = 2 * 1 := by
    intro x hx; simp [C, hx]
  obtain ⟨wstar, ystar, hw, hy, hnon, hsel⟩ := avoidSelectBits_spec (C := C) (N := 1) le_rfl hC
  refine ⟨⟨wstar, ystar, hw, hy, (hnon [false] rfl).symm, (hnon [true] rfl).symm, hsel⟩, ?_⟩
  exact computableInPolyTime_avoidSelectBits (encP := encBool) (par := fun _ => false)
    (N := fun _ => 1) (wY := Prod.fst) (wN := Prod.snd) (C := fun _ x => C x)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by dsimp only [C]; fun_prop)

/-- Concrete De Morgan circuit `x ↦ (x, ¬x)` exercising `rangeAvoidance_sv_FS2P` and
`avoidCircuitSelector`. -/
example :
    let idNotCircuit : Circuit signature 1 2 :=
      ⟨Program.empty.gate ⟨Op.not, ![Wire.input 0]⟩, ![Wire.input 0, Wire.gate 0]⟩
    ComputableInPolyTime avoidCircuitSelector (encProd encCode (encProd encBits encBits)) encBits ∧
    ∃ (p : Polynomial ℕ) (wstar ystar : List Bool),
      wstar.length = p.eval (encCode idNotCircuit.code).length ∧
      ystar.length = 2 ∧
      (∀ x : Fin 1 → Bool, List.ofFn (idNotCircuit.eval interpretation x) ≠ ystar) ∧
      ∀ w' : List Bool, w'.length = p.eval (encCode idNotCircuit.code).length →
        avoidCircuitSelector (idNotCircuit.code, (wstar, w')) = ystar ∧
        avoidCircuitSelector (idNotCircuit.code, (w', wstar)) = ystar := by
  intro idNotCircuit
  obtain ⟨hcomp, p, hspec⟩ := rangeAvoidance_sv_FS2P
  obtain ⟨wstar, ystar, hw, hy, hnon, hsel⟩ := hspec (N := 1) le_rfl idNotCircuit
  exact ⟨hcomp, p, wstar, ystar, hw, hy, hnon, hsel⟩

end CslibFrontierTests.S2PRangeAvoidance
