/-
Copyright (c) 2026 Erik Demaine, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Daniel M. Borkhus
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PCP.WrappedDeBruijnAffineInput
import CslibFrontier.Computability.PCP.WrappedDeBruijnRouting
import CslibFrontier.Computability.PCP.WrappedDeBruijnSwitchSchedule
meta import CslibFrontier.Computability.PCP.WrappedDeBruijnColoring
meta import CslibFrontier.Computability.PCP.WrappedDeBruijnVertexTerms
import Mathlib.Data.Fin.VecNotation

/-!
# Wrapped de Bruijn PCP tests

Boundary checks for wrapped de Bruijn clock selection, vertex packing, affine shifts, coloring
instances, unique walks, static routing and switch schedules, and vertex-term evaluation.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.PCPWrappedDeBruijn

open Cslib Cslib.BinaryField Cslib.PCP Polynomial

/-! ### Clock selection, vertex packing, and affine shifts -/

-- A zero request uses two layers, and three requested layers round up to four.
set_option linter.hashCommand false in
#guard wrappedDeBruijnClockCode 0 == 3 && wrappedDeBruijnClockCode 3 == 7

-- A four-vertex packed domain needs a degree-three target, even at a power-of-two count.
set_option linter.hashCommand false in
#guard wrappedDeBruijnTargetCode 0 == 0 && wrappedDeBruijnTargetCode 4 == 11

-- The verifier threshold is 200 here, so the next field has 256 elements.
set_option linter.hashCommand false in
#guard wrappedDeBruijnVerifierFieldCode 1 1 2 == 283 &&
  wrappedDeBruijnVerifierFieldCode 1 1 1 == 0

-- The coefficient word drops the degree-eight bit of code 283 and retains its low bit.
set_option linter.hashCommand false in
#guard wrappedDeBruijnVerifierModulusTail 1 1 2 ==
    [true, true, false, true, true, false, false, false] &&
  wrappedDeBruijnVerifierModulusTail 1 1 1 == []

-- In the four-layer clock, X² reduces to X + 1. The same payload follows both layer words.
set_option linter.hashCommand false in
#guard wrappedDeBruijnVertexWord [true, true] 0 [false, true] == [false, false, false, true] &&
  wrappedDeBruijnVertexWord [true, true] 3 [false, true] == [true, true, false, true]

-- The prefix selects the last layer regardless of the payload. A short prefix cannot match.
set_option linter.hashCommand false in
#guard wrappedDeBruijnLayerIndex? [true, true] 3 [true, true, false, true] == some 3 &&
  wrappedDeBruijnLayerIndex? [true, true] 3 [true] == none

-- Layer three and payload two select the third entry in the fourth row. Short rows reject.
set_option linter.hashCommand false in
#guard wrappedDeBruijnConstraint? [[], [], [], [4, 7, 9]] [true, true] 3
    [true, true, false, true] == some 9 &&
  wrappedDeBruijnConstraint? [[], [], [], [4, 7]] [true, true] 3
    [true, true, false, true] == none

-- Tabulation preserves the layer and payload orders and gives one column at width zero.
set_option linter.hashCommand false in
#guard wrappedDeBruijnConstraint?
    (wrappedDeBruijnConstraintTable 4 2 fun layer word =>
      10 * layer + (if word[1]? == some true then 2 else 1))
    [true, true] 3 [true, true, false, true] == some 32 &&
  wrappedDeBruijnConstraintTable 2 0 (fun layer word => layer + word.length) == [[0], [1]]

-- The second bit alone selects the modulus. All four bits exercise the two cancellations.
set_option linter.hashCommand false in
#guard wrappedDeBruijnShiftWord [true, true] 2 [false, true, false, false] ==
    [true, true, true, false, false, false] &&
  wrappedDeBruijnShiftWord [true, true] 2 [true, true, true, true] ==
  [false, true, false, false, false, true]

-- The high layer and last payload bits differ on both the interior and wrap transitions.
set_option linter.hashCommand false in
#guard wrappedDeBruijnCorrectionBits 2 3 2 [false, true, true, false] true ==
    [false, true, true, false] &&
  wrappedDeBruijnCorrectionBits 2 3 3 [true, true, false, false] true ==
    [true, true, true, false]

-- The zero and one successors use different slots, including on the wrap to layer zero.
set_option linter.hashCommand false in
#guard List.ofFn (wrappedDeBruijnLocalQueryIndices 2 3 2 [false, true, true, false]) == [0, 4, 8] &&
  List.ofFn (wrappedDeBruijnLocalQueryIndices 2 3 3 [true, true, false, true]) == [0, 17, 13]

-- The packed successor agrees on an ordinary transition and on the transition to layer zero.
set_option linter.hashCommand false in
#guard wrappedDeBruijnNeighborWord [true, true] 3 2 [false, true, true, false] true ==
    [true, true, true, true] &&
  wrappedDeBruijnNeighborWord [true, true] 3 3 [true, true, false, true] false ==
    [false, false, true, false]

/-! ### Vertex terms over GF(4) on both layers of the two-layer clock -/

meta def vertexAccepts (layer : ℕ) (payload : List Bool) (colors : Fin 3 → ℕ) : Bool :=
  !(layer == 1 && payload == [true] && colors 1 == 1 && colors 2 == 0)

meta def evalVertexSlice (layer : ℕ) (bit : Bool) (oneSlot : ℕ) : List Bool :=
  let packed := wrappedDeBruijnVertexWord [true] layer [bit]
  let terms := wrappedDeBruijnVertexTerms [true] [true, true] 1 [[], [true]] packed vertexAccepts
  evalPolynomialWords (powerMulTable [true, true, true]) terms
    ((List.range 18).map fun i => if i == oneSlot then [true] else [])

-- At layer one and payload one, slots 17 and 13 hold the zero and one successors.
set_option linter.hashCommand false in
#guard evalVertexSlice 1 true 17 == [true, false] && evalVertexSlice 1 true 13 == [false, false]

-- With the same colors in successor order, changing either the layer or payload accepts.
set_option linter.hashCommand false in
#guard evalVertexSlice 0 true 15 == [false, false] && evalVertexSlice 1 false 5 == [false, false]

/-! ### Coloring instances, unique walks, and affine input -/

example : (wrappedDeBruijnQueryIndex (.inr (.inr ![1, 0, 1, 0]))).val = 7 := by
  rw [wrappedDeBruijnQueryIndex_correction]
  decide

-- With one-bit words and one layer, the zero edge at the zero word is a loop.
example : ¬ (⟨0, 0, fun _ c => c 1 ≠ c 0⟩ : WrappedDeBruijnColoringInstance Bool).Satisfiable := by
  rintro ⟨color, hcolor⟩
  have hloop : wrappedDeBruijnSuccessor 0 ((0, 0) : WrappedDeBruijnVertex 0 0) = (0, 0) := by
    decide
  have h := hcolor (0, 0)
  simp only [WrappedDeBruijnColoringInstance.Valid, hloop] at h
  exact h rfl

-- With two layers, coloring by the layer parity differs from both successors everywhere.
example : (⟨1, 1, fun _ c => c 1 ≠ c 0 ∧ c 2 ≠ c 0⟩ :
    WrappedDeBruijnColoringInstance Bool).Satisfiable := by
  refine ⟨fun v => decide (v.2 = 0), ?_⟩
  unfold WrappedDeBruijnColoringInstance.Valid
  decide

example : wrappedDeBruijnWalk ((![1, 0, 0], 0) : WrappedDeBruijnVertex 2 2) ![1, 1, 0] =
    (![1, 1, 1], 0) := by
  decide

-- Width two: existence and uniqueness for two-bit walks from layer zero.
example : ∀ w₀ w₁ u₀ u₁ : ZMod 2, ∃ b₀ b₁ : ZMod 2,
    (wrappedDeBruijnWalk ((![w₀, w₁], 0) : WrappedDeBruijnVertex 1 0) ![b₀, b₁]).1 =
      ![u₀, u₁] := by
  decide

example : ∀ w₀ w₁ b₀ b₁ c₀ c₁ : ZMod 2,
    (wrappedDeBruijnWalk ((![w₀, w₁], 0) : WrappedDeBruijnVertex 1 0) ![b₀, b₁]).1 =
      (wrappedDeBruijnWalk ((![w₀, w₁], 0) : WrappedDeBruijnVertex 1 0) ![c₀, c₁]).1 →
      b₀ = c₀ ∧ b₁ = c₁ := by
  decide

-- A two-layer clock and one payload bit give eight distinct points in a degree-three quotient.
example :
    ((BitString.enumList 3).map (AdjoinRoot.mk ((X : (ZMod 2)[X]) ^ 3) ∘ polyOfBits)).Nodup := by
  let p : (ZMod 2)[X] := X - C 1
  let _ : Fact (Irreducible p) := ⟨irreducible_X_sub_C 1⟩
  have hdegree : p.natDegree = 1 := natDegree_X_sub_C 1
  have horder : orderOf (1 : (AdjoinRoot p)ˣ) + 1 = 2 ^ p.natDegree := by simp [hdegree]
  have hwidth : p.natDegree + 0 + 1 < ((X : (ZMod 2)[X]) ^ 3).natDegree := by
    simp [hdegree]
  simpa only [hdegree] using (wrappedDeBruijnEmbedding_evaluationDomain_enumList
    (k := 0) (1 : (AdjoinRoot p)ˣ) horder hwidth).1

-- The two-layer clock prepares the full-width verifier input for an address-dependent term.
example :
    let input := wrappedDeBruijnAffineInput [true] 0 1 [⟨[true], [18]⟩] 8 9
    let q := polyOfBits (input.modulusTail ++ [true])
    input.slots.length = 18 ∧ input.pointWidth = q.natDegree ∧
      (input.roots.map (AdjoinRoot.mk q ∘ polyOfBits)).Nodup ∧
      BinaryField.fieldOfBits (BinaryField.modulusBasis input.modulusTail) [false, false, true] =
        AdjoinRoot.root q ^ 2 := by
  let _ : Fact (Irreducible (polyOfBits ([true] ++ [true]))) := ⟨by
    change Irreducible (polyOfBits (3 : ℕ).bits)
    rw [polyOfBits_bits]
    exact (isIrreducibleCode_iff 3).mp (by decide)⟩
  obtain ⟨_, hwidth, hroots, _⟩ := wrappedDeBruijnAffineInput_domain [true] (k := 0) 1
    [⟨[true], [18]⟩] 8 9 (1 : (AdjoinRoot (polyOfBits ([true] ++ [true])))ˣ) (by
      rw [orderOf_one]
      decide)
  refine ⟨by simp only [wrappedDeBruijnAffineInput, List.length_ofFn], hwidth, hroots, ?_⟩
  have hword := wrappedDeBruijnAffineInput_rootWord [true] 0 1 [⟨[true], [18]⟩] 8 9
    [false, false, true] (by simp [wrappedDeBruijnAffineInput])
  rw [hword.2, show polyOfBits [false, false, true] = X ^ 2 from
    polyOfBits_replicate_append_true 2, map_pow, AdjoinRoot.mk_X]

/-! ### Routes, wires, and static switch schedules -/

private abbrev V : Type := WrappedDeBruijnVertex 0 1

private def zeroDir : V → ZMod 2 := fun _ => 0

private def src : Bool → V := fun b => (![if b then 1 else 0], 0)

example : wrappedDeBruijnRoute zeroDir (src true) 2 = (![1], 0) ∧
    (∃ v u : V, v.2 ≠ u.2 ∧
      wrappedDeBruijnRoute zeroDir v 1 = wrappedDeBruijnRoute zeroDir u 0) := by
  decide

example : ∃ color : V → Bool, color (src false) = false ∧ color (src true) = true ∧
    ∀ v, (wrappedDeBruijnWireInstance Bool 0 1 fun v => if v.2 = 0 then some 0 else none).Valid
      color v := by
  obtain ⟨color, hsrc, hvalid⟩ := exists_color_wrappedDeBruijnWireInstance
    (A := Bool) (wire := fun v => if v.2 = 0 then some 0 else none) (dir := zeroDir)
    (src := src) (t := 1) le_rfl (by decide) (by decide) (by decide) (by decide) id
  exact ⟨color, hsrc false, hsrc true, hvalid⟩

-- Two wires entering one vertex force equal source colors.
example (color : V → Bool)
    (hvalid : ∀ v, (wrappedDeBruijnWireInstance Bool 0 1
      fun v => if v.2 = 0 then some (if v.1 0 = 0 then 0 else 1) else none).Valid color v) :
    color (src false) = color (src true) := by
  have h0 := color_wrappedDeBruijnSuccessor_eq (hvalid (src false)) (d := 0) (by decide)
  have h1 := color_wrappedDeBruijnSuccessor_eq (hvalid (src true)) (d := 1) (by decide)
  have hmeet : wrappedDeBruijnSuccessor 0 (src false) = wrappedDeBruijnSuccessor 1 (src true) := by
    decide
  rw [← h0, ← h1, hmeet]

-- Swap `00` and `01`, fix `10`, wrapping from layer 2 on `m = 4` (visiting layers 2, 3, 4, 0).
example :
    ∃ dir : WrappedDeBruijnVertex 1 4 → ZMod 2,
      (wrappedDeBruijnRoute dir (![0, 0], 2) 4).1 = ![0, 1] ∧
      (wrappedDeBruijnRoute dir (![0, 1], 2) 4).1 = ![0, 0] ∧
      (wrappedDeBruijnRoute dir (![1, 0], 2) 4).1 = ![1, 0] := by
  let π : Equiv.Perm (Fin 2 → ZMod 2) := Equiv.swap ![0, 0] ![0, 1]
  obtain ⟨dir, hroute, _hinj⟩ :=
    exists_wrappedDeBruijnRoute_perm (k := 1) (m := 4) π (2 : Fin 5) (by decide)
  refine ⟨dir, ?_, ?_, ?_⟩
  · simpa [π, Equiv.swap_apply_left] using hroute ![0, 0]
  · simpa [π, Equiv.swap_apply_right] using hroute ![0, 1]
  · have hne0 : (![1, 0] : Fin 2 → ZMod 2) ≠ ![0, 0] := by decide
    have hne1 : (![1, 0] : Fin 2 → ZMod 2) ≠ ![0, 1] := by decide
    simpa [π, Equiv.swap_apply_of_ne_of_ne hne0 hne1] using hroute ![1, 0]

-- Width one on a single layer (`(k, m) = (0, 0)` boundary): one step swaps the two words.
example :
    ∃ dir : WrappedDeBruijnVertex 0 0 → ZMod 2,
      (wrappedDeBruijnRoute dir (![0], 0) 1).1 = ![1] ∧
      (wrappedDeBruijnRoute dir (![1], 0) 1).1 = ![0] := by
  let π : Equiv.Perm (Fin 1 → ZMod 2) := Equiv.swap ![0] ![1]
  obtain ⟨dir, hroute, _hinj⟩ :=
    exists_wrappedDeBruijnRoute_perm (k := 0) (m := 0) π (0 : Fin 1) (by decide)
  refine ⟨dir, ?_, ?_⟩
  · simpa [π, Equiv.swap_apply_left] using hroute ![0]
  · simpa [π, Equiv.swap_apply_right] using hroute ![1]

end CslibFrontierTests.PCPWrappedDeBruijn
