/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.Threshold.Parity
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Andreev
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.AndreevAverage
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.AndreevLowerBound
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.AndreevSharp
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.AndreevSignCoherent
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.AndreevTwoBlocks
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.AndreevTwoBlocksLowerBound
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.DepthTwoInputs
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.LTF
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.RandomRestriction
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.ThresholdCounting
import CslibFrontier.Foundations.Combinatorics.ApproximateMajority
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Weighted threshold circuit, LTF, depth-two, and Andreev tests

Concrete witnesses for weighted threshold semantics (nullary gates, repeated-wire cancellation,
free-input counterexample), LTF ties/ranks/forcing, depth-two top-input XOR, sign coherence,
corner cutting, and concrete Andreev circuits (`andreevCircuit`, `andreevWindowedCircuit`,
`andreevSharpCircuit`, `andreevTwoBlocksCircuit`, and `andreevOneOne`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.WeightedThreshold

open Cslib Cslib.Circuits Cslib.Circuits.Boolean.WeightedThreshold
open Cslib.Combinatorics Finset

/-! ### Core weighted-threshold semantics and LTF boundaries -/

example (x₀ : Fin 0 → Bool) (x₁ : Fin 1 → Bool) :
    interpretation ⟨0, Fin.elim0, 0⟩ x₀ = true ∧
    interpretation ⟨0, Fin.elim0, 1⟩ x₀ = false ∧
    interpretation ⟨1, fun _ => 0, 0⟩ x₁ = true ∧
    interpretation ⟨1, fun _ => -1, 0⟩ x₁ = !x₁ 0 :=
  ⟨by norm_num [interpretation], by norm_num [interpretation],
   by norm_num [interpretation], by cases hx : x₁ 0 <;> norm_num [interpretation, hx]⟩

private def cancelLine : Line signature 1 0 := ⟨⟨2, ![3, -3], 0⟩, fun _ => .input 0⟩
private def cancelled : Program signature 1 1 := Program.empty.gate cancelLine
private def repeated : Line signature 1 0 := ⟨⟨2, ![1, 2], 3⟩, fun _ => .input 0⟩

example (x : Fin 1 → Bool) :
    lineWeight cancelLine (.input 0) = 0 ∧
    inputGates cancelled = ∅ ∧
    cancelled.eval interpretation x 0 = true ∧
    lineWeight repeated (.input 0) = 3 ∧
    repeated.eval interpretation x Fin.elim0 = x 0 := by
  have hcancel (gate input : Fin 1) : inputWeight cancelled gate input = 0 := by
    fin_cases gate; fin_cases input
    change lineWeight ((Program.empty.gate cancelLine).lines (Fin.last 0)) (.input 0) = 0
    rw [Program.lines_gate_last]
    dsimp only [lineWeight, Line.mapWires, cancelLine]
    norm_num [Fin.sum_univ_two]
  refine ⟨by dsimp only [lineWeight, cancelLine]; norm_num [Fin.sum_univ_two],
    by ext gate; simp [hcancel], ?_,
    by dsimp only [lineWeight, repeated]; norm_num [Fin.sum_univ_two],
    by cases hx : x 0 <;>
        dsimp only [repeated, Line.eval, interpretation, Function.comp_apply, Wire.elim] <;>
        norm_num [Fin.sum_univ_two, hx]⟩
  change (Program.empty.gate cancelLine).eval interpretation x (Fin.last 0) = true
  rw [Program.eval_gate_last]
  dsimp only [Line.eval, interpretation, cancelLine, Function.comp_apply, Wire.elim]
  norm_num [Fin.sum_univ_two]

/-- Free original-input output counterexample without the gate-output premise. -/
example : ∃ x y : Fin 1 → Bool,
    transcript (Circuit.id signature 1).program x =
      transcript (Circuit.id signature 1).program y ∧
    (Circuit.id signature 1).eval interpretation x ≠
      (Circuit.id signature 1).eval interpretation y := by
  refine ⟨fun _ => false, fun _ => true, funext fun gate => gate.val.elim0,
    fun h => Bool.false_ne_true (congrFun h 0)⟩

/-- LTF ties are accepted, opposite nonzero coefficients share rank, and zero weight is excluded. -/
example :
    let a : Fin 3 → ℝ := fun i => if i = 0 then 1 else if i = 1 then -1 else 0
    ltfEval a 0 (fun _ => true) = true ∧
      ltfWeightRank a 0 = 2 ∧ ltfWeightRank a 1 = 2 ∧ (2 : Fin 3) ∉ ltfSupport a := by
  norm_num [ltfEval, ltfWeightRank, ltfSupport, Fin.sum_univ_succ, Fin.univ_succ,
    Finset.filter_insert, Finset.filter_singleton]

private theorem ltfEval_or (w : Fin 2 → Bool) :
    ltfEval (fun _ : Fin 2 => (1 : ℝ)) 1 w = (w 0 || w 1) := by
  cases h₀ : w 0 <;> cases h₁ : w 1 <;> norm_num [ltfEval, Fin.sum_univ_two, h₀, h₁]

private theorem ltfEval_zero_weight (w : Fin 2 → Bool) :
    ltfEval (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0) 1 w = w 0 := by
  cases h : w 0 <;> norm_num [ltfEval, Fin.sum_univ_two, h]

example :
    ForcedToConst (ltfEval (fun _ : Fin 2 => (1 : ℝ)) 1) {0} (fun _ => true) ∧
    ¬ ForcedToConst (ltfEval (fun _ : Fin 2 => (1 : ℝ)) 1) {0} (fun _ => false) ∧
    ForcedToAtMostOne (ltfEval (fun _ : Fin 2 => (1 : ℝ)) 1) {0} (fun _ => false) ∧
    ¬ ForcedToAtMostOne (ltfEval (fun _ : Fin 2 => (1 : ℝ)) 1) univ (fun _ => false) := by
  simp only [funext ltfEval_or, ForcedToAtMostOne, ForcedToConst, restrictUpdate]
  decide

example :
    ForcedToConst (ltfEval (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0) 1)
      {1} (fun _ => false) ∧
    ForcedToAtMostOne (ltfEval (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0) 1)
      univ (fun _ => false) ∧
    ¬ ForcedToConst (ltfEval (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0) 1)
      univ (fun _ => false) := by
  simp only [funext ltfEval_zero_weight, ForcedToAtMostOne, ForcedToConst, restrictUpdate]
  decide

/-! ### Depth-two top-input circuits, sign coherence, and corner cutting -/

private noncomputable def xorCircuit : Circuit signature 2 1 :=
  depthTwoInputs (G := 1) (fun _ => ⟨2, fun _ => 1, 2⟩) (fun _ => id) (fun _ => -2) (fun _ => 1) 1

example (x : Fin 2 → Bool) : xorCircuit.eval interpretation x 0 = (x 0 ^^ x 1) := by
  rw [xorCircuit, eval_depthTwoInputs]
  simp only [interpretation, Fin.sum_univ_two, Fin.sum_univ_one, id_eq]
  cases x 0 <;> cases x 1 <;> norm_num

example : argWeight (n := 1) ⟨2, ![1, 2], 0⟩ (fun _ => 0) 0 = 3 := by
  simp only [argWeight, lineWeight, inputLine]
  change ∑ a : Fin 2, ![(1 : ℝ), 2] a = 3
  simp [Fin.sum_univ_two]
  norm_num

/-- Mixed signs inside one block fail `IsSignCoherent`; `CubeSplits` holds and fails on corners. -/
example :
    ¬ IsSignCoherent (n := 2) (b := 1) (m := 2) (fun _ t => t) ![1, -1] ∧
    CubeSplits (m := 2) (fun _ s => (s : ℝ)) (3 / 2) ![0, 1] ∧
    CubeSplits (m := 2) (fun _ s => -(s : ℝ)) (-1 / 2) ![0, 0] ∧
    ¬ CubeSplits (m := 2) (fun _ s => -(s : ℝ)) (-1 / 2) ![1, 1] := by
  refine ⟨fun h => ?_, ?_, ?_, ?_⟩
  · rcases h 0 with h | h
    · have := h 1; norm_num at this
    · have := h 0; norm_num at this
  · rw [cubeSplits_iff]
    exact ⟨![false, false], ![true, true], by simp [Fin.sum_univ_two]; norm_num,
      by simp [Fin.sum_univ_two]; norm_num⟩
  · rw [cubeSplits_iff]
    exact ⟨![true, true], ![false, false], by simp [Fin.sum_univ_two]; norm_num,
      by simp [Fin.sum_univ_two]; norm_num⟩
  · rw [cubeSplits_iff]
    rintro ⟨-, z', -, h⟩
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_one] at h
    push_cast at h
    have h₀ : (0 : ℝ) ≤ (z' 0).toNat := Nat.cast_nonneg _
    have h₁ : (0 : ℝ) ≤ (z' 1).toNat := Nat.cast_nonneg _
    linarith

example :
    CutsCorner (fun i j => decide (1 ≤ i ∧ 1 ≤ j)) 0 0 ∧
    ¬ CutsCorner (fun i _ => decide (1 ≤ i)) 0 0 ∧
    CutsCorner (fun i j => decide (3 ≤ i + j)) 1 1 ∧
    strictMajority 2 ![true, false] = false ∧
    ¬ 2 < 2 * #{i | ![true, false] i = false} := by decide

/-! ### Concrete Andreev circuit constructions and evaluations -/

example :
    ((Boolean.Threshold.parityCircuit 2).mapOp ofThreshold).size = 4 ∧
    ((Boolean.Threshold.parityCircuit 2).mapOp ofThreshold).eval interpretation
      ![true, false] 0 = true ∧
    (andreevCircuit 2 2).size = 49 ∧
    (andreevCircuit 2 2).eval interpretation
      (fun i => decide (i = 1 ∨ i = 2 ∨ i = 4)) 0 = true ∧
    (andreevCircuit 2 2).eval interpretation
      (fun i => decide (i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5)) 0 = false ∧
    (andreevSharpCircuit 2 2).size = 35 ∧
    (andreevSharpCircuit 3 2).size = 88 ∧
    (andreevSharpCircuit 4 4).size = 375 ∧
    (andreevTwoBlocksCircuit 4).size = 13 ∧
    (andreevTwoBlocksCircuit 8).size < (andreevSharpCircuit 2 8).size ∧
    andreevSharpThreshold 4 4 (.inr (.inl ⟨53, by decide⟩)) = 54 ∧
    andreevSharpRange 4 4 = 54 := by
  refine ⟨by decide, by
      calc _ = (Boolean.Threshold.parityCircuit 2).eval Boolean.Threshold.interpretation
            ![true, false] 0 := congrFun (Circuit.eval_mapOp _ _) 0
        _ = true := by decide,
    size_andreevCircuit_two_two,
    by rw [eval_andreevCircuit_eq_evalInt]; exact andreevCircuitEvalInt_two_two_mixed.1,
    by rw [eval_andreevCircuit_eq_evalInt]; exact andreevCircuitEvalInt_two_two_mixed.2,
    by rw [size_andreevSharpCircuit]; decide,
    by rw [size_andreevSharpCircuit]; decide,
    by rw [size_andreevSharpCircuit]; decide,
    by rw [size_andreevTwoBlocksCircuit],
    by rw [size_andreevTwoBlocksCircuit, size_andreevSharpCircuit]; decide,
    by decide, by decide⟩

example : andreevSharpTopTable 2 6 (Pi.single 0 true) = 24 := by
  have h : BitString.IsSingle (Pi.single (0 : Fin 2) true) := ⟨0, rfl⟩
  have h0 : (Pi.single (0 : Fin 2) true : BitString 2) ≠ 0 := by decide
  simp [andreevSharpTopTable, h, h0, andreevSharpAmp]

example :
    (andreevWindowedCircuit 2 2 1 4).size = 33 ∧
    (andreevWindowedCircuit 2 2 1 4).eval interpretation
      (fun i => decide (i = 1 ∨ i = 4)) 0 = true ∧
    (andreevWindowedCircuit 2 2 1 4).eval interpretation
      (fun i => decide (i = 1 ∨ i = 4 ∨ i = 5)) 0 = false ∧
    2 * #{w : BitString (2 ^ 2 + 2 * 2) |
      (andreevWindowedCircuit 2 2 1 5).eval interpretation w 0 =
        Boolean.andreev 2 2 w} = 384 := by
  have hin (w : BitString (2 ^ 2 + 2 * 2)) : andreevInWindow 2 2 1 5 w := by
    intro S hS τ
    have hcard : #S ≤ 1 :=
      (Finset.card_le_card ((mem_andreevPrefixSubsets S).mp hS)).trans
        (by rw [card_andreevPrefixCoords (by decide : 1 ≤ 2)])
    have hX := andreevTableScore_bounds 2 2 S w
    have ht := andreevBlockSum_bounds 2 2 S w
    cases τ <;>
      simp only [andreevWindowLower, andreevWindowCenter, andreevStairForm, ↓reduceIte,
        Bool.false_eq_true, Nat.cast_mul, Nat.cast_ofNat] <;>
      omega
  refine ⟨by rw [size_andreevWindowedCircuit (by decide)]; rfl,
    by rw [eval_andreevWindowedCircuit_eq_evalInt]; decide,
    by rw [eval_andreevWindowedCircuit_eq_evalInt]; decide, by
      simp_rw [fun w => eval_andreevWindowedCircuit_eq_subcubeEval_of_inWindow (hin w) 0]
      exact (two_mul_card_andreevSubcubeEval_eq_andreev (by decide) 2).trans (by decide)⟩

/-- Concrete sign-coherent depth-two circuit for `andreev 1 1` with two bottom gates. -/
private noncomputable def andreevOneOne : Circuit signature (2 ^ 1 + 1 * 1) 1 :=
  depthTwoInputs (G := 2) (fun j => ⟨2, ![![1, 1], ![1, -1]] j, ![2, 1] j⟩)
    (fun j => ![![1, 2], ![0, 2]] j) ![1, 1] 0 1

example :
    andreevOneOne.Computes interpretation (single (Boolean.andreev 1 1)) ∧
      (∀ k ∈ outputBottomGates andreevOneOne 0,
        IsSignCoherent (Boolean.andreevBlockVar 1 1) (inputWeight andreevOneOne.program k)) := by
  have h11 (x : BitString (2 ^ 1 + 1 * 1)) :
      Boolean.andreev 1 1 x = if x 2 then x 1 else x 0 := by
    rw [andreev_eq_table_parities]
    have hp : andreevParities 1 1 x = fun _ => x 2 := by
      funext j
      fin_cases j
      have huniv : (univ : Finset (Fin 1)) = {0} := rfl
      simp only [andreevParities, parity, huniv, parityOn_singleton]
      rfl
    rw [hp]
    cases x 2 <;> rfl
  refine ⟨fun x => funext fun o => ?_, ?_⟩
  · fin_cases o
    change andreevOneOne.eval interpretation x 0 = Boolean.andreev 1 1 x
    rw [andreevOneOne, eval_depthTwoInputs, h11]
    simp only [interpretation, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.zero_apply, zero_mul, sum_const_zero, add_zero]
    have key (a b c : Bool) :
        decide ((1 : ℝ) ≤ 1 * ((decide ((2 : ℝ) ≤ 1 * (b.toNat : ℝ) + 1 * (c.toNat : ℝ))).toNat : ℝ)
          + 1 * ((decide ((1 : ℝ) ≤ 1 * (a.toNat : ℝ) + -1 * (c.toNat : ℝ))).toNat : ℝ)) =
          if c = true then b else a := by
      cases a <;> cases b <;> cases c <;> norm_num
    exact key (x 0) (x 1) (x 2)
  · obtain ⟨top, htop⟩ : ∃ top, andreevOneOne.outputs 0 = .gate top := ⟨_, rfl⟩
    intro k hk
    rw [outputBottomGates_of_gate htop] at hk
    refine isSignCoherent_inputWeight_depthTwoInputs _ _ _ _ _ (fun j i => ?_) htop hk
    rcases le_total 0 (argWeight _ _ (Boolean.andreevBlockVar 1 1 i 0)) with h | h
    · exact Or.inl fun t => by fin_cases t; exact h
    · exact Or.inr fun t => by fin_cases t; exact h

end CslibFrontierTests.WeightedThreshold
