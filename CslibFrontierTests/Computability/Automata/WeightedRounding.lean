/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Automata.Weighted.Tabulated
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum
public meta import CslibFrontier.Computability.Automata.Weighted.Tabulated
public meta import Mathlib.Algebra.Order.Ring.Unbundled.Rat

/-!
# Boundary witnesses for rounding signed weighted automata

These ordinary-import clients check cancellation of large signed residual coordinates, duplicate
letters, an inexact terminal estimate with no rounds, and elimination of a natural bad-event
count computed using a negative transition weight.
An asymmetric, noncommuting two-position example checks the reading order and the multiplicities
in the exact mean, then executes the prepared derandomizer.
-/

-- This regression module checks ordinary imports and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Automata.WeightedRounding

open Cslib.Automata.Weighted Matrix

private def cancellationRep : Rep ℚ Bool (Fin 2) where
  lam := ![1, 1]
  mu b := if b then !![20, -18; -18, 20] else !![10, -9; -9, 10]
  gam := ![1, 0]

private def cancellationStep : Rep.RoundingStep ℚ Bool (Fin 2) :=
  ⟨id, cancellationRep.gam⟩

private def cancellationPrediction : Fin 2 → ℚ := ![3 / 4, 3 / 4]

-- The transition is signed, and the two defect coordinates are large and opposite.
example : cancellationRep.mu false 0 1 = -9 ∧
    ((2 : ℚ)⁻¹ • (cancellationRep.mu true *ᵥ cancellationRep.gam +
      cancellationRep.mu false *ᵥ cancellationRep.gam) - cancellationPrediction) 0 = 57 / 4 ∧
    ((2 : ℚ)⁻¹ • (cancellationRep.mu true *ᵥ cancellationRep.gam +
      cancellationRep.mu false *ᵥ cancellationRep.gam) - cancellationPrediction) 1 = -57 / 4 := by
  norm_num [cancellationRep, cancellationPrediction, mulVec, dotProduct, Fin.sum_univ_two]

-- The directional residual is nevertheless zero; the chosen branch improves the mean by 1/2.
example :
    (cancellationRep.round [cancellationStep] cancellationRep.lam cancellationPrediction).word =
      [false] ∧
    (cancellationRep.round [cancellationStep] cancellationRep.lam cancellationPrediction).residual =
      0 ∧
    (cancellationRep.round [cancellationStep] cancellationRep.lam
      cancellationPrediction).improvement = 1 / 2 := by
  norm_num [Rep.round, cancellationRep, cancellationStep, cancellationPrediction,
    Cslib.PessimisticEstimator.greedyStep, mulVec, vecMul, dotProduct, Fin.sum_univ_two]

private def scalarRep : Rep ℚ Bool Unit where
  lam := 1
  mu _ := 1
  gam := 1

private def repeatedLetterStep : Rep.RoundingStep ℚ Bool Unit := ⟨fun _ => false, 1⟩

-- Duplicate letters have no greedy improvement, and the residual coefficient one is sharp.
example : (scalarRep.round [repeatedLetterStep] scalarRep.lam 0).word = [false] ∧
    scalarRep.series (scalarRep.round [repeatedLetterStep] scalarRep.lam 0).word = 1 ∧
    (scalarRep.round [repeatedLetterStep] scalarRep.lam 0).residual = 1 ∧
    (scalarRep.round [repeatedLetterStep] scalarRep.lam 0).improvement = 0 := by
  norm_num [Rep.round, Rep.series, Rep.tail, scalarRep, repeatedLetterStep,
    Cslib.PessimisticEstimator.greedyStep, mulVec, vecMul, dotProduct]

-- With no choices, a wrong terminal estimate is corrected even when the correction is negative.
example : (scalarRep.round [] scalarRep.lam 2).word = [] ∧
    (scalarRep.round [] scalarRep.lam 2).residual = -1 ∧
    (scalarRep.round [] scalarRep.lam 2).improvement = 0 ∧ scalarRep.series [] = 1 := by
  norm_num [Rep.round, Rep.series, Rep.tail, scalarRep, dotProduct]

private def parityRep : Rep ℚ Bool (Fin 2) where
  lam := ![1 / 2, 1 / 2]
  mu b := if b then !![1, 0; 0, -1] else 1
  gam := ![1, 1]

private def parityStep : Rep.RoundingStep ℚ Bool (Fin 2) := ⟨id, parityRep.gam⟩

-- This representation has a negative transition but its one-letter values are the bad count.
example : (parityRep.round [parityStep] parityRep.lam ![1, 0]).word = [true] := by
  norm_num [Rep.round, parityRep, parityStep, Cslib.PessimisticEstimator.greedyStep,
    mulVec, dotProduct, Fin.sum_univ_two]

-- Exercise the public count-elimination theorem with a nonconstant, natural-valued objective.
example : ((parityRep.round [parityStep] parityRep.lam ![1, 0]).word).count false = 0 := by
  apply parityRep.round_natCost_eq_zero [parityStep] ![1, 0] (fun w => w.count false)
  · intro w hw
    have hw : w = [true] ∨ w = [false] := by
      simpa [parityStep, List.sections] using hw
    rcases hw with rfl | rfl <;>
      norm_num [Rep.series, Rep.tail, parityRep, mulVec, dotProduct, Fin.sum_univ_two]
  · norm_num [Rep.round, parityRep, parityStep, Cslib.PessimisticEstimator.greedyStep,
      mulVec, vecMul, dotProduct, Fin.sum_univ_two, vecHead, vecTail, Function.comp_apply]

private def asymmetricRep : Rep ℚ ℕ (Fin 2) where
  lam := ![1, 0]
  mu
    | 0 => !![1, 2; 0, 1]
    | 1 => !![1, 0; 3, 1]
    | _ => 1
  gam := ![1, 0]

private def asymmetricRounds : List (Bool → ℕ) :=
  [fun _ => 0, fun b => if b then 1 else 2]

-- The first position repeats a letter: each of the two words occurs twice among four choices.
example : ((asymmetricRounds.map fun a => [a true, a false]).sections).count [0, 1] = 2 ∧
    ((asymmetricRounds.map fun a => [a true, a false]).sections).count [0, 2] = 2 ∧
    (asymmetricRounds.map fun a => [a true, a false]).sections.length = 4 := by
  decide

-- Reversing the reading order, or transposing both matrices, would change the first value to one.
example : asymmetricRep.series [0, 1] = 7 ∧ asymmetricRep.series [1, 0] = 1 := by
  norm_num [Rep.series, Rep.tail, asymmetricRep, mulVec, dotProduct, Fin.sum_univ_two]

-- The scalar mean theorem must retain multiplicity and divide 7 + 7 + 1 + 1 by 2².
example : asymmetricRep.lam ⬝ᵥ asymmetricRep.meanTail asymmetricRounds = 4 := by
  rw [asymmetricRep.dotProduct_meanTail_eq]
  norm_num [asymmetricRounds, List.sections, Rep.tail, asymmetricRep,
    mulVec, dotProduct, Fin.sum_univ_two]

-- Execute the prepared pass: the second position chooses the identity matrix, giving value one.
example : asymmetricRep.derandomize asymmetricRounds = [0, 2] ∧
    asymmetricRep.series (asymmetricRep.derandomize asymmetricRounds) = 1 := by
  norm_num [Rep.derandomize, Rep.prepare, Rep.round, Rep.series, Rep.tail,
    asymmetricRounds, asymmetricRep, Cslib.PessimisticEstimator.greedyStep,
    mulVec, vecMul, dotProduct, Fin.sum_univ_two, vecHead, vecTail, Function.comp_apply]

-- Evaluate the tabulated implementation itself, without rewriting to the generic one.
set_option linter.hashCommand false in
#guard asymmetricRep.derandomizeTabulated asymmetricRounds == [0, 2]

-- Sixty-four signed parity rounds exercise stored suffixes and prefix rows. Ties select true
-- until the final choice, which is false to leave an odd number of true letters.
set_option linter.hashCommand false in
#guard parityRep.derandomizeTabulated (List.replicate 64 id) ==
  List.replicate 63 true ++ [false]

end CslibFrontierTests.Computability.Automata.WeightedRounding
