/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests of tensor cross reconstruction and quantum pivot detection)

import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.QuantumCross
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
The two-bit NAND constraint has three satisfying boundary assignments. The cross selected at
the all-false pair incorrectly predicts one at the all-true pair; its bordered determinant is
`-1`, so the quantum discrepancy predicate detects the missing pivot. The network has no
internal edges, exercising the single empty internal assignment in contraction.
-/

-- This test module intentionally exports no declarations.
set_option linter.privateModule false

open Cslib.Circuits.Frontier Cslib.Quantum Matrix
open scoped BigOperators

namespace CslibFrontierTests.QuantumTensorCross

private def nandNetwork : OpenBitNetwork ℚ (Unit ⊕ Unit) Unit Empty where
  src := Empty.elim
  tgt := Empty.elim
  site _ := ()
  tensor _ _ x := if x (.inl ()) && x (.inr ()) then 0 else 1
  tensor_congr _ _ _ _ := rfl
  exterior_congr _ _ x y h := by
    rw [h (.inl ()) rfl, h (.inr ()) rfl]

private def selected : Fin 1 → (Unit → Bool) := fun _ _ => false

private theorem selected_core : nandNetwork.boundaryMatrix.submatrix selected selected = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [OpenBitNetwork.boundaryMatrix, TensorNetwork.contraction, nandNetwork, selected]

-- The all-true entry is zero, whereas the selected cross predicts one.
private theorem missing_pivot :
    nandNetwork.boundaryMatrix (fun _ => true) (fun _ => true) ≠
      crossInterpolation nandNetwork.boundaryMatrix selected selected
        (fun _ => true) (fun _ => true) := by
  rw [crossInterpolation_apply, selected_core]
  norm_num [OpenBitNetwork.boundaryMatrix, TensorNetwork.contraction, nandNetwork, selected,
    dotProduct, Fin.sum_univ_one]

example : crossResidualNumerator nandNetwork.boundaryMatrix selected selected
    (fun _ => true) (fun _ => true) = -1 := by
  rw [crossResidualNumerator_eq (by simp [selected_core]), crossInterpolation_apply, selected_core]
  norm_num [OpenBitNetwork.boundaryMatrix, TensorNetwork.contraction, nandNetwork, selected,
    dotProduct, Fin.sum_univ_one]

-- The oracle recognizes the actual exceptional boundary pair, regardless of the numbering.
example (index : Fin 4 ≃ (Unit → Bool) × (Unit → Bool)) :
    nandNetwork.crossOracle selected selected index
      (index.symm ((fun _ => true), (fun _ => true))) = true := by
  simp only [OpenBitNetwork.crossOracle, Equiv.apply_symm_apply, decide_eq_true_eq]
  exact (crossResidualNumerator_ne_zero_iff (by simp [selected_core]) _ _).mpr missing_pivot

example :
    (nandNetwork.cap (Equiv.emptySum Empty (Unit ⊕ Unit)) (fun _ _ => 1)).contraction
      Empty.elim = 3 := by
  let : DecidableEq Unit := Classical.decEq _
  rw [OpenBitNetwork.contraction_cap_eq_sum_boundaryMatrix]
  simp only [OpenBitNetwork.boundaryMatrix]
  rw [← (Equiv.funUnique Unit Bool).symm.sum_comp, Fintype.sum_bool,
    ← (Equiv.funUnique Unit Bool).symm.sum_comp, Fintype.sum_bool,
    ← (Equiv.funUnique Unit Bool).symm.sum_comp, Fintype.sum_bool]
  norm_num [OpenBitNetwork.boundaryMatrix, TensorNetwork.contraction, nandNetwork,
    Equiv.funUnique]

-- In this concrete constraint, the reconstruction alternative is false; the theorem supplies
-- an actual successful search stage and a nontrivial rank lower bound.
example (index : Fin 4 ≃ (Unit → Bool) × (Unit → Bool)) :
    1 < nandNetwork.boundaryMatrix.rank ∧
      1 / 4 ≤ ∑ z with nandNetwork.crossOracle selected selected index z = true,
        regProb (run (randomGrover 4 (Nat.sqrt 4 + 1))
          (randomGroverInit 4 (Nat.sqrt 4 + 1))
          (nandNetwork.crossOracle selected selected index) (Nat.sqrt 4)) z := by
  rcases nandNetwork.cross_reconstruct_or_search selected selected index
      (by simp [selected_core]) with ⟨h, _⟩ | h
  · exact False.elim (missing_pivot
      (congrFun (congrFun h (fun _ => true)) (fun _ => true)).symm)
  · exact h

private def oneSidedNetwork : OpenBitNetwork ℚ (Empty ⊕ Unit) Unit Empty where
  src := Empty.elim
  tgt := Empty.elim
  site _ := ()
  tensor _ _ x := if x (.inr ()) then 1 else 0
  tensor_congr _ _ _ _ := rfl
  exterior_congr _ _ x y h := by rw [h (.inr ()) rfl]

-- Capping a one-sided unary constraint still counts its one satisfying assignment: an empty
-- row boundary gives a single row of the boundary matrix, not an empty matrix.
example :
    (oneSidedNetwork.cap (Equiv.emptySum Empty (Empty ⊕ Unit)) (fun _ _ => 1)).contraction
      Empty.elim = 1 := by
  let : DecidableEq Unit := Classical.decEq _
  rw [OpenBitNetwork.contraction_cap_eq_sum_boundaryMatrix]
  simp only [OpenBitNetwork.boundaryMatrix, Fintype.sum_unique]
  rw [← (Equiv.funUnique Unit Bool).symm.sum_comp, Fintype.sum_bool]
  norm_num [TensorNetwork.contraction, oneSidedNetwork, Equiv.funUnique]

end CslibFrontierTests.QuantumTensorCross
