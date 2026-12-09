/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Johannes Bausch
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Quantum.ErrorCorrection.FiveQubitCode
import Mathlib.Tactic.NormNum

/-!
# Tests for `FiveQubitCode`

Concrete client witnesses exercising the `[[5, 1, 3]]` five-qubit code (Singleton and Hamming
saturation plus single-qubit recovery), the `[[4, 2, 2]]` code (Singleton saturation and discrete
transversal logical operators outside the connected transversal subgroup), and the `[[7, 1, 3]]`
Steane code (strict Singleton and Hamming inequalities).
-/

public section

namespace CslibFrontierTests.Foundations.Quantum.ErrorCorrection.FiveQubitCode

open Cslib.Quantum.ErrorCorrection

/-- The `[[5, 1, 3]]` code encodes `K = 2`, saturates both the Quantum Singleton bound
(`2 = 2 ^ (5 - 4)`) and the Quantum Hamming bound (`2 * 16 = 32`), and admits a CPTP recovery
channel for single-qubit depolarizing noise on wire `0`. -/
theorem five_qubit_saturation_and_recovery :
    codeDim fiveQubitProjector = 2 ∧
      codeDim fiveQubitProjector *
        ∑ j ∈ Finset.range 2, (2 ^ 2 - 1) ^ j * (5).choose j = 2 ^ 5 ∧
      ExistsRecoveryChannel fiveQubitProjector (singleQubitDepolarizingKraus 0) := by
  refine ⟨fiveQubitProjector_codeDim, ?_, fiveQubitProjector_singleQubit_recovery 0⟩
  rw [fiveQubitProjector_codeDim]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num

/-- On `[[4, 2, 2]]`, the logical `X` and `Z` transversal operators preserve the 4-dimensional
code subspace, anticommute, and both lie outside the connected transversal subgroup. -/
theorem four_qubit_eastin_knill_sharpness :
    codeDim fourQubitProjector = 4 ∧
      fourQubitLogicalX * fourQubitLogicalZ = -(fourQubitLogicalZ * fourQubitLogicalX) ∧
      (⟨fourQubitLogicalX, fourQubitLogicalX_mem_unitaryGroup⟩ :
        Matrix.unitaryGroup (QuditConfig 4 2) ℂ) ∉
        Subgroup.closure (connectedTransversalSet fourQubitProjector) ∧
      (⟨fourQubitLogicalZ, fourQubitLogicalZ_mem_unitaryGroup⟩ :
        Matrix.unitaryGroup (QuditConfig 4 2) ℂ) ∉
        Subgroup.closure (connectedTransversalSet fourQubitProjector) :=
  ⟨fourQubitProjector_codeDim, fourQubitLogicalX_anticomm_logicalZ,
    fourQubitLogicalX_not_mem_connectedTransversalSubgroup,
    fourQubitLogicalZ_not_mem_connectedTransversalSubgroup⟩

/-- On the `[[7, 1, 3]]` Steane CSS code, `K = 2 < 8` (strict Singleton) and `2 * 22 = 44 < 128`
(strict Hamming). -/
theorem steane_strict_bounds :
    codeDim steaneProjector = 2 ∧
      codeDim steaneProjector < 2 ^ (7 - 2 * (3 - 1)) ∧
      codeDim steaneProjector *
        ∑ j ∈ Finset.range 2, (2 ^ 2 - 1) ^ j * (7).choose j = 44 ∧
      44 < 2 ^ 7 := by
  refine ⟨steaneProjector_codeDim, steaneProjector_singleton_and_hamming_strict.1, ?_, by norm_num⟩
  rw [steaneProjector_codeDim]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num

end CslibFrontierTests.Foundations.Quantum.ErrorCorrection.FiveQubitCode
