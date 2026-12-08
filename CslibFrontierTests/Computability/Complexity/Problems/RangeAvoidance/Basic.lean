/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Problems.RangeAvoidance.Basic

/-!
# Concrete Boundary Tests for Range Avoidance Locality and Circuit Bridges

Strict `module` client exercising `RangeAvoidanceData.IsKLocal`,
`RangeAvoidanceInstance.evalCircuitOutputs_eq_toCircuit`,
`RangeAvoidance_iff_evalCircuitOutputs`, and encoding-length lower bounds on concrete instances.
-/

public section

namespace CslibFrontierTests.Computability.Complexity.Problems.RangeAvoidance.Basic

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity

/-- Concrete expanding `1 → 2` De Morgan circuit duplicating its single input wire. -/
abbrev dupData : RangeAvoidanceData := ⟨1, 2, ([], [0, 0])⟩

/-- Admitted `RangeAvoidanceInstance` wrapping `dupData`. -/
abbrev dupInst : RangeAvoidanceInstance := ⟨dupData, by decide, by decide⟩

theorem dupInst_avoids_tf : RangeAvoidance dupInst [true, false] := by
  rw [RangeAvoidance_iff_evalCircuitOutputs]
  refine ⟨rfl, fun x h => ?_⟩
  have hlen : List.ofFn x = [x 0] := rfl
  rw [hlen] at h
  cases hx : x 0 <;> simp_all [evalCircuitOutputs, Cslib.Circuits.evalOutputs]

theorem dupInst_not_avoids_ff : ¬ RangeAvoidance dupInst [false, false] := by
  rw [RangeAvoidance_iff_evalCircuitOutputs]
  rintro ⟨-, h⟩
  exact h (fun _ => false) (by decide)

theorem dupData_isKLocal_two : dupData.IsKLocal 2 := by
  intro o ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl <;> decide

/-- Concrete `4`-local `RangeAvoidanceData` computing `(x₀, x₁, x₂, x₃, (x₀ ∧ x₁) ∨ (x₂ ∧ x₃))`. -/
abbrev fourLocalData : RangeAvoidanceData :=
  ⟨4, 5, ([(Op.and, [0, 1]), (Op.and, [2, 3]), (Op.or, [4, 5])], [0, 1, 2, 3, 6])⟩

theorem fourLocalData_isKLocal_four : fourLocalData.IsKLocal 4 ∧ ¬ fourLocalData.IsKLocal 2 := by
  refine ⟨?_, fun h2 => ?_⟩
  · intro o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl <;> decide
  · have h := h2 6 (by decide)
    revert h
    decide

theorem dupData_enc_bounds :
    dupData.inputLen ≤ (encRangeAvoidanceData dupData).length ∧
      dupData.code.1.length ≤ (encRangeAvoidanceData dupData).length :=
  ⟨dupData.inputLen_le_length_enc, dupData.gates_length_le_length_enc⟩

end CslibFrontierTests.Computability.Complexity.Problems.RangeAvoidance.Basic
