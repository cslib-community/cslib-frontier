/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Problems.RangeAvoidance.Basic
import CslibFrontier.Computability.Complexity.Problems.RangeAvoidance.TwoLocal

/-!
# Range Avoidance Basic and Two-Local Concrete Witnesses

Consolidated concrete RangeAvoidance and two-local solver witnesses.
-/

set_option linter.privateModule false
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

namespace CslibFrontierTests.Computability.Complexity.Problems.RangeAvoidance.TwoLocal

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity

/-- Concrete expanding `2 → 3` 2-local De Morgan circuit computing `(x₀ ∧ x₁, x₀ ∨ x₁, ¬x₀)`. -/
abbrev andOrNotData : RangeAvoidanceData :=
  ⟨2, 3, ([(.and, [0, 1]), (.or, [0, 1]), (.not, [0])], [2, 3, 4])⟩

/-- Admitted `RangeAvoidanceInstance` wrapping `andOrNotData`. -/
abbrev andOrNotInst : RangeAvoidanceInstance := ⟨andOrNotData, by decide, by decide⟩

theorem andOrNotData_isKLocal_two : andOrNotData.IsKLocal 2 := by
  intro o ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl <;> decide

theorem solveTwoLocal_andOrNot_avoids :
    RangeAvoidance andOrNotInst (solveTwoLocal andOrNotInst.val) :=
  solveTwoLocal_rangeAvoidance andOrNotInst andOrNotData_isKLocal_two

example : (solveTwoLocal andOrNotInst.val).length = andOrNotInst.val.outputLen :=
  length_solveTwoLocal andOrNotInst.val

example (d : RangeAvoidanceData) (h : d.outputLen = 0) : solveTwoLocal d = [] :=
  solveTwoLocal_eq_nil_iff.mpr h

theorem api_smoke :
    (∀ j : Fin andOrNotInst.val.outputLen,
      ∃ S : Finset (Fin andOrNotInst.val.inputLen), S.card ≤ 2 ∧
        DependsOn
          (fun x : Cslib.BitString andOrNotInst.val.inputLen =>
            (evalCircuitOutputs andOrNotInst.val.code (List.ofFn x)).getD j.val false)
          S) ∧
      Turing.MultiTapeTM.ComputableInPolyTime solveTwoLocal encRangeAvoidanceData
        Turing.MultiTapeTM.encBits ∧
      (∃ f : RangeAvoidanceInstance → List Bool,
        Turing.MultiTapeTM.ComputableInPolyTime f encRangeAvoidance Turing.MultiTapeTM.encBits ∧
        ∀ a : RangeAvoidanceInstance, a.val.IsKLocal 2 → RangeAvoidance a (f a)) :=
  ⟨andOrNotInst.dependsOn_of_isKLocal andOrNotData_isKLocal_two,
    computableInPolyTime_solveTwoLocal, exists_twoLocal_avoid_computableInPolyTime⟩

end CslibFrontierTests.Computability.Complexity.Problems.RangeAvoidance.TwoLocal
