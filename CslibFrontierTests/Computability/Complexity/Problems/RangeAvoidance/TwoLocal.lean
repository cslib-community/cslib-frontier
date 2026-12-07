/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Problems.RangeAvoidance.TwoLocal

/-!
# Concrete Boundary Tests for `NC⁰₂-Avoid ∈ FP`

Strict `module` client exercising `QuadEq`, `solveTwoLocal`, `solveTwoLocal_rangeAvoidance`,
`RangeAvoidanceInstance.dependsOn_of_isTwoLocal`, `computableInPolyTime_solveTwoLocal`, and
`exists_twoLocal_avoid_computableInPolyTime`.
-/

public section

namespace CslibFrontierTests.Computability.Complexity.Problems.RangeAvoidance.TwoLocal

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity

/-- Concrete expanding `2 → 3` 2-local De Morgan circuit computing `(x₀ ∧ x₁, x₀ ∨ x₁, ¬x₀)`. -/
abbrev andOrNotData : RangeAvoidanceData :=
  ⟨2, 3, ([(.and, [0, 1]), (.or, [0, 1]), (.not, [0])], [2, 3, 4])⟩

/-- Admitted `RangeAvoidanceInstance` wrapping `andOrNotData`. -/
abbrev andOrNotInst : RangeAvoidanceInstance := ⟨andOrNotData, by decide, by decide⟩

theorem andOrNotData_isTwoLocal : andOrNotData.IsTwoLocal := by
  intro o ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl <;> decide

theorem quadEq_eval_and :
    (extractQuadEq 2 andOrNotData.code.1 [0, 1] 2).eval [true, false] = false ∧
      (extractQuadEq 2 andOrNotData.code.1 [0, 1] 2).eval [true, true] = true := by
  decide

theorem solveTwoLocal_andOrNot_avoids :
    RangeAvoidance andOrNotInst (solveTwoLocal andOrNotInst.val) :=
  solveTwoLocal_rangeAvoidance andOrNotInst andOrNotData_isTwoLocal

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
        ∀ a : RangeAvoidanceInstance, a.val.IsTwoLocal → RangeAvoidance a (f a)) :=
  ⟨andOrNotInst.dependsOn_of_isTwoLocal andOrNotData_isTwoLocal,
    computableInPolyTime_solveTwoLocal, exists_twoLocal_avoid_computableInPolyTime⟩

end CslibFrontierTests.Computability.Complexity.Problems.RangeAvoidance.TwoLocal
