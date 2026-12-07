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

Strict `module` client exercising `QuadEq`, `solveTwoLocal`, `solveTwoLocal_isAvoidSolution`,
`AvoidInstance.dependsOn_of_isTwoLocal`, `computableInPolyTime_solveTwoLocal`, and
`exists_twoLocal_avoid_computableInPolyTime`.
-/

public section

namespace CslibFrontierTests.Computability.Complexity.Problems.RangeAvoidance.TwoLocal

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity.RangeAvoidance

/-- Concrete expanding `2 → 3` 2-local De Morgan circuit computing `(x₀ ∧ x₁, x₀ ∨ x₁, ¬x₀)`. -/
abbrev andOrNotInst : AvoidInstance :=
  ⟨2, 3, ([(.and, [0, 1]), (.or, [0, 1]), (.not, [0])], [2, 3, 4])⟩

theorem andOrNotInst_isValid : andOrNotInst.IsValid :=
  ⟨by decide, by decide⟩

theorem andOrNotInst_isTwoLocal : andOrNotInst.IsTwoLocal := by
  intro o ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl <;> decide

theorem quadEq_eval_and :
    (extractQuadEq 2 andOrNotInst.code.1 [0, 1] 2).eval [true, false] = false ∧
      (extractQuadEq 2 andOrNotInst.code.1 [0, 1] 2).eval [true, true] = true := by
  decide

theorem solveTwoLocal_andOrNot_avoids :
    andOrNotInst.IsAvoidSolution (solveTwoLocal andOrNotInst) :=
  solveTwoLocal_isAvoidSolution andOrNotInst andOrNotInst_isValid andOrNotInst_isTwoLocal

theorem api_smoke :
    (∀ j : Fin andOrNotInst.numOutputs,
      ∃ S : Finset (Fin andOrNotInst.numInputs), S.card ≤ 2 ∧
        DependsOn
          (fun x : Cslib.BitString andOrNotInst.numInputs =>
            (Cslib.Complexity.evalCircuitOutputs andOrNotInst.code (List.ofFn x)).getD j.val false)
          S) ∧
      Turing.MultiTapeTM.ComputableInPolyTime solveTwoLocal encAvoidInstance
        Turing.MultiTapeTM.encBits ∧
      (∃ f : AvoidInstance → List Bool,
        Turing.MultiTapeTM.ComputableInPolyTime f encAvoidInstance Turing.MultiTapeTM.encBits ∧
        ∀ inst : AvoidInstance, inst.IsValid → inst.IsTwoLocal → inst.IsAvoidSolution (f inst)) :=
  ⟨andOrNotInst.dependsOn_of_isTwoLocal andOrNotInst_isValid andOrNotInst_isTwoLocal,
    computableInPolyTime_solveTwoLocal, exists_twoLocal_avoid_computableInPolyTime⟩

end CslibFrontierTests.Computability.Complexity.Problems.RangeAvoidance.TwoLocal
