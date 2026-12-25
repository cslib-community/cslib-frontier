/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Problems.SuccinctCircuitValue.Completeness

/-!
# Tests for `SuccinctCVP` and its `EXP`-completeness

Executable `decide` checks and external `module`-mode interface witnesses for
`Cslib.Complexity.SuccinctCVP`: `numBits = 0` (`true`, `false`, self-referencing `not`, bad tag),
`numBits = 1` (`not` DAG vs self-loop), `numBits = 2` (4-gate accepted and rejected DAGs),
malformed codes (wrong output count / out-of-range output wire), agreement between `evalGate` and
`toCircuit.eval`, and external `module`-mode witnesses for all complexity-class theorems.
-/

public section

namespace CslibFrontierTests.Computability.Complexity.SuccinctCircuitValue

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Turing.MultiTapeTM

/-! ### Concrete succinct instances -/

@[expose] def inst0True : SuccinctCVPInstance :=
  ⟨0, ([(.const false, []), (.const true, [])], [1, 0, 0])⟩
@[expose] def inst0False : SuccinctCVPInstance :=
  ⟨0, ([(.const false, [])], [0, 0, 0])⟩
@[expose] def inst0NotCycle : SuccinctCVPInstance :=
  ⟨0, ([(.const false, []), (.const true, [])], [0, 1, 0])⟩
@[expose] def inst0BadTag : SuccinctCVPInstance :=
  ⟨0, ([(.const false, []), (.const true, [])], [1, 0, 1])⟩

@[expose] def inst1Not : SuccinctCVPInstance :=
  ⟨1, ([(.const false, [])], [1, 0, 1, 1, 1])⟩
@[expose] def inst1SelfLoop : SuccinctCVPInstance :=
  ⟨1, ([(.const false, [])], [1, 0, 1, 0, 1])⟩

@[expose] def inst2Accept : SuccinctCVPInstance :=
  ⟨2, ([(.const false, []), (.not, [0]), (.and, [0, 1]), (.and, [3, 1])], [0, 4, 5, 4, 2, 5, 4])⟩
@[expose] def inst2Reject : SuccinctCVPInstance :=
  ⟨2, ([(.const false, []), (.not, [0]), (.and, [0, 1]), (.and, [3, 1])], [0, 4, 5, 2, 2, 5, 4])⟩

@[expose] def instBadOutLen : SuccinctCVPInstance := ⟨0, ([(.const true, [])], [0, 0])⟩
@[expose] def instBadOutWire : SuccinctCVPInstance := ⟨0, ([(.const true, [])], [0, 0, 2])⟩

/-! ### Executable decision and expansion tests -/

theorem test_zero_bit_instances :
    inst0True ∈ SuccinctCVP ∧
    inst0False.WellFormed ∧ inst0False ∉ SuccinctCVP ∧
    ¬ inst0NotCycle.WellFormed ∧ inst0NotCycle ∉ SuccinctCVP ∧
    ¬ inst0BadTag.WellFormed ∧ inst0BadTag ∉ SuccinctCVP := by
  decide

theorem test_one_bit_instances :
    inst1Not ∈ SuccinctCVP ∧
    inst1Not.evalGate 0 = false ∧ inst1Not.evalGate 1 = true ∧
    inst1SelfLoop.codeValid = true ∧ ¬ inst1SelfLoop.WellFormed ∧
    inst1SelfLoop ∉ SuccinctCVP := by
  decide

theorem test_two_bit_instances :
    inst2Accept ∈ SuccinctCVP ∧
    inst2Accept.evalGate 0 = false ∧ inst2Accept.evalGate 1 = true ∧
    inst2Accept.evalGate 2 = true ∧ inst2Accept.evalGate 3 = true ∧
    inst2Reject.WellFormed ∧ inst2Reject ∉ SuccinctCVP ∧
    inst2Reject.evalGate 3 = false := by
  decide

theorem test_syntax_invalid_instances :
    instBadOutLen.codeValid = false ∧ instBadOutLen ∉ SuccinctCVP ∧
    instBadOutWire.codeValid = false ∧ instBadOutWire ∉ SuccinctCVP := by
  decide

theorem test_toCircuit_agreement :
    ∃ h1 : inst2Accept.WellFormed,
      (inst2Accept.toCircuit h1).eval Boolean.interpretation Fin.elim0 0 = true ∧
    ∃ h2 : inst2Reject.WellFormed,
      (inst2Reject.toCircuit h2).eval Boolean.interpretation Fin.elim0 0 = false := by
  have h1 : inst2Accept.WellFormed := by decide
  have h2 : inst2Reject.WellFormed := by decide
  refine ⟨h1, ?_, h2, ?_⟩
  · rw [SuccinctCVPInstance.toCircuit_eval_eq_evalGate]; decide
  · rw [SuccinctCVPInstance.toCircuit_eval_eq_evalGate]; decide

theorem test_mem_iff_toCircuit :
    (inst1Not ∈ SuccinctCVP ↔
      ∃ hx : inst1Not.WellFormed,
        (inst1Not.toCircuit hx).eval Boolean.interpretation Fin.elim0 0 = true) :=
  mem_SuccinctCVP_iff_toCircuit

/-! ### External `module`-mode complexity-class witnesses -/

theorem witness_mem_E : SuccinctCVP ∈ E encSuccinctCVP := SuccinctCVP.mem_E
theorem witness_mem_EXP : SuccinctCVP ∈ EXP encSuccinctCVP := SuccinctCVP.mem_EXP
theorem witness_isDecidable : IsDecidable SuccinctCVP encSuccinctCVP := SuccinctCVP.isDecidable
theorem witness_polyTimeHard_EXP : PolyTimeHard @EXP encSuccinctCVP SuccinctCVP :=
  SuccinctCVP.polyTimeHard_EXP
theorem witness_polyTimeComplete_EXP : PolyTimeComplete @EXP encSuccinctCVP SuccinctCVP :=
  SuccinctCVP.polyTimeComplete_EXP
theorem witness_notMem_P : SuccinctCVP ∉ P encSuccinctCVP := SuccinctCVP.notMem_P

end CslibFrontierTests.Computability.Complexity.SuccinctCircuitValue
