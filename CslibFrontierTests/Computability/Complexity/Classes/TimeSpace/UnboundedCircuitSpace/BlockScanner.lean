/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.TimeSpace.UnboundedCircuitSpace.BlockScanner

/-!
# Tests for `UnboundedCircuitSpace.BlockScanner`

Concrete witnesses exercising `headerInfoOf`, `length_encHeaderInfo_le`, `blockEvalInit`,
`blockEvalQM_runs`, `blockEvalSpaceBound`, `maskChunk`, and `maskChunk_eq_packBits`.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.TimeSpace.UnboundedCircuitSpace

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Complexity.UnboundedCircuitSpace Cslib.TreeEval.Ary.Packed

example :
    let g0 : Line Unbounded.extSignature 2 0 := ⟨.gate 2, ![.input 0, .input 1]⟩
    let g1 : Line Unbounded.extSignature 2 1 := ⟨.ac .not, ![.gate 0]⟩
    let c : Circuit Unbounded.extSignature 2 1 :=
      ⟨(Program.empty.gate g0).gate g1, fun _ => .gate 1⟩
    let h := headerInfoOf ⟨2, c, ![true, false]⟩
    h.numInputs = 2 ∧ h.numGates = 2 ∧ h.outWire = 3 ∧
      (encHeaderInfo h).length ≤
        16 * (Nat.log2 (encUnboundedXorCircuitValue ⟨2, c, ![true, false]⟩).length + 1) + 24 := by
  intro g0 g1 c h
  exact ⟨rfl, rfl, rfl, length_encHeaderInfo_le ⟨2, c, ![true, false]⟩⟩

example :
    let g0 : Line Unbounded.extSignature 2 0 := ⟨.gate 2, ![.input 0, .input 1]⟩
    let g1 : Line Unbounded.extSignature 2 1 := ⟨.ac .not, ![.gate 0]⟩
    let c : Circuit Unbounded.extSignature 2 1 :=
      ⟨(Program.empty.gate g0).gate g1, fun _ => .gate 1⟩
    let p : BlockEvalParams :=
      ⟨2, c.size, (Unbounded.encExtCircuit 1 ⟨2, c⟩).length, 2, 1, 2, 0, 0, 0⟩
    ∃ T st,
      blockEvalQM.runFrom (encUnboundedXorCircuitValue ⟨2, c, ![true, false]⟩)
        (blockEvalInit p) T = st ∧
      blockEvalQM.halted st = true ∧
      st.outMask < 2 ^ 2 ∧
      st.outMask.testBit 0 = true ∧ st.outMask.testBit 1 = false := by
  intro g0 g1 c p
  obtain ⟨T, st, hrun, _, _, hhalt, _, hlt, htb⟩ :=
    blockEvalQM_runs c ![true, false] p rfl rfl rfl
  refine ⟨T, st, hrun, hhalt, hlt, ?_, ?_⟩
  · rw [htb ⟨0, by decide⟩]; decide
  · rw [htb ⟨1, by decide⟩]; decide

example : maskChunk 4 13 0 = 1 ∧ maskChunk 4 13 1 = 3 := by decide

example :
    maskChunk (2 ^ 2) 5 1 =
      (packBits (b := 3) (r := 2) (m := 2) (by decide)
        (fun t : Fin 3 => (5 : ℕ).testBit t.val) ⟨1, by decide⟩).val :=
  maskChunk_eq_packBits (b := 3) (r := 2) (m := 2) (by decide) (by decide)
    (fun _ => rfl) ⟨1, by decide⟩

end CslibFrontierTests.Computability.Complexity.Classes.TimeSpace.UnboundedCircuitSpace
