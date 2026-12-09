/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.WordRAM.RegisterReduce

/-!
# Word-RAM three-register reduction witness tests

End-to-end checked witnesses for `Cslib.WordRAM.RegisterReduce`:
1. Reducing a `6`-register structured program (using registers beyond `Fin 3`, reading input below
   `base`, and storing/reloading a scratch cell above `base`) to `Fin 3` at the same word width via
   `reduceCode_executes_of_bitSpace` and checking its explicit `targetBound` certificate via
   `reduceCode_execBounded`.
2. Reducing a `5`-register width-reading structured program (`StandardOp.width`) to `Fin 3` at
   physical width `w + 1`, checking that it still returns `w` rather than `w + 1`.
3. Reducing a `5`-register flat `Program` reading `StandardOp.width` and branching to a halt to
   `Fin 3` via `reduceProgram_executes_succ_width`.
-/

public section

namespace WordRAMRegisterReduceTests

open Cslib Cslib.WordRAM Cslib.WordRAM.FourRussians Cslib.WordRAM.RegisterReduce

/-- A `6`-register structured program loading input words `input[0]` and `input[1]`, storing their
sum into scratch address `5` (strictly above `base = 3` on a length-`2` input), reloading it into
register `5`, and returning register `5`. -/
@[expose] def sixRegSumCode : Code .standard 6 :=
  .seq (.op (.const 0 1)) <|
  .seq (.op (.const 1 2)) <|
  .seq (.op (.load 2 0)) <|
  .seq (.op (.load 3 1)) <|
  .seq (.op (addOp exactAdditiveSimStandard 4 2 3)) <|
  .seq (.op (.const 0 5)) <|
  .seq (.op (.store 0 4)) <|
  .op (.load 5 0)

private theorem sixRegSumCode_exec :
    ∃ y : Data 6, y.regs 5 = 16 ∧
      ExecBoundedExact 8 6 sixRegSumCode (.init [7, 9]) y 8 := by
  refine ⟨_, ?_,
    (ExecBoundedExact.op (o := .const 0 1) trivial (Data.put_of_fits (by decide))).seq <|
    (ExecBoundedExact.op (o := .const 1 2) trivial (Data.put_of_fits (by decide))).seq <|
    (ExecBoundedExact.op (o := .load 2 0) (by decide) rfl).seq <|
    (ExecBoundedExact.op (o := .load 3 1) (by decide) rfl).seq <|
    (ExecBoundedExact.op (o := addOp exactAdditiveSimStandard 4 2 3) trivial
      (eval_addOp exactAdditiveSimStandard 4 2 3 _ (by decide))).seq <|
    (ExecBoundedExact.op (o := .const 0 5) trivial (Data.put_of_fits (by decide))).seq <|
    (ExecBoundedExact.op (o := .store 0 4) (by decide) rfl).seq <|
    (ExecBoundedExact.op (o := .load 5 0) (by decide) rfl)⟩
  decide

/-- Same-width no-headroom structured reduction of `sixRegSumCode` (`Fin 6 → Fin 3`) on `[7, 9]`,
also checking the explicit target access bound `6 + 6 = 12`. -/
theorem sixRegSumCode_reduced :
    (∃ n' ≤ dilation * 8 + initBaseSteps + 4,
      Executes 8 (reduceCode exactAdditiveSimStandard false sixRegSumCode 5)
        (.init [7, 9]) 16 n') ∧
    ∃ y', y'.regs r0 = 16 ∧
      ExecBounded 8 12
        (.seq (initBase exactAdditiveSimStandard)
          (.seq (compileCode exactAdditiveSimStandard false 0 6 sixRegSumCode)
            (loadReg exactAdditiveSimStandard 0 (5 : Fin 6) r0)))
        (.init [7, 9]) y' (dilation * 8 + initBaseSteps + 3) := by
  obtain ⟨y, hy, hex⟩ := sixRegSumCode_exec
  have hlay := FitsLayout.of_bitSpace (r := 6) (w := 8) (base := 3) (off := 0) (slots := 6)
    (S := 6) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨by
      simpa [hy] using reduceCode_executes_of_bitSpace exactAdditiveSimStandard
        (hArity := arity_le_two_standard) (w := 8) (S := 6)
        (by decide) (by decide) (by decide) (by decide) 5 hex,
    embWith 3 0 6 0 (y.regs 5) 0 y, by simpa [embWith] using hy, by
      simpa [targetWidth, targetBound_eq_add_of_le (by decide : 3 ≤ 6)] using
        reduceCode_execBounded exactAdditiveSimStandard (hArity := arity_le_two_standard)
          (subWidth := false) (fun hc => by cases hc) hlay 5 hex⟩

/-- A `5`-register width-reading structured program placing `StandardOp.width` into register `4`. -/
@[expose] def fiveRegWidthCode : Code .standard 5 :=
  .op (.alu .width 4 Fin.elim0)

/-- At physical width `6 + 1 = 7`, `reduceCode` with `subWidth := true` still outputs `6`. -/
theorem fiveRegWidthCode_reduced :
    ∃ n' ≤ dilation * 1 + initBaseSteps + 4,
      Executes 7 (reduceCode exactAdditiveSimStandard true fiveRegWidthCode 4)
        (.init [1, 2]) 6 n' := by
  have hev : (Op.alu (B := .standard) (r := 5) .width 4 Fin.elim0).eval 6 (.init [1, 2]) =
      some ((Data.init [1, 2]).set 4 6) :=
    Data.put_of_fits (by decide : Fits 6 6)
  have hex : Exec 6 fiveRegWidthCode (.init [1, 2]) ((Data.init [1, 2]).set 4 6) 1 :=
    Cslib.Program.Exec.op hev
  simpa using reduceCode_executes_succ_width exactAdditiveSimStandard
    (hArity := arity_le_two_standard) (widthSuccSpec_standard 6)
    (by decide) (by decide : InputFits 6 [1, 2]) 4 hex

/-- A `5`-register flat program reading `StandardOp.width`, branching to the halt instruction, and
halting with register `4`. -/
@[expose] def fiveRegWidthProg : Program .standard 5 :=
  [.op (.alu .width 4 Fin.elim0),
   .op (.const 3 0),
   .branch (.lt 3 4) 4,
   .halt 3,
   .halt 4]

/-- Flat width-reading program witness reduced from `Fin 5` to `Fin 3` at width `6 + 1 = 7`. -/
theorem fiveRegWidthProg_reduced :
    ∃ n' ≤ dilation * 4 + initBaseSteps,
      Executes 7 (reduceProgram exactAdditiveSimStandard true fiveRegWidthProg)
        (.init [3]) 6 n' := by
  let s0 : State 5 := .init [3]
  let s1 : State 5 := ⟨1, s0.data.set 4 6⟩
  let s2 : State 5 := ⟨2, s1.data.set 3 0⟩
  let s4 : State 5 := ⟨4, s2.data⟩
  have h01 : Next 6 fiveRegWidthProg s0 s1 := by
    change (match Op.eval 6 (.alu (B := .standard) .width 4 Fin.elim0) s0.data with
      | some x => Outcome.next ⟨s0.pc + 1, x⟩ | none => Outcome.fault) = Outcome.next s1
    rw [show Op.eval 6 (.alu (B := .standard) (r := 5) .width 4 Fin.elim0) s0.data =
      some (s0.data.set 4 6) from Data.put_of_fits (by decide : Fits 6 6)]
    rfl
  have h12 : Next 6 fiveRegWidthProg s1 s2 := by
    simp [Next, step, fiveRegWidthProg, s1, s2, Data.put_of_fits (by decide : Fits 6 0)]
  have h24 : Next 6 fiveRegWidthProg s2 s4 := by
    simp [Next, step, fiveRegWidthProg, s2, s4, s1, s0, Cond.Holds, Data.set]
  have hrun : Runs 6 fiveRegWidthProg s0 s4 3 :=
    (Relation.RelatesInSteps.single h01).trans
      ((Relation.RelatesInSteps.single h12).trans (Relation.RelatesInSteps.single h24))
  have hex : Executes 6 fiveRegWidthProg (.init [3]) 6 4 :=
    ⟨s4, 3, hrun, by simp [step, fiveRegWidthProg, s4, s2, s1, s0, Data.set], rfl⟩
  exact reduceProgram_executes_succ_width exactAdditiveSimStandard
    (hArity := arity_le_two_standard) (widthSuccSpec_standard 6)
    (by decide) (by decide : InputFits 6 [3]) hex

end WordRAMRegisterReduceTests

end
