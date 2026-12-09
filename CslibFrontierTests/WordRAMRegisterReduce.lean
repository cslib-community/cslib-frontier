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
   `reduceCode_executes_of_bitSpace`.
2. Reducing a `5`-register width-reading structured program (`StandardOp.width`) to `Fin 3` at
   physical width `w + 1`, checking that it still returns `w` rather than `w + 1`.
3. Reducing a `5`-register flat `Program` reading `StandardOp.width` and branching to a halt to
   `Fin 3` via `reduceProgram_executes_succ_width`.
4. Lifting a `5`-register randomized structured snippet and flat program via
   `compileCode_execRandBounded`, `compileCode_execCodeDist`, `reduceProgram_iSup_halted_eq`, and
   `reduceProgram_expectedTime_le_succ_width`.
5. Instantiating the size bound across all four bundled bases (`additive`, `arithmetic`,
   `standard`, and `exact`).
-/

public section

namespace WordRAMRegisterReduceTests

open Cslib Cslib.WordRAM Cslib.WordRAM.FourRussians Cslib.WordRAM.Resizable
  Cslib.WordRAM.RegisterReduce
open scoped ENNReal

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

/-- Same-width no-headroom structured reduction of `sixRegSumCode` (`Fin 6 → Fin 3`) on `[7, 9]`. -/
theorem sixRegSumCode_reduced :
    ∃ n' ≤ dilation * 8 + initBaseSteps + 4,
      Executes 8 (reduceCode exactAdditiveSimStandard arity_le_two_standard false sixRegSumCode 5)
        (.init [7, 9]) 16 n' := by
  obtain ⟨y, hy, hex⟩ := sixRegSumCode_exec
  simpa [hy] using reduceCode_executes_of_bitSpace exactAdditiveSimStandard
    (hArity := arity_le_two_standard) (w := 8) (S := 6) (M := 48)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 5 hex

/-- A `5`-register width-reading structured program placing `StandardOp.width` into register `4`. -/
@[expose] def fiveRegWidthCode : Code .standard 5 :=
  .op (.alu .width 4 Fin.elim0)

/-- At physical width `6 + 1 = 7`, `reduceCode` with `subWidth := true` still outputs `6`. -/
theorem fiveRegWidthCode_reduced :
    ∃ n' ≤ dilation * 1 + initBaseSteps + 4,
      Executes 7 (reduceCode exactAdditiveSimStandard arity_le_two_standard true fiveRegWidthCode 4)
        (.init [1, 2]) 6 n' := by
  have hev : (Op.alu (B := .standard) (r := 5) .width 4 Fin.elim0).eval 6 (.init [1, 2]) =
      some ((Data.init [1, 2]).set 4 6) :=
    Data.put_of_fits (by decide : Fits 6 6)
  have hex : Exec 6 fiveRegWidthCode (.init [1, 2]) ((Data.init [1, 2]).set 4 6) 1 :=
    Cslib.Program.Exec.op hev
  simpa using reduceCode_executes_succ_width exactAdditiveSimStandard
    (hArity := arity_le_two_standard) (widthSuccSpec_standard 6)
    (by decide) (by decide) (by decide : InputFits 6 [1, 2]) 4 hex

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
      Executes 7
        (reduceProgram exactAdditiveSimStandard arity_le_two_standard true fiveRegWidthProg)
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
    (by decide) (by decide) (by decide : InputFits 6 [3]) hex

/-- A `5`-register randomized structured program drawing uniformly from `{0, …, 3}` into register
`4`. -/
@[expose] def fiveRegRandCode : Code .standard 5 :=
  .seq (.op (.const 3 3)) (.rand 4 3)

/-- Randomized `ExecRandBounded` and `ExecCodeDist` witness reducing `Fin 5 → Fin 3`. -/
theorem fiveRegRandCode_reduced :
    let x0 : Data 5 := .init []
    let x1 : Data 5 := x0.set 3 3
    let m : ProbComp (Data 5 × ℕ) :=
      do let z₁ ← pure (x1, 1)
         let z₂ ← (fun k : Fin 4 => (x1.set 4 k.val, 1)) <$> ProbComp.unifFin 3
         pure (z₂.1, z₁.2 + z₂.2)
    (∃ m', ExecRandBounded 7 (targetBound 1 5 (2 ^ 6))
        (compileCode exactAdditiveSimStandard arity_le_two_standard true 0 5 fiveRegRandCode)
        (emb 1 0 5 0 x0) m' ∧
      Prod.fst <$> m' = (emb 1 0 5 0 ∘ Prod.fst) <$> m ∧
      ProbComp.expect m' (fun z => (z.2 : ℝ≥0∞)) ≤
        (dilation : ℝ≥0∞) * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞))) ∧
    ExecCodeDist 7
      (compileCode exactAdditiveSimStandard arity_le_two_standard true 0 5 fiveRegRandCode)
      (emb 1 0 5 0 x0) ((Prod.fst <$> m).eval.map (emb 1 0 5 0))
      ((dilation : ℝ≥0∞) * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞))) := by
  intro x0 x1 m
  have lay := FitsLayout.of_succWidth (r := 5) (w := 6) (base := 1) (off := 0) (slots := 5)
    (Nat.zero_add 5).le (by decide) (by decide)
  have h1 : ExecRandBounded (B := .standard) 6 (2 ^ 6) (.op (.const 3 3)) x0 (pure (x1, 1)) :=
    Cslib.Program.ExecRand.op (I := boundedInstructionSet 6 (2 ^ 6) .standard 5)
      (evalRand := evalBoundedRandOp 6 (2 ^ 6)) (o := .inl (.const 3 3)) (x := x0) (m := pure x1)
      (by simp [evalBoundedRandOp, boundedInstructionSet, Op.BoundedAccess, x1,
            Data.put_of_fits (by decide : Fits 6 3)])
  have h2 : ExecRandBounded (B := .standard) 6 (2 ^ 6) (.rand 4 3) x1
      ((fun k : Fin 4 => (x1.set 4 k.val, 1)) <$> ProbComp.unifFin 3) :=
    Cslib.Program.ExecRand.op (I := boundedInstructionSet 6 (2 ^ 6) .standard 5)
      (evalRand := evalBoundedRandOp 6 (2 ^ 6)) (o := .inr (4, 3)) (x := x1)
      (m := (fun k : Fin 4 => x1.set 4 k.val) <$> ProbComp.unifFin 3)
      (by
        change (if Fits 6 (x1.regs 3) then
          some ((fun k => x1.set 4 k.val) <$> ProbComp.unifFin (x1.regs 3)) else none) = _
        rw [ite_eq_left_iff.mpr (fun h => absurd (by decide : Fits 6 (x1.regs 3)) h)]
        rfl)
  have hm : ExecRandBounded 6 (2 ^ 6) fiveRegRandCode x0 m :=
    Cslib.Program.ExecRand.seq (I := boundedInstructionSet 6 (2 ^ 6) .standard 5)
      (evalRand := evalBoundedRandOp 6 (2 ^ 6)) (c₂ := Code.rand 4 3)
      (m₂ := fun _ => (fun k : Fin 4 => (x1.set 4 k.val, 1)) <$> ProbComp.unifFin 3)
      h1 fun z hz => by cases OracleComp.eq_of_mem_supportWith_pure hz; exact h2
  refine ⟨compileCode_execRandBounded exactAdditiveSimStandard (subWidth := true)
    (fun _ => widthSuccSpec_standard 6) lay hm, ?_⟩
  have h1u : ExecRand (B := .standard) 6 (.op (.const 3 3)) x0 (pure (x1, 1)) :=
    ExecRand.op (Data.put_of_fits (by decide : Fits 6 3))
  have h2u : ExecRand (B := .standard) 6 (.rand 4 3) x1
      ((fun k : Fin 4 => (x1.set 4 k.val, 1)) <$> ProbComp.unifFin 3) :=
    ExecRand.rand (by simp [x1, Data.set, show Fits 6 3 by decide])
  have hmu : ExecRand 6 fiveRegRandCode x0 m :=
    ExecRand.seq (c₂ := Code.rand 4 3)
      (m₂ := fun _ => (fun k : Fin 4 => (x1.set 4 k.val, 1)) <$> ProbComp.unifFin 3)
      h1u fun z hz => by cases OracleComp.eq_of_mem_supportWith_pure hz; exact h2u
  exact (compileCode_execCodeDist exactAdditiveSimStandard (subWidth := true)
    (fun _ => widthSuccSpec_standard 6) lay (fun x => x.Bounded 6)
    (fun o x y hx ho => ⟨by cases o with
      | const | copy | alu => trivial
      | load _ a | store a _ => exact hx.1 a,
      Next.bounded (w := 6) (p := [.op o]) (s := ⟨0, x⟩) (t := ⟨1, y⟩)
        (by simp [Next, step, ho]) hx⟩)
    (fun x dst src v hx hv => hx.set ((hx.1 src).of_le hv))
    (Data.Bounded.init (by decide : InputFits 6 []))
    (ExecCodeDist.of_execRand hmu)).1

/-- A `5`-register randomized flat program drawing into register `4` and halting with it. -/
@[expose] def fiveRegRandProg : Program .standard 5 :=
  [.op (.const 3 3), .rand 4 3, .halt 4]

/-- Randomized flat-program halting-distribution and expected-time witness (`Fin 5 → Fin 3`). -/
theorem fiveRegRandProg_reduced (A : ℕ × Data 5 → Prop) :
    let p' := reduceProgram exactAdditiveSimStandard arity_le_two_standard true fiveRegRandProg
    (⨆ T : ℕ, (evalRand 7 p' T (.init [])).toOuterMeasure (liftHaltedEvent 1 0 5 A)) =
      (⨆ T : ℕ, (evalRand 6 fiveRegRandProg T (.init [])).toOuterMeasure (haltedEvent A)) ∧
    expectedTime 7 p' (.init []) ≤
      (dilation : ℝ≥0∞) * expectedTime 6 fiveRegRandProg (.init []) + initBaseSteps := by
  let s0 : State 5 := .init []
  let s1 : State 5 := ⟨1, s0.data.set 3 3⟩
  have hpc0 : fiveRegRandProg[s0.pc]? = some (.op (.const 3 3)) := rfl
  have hpc1 : fiveRegRandProg[s1.pc]? = some (.rand 4 3) := rfl
  have hst0 := stepRand_op (w := 6) hpc0 (Data.put_of_fits (by decide : Fits 6 3))
  have hst1 := stepRand_rand_of_fits (w := 6) hpc1 (by simp [s1, Data.set, show Fits 6 3 by decide])
  have hst : ∀ t u, RandCfg.running u ∈ (evalRand 6 fiveRegRandProg t s0).support →
      u = s0 ∨ u = s1 ∨ ∃ k : Fin 4, u = ⟨2, s1.data.set 4 k.val⟩ := by
    intro t
    cases t with
    | zero => intro u hu; exact Or.inl (by simpa [evalRand] using hu)
    | succ t =>
      intro u hu
      simp only [evalRand, runRand_succ, hst0, pure_bind] at hu
      cases t with
      | zero => exact Or.inr (Or.inl (by simpa [runRand_zero, s1, s0, State.init] using hu))
      | succ t =>
        change RandCfg.running u ∈ (runRand 6 fiveRegRandProg (t + 1) (.running s1)).eval.support
          at hu
        rw [runRand_succ, hst1] at hu
        simp only [bind_assoc, pure_bind, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hu
        rcases hu with ⟨k, _, hk⟩
        cases t with
        | zero => exact Or.inr (Or.inr ⟨k, by simpa [runRand_zero, s1] using hk⟩)
        | succ t =>
          have hpc2 : fiveRegRandProg[State.pc ⟨s1.pc + 1, s1.data.set 4 k.val⟩]? =
              some (.halt 4) := rfl
          simp [runRand_succ, stepRand_halt hpc2, runRand_halted] at hk
  have hb : RandAccessBounded 6 (2 ^ 6) fiveRegRandProg (.init []) := by
    intro t u hu
    rcases hst t u hu with rfl | rfl | ⟨k, rfl⟩
    · exact ⟨by simp [hst0], fun o hop => by cases hop; trivial⟩
    · exact ⟨by simp [hst1], fun o hop => by cases hop⟩
    · have hpc2 : fiveRegRandProg[State.pc ⟨2, s1.data.set 4 k.val⟩]? = some (.halt 4) := rfl
      exact ⟨by simp [stepRand_halt hpc2], fun o hop => by cases hop⟩
  have hlay := FitsLayout.of_succWidth (r := 5) (w := 6) (base := 1) (off := 0) (slots := 5)
    (Nat.zero_add 5).le (by decide) (by decide)
  exact ⟨reduceProgram_iSup_halted_eq exactAdditiveSimStandard (hArity := arity_le_two_standard)
      (subWidth := true) (fun _ => widthSuccSpec_standard 6) (by decide) hlay hb A,
    reduceProgram_expectedTime_le exactAdditiveSimStandard (hArity := arity_le_two_standard)
      (subWidth := true) (fun _ => widthSuccSpec_standard 6) (by decide) hlay hb⟩

/-- Size-bound instantiation across all four bundled bases (`additive`, `arithmetic`, `standard`,
and `exact`). -/
theorem size_bound_all_bases (c₁ : Code .additive 8) (c₂ : Code .arithmetic 8)
    (c₃ : Code .standard 8) (c₄ : Code .exact 8) :
    (compileCode exactAdditiveSimAdditive arity_le_two_additive false 0 8 c₁).size ≤
      dilation * c₁.size ∧
    (compileCode exactAdditiveSimArithmetic arity_le_two_arithmetic false 0 8 c₂).size ≤
      dilation * c₂.size ∧
    (compileCode exactAdditiveSimStandard arity_le_two_standard false 0 8 c₃).size ≤
      dilation * c₃.size ∧
    (compileCode exactAdditiveSimExact arity_le_two_exact false 0 8 c₄).size ≤
      dilation * c₄.size :=
  ⟨compileCode_size_le _ _ _ _ _ _, compileCode_size_le _ _ _ _ _ _,
   compileCode_size_le _ _ _ _ _ _, compileCode_size_le _ _ _ _ _ _⟩

end WordRAMRegisterReduceTests
