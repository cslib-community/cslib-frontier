/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.DataStructure.WordRAM.WordSize
import CslibFrontier.DataStructure.WordRAM.WordSizeRand
import CslibFrontier.DataStructure.WordRAM.Resizable.WordSize

set_option linter.privateModule false

/-!
# Witness Tests for Word-RAM Data-Structure Word-Size Adjustment

Plain-`module` instantiation checks (without `import all`) covering growing (`w₁ = 2`, `w₂ = 4`,
`C = 1`) and shrinking non-integer ratio (`w₁ = 5`, `w₂ = 3`, `C = 2`) regimes across both
`Basis.standard` (`isExact = false`) and `Basis.exact` (`isExact = true`):

* Fixed-memory `DynamicCertificate`, `initBidirData_rep`, `adjustDynamicCertificate_bound`,
  `adjustDynamicCertificate_amortized` (with nonzero potential and nonempty `inRegs`), and
  growing/shrinking chaining via `adjustAndReduceDynamicCertificate`.
* Fixed-memory deterministic `StateTransitionImpl` (including nonzero `srcBase`, nonempty
  `initParams`, and nonempty `inRegs`), `.toStandard` transport, and growing/shrinking chaining via
  `adjustAndReduceStateTransition`.
* Fixed-memory randomized `StateTransitionImpl` (including non-dyadic `ProbComp.unifFin 2` draws
  with nonzero `srcBase`, nonempty `initParams`, and nonempty `inRegs`), `ObliviousSequenceImpl`
  (with a nontrivial uniform-coin transcript `Contract` and an unguarded total decoder exercised via
  `saturatingDecode`), and growing/shrinking chaining via `adjustAndReduceRandStateTransition` and
  `adjustAndReduceObliviousSequence`.
* Resizable deterministic `adjustRStateTransition` (exercising `.grow`, memory access, and
  `.shrink`) with `.toStandard`, growing/shrinking register-reduce chaining via
  `adjustAndReduceRStateTransitionBaseZero`, adaptive-adversary flat-`RProgram` sequence lifting via
  `adjustRRandStateTransition_seq_program` and `adjustRObliviousSequence_seq_program` (both regimes,
  `haltedDataPMF_spec`, post-init frontier bounds, and direct step cost), and `[.halt out]`
  rejection witnesses (`not_fiberExecRProgramDist_halt`, `not_fiberStateSteps_halt`,
  `not_fiberOblivSteps_halt`).
-/

namespace CslibFrontierTests.WordRAMWordSizeDataStructure

open Cslib Cslib.WordRAM Cslib.WordRAM.WordSize Cslib.WordRAM.RegisterReduce
open Cslib.WordRAM.Resizable
open Cslib.DataStructure Cslib.DataStructure.WordRAM
open Cslib.DataStructure.WordRAM.WordSize
open Cslib.DataStructure.WordRAM.RegisterReduce
open Cslib.DataStructure.SeedCoupled (CoupledState LatentState StepOutcome SeqOutcome)
open scoped ENNReal

private theorem fits_of_lt_four {w v : ℕ} (hw : 2 ≤ w) (hv : v < 4) : Fits w v :=
  lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega : 0 < 2) hw)

/-! ## 1. Fixed-Memory `DynamicCertificate` and Register-Reduce Chaining -/

private abbrev bitSpec : StateTransitionSpec.{0, 0, 0} where
  State := ℕ
  Op := PUnit
  Result _ := ℕ
  valid s _ := s < 2
  step s _ s' a := s' = s ∧ a = s

private def threeRegDyn : DynamicProgram bitSpec 3 .standard where
  code := .seq (.op (.const 0 1)) (.seq (.op (.store 0 1)) (.op (.load 2 0)))
  output := 2
  input _ := false
  encode _ _ := 0
  resultBank _ := 2
  resultType _ := .nat
  resultType_eq _ := rfl

private theorem threeRegDyn_exec {w₁ s : ℕ} (hw₁ : 2 ≤ w₁) (_hs : s < 2) {x : Data 3}
    (h1 : x.regs 1 = s) :
    let y := ((x.set 0 1).write 1 s).set 2 s
    ExecBoundedExact w₁ 2 threeRegDyn.code (threeRegDyn.prepare .unit x) y 3 := by
  have hprep : threeRegDyn.prepare .unit x = x := by
    ext q
    · simp [DynamicProgram.prepare, threeRegDyn]
    · rfl
  rw [hprep]
  have e1 : ExecBoundedExact (B := .standard) w₁ 2 (.op (.const 0 1)) x (x.set 0 1) 1 :=
    .op trivial (by simp [Op.eval, Data.put_of_fits (fits_of_lt_four hw₁ (by decide : 1 < 4))])
  have e2 : ExecBoundedExact (B := .standard) w₁ 2 (.op (.store 0 1)) (x.set 0 1)
      ((x.set 0 1).write 1 s) 1 :=
    .op (by simp [Op.BoundedAccess, Data.set]) (by simp [Op.eval, Data.set, h1])
  have e3 : ExecBoundedExact (B := .standard) w₁ 2 (.op (.load 2 0))
      ((x.set 0 1).write 1 s) (((x.set 0 1).write 1 s).set 2 s) 1 :=
    .op (by simp [Op.BoundedAccess, Data.write, Data.set]) (by simp [Op.eval])
  exact e1.seq (e2.seq e3)

private def threeRegDynCert (w₁ : ℕ) (hw₁ : 2 ≤ w₁) : DynamicCertificate threeRegDyn w₁ where
  rep s x := s < 2 ∧ x.Bounded w₁ ∧ x.regs 1 = s
  bounded hr := hr.2.1
  arguments_fit _ _ _ hq := by simp [threeRegDyn] at hq
  execute o hr _ := by
    cases o
    have he := threeRegDyn_exec hw₁ hr.1 hr.2.2
    refine ⟨_, _, _, _, he.toExec, ⟨rfl, rfl⟩, ?_, hr.1, he.toExec.bounded
      (threeRegDyn.prepare_bounded hr.2.1 fun _ h => by simp [threeRegDyn] at h),
      by simp [Data.set, hr.2.2]⟩
    simp only [DynamicProgram.decode, threeRegDyn, Data.set, ResultType.decode]
    rfl

private theorem threeRegDyn_bound (w₁ : ℕ) (hw₁ : 2 ≤ w₁) :
    DataStructure.Bound (threeRegDynCert w₁ hw₁).impl
      DynamicProgram.OperationTrace.instructions (fun _ _ => 4) :=
  (threeRegDynCert w₁ hw₁).instruction_bound_const 4 fun o hr _ => by
    cases o
    exact ⟨_, 3, (threeRegDyn_exec hw₁ hr.1 hr.2.2).toExec, le_rfl⟩

private theorem threeRegDyn_out_cov (o : bitSpec.Op) (t : ℕ)
    (ht : t < (threeRegDyn.resultType o).words) :
    threeRegDyn.resultBank t ∈ ([2] : List (Fin 3)) := by
  cases o
  simp only [threeRegDyn, ResultType.words, Nat.lt_one_iff] at ht
  subst ht
  simp [threeRegDyn]

private theorem threeRegDyn_out_fit {w₁ w₂ : ℕ} (hw₁ : 2 ≤ w₁) (hw₂ : 2 ≤ w₂)
    {s : bitSpec.State} {x : Data 3} (o : bitSpec.Op) {y : Data 3} {n : ℕ}
    (hr : (threeRegDynCert w₁ hw₁).rep s x) (_ : bitSpec.valid s o)
    (hex : Exec w₁ threeRegDyn.code (threeRegDyn.prepare o x) y n)
    (i : Fin 3) (hi : i ∈ ([2] : List (Fin 3))) : Fits w₂ (y.regs i) := by
  cases o
  simp only [List.mem_singleton] at hi
  subst hi
  have hs : s < 2 := hr.1
  obtain ⟨rfl, _⟩ := hex.unique (threeRegDyn_exec hw₁ hs hr.2.2).toExec
  exact fits_of_lt_four hw₂ (by simp [Data.set]; omega)

private theorem threeRegDyn_access {w₁ : ℕ} (hw₁ : 2 ≤ w₁)
    {s : bitSpec.State} {x : Data 3} (o : bitSpec.Op) {y : Data 3} {n : ℕ}
    (hr : (threeRegDynCert w₁ hw₁).rep s x) (_ : bitSpec.valid s o)
    (hex : Exec w₁ threeRegDyn.code (threeRegDyn.prepare o x) y n) :
    ExecBoundedExact w₁ 2 threeRegDyn.code (threeRegDyn.prepare o x) y n := by
  cases o
  have hdet := threeRegDyn_exec hw₁ hr.1 hr.2.2
  obtain ⟨rfl, rfl⟩ := hex.unique hdet.toExec
  exact hdet

private abbrev mkAdjDyn (w₁ w₂ C : ℕ) (hw₁ : 2 ≤ w₁) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hfit : 1 + packedWords 2 w₁ w₂ ≤ 2 ^ w₂) :=
  adjustDynamicCertificate (C := C) (base := 1) (S := 2) (w₂ := w₂)
    (threeRegDynCert w₁ hw₁) [] [2] hw₂ hC hfit
    (fun _ h => by simp [threeRegDyn] at h) (fun _ h => nomatch h)
    (fun _ _ _ h => by simp [threeRegDyn] at h)
    threeRegDyn_out_cov (threeRegDyn_out_fit hw₁ hw₂) (threeRegDyn_access hw₁)

/-- Growing width (`w₁ = 2 → w₂ = 4`, `packedWords 2 2 4 = 1`) preserves `DynamicCertificate`,
initial state representation, and worst-case instruction `Bound`. -/
example :
    let cert' := mkAdjDyn 2 4 1 (by decide) (by decide) (by decide) (by decide)
    let x₀ : Data 3 := ⟨fun i => if i = 1 then 1 else 0, fun _ => 0⟩
    packedWords 2 2 4 = 1 ∧
      cert'.rep 1 (initBidirData 3 3 1 2 2 4 x₀ (fun _ => 0)) ∧
      DataStructure.Bound cert'.impl DynamicProgram.OperationTrace.instructions
        (fun _ _ => detStepFactor 1 2 4 (maxConstBits threeRegDyn.code) * 4 +
          (detBodyOverhead 3 1 2 4 + ioOverhead 3 0 1)) := by
  refine ⟨by decide, ?_, adjustDynamicCertificate_bound (P := threeRegDyn) (C := 1) (base := 1)
    (S := 2) (w₁ := 2) (w₂ := 4) (hin_fit_w₂ := fun _ _ _ h => (Bool.false_ne_true h).elim)
    (hout_fit_w₂ := threeRegDyn_out_fit (w₁ := 2) (w₂ := 4) (by decide) (by decide))
    (haccess := threeRegDyn_access (w₁ := 2) (by decide)) (threeRegDyn_bound 2 (by decide))⟩
  have hx₀ : Data.Bounded 2 (⟨fun i : Fin 3 => if i = 1 then 1 else 0, fun _ => 0⟩ : Data 3) :=
    ⟨fun i => by fin_cases i <;> decide, fun _ => fits_zero 2⟩
  exact initBidirData_rep (by decide) (by decide) (by decide) (by decide) hx₀
    ⟨by decide, hx₀, rfl⟩ (fun _ => by decide)

/-- Shrinking non-integer width ratio (`w₁ = 5 → w₂ = 3`, `C = 2`, `packedWords 2 5 3 = 4`). -/
example :
    let cert' := mkAdjDyn 5 3 2 (by decide) (by decide) (by decide) (by decide)
    let x₀ : Data 3 := ⟨fun i => if i = 1 then 1 else 0, fun _ => 0⟩
    packedWords 2 5 3 = 4 ∧
      cert'.rep 1 (initBidirData 3 6 1 2 5 3 x₀ (fun _ => 0)) ∧
      DataStructure.Bound cert'.impl DynamicProgram.OperationTrace.instructions
        (fun _ _ => detStepFactor 2 5 3 (maxConstBits threeRegDyn.code) * 4 +
          (detBodyOverhead 3 2 5 3 + ioOverhead 6 0 1)) := by
  refine ⟨by decide, ?_, adjustDynamicCertificate_bound (P := threeRegDyn) (C := 2) (base := 1)
    (S := 2) (w₁ := 5) (w₂ := 3) (hin_fit_w₂ := fun _ _ _ h => (Bool.false_ne_true h).elim)
    (hout_fit_w₂ := threeRegDyn_out_fit (w₁ := 5) (w₂ := 3) (by decide) (by decide))
    (haccess := threeRegDyn_access (w₁ := 5) (by decide)) (threeRegDyn_bound 5 (by decide))⟩
  have hx₀ : Data.Bounded 5 (⟨fun i : Fin 3 => if i = 1 then 1 else 0, fun _ => 0⟩ : Data 3) :=
    ⟨fun i => by fin_cases i <;> decide, fun _ => fits_zero 5⟩
  exact initBidirData_rep (by decide) (by decide) (by decide) (by decide) hx₀
    ⟨by decide, hx₀, rfl⟩ (fun _ => by decide)

/-- Combined growing (`w₁ = 8`, `w₂ = 10`, `C = 1`) and shrinking (`w₁ = 12`, `w₂ = 8`, `C = 2`)
word-size adjustment and register reduction on `threeRegDyn`, yielding `physRegs 0 1 = 3` physical
registers. -/
example :
    Nonempty (DynamicCertificate
      (reduceDynamicProgram exactAdditiveSimStandard false
        (dynamicProgramToStandard (adjustDynamicProgram false 1 threeRegDyn [] [2]))
        [] [lane 3 3 2]) 10) ∧
    Nonempty (DynamicCertificate
      (reduceDynamicProgram exactAdditiveSimStandard false
        (dynamicProgramToStandard (adjustDynamicProgram false 2 threeRegDyn [] [2]))
        [] [lane 3 6 2]) 8) ∧
    physRegs 0 1 = 3 :=
  ⟨⟨adjustAndReduceDynamicCertificate (C := 1) (base := 1) (S := 2) (w₂ := 10)
    (threeRegDynCert 8 (by decide)) [] [2] (by decide) (by decide) (by decide)
    (fun _ h => by simp [threeRegDyn] at h) (fun _ h => nomatch h)
    (fun _ _ _ h => by simp [threeRegDyn] at h)
    threeRegDyn_out_cov (threeRegDyn_out_fit (by decide) (by decide))
    (threeRegDyn_access (by decide)) false
    (FitsLayout.of_bound (by decide) (by decide) (by decide))⟩,
   ⟨adjustAndReduceDynamicCertificate (C := 2) (base := 1) (S := 2) (w₂ := 8)
    (threeRegDynCert 12 (by decide)) [] [2] (by decide) (by decide) (by decide)
    (fun _ h => by simp [threeRegDyn] at h) (fun _ h => nomatch h)
    (fun _ _ _ h => by simp [threeRegDyn] at h)
    threeRegDyn_out_cov (threeRegDyn_out_fit (by decide) (by decide))
    (threeRegDyn_access (by decide)) false
    (FitsLayout.of_bound (by decide) (by decide) (by decide))⟩, rfl⟩

private def copyInDyn : DynamicProgram bitSpec 3 .standard where
  code := .op (.copy 2 0)
  output := 2
  input i := i == 0
  encode _ _ := 1
  resultBank _ := 2
  resultType _ := .nat
  resultType_eq _ := rfl

private theorem copyInDyn_exec {w₁ : ℕ} (x : Data 3) :
    ExecBoundedExact (B := .standard) w₁ 1 copyInDyn.code (copyInDyn.prepare .unit x)
      ((copyInDyn.prepare .unit x).set 2 1) 1 :=
  .op trivial (by simp [Op.eval, DynamicProgram.prepare, copyInDyn])

private def copyInDynCert : DynamicCertificate copyInDyn 5 where
  rep s x := s = 1 ∧ x.Bounded 5
  bounded hr := hr.2
  arguments_fit _ _ _ _ := show Fits 5 1 by decide
  execute {_ x} o hr _ := by
    cases o
    have he := copyInDyn_exec (w₁ := 5) x
    refine ⟨_, 1, 1, 1, he.toExec, ⟨hr.1.symm, hr.1.symm⟩, ?_, rfl,
      he.toExec.bounded (copyInDyn.prepare_bounded hr.2 fun _ _ => show Fits 5 1 by decide)⟩
    simp only [DynamicProgram.decode, copyInDyn, Data.set, ResultType.decode]
    rfl

/-- Direct `adjustDynamicCertificate_amortized` instantiation with nonempty `inRegs = [0]` and
nonzero potential `fun s _ => s + 1`. -/
example :
    let cert' := adjustDynamicCertificate (C := 2) (base := 1) (S := 1) (w₂ := 3)
      copyInDynCert [0] [2] (by decide) (by decide) (by decide)
      (fun i h => by fin_cases i <;> simp [copyInDyn] at h ⊢)
      (fun i h => by simp only [List.mem_singleton] at h; subst h; rfl)
      (fun _ _ _ _ => show Fits 3 1 by decide)
      (fun o t ht => by
        cases o; simp only [copyInDyn, ResultType.words, Nat.lt_one_iff] at ht
        subst ht; exact List.mem_singleton.mpr rfl)
      (fun {_ x} o {_ _} _ _ hex i hi => by
        cases o; simp only [List.mem_singleton] at hi; subst hi
        obtain ⟨rfl, _⟩ := hex.unique (copyInDyn_exec (w₁ := 5) x).toExec
        exact fits_of_lt_four (by decide)
          (by simp only [Data.set_regs, Function.update_self]; decide))
      (fun {_ x} o {_ _} _ _ hex => by
        cases o; have hd := copyInDyn_exec (w₁ := 5) x
        obtain ⟨rfl, rfl⟩ := hex.unique hd.toExec; exact hd)
    DataStructure.Amortized cert'.impl DynamicProgram.OperationTrace.instructions
      (fun s _ => detStepFactor 2 5 3 (maxConstBits copyInDyn.code) * (s + 1))
      (fun _ _ => detStepFactor 2 5 3 (maxConstBits copyInDyn.code) * 2 +
        (detBodyOverhead 3 2 5 3 + ioOverhead 6 1 1)) :=
  adjustDynamicCertificate_amortized (potential := fun s _ => s + 1) (charge := fun _ _ => 2)
    (fun _ _ _ _ _ => rfl) ⟨fun {s x o a y tr} hr _ he => by
      cases o
      have hdet := copyInDyn_exec (w₁ := 5) x
      obtain ⟨rfl, hinst⟩ := he.eq_of_exec hdet.toExec
      obtain ⟨_, _, _, hdec, _⟩ := he
      exact ⟨1, ⟨hr.1.symm, by
        simp only [DynamicProgram.decode, copyInDyn, Data.set, ResultType.decode] at hdec
        exact (Option.some.inj hdec).symm.trans hr.1.symm⟩,
        ⟨rfl, hdet.toExec.bounded
          (copyInDyn.prepare_bounded hr.2 fun _ _ => show Fits 5 1 by decide)⟩,
        by simp [hinst, hr.1]⟩⟩

/-! ## 2. Fixed-Memory Deterministic `StateTransitionImpl` and Chaining -/

private abbrev oneSpec : StateTransitionSpec.{0, 0, 0} where
  State := PUnit
  Op := PUnit
  Result _ := ℕ
  valid _ _ := True
  step _ _ _ a := a = 1

private def addSim : (isExact : Bool) → exactAdditive.Simulates (wordBasis isExact)
  | false => exactAdditiveSimStandard
  | true => exactAdditiveSimExact

private def twoWordSpan (isExact : Bool) : Code (wordBasis isExact) 6 :=
  .seq (.op (.const 0 0)) <|
  .seq (.op (.const 1 1)) <|
  .seq (.op (.const 2 0)) <|
  .seq (.op (.copy 3 4)) <|
  .op (.const 4 2)

private theorem twoWordSpan_exec (isExact : Bool) {w₁ : ℕ} (hw₁ : 2 ≤ w₁) {x : Data 6}
    (hfr : x.regs 4 = 0) :
    let y := (((x.set 0 0).set 1 1).set 2 0).set 3 0 |>.set 4 2
    ExecWithin w₁ (twoWordSpan isExact) x y 5 ∧
      y.regs 0 = 0 ∧ y.regs 1 = 1 ∧ y.regs 2 = 0 ∧ y.regs 3 = 0 ∧ y.regs 4 = 2 ∧
      y.mem = x.mem := by
  let x1 := x.set 0 0
  let x2 := x1.set 1 1
  let x3 := x2.set 2 0
  let x4 := x3.set 3 0
  let y := x4.set 4 2
  have e1 : ExecWithin (B := wordBasis isExact) w₁ (.op (.const 0 0)) x x1 1 :=
    .op (by simp [Op.eval, Data.put_of_fits (fits_zero w₁), x1])
  have e2 : ExecWithin (B := wordBasis isExact) w₁ (.op (.const 1 1)) x1 x2 1 :=
    .op (by simp [Op.eval, Data.put_of_fits (fits_of_lt_four hw₁ (by decide : 1 < 4)), x2])
  have e3 : ExecWithin (B := wordBasis isExact) w₁ (.op (.const 2 0)) x2 x3 1 :=
    .op (by simp [Op.eval, Data.put_of_fits (fits_zero w₁), x3])
  have e4 : ExecWithin (B := wordBasis isExact) w₁ (.op (.copy 3 4)) x3 x4 1 :=
    .op (by simp [Op.eval, x4, x3, x2, x1, Data.set, hfr])
  have e5 : ExecWithin (B := wordBasis isExact) w₁ (.op (.const 4 2)) x4 y 1 :=
    .op (by simp [Op.eval, Data.put_of_fits (fits_of_lt_four hw₁ (by decide : 2 < 4)), y])
  exact ⟨e1.seq (e2.seq (e3.seq (e4.seq e5))), rfl, rfl, rfl, rfl, rfl, rfl⟩

private def sixRegDetSub (isExact : Bool) : SubroutineCode (wordBasis isExact) 6 0 where
  allocSpan := twoWordSpan isExact
  initSetup := .seq (.op (.const 5 1)) (.op (.store 5 5))
  code := .seq (.op (.const 5 1)) (.op (.load 5 5))
  frontierReg := 4
  baseReg := 3
  initParams := Fin.elim0
  curReg := 2
  zeroReg := 0
  oneReg := 1
  incCur := addOp (addSim isExact) 2 2 1
  input _ := false
  output := 5

private theorem sixReg_setup_exec (isExact : Bool) {w₁ : ℕ} (hw₁ : 2 ≤ w₁) (x : Data 6) :
    ExecBoundedExact w₁ 2 (sixRegDetSub isExact).initSetup x ((x.set 5 1).write 1 1) 2 := by
  have e1 : ExecBoundedExact (B := wordBasis isExact) w₁ 2 (.op (.const 5 1)) x (x.set 5 1) 1 :=
    .op trivial (by simp [Op.eval, Data.put_of_fits (fits_of_lt_four hw₁ (by decide : 1 < 4))])
  have e2 : ExecBoundedExact (B := wordBasis isExact) w₁ 2 (.op (.store 5 5)) (x.set 5 1)
      ((x.set 5 1).write 1 1) 1 :=
    .op (by simp [Op.BoundedAccess, Data.set]) (by simp [Op.eval, Data.set])
  exact e1.seq e2

private theorem sixReg_detCode_exec (isExact : Bool) {w₁ : ℕ} (hw₁ : 2 ≤ w₁) {x : Data 6}
    (hm : x.mem 1 = 1) :
    ExecBoundedExact w₁ 2 (sixRegDetSub isExact).code x (x.set 5 1) 2 := by
  have e1 : ExecBoundedExact (B := wordBasis isExact) w₁ 2 (.op (.const 5 1)) x (x.set 5 1) 1 :=
    .op trivial (by simp [Op.eval, Data.put_of_fits (fits_of_lt_four hw₁ (by decide : 1 < 4))])
  have e2 : ExecBoundedExact (B := wordBasis isExact) w₁ 2 (.op (.load 5 5)) (x.set 5 1)
      (x.set 5 1) 1 := by
    have hset : (x.set 5 1).set 5 1 = x.set 5 1 := by
      ext q
      · simp [Data.set]
      · rfl
    exact .op (by simp [Op.BoundedAccess, Data.set]) (by simp [Op.eval, hm, hset])
  exact e1.seq e2

private abbrev sixRegDetCert (isExact : Bool) (w₁ : ℕ) (hw₁ : 2 ≤ w₁) :
    StateTransitionImpl (sixRegDetSub isExact) oneSpec w₁ 0 Fin.elim0 .unit where
  space := 2
  spanTime := 5
  setupTime := 2
  initPotential := 0
  charge _ _ := 2
  rep _ x := x.Bounded w₁ ∧ x.mem 1 = 1
  potential _ := 0
  encode _ _ := 0
  argMatch _ _ := True
  decode _ regs := some (regs 5)
  bounded hr := hr.1
  arguments_fit _ _ _ h := by simp [sixRegDetSub] at h
  encode_matches _ _ := trivial
  rep_supported _ hmem hb' hr :=
    ⟨hb', (hmem 1 (by simp [Block.mem_footprint, Block.Owns])).trans hr.2⟩
  potential_supported _ _ _ := rfl
  clear_nodup := by dsimp [sixRegDetSub]; decide
  params_not_clear j := j.elim0
  incCur_eval h1 hsum := by
    dsimp only [sixRegDetSub] at h1 hsum ⊢
    rw [← h1] at hsum
    have h := eval_addOp (addSim isExact) 2 2 1 _ hsum
    rwa [h1] at h
  span_exec _ hfr _ := by
    obtain ⟨he, _, _, _, h3, h4, hm⟩ := twoWordSpan_exec isExact hw₁ hfr
    exact ⟨_, he, hm, h3, h4, fun j => j.elim0⟩
  setup_exec {x₁} hx _ hfr _ _ := by
    have e1 : ExecWithin (B := wordBasis isExact) w₁ (.op (.const 5 1)) x₁ (x₁.set 5 1) 1 :=
      .op (by simp [Op.eval, Data.put_of_fits (fits_of_lt_four hw₁ (by decide : 1 < 4))])
    have e2 : ExecWithin (B := wordBasis isExact) w₁ (.op (.store 5 5)) (x₁.set 5 1)
        ((x₁.set 5 1).write 1 1) 1 :=
      .op (by simp [Op.eval, Data.set])
    exact ⟨_, e1.seq e2, hfr,
      ⟨(sixReg_setup_exec isExact hw₁ x₁).bounded hx, by simp [Data.write]⟩, le_rfl,
      fun a ha => by
        simp only [Block.mem_footprint, Block.Owns] at ha
        exact Function.update_of_ne (by omega) ..⟩
  step_exec _ hr _ _ := by
    have he := sixReg_detCode_exec isExact hw₁ hr.2
    exact ⟨_, .unit, 1, 2, he.toExec, rfl, rfl, ⟨he.bounded hr.1, hr.2⟩, fun _ _ => rfl, le_rfl⟩

private abbrev mkAdjDet (isExact : Bool) (w₁ w₂ C : ℕ) (hw₁ : 2 ≤ w₁) (hw₂ : 2 ≤ w₂)
    (hC : w₁ ≤ C * w₂) (hw₁_fit : Fits w₂ w₁) (hfit : Fits w₂ (1 + packedWords 2 w₁ w₂)) :=
  adjustStateTransition (C := C) (base := 1) (w₂ := w₂)
    (sixRegDetCert isExact w₁ hw₁) [] [5] hw₂ hC hw₁_fit
    (show Fits w₁ (2 + 0) from fits_of_lt_four hw₁ (by decide)) hfit
    (fun j => j.elim0) ⟨fun j₁ => j₁.elim0, fun j => j.elim0, fun j => j.elim0⟩
    (fun _ h => by simp [sixRegDetSub] at h) (fun _ h => nomatch h)
    (fun _ _ _ h => by simp [sixRegDetSub] at h)
    (fun _ _ _ h => by simp [h 5 (by simp)])
    (fun {_ _} _ {_ _} hr _ _ hex i hi => by
      simp only [List.mem_singleton] at hi
      subst hi
      obtain ⟨rfl, _⟩ := hex.unique (sixReg_detCode_exec isExact hw₁ hr.2).toExec
      exact fits_of_lt_four hw₂ (show (Data.set _ 5 1).regs 5 < 4 by simp [Data.set]))
    (fun {x₁ _ _} _ _ _ _ _ hex => by
      have hd := sixReg_setup_exec isExact hw₁ x₁
      obtain ⟨rfl, rfl⟩ := hex.unique hd.toExec
      exact hd)
    (fun {_ _} _ {_ _} hr _ _ hex => by
      have hd := sixReg_detCode_exec isExact hw₁ hr.2
      obtain ⟨rfl, rfl⟩ := hex.unique hd.toExec
      exact hd)

/-- Fixed-memory deterministic `adjustStateTransition` across both bases (`false`/`true`) for
growing (`2 → 4`, `space = 1`) and shrinking (`5 → 3`, `C = 2`, `space = 4`), plus `.toStandard`. -/
example (isExact : Bool) :
    (mkAdjDet isExact 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide)).space = 1 ∧
    (mkAdjDet isExact 5 3 2 (by decide) (by decide) (by decide) (by decide)
      (by decide)).toStandard.space = 4 :=
  ⟨by cases isExact <;> decide, by cases isExact <;> decide⟩

private def layout6to5 : SubroutineLayout 6 0 5 where
  p0 := 0
  p1 := 1
  pBase := 3
  pFrontier := 4
  pCur := 2
  initPhys := Fin.elim0
  inPairs := []
  outPairs := [(5, 0)]
  output := 0
  clear_nodup := by decide
  params_not_clear j := j.elim0
  params_not_frontier j := j.elim0
  in_src_nodup := by decide
  in_dst_nodup := by decide
  in_ne_base _ h := nomatch h
  out_nodup := by decide
  out_ne_base _ h := by
    simp only [List.mem_singleton] at h
    subst h
    decide

private abbrev mkAdjRedDet (isExact : Bool) (w₁ w₂ C : ℕ) (hw₁ : 2 ≤ w₁) (hw₂ : 2 ≤ w₂)
    (hC : w₁ ≤ C * w₂) (hw₁_fit : Fits w₂ w₁) (hS_fit : Fits w₁ (2 + 0))
    (hfit_tot : Fits w₂ (1 + (packedWords (2 + 0) w₁ w₂ + (bidirRegs 6 C + 1)))) :=
  adjustAndReduceStateTransition (C := C) (base := 1) (w₂ := w₂)
    (sixRegDetCert isExact w₁ hw₁) layout6to5 hw₂ hC hw₁_fit hS_fit hfit_tot
    (fun j => j.elim0) (fun j => j.elim0)
    ⟨fun j₁ => j₁.elim0, fun j => j.elim0, fun j => j.elim0⟩
    (fun _ h => by simp [sixRegDetSub] at h) (fun _ h => nomatch h)
    (fun _ _ _ h => by simp [sixRegDetSub] at h)
    (fun _ _ _ h => by simp [h (5, 0) (by simp [layout6to5])])
    (fun {_ _} _ {_ _} hr _ _ hex p hp => by
      simp only [layout6to5, List.mem_singleton] at hp
      subst hp
      obtain ⟨rfl, _⟩ := hex.unique (sixReg_detCode_exec isExact hw₁ hr.2).toExec
      exact fits_of_lt_four hw₂ (by simp [Data.set]))
    (fun {x₁ _ _} _ _ _ _ _ hex => by
      have hd := sixReg_setup_exec isExact hw₁ x₁
      obtain ⟨rfl, rfl⟩ := hex.unique hd.toExec
      exact hd)
    (fun {_ _} _ {_ _} hr _ _ hex => by
      have hd := sixReg_detCode_exec isExact hw₁ hr.2
      obtain ⟨rfl, rfl⟩ := hex.unique hd.toExec
      exact hd)

/-- Combined growing (`w₁ = 8`, `w₂ = 10`, `C = 1`) and shrinking (`w₁ = 12`, `w₂ = 8`, `C = 2`)
word-size adjustment and register reduction via `adjustAndReduceStateTransition` onto `layout6to5`.
-/
example (isExact : Bool) :
    (mkAdjRedDet isExact 8 10 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).space =
        packedWords 2 8 10 + (bidirRegs 6 1 + 1) ∧
    (mkAdjRedDet isExact 12 8 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).space =
        packedWords 2 12 8 + (bidirRegs 6 2 + 1) :=
  ⟨rfl, rfl⟩

private def sevenRegSpan : Code .exact 7 :=
  .seq (.op (.const 0 0)) <| .seq (.op (.const 1 1)) <| .seq (.op (.const 2 0)) <|
  .seq (.op (.copy 3 4)) <| .seq (.op (.const 4 2)) (.op (.const 6 1))

private theorem sevenRegSpan_exec {x : Data 7} (hfr : x.regs 4 = 1) :
    let x1 := x.set 0 0
    let x2 := x1.set 1 1
    let x3 := x2.set 2 0
    let x4 := x3.set 3 1
    let x5 := x4.set 4 2
    let y := x5.set 6 1
    ExecWithin (B := .exact) 5 sevenRegSpan x y 6 ∧ y.mem = x.mem ∧
      y.regs 3 = 1 ∧ y.regs 4 = 2 ∧ y.regs 6 = 1 := by
  let x1 := x.set 0 0; let x2 := x1.set 1 1; let x3 := x2.set 2 0
  let x4 := x3.set 3 1; let x5 := x4.set 4 2; let y := x5.set 6 1
  have e1 : ExecWithin (B := .exact) 5 (.op (.const 0 0)) x x1 1 :=
    .op (by simp [Op.eval, Data.put_of_fits (show Fits 5 0 by decide), x1])
  have e2 : ExecWithin (B := .exact) 5 (.op (.const 1 1)) x1 x2 1 :=
    .op (by simp [Op.eval, Data.put_of_fits (show Fits 5 1 by decide), x2])
  have e3 : ExecWithin (B := .exact) 5 (.op (.const 2 0)) x2 x3 1 :=
    .op (by simp [Op.eval, Data.put_of_fits (show Fits 5 0 by decide), x3])
  have e4 : ExecWithin (B := .exact) 5 (.op (.copy 3 4)) x3 x4 1 :=
    .op (by simp [Op.eval, x4, x3, x2, x1, Data.set, hfr])
  have e5 : ExecWithin (B := .exact) 5 (.op (.const 4 2)) x4 x5 1 :=
    .op (by simp [Op.eval, Data.put_of_fits (show Fits 5 2 by decide), x5])
  have e6 : ExecWithin (B := .exact) 5 (.op (.const 6 1)) x5 y 1 :=
    .op (by simp [Op.eval, Data.put_of_fits (show Fits 5 1 by decide), y])
  exact ⟨e1.seq (e2.seq (e3.seq (e4.seq (e5.seq e6)))), rfl, rfl, rfl, rfl⟩

private def sevenRegDetSub : SubroutineCode (wordBasis true) 7 1 where
  allocSpan := sevenRegSpan
  initSetup := .op (.store 3 6)
  code := .op (.load 5 5)
  frontierReg := 4
  baseReg := 3
  initParams _ := 6
  curReg := 2
  zeroReg := 0
  oneReg := 1
  incCur := addOp exactAdditiveSimExact 2 2 1
  input i := i == 5
  output := 5

private theorem sevenReg_setup_eb {x₁ : Data 7} (hb : x₁.regs sevenRegDetSub.baseReg = 1)
    (hpar : ∀ j : Fin 1, x₁.regs (sevenRegDetSub.initParams j) = 1) :
    ExecBoundedExact (B := wordBasis true) 5 2 sevenRegDetSub.initSetup x₁ (x₁.write 1 1) 1 := by
  dsimp only [sevenRegDetSub] at hb hpar ⊢
  exact .op (by simp [Op.BoundedAccess, hb]) (by simp [Op.eval, hb, hpar 0])

private abbrev sevenRegDetCert : StateTransitionImpl sevenRegDetSub oneSpec 5 1 (fun _ => 1) .unit
    where
  space := 1
  spanTime := 6
  setupTime := 1
  initPotential := 0
  charge _ _ := 1
  rep _ x := x.Bounded 5 ∧ x.mem 1 = 1
  potential _ := 0
  encode _ _ := 1
  argMatch _ regs := regs 5 = 1
  decode _ regs := some (regs 5)
  bounded hr := hr.1
  arguments_fit _ _ _ _ := show Fits 5 1 by decide
  encode_matches _ _ := rfl
  rep_supported _ hmem hb' hr :=
    ⟨hb', (hmem 1 (by simp [Block.mem_footprint, Block.Owns])).trans hr.2⟩
  potential_supported _ _ _ := rfl
  clear_nodup := by dsimp [sevenRegDetSub]; decide
  params_not_clear _ := by dsimp [sevenRegDetSub]; decide
  incCur_eval h1 hsum := by
    dsimp only [sevenRegDetSub] at h1 hsum ⊢
    rw [← h1] at hsum; have h := eval_addOp exactAdditiveSimExact 2 2 1 _ hsum; rwa [h1] at h
  span_exec _ hfr _ :=
    let ⟨he, hm, h3, h4, h6⟩ := sevenRegSpan_exec hfr; ⟨_, he, hm, h3, h4, fun _ => h6⟩
  setup_exec {x₁} hx hb hfr hpar _ :=
    ⟨x₁.write 1 1, (sevenReg_setup_eb hb hpar).toExec.within, hfr,
      ⟨hx.write (hpar 0 ▸ hx.1 6), by simp [Data.write]⟩, le_rfl, fun a ha => by
        simp only [Block.mem_footprint, Block.Owns] at ha
        exact Function.update_of_ne (by omega) ..⟩
  step_exec {_ x₁} _ hr _ harg :=
    ⟨x₁.set 5 1, .unit, 1, 1,
      .op (by simp [Op.eval, harg, hr.2]), rfl, rfl,
      ⟨hr.1.set (show Fits 5 1 by decide), hr.2⟩, fun _ _ => rfl, le_rfl⟩

/-- `adjustStateTransition` with nonzero `srcBase = 1`, nonempty `initParams` (`k_init = 1`), and
nonempty `inRegs = [5]`. -/
example :
    (adjustStateTransition (C := 2) (base := 1) (w₂ := 3) sevenRegDetCert [5] [5]
      (by decide) (by decide) (by decide)
      (show Fits 5 (1 + 1) by decide) (show Fits 3 (1 + packedWords (1 + 1) 5 3) by decide)
      (fun _ => show Fits 5 1 by decide)
      ⟨fun _ _ _ => rfl, fun _ h => by dsimp [sevenRegDetSub] at h; omega,
        fun _ h => by dsimp [sevenRegDetSub] at h; omega⟩
      (fun i h => by fin_cases i <;> simp [sevenRegDetSub] at h ⊢)
      (fun i h => by simp only [List.mem_singleton] at h; subst h; rfl)
      (fun _ _ _ _ => show Fits 3 1 by decide)
      (fun _ _ _ h => by simp [h 5 (by simp)])
      (fun {_ x₁} _ {_ _} hr _ harg hex i hi => by
        simp only [List.mem_singleton] at hi; subst hi
        have hd : Exec (B := wordBasis true) 5 sevenRegDetSub.code x₁ (x₁.set 5 1) 1 :=
          .op (by simp [Op.eval, show x₁.regs 5 = 1 from harg,
            show x₁.mem 1 = 1 from hr.2])
        obtain ⟨rfl, _⟩ := hex.unique hd
        exact fits_of_lt_four (by decide)
          (by simp only [Data.set_regs, Function.update_self]; decide))
      (fun {x₁ _ _} _ hb _ hpar _ hex => by
        have hd := sevenReg_setup_eb hb hpar
        obtain ⟨rfl, rfl⟩ := hex.unique hd.toExec; exact hd)
      (fun {_ x₁} _ {_ _} hr _ harg hex => by
        have h5 : x₁.regs 5 = 1 := harg
        have hm : x₁.mem 1 = 1 := hr.2
        have hd : ExecBoundedExact (B := wordBasis true) 5 2 sevenRegDetSub.code x₁
            (x₁.set 5 1) 1 :=
          .op (by simp [Op.BoundedAccess, h5]) (by simp [Op.eval, h5, hm])
        obtain ⟨rfl, rfl⟩ := hex.unique hd.toExec; exact hd)).space = packedWords 2 5 3 :=
  rfl

/-! ## 3. Fixed-Memory Randomized Wrappers and Chaining -/

private abbrev coinSpec : StateTransitionSpec.{0, 0, 0} where
  State := PUnit
  Op := PUnit
  Result _ := ℕ
  valid _ _ := True
  step _ _ _ a := a ≤ 1

private def sixRegRandSub (isExact : Bool) : SubroutineCode (wordBasis isExact) 6 0 :=
  { sixRegDetSub isExact with code := .seq (sixRegDetSub isExact).code (.rand 5 5) }

private theorem twoOp_execRand {isExact : Bool} {r w S : ℕ} {o₁ o₂ : Op (wordBasis isExact) r}
    {x y z : Data r} (hb₁ : o₁.BoundedAccess S x) (hev₁ : o₁.eval w x = some y)
    (hb₂ : o₂.BoundedAccess S y) (hev₂ : o₂.eval w y = some z) :
    ExecRandBounded (B := wordBasis isExact) w S (.seq (.op o₁) (.op o₂)) x (pure (z, 2)) := by
  have h1 : ExecRandBounded (B := wordBasis isExact) w S (.op o₁) x (pure (y, 1)) := .op hb₁ hev₁
  have h2 : ExecRandBounded (B := wordBasis isExact) w S (.op o₂) y (pure (z, 1)) := .op hb₂ hev₂
  have hs : ExecRandBounded (B := wordBasis isExact) w S (.seq (.op o₁) (.op o₂)) x
      (do let z₁ ← (pure (y, 1) : ProbComp _); let z₂ ← (pure (z, 1) : ProbComp _)
          pure (z₂.1, z₁.2 + z₂.2)) := by
    refine Cslib.Program.ExecRand.seq (m₂ := fun _ => pure (z, 1)) h1 fun p hp => ?_
    obtain rfl : p = (y, 1) := by simpa using hp
    exact h2
  simpa using hs

private theorem sixReg_setup_rb (isExact : Bool) {w₁ : ℕ} (hw₁ : 2 ≤ w₁) (x : Data 6) :
    HasExecRandBounded w₁ 2 (sixRegRandSub isExact).initSetup x
      (PMF.pure ((x.set 5 1).write 1 1)) (2 : ℝ≥0∞) := by
  have h1f := fits_of_lt_four hw₁ (by decide : 1 < 4)
  exact ⟨_, twoOp_execRand (isExact := isExact) (w := w₁) (S := 2)
    (o₁ := .const 5 1) (o₂ := .store 5 5) (x := x) (y := x.set 5 1) (z := (x.set 5 1).write 1 1)
    trivial (by simp [Op.eval, Data.put_of_fits h1f])
    (by simp [Op.BoundedAccess, Data.set]) (by simp [Op.eval, Data.set]), by simp, by simp⟩

private theorem sixReg_randCode_rb (isExact : Bool) {w₁ : ℕ} (hw₁ : 2 ≤ w₁) {x : Data 6}
    (hm : x.mem 1 = 1) :
    HasExecRandBounded w₁ 2 (sixRegRandSub isExact).code x
      ((ProbComp.unifFin 1).eval.map fun k => (x.set 5 1).set 5 k.val) (3 : ℝ≥0∞) := by
  have h1f := fits_of_lt_four hw₁ (by decide : 1 < 4)
  have hset : (x.set 5 1).set 5 1 = x.set 5 1 := by ext q <;> simp [Data.set]
  have hm₁ := twoOp_execRand (isExact := isExact) (w := w₁) (S := 2)
    (o₁ := .const 5 1) (o₂ := .load 5 5) (x := x) (y := x.set 5 1) (z := x.set 5 1)
    trivial (by simp [Op.eval, Data.put_of_fits h1f])
    (by simp [Op.BoundedAccess, Data.set]) (by simp [Op.eval, hm, hset])
  let m₂ : ProbComp (Data 6 × ℕ) :=
    (fun k : Fin 2 => ((x.set 5 1).set 5 k.val, 1)) <$> ProbComp.unifFin 1
  have hr : ExecRandBounded (B := wordBasis isExact) w₁ 2 (.rand 5 5) (x.set 5 1) m₂ := by
    dsimp only [m₂]
    rw [map_eq_bind_pure_comp]
    exact .rand (by simp [Data.set, h1f])
  have hs : ExecRandBounded (B := wordBasis isExact) w₁ 2
      (Program.Code.seq ((Code.op (.const 5 1)).seq (.op (.load 5 5))) (Code.rand 5 5)) x
      (do let z₁ ← (pure (x.set 5 1, 2) : ProbComp _); let z₂ ← m₂
          pure (z₂.1, z₁.2 + z₂.2)) := by
    refine Cslib.Program.ExecRand.seq (m₂ := fun _ => m₂) hm₁ fun p hp => ?_
    obtain rfl : p = (x.set 5 1, 2) := by simpa using hp
    exact hr
  refine ⟨_, hs, by simp [m₂, ProbComp.eval_map], ?_⟩
  simp only [pure_bind, ProbComp.expect_bind, ProbComp.expect_pure, Nat.cast_add, Nat.cast_ofNat]
  simp only [m₂, ProbComp.expect, ProbComp.eval_map]
  calc ∑' a : Data 6 × ℕ,
        (PMF.map (fun k : Fin 2 => ((x.set 5 1).set 5 k.val, 1)) (ProbComp.unifFin 1).eval) a *
          (2 + (a.2 : ℝ≥0∞))
      ≤ ∑' a : Data 6 × ℕ,
        (PMF.map (fun k : Fin 2 => ((x.set 5 1).set 5 k.val, 1))
          (ProbComp.unifFin 1).eval) a * 3 := by
        refine tsum_le_tsum fun a => ?_
        by_cases ha : a ∈
            (PMF.map (fun k : Fin 2 => ((x.set 5 1).set 5 k.val, 1))
              (ProbComp.unifFin 1).eval).support
        · obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
          norm_num
        · rw [PMF.mem_support_iff, not_not] at ha
          rw [ha]
          simp
    _ = 3 := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem unit_unif_seed_le {α β : Type*} (ν : PMF α) (g : α → Fin 2 → β) (θ : PUnit) :
    (PMF.map CoupledState.seed (ν.bind fun t =>
      (ProbComp.unifFin 1).eval.map fun k : Fin 2 =>
        (⟨.unit, .unit, g t k⟩ : CoupledState PUnit PUnit β))) θ ≤ 1 * (PMF.pure .unit) θ := by
  cases θ
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.pure_apply, ↓reduceIte, mul_one,
    PMF.bind_apply, PMF.map_apply]
  simp_rw [PMF.tsum_coe, mul_one, PMF.tsum_coe]
  exact le_rfl

private noncomputable abbrev sixRegRandCert (isExact : Bool) (w₁ : ℕ) (hw₁ : 2 ≤ w₁) :
    Randomized.StateTransitionImpl (sixRegRandSub isExact) coinSpec w₁ 0 Fin.elim0 .unit where
  Seed := PUnit
  seedLaw := PMF.pure .unit
  space := 2
  spanTime := 5
  setupTime := 2
  initPotential := 0
  charge _ _ := 3
  rep _ _ x := x.Bounded w₁ ∧ x.mem 1 = 1
  potential _ _ := 0
  encode _ _ := 0
  argMatch _ _ := True
  decode _ regs := some (regs 5)
  bounded hr := hr.1
  arguments_fit _ _ _ h := by simp [sixRegRandSub, sixRegDetSub] at h
  encode_matches _ _ := trivial
  rep_supported _ hmem hb' hr :=
    ⟨hb', (hmem 1 (by simp [Block.mem_footprint, Block.Owns])).trans hr.2⟩
  potential_supported _ _ _ := rfl
  clear_nodup := by dsimp [sixRegRandSub, sixRegDetSub]; decide
  params_not_clear j := j.elim0
  incCur_eval h1 hsum := (sixRegDetCert isExact w₁ hw₁).incCur_eval h1 hsum
  span_exec hx hfr hpar := (sixRegDetCert isExact w₁ hw₁).span_exec hx hfr hpar
  setup_exec {x₁} hx _ hfr _ _ := by
    obtain ⟨m, hm, hev, hexp⟩ := sixReg_setup_rb isExact hw₁ x₁
    refine ⟨PMF.pure (.unit, (x₁.set 5 1).write 1 1), ?_, fun _ => by simp, fun p hp => ?_⟩
    · simpa [hev] using (ExecCodeDistBounded.of_execRandBounded hm).toExecCodeDist.mono hexp
    · rw [PMF.mem_support_pure_iff] at hp
      subst hp
      exact ⟨hfr, ⟨(sixReg_setup_exec isExact hw₁ x₁).bounded hx, by simp [Data.write]⟩, le_rfl,
        fun a ha => by
          simp only [Block.mem_footprint, Block.Owns] at ha
          exact Function.update_of_ne (by omega) ..⟩
  step_exec _ ν _ _ hsupp := by
    let μ (t : CoupledState PUnit PUnit (Data 6)) :=
      (ProbComp.unifFin 1).eval.map fun k : Fin 2 =>
        (⟨.unit, .unit, (t.data.set 5 1).set 5 k.val⟩ : CoupledState PUnit PUnit (Data 6))
    refine ⟨μ, fun _ => 3, fun t ht => ?_,
      unit_unif_seed_le ν fun t k => (t.data.set 5 1).set 5 k.val,
      fun _ => ⟨.unit, fun _ _ => rfl⟩, by simp⟩
    obtain ⟨_, hr, _⟩ := hsupp t ht
    obtain ⟨m, hm, hev, hexp⟩ := sixReg_randCode_rb isExact hw₁ hr.2
    refine ⟨by simpa [μ, PMF.map_comp, Function.comp_def, hev] using
        (ExecCodeDistBounded.of_execRandBounded hm).toExecCodeDist.mono hexp, fun q hq => ?_⟩
    obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hq
    exact ⟨k.val, Nat.lt_succ_iff.mp k.isLt, rfl,
      ⟨(hr.1.set (fits_of_lt_four hw₁ (by decide))).set (fits_of_lt_four hw₁ (by omega)), hr.2⟩,
      fun _ _ => rfl⟩

private theorem sixReg_rand_hsetup_rb (isExact : Bool) {w₁ : ℕ} (hw₁ : 2 ≤ w₁) :
    RandStateSetupHyp (sixRegRandCert isExact w₁ hw₁) :=
  fun {x₁} hx _ _ _ _ => ⟨PMF.pure (.unit, (x₁.set 5 1).write 1 1),
    by simpa using sixReg_setup_rb isExact hw₁ x₁, fun _ => by simp,
    fun p hp => by
      rw [PMF.mem_support_pure_iff] at hp; subst hp
      exact ⟨⟨(sixReg_setup_exec isExact hw₁ x₁).bounded hx, by simp [Data.write]⟩, le_rfl⟩⟩

private theorem sixReg_rand_hstep_rb (isExact : Bool) {w₁ w₂ : ℕ} (hw₁ : 2 ≤ w₁) (hw₂ : 2 ≤ w₂) :
    RandStateStepHyp (sixRegRandCert isExact w₁ hw₁) w₂ [5] := fun _ ν _ _ hsupp => by
  let μ (t : CoupledState PUnit PUnit (Data 6)) :=
    (ProbComp.unifFin 1).eval.map fun k : Fin 2 =>
      (⟨.unit, .unit, (t.data.set 5 1).set 5 k.val⟩ : CoupledState PUnit PUnit (Data 6))
  refine ⟨μ, fun _ => 3, fun t ht => ⟨by
      simpa [μ, PMF.map_comp, Function.comp_def] using
        sixReg_randCode_rb isExact hw₁ (hsupp t ht).2.1.2,
    fun q hq => by
      obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hq
      exact ⟨k.val, Nat.lt_succ_iff.mp k.isLt, rfl,
        ⟨((hsupp t ht).2.1.1.set (fits_of_lt_four hw₁ (by decide))).set
          (fits_of_lt_four hw₁ (by omega)), (hsupp t ht).2.1.2⟩,
        fun i hi => by
          simp only [List.mem_singleton] at hi; subst hi
          simpa [Data.set] using fits_of_lt_four hw₂ (by omega)⟩⟩,
    unit_unif_seed_le ν fun t k => (t.data.set 5 1).set 5 k.val,
    fun _ => ⟨.unit, fun _ _ => rfl⟩, by simp⟩

private noncomputable abbrev mkAdjRand (isExact : Bool) (w₁ w₂ C a : ℕ) (hw₁ : 2 ≤ w₁)
    (hw₂ : 2 ≤ w₂)
    (hC : w₁ ≤ C * w₂) (hw₁_fit : Fits w₂ w₁) (hfit : Fits w₂ (1 + packedWords 2 w₁ w₂)) :=
  adjustRandStateTransition (C := C) (a := a) (base := 1) (w₂ := w₂)
    (sixRegRandCert isExact w₁ hw₁) [] [5] hw₂ hC hw₁_fit
    (show Fits w₁ (2 + 0) from fits_of_lt_four hw₁ (by decide)) hfit
    (fun j => j.elim0) ⟨fun j₁ => j₁.elim0, fun j => j.elim0, fun j => j.elim0⟩
    (fun _ h => by simp [sixRegRandSub, sixRegDetSub] at h) (fun _ h => nomatch h)
    (fun _ _ _ h => by simp [sixRegRandSub, sixRegDetSub] at h)
    (fun _ _ _ h => by simp [h 5 (by simp)])
    ⟨trivial, trivial⟩ ⟨⟨trivial, trivial⟩, trivial⟩
    (sixReg_rand_hsetup_rb isExact hw₁) (sixReg_rand_hstep_rb isExact hw₁ hw₂)

/-- Fixed-memory randomized `StateTransitionImpl` adjustment across both bases for growing
(`2 → 4`, `space = 1`) and shrinking (`5 → 3`, `C = 2`, `space = 4`). -/
example (isExact : Bool) :
    (mkAdjRand isExact 2 4 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)).space
      = 1 ∧
    (mkAdjRand isExact 5 3 2 1 (by decide) (by decide) (by decide) (by decide)
      (by decide)).toStandard.space = 4 :=
  ⟨by cases isExact <;> decide, by cases isExact <;> decide⟩

private noncomputable abbrev mkAdjRedRand (isExact : Bool) (w₁ w₂ C a : ℕ) (hw₁ : 2 ≤ w₁)
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hw₁_fit : Fits w₂ w₁) (hS_fit : Fits w₁ (2 + 0))
    (hfit_tot : Fits w₂ (1 + (packedWords (2 + 0) w₁ w₂ + (randBidirRegs 6 C a + 1)))) :=
  adjustAndReduceRandStateTransition (C := C) (a := a) (base := 1) (w₂ := w₂)
    (sixRegRandCert isExact w₁ hw₁) layout6to5 hw₂ hC hw₁_fit hS_fit hfit_tot
    (fun j => j.elim0) (fun j => j.elim0)
    ⟨fun j₁ => j₁.elim0, fun j => j.elim0, fun j => j.elim0⟩
    (fun _ h => by simp [sixRegRandSub, sixRegDetSub] at h) (fun _ h => nomatch h)
    (fun _ _ _ h => by simp [sixRegRandSub, sixRegDetSub] at h)
    (fun _ _ _ h => by simp [h (5, 0) (by simp [layout6to5])])
    ⟨trivial, trivial⟩ ⟨⟨trivial, trivial⟩, trivial⟩
    (sixReg_rand_hsetup_rb isExact hw₁) (sixReg_rand_hstep_rb isExact hw₁ hw₂)

/-- Combined growing (`w₁ = 8`, `w₂ = 10`, `C = 1`, `a = 0`) and shrinking (`w₁ = 14`, `w₂ = 9`,
`C = 2`, `a = 0`) randomized word-size adjustment and register reduction onto `layout6to5`. -/
example (isExact : Bool) :
    (mkAdjRedRand isExact 8 10 1 0 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).space =
        packedWords 2 8 10 + (randBidirRegs 6 1 0 + 1) ∧
    (mkAdjRedRand isExact 14 9 2 0 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).space =
        packedWords 2 14 9 + (randBidirRegs 6 2 0 + 1) :=
  ⟨rfl, rfl⟩

private abbrev tritSpec : StateTransitionSpec.{0, 0, 0} where
  State := PUnit
  Op := PUnit
  Result _ := ℕ
  valid _ _ := True
  step _ _ _ a := a ≤ 2

private def sevenRegRandSub : SubroutineCode (wordBasis true) 7 1 :=
  { sevenRegDetSub with code := .rand 5 5 }

private theorem sevenRegRand_setup_rb {x₁ : Data 7} (hb : x₁.regs sevenRegRandSub.baseReg = 1)
    (hpar : ∀ j : Fin 1, x₁.regs (sevenRegRandSub.initParams j) = 1) :
    HasExecRandBounded 5 2 sevenRegRandSub.initSetup x₁ (PMF.pure (x₁.write 1 1)) (1 : ℝ≥0∞) := by
  have hb' : x₁.regs 3 = 1 := hb
  have hp' : x₁.regs 6 = 1 := hpar 0
  exact ⟨pure (x₁.write 1 1, 1),
    .op (by simp [Op.BoundedAccess, hb']) (by simp [Op.eval, hb', hp']), by simp, by simp⟩

private theorem sevenRegRand_code_rb {x : Data 7} (h5 : x.regs 5 = 2) :
    HasExecRandBounded 5 2 sevenRegRandSub.code x
      ((ProbComp.unifFin 2).eval.map fun k : Fin 3 => x.set 5 k.val) (1 : ℝ≥0∞) := by
  have hr : ExecRandBounded (B := wordBasis true) 5 2 (.rand 5 5) x
      (ProbComp.unifFin (x.regs 5) >>= fun k => pure (x.set 5 k.val, 1)) :=
    .rand (by rw [h5]; decide)
  have hmap : ∀ k : ℕ, k = 2 →
      (Prod.fst <$> (ProbComp.unifFin k >>= fun i : Fin (k + 1) =>
        pure (x.set 5 i.val, (1 : ℕ)))).eval =
        (ProbComp.unifFin 2).eval.map fun i : Fin 3 => x.set 5 i.val := by
    rintro _ rfl
    simp [ProbComp.eval_map]
  have hexp : ∀ k : ℕ,
      (ProbComp.unifFin k >>= fun i : Fin (k + 1) => pure (x.set 5 i.val, (1 : ℕ))).expect
        (fun z => (z.2 : ℝ≥0∞)) ≤ 1 := fun k => by
    rw [ProbComp.expect_bind]
    simp [ProbComp.expect_pure]
  exact ⟨_, hr, hmap _ h5, hexp _⟩

private noncomputable abbrev sevenRegRandCert :
    Randomized.StateTransitionImpl sevenRegRandSub tritSpec 5 1 (fun _ => 1) .unit where
  Seed := PUnit
  seedLaw := PMF.pure .unit
  space := 1
  spanTime := 6
  setupTime := 1
  initPotential := 0
  charge _ _ := 1
  rep _ _ x := x.Bounded 5 ∧ x.mem 1 = 1
  potential _ _ := 0
  encode _ _ := 2
  argMatch _ regs := regs 5 = 2
  decode _ regs := some (regs 5)
  bounded hr := hr.1
  arguments_fit _ _ _ _ := show Fits 5 2 by decide
  encode_matches _ _ := rfl
  rep_supported _ hmem hb' hr :=
    ⟨hb', (hmem 1 (by simp [Block.mem_footprint, Block.Owns])).trans hr.2⟩
  potential_supported _ _ _ := rfl
  clear_nodup := by dsimp [sevenRegRandSub, sevenRegDetSub]; decide
  params_not_clear _ := by dsimp [sevenRegRandSub, sevenRegDetSub]; decide
  incCur_eval h1 hsum := sevenRegDetCert.incCur_eval h1 hsum
  span_exec _ hfr _ :=
    let ⟨he, hm, h3, h4, h6⟩ := sevenRegSpan_exec hfr; ⟨_, he, hm, h3, h4, fun _ => h6⟩
  setup_exec {x₁} hx hb hfr hpar _ := by
    refine ⟨PMF.pure (.unit, x₁.write 1 1), ?_, fun _ => by simp, fun p hp => by
      rw [PMF.mem_support_pure_iff] at hp; subst hp
      exact ⟨hfr, ⟨hx.write (hpar 0 ▸ hx.1 6), by simp [Data.write]⟩, le_rfl, fun a ha => by
        simp only [Block.mem_footprint, Block.Owns] at ha
        exact Function.update_of_ne (by omega) ..⟩⟩
    obtain ⟨m, hm, hev, hexp⟩ := sevenRegRand_setup_rb hb hpar
    simpa [hev] using (ExecCodeDistBounded.of_execRandBounded hm).toExecCodeDist.mono hexp
  step_exec _ ν _ _ hsupp := by
    let μ (t : CoupledState PUnit PUnit (Data 7)) :=
      (ProbComp.unifFin 2).eval.map fun k : Fin 3 =>
        (⟨.unit, .unit, t.data.set 5 k.val⟩ : CoupledState PUnit PUnit (Data 7))
    refine ⟨μ, fun _ => 1, fun t ht => ?_, fun θ => by
      cases θ
      simp [μ, PMF.map_bind, PMF.map_comp, Function.comp_def],
      fun _ => ⟨.unit, fun _ _ => rfl⟩, by simp⟩
    obtain ⟨m, hm, hev, hexp⟩ := sevenRegRand_code_rb (hsupp t ht).2.2
    exact ⟨by simpa [μ, PMF.map_comp, Function.comp_def, hev] using
        (ExecCodeDistBounded.of_execRandBounded hm).toExecCodeDist.mono hexp, fun q hq => by
      obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hq
      exact ⟨k.val, Nat.lt_succ_iff.mp k.isLt, rfl,
        ⟨(hsupp t ht).2.1.1.set (fits_of_lt_four (by decide) (by omega)), (hsupp t ht).2.1.2⟩,
        fun _ _ => rfl⟩⟩

/-- `adjustRandStateTransition` with non-dyadic `ProbComp.unifFin 2` (`Fin 3`) randomness, nonzero
`srcBase = 1`, nonempty `initParams` (`k_init = 1`), and nonempty `inRegs = [5]`. -/
example :
    (adjustRandStateTransition (C := 2) (a := 1) (base := 1) (w₂ := 3) sevenRegRandCert [5] [5]
      (by decide) (by decide) (by decide)
      (show Fits 5 (1 + 1) by decide) (show Fits 3 (1 + packedWords (1 + 1) 5 3) by decide)
      (fun _ => show Fits 5 1 by decide)
      ⟨fun _ _ _ => rfl, fun _ h => by dsimp [sevenRegRandSub, sevenRegDetSub] at h; omega,
        fun _ h => by dsimp [sevenRegRandSub, sevenRegDetSub] at h; omega⟩
      (fun i h => by fin_cases i <;> simp [sevenRegRandSub, sevenRegDetSub] at h ⊢)
      (fun i h => by simp only [List.mem_singleton] at h; subst h; rfl)
      (fun _ _ _ _ => show Fits 3 2 by decide)
      (fun _ _ _ h => by simp [h 5 (by simp)]) trivial trivial
      (fun {x₁} hx hb _ hpar _ => ⟨PMF.pure (.unit, x₁.write 1 1),
        by simpa using sevenRegRand_setup_rb hb hpar,
        fun _ => by simp, fun p hp => by
          rw [PMF.mem_support_pure_iff] at hp; subst hp
          exact ⟨⟨hx.write (hpar 0 ▸ hx.1 6), by simp [Data.write]⟩, le_rfl⟩⟩)
      (fun _ ν _ _ hsupp => by
        let μ (t : CoupledState PUnit PUnit (Data 7)) :=
          (ProbComp.unifFin 2).eval.map fun k : Fin 3 =>
            (⟨.unit, .unit, t.data.set 5 k.val⟩ : CoupledState PUnit PUnit (Data 7))
        refine ⟨μ, fun _ => 1, fun t ht => ⟨by
            simpa [μ, PMF.map_comp, Function.comp_def] using
              sevenRegRand_code_rb (hsupp t ht).2.2,
          fun q hq => by
            obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hq
            exact ⟨k.val, Nat.lt_succ_iff.mp k.isLt, rfl,
              ⟨(hsupp t ht).2.1.1.set (fits_of_lt_four (by decide) (by omega)),
                (hsupp t ht).2.1.2⟩,
              fun i hi => by
                simp only [List.mem_singleton] at hi; subst hi
                simpa [Data.set] using fits_of_lt_four (by decide) (by omega)⟩⟩,
          fun θ => by
            cases θ
            simp [μ, PMF.map_bind, PMF.map_comp, Function.comp_def],
          fun _ => ⟨.unit, fun _ _ => rfl⟩, by simp⟩)).space = packedWords 2 5 3 :=
  rfl

private noncomputable def uniformBits :
    (ops : List PUnit) → PMF (List (Sigma fun _ : PUnit => ℕ))
  | [] => PMF.pure []
  | _ :: os => (ProbComp.unifFin 1).eval.bind fun k : Fin 2 =>
      (uniformBits os).map fun rest => ⟨.unit, k.val⟩ :: rest

private abbrev coinOblivSpec : DataStructure.ObliviousSequenceSpec.{0, 0} where
  Op := PUnit
  Result _ := ℕ
  ValidOpSeq _ := True
  Contract ops tr := tr = uniformBits ops

private theorem uniformBits_append {α : Type*}
    (ν : PMF (SeqOutcome PUnit coinOblivSpec.Result α))
    (next : SeqOutcome PUnit coinOblivSpec.Result α → Fin 2 → α) (os : List PUnit) :
    ((ν.bind fun t => ((ProbComp.unifFin 1).eval.map fun k : Fin 2 =>
      (⟨.unit, next t k, k.val⟩ : StepOutcome PUnit ℕ α)).map (t.appendStep .unit)).map
      SeqOutcome.transcript).bind (fun pref => (uniformBits os).map (pref ++ ·)) =
      (ν.map SeqOutcome.transcript).bind fun pref =>
        (uniformBits (.unit :: os)).map (pref ++ ·) := by
  simp [uniformBits, SeqOutcome.appendStep, PMF.map_bind, PMF.bind_bind, PMF.map_comp,
    Function.comp_def, List.append_assoc]

private theorem sixReg_obliv_steps (isExact : Bool) {w₁ : ℕ} (hw₁ : 2 ≤ w₁)
    (decode : PUnit → (Fin 6 → ℕ) → Option ℕ)
    (hdec_ok : ∀ (x : Data 6) (k : Fin 2), decode .unit ((x.set 5 1).set 5 k.val).regs = some k.val)
    (ops : List PUnit) (ν : PMF (SeqOutcome PUnit coinOblivSpec.Result (Data 6)))
    (hinv : ∀ t ∈ ν.support, t.data.Bounded w₁ ∧ t.data.mem 1 = 1) :
    ∃ νf, ExecStepsRandBounded (sixRegRandSub isExact) coinOblivSpec PUnit w₁ 2 0 2
      (fun _ _ => 0) decode ops ν νf ((ops.map fun _ => 3).sum : ℝ≥0∞) ∧
      νf.map SeqOutcome.transcript =
        (ν.map SeqOutcome.transcript).bind fun pref => (uniformBits ops).map (pref ++ ·) := by
  induction ops generalizing ν with
  | nil => exact ⟨ν, .nil ν, by simp [uniformBits]⟩
  | cons o os ih =>
    cases o
    let next (t : SeqOutcome PUnit coinOblivSpec.Result (Data 6)) (k : Fin 2) :=
      (t.data.set 5 1).set 5 k.val
    let μ (t : SeqOutcome PUnit coinOblivSpec.Result (Data 6)) :=
      (ProbComp.unifFin 1).eval.map fun k : Fin 2 =>
        (⟨.unit, next t k, k.val⟩ : StepOutcome PUnit ℕ (Data 6))
    obtain ⟨νf, hrest, htr⟩ := ih (ν.bind fun t => (μ t).map (t.appendStep .unit)) fun q hq => by
      obtain ⟨t, ht, hqt⟩ := (PMF.mem_support_bind_iff ..).mp hq
      obtain ⟨s, hs, rfl⟩ := (PMF.mem_support_map_iff ..).mp hqt
      obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hs
      exact ⟨((hinv t ht).1.set (fits_of_lt_four hw₁ (by decide))).set
        (fits_of_lt_four hw₁ (by omega)), (hinv t ht).2⟩
    refine ⟨νf, ?_, htr.trans (uniformBits_append ν next os)⟩
    have hcons := Randomized.ExecStepsBy.cons (P := sixRegRandSub isExact) (S := coinOblivSpec)
      (Latent := PUnit) (w := w₁) (base := 0) (space := 2) (encode := fun _ _ => 0)
      (decode := decode) (T_step := fun _ => (3 : ℝ≥0∞)) (fun t ht => by
        have hp : (sixRegRandSub isExact).prepare (fun _ _ => 0) PUnit.unit t.data = t.data := by
          ext q
          · simp [SubroutineCode.prepare, sixRegRandSub, sixRegDetSub]
          · rfl
        refine ⟨(hinv t ht).1, fun _ h => by simp [sixRegRandSub, sixRegDetSub] at h,
          by rw [hp]; exact (hinv t ht).1, by
            rw [hp]
            simpa [μ, next, PMF.map_comp, Function.comp_def] using
              sixReg_randCode_rb isExact hw₁ (hinv t ht).2,
          fun q hq => by
            obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hq
            exact ⟨((hinv t ht).1.set (fits_of_lt_four hw₁ (by decide))).set
              (fits_of_lt_four hw₁ (by omega)), hdec_ok t.data k, fun _ _ => rfl⟩⟩) hrest
    simpa [ENNReal.tsum_mul_right, PMF.tsum_coe, Nat.cast_add] using hcons

/-- Uses an unguarded total decoder `fun _ regs => some (regs 5)` to witness that
`adjustObliviousSequence` needs no universal register-width hypothesis via `saturatingDecode`. -/
private noncomputable abbrev sixRegOblivCert (isExact : Bool) (w₁ : ℕ) (hw₁ : 2 ≤ w₁) :
    Randomized.ObliviousSequenceImpl.{0, 0, 0} (sixRegRandSub isExact) coinOblivSpec w₁ 0
      Fin.elim0 where
  Latent := PUnit
  space := 2
  spanTime := 5
  setupTime := 2
  initPotential := 0
  charge _ := 3
  initInv ν := ∀ t ∈ ν.support, t.data.Bounded w₁ ∧ t.data.mem 1 = 1
  encode _ _ := 0
  decode _ regs := some (regs 5)
  bounded hinv t ht := (hinv t ht).1
  clear_nodup := by dsimp [sixRegRandSub, sixRegDetSub]; decide
  params_not_clear j := j.elim0
  incCur_eval h1 hsum := (sixRegDetCert isExact w₁ hw₁).incCur_eval h1 hsum
  span_exec hx hfr hpar := (sixRegDetCert isExact w₁ hw₁).span_exec hx hfr hpar
  setup_exec {x₁} hx _ hfr _ _ := by
    obtain ⟨m, hm, hev, hexp⟩ := sixReg_setup_rb isExact hw₁ x₁
    refine ⟨PMF.pure ⟨.unit, (x₁.set 5 1).write 1 1⟩,
      by simpa [hev] using (ExecCodeDistBounded.of_execRandBounded hm).toExecCodeDist.mono hexp,
      fun t ht => by
        rw [PMF.mem_support_pure_iff] at ht
        subst ht
        exact ⟨(sixReg_setup_exec isExact hw₁ x₁).bounded hx, by simp [Data.write]⟩,
      fun t ht => by
        rw [PMF.mem_support_pure_iff] at ht
        subst ht
        exact ⟨(sixReg_setup_exec isExact hw₁ x₁).bounded hx, hfr, fun a ha => by
          simp only [Block.mem_footprint, Block.Owns] at ha
          exact Function.update_of_ne (by omega) ..⟩⟩
  steps_exec ops ν₀ _ hinv := by
    obtain ⟨νf, hs, htr⟩ := sixReg_obliv_steps isExact hw₁ (fun _ regs => some (regs 5))
      (fun _ _ => by simp [Data.set]) ops (ν₀.map SeqOutcome.ofLatentState) fun t ht => by
        obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).mp ht
        exact hinv u hu
    exact ⟨νf, _, hs.mono_step fun ⟨m, hm, hev, hexp⟩ =>
      hev ▸ (ExecCodeDistBounded.of_execRandBounded hm).toExecCodeDist.mono hexp,
      htr.trans (by
      simp only [PMF.bind_map, Function.comp_def, SeqOutcome.ofLatentState, List.nil_append,
        PMF.bind_const]
      exact PMF.map_id _), by simp⟩

private theorem sixReg_obliv_hsetup_rb (isExact : Bool) {w₁ : ℕ} (hw₁ : 2 ≤ w₁) :
    OblivSetupHyp (sixRegOblivCert isExact w₁ hw₁) :=
  fun {x₁} hx _ _ _ _ => ⟨PMF.pure ⟨.unit, (x₁.set 5 1).write 1 1⟩,
    by simpa using sixReg_setup_rb isExact hw₁ x₁, fun t ht => by
      rw [PMF.mem_support_pure_iff] at ht; subst ht
      exact ⟨(sixReg_setup_exec isExact hw₁ x₁).bounded hx, by simp [Data.write]⟩⟩

private theorem sixReg_obliv_hsteps_rb (isExact : Bool) {w₁ w₂ : ℕ} (hw₁ : 2 ≤ w₁) (hw₂ : 2 ≤ w₂) :
    OblivStepsHyp (sixRegOblivCert isExact w₁ hw₁) w₂ [5] := fun ops ν₀ _ hinv => by
  obtain ⟨νf, hs, htr⟩ := sixReg_obliv_steps isExact hw₁
    (saturatingDecode w₂ [5] (sixRegOblivCert isExact w₁ hw₁).decode)
    (fun _ k => by
      have hk := fits_of_lt_four hw₂ (show k.val < 4 by omega)
      simp [saturatingDecode, Data.set, Nat.min_eq_left (Nat.le_sub_one_of_lt hk)])
    ops (ν₀.map SeqOutcome.ofLatentState) fun t ht => by
      obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).mp ht
      exact hinv u hu
  exact ⟨νf, _, hs,
    htr.trans (by
      simp only [PMF.bind_map, Function.comp_def, SeqOutcome.ofLatentState, List.nil_append,
        PMF.bind_const]
      exact PMF.map_id _), by simp⟩

private noncomputable abbrev mkAdjObliv (isExact : Bool) (w₁ w₂ C a : ℕ) (hw₁ : 2 ≤ w₁)
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hw₁_fit : Fits w₂ w₁)
    (hfit : Fits w₂ (1 + packedWords 2 w₁ w₂)) :=
  adjustObliviousSequence (C := C) (a := a) (base := 1) (w₂ := w₂)
    (sixRegOblivCert isExact w₁ hw₁) [] [5] hw₂ hC hw₁_fit
    (show Fits w₁ (2 + 0) from fits_of_lt_four hw₁ (by decide)) hfit
    (fun j => j.elim0) ⟨fun j₁ => j₁.elim0, fun j => j.elim0, fun j => j.elim0⟩
    (fun _ h => by simp [sixRegRandSub, sixRegDetSub] at h) (fun _ h => nomatch h)
    (fun _ _ _ _ h => by simp [sixRegRandSub, sixRegDetSub] at h)
    ⟨trivial, trivial⟩ ⟨⟨trivial, trivial⟩, trivial⟩
    (sixReg_obliv_hsetup_rb isExact hw₁) (sixReg_obliv_hsteps_rb isExact hw₁ hw₂)

private noncomputable abbrev mkAdjRedObliv (isExact : Bool) (w₁ w₂ C a : ℕ) (hw₁ : 2 ≤ w₁)
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hw₁_fit : Fits w₂ w₁) (hS_fit : Fits w₁ (2 + 0))
    (hfit_tot : Fits w₂ (1 + (packedWords (2 + 0) w₁ w₂ + (randBidirRegs 6 C a + 1)))) :=
  adjustAndReduceObliviousSequence (C := C) (a := a) (base := 1) (w₂ := w₂)
    (sixRegOblivCert isExact w₁ hw₁) layout6to5 hw₂ hC hw₁_fit hS_fit hfit_tot
    (fun j => j.elim0) (fun j => j.elim0)
    ⟨fun j₁ => j₁.elim0, fun j => j.elim0, fun j => j.elim0⟩
    (fun _ h => by simp [sixRegRandSub, sixRegDetSub] at h) (fun _ h => nomatch h)
    (fun _ _ _ _ h => by simp [sixRegRandSub, sixRegDetSub] at h)
    ⟨trivial, trivial⟩ ⟨⟨trivial, trivial⟩, trivial⟩
    (sixReg_obliv_hsetup_rb isExact hw₁) (sixReg_obliv_hsteps_rb isExact hw₁ hw₂)

/-- Fixed-memory `ObliviousSequenceImpl` adjustment (growing `2 → 4`, shrinking `5 → 3`) and
combined growing (`8 → 10`) / shrinking (`14 → 9`) + register-count reduction onto `layout6to5`. -/
example (isExact : Bool) :
    (mkAdjObliv isExact 2 4 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)).space
      = 1 ∧
    let oblShrink := mkAdjObliv isExact 5 3 2 1 (by decide) (by decide) (by decide) (by decide)
      (by decide)
    oblShrink.space = 4 ∧
    Nonempty (Randomized.ObliviousSequenceImpl.{0, 0, 0}
      (adjustRandSubroutineCode isExact 2 1 5 3 0 2 (sixRegRandSub isExact) [] [5]).toStandard
      coinOblivSpec 3 1 Fin.elim0) ∧
    (mkAdjRedObliv isExact 8 10 1 0 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).space =
        packedWords 2 8 10 + (randBidirRegs 6 1 0 + 1) ∧
    (mkAdjRedObliv isExact 14 9 2 0 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).space =
        packedWords 2 14 9 + (randBidirRegs 6 2 0 + 1) :=
  ⟨by cases isExact <;> rfl, by cases isExact <;> rfl, ⟨(mkAdjObliv isExact 5 3 2 1 (by decide)
    (by decide) (by decide) (by decide) (by decide)).toStandard⟩, rfl, rfl⟩

/-! ## 4. Resizable Deterministic and Randomized Adaptive-Adversary Wrappers -/

private def twoRegRSub (isExact : Bool) : Resizable.SubroutineCode (wordBasis isExact) 2 0 where
  baseReg := 1
  initParams := ⟨Fin.elim0, fun j => j.elim0⟩
  input _ := false
  input_baseReg_false := rfl
  initCode := .seq (.grow 0) (.seq (.op (.const 0 1)) (.seq (.op (.const 1 0)) (.op (.store 1 0))))
  code := .seq (.grow 0) (.seq (.op (.load 0 1)) .shrink)

private theorem twoRegR_init_exec (isExact : Bool) {w₁ : ℕ} (hw₁ : 2 ≤ w₁) {x₀ : RData 2}
    (hfr₀ : x₀.frontier = 0) :
    let y : RData 2 := ⟨fun i => if i = 0 then 1 else 0, fun a => if a = 0 then 1 else 0, 1⟩
    RDemonicExec w₁ 1 (twoRegRSub isExact).initCode x₀ 4 (· = y) := by
  have h1f := fits_of_lt_four hw₁ (by decide : 1 < 4)
  rw [show (4 : ℕ) = 1 + 3 from rfl]
  refine RDemonicExec.seq
    (Q := fun x₁ => ∃ m₁, DemonicGrow w₁ x₀.frontier 1 x₀.mem m₁ ∧
      x₁ = ⟨Function.update x₀.regs 0 x₀.frontier, m₁, x₀.frontier + 1⟩)
    (RDemonicExec.grow (L_peak := 1) (by omega) (by rw [hfr₀]; exact h1f)
      fun m₁ hm₁ => ⟨m₁, hm₁, rfl⟩)
    fun x₁ ⟨m₁, hm₁, hx₁⟩ => ?_
  subst hx₁
  have e1 := RDemonicExec.const (B := wordBasis isExact) (w := w₁) (L_peak := 1)
    (x := (⟨Function.update x₀.regs 0 x₀.frontier, m₁, x₀.frontier + 1⟩ : RData 2))
    (d := 0) (v := 1) (by dsimp only; omega) h1f
  let x₂ := (⟨Function.update x₀.regs 0 x₀.frontier, m₁, x₀.frontier + 1⟩ : RData 2).set 0 1
  have e2 := RDemonicExec.const (B := wordBasis isExact) (L_peak := 1) (x := x₂)
    (d := 1) (v := 0) (by simp [x₂, hfr₀]) (fits_zero w₁)
  let x₃ := x₂.set 1 0
  have e3 : RDemonicExec (B := wordBasis isExact) w₁ 1 (.op (.store 1 0)) x₃ 1
      (· = ⟨x₃.regs, Function.update m₁ 0 1, 1⟩) :=
    RDemonicExec.op (by simp [x₃, x₂, hfr₀])
      (by simp [evalResizable, x₃, x₂, hfr₀, RData.set, RData.write]) rfl
  refine e1.seq_eq (e2.seq_eq (e3.mono le_rfl fun z hz => ?_))
  subst hz
  ext q
  · fin_cases q <;> rfl
  · by_cases h0 : q = 0
    · subst h0
      simp
    · simp [h0, hm₁.2.2 q (by omega)]
  · rfl

private theorem twoRegR_init_bdd {w₁ : ℕ} (hw₁ : 2 ≤ w₁) :
    RData.Bounded w₁
      (⟨fun i : Fin 2 => if i = 0 then 1 else 0, fun a => if a = 0 then 1 else 0, 1⟩ : RData 2) :=
  ⟨⟨fun i => by fin_cases i <;> exact fits_of_lt_four hw₁ (by decide),
    fun a => by
      change Fits w₁ (if a = 0 then 1 else 0)
      split_ifs <;> exact fits_of_lt_four hw₁ (by decide)⟩,
    fits_of_lt_four hw₁ (by decide),
    fun a ha => by
      change (if a = 0 then 1 else 0) = 0
      dsimp only [RData.toData] at ha
      simp [show a ≠ 0 by omega]⟩

private theorem twoRegR_set_bdd {w₁ v : ℕ} (hw₁ : 2 ≤ w₁) (hv : v < 4) {x : RData 2}
    (hx : x.Bounded w₁) (hfr : x.frontier = 1) :
    RData.Bounded w₁ (⟨(x.set 0 v).regs, x.mem, 1⟩ : RData 2) :=
  ⟨⟨fun i => by
      change Fits w₁ (Function.update x.regs 0 v i)
      fin_cases i
      · exact fits_of_lt_four hw₁ (by simpa using hv)
      · exact hx.regs_fits 1,
    hx.1.2⟩, fits_of_lt_four hw₁ (show 1 < 4 by decide),
    fun a (ha : 1 ≤ a) => hx.zero_above (show x.frontier ≤ a by omega)⟩

private theorem rdemonic_eval_seq {B : Basis} {r w L n : ℕ} {c₁ c₂ : RCode B r} {x : RData r}
    {P : RData r → Prop} (h : RDemonicExec w L (.seq c₁ c₂) x n P) :
    ∃ n₁ n₂ Q, RDemonicExec w L c₁ x n₁ Q ∧ ∀ y, Q y → RDemonicExec w L c₂ y n₂ P := by
  have aux : ∀ {c : RCode B r} {x : RData r} {n : ℕ} {P : RData r → Prop},
      RDemonicExec w L c x n P → c = .seq c₁ c₂ →
      ∃ n₁ n₂ Q, RDemonicExec w L c₁ x n₁ Q ∧ ∀ y, Q y → RDemonicExec w L c₂ y n₂ P := by
    intro c x n P h
    induction h with
    | seq h₁ h₂ =>
      intro hc
      cases hc
      exact ⟨_, _, _, h₁, h₂⟩
    | mono _ _ hPQ ih =>
      intro hc
      obtain ⟨n₁, n₂, Q, h₁, h₂⟩ := ih hc
      exact ⟨n₁, n₂, Q, h₁, fun y hy => (h₂ y hy).mono le_rfl hPQ⟩
    | _ => intro hc; cases hc
  exact aux h rfl

private theorem rdemonic_eval_grow {B : Basis} {r w L n : ℕ} {d : Fin r} {x : RData r} {m' : ℕ → ℕ}
    {P : RData r → Prop} (h : RDemonicExec (B := B) w L (.grow d) x n P)
    (hdm : DemonicGrow w x.frontier 1 x.mem m') :
    Fits w (x.frontier + 1) ∧ P ⟨Function.update x.regs d x.frontier, m', x.frontier + 1⟩ := by
  have aux : ∀ {c : RCode B r} {x : RData r} {n : ℕ} {P : RData r → Prop},
      RDemonicExec w L c x n P → c = .grow d → ∀ {m'}, DemonicGrow w x.frontier 1 x.mem m' →
      Fits w (x.frontier + 1) ∧ P ⟨Function.update x.regs d x.frontier, m', x.frontier + 1⟩ := by
    intro c x n P h
    induction h with
    | grow _ hfit hpost =>
      intro hc _ hdm
      cases hc
      exact ⟨hfit, hpost _ hdm⟩
    | mono _ _ hPQ ih =>
      intro hc _ hdm
      obtain ⟨hfit, hp⟩ := ih hc hdm
      exact ⟨hfit, hPQ _ hp⟩
    | _ => intro hc; cases hc
  exact aux h rfl hdm

private theorem rdemonic_eval_op {B : Basis} {r w L n : ℕ} {o : Op B r} {x y : RData r}
    {P : RData r → Prop} (h : RDemonicExec w L (.op o) x n P) (hev : evalResizable w o x = some y) :
    P y := by
  have aux : ∀ {c : RCode B r} {x : RData r} {n : ℕ} {P : RData r → Prop},
      RDemonicExec w L c x n P → c = .op o → ∀ {y}, evalResizable w o x = some y → P y := by
    intro c x n P h
    induction h with
    | op _ hev' hp =>
      intro hc _ hev
      cases hc
      exact (Option.some.inj (hev'.symm.trans hev)) ▸ hp
    | mono _ _ hPQ ih => intro hc _ hev; exact hPQ _ (ih hc hev)
    | _ => intro hc; cases hc
  exact aux h rfl hev

private theorem rdemonic_eval_shrink {B : Basis} {r w L n : ℕ} {x : RData r} {P : RData r → Prop}
    (h : RDemonicExec (B := B) w L .shrink x n P) :
    P ⟨x.regs, clear x.mem (x.frontier - 1) 1, x.frontier - 1⟩ := by
  have aux : ∀ {c : RCode B r} {x : RData r} {n : ℕ} {P : RData r → Prop},
      RDemonicExec w L c x n P → c = .shrink →
      P ⟨x.regs, clear x.mem (x.frontier - 1) 1, x.frontier - 1⟩ := by
    intro c x n P h
    induction h with
    | shrink _ _ hp =>
      intro hc
      cases hc
      exact hp
    | mono _ _ hPQ ih => intro hc; exact hPQ _ (ih hc)
    | _ => intro hc; cases hc
  exact aux h rfl

private theorem twoRegR_code_reg0 {isExact : Bool} {w₁ L n : ℕ} {x y : RData 2}
    (hfr : x.frontier = 1) (hb : x.regs 1 = 0) (hm0 : x.mem 0 = 1)
    (hx : x.Bounded w₁) (hex : RDemonicExec w₁ L (twoRegRSub isExact).code x n (· = y)) :
    y.regs 0 = 1 := by
  obtain ⟨_, _, _, hg, hr⟩ := rdemonic_eval_seq hex
  have hdm : DemonicGrow w₁ x.frontier 1 x.mem x.mem :=
    ⟨fun _ _ => rfl, fun a _ _ => hx.mem_fits a, fun a ha => hx.zero_above (by omega)⟩
  obtain ⟨_, h1⟩ := rdemonic_eval_grow hg hdm
  obtain ⟨_, _, _, hl, hs⟩ := rdemonic_eval_seq (hr _ h1)
  let x₁ : RData 2 := ⟨Function.update x.regs 0 x.frontier, x.mem, x.frontier + 1⟩
  have hev : evalResizable (B := wordBasis isExact) w₁ (.load 0 1) x₁ = some (x₁.set 0 1) := by
    simp [evalResizable, x₁, hfr, hb, hm0]
  have hpy := rdemonic_eval_shrink (hs _ (rdemonic_eval_op hl hev))
  subst hpy
  simp [x₁, RData.set]

private theorem twoRegR_code_exec (isExact : Bool) {w₁ : ℕ} (hw₁ : 2 ≤ w₁) {x : RData 2}
    (hfr : x.frontier = 1) (hb : x.regs 1 = 0) (hm0 : x.mem 0 = 1) (hz : ∀ a, 1 ≤ a → x.mem a = 0) :
    let y : RData 2 := ⟨(x.set 0 1).regs, x.mem, 1⟩
    RDemonicExec w₁ 2 (twoRegRSub isExact).code x 3 (· = y) := by
  have h2f := fits_of_lt_four hw₁ (by decide : 2 < 4)
  rw [show (3 : ℕ) = 1 + 2 from rfl]
  refine RDemonicExec.seq
    (Q := fun x₁ => ∃ m₁, DemonicGrow w₁ x.frontier 1 x.mem m₁ ∧
      x₁ = ⟨Function.update x.regs 0 x.frontier, m₁, x.frontier + 1⟩)
    (RDemonicExec.grow (L_peak := 2) (by omega) (by rw [hfr]; exact h2f)
      fun m₁ hm₁ => ⟨m₁, hm₁, rfl⟩)
    fun x₁ ⟨m₁, hm₁, hx₁⟩ => ?_
  subst hx₁
  have e1 : RDemonicExec (B := wordBasis isExact) w₁ 2 (.op (.load 0 1))
      ⟨Function.update x.regs 0 x.frontier, m₁, x.frontier + 1⟩ 1
      (· = (⟨Function.update x.regs 0 x.frontier, m₁, x.frontier + 1⟩ : RData 2).set 0 1) :=
    RDemonicExec.op (by dsimp only; omega)
      (by simp [evalResizable, hfr, hb, hm₁.1 0 (by omega), hm0, RData.set]) rfl
  let x₂ := (⟨Function.update x.regs 0 x.frontier, m₁, x.frontier + 1⟩ : RData 2).set 0 1
  have e2 : RDemonicExec (B := wordBasis isExact) w₁ 2 .shrink x₂ 1
      (· = ⟨x₂.regs, clear m₁ 1 1, 1⟩) :=
    RDemonicExec.shrink (by simp [x₂, hfr]) (by simp [x₂, hfr]) (by simp [x₂, hfr])
  refine e1.seq_eq (e2.mono le_rfl fun z hz' => ?_)
  subst hz'
  ext q
  · fin_cases q <;> simp [x₂, RData.set]
  · by_cases h0 : q = 0
    · subst h0
      simp [clear, hm₁.1 0 (by omega)]
    · by_cases h1 : q = 1
      · subst h1
        simp [clear, hz 1 le_rfl]
      · simp [clear, hm₁.2.2 q (by omega), hz q (by omega)]
  · rfl

private abbrev twoRegRCert (isExact : Bool) (w₁ : ℕ) (hw₁ : 2 ≤ w₁) :
    Resizable.StateTransitionImpl (twoRegRSub isExact) oneSpec w₁ 0 Fin.elim0 .unit where
  spaceBound _ := 1
  peakSpaceBound _ _ := 2
  initTime := 4
  charge _ _ := 3
  rep _ x := x.Bounded w₁ ∧ x.frontier = 1 ∧ x.regs 1 = 0 ∧ x.mem 0 = 1
  encode _ _ := 0
  argMatch _ _ := True
  decode _ regs := some (regs 0)
  bounded hr := hr.1
  frontier_le hr := ⟨Nat.zero_le _, by omega, hr.2.2.1⟩
  rep_supported hreg hfr hmem hb' hr :=
    ⟨hb', hfr.trans hr.2.1, (hreg 1 rfl).trans hr.2.2.1,
      (hmem 0 (Nat.zero_le _) (by omega)).trans hr.2.2.2⟩
  potential_supported _ _ _ _ := rfl
  arguments_fit _ _ _ h := by simp [twoRegRSub] at h
  encode_matches _ _ := trivial
  init_exec _ hfr₀ _ _ :=
    ⟨_, twoRegR_init_exec isExact hw₁ hfr₀, ⟨twoRegR_init_bdd hw₁, rfl, rfl, rfl⟩,
      le_rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  step_exec _ hr _ _ _ :=
    ⟨_, .unit, 1, 3, twoRegR_code_exec isExact hw₁ hr.2.1 hr.2.2.1 hr.2.2.2
      (fun _ ha => hr.1.zero_above (by omega)), rfl, rfl,
      ⟨twoRegR_set_bdd hw₁ (by decide) hr.1 hr.2.1, rfl, hr.2.2.1, hr.2.2.2⟩,
      fun _ h => absurd h (Nat.not_lt_zero _), le_rfl⟩

/-- Resizable deterministic `adjustRStateTransition` across both bases for growing (`2 → 4`,
resting `1`, peak `1`) and shrinking (`5 → 3`, `C = 2`, resting `2`, peak `4`), plus
`.toStandard`. -/
example (isExact : Bool) :
    let grow := Resizable.WordSize.adjustRStateTransition (C := 1) (base := 1) (w₂ := 4)
      (twoRegRCert isExact 2 (by decide)) [] [0]
      (by simp [twoRegRSub, RCode.IsRandFree]) (by simp [twoRegRSub, RCode.IsRandFree])
      (by decide) (by decide) (by decide)
      (fun j => j.elim0) (show Fits 2 1 by decide) (fun _ _ => show Fits 2 2 by decide)
      (fun _ h => by simp [twoRegRSub] at h) (fun _ h => nomatch h)
      (fun _ _ _ h => by simp [twoRegRSub] at h)
      (fun _ _ _ h => by simp [h 0 (by simp)])
      (fun {_ _} _ {_ _} hr _ _ hex i hi => by
        simp only [List.mem_singleton] at hi
        subst hi
        rw [twoRegR_code_reg0 hr.2.1 hr.2.2.1 hr.2.2.2 hr.1 hex]
        exact show Fits 4 1 by decide)
    let shrink := (Resizable.WordSize.adjustRStateTransition (C := 2) (base := 1) (w₂ := 3)
      (twoRegRCert isExact 5 (by decide)) [] [0]
      (by simp [twoRegRSub, RCode.IsRandFree]) (by simp [twoRegRSub, RCode.IsRandFree])
      (by decide) (by decide) (by decide)
      (fun j => j.elim0) (show Fits 5 1 by decide) (fun _ _ => show Fits 5 2 by decide)
      (fun _ h => by simp [twoRegRSub] at h) (fun _ h => nomatch h)
      (fun _ _ _ h => by simp [twoRegRSub] at h)
      (fun _ _ _ h => by simp [h 0 (by simp)])
      (fun {_ _} _ {_ _} hr _ _ hex i hi => by
        simp only [List.mem_singleton] at hi
        subst hi
        rw [twoRegR_code_reg0 hr.2.1 hr.2.2.1 hr.2.2.2 hr.1 hex]
        exact show Fits 3 1 by decide)).toStandard
    grow.spaceBound .unit = 1 ∧ grow.peakSpaceBound .unit .unit = 1 ∧
      shrink.spaceBound .unit = 2 ∧ shrink.peakSpaceBound .unit .unit = 4 :=
  ⟨by cases isExact <;> decide, by cases isExact <;> decide,
    by cases isExact <;> decide, by cases isExact <;> decide⟩

/-- Combined resizable deterministic word-size adjustment and register-count reduction via
`adjustAndReduceRStateTransitionBaseZero` across both bases in growing (`2 → 4`, `C = 1`) and
shrinking (`5 → 3`, `C = 2`) regimes, reducing to `resPhysRegs 0 0 1 = 3` physical registers. -/
example (isExact : Bool) :
    let grow := Resizable.WordSize.adjustAndReduceRStateTransitionBaseZero (C := 1) (w₂ := 4)
      (twoRegRCert isExact 2 (by decide)) [] [0] List.nodup_nil
      (by simp [twoRegRSub, RCode.IsRandFree]) (by simp [twoRegRSub, RCode.IsRandFree])
      (by decide) (by decide) (by decide)
      (fun j => j.elim0) (show Fits 2 1 by decide) (fun _ _ => show Fits 2 2 by decide)
      (fun _ h => by simp [twoRegRSub] at h) (fun _ h => nomatch h)
      (fun _ _ _ h => by simp [twoRegRSub] at h)
      (fun _ _ _ h => by simp [h 0 (by simp)])
      (fun {_ _} _ {_ _} hr _ _ hex i hi => by
        simp only [List.mem_singleton] at hi; subst hi
        rw [twoRegR_code_reg0 hr.2.1 hr.2.2.1 hr.2.2.2 hr.1 hex]
        exact show Fits 4 1 by decide)
    let shrink := (Resizable.WordSize.adjustAndReduceRStateTransitionBaseZero (C := 2) (w₂ := 3)
      (twoRegRCert isExact 5 (by decide)) [] [0] List.nodup_nil
      (by simp [twoRegRSub, RCode.IsRandFree]) (by simp [twoRegRSub, RCode.IsRandFree])
      (by decide) (by decide) (by decide)
      (fun j => j.elim0) (show Fits 5 1 by decide) (fun _ _ => show Fits 5 2 by decide)
      (fun _ h => by simp [twoRegRSub] at h) (fun _ h => nomatch h)
      (fun _ _ _ h => by simp [twoRegRSub] at h)
      (fun _ _ _ h => by simp [h 0 (by simp)])
      (fun {_ _} _ {_ _} hr _ _ hex i hi => by
        simp only [List.mem_singleton] at hi; subst hi
        rw [twoRegR_code_reg0 hr.2.1 hr.2.2.1 hr.2.2.2 hr.1 hex]
        exact show Fits 3 1 by decide)).toStandard
    Resizable.RegisterReduce.resPhysRegs 0 0 1 = 3 ∧
      grow.spaceBound .unit = packedWords 1 2 4 + (rBidirRegs 2 1 + 1) ∧
      grow.peakSpaceBound .unit .unit = packedWords 2 2 4 + (rBidirRegs 2 1 + 1) ∧
      shrink.spaceBound .unit = packedWords 1 5 3 + (rBidirRegs 2 2 + 1) ∧
      shrink.peakSpaceBound .unit .unit = packedWords 2 5 3 + (rBidirRegs 2 2 + 1) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private def twoRegRRandSub (isExact : Bool) : Resizable.SubroutineCode (wordBasis isExact) 2 0 :=
  { twoRegRSub isExact with code := .seq (twoRegRSub isExact).code (.rand 0 0) }

private theorem twoRegRRand_code_dist (isExact : Bool) {w₁ : ℕ} (hw₁ : 2 ≤ w₁) {x : RData 2}
    (hfr : x.frontier = 1) (hb : x.regs 1 = 0) (hm0 : x.mem 0 = 1) (hz : ∀ a, 1 ≤ a → x.mem a = 0) :
    let mid : RData 2 := ⟨(x.set 0 1).regs, x.mem, 1⟩
    ExecRCodeDist w₁ (twoRegRRandSub isExact).code x
      ((ProbComp.unifFin 1).eval.map fun k => mid.set 0 k.val) (4 : ℝ≥0∞) 2 := by
  let mid : RData 2 := ⟨(x.set 0 1).regs, x.mem, 1⟩
  have hd := ExecRCodeDist.of_demonicExec (twoRegR_code_exec isExact hw₁ hfr hb hm0 hz)
  have h1f := fits_of_lt_four hw₁ (by decide : 1 < 4)
  have hr : ExecRCodeDist (B := wordBasis isExact) w₁ (.rand 0 0) mid
      ((ProbComp.unifFin 1).eval.map fun k => mid.set 0 k.val) 1 2 :=
    .rand (by dsimp only [mid]; omega) (by simpa [mid, RData.set] using h1f)
  have hseq := hd.seq (c₂ := .rand 0 0)
    (μ₂ := fun _ => (ProbComp.unifFin 1).eval.map fun k => mid.set 0 k.val)
    (T₂ := fun _ => (1 : ℝ≥0∞)) fun y hy => by
      rw [PMF.mem_support_pure_iff] at hy
      subst hy
      exact hr
  simpa [twoRegRRandSub, mid, RData.set, ENNReal.tsum_mul_right, PMF.tsum_coe,
    show (3 : ℝ≥0∞) + 1 = 4 by norm_num] using hseq

private noncomputable abbrev twoRegRRandCert (isExact : Bool) (w₁ : ℕ) (hw₁ : 2 ≤ w₁) :
    Resizable.Randomized.StateTransitionImpl (twoRegRRandSub isExact) coinSpec w₁ 0
      Fin.elim0 .unit where
  Seed := PUnit
  seedLaw _ := PMF.pure .unit
  spaceBound _ := 1
  peakSpaceBound _ _ := 2
  initTime := 4
  charge _ _ := 4
  rep _ _ x := x.Bounded w₁ ∧ x.frontier = 1 ∧ x.regs 1 = 0 ∧ x.mem 0 = 1
  encode _ _ := 0
  argMatch _ _ := True
  decode _ regs := some (regs 0)
  bounded hr := hr.1
  frontier_le hr := ⟨Nat.zero_le _, by omega, hr.2.2.1⟩
  rep_supported hreg hfr hmem hb' hr :=
    ⟨hb', hfr.trans hr.2.1, (hreg 1 rfl).trans hr.2.2.1,
      (hmem 0 (Nat.zero_le _) (by omega)).trans hr.2.2.2⟩
  potential_supported _ _ _ _ := rfl
  arguments_fit _ _ _ h := by simp [twoRegRRandSub, twoRegRSub] at h
  encode_matches _ _ := trivial
  init_exec _ hfr₀ _ _ := by
    refine ⟨PMF.pure (.unit, _),
      by simpa using
        (ExecRCodeDist.of_demonicExec (twoRegR_init_exec isExact hw₁ hfr₀) :
          ExecRCodeDist w₁ (twoRegRRandSub isExact).initCode _ _ _ _),
      fun _ => by simp, fun p hp => ?_⟩
    rw [PMF.mem_support_pure_iff] at hp
    subst hp
    exact ⟨⟨twoRegR_init_bdd hw₁, rfl, rfl, rfl⟩,
      le_rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  step_exec _ ν _ _ hsupp := by
    let g (t : CoupledState PUnit PUnit (RData 2)) (k : Fin 2) : RData 2 :=
      ⟨(t.data.set 0 k.val).regs, t.data.mem, 1⟩
    let μ (t : CoupledState PUnit PUnit (RData 2)) :=
      (ProbComp.unifFin 1).eval.map fun k : Fin 2 =>
        (⟨.unit, .unit, g t k⟩ : CoupledState PUnit PUnit (RData 2))
    refine ⟨μ, fun _ => 4, fun t ht => ?_, fun _ _ => unit_unif_seed_le ν g,
      fun _ => ⟨.unit, fun _ _ => rfl⟩, by simp⟩
    obtain ⟨_, hr, _⟩ := hsupp t ht
    have hd := twoRegRRand_code_dist isExact hw₁ hr.2.1 hr.2.2.1 hr.2.2.2
      fun _ ha => hr.1.zero_above (by omega)
    refine ⟨by simpa [μ, g, PMF.map_comp, Function.comp_def, RData.set] using hd, fun q hq => ?_⟩
    obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hq
    exact ⟨k.val, Nat.lt_succ_iff.mp k.isLt, rfl,
      ⟨twoRegR_set_bdd hw₁ (by omega) hr.1 hr.2.1, rfl, hr.2.2.1, hr.2.2.2⟩,
      fun _ h => absurd h (Nat.not_lt_zero _)⟩

/-- Adaptive-adversary flat-`RProgram` sequence lifting for randomized resizable
`StateTransitionImpl` in both growing (`2 → 4`, `C = 1`) and shrinking (`5 → 3`, `C = 2`) regimes
across both bases. -/
example (isExact : Bool) (outG : Fin (rRandBidirRegs 2 1 1))
    (advIG : RAdv (rRandBidirRegs 2 1 1))
    (advOG : ℕ → RData (rRandBidirRegs 2 1 1) → RAdv (rRandBidirRegs 2 1 1))
    (outS : Fin (rRandBidirRegs 2 2 1))
    (advIS : RAdv (rRandBidirRegs 2 2 1))
    (advOS : ℕ → RData (rRandBidirRegs 2 2 1) → RAdv (rRandBidirRegs 2 2 1)) :
    let initG : RData (rRandBidirRegs 2 1 1) :=
      Resizable.WordSize.rInitMultiData 1 1 1 2 4 (fun _ : Fin 2 => 0) (fun _ => 0)
    let initS : RData (rRandBidirRegs 2 2 1) :=
      Resizable.WordSize.rInitMultiData 2 1 1 5 3 (fun _ : Fin 2 => 0) (fun _ => 0)
    (∃ (ν₀ : PMF (PUnit.{1} × RData (rRandBidirRegs 2 1 1))) (νf : _) (T : _) (C : _),
      Resizable.WordSize.FiberStateSteps 1 4 (twoRegRRandCert isExact 2 (by decide))
        ((compileRCodeRand isExact 1 1 (twoRegRRandSub isExact).code).program outG) advOG 0 [.unit]
        (ν₀.map fun p => ⟨p.1, .unit, p.2⟩) νf T C ∧
      (∀ p ∈ ν₀.support, RData.Bounded 4 p.2) ∧ initG.frontier = 1) ∧
    (∃ (ν₀ : PMF (PUnit.{1} × RData (rRandBidirRegs 2 2 1))) (νf : _) (T : _) (C : _),
      Resizable.WordSize.FiberStateSteps 1 3 (twoRegRRandCert isExact 5 (by decide))
        ((compileRCodeRand isExact 2 1 (twoRegRRandSub isExact).code).program outS) advOS 0 [.unit]
        (ν₀.map fun p => ⟨p.1, .unit, p.2⟩) νf T C ∧
      (∀ p ∈ ν₀.support, RData.Bounded 3 p.2) ∧ initS.frontier = 1) := by
  have hrelG := Resizable.WordSize.rInitMultiData_rel (r := 2) (C := 1) (a := 1) (base := 1)
    (w₁ := 2) (w₂ := 4) (srcRegs := fun _ => 0) (bgMem := fun _ => 0)
    (by decide) (by decide) (by decide) (by decide) (fun _ => by decide) (fun _ _ => by decide)
  have hrelS := Resizable.WordSize.rInitMultiData_rel (r := 2) (C := 2) (a := 1) (base := 1)
    (w₁ := 5) (w₂ := 3) (srcRegs := fun _ => 0) (bgMem := fun _ => 0)
    (by decide) (by decide) (by decide) (by decide) (fun _ => by decide) (fun _ _ => by decide)
  obtain ⟨ν₀G, νfG, TG, CG, hfG, hsG, hsuppG, hstG, _⟩ :=
    Resizable.WordSize.adjustRRandStateTransition_seq_program (twoRegRRandCert isExact 2
      (by decide)) outG advIG advOG [.unit] (by decide) (by decide) hrelG.1 hrelG.2.1 rfl
      (fun j => j.elim0) (show Fits 2 (0 + 1) by decide)
      (show Fits 4 (1 + packedWords 1 2 4) by decide) ⟨trivial, fun _ _ _ => trivial⟩
      ⟨show Fits 2 (0 + 2) by decide, fun _ _ _ => trivial⟩
      ⟨show Fits 4 (1 + packedWords 2 2 4) by decide, fun _ _ _ => trivial⟩
  obtain ⟨ν₀S, νfS, TS, CS, hfS, hsS, hsuppS, hstS, _⟩ :=
    Resizable.WordSize.adjustRRandStateTransition_seq_program (twoRegRRandCert isExact 5
      (by decide)) outS advIS advOS [.unit] (by decide) (by decide) hrelS.1 hrelS.2.1 rfl
      (fun j => j.elim0) (show Fits 5 (0 + 1) by decide)
      (show Fits 3 (1 + packedWords 1 5 3) by decide) ⟨trivial, fun _ _ _ => trivial⟩
      ⟨show Fits 5 (0 + 2) by decide, fun _ _ _ => trivial⟩
      ⟨show Fits 3 (1 + packedWords 2 5 3) by decide, fun _ _ _ => trivial⟩
  have hspG := (Resizable.WordSize.haltedDataPMF_spec hrelG.1 hfG advIG).1
  have hspS := (Resizable.WordSize.haltedDataPMF_spec hrelS.1 hfS advIS).1
  exact ⟨⟨ν₀G, νfG, TG, CG, hstG, fun p hp => (hsuppG p hp).1, by rw [← hsG] at hspG; rfl⟩,
    ⟨ν₀S, νfS, TS, CS, hstS, fun p hp => (hsuppS p hp).1, by rw [← hsS] at hspS; rfl⟩⟩

private noncomputable abbrev twoRegROblivCert (isExact : Bool) (w₁ : ℕ) (hw₁ : 2 ≤ w₁) :
    Resizable.Randomized.ObliviousSequenceImpl.{0, 0, 0} (twoRegRRandSub isExact) coinOblivSpec
      w₁ 0 Fin.elim0 where
  Latent := PUnit
  spaceBound _ := 1
  peakSpaceBound _ _ := 2
  initTime := 4
  charge _ := 4
  initInv ν := ∀ t ∈ ν.support, t.data.Bounded w₁ ∧ t.data.frontier = 1 ∧ t.data.regs 1 = 0 ∧
    t.data.mem 0 = 1
  encode _ _ := 0
  decode _ regs := some (regs 0)
  bounded hinv t ht := (hinv t ht).1
  frontier_le hinv t ht := ⟨Nat.zero_le _, by rw [(hinv t ht).2.1], (hinv t ht).2.2.1⟩
  init_exec _ hfr₀ _ _ := by
    refine ⟨PMF.pure ⟨.unit, _⟩,
      by simpa using
        (ExecRCodeDist.of_demonicExec (twoRegR_init_exec isExact hw₁ hfr₀) :
          ExecRCodeDist w₁ (twoRegRRandSub isExact).initCode _ _ _ _),
      fun t ht => by
        rw [PMF.mem_support_pure_iff] at ht
        subst ht
        exact ⟨twoRegR_init_bdd hw₁, rfl, rfl, rfl⟩,
      fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  steps_exec ops ν₀ _ _ hinv := by
    have haux : ∀ (pref rem : List PUnit)
        (ν : PMF (SeqOutcome PUnit coinOblivSpec.Result (RData 2))),
        (∀ t ∈ ν.support, t.data.Bounded w₁ ∧ t.data.frontier = 1 ∧ t.data.regs 1 = 0 ∧
          t.data.mem 0 = 1) →
        ∃ νf, Resizable.Randomized.ExecSteps (twoRegRRandSub isExact) coinOblivSpec PUnit w₁ 0
          (fun _ => 1) (fun _ _ => 2) (fun _ _ => 0) (fun _ regs => some (regs 0))
          pref rem ν νf ((rem.map fun _ => 4).sum : ℝ≥0∞) ∧
          νf.map SeqOutcome.transcript =
            (ν.map SeqOutcome.transcript).bind fun pf => (uniformBits rem).map (pf ++ ·) := by
      intro pref rem
      induction rem generalizing pref with
      | nil => intro ν _; exact ⟨ν, .nil .., by simp [uniformBits]⟩
      | cons o os ih =>
        cases o
        intro ν hn
        let next (t : SeqOutcome PUnit coinOblivSpec.Result (RData 2)) (k : Fin 2) : RData 2 :=
          ⟨(t.data.set 0 k.val).regs, t.data.mem, 1⟩
        let μ (t : SeqOutcome PUnit coinOblivSpec.Result (RData 2)) :=
          (ProbComp.unifFin 1).eval.map fun k : Fin 2 =>
            (⟨.unit, next t k, k.val⟩ : StepOutcome PUnit ℕ (RData 2))
        obtain ⟨νf, hr, htr⟩ := ih (pref ++ [.unit])
          (ν.bind fun t => (μ t).map (t.appendStep .unit)) fun q hq => by
          obtain ⟨t, ht, hqt⟩ := (PMF.mem_support_bind_iff ..).mp hq
          obtain ⟨s, hs, rfl⟩ := (PMF.mem_support_map_iff ..).mp hqt
          obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hs
          exact ⟨twoRegR_set_bdd hw₁ (by omega) (hn t ht).1 (hn t ht).2.1,
            rfl, (hn t ht).2.2.1, (hn t ht).2.2.2⟩
        refine ⟨νf, by
          have hc := Resizable.Randomized.ExecSteps.cons (T_step := fun _ => (4 : ℝ≥0∞))
            (fun t ht => by
              have hp : (twoRegRRandSub isExact).prepare (fun _ _ => 0) PUnit.unit t.data =
                  t.data := by
                ext q
                · simp [Resizable.SubroutineCode.prepare, Resizable.SubroutineCode.prepareRegs,
                    twoRegRRandSub, twoRegRSub]
                · rfl
                · rfl
              refine ⟨(hn t ht).1, fun _ h => by simp [twoRegRRandSub, twoRegRSub] at h,
                by rw [hp]; exact (hn t ht).1, by
                  rw [hp]
                  simpa [μ, next, PMF.map_comp, Function.comp_def, RData.set] using
                    twoRegRRand_code_dist isExact hw₁ (hn t ht).2.1 (hn t ht).2.2.1 (hn t ht).2.2.2
                      fun _ (ha : 1 ≤ _) =>
                        (hn t ht).1.zero_above (by rw [(hn t ht).2.1]; exact ha),
              fun s hs => by
                obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hs
                exact ⟨twoRegR_set_bdd hw₁ (by omega) (hn t ht).1 (hn t ht).2.1,
                  ⟨Nat.zero_le _, le_rfl, (hn t ht).2.2.1⟩, by simp [next, RData.set],
                  fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩) hr
          simpa [ENNReal.tsum_mul_right, PMF.tsum_coe, Nat.cast_add] using hc,
          htr.trans (uniformBits_append ν next os)⟩
    obtain ⟨νf, hs, htr⟩ := haux [] ops (ν₀.map SeqOutcome.ofLatentState) fun t ht => by
      obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).mp ht
      exact hinv u hu
    exact ⟨νf, _, hs,
      htr.trans (by
      simp only [PMF.bind_map, Function.comp_def, SeqOutcome.ofLatentState, List.nil_append,
        PMF.bind_const]
      exact PMF.map_id _), by simp⟩

/-- Adaptive-adversary flat-`RProgram` lifting for `Resizable.Randomized.ObliviousSequenceImpl` in
both growing (`2 → 4`, `C = 1`, `a = 1`) and shrinking (`5 → 3`, `C = 2`, `a = 1`) regimes,
preserving the nontrivial uniform-coin transcript `coinOblivSpec.Contract [.unit]`, post-init
frontier bounds, `haltedDataPMF_spec`, and the direct operation-sequence cost bound. -/
private theorem check_rObliv_seq (isExact : Bool) (w₁ w₂ C : ℕ) (hw₁ : 2 ≤ w₁) (hw₂ : 2 ≤ w₂)
    (hC : w₁ ≤ C * w₂) (hw₁_fit : Fits w₂ w₁) (hbase : Fits w₂ 1)
    (hfit₀ : Fits w₂ (1 + packedWords 1 w₁ w₂)) (hpeak : Fits w₂ (1 + packedWords 2 w₁ w₂))
    (out : Fin (rRandBidirRegs 2 C 1)) (advInit : RAdv (rRandBidirRegs 2 C 1))
    (advOp : ℕ → RData (rRandBidirRegs 2 C 1) → RAdv (rRandBidirRegs 2 C 1)) :
    ∃ (ν₀ : PMF (LatentState PUnit.{1} (RData (rRandBidirRegs 2 C 1))))
      (νf : PMF (SeqOutcome PUnit.{1} coinOblivSpec.Result (RData (rRandBidirRegs 2 C 1))))
      (T : ℝ≥0∞),
      νf.map SeqOutcome.transcript = uniformBits [.unit] ∧
      (∀ t ∈ ν₀.support, RData.Bounded w₂ t.data ∧
        1 ≤ t.data.frontier ∧ t.data.frontier ≤ 1 + packedWords 1 w₁ w₂) ∧
      T ≤ (Resizable.WordSize.rRandStepFactor C 1 w₁ w₂
          (rMaxConstBits (twoRegRRandSub isExact).code) : ℝ≥0∞) * 4 +
        (Resizable.WordSize.rRandBodyOverhead 2 C 1 w₁ w₂ : ℝ≥0∞) := by
  have hrel := Resizable.WordSize.rInitMultiData_rel (r := 2) (C := C) (a := 1) (base := 1)
    (w₁ := w₁) (w₂ := w₂) (srcRegs := fun _ => 0) (bgMem := fun _ => 0)
    hw₂ hC hw₁_fit hbase (fun _ => fits_zero w₁) (fun _ _ => fits_zero w₂)
  obtain ⟨ν₀, νf, T, hf, hs, hsupp, _, _, hcon, hcost⟩ :=
    Resizable.WordSize.adjustRObliviousSequence_seq_program (twoRegROblivCert isExact w₁ hw₁)
      out advInit advOp [.unit] hw₂ hC hrel.1 hrel.2.1 rfl (fun j => j.elim0)
      (fits_of_lt_four hw₁ (show 1 < 4 by decide)) hfit₀ trivial
      ⟨fits_of_lt_four hw₁ (show 2 < 4 by decide), trivial⟩ ⟨hpeak, trivial⟩
  have _ := (Resizable.WordSize.haltedDataPMF_spec hrel.1 hf advInit).2
  have _ := hs
  exact ⟨ν₀, νf, T, hcon, fun t ht => ⟨(hsupp t ht).1, (hsupp t ht).2.1, (hsupp t ht).2.2.1⟩,
    by simpa [Resizable.Randomized.ObliviousSequenceImpl.totalCharge] using hcost⟩

example (isExact : Bool) (outG : Fin (rRandBidirRegs 2 1 1))
    (advIG : RAdv (rRandBidirRegs 2 1 1))
    (advOG : ℕ → RData (rRandBidirRegs 2 1 1) → RAdv (rRandBidirRegs 2 1 1))
    (outS : Fin (rRandBidirRegs 2 2 1))
    (advIS : RAdv (rRandBidirRegs 2 2 1))
    (advOS : ℕ → RData (rRandBidirRegs 2 2 1) → RAdv (rRandBidirRegs 2 2 1)) :=
  And.intro
    (check_rObliv_seq isExact 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) outG advIG advOG)
    (check_rObliv_seq isExact 5 3 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) outS advIS advOS)

/-- Plain-import `[.halt 0]` stub rejection checks for `FiberExecRProgramDist`, `FiberStateSteps`,
and `FiberOblivSteps`. -/
example (T C : ℝ≥0∞) (advOp : ℕ → RData (rRandBidirRegs 2 1 1) → RAdv (rRandBidirRegs 2 1 1))
    (νfS : PMF (CoupledState PUnit.{1} PUnit (RData (rRandBidirRegs 2 1 1))))
    (νfO : PMF (SeqOutcome PUnit.{1} coinOblivSpec.Result (RData (rRandBidirRegs 2 1 1)))) :
    let tgt := Resizable.WordSize.rInitMultiData 1 1 1 2 4 (fun _ : Fin 2 => 0) (fun _ => 0)
    ¬Resizable.WordSize.FiberExecRProgramDist (B := .exact) 1 1 1 2 4 [.halt 0] tgt
        (PMF.pure ⟨fun _ => 0, fun _ => 0, 1⟩) T 1 ∧
    ¬Resizable.WordSize.FiberStateSteps (B := .exact) 1 4 (twoRegRRandCert true 2 (by decide))
        [.halt 0] advOp 0 [.unit] (PMF.pure ⟨.unit, .unit, tgt⟩) νfS T C ∧
    ¬Resizable.WordSize.FiberOblivSteps (B := .exact) 1 2 4 (twoRegRRandSub true) coinOblivSpec
        PUnit (fun _ => 1) (fun _ _ => 2) (fun _ _ => 0) (fun _ _ => none)
        [.halt 0] advOp 0 [] [.unit] (PMF.pure ⟨.unit, tgt, []⟩) νfO T := by
  intro tgt
  have hfr0 : (Resizable.WordSize.rRandDecode 2 1 1 1 2 4 tgt).frontier = 0 := by
    decide
  exact ⟨Resizable.WordSize.not_fiberExecRProgramDist_halt
      (y := ⟨fun _ => 0, fun _ => 0, 1⟩) (by simp) (fun h => by
        have := congrArg RData.frontier h; exact absurd (hfr0.symm.trans this) (by decide)),
    Resizable.WordSize.not_fiberStateSteps_halt (twoRegRRandCert true 2 (by decide)) 0
      (t := ⟨.unit, .unit, tgt⟩) (by simp) (fun _ _ _ _ h => by
        have hf : (Resizable.WordSize.rRandDecode 2 1 1 1 2 4
          (Resizable.WordSize.rPrepareMulti 1 1 4 (twoRegRRandSub true).input
            (twoRegRRandCert true 2 (by decide)).encode PUnit.unit tgt)).frontier = 1 := h.2.2.1
        have hzero : (Resizable.WordSize.rRandDecode 2 1 1 1 2 4
          (Resizable.WordSize.rPrepareMulti 1 1 4 (twoRegRRandSub true).input
            (twoRegRRandCert true 2 (by decide)).encode PUnit.unit tgt)).frontier = 0 := by
          dsimp only [Resizable.WordSize.rRandDecode, Resizable.WordSize.rDecode,
            Resizable.WordSize.rPrepareMulti, Resizable.WordSize.rSizeReg, tgt,
            Resizable.WordSize.rInitMultiData]
          decide
        exact absurd (hzero.symm.trans hf) (by decide)),
    Resizable.WordSize.not_fiberOblivSteps_halt 0
      (t := ⟨.unit, tgt, []⟩) (by simp) (fun _ h => nomatch h)⟩

end CslibFrontierTests.WordRAMWordSizeDataStructure
