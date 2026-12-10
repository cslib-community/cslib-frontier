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

* Fixed-memory `DynamicCertificate`, `initBidirData_rep`, `adjustDynamicCertificate_bound`, and
  combined chaining via `adjustAndReduceDynamicCertificate`.
* Fixed-memory deterministic `StateTransitionImpl`, `.toStandard` transport, and combined chaining
  via `adjustAndReduceStateTransition`.
* Fixed-memory randomized `StateTransitionImpl`, `ObliviousSequenceImpl`, and combined chaining via
  `adjustAndReduceRandStateTransition` and `adjustAndReduceObliviousSequence`.
* Resizable deterministic `adjustRStateTransition` (exercising `.grow`, memory access, and
  `.shrink`) with `.toStandard`, plus adaptive-adversary flat-`RProgram` sequence lifting via
  `adjustRRandStateTransition_seq_program` and `adjustRObliviousSequence_seq_program`.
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
    simp [DynamicProgram.decode, threeRegDyn, Data.set]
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

/-- Combined shrinking word-size adjustment and register reduction on `threeRegDyn` (`w₁ = 12`,
`w₂ = 8`, `C = 2`), yielding `physRegs 0 1 = 3` physical registers. -/
example :
    Nonempty (DynamicCertificate
      (reduceDynamicProgram exactAdditiveSimStandard false
        (dynamicProgramToStandard (adjustDynamicProgram false 2 threeRegDyn [] [2]))
        [] [lane 3 6 2]) 8) ∧ physRegs 0 1 = 3 :=
  ⟨⟨adjustAndReduceDynamicCertificate (C := 2) (base := 1) (S := 2) (w₂ := 8)
    (threeRegDynCert 12 (by decide)) false [] [2] (by decide) (by decide) (by decide)
    (fun _ h => by simp [threeRegDyn] at h) (fun _ h => nomatch h)
    (fun _ _ _ h => by simp [threeRegDyn] at h)
    threeRegDyn_out_cov (threeRegDyn_out_fit (by decide) (by decide))
    (threeRegDyn_access (by decide))
    (FitsLayout.of_bound (by decide) (by decide) (by decide))⟩, rfl⟩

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

/-- Combined shrinking word-size adjustment and register reduction via
`adjustAndReduceStateTransition` (`w₁ = 12`, `w₂ = 8`, `C = 2`, `5` physical registers). -/
example (isExact : Bool) :
    (adjustAndReduceStateTransition (C := 2) (base := 1) (w₂ := 8)
      (sixRegDetCert isExact 12 (by decide)) layout6to5 (by decide) (by decide) (by decide)
      (by dsimp only; decide) (by dsimp only; decide) (fun j => j.elim0) (fun j => j.elim0)
      ⟨fun j₁ => j₁.elim0, fun j => j.elim0, fun j => j.elim0⟩
      (fun _ h => by simp [sixRegDetSub] at h) (fun _ h => nomatch h)
      (fun _ _ _ h => by simp [sixRegDetSub] at h)
      (fun _ _ _ h => by simp [h (5, 0) (by simp [layout6to5])])
      (fun {_ _} _ {_ _} hr _ _ hex p hp => by
        simp only [layout6to5, List.mem_singleton] at hp
        subst hp
        obtain ⟨rfl, _⟩ :=
          hex.unique (sixReg_detCode_exec isExact (w₁ := 12) (by decide) hr.2).toExec
        exact fits_of_lt_four (by decide) (by simp [Data.set]))
      (fun {x₁ _ _} _ _ _ _ _ hex => by
        have hd := sixReg_setup_exec isExact (w₁ := 12) (by decide) x₁
        obtain ⟨rfl, rfl⟩ := hex.unique hd.toExec
        exact hd)
      (fun {_ _} _ {_ _} hr _ _ hex => by
        have hd := sixReg_detCode_exec isExact (w₁ := 12) (by decide) hr.2
        obtain ⟨rfl, rfl⟩ := hex.unique hd.toExec
        exact hd)).space = packedWords 2 12 8 + (bidirRegs 6 2 + 1) :=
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
    (fun {x₁} hx _ hfr _ _ => ⟨PMF.pure (.unit, (x₁.set 5 1).write 1 1),
      by simpa using sixReg_setup_rb isExact hw₁ x₁, fun _ => by simp,
      fun p hp => by
        rw [PMF.mem_support_pure_iff] at hp
        subst hp
        exact ⟨hfr, ⟨(sixReg_setup_exec isExact hw₁ x₁).bounded hx, by simp [Data.write]⟩, le_rfl,
          fun a ha => by
            simp only [Block.mem_footprint, Block.Owns] at ha
            exact Function.update_of_ne (by omega) ..⟩⟩)
    (fun _ ν _ _ hsupp => by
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
              simp only [List.mem_singleton] at hi
              subst hi
              simpa [Data.set] using fits_of_lt_four hw₂ (by omega),
            fun _ _ => rfl⟩⟩,
        unit_unif_seed_le ν fun t k => (t.data.set 5 1).set 5 k.val,
        fun _ => ⟨.unit, fun _ _ => rfl⟩, by simp⟩)

/-- Fixed-memory randomized `StateTransitionImpl` adjustment across both bases for growing
(`2 → 4`, `space = 1`) and shrinking (`5 → 3`, `C = 2`, `space = 4`). -/
example (isExact : Bool) :
    (mkAdjRand isExact 2 4 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)).space
      = 1 ∧
    (mkAdjRand isExact 5 3 2 1 (by decide) (by decide) (by decide) (by decide)
      (by decide)).toStandard.space = 4 :=
  ⟨by cases isExact <;> decide, by cases isExact <;> decide⟩

/-- Combined shrinking randomized word-size adjustment and register reduction onto `layout6to5`
(`w₁ = 14`, `w₂ = 9`, `C = 2`, `a = 0`). -/
example (isExact : Bool) :
    (adjustAndReduceRandStateTransition (C := 2) (a := 0) (base := 1) (w₂ := 9)
      (sixRegRandCert isExact 14 (by decide)) layout6to5 (by decide) (by decide) (by decide)
      (by dsimp only; decide) (by dsimp only; decide) (fun j => j.elim0) (fun j => j.elim0)
      ⟨fun j₁ => j₁.elim0, fun j => j.elim0, fun j => j.elim0⟩
      (fun _ h => by simp [sixRegRandSub, sixRegDetSub] at h) (fun _ h => nomatch h)
      (fun _ _ _ h => by simp [sixRegRandSub, sixRegDetSub] at h)
      (fun _ _ _ h => by simp [h (5, 0) (by simp [layout6to5])])
      ⟨trivial, trivial⟩ ⟨⟨trivial, trivial⟩, trivial⟩
      (fun {x₁} hx _ hfr _ _ => ⟨PMF.pure (.unit, (x₁.set 5 1).write 1 1),
        by simpa using sixReg_setup_rb isExact (w₁ := 14) (by decide) x₁,
        fun _ => by simp, fun p hp => by
          rw [PMF.mem_support_pure_iff] at hp
          subst hp
          exact ⟨hfr, ⟨(sixReg_setup_exec isExact (w₁ := 14) (by decide) x₁).bounded hx,
            by simp [Data.write]⟩, le_rfl, fun a ha => by
              simp only [Block.mem_footprint, Block.Owns] at ha
              exact Function.update_of_ne (by omega) ..⟩⟩)
      (fun _ ν _ _ hsupp => by
        let μ (t : CoupledState PUnit PUnit (Data 6)) :=
          (ProbComp.unifFin 1).eval.map fun k : Fin 2 =>
            (⟨.unit, .unit, (t.data.set 5 1).set 5 k.val⟩ : CoupledState PUnit PUnit (Data 6))
        refine ⟨μ, fun _ => 3, fun t ht => ⟨by
            simpa [μ, PMF.map_comp, Function.comp_def] using
              sixReg_randCode_rb isExact (w₁ := 14) (by decide) (hsupp t ht).2.1.2,
          fun q hq => by
            obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hq
            exact ⟨k.val, Nat.lt_succ_iff.mp k.isLt, rfl,
              ⟨((hsupp t ht).2.1.1.set (by decide)).set (fits_of_lt_four (by decide) (by omega)),
                (hsupp t ht).2.1.2⟩,
              fun p hp => by
                simp only [layout6to5, List.mem_singleton] at hp
                subst hp
                simpa [Data.set] using fits_of_lt_four (by decide) (by omega),
              fun _ _ => rfl⟩⟩,
          unit_unif_seed_le ν fun t k => (t.data.set 5 1).set 5 k.val,
          fun _ => ⟨.unit, fun _ _ => rfl⟩, by simp⟩)).space =
      packedWords 2 14 9 + (randBidirRegs 6 2 0 + 1) :=
  rfl

private abbrev coinOblivSpec : DataStructure.ObliviousSequenceSpec.{0, 0} where
  Op := PUnit
  Result _ := Fin 2
  ValidOpSeq _ := True
  Contract _ _ := True

private theorem sixReg_obliv_steps (isExact : Bool) {w₁ : ℕ} (hw₁ : 2 ≤ w₁) (ops : List PUnit)
    (ν : PMF (SeqOutcome PUnit coinOblivSpec.Result (Data 6)))
    (hinv : ∀ t ∈ ν.support, t.data.Bounded w₁ ∧ t.data.mem 1 = 1) :
    ∃ νf, ExecStepsRandBounded (sixRegRandSub isExact) coinOblivSpec PUnit w₁ 2 0 2
      (fun _ _ => 0) (fun _ regs => if h : regs 5 < 2 then some ⟨regs 5, h⟩ else none)
      ops ν νf ((ops.map fun _ => 3).sum : ℝ≥0∞) := by
  induction ops generalizing ν with
  | nil => exact ⟨ν, .nil ν⟩
  | cons o os ih =>
    let μ (t : SeqOutcome PUnit coinOblivSpec.Result (Data 6)) :=
      (ProbComp.unifFin 1).eval.map fun k : Fin 2 =>
        (⟨.unit, (t.data.set 5 1).set 5 k.val, k⟩ : StepOutcome PUnit (Fin 2) (Data 6))
    obtain ⟨νf, hrest⟩ := ih (ν.bind fun t => (μ t).map (t.appendStep o)) fun q hq => by
      obtain ⟨t, ht, hqt⟩ := (PMF.mem_support_bind_iff ..).mp hq
      obtain ⟨s, hs, rfl⟩ := (PMF.mem_support_map_iff ..).mp hqt
      obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hs
      exact ⟨((hinv t ht).1.set (fits_of_lt_four hw₁ (by decide))).set
        (fits_of_lt_four hw₁ (by omega)), (hinv t ht).2⟩
    refine ⟨νf, ?_⟩
    have hcons := Randomized.ExecStepsBy.cons (P := sixRegRandSub isExact) (S := coinOblivSpec)
      (Latent := PUnit) (w := w₁) (base := 0) (space := 2) (encode := fun _ _ => 0)
      (decode := fun _ regs => if h : regs 5 < 2 then some ⟨regs 5, h⟩ else none)
      (T_step := fun _ => (3 : ℝ≥0∞)) (fun t ht => by
        have hp : (sixRegRandSub isExact).prepare (fun _ _ => 0) o t.data = t.data := by
          ext q
          · simp [SubroutineCode.prepare, sixRegRandSub, sixRegDetSub]
          · rfl
        refine ⟨(hinv t ht).1, fun _ h => by simp [sixRegRandSub, sixRegDetSub] at h,
          by rw [hp]; exact (hinv t ht).1, by
            rw [hp]
            simpa [μ, PMF.map_comp, Function.comp_def] using
              sixReg_randCode_rb isExact hw₁ (hinv t ht).2,
          fun q hq => by
            obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hq
            exact ⟨((hinv t ht).1.set (fits_of_lt_four hw₁ (by decide))).set
              (fits_of_lt_four hw₁ (by omega)), by simp [k.isLt], fun _ _ => rfl⟩⟩) hrest
    simpa [ENNReal.tsum_mul_right, PMF.tsum_coe, Nat.cast_add] using hcons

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
  decode _ regs := if h : regs 5 < 2 then some ⟨regs 5, h⟩ else none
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
    obtain ⟨νf, hs⟩ := sixReg_obliv_steps isExact hw₁ ops (ν₀.map SeqOutcome.ofLatentState)
      fun t ht => by
        obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).mp ht
        exact hinv u hu
    exact ⟨νf, _, hs.mono_step fun ⟨m, hm, hev, hexp⟩ =>
      hev ▸ (ExecCodeDistBounded.of_execRandBounded hm).toExecCodeDist.mono hexp, trivial,
      by simp⟩

private noncomputable abbrev mkAdjObliv (isExact : Bool) (w₁ w₂ C a : ℕ) (hw₁ : 2 ≤ w₁)
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hw₁_fit : Fits w₂ w₁)
    (hfit : Fits w₂ (1 + packedWords 2 w₁ w₂)) :=
  adjustObliviousSequence (C := C) (a := a) (base := 1) (w₂ := w₂)
    (sixRegOblivCert isExact w₁ hw₁) [] [5] hw₂ hC hw₁_fit
    (show Fits w₁ (2 + 0) from fits_of_lt_four hw₁ (by decide)) hfit
    (fun j => j.elim0) ⟨fun j₁ => j₁.elim0, fun j => j.elim0, fun j => j.elim0⟩
    (fun _ h => by simp [sixRegRandSub, sixRegDetSub] at h) (fun _ h => nomatch h)
    (fun _ _ h => by simp [sixRegRandSub, sixRegDetSub] at h)
    (fun _ _ _ h => by simp [h 5 (by simp)])
    (fun _ regs _ hdec i hi => by
      simp only [List.mem_singleton] at hi
      subst hi
      dsimp only at hdec
      split_ifs at hdec with hlt
      exact fits_of_lt_four hw₂ (by omega))
    ⟨trivial, trivial⟩ ⟨⟨trivial, trivial⟩, trivial⟩
    (fun {x₁} hx _ hfr _ _ => ⟨PMF.pure ⟨.unit, (x₁.set 5 1).write 1 1⟩,
      by simpa using sixReg_setup_rb isExact hw₁ x₁,
        fun t ht => by
          rw [PMF.mem_support_pure_iff] at ht
          subst ht
          exact ⟨(sixReg_setup_exec isExact hw₁ x₁).bounded hx, by simp [Data.write]⟩,
        fun t ht a ha => by
          rw [PMF.mem_support_pure_iff] at ht
          subst ht
          simp only [Block.mem_footprint, Block.Owns] at ha
          exact Function.update_of_ne (by omega) ..⟩)
    (fun ops ν₀ _ hinv => by
      obtain ⟨νf, hs⟩ := sixReg_obliv_steps isExact hw₁ ops
        (ν₀.map SeqOutcome.ofLatentState) fun t ht => by
          obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).mp ht
          exact hinv u hu
      exact ⟨νf, _, hs, trivial, by simp⟩)

/-- Fixed-memory `ObliviousSequenceImpl` adjustment (growing `2 → 4`, shrinking `5 → 3`) and
combined shrinking + register-count reduction onto `layout6to5` (`14 → 9`). -/
example (isExact : Bool) :
    (mkAdjObliv isExact 2 4 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)).space
      = 1 ∧
    let oblShrink := mkAdjObliv isExact 5 3 2 1 (by decide) (by decide) (by decide) (by decide)
      (by decide)
    oblShrink.space = 4 ∧
    Nonempty (Randomized.ObliviousSequenceImpl.{0, 0, 0}
      (adjustRandSubroutineCode isExact 2 1 5 3 0 2 (sixRegRandSub isExact) [] [5]).toStandard
      coinOblivSpec 3 1 Fin.elim0) ∧
    (adjustAndReduceObliviousSequence (C := 2) (a := 0) (base := 1) (w₂ := 9)
      (sixRegOblivCert isExact 14 (by decide)) layout6to5 (by decide) (by decide) (by decide)
      (by dsimp only; decide) (by dsimp only; decide) (fun j => j.elim0) (fun j => j.elim0)
      ⟨fun j₁ => j₁.elim0, fun j => j.elim0, fun j => j.elim0⟩
      (fun _ h => by simp [sixRegRandSub, sixRegDetSub] at h) (fun _ h => nomatch h)
      (fun _ _ h => by simp [sixRegRandSub, sixRegDetSub] at h)
      (fun _ _ _ h => by simp [h (5, 0) (by simp [layout6to5])])
      (fun _ regs _ hdec p hp => by
        simp only [layout6to5, List.mem_singleton] at hp
        subst hp
        dsimp only at hdec ⊢
        split_ifs at hdec with hlt
        exact fits_of_lt_four (by decide) (by omega))
      ⟨trivial, trivial⟩ ⟨⟨trivial, trivial⟩, trivial⟩
      (fun {x₁} hx _ _ _ _ => ⟨PMF.pure ⟨.unit, (x₁.set 5 1).write 1 1⟩,
        by simpa using sixReg_setup_rb isExact (w₁ := 14) (by decide) x₁,
        fun t ht => by
          rw [PMF.mem_support_pure_iff] at ht
          subst ht
          exact ⟨(sixReg_setup_exec isExact (w₁ := 14) (by decide) x₁).bounded hx,
            by simp [Data.write]⟩,
        fun t ht a ha => by
          rw [PMF.mem_support_pure_iff] at ht
          subst ht
          simp only [Block.mem_footprint, Block.Owns] at ha
          exact Function.update_of_ne (by omega) ..⟩)
      (fun ops ν₀ _ hinv => by
        obtain ⟨νf, hs⟩ := sixReg_obliv_steps isExact (w₁ := 14) (by decide) ops
          (ν₀.map SeqOutcome.ofLatentState) fun t ht => by
            obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).mp ht
            exact hinv u hu
        exact ⟨νf, _, hs, trivial, by simp⟩)).space =
      packedWords 2 14 9 + (randBidirRegs 6 2 0 + 1) :=
  ⟨by cases isExact <;> rfl, by cases isExact <;> rfl, ⟨(mkAdjObliv isExact 5 3 2 1 (by decide)
    (by decide) (by decide) (by decide) (by decide)).toStandard⟩, rfl⟩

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
  obtain ⟨hfit, h1⟩ := rdemonic_eval_grow hg hdm
  obtain ⟨_, _, _, hl, hs⟩ := rdemonic_eval_seq (hr _ h1)
  have h1f : Fits w₁ 1 := lt_of_lt_of_le (by omega) (le_of_lt hfit)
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
  have h1f := fits_of_lt_four hw₁ (by decide : 1 < 4)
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
  have _ : ν₀G.map Prod.snd = Resizable.WordSize.haltedDataPMF hfG advIG := hsG
  have _ : ν₀S.map Prod.snd = Resizable.WordSize.haltedDataPMF hfS advIS := hsS
  exact ⟨⟨ν₀G, νfG, TG, CG, hstG, fun p hp => (hsuppG p hp).1, rfl⟩,
    ⟨ν₀S, νfS, TS, CS, hstS, fun p hp => (hsuppS p hp).1, rfl⟩⟩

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
  decode _ regs := if h : regs 0 < 2 then some ⟨regs 0, h⟩ else none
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
          (fun _ => 1) (fun _ _ => 2) (fun _ _ => 0)
          (fun _ regs => if h : regs 0 < 2 then some ⟨regs 0, h⟩ else none)
          pref rem ν νf ((rem.map fun _ => 4).sum : ℝ≥0∞) := by
      intro pref rem
      induction rem generalizing pref with
      | nil => intro ν _; exact ⟨ν, .nil ..⟩
      | cons o os ih =>
        intro ν hn
        let μ (t : SeqOutcome PUnit coinOblivSpec.Result (RData 2)) :=
          (ProbComp.unifFin 1).eval.map fun k : Fin 2 =>
            (⟨.unit, ⟨(t.data.set 0 k.val).regs, t.data.mem, 1⟩, k⟩ :
              StepOutcome PUnit (Fin 2) (RData 2))
        obtain ⟨νf, hr⟩ := ih (pref ++ [o]) (ν.bind fun t => (μ t).map (t.appendStep o))
          fun q hq => by
          obtain ⟨t, ht, hqt⟩ := (PMF.mem_support_bind_iff ..).mp hq
          obtain ⟨s, hs, rfl⟩ := (PMF.mem_support_map_iff ..).mp hqt
          obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hs
          exact ⟨twoRegR_set_bdd hw₁ (by omega) (hn t ht).1 (hn t ht).2.1,
            rfl, (hn t ht).2.2.1, (hn t ht).2.2.2⟩
        refine ⟨νf, by
          have hc := Resizable.Randomized.ExecSteps.cons (T_step := fun _ => (4 : ℝ≥0∞))
            (fun t ht => by
              have hp : (twoRegRRandSub isExact).prepare (fun _ _ => 0) o t.data = t.data := by
                ext q
                · simp [Resizable.SubroutineCode.prepare, Resizable.SubroutineCode.prepareRegs,
                    twoRegRRandSub, twoRegRSub]
                · rfl
                · rfl
              refine ⟨(hn t ht).1, fun _ h => by simp [twoRegRRandSub, twoRegRSub] at h,
                by rw [hp]; exact (hn t ht).1, by
                  rw [hp]
                  simpa [μ, PMF.map_comp, Function.comp_def, RData.set] using
                    twoRegRRand_code_dist isExact hw₁ (hn t ht).2.1 (hn t ht).2.2.1 (hn t ht).2.2.2
                      fun _ (ha : 1 ≤ _) =>
                        (hn t ht).1.zero_above (by rw [(hn t ht).2.1]; exact ha),
              fun s hs => by
                obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hs
                exact ⟨twoRegR_set_bdd hw₁ (by omega) (hn t ht).1 (hn t ht).2.1,
                  ⟨Nat.zero_le _, le_rfl, (hn t ht).2.2.1⟩, by simp [k.isLt],
                  fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩) hr
          simpa [ENNReal.tsum_mul_right, PMF.tsum_coe, Nat.cast_add] using hc⟩
    obtain ⟨νf, hs⟩ := haux [] ops (ν₀.map SeqOutcome.ofLatentState) fun t ht => by
      obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).mp ht
      exact hinv u hu
    exact ⟨νf, _, hs, trivial, by simp⟩

/-- Adaptive-adversary flat-`RProgram` lifting for `Resizable.Randomized.ObliviousSequenceImpl`
(shrinking `5 → 3`, `C = 2`, `a = 1`, preserving `coinOblivSpec.Contract [.unit]`). -/
example (isExact : Bool) (out : Fin (rRandBidirRegs 2 2 1))
    (advInit : RAdv (rRandBidirRegs 2 2 1))
    (advOp : ℕ → RData (rRandBidirRegs 2 2 1) → RAdv (rRandBidirRegs 2 2 1)) :
    ∃ (ν₀ : PMF (LatentState PUnit.{1} (RData (rRandBidirRegs 2 2 1))))
      (νf : PMF (SeqOutcome PUnit.{1} coinOblivSpec.Result (RData (rRandBidirRegs 2 2 1))))
      (T : ℝ≥0∞),
      coinOblivSpec.Contract [.unit] (νf.map SeqOutcome.transcript) ∧
      (∀ t ∈ ν₀.support, RData.Bounded 3 t.data) ∧
      T ≤ ((Resizable.WordSize.rRandStepFactor 2 1 5 3
          (rMaxConstBits (twoRegRRandSub isExact).code) : ℝ≥0∞) * 4 +
        (Resizable.WordSize.rRandBodyOverhead 2 2 1 5 3 : ℝ≥0∞)) := by
  have hrel := Resizable.WordSize.rInitMultiData_rel (r := 2) (C := 2) (a := 1) (base := 1)
    (w₁ := 5) (w₂ := 3) (srcRegs := fun _ => 0) (bgMem := fun _ => 0)
    (by decide) (by decide) (by decide) (by decide) (fun _ => by decide) (fun _ _ => by decide)
  obtain ⟨ν₀, νf, T, hf, hs, hsupp, _, _, hcon, hcost⟩ :=
    Resizable.WordSize.adjustRObliviousSequence_seq_program (twoRegROblivCert isExact 5
      (by decide)) out advInit advOp [.unit] (by decide) (by decide) hrel.1 hrel.2.1 rfl
      (fun j => j.elim0) (show Fits 5 (0 + 1) by decide)
      (show Fits 3 (1 + packedWords 1 5 3) by decide) trivial
      ⟨show Fits 5 (0 + 2) by decide, trivial⟩
      ⟨show Fits 3 (1 + packedWords 2 5 3) by decide, trivial⟩
  have _ : ν₀.map LatentState.data = Resizable.WordSize.haltedDataPMF hf advInit := hs
  refine ⟨ν₀, νf, T, hcon, fun t ht => (hsupp t ht).1,
    ENNReal.le_of_add_le_add_left (a :=
      (Resizable.WordSize.rRandStepFactor 2 1 5 3
        (rMaxConstBits (twoRegRRandSub isExact).initCode) : ℝ≥0∞) * 4 +
      (Resizable.WordSize.rRandBodyOverhead 2 2 1 5 3 : ℝ≥0∞)) ?_ ?_⟩
  · simp [ENNReal.add_eq_top, ENNReal.mul_eq_top]
  · simpa [Resizable.Randomized.ObliviousSequenceImpl.totalCharge, add_assoc] using hcost

end CslibFrontierTests.WordRAMWordSizeDataStructure
