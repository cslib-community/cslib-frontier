/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.WordRAM.AddressSpace.BridgeRand

/-! Boundary witnesses for `CslibFrontier.Computability.WordRAM.AddressSpace.Bridge` and
`CslibFrontier.Computability.WordRAM.AddressSpace.BridgeRand`. -/

set_option linter.privateModule false

namespace CslibFrontierTests.WordRAMAddressSpaceBridge

open Cslib.WordRAM (Fits AddressSpace)
open Cslib.WordRAM.Resizable (DemonicGrow RCode RData RDemonicExec)
open Cslib.WordRAM.AddressSpace
open Cslib

private def flatProg : WordRAM.Program .standard 2 :=
  [ .op (.const 0 3)
  , .op (.const 1 11)
  , .op (.store 0 1)
  , .op (.const 1 0)
  , .op (.load 1 0)
  , .halt 1 ]

private def flatInit : WordRAM.State 2 :=
  ⟨0, ⟨fun _ => 0, fun _ => 0⟩⟩

private theorem flatProg_executes : WordRAM.Executes 4 flatProg flatInit 11 6 := by
  refine WordRAM.Executes.of_run (fuel := 6) ?_
  simp [WordRAM.run, WordRAM.step, flatProg, flatInit, WordRAM.Op.eval, WordRAM.Data.put,
    WordRAM.Data.set, WordRAM.Data.write, Fits]

example : (flatStore 4 (fun _ => 0) 5).Bounded := fun
  | .mem => ⟨fun _ _ => WordRAM.fits_zero 4, fun _ _ => rfl⟩
  | .out => AddressSpace.bounded_ofList_iff.mpr (by simp [Fits])

example :
    DemonicHalts 4 (compileFlat flatProg) (liftFlatState 4 flatInit 99)
      (fun fin => (fin .out).read? 0 = some 11) 12 :=
  executes_to_demonicHalts (outVal := 99) (fun _ => WordRAM.fits_zero 4)
    (fun _ _ => WordRAM.fits_zero 4) flatProg_executes

example :
    ∃ n, 2 * n ≤ 4 ∧
      WordRAM.Executes 4 ([.op (.const 0 5), .halt 0] : WordRAM.Program .standard 2)
        ⟨0, ⟨fun i => if i.val = 0 then 0 else 99, fun _ => 0⟩⟩ 5 n ∧ Fits 4 5 := by
  let s₀ : WordRAM.State 2 := ⟨0, ⟨fun i => if i.val = 0 then 0 else 99, fun _ => 0⟩⟩
  let x₀ := liftFlatData 4 s₀.data 99
  let x₁ := x₀.set 0 5
  let x₂ := x₁.setAddressSpace .out ⟨4, 1, Function.update (AddressSpace.ofList 4 [99]).mem 0 5⟩
  have hlast : Fin.snoc (α := fun _ => ℕ) s₀.data.regs 0 (2 : Fin (2 + 1)) = 0 := rfl
  have hd : DemonicHalts 4 (compileFlat ([.op (.const 0 5), .halt 0] : WordRAM.Program .standard 2))
      (liftFlatState 4 s₀ 99) (fun fin => (fin .out).read? 0 = some 5) 4 :=
    .op rfl (x := x₁)
      (by simp [Op.eval, liftFlatOp, liftSingleOp, WordRAM.Op.rename, liftFlatState, x₁, x₀,
        Data.put, Fits])
      (.op rfl (x := x₁) (by simp [Op.eval, Data.set])
        (.op rfl (x := x₂)
          (by simp [Op.eval, x₂, x₁, x₀, liftFlatData, flatStore, AddressSpace.ofList,
            AddressSpace.write?, Data.set, Data.setAddressSpace, hlast, Fits])
          (.halt rfl (by simp [x₂, Data.setAddressSpace, AddressSpace.read?]))))
  exact demonicHalts_to_executes hd

private def dirtyAboveAddressSpace : AddressSpace :=
  ⟨4, 1, fun a => if a = 2 then 1 else 0⟩

example :
    ∃ t', dirtyAboveAddressSpace.push? 0 = some t' ∧
      ¬DemonicGrow 4 1 1 dirtyAboveAddressSpace.mem t'.mem := by
  refine ⟨⟨4, 2, Function.update dirtyAboveAddressSpace.mem 1 0⟩, by simp [AddressSpace.push?,
    dirtyAboveAddressSpace, Fits], fun hdg => ?_⟩
  have h2 := hdg.2.2 2 le_rfl
  simp [dirtyAboveAddressSpace] at h2

private def resizeRoundTrip : RCode .standard 2 :=
  .seq (.grow 0) <|
  .seq (.op (.const 1 7)) <|
  .seq (.op (.store 0 1)) <|
  .seq (.op (.const 1 0)) <|
  .seq (.op (.load 1 0)) <|
  .shrink

private def resizeInit : RData 2 :=
  ⟨fun _ => 0, fun _ => 0, 0⟩

private theorem resizeRoundTrip_exec :
    RDemonicExec 4 1 resizeRoundTrip resizeInit 6 fun y => y.regs 1 = 7 ∧ y.frontier = 0 := by
  dsimp only [resizeRoundTrip]
  refine RDemonicExec.grow_seq (w := 4) (L_peak := 1) (T := 5) le_rfl (by decide) fun mem' _ => ?_
  refine RDemonicExec.seq_eq (T₂ := 4) (RDemonicExec.const le_rfl (by decide)) ?_
  refine RDemonicExec.seq_eq (T₂ := 3) (RDemonicExec.store le_rfl (by simp)) ?_
  refine RDemonicExec.seq_eq (T₂ := 2) (RDemonicExec.const le_rfl (by decide)) ?_
  refine RDemonicExec.seq_eq (T₂ := 1) (RDemonicExec.load le_rfl (by simp)) ?_
  exact .shrink le_rfl le_rfl ⟨by simp, rfl⟩

example :
    DemonicHaltsPeak 4 (liftRCode resizeRoundTrip).program ⟨0, ofRData 4 resizeInit⟩
      (fun fin peak => (fin ()).frontier = 0 ∧ (fin ()).width = 4 ∧ peak () ≤ 1) 7 := by
  have hx : (ofRData 4 resizeInit).Bounded 4 :=
    ⟨fun _ => WordRAM.fits_zero 4, fun () => AddressSpace.bounded_empty 4⟩
  have hc := rDemonicExec_to_codeExecPeak (by decide) hx resizeRoundTrip_exec
  exact hc.program_halts.mono
    (fun _ _ ⟨_, hfin, ⟨_, hf⟩, hw, hpk, _⟩ => ⟨hfin ▸ hf, hfin ▸ hw, hpk⟩) le_rfl

private def growShrink : RCode .standard 1 :=
  .seq (.grow 0) .shrink

example :
    RDemonicExec 4 1 growShrink ⟨fun _ => 99, fun _ => 0, 0⟩ 2 fun y =>
      y.frontier = 0 ∧ ∀ a, y.frontier ≤ a → y.mem a = 0 := by
  let x : Data Unit 1 := ⟨fun _ => 99, fun _ => AddressSpace.empty 4⟩
  have hc : CodeExecPeak 4 (liftRCode growShrink) x
      (fun y peak => (y.addressSpaces ()).frontier = 0 ∧ peak () ≤ 1) 2 := by
    dsimp only [growShrink, liftRCode]
    refine CodeExecPeak.seq (n₂ := 1)
      (CodeExecPeak.grow (show Fits 4 1 by decide)
        (post := fun y peak => (y.addressSpaces ()).frontier = 1 ∧ peak () = 1)
        fun v t' hpush => ?_)
      fun y peak₁ ⟨hf, hp₁⟩ => ?_
    · obtain ⟨-, rfl⟩ := AddressSpace.push?_eq_some.mp hpush
      exact ⟨by simp [Data.set, Data.setAddressSpace, x, AddressSpace.empty],
        by simp [Data.set, Data.setAddressSpace, x, AddressSpace.empty]⟩
    · refine .op (o := .shrink () rfl) (y := y.setAddressSpace ()
        ⟨(y.addressSpaces ()).width, 0, Function.update (y.addressSpaces ()).mem 0 0⟩) ?_ ?_
      · simp [Op.eval, AddressSpace.pop?, hf]
      · simp [Data.setAddressSpace, hf, hp₁]
  exact (codeExecPeak_to_rDemonicExec (w := 4) (L_peak := 1) rfl (fun _ _ => rfl) hc
    fun _ _ h _ _ => h.2).mono le_rfl fun _ ⟨⟨_, hf, _⟩, hz⟩ => ⟨hf, hz⟩

namespace BridgeRand

open scoped ENNReal
open Cslib.WordRAM

private def xInit : Resizable.RData 2 := ⟨fun _ => 1, fun _ => 0, 0⟩

private theorem xInit_bounded : (ofRData 1 xInit).Bounded 1 :=
  ⟨fun _ => Nat.one_lt_two, fun () => ⟨fun _ ha => (Nat.not_lt_zero _ ha).elim, fun _ _ => rfl⟩⟩

private def growClearZero : Resizable.RCode .exact 2 :=
  .seq (.grow 0) (.seq (.op (.const 0 0)) (.op (.store 0 0)))

private def randThenGrow : Resizable.RCode .exact 2 :=
  .seq (.rand 1 1) growClearZero

private def growThenRand : Resizable.RCode .exact 2 :=
  .seq (.grow 0) (.seq (.rand 1 1) (.op (.store 0 1)))

private def xAfterGrow : Resizable.RData 2 := ⟨Function.update xInit.regs 0 0, fun _ => 0, 1⟩

private noncomputable def randThenGrowPMF : PMF (Resizable.RData 2) :=
  (ProbComp.unifFin 1).eval.map fun k =>
    ⟨Function.update (xInit.set 1 k.val).regs 0 0, fun _ => 0, 1⟩

private theorem growClearZero_exec (x : Resizable.RData 2) (hfr : x.frontier = 0) :
    Resizable.RDemonicExec 1 1 growClearZero x 3
      (· = ⟨Function.update x.regs 0 0, fun _ => 0, 1⟩) := by
  rcases x with ⟨regs, mem, _⟩
  cases hfr
  refine Resizable.RDemonicExec.grow_seq (w := 1) (L_peak := 1) (T := 1 + 1) le_rfl Nat.one_lt_two
    fun m hm => ?_
  refine .seq (Resizable.RDemonicExec.const (L_peak := 1) le_rfl (fits_zero 1)) ?_
  rintro _ rfl
  refine .op (y := ⟨Function.update regs 0 0, fun _ => 0, 1⟩) le_rfl ?_ rfl
  have hm0 : Function.update m 0 0 = fun _ => 0 := funext fun i => by
    rcases eq_or_ne i 0 with rfl | hi
    · simp
    · simp [Function.update_of_ne hi, hm.2.2 i (Nat.pos_of_ne_zero hi)]
  simp [Resizable.evalResizable, Resizable.RData.write, Resizable.RData.set, hm0]

private theorem randThenGrow_execRCodeDist :
    ∃ h : Resizable.ExecRCodeDist 1 randThenGrow xInit randThenGrowPMF 4 1,
      LeavesSeparated 1 h := by
  have hrand : Resizable.ExecRCodeDist (B := .exact) 1 (.rand 1 1) xInit
      ((ProbComp.unifFin 1).eval.map fun k => xInit.set 1 k.val) 1 1 :=
    .rand (Nat.zero_le 1) Nat.one_lt_two
  have hcont : ∀ z ∈ ((ProbComp.unifFin 1).eval.map fun k => xInit.set 1 k.val).support,
      Resizable.ExecRCodeDist 1 growClearZero z
        (PMF.pure ⟨Function.update z.regs 0 0, fun _ => 0, 1⟩) (3 : ℕ) 1 := fun z hz => by
    obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact .of_demonicExec (growClearZero_exec (xInit.set 1 k.val) rfl)
  have hT : (1 : ℝ≥0∞) + ∑' y,
      ((ProbComp.unifFin 1).eval.map fun k => xInit.set 1 k.val) y * (3 : ℕ) ≤ 4 := by
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    norm_num
  exact ⟨(hrand.seq hcont).congr_dist (PMF.bind_map ..) hT,
    (LeavesSeparated.seq (.of_growFree (by decide) hrand) fun z hz =>
      .of_isRandFree (by decide) (hcont z hz)).congr_dist (PMF.bind_map ..) hT⟩

example :
    (Resizable.RCode.rand (B := .exact) (r := 2) 1 1).IsGrowFree ∧ ¬growClearZero.IsGrowFree := by
  decide

private theorem randThenGrow_codeExecDist :
    CodeExecDist 1 (liftRCode randThenGrow) (ofRData 1 xInit) (fun _ => 1) 4
        (randThenGrowPMF.map (ofRData 1)) ∧
      ∀ y ∈ randThenGrowPMF.support, (ofRData 1 y).Bounded 1 :=
  let ⟨h, hsep⟩ := randThenGrow_execRCodeDist
  execRCodeDist_to_codeExecDist xInit_bounded h hsep

example :
    Resizable.ExecRCodeDist 1 randThenGrow xInit randThenGrowPMF 4 1 ∧
      ∀ y ∈ (randThenGrowPMF.map (ofRData 1)).support, (y.addressSpaces ()).width = 1 ∧
        ∀ a, (y.addressSpaces ()).frontier ≤ a → (y.addressSpaces ()).mem a = 0 := by
  simpa only [toRData, ofRData, PMF.map_comp, show toRData ∘ ofRData (r := 2) 1 = id from rfl,
    PMF.map_id] using
    codeExecDist_to_execRCodeDist (w := 1) rfl (fun _ _ => rfl) randThenGrow_codeExecDist.1

example :
    CodeExecDist 1 (liftRCode (.seq randThenGrow .skip)) (ofRData 1 xInit) (fun _ => 1) 4
      (randThenGrowPMF.map (ofRData 1)) := by
  obtain ⟨h₁, hs₁⟩ := randThenGrow_execRCodeDist
  have h₂ : ∀ y ∈ randThenGrowPMF.support,
      Resizable.ExecRCodeDist 1 (.skip (B := .exact) (r := 2)) y (PMF.pure y) (0 : ℕ) 1 :=
    fun y hy => .of_demonicExec (.skip (h₁.post_frontier_le y hy) rfl)
  have hfull : Resizable.ExecRCodeDist 1 (.seq randThenGrow .skip) xInit randThenGrowPMF 4 1 :=
    (h₁.seq h₂).congr_dist (PMF.bind_pure _) (by simp)
  exact (execRCodeDist_to_codeExecDist xInit_bounded hfull
    ((LeavesSeparated.seq hs₁ fun y hy => .of_growFree (by decide) (h₂ y hy)).congr_dist
      (PMF.bind_pure _) (by simp))).1

example :
    CodeExecDist 1 (liftRCode (.seq (.branch (.eq 0 1) growClearZero (.rand 1 1)) .skip))
      (ofRData 1 xInit) (fun _ => 1) 4 (PMF.pure (ofRData 1 xAfterGrow)) := by
  have hc : Cond.Holds (.eq 0 1) xInit.toData := rfl
  have hg := Resizable.ExecRCodeDist.of_demonicExec (growClearZero_exec xInit rfl)
  have hb : Resizable.ExecRCodeDist 1 (.branch (.eq 0 1) growClearZero (.rand 1 1))
      xInit (PMF.pure xAfterGrow) 4 1 :=
    (Resizable.ExecRCodeDist.branch_pos hc hg).congr_dist rfl (by norm_num)
  have hsb : LeavesSeparated 1 hb :=
    (LeavesSeparated.branch_pos hc (.of_isRandFree (by decide) hg)).congr_dist rfl (by norm_num)
  have hskip : Resizable.ExecRCodeDist 1 (.skip (B := .exact) (r := 2))
      xAfterGrow (PMF.pure xAfterGrow) (0 : ℕ) 1 := .of_demonicExec (.skip le_rfl rfl)
  simpa only [PMF.pure_map, Nat.cast_zero, add_zero] using (execRCodeDist_to_codeExecDist
    xInit_bounded (hb.seq_pure hskip) (hsb.seq_pure (.of_growFree (by decide) hskip))).1

example :
    let μ := (ProbComp.unifFin 1).eval.map fun k => xAfterGrow.set 1 k.val
    CodeExecDist 1 (liftRCode (.seq growClearZero (.rand 1 1))) (ofRData 1 xInit) (fun _ => 1) 4
      (μ.map (ofRData 1)) := by
  have hsetup : Resizable.ExecRCodeDist 1 growClearZero xInit (PMF.pure xAfterGrow) 3 1 :=
    .of_demonicExec (growClearZero_exec xInit rfl)
  have hrand : Resizable.ExecRCodeDist (B := .exact) 1 (.rand 1 1) xAfterGrow
      ((ProbComp.unifFin 1).eval.map fun k => xAfterGrow.set 1 k.val) 1 1 :=
    .rand le_rfl Nat.one_lt_two
  have hsep : LeavesSeparated 1 (hsetup.seq_pure hrand) :=
    (LeavesSeparated.of_isRandFree (by decide) hsetup).seq_pure (.of_growFree (by decide) hrand)
  simpa only [show (3 : ℝ≥0∞) + 1 = 4 by norm_num] using
    (execRCodeDist_to_codeExecDist xInit_bounded (hsetup.seq_pure hrand) hsep).1

private def xZero : Resizable.RData 2 := ⟨fun _ => 0, fun _ => 0, 0⟩
private def yZero : Resizable.RData 2 := ⟨fun _ => 0, fun _ => 0, 1⟩

example :
    ExecProgramDist 1 (liftRCode growThenRand).program ⟨0, ofRData 1 xZero⟩ (fun _ => 1) 4
      (PMF.pure (ofRData 1 yZero).addressSpaces) := by
  have hdem : Resizable.RDemonicExec 1 1 growThenRand xZero 3 (· = yZero) := by
    refine Resizable.RDemonicExec.grow_seq (w := 1) (L_peak := 1) (x := xZero) (T := 1 + 1) le_rfl
      Nat.one_lt_two fun m hm => ?_
    refine .seq (Q := (· = ⟨fun _ => 0, m, 1⟩))
      (.rand le_rfl (by simp [Fits, xZero]) fun v hv => by
        have hv0 : v = 0 := by simpa [xZero] using hv
        subst hv0
        ext i <;> simp [Resizable.RData.set, xZero]) ?_
    rintro _ rfl
    refine .op (y := yZero) le_rfl ?_ rfl
    simp only [Resizable.evalResizable, Nat.zero_lt_one, ↓reduceIte, Option.some.injEq]
    ext i
    · simp [Resizable.RData.write, yZero]
    · rcases eq_or_ne i 0 with rfl | hi
      · simp [Resizable.RData.write, yZero]
      · simp [Resizable.RData.write, yZero, Function.update_of_ne hi,
          hm.2.2 i (Nat.pos_of_ne_zero hi)]
    · rfl
  have hx : (ofRData 1 xZero).Bounded 1 :=
    ⟨fun _ => fits_zero 1, fun () => ⟨fun _ ha => (Nat.not_lt_zero _ ha).elim, fun _ _ => rfl⟩⟩
  simpa only [PMF.pure_map, show ((3 : ℕ) : ℝ≥0∞) + 1 = 4 by norm_num] using
    execRCodeDist_to_execProgramDist hx (.of_demonicExec hdem)

end BridgeRand

end CslibFrontierTests.WordRAMAddressSpaceBridge
