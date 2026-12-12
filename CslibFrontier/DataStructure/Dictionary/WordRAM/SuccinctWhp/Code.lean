/-
Copyright (c) 2026 Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpTickHealProg
public import CslibFrontier.DataStructure.WordRAM.Randomized.HighProbability
import CslibFrontier.Computability.WordRAM.Width
import CslibFrontier.Tactic.WramOmega

/-!
# Register Bank, Native Word-RAM Code, Cost Budgets, and ABI for `SuccinctWhp`

This module defines the parameter-free register bank `rWhp`, the emitted native Word-RAM
initialization and operation programs (`initSetupCode`, `opCode`, `subroutineCode`), width
independence (`not_readsWidth_subroutineCode`), instruction and RNG-call budgets, and the coupled
representation invariants (`GhostRep`, `Rep`) and ABI conventions (`encode`, `argMatch`, `decode`)
for the fixed-capacity succinct dynamic dictionary `WordRAM.SuccinctWhp`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.rWhp`,
  `worstCaseTimeWhp`, `initSetupSteps`, `initSetupRandCalls`, `initTimeLinearFactor`,
  `initTimeLinearConst`: register bank and instruction/RNG budgets.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.initSetupCode`, `opCode`, `subroutineCode`:
  emitted Word-RAM code and `SubroutineCode .exact rWhp 0`.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.GhostRep`, `Rep`, `encode`, `argMatch`,
  `decode`: representation invariants and register ABI.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.subroutineCode_size_pos`:
  nonemptiness of emitted operation and initialization programs.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.not_readsWidth_subroutineCode`:
  width independence (`¬ReadsWidth`) of `initFresh`, `initClear`, and `code`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.WordRAM Cslib.DataStructure.WordRAM.Randomized
open Cslib.DataStructure.HashFamily.WordRAM
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-! ## Section 1: Parameter-Free Register Bank `rWhp` and Emitted Native Code -/

/-- Parameter-free scratch register bank size dominating `realizes_initFastGen` and
`realizes_whpStepPureGen`. -/
@[expose] noncomputable def scratchWhp : ℕ :=
  max (0 + realizes_initFastGen.scratchSize + 1)
    (2 + realizes_whpStepPureGen.scratchSize + 1)

/-- Parameter-free total register count `132 + scratchWhp` (`0..11` for
`BitPackedDoubleTabulation.resampleCode`, `16..26` for persistent control and ABI registers,
`32..131` for `WhpCoreParams` / `WhpParams`, and `132..` for `Realizes` scratch). -/
@[expose] noncomputable def rWhp : ℕ :=
  132 + scratchWhp

attribute [local wram_arith] smallSpaceWhp offSmallPres offSmallKeys offSmallVals
  offQuotWhp offHashFp offHashBkt bktHashWords fpHashWords

/-- Canonical embedding `Fin 132 → Fin rWhp` for fixed hash, control, ABI, and parameter
registers. -/
@[expose] noncomputable def sReg : Fin 132 → Fin rWhp :=
  Fin.castLE (Nat.le_add_right 132 _)

theorem sReg_injective : Function.Injective sReg :=
  Fin.castLE_injective _

@[simp] theorem sReg_inj {i j : Fin 132} : sReg i = sReg j ↔ i = j :=
  sReg_injective.eq_iff

@[simp] theorem val_sReg (i : Fin 132) : (sReg i).val = i.val := rfl

theorem sReg_ne {i j : Fin 132} (h : i ≠ j) : sReg i ≠ sReg j :=
  fun heq => h (sReg_injective heq)

@[simp] theorem update_sReg (f : Fin rWhp → ℕ) (j : Fin 132) (v : ℕ) (i : Fin 132) :
    Function.update f (sReg j) v (sReg i) = if i = j then v else f (sReg i) := by
  simp only [Function.update_apply, sReg_inj]

theorem set_regs_sReg_ne (x : Data rWhp) {i j : Fin 132} (h : i ≠ j) (v : ℕ) :
    (x.set (sReg j) v).regs (sReg i) = x.regs (sReg i) := by
  rw [Data.set_regs, Function.update_of_ne (sReg_ne h)]

/-- Embedding `Fin 12 → Fin rWhp` (`0..11`) for `BitPackedDoubleTabulation.resampleCode`. -/
@[expose] noncomputable def resampleReg : Fin 12 → Fin rWhp :=
  Fin.castLE (by dsimp only [rWhp]; omega)

theorem resampleReg_injective : Function.Injective resampleReg :=
  Fin.castLE_injective _

@[simp] theorem val_resampleReg (i : Fin 12) : (resampleReg i).val = i.val := rfl

theorem notMem_range_resampleReg {r : Fin rWhp} (hr : 12 ≤ r.val) :
    r ∉ Set.range resampleReg := by
  rintro ⟨i, rfl⟩
  have := i.isLt
  dsimp only [resampleReg, Fin.val_castLE] at hr
  omega

/-- Persistent base-address register `16` (`sReg 16`). -/
noncomputable abbrev baseReg : Fin rWhp := sReg 16

/-- Bump-pointer frontier register `17` (`sReg 17`). -/
@[expose] noncomputable def frontierReg : Fin rWhp := sReg 17

/-- Scratch pointer register `18` (`sReg 18`) for `allocSpan` and `zeroFillCode`. -/
noncomputable abbrev curReg : Fin rWhp := sReg 18

/-- Constant-`0` scratch register `19` (`sReg 19`) for `zeroFillCode`. -/
noncomputable abbrev zeroReg : Fin rWhp := sReg 19

/-- Constant-`1` scratch register `20` (`sReg 20`) for `zeroFillCode`. -/
noncomputable abbrev oneReg : Fin rWhp := sReg 20

/-- Input operation-tag register `21` (`0` = `query`, `1` = `insert`, `2` = `delete`). -/
noncomputable abbrev tagReg : Fin rWhp := sReg 21

/-- Input key register `22` (`u.val`). -/
noncomputable abbrev argUReg : Fin rWhp := sReg 22

/-- Input value register `23` (`v` for `insert`, `0` otherwise). -/
noncomputable abbrev argVReg : Fin rWhp := sReg 23

/-- Nominal output register `24` for `SubroutineCode.output`. -/
@[expose] noncomputable def outReg : Fin rWhp := sReg 24

/-- Output `Option ℕ` presence-tag register `25` (`0` = `none`, `1` = `some`). -/
@[expose] noncomputable def resTagReg : Fin rWhp := sReg 25

/-- Output `Option ℕ` value-payload register `26`. -/
@[expose] noncomputable def resValReg : Fin rWhp := sReg 26

/-- Register block `32..99` holding the 68 words of `WhpCoreParams` during `initFastCode`. -/
@[expose] noncomputable def coreParamReg (i : Fin 68) : Fin rWhp :=
  sReg ⟨32 + i.val, by omega⟩

@[simp] theorem val_coreParamReg (i : Fin 68) : (coreParamReg i).val = 32 + i.val := rfl

/-- Register block `32..131` holding the 100 encoded words of `WhpParams` during `opCode`. -/
@[expose] noncomputable def whpParamReg (i : Fin (WordEncoding.width WhpParams)) : Fin rWhp :=
  sReg ⟨32 + i.val, by
    have := i.isLt
    change i.val < 68 + (16 + 16) at this
    omega⟩

@[simp] theorem val_whpParamReg (i : Fin (WordEncoding.width WhpParams)) :
    (whpParamReg i).val = 32 + i.val := rfl

/-- Load `vals ⟨0, _⟩ .. vals ⟨k, _⟩` into `reg ⟨0, _⟩ .. reg ⟨k, _⟩` in `k + 1` `const`
instructions. -/
@[expose] noncomputable def loadVecUpTo {m : ℕ} (reg : Fin m → Fin rWhp) (vals : Fin m → ℕ) :
    (k : ℕ) → k < m → Code .exact rWhp
  | 0, hk => .op (.const (reg ⟨0, hk⟩) (vals ⟨0, hk⟩))
  | k + 1, hk =>
    .seq (loadVecUpTo reg vals k (by omega))
         (.op (.const (reg ⟨k + 1, hk⟩) (vals ⟨k + 1, hk⟩)))

private theorem size_loadVecUpTo {m : ℕ} (reg : Fin m → Fin rWhp) (vals : Fin m → ℕ)
    (k : ℕ) (hk : k < m) : (loadVecUpTo reg vals k hk).size = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (· + 1) (ih (Nat.lt_of_succ_lt hk))

/-- Load all 68 words of `mkWhpCoreParams c U V w n_max` into `coreParamReg` in 68 instructions. -/
@[expose] noncomputable def loadCoreParamsCode (c U V w n_max : ℕ) : Code .exact rWhp :=
  loadVecUpTo coreParamReg (mkWhpCoreParams c U V w n_max) 67 (by decide)

/-- Load all 100 encoded words of `mkWhpParams c U V w n_max` into `whpParamReg` in 100
instructions. -/
@[expose] noncomputable def loadWhpParamsCode (c U V w n_max : ℕ) : Code .exact rWhp :=
  loadVecUpTo whpParamReg (WordEncoding.encode (α := WhpParams) (mkWhpParams c U V w n_max))
    99 (by change 99 < 68 + (16 + 16); decide)

/-- Source register map `Fin.append coreParamReg ![baseReg]` for `initFastGenProg`. -/
@[expose] noncomputable def srcInit :
    Fin (WordEncoding.width (WhpCoreParams × ℕ)) → Fin rWhp :=
  Fin.append coreParamReg ![baseReg]

/-- Scratch register map for `initFastGenProg` at `132 + j.val`. -/
@[expose] noncomputable def tmpInit
    (j : Fin (0 + realizes_initFastGen.scratchSize + 1)) : Fin rWhp :=
  ⟨132 + j.val, by
    have := j.isLt
    dsimp only [rWhp, scratchWhp]
    omega⟩

@[simp] theorem val_tmpInit (j : Fin (0 + realizes_initFastGen.scratchSize + 1)) :
    (tmpInit j).val = 132 + j.val := rfl

/-- Emitted native code for `initFastGenProg`. -/
@[expose] noncomputable def initFastCode : Code .exact rWhp :=
  realizes_initFastGen.code frontierReg srcInit tmpInit

/-- Source register map for `whpStepPureGenProg` (`(((wp, base), opTag), (u_val, v_val))`). -/
@[expose] noncomputable def srcStep :
    Fin (WordEncoding.width (((WhpParams × ℕ) × ℕ) × (ℕ × ℕ))) → Fin rWhp :=
  Fin.append
    (Fin.append (Fin.append whpParamReg ![baseReg]) ![tagReg])
    (Fin.append ![argUReg] ![argVReg])

/-- Scratch and output register map for `whpStepPureGenProg`, placing outputs `0, 1` in
`resTagReg` (`25`) and `resValReg` (`26`) and scratch registers at `132 + j.val`. -/
@[expose] noncomputable def tmpStep
    (j : Fin (2 + realizes_whpStepPureGen.scratchSize + 1)) : Fin rWhp :=
  if j.val = 0 then resTagReg
  else if j.val = 1 then resValReg
  else ⟨132 + j.val, by
    have := j.isLt
    dsimp only [rWhp, scratchWhp]
    omega⟩

@[simp] theorem val_tmpStep (j : Fin (2 + realizes_whpStepPureGen.scratchSize + 1)) :
    (tmpStep j).val = if j.val = 0 then 25 else if j.val = 1 then 26 else 132 + j.val := by
  dsimp only [tmpStep]
  split_ifs <;> rfl

/-- Emitted native code for `whpStepPureGenProg`. -/
@[expose] noncomputable def stepCode : Code .exact rWhp :=
  realizes_whpStepPureGen.code frontierReg srcStep tmpStep

/-- Load `baseReg + off` into `sReg 0` (`resampleReg 0`) in 2 instructions. -/
@[expose] noncomputable def setResampleBaseCode (off : ℕ) : Code .exact rWhp :=
  .seq (.op (.const (sReg 0) off))
       (.op (.exactBin .add (sReg 0) baseReg (sReg 0)))

/-- Resample the bucket double-tabulation seed at `base + offHashBkt`. -/
@[expose] noncomputable def resampleBktCode (c U w n_max : ℕ) : Code .exact rWhp :=
  (BitPackedDoubleTabulation.resampleCode w (w0Whp U) (cTabWhp c) (dTabWhp c)
    (bCharWhp n_max) (bWhp n_max)).rename resampleReg

/-- Resample the fingerprint double-tabulation seed at `base + offHashFp c w n_max`. -/
@[expose] noncomputable def resampleFpCode (c U w n_max : ℕ) : Code .exact rWhp :=
  (BitPackedDoubleTabulation.resampleCode w (w0Whp U) (cTabWhp c) (dTabWhp c)
    (bCharWhp n_max) (fpBitsWhp n_max)).rename resampleReg

/-- Large-regime (`whpThreshold c ≤ n_max`) self-contained setup code: samples both
double-tabulation hash seeds into `[base + offHashBkt, base + offQuotWhp c w n_max)` and runs
`loadCoreParamsCode` followed by `initFastCode`. -/
@[expose] noncomputable def initLargeCode (c U V w n_max : ℕ) : Code .exact rWhp :=
  .seq
    (.seq
      (.seq (setResampleBaseCode offHashBkt) (resampleBktCode c U w n_max))
      (.seq (setResampleBaseCode (offHashFp c w n_max)) (resampleFpCode c U w n_max)))
    (.seq (loadCoreParamsCode c U V w n_max) initFastCode)

/-- Unified `initSetup` code across both `< whpThreshold c` (`.op (.const zeroReg 0)`, since zeroed
memory already represents `emptySmallState`) and `≥ whpThreshold c` (`initLargeCode`). -/
@[expose] noncomputable def initSetupCode (c U V w n_max : ℕ) : Code .exact rWhp :=
  if n_max < whpThreshold c then .op (.const zeroReg 0) else initLargeCode c U V w n_max

/-- Complete per-operation Word-RAM body: loads the 100 static `WhpParams` words into `whpParamReg`
and executes the compiled `stepCode` (`whpStepPureGenProg`). -/
@[expose] noncomputable def opCode (c U V w n_max : ℕ) : Code .exact rWhp :=
  .seq (loadWhpParamsCode c U V w n_max) stepCode

/-- Canonical `SubroutineCode` for the fixed-capacity high-probability succinct dynamic dictionary
on `rWhp` registers. -/
@[expose] noncomputable def subroutineCode (c U V w n_max : ℕ) :
    SubroutineCode .exact rWhp 0 where
  allocSpan :=
    .seq (.op (.copy baseReg frontierReg))
    (.seq (.op (.const curReg (whpSpace c U V w n_max)))
          (.op (.exactBin .add frontierReg frontierReg curReg)))
  initSetup := initSetupCode c U V w n_max
  code := opCode c U V w n_max
  frontierReg := frontierReg
  baseReg := baseReg
  initParams := Fin.elim0
  curReg := curReg
  zeroReg := zeroReg
  oneReg := oneReg
  incCur := .exactBin .add curReg curReg oneReg
  input r := decide (r = tagReg ∨ r = argUReg ∨ r = argVReg)
  output := outReg

/-- The operation and fresh initialization both emit instructions before the final halt. -/
theorem subroutineCode_size_pos (c U V w n_max : ℕ) :
    0 < (subroutineCode c U V w n_max).code.size ∧
      0 < (subroutineCode c U V w n_max).initFresh.size := by
  constructor
  · change 0 < (loadWhpParamsCode c U V w n_max).size + stepCode.size
    rw [loadWhpParamsCode, size_loadVecUpTo]
    exact Nat.add_pos_left (by decide : 0 < 100) _
  · exact Nat.add_pos_left (by decide : 0 < 3) _

/-! ## Section 2: Register Disjointness, Width Independence (`¬ReadsWidth`), and Cost Budgets -/

private theorem val_srcInit (i : Fin (WordEncoding.width (WhpCoreParams × ℕ))) :
    (srcInit i).val = 16 ∨ (32 ≤ (srcInit i).val ∧ (srcInit i).val < 100) := by
  dsimp only [srcInit]
  refine i.addCases (fun i₀ => ?_) (fun i₁ => ?_)
  · rw [Fin.append_left, val_coreParamReg]
    right
    omega
  · rw [Fin.append_right]
    fin_cases i₁
    left
    rfl

theorem tmpInit_injective : Function.Injective tmpInit := fun _ _ h => by
  have hv := (val_tmpInit _).symm.trans ((congrArg Fin.val h).trans (val_tmpInit _))
  exact Fin.ext (by omega)

theorem srcInit_ne_tmpInit (i : Fin (WordEncoding.width (WhpCoreParams × ℕ)))
    (j : Fin (0 + realizes_initFastGen.scratchSize + 1)) :
    srcInit i ≠ tmpInit j := fun h => by
  have hv := (congrArg Fin.val h).trans (val_tmpInit j)
  have hs := val_srcInit i
  omega

theorem tmpInit_ne_frontier (j : Fin (0 + realizes_initFastGen.scratchSize + 1)) :
    tmpInit j ≠ frontierReg := fun h => by
  have hv : (tmpInit j).val = 17 := congrArg Fin.val h
  rw [val_tmpInit] at hv
  omega

theorem srcInit_ne_frontier (i : Fin (WordEncoding.width (WhpCoreParams × ℕ))) :
    srcInit i ≠ frontierReg := fun h => by
  have hv : (srcInit i).val = 17 := congrArg Fin.val h
  have hs := val_srcInit i
  omega

private theorem val_srcStep
    (i : Fin (WordEncoding.width (((WhpParams × ℕ) × ℕ) × (ℕ × ℕ)))) :
    (srcStep i).val ∈ ({16, 21, 22, 23} : Set ℕ) ∨
      (32 ≤ (srcStep i).val ∧ (srcStep i).val < 132) := by
  dsimp only [srcStep]
  refine i.addCases (fun i₀ => ?_) (fun i₁ => ?_)
  · rw [Fin.append_left]
    refine i₀.addCases (fun j₀ => ?_) (fun j₁ => ?_)
    · rw [Fin.append_left]
      refine j₀.addCases (fun k₀ => ?_) (fun k₁ => ?_)
      · rw [Fin.append_left, val_whpParamReg]
        have hk := k₀.isLt
        change k₀.val < 68 + (16 + 16) at hk
        right
        omega
      · rw [Fin.append_right]
        fin_cases k₁
        left
        simp
    · rw [Fin.append_right]
      fin_cases j₁
      left
      simp
  · rw [Fin.append_right]
    refine i₁.addCases (fun j₀ => ?_) (fun j₁ => ?_)
    · rw [Fin.append_left]
      fin_cases j₀
      left
      simp
    · rw [Fin.append_right]
      fin_cases j₁
      left
      simp

theorem tmpStep_injective : Function.Injective tmpStep := by
  intro a b h
  have hv := congrArg Fin.val h
  rw [val_tmpStep, val_tmpStep] at hv
  split_ifs at hv <;> exact Fin.ext (by omega)

theorem srcStep_ne_tmpStep
    (i : Fin (WordEncoding.width (((WhpParams × ℕ) × ℕ) × (ℕ × ℕ))))
    (j : Fin (2 + realizes_whpStepPureGen.scratchSize + 1)) :
    srcStep i ≠ tmpStep j := fun h => by
  have hv := (congrArg Fin.val h).trans (val_tmpStep j)
  have hs := val_srcStep i
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
  split_ifs at hv <;> omega

theorem tmpStep_ne_frontier (j : Fin (2 + realizes_whpStepPureGen.scratchSize + 1)) :
    tmpStep j ≠ frontierReg := fun h => by
  have hv : (tmpStep j).val = 17 := congrArg Fin.val h
  rw [val_tmpStep] at hv
  split_ifs at hv <;> omega

theorem srcStep_ne_frontier
    (i : Fin (WordEncoding.width (((WhpParams × ℕ) × ℕ) × (ℕ × ℕ)))) :
    srcStep i ≠ frontierReg := fun h => by
  have hv : (srcStep i).val = 17 := congrArg Fin.val h
  have hs := val_srcStep i
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
  omega

private theorem not_readsWidth_loadVecUpTo {m : ℕ} (reg : Fin m → Fin rWhp) (vals : Fin m → ℕ)
    (k : ℕ) (hk : k < m) :
    ¬(loadVecUpTo reg vals k hk).ReadsWidth := by
  induction k with
  | zero => simp [loadVecUpTo, Code.ReadsWidth, Op.ReadsWidth]
  | succ k ih =>
    simp only [loadVecUpTo, Code.ReadsWidth, Op.ReadsWidth, or_false]
    exact ih (by omega)

private theorem not_readsWidth_initSetupCode (c U V w n_max : ℕ) :
    ¬(initSetupCode c U V w n_max).ReadsWidth := by
  unfold initSetupCode
  split_ifs
  · simp [Code.ReadsWidth, Op.ReadsWidth]
  · have hfast := (realizes_initFastGen.code_spec frontierReg srcInit tmpInit
      tmpInit_injective srcInit_ne_tmpInit tmpInit_ne_frontier srcInit_ne_frontier).1
    have hload := not_readsWidth_loadVecUpTo coreParamReg (mkWhpCoreParams c U V w n_max) 67
      (by decide)
    simp [initLargeCode, setResampleBaseCode, resampleBktCode, resampleFpCode,
      loadCoreParamsCode, initFastCode, Code.ReadsWidth, Code.readsWidth_rename,
      Op.ReadsWidth, Op.exactBin, BitPackedDoubleTabulation.not_readsWidth_resampleCode, hload,
      hfast]

private theorem not_readsWidth_opCode (c U V w n_max : ℕ) :
    ¬(opCode c U V w n_max).ReadsWidth := by
  have hstep := (realizes_whpStepPureGen.code_spec frontierReg srcStep tmpStep
    tmpStep_injective srcStep_ne_tmpStep tmpStep_ne_frontier srcStep_ne_frontier).1
  have hload := not_readsWidth_loadVecUpTo whpParamReg
    (WordEncoding.encode (α := WhpParams) (mkWhpParams c U V w n_max)) 99
    (by change 99 < 68 + (16 + 16); decide)
  simp only [opCode, loadWhpParamsCode, stepCode, Code.ReadsWidth]
  exact not_or.mpr ⟨hload, hstep⟩

/-- Width independence (`¬ReadsWidth`) of all emitted programs in `subroutineCode c U V w n_max`:
none of `initFresh`, `initClear`, or `code` inspects the ambient word width `w`. -/
theorem not_readsWidth_subroutineCode (c U V w n_max : ℕ) :
    ¬(subroutineCode c U V w n_max).initFresh.ReadsWidth ∧
    ¬(subroutineCode c U V w n_max).initClear.ReadsWidth ∧
    ¬(subroutineCode c U V w n_max).code.ReadsWidth := by
  simp [SubroutineCode.initFresh, SubroutineCode.initClear, SubroutineCode.zeroFillCode,
    subroutineCode, Code.ReadsWidth, Op.ReadsWidth, Op.exactBin,
    not_readsWidth_initSetupCode, not_readsWidth_opCode]

/-- `c`-only deterministic worst-case instruction budget for a single dictionary operation
(`100` parameter-load instructions plus the `Realizes` instruction budget for
`whpFastBranchCost c`). -/
@[expose] noncomputable def worstCaseTimeWhp (c : ℕ) : ℕ :=
  100 + realizes_whpStepPureGen.factor * (whpFastBranchCost c + 1)

/-- Deterministic worst-case instruction budget for `initSetupCode c U V w n_max`. -/
@[expose] noncomputable def initSetupSteps (c w n_max : ℕ) : ℕ :=
  if n_max < whpThreshold c then 1
  else
    2 + BitPackedDoubleTabulation.resampleSteps w (cTabWhp c) (dTabWhp c)
          (bCharWhp n_max) (bWhp n_max) +
    2 + BitPackedDoubleTabulation.resampleSteps w (cTabWhp c) (dTabWhp c)
          (bCharWhp n_max) (fpBitsWhp n_max) +
    68 + realizes_initFastGen.factor * (initFastCostWhp n_max + 1)

/-- Worst-case random word draws (`unifFin`) made by `initSetupCode c U V w n_max`. -/
@[expose] def initSetupRandCalls (c w n_max : ℕ) : ℕ :=
  if n_max < whpThreshold c then 0
  else
    (1 + (BitPackedDoubleTabulation.topWords w (cTabWhp c) (dTabWhp c) (bCharWhp n_max) +
          BitPackedDoubleTabulation.botWords w (dTabWhp c) (bCharWhp n_max) (bWhp n_max))) +
    (1 + (BitPackedDoubleTabulation.topWords w (cTabWhp c) (dTabWhp c) (bCharWhp n_max) +
          BitPackedDoubleTabulation.botWords w (dTabWhp c) (bCharWhp n_max) (fpBitsWhp n_max)))

/-- Parameter-free slope on `n_max` in `initTime_impl_le`. -/
@[expose] noncomputable def initTimeLinearFactor : ℕ :=
  8 * realizes_initFastGen.factor + 20

/-- Parameter-free additive constant in `initTime_impl_le`. -/
@[expose] noncomputable def initTimeLinearConst : ℕ :=
  6 * realizes_initFastGen.factor + 135

/-! ## Section 3: Representation Invariants and ABI Conventions -/

/-- Trajectory-coupled representation invariant at `base` for oblivious operation history `ops`,
seed `θ : SeedWhp c U n_max`, abstract dictionary state `s_abs`, and machine state `x`. -/
@[expose] def GhostRep (c U V w n_max base : ℕ) (ops : List (Dynamic.Op U))
    (θ : SeedWhp c U n_max) (s_abs : Dictionary.State U) (x : Data rWhp) : Prop :=
  x.Bounded w ∧
  x.regs baseReg = base ∧
  x.regs frontierReg = base + whpSpace c U V w n_max ∧
  WhpMemRep base c U V w n_max θ (whpRunPure c U n_max θ ops) x.mem ∧
  ValidWhpState c U V n_max θ (whpRunPure c U n_max θ ops) s_abs ∧
  s_abs = ((Dynamic.spec U V n_max).run (Dictionary.empty U) ops).1 ∧
  (Dynamic.spec U V n_max).ValidHistory (Dictionary.empty U) ops

/-- Existential state-level representation invariant exposed by `(impl ...).rep`. -/
@[expose] def Rep (c U V w n_max base : ℕ) (θ : SeedWhp c U n_max)
    (s_abs : Dictionary.State U) (x : Data rWhp) : Prop :=
  ∃ ops : List (Dynamic.Op U), GhostRep c U V w n_max base ops θ s_abs x

/-- Standalone register encoding for `Dynamic.Op U` matching `encodeOpWhp`:
* `.query u`: `tagReg = 0`, `argUReg = u.val`, `argVReg = 0`
* `.insert u v`: `tagReg = 1`, `argUReg = u.val`, `argVReg = v`
* `.delete u`: `tagReg = 2`, `argUReg = u.val`, `argVReg = 0` -/
@[expose] noncomputable def encode {U : ℕ} : Dynamic.Op U → Fin rWhp → ℕ
  | .query u, r =>
    if r = tagReg then 0
    else if r = argUReg then u.val
    else 0
  | .insert u v, r =>
    if r = tagReg then 1
    else if r = argUReg then u.val
    else if r = argVReg then v
    else 0
  | .delete u, r =>
    if r = tagReg then 2
    else if r = argUReg then u.val
    else 0

/-- Argument-matching predicate tying `(tagReg, (argUReg, argVReg))` to `encodeOpWhp o`. -/
@[expose] noncomputable def argMatch {U : ℕ} (o : Dynamic.Op U) (regs : Fin rWhp → ℕ) : Prop :=
  encodeOpWhp o = (regs tagReg, (regs argUReg, regs argVReg))

/-- Output decoder reading `Option ℕ` from `(resTagReg, resValReg)` for `.query` and `()` for
`.insert`/`.delete`. -/
@[expose] noncomputable def decode {U : ℕ} :
    (o : Dynamic.Op U) → (Fin rWhp → ℕ) → Option o.Result
  | .query _, regs =>
    if regs resTagReg = 0 then some none
    else some (some (regs resValReg))
  | .insert _ _, _ => some ()
  | .delete _, _ => some ()

@[simp] theorem input_tagReg (c U V w n_max : ℕ) :
    (subroutineCode c U V w n_max).input tagReg = true :=
  decide_eq_true (Or.inl rfl)

@[simp] theorem input_argUReg (c U V w n_max : ℕ) :
    (subroutineCode c U V w n_max).input argUReg = true :=
  decide_eq_true (Or.inr (Or.inl rfl))

@[simp] theorem input_argVReg (c U V w n_max : ℕ) :
    (subroutineCode c U V w n_max).input argVReg = true :=
  decide_eq_true (Or.inr (Or.inr rfl))

theorem input_sReg_eq_false {c U V w n_max : ℕ} {i : Fin 132}
    (h1 : i ≠ 21) (h2 : i ≠ 22) (h3 : i ≠ 23) :
    (subroutineCode c U V w n_max).input (sReg i) = false := by
  simp only [subroutineCode, sReg_inj, h1, h2, h3, or_self, decide_false]

/-- Output registers `resTagReg` and `resValReg` are disjoint from `subroutineCode.input`. -/
@[simp] theorem input_resRegs_eq_false (c U V w n_max : ℕ) :
    (subroutineCode c U V w n_max).input resTagReg = false ∧
    (subroutineCode c U V w n_max).input resValReg = false :=
  ⟨input_sReg_eq_false (by decide) (by decide) (by decide),
   input_sReg_eq_false (by decide) (by decide) (by decide)⟩

theorem thirtyTwo_le_whpSpace (c U V w n_max : ℕ) :
    32 ≤ whpSpace c U V w n_max := by
  unfold whpSpace
  split_ifs <;> wram_omega

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
