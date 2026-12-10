/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Computability.WordRAM.WordSize.Compile
import CslibFrontier.Computability.WordRAM.WordSize.Standalone
import CslibFrontier.Computability.WordRAM.MapOp

/-!
# Plain-import regression witnesses for Word-RAM word-size simulation

Exercises the public surface of `CslibFrontier.Computability.WordRAM.WordSize.Compile` and
`CslibFrontier.Computability.WordRAM.WordSize.Standalone` without `import all`: growing
(`w₁ = 3 → w₂ = 4`), equal (`w₁ = w₂`), zero-width (`w₁ = 0`), and shrinking (`w₁ = 5 → w₂ = 3`)
compilation; `load`/`store` on both single-register and multi-limb paths; `Op.width` returning `w₁`
instead of `w₂`; `Basis.standard` truncating subtraction underflow and division by zero; flat
`Program` compilation with a jump at tight `1 + packedWords 4 5 3 = 8 = 2 ^ 3`,
`programMapSimulates` transport, and output saturation (`v = 20 ≥ 8`); resizable `compileRCode`
growing and shrinking; `compileRCodeSingle` native `RCode.rand` with a nonzero bound (`regs 0 = 5`);
`standalonePackedCode` and `compileBakeWidthCode` decode; `extractOutputCode`; `packInputCode`;
and negative `NextBounded`, `ExecutesBounded`, and `RCode.IsRandFree` boundaries.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.WordRAMWordSizeCompile

open Cslib.WordRAM
open Cslib.WordRAM.Multiword
open Cslib.WordRAM.Resizable
open Cslib.WordRAM.WordSize

private def zeroData (r : ℕ) : Data r := ⟨fun _ => 0, fun _ => 0⟩

private def initSingle (r base w₁ : ℕ) : Data (singleRegs r) :=
  ((zeroData (singleRegs r)).set (singleBaseReg r) base).set (singleWidthReg r) w₁

private def initMulti (r d base w₁ : ℕ) : Data (multiRegs r d) :=
  ((zeroData (multiRegs r d)).set (multiBaseReg r d) base).set (multiWidthReg r d) w₁

private def initBidir (r C base w₁ : ℕ) : Data (bidirRegs r C) :=
  ((zeroData (bidirRegs r C)).set (Fin.castAdd r (multiBaseReg r (3 * C))) base).set
    (Fin.castAdd r (multiWidthReg r (3 * C))) w₁

private def initRBidir (w₁ : ℕ) : RData (rBidirRegs 1 2) :=
  let baseT := initBidir 1 2 1 w₁
  ⟨fun k => if hk : k.val < bidirRegs 1 2 then baseT.regs ⟨k.val, hk⟩ else 0, fun _ => 0, 1⟩

private theorem zero_singleRel {r base S w₁ w₂ : ℕ} (hw₂ : 0 < w₂) (hb : base < 2 ^ w₂)
    (hw : w₁ < 2 ^ w₂) : SingleRel r base S w₁ w₂ (zeroData r) (initSingle r base w₁) := by
  refine ⟨⟨fun i => ?_, fun _ => Nat.two_pow_pos _⟩, fun _ => Nat.two_pow_pos _, ?_,
    by simp [initSingle], fun i => ?_, packedMem_zero hw₂ fun _ _ _ => rfl⟩
  · dsimp only [initSingle, zeroData, Data.set_regs, Function.update]
    split_ifs <;> simp_all [Fits]
  · simp [initSingle, singleBaseReg, singleWidthReg, Fin.ext_iff]
  · have := i.isLt
    have h1 : singleReg r i ≠ singleWidthReg r := fun h => by
      have : i.val = r + 1 := congrArg Fin.val h; omega
    have h2 : singleReg r i ≠ singleBaseReg r := fun h => by
      have : i.val = r := congrArg Fin.val h; omega
    simp [initSingle, zeroData, h1, h2]

private theorem zero_multiRel {r d base S w₁ w₂ : ℕ} (hw₂ : 0 < w₂) (hb : base < 2 ^ w₂)
    (hw : w₁ < 2 ^ w₂) :
    MultiRel r d base S w₁ w₂ (zeroData r) (initMulti r d base w₁) where
  tgt_bounded := by
    refine ⟨fun i => ?_, fun _ => Nat.two_pow_pos _⟩
    dsimp only [initMulti, zeroData, Data.set_regs, Function.update]
    split_ifs <;> simp_all [Fits]
  src_regs_lt _ := Nat.two_pow_pos _
  base_eq := by
    have hne : multiBaseReg r d ≠ multiWidthReg r d := fun h => by
      have : r * d = r * d + 1 := congrArg Fin.val h; omega
    simp [initMulti, hne]
  width_eq := by simp [initMulti]
  limbs_bounded i a ha := by
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
    have hlt : i.val * d + k.val < r * d := by
      have := Nat.mul_le_mul_right d i.isLt; rw [Nat.add_one_mul] at this; omega
    have h1 : multiLimb r d i k ≠ multiWidthReg r d := fun h => by
      have : i.val * d + k.val = r * d + 1 := congrArg Fin.val h; omega
    have h2 : multiLimb r d i k ≠ multiBaseReg r d := fun h => by
      have : i.val * d + k.val = r * d := congrArg Fin.val h; omega
    simp [initMulti, zeroData, h1, h2, Multiword.radix]
  reg_eq i := by
    refine value_eq_zero_of_forall fun a ha => ?_
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
    have hlt : i.val * d + k.val < r * d := by
      have := Nat.mul_le_mul_right d i.isLt; rw [Nat.add_one_mul] at this; omega
    have h1 : multiLimb r d i k ≠ multiWidthReg r d := fun h => by
      have : i.val * d + k.val = r * d + 1 := congrArg Fin.val h; omega
    have h2 : multiLimb r d i k ≠ multiBaseReg r d := fun h => by
      have : i.val * d + k.val = r * d := congrArg Fin.val h; omega
    simp [initMulti, zeroData, h1, h2]
  packed := packedMem_zero hw₂ fun _ _ _ => rfl

private theorem zero_bidirBounded {r C base w₁ w₂ : ℕ} (hb : base < 2 ^ w₂) (hw : w₁ < 2 ^ w₂) :
    (initBidir r C base w₁).Bounded w₂ := by
  refine ⟨fun i => ?_, fun _ => Nat.two_pow_pos _⟩
  dsimp only [initBidir, zeroData, Data.set_regs, Function.update]
  split_ifs <;> simp_all [Fits]

private theorem zero_bidirRel {r C base S w₁ w₂ : ℕ} (hw₂ : 0 < w₂) (hb : base < 2 ^ w₂)
    (hw : w₁ < 2 ^ w₂) :
    MultiRel r (3 * C) base S w₁ w₂ (zeroData r)
      ((initBidir r C base w₁).comap (Fin.castAdd r)) := by
  have hc : (initBidir r C base w₁).comap (Fin.castAdd r) = initMulti r (3 * C) base w₁ := by
    refine Data.ext (funext fun k => ?_) rfl
    simp only [initBidir, initMulti, Data.comap_regs, Data.set_regs]
    by_cases h1 : k = multiWidthReg r (3 * C)
    · subst h1; simp
    · by_cases h2 : k = multiBaseReg r (3 * C)
      · subst h2; simp [h1]
      · rw [Function.update_of_ne (fun h => h1 (Fin.castAdd_injective _ _ h)),
          Function.update_of_ne (fun h => h2 (Fin.castAdd_injective _ _ h)),
          Function.update_of_ne h1, Function.update_of_ne h2]
        rfl
  exact hc ▸ zero_multiRel hw₂ hb hw

private def storeLoadProg : Code (wordBasis true) 2 :=
  .seq (.op (.const 0 1)) <|
  .seq (.op (.const 1 6)) <|
  .seq (.op (.store 0 1)) <|
  .op (.load 0 0)

private theorem storeLoad_src {w₁ : ℕ} (hw₁ : 3 ≤ w₁) :
    ∃ src', ExecBoundedExact (B := wordBasis true) w₁ 2 storeLoadProg (zeroData 2) src' 4 ∧
      src'.regs 0 = 6 := by
  have h1f : Fits w₁ 1 := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right Nat.two_pos hw₁)
  have h6f : Fits w₁ 6 := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right Nat.two_pos hw₁)
  let s1 := (zeroData 2).set 0 1
  let s2 := s1.set 1 6
  let s3 := s2.write 1 6
  let s4 := s3.set 0 6
  have h1 : ExecBoundedExact (B := wordBasis true) w₁ 2 (.op (.const 0 1)) (zeroData 2) s1 1 :=
    .op trivial (by simp [Op.eval, Data.put, h1f, s1])
  have h2 : ExecBoundedExact (B := wordBasis true) w₁ 2 (.op (.const 1 6)) s1 s2 1 :=
    .op trivial (by simp [Op.eval, Data.put, h6f, s2])
  have h3 : ExecBoundedExact (B := wordBasis true) w₁ 2 (.op (.store 0 1)) s2 s3 1 :=
    .op (by simp [Op.BoundedAccess, s2, s1]) (by simp [Op.eval, s3, s2, s1])
  have h4 : ExecBoundedExact (B := wordBasis true) w₁ 2 (.op (.load 0 0)) s3 s4 1 :=
    .op (by simp [Op.BoundedAccess, s3, s2, s1]) (by simp [Op.eval, s4, s3, s2, s1])
  exact ⟨s4, h1.seq (h2.seq (h3.seq h4)), by simp [s4]⟩

example :
    ∃ y, ExecBounded 4 (1 + packedWords 2 3 4) (compileCodeSingle true storeLoadProg)
        (initSingle 2 1 3) y (singleStepFactor * 4) ∧
      y.regs (singleReg 2 0) = 6 := by
  obtain ⟨src', hsrc, hreg⟩ := storeLoad_src (w₁ := 3) le_rfl
  obtain ⟨y, hy, hry, _⟩ := compileCodeSingle_execBounded (base := 1) (w₁ := 3) (w₂ := 4)
    (by omega) (by omega) (by decide) (zero_singleRel (by omega) (by omega) (by omega)) hsrc
  exact ⟨y, hy, (hry.reg_eq 0).trans hreg⟩

example :
    ∃ y, ExecBounded 3 (1 + packedWords 2 5 3) (compileCodeMulti true 2 storeLoadProg)
        (initMulti 2 6 1 5) y (multiStepFactor 2 (maxConstBits storeLoadProg) * 4) ∧
      value (radix 3) y (multiLimbList 2 6 0) = 6 := by
  obtain ⟨src', hsrc, hreg⟩ := storeLoad_src (w₁ := 5) (by omega)
  obtain ⟨y, hy, hry, _⟩ := compileCodeMulti_execBounded (C := 2) (base := 1) (w₁ := 5) (w₂ := 3)
    (by omega) (by omega) (by decide) (zero_multiRel (by omega) (by omega) (by omega)) hsrc
  exact ⟨y, hy, (hry.reg_eq 0).trans hreg⟩

private def widthAndArithExact : Code (wordBasis true) 2 :=
  .seq (.op (.alu .width 0 Fin.elim0)) <|
  .seq (.op (.const 1 20)) <|
  .op (.alu (.bin .add) 0 ![0, 1])

example :
    ∃ y, ExecBounded 3 (1 + packedWords 1 5 3)
        ((compileCodeMulti true 2 widthAndArithExact).mapSimulates .exactStandard)
        (initMulti 2 6 1 5) y (multiStepFactor 2 (maxConstBits widthAndArithExact) * 3) ∧
      value (radix 3) y (multiLimbList 2 6 0) = 25 := by
  let s1 := (zeroData 2).set 0 5
  let s2 := s1.set 1 20
  let s3 := s2.set 0 25
  have h1 : ExecBoundedExact (B := wordBasis true) 5 1 (.op (.alu .width 0 Fin.elim0))
      (zeroData 2) s1 1 :=
    .op trivial (by simp [Op.eval, wordBasis, Basis.exact, Data.put, Fits, s1])
  have h2 : ExecBoundedExact (B := wordBasis true) 5 1 (.op (.const 1 20)) s1 s2 1 :=
    .op trivial (by simp [Op.eval, Data.put, Fits, s2])
  have h3 : ExecBoundedExact (B := wordBasis true) 5 1 (.op (.alu (.bin .add) 0 ![0, 1])) s2 s3 1 :=
    .op trivial (by
      simp [Op.eval, wordBasis, Basis.exact, BinOp.evalExact, Data.put, Fits, s3, s2, s1])
  obtain ⟨y, hy, hry, _⟩ := compileCodeMulti_execBounded (C := 2) (base := 1) (S := 1) (w₁ := 5)
    (w₂ := 3) (by omega) (by omega) (by decide) (zero_multiRel (by omega) (by omega) (by omega))
    (h1.seq (h2.seq h3))
  exact ⟨y, hy.mapSimulates .exactStandard, (hry.reg_eq 0).trans (by simp [s3])⟩

private def standardEdgeProg : Code (wordBasis false) 2 :=
  .seq (.op (.const 0 2)) <|
  .seq (.op (.const 1 5)) <|
  .seq (.op (.alu (.bin .sub) 0 ![0, 1])) <|
  .seq (.op (.const 1 7)) <|
  .op (.alu (.bin .div) 1 ![1, 0])

example :
    ∃ y, ExecBounded 3 (1 + packedWords 1 5 3) (compileCode false 2 standardEdgeProg)
        (initBidir 2 2 1 5) y (multiStepFactor 2 (maxConstBits standardEdgeProg) * 5 + 2) ∧
      value (radix 3) (y.comap (Fin.castAdd 2)) (multiLimbList 2 6 0) = 0 ∧
      value (radix 3) (y.comap (Fin.castAdd 2)) (multiLimbList 2 6 1) = 0 ∧
      y.mem 0 = 0 := by
  let s1 := (zeroData 2).set 0 2
  let s2 := s1.set 1 5
  let s3 := s2.set 0 0
  let s4 := s3.set 1 7
  let s5 := s4.set 1 0
  have h1 : ExecBoundedExact (B := wordBasis false) 5 1 (.op (.const 0 2)) (zeroData 2) s1 1 :=
    .op trivial (by simp [Op.eval, Data.put, Fits, s1])
  have h2 : ExecBoundedExact (B := wordBasis false) 5 1 (.op (.const 1 5)) s1 s2 1 :=
    .op trivial (by simp [Op.eval, Data.put, Fits, s2])
  have h3 : ExecBoundedExact (B := wordBasis false) 5 1 (.op (.alu (.bin .sub) 0 ![0, 1]))
      s2 s3 1 :=
    .op trivial (by
      simp [Op.eval, wordBasis, Basis.standard, BinOp.eval, Data.put, Fits, s3, s2, s1])
  have h4 : ExecBoundedExact (B := wordBasis false) 5 1 (.op (.const 1 7)) s3 s4 1 :=
    .op trivial (by simp [Op.eval, Data.put, Fits, s4])
  have h5 : ExecBoundedExact (B := wordBasis false) 5 1 (.op (.alu (.bin .div) 1 ![1, 0]))
      s4 s5 1 :=
    .op trivial (by
      simp [Op.eval, wordBasis, Basis.standard, BinOp.eval, Data.put, Fits, s5, s4, s3])
  have hs := h1.seq (h2.seq (h3.seq (h4.seq h5)))
  obtain ⟨y, hy, _, hry, hm⟩ := compileCode_execBounded (C := 2) (base := 1) (S := 1) (w₁ := 5)
    (w₂ := 3) (by omega) (by omega) (by decide) (zero_bidirBounded (by omega) (by omega))
    (zero_bidirRel (by omega) (by omega) (by omega)) hs
  exact ⟨y, hy, (hry.reg_eq 0).trans (by simp [s5, s4, s3]),
    (hry.reg_eq 1).trans (by simp [s5]), hm 0 Nat.zero_lt_one⟩

example :
    ∃ y z, ExecBounded 4 (1 + packedWords 2 3 4) (compileCode true 2 storeLoadProg)
        (initBidir 2 2 1 3) y (singleStepFactor * 4 + 2 * (13 * 6 + 25) + 3) ∧
      ExecWithin 4 (extractOutputCode 2 2 0) (y.comap (Fin.castAdd 2)) z (30 * 2 + 16) ∧
      z.regs (flatOutReg 2 2) = 6 := by
  obtain ⟨src', hsrc, hreg⟩ := storeLoad_src (w₁ := 3) le_rfl
  obtain ⟨y, hy, _, hry, _⟩ := compileCode_execBounded (C := 2) (base := 1) (S := 2) (w₁ := 3)
    (w₂ := 4) (by omega) (by omega) (by decide) (zero_bidirBounded (by omega) (by omega))
    (zero_bidirRel (by omega) (by omega) (by omega)) hsrc
  obtain ⟨z, hz, hzout, _⟩ := extractOutputCode_exec (by omega) 0 hry
  exact ⟨y, z, hy, hz, hzout.trans (by rw [hreg]; rfl)⟩

example :
    (∃ y, ExecBounded 3 (1 + packedWords 1 3 3) (compileCode true 2 (.op (.const 0 5)))
        (initBidir 1 2 1 3) y (singleStepFactor * 1 + (13 * 6 + 25) + 3) ∧
      value (radix 3) (y.comap (Fin.castAdd 1)) (multiLimbList 1 6 0) = 5) ∧
    (∃ y, ExecBounded 3 (1 + packedWords 1 0 3) (compileCode true 2 (.op (.const 0 0)))
        (initBidir 1 2 1 0) y (singleStepFactor * 1 + (13 * 6 + 25) + 3) ∧
      value (radix 3) (y.comap (Fin.castAdd 1)) (multiLimbList 1 6 0) = 0) := by
  have h1 : ExecBoundedExact (B := wordBasis true) 3 1 (.op (.const 0 5)) (zeroData 1)
      ((zeroData 1).set 0 5) 1 := .op trivial (by simp [Op.eval, Data.put, Fits])
  have h2 : ExecBoundedExact (B := wordBasis true) 0 1 (.op (.const 0 0)) (zeroData 1)
      ((zeroData 1).set 0 0) 1 := .op trivial (by simp [Op.eval, Data.put, Fits])
  obtain ⟨y₁, hy₁, _, hry₁, _⟩ := compileCode_execBounded (C := 2) (base := 1) (S := 1) (w₁ := 3)
    (w₂ := 3) (by omega) (by omega) (by decide) (zero_bidirBounded (by omega) (by omega))
    (zero_bidirRel (by omega) (by omega) (by omega)) h1
  obtain ⟨y₂, hy₂, _, hry₂, _⟩ := compileCode_execBounded (C := 2) (base := 1) (S := 1) (w₁ := 0)
    (w₂ := 3) (by omega) (by omega) (by decide) (zero_bidirBounded (by omega) (by omega))
    (zero_bidirRel (by omega) (by omega) (by omega)) h2
  exact ⟨⟨y₁, by simpa using hy₁, hry₁.reg_eq 0⟩, ⟨y₂, by simpa using hy₂, hry₂.reg_eq 0⟩⟩

private def flatJumpProg : Program (wordBasis true) 1 :=
  [.op (.const 0 3), .op (.store 0 0), .jump 4, .op (.const 0 1), .halt 0]

example :
    ∃ m ≤ multiStepFactor 2 (programMaxConstBits flatJumpProg) * 4 + 30 * 2 + 18,
      ExecutesBounded 3 (1 + packedWords 4 5 3)
        (programMapSimulates .exactStandard (compileProgram true 2 flatJumpProg))
        ⟨0, initMulti 1 6 1 5⟩ 3 m := by
  let s1 := (zeroData 1).set 0 3
  let s2 := s1.write 3 3
  have h1 : NextBounded 5 4 flatJumpProg ⟨0, zeroData 1⟩ ⟨1, s1⟩ :=
    ⟨by simp [Next, step, flatJumpProg, Op.eval, Data.put, Fits, s1], fun _ ho => by
      simp only [flatJumpProg, List.getElem?_cons_zero, Option.some.injEq, Instr.op.injEq] at ho
      subst ho; trivial⟩
  have h2 : NextBounded 5 4 flatJumpProg ⟨1, s1⟩ ⟨2, s2⟩ :=
    ⟨by simp [Next, step, flatJumpProg, Op.eval, s1, s2], fun _ ho => by
      simp only [flatJumpProg, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Instr.op.injEq] at ho
      subst ho; simp [Op.BoundedAccess, s1]⟩
  have h3 : NextBounded 5 4 flatJumpProg ⟨2, s2⟩ ⟨4, s2⟩ :=
    ⟨by simp [Next, step, flatJumpProg], fun _ ho => by simp [flatJumpProg] at ho⟩
  have hex : ExecutesBounded 5 4 flatJumpProg ⟨0, zeroData 1⟩ 3 4 :=
    ⟨⟨4, s2⟩, 3, ((Relation.RelatesInSteps.single h1).trans (.single h2)).trans (.single h3),
      by simp [step, flatJumpProg, s2, s1], rfl⟩
  obtain ⟨m, hm, hrun⟩ := compileProgram_executesBounded_of_lt (C := 2) (base := 1) (w₁ := 5)
    (w₂ := 3) (by omega) (by omega) (by decide) (by omega)
    (zero_multiRel (by omega) (by omega) (by omega)) hex
  exact ⟨m, hm, hrun.mapSimulates .exactStandard⟩

example :
    let p : Program (wordBasis true) 1 := [.op (.const 0 20), .halt 0]
    ∃ tFin m, ExecutesBounded 3 (1 + packedWords 1 5 3) (compileProgram true 2 p)
        ⟨0, initMulti 1 6 1 5⟩ 7 (m + 1) ∧
      step 3 (compileProgram true 2 p) tFin = .halt 7 ∧
      value (radix 3) tFin.data (flatOutLimbs 1 2) = 20 := by
  intro p
  have h1 : NextBounded 5 1 p ⟨0, zeroData 1⟩ ⟨1, (zeroData 1).set 0 20⟩ :=
    ⟨by simp [Next, step, p, Op.eval, Data.put, Fits], fun _ ho => by
      simp only [p, List.getElem?_cons_zero, Option.some.injEq, Instr.op.injEq] at ho
      subst ho; trivial⟩
  have hex : ExecutesBounded 5 1 p ⟨0, zeroData 1⟩ 20 2 :=
    ⟨⟨1, (zeroData 1).set 0 20⟩, 1, .single h1, by simp [step, p], rfl⟩
  obtain ⟨tFin, m, _, _, hst, hrun, _, hval, _⟩ :=
    compileProgram_executesBounded (C := 2) (base := 1) (w₁ := 5) (w₂ := 3) (by omega) (by omega)
      (by decide) (zero_multiRel (by omega) (by omega) (by omega)) hex
  exact ⟨tFin, m, by simpa using hrun, by simpa using hst, hval⟩

private def growShrinkRProg : RCode (wordBasis true) 1 :=
  .seq (.grow 0) .shrink

private theorem initRBidir_setup {w₁ w₂ : ℕ} (hw₁_pos : 1 ≤ w₁) (hw₂ : 2 ≤ w₂)
    (hw₁ : w₁ < 2 ^ w₂) :
    let src0 : RData 1 := ⟨fun _ => 0, fun _ => 0, 0⟩
    (initRBidir w₁).Bounded w₂ ∧
      RMultiRel 1 6 1 w₁ w₂ src0 ((initRBidir w₁).comap (rBidirMultiMap 1 2)) ∧
      RDemonicExec (B := wordBasis true) w₁ 1 growShrinkRProg src0 2
        (fun s => s.frontier = 0 ∧ s.regs 0 = 0) := by
  have h1w₂ : 1 < 2 ^ w₂ := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right Nat.two_pos hw₂)
  have htb : (initRBidir w₁).Bounded w₂ :=
    ⟨⟨fun k => by
        dsimp only [initRBidir, RData.toData]
        split_ifs with hk
        · exact (zero_bidirBounded (base := 1) (w₁ := w₁) (w₂ := w₂) h1w₂ hw₁).1 ⟨k.val, hk⟩
        · exact Nat.two_pow_pos _,
      fun _ => Nat.two_pow_pos _⟩, h1w₂, fun _ _ => rfl⟩
  have hcomap : ((initRBidir w₁).comap (rBidirMultiMap 1 2)).toData.comap (Fin.castAdd 1) =
      (initBidir 1 2 1 w₁).comap (Fin.castAdd 1) := by
    refine Data.ext (funext fun k => ?_) rfl
    have hk : k.val < bidirRegs 1 2 := by have := k.isLt; dsimp [bidirRegs] at this ⊢; omega
    dsimp only [RData.comap, Data.comap, RData.toData, initRBidir, rBidirMultiMap,
      Function.comp_apply, Fin.castAdd, Fin.castLE]
    split_ifs <;> first | rfl | omega
  have hfit1 : Fits w₁ 1 := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right Nat.two_pos hw₁_pos)
  exact ⟨htb,
    ⟨⟨⟨fun _ => Nat.two_pow_pos _, fun _ => Nat.two_pow_pos _⟩, Nat.two_pow_pos _, fun _ _ => rfl⟩,
      htb.comap _, hcomap ▸ zero_bidirRel (r := 1) (C := 2) (S := 0) (by omega) h1w₂ hw₁,
      by simp [initRBidir, packedWords]; omega,
      by simp [initRBidir, rBidirMultiMap, rMultiSizeReg, rMultiRegs, bidirRegs, multiRegs,
        multiScratchCount]⟩,
    by
      have hgrow : RDemonicExec (B := wordBasis true) (r := 1) w₁ 1 (.grow 0)
          ⟨fun _ => 0, fun _ => 0, 0⟩ 1 (fun s => s.frontier = 1 ∧ s.regs 0 = 0) :=
        RDemonicExec.grow le_rfl hfit1 fun _ _ => ⟨rfl, by simp⟩
      exact hgrow.seq fun _ ⟨hf, hr⟩ =>
        RDemonicExec.shrink (by omega) (by omega) ⟨by dsimp; omega, hr⟩⟩

example :
    RDemonicExec 3 (1 + packedWords 1 5 3) (compileRCode true 2 growShrinkRProg) (initRBidir 5)
      (multiStepFactor 2 (rMaxConstBits growShrinkRProg) * 2 + 2)
      fun y => y.frontier = 1 ∧
        value (radix 3) ((y.comap (rBidirMultiMap 1 2)).toData.comap (Fin.castAdd 1))
          (multiLimbList 1 6 0) = 0 := by
  obtain ⟨htb, hrel, hsrc⟩ := initRBidir_setup (w₁ := 5) (w₂ := 3) (by omega) (by omega) (by omega)
  exact (compileRCode_exec (C := 2) (base := 1) (S_peak := 1) (w₁ := 5) (w₂ := 3) (by omega)
    (by omega) (by simp [Fits, packedWords]) (by decide) htb hrel hsrc).mono le_rfl
    fun _ ⟨_, ⟨hsf, hsr⟩, _, hyr, _⟩ => ⟨hyr.frontier_eq.trans (by simp [hsf, packedWords]),
      (hyr.data_rel.reg_eq 0).trans hsr⟩

example :
    RDemonicExec 4 (1 + packedWords 1 3 4) (compileRCode true 2 growShrinkRProg) (initRBidir 3)
      (rSingleStepFactor * 2 + (13 * 6 + 25) + 3) (fun y => y.frontier = 1) := by
  obtain ⟨htb, hrel, hsrc⟩ := initRBidir_setup (w₁ := 3) (w₂ := 4) (by omega) (by omega) (by omega)
  simpa using (compileRCode_exec (C := 2) (base := 1) (S_peak := 1) (w₁ := 3) (w₂ := 4) (by omega)
    (by omega) (by simp [Fits, packedWords]) (by decide) htb hrel hsrc).mono le_rfl
    fun _ ⟨_, ⟨hsf, _⟩, _, hyr, _⟩ => hyr.frontier_eq.trans (by simp [hsf, packedWords])

-- Native `RCode.rand` on `compileRCodeSingle` with a nonzero sampling bound (`regs 0 = 5`).
example :
    let sInit := (initSingle 1 1 3).set (singleReg 1 0) 5
    let tS : RData (rSingleRegs 1) :=
      ⟨fun k => if hk : k.val < singleRegs 1 then sInit.regs ⟨k.val, hk⟩ else 0, fun _ => 0, 1⟩
    RDemonicExec 4 (1 + packedWords 0 3 4) (compileRCodeSingle true (.rand 0 0)) tS
      (rSingleStepFactor * 1) (fun y => y.regs (Fin.castAdd 3 (singleReg 1 0)) ≤ 5) := by
  intro sInit tS
  let src0 : RData 1 := ⟨fun _ => 5, fun _ => 0, 0⟩
  have hbase := zero_singleRel (r := 1) (base := 1) (S := 0) (w₁ := 3) (w₂ := 4)
    (by omega) (by omega) (by omega)
  have htSb : tS.Bounded 4 :=
    ⟨⟨fun k => by
        dsimp only [tS, sInit, RData.toData, Data.set_regs, Function.update]
        split_ifs with hk heq
        · simp [Fits]
        · exact hbase.tgt_bounded.1 ⟨k.val, hk⟩
        · exact Nat.two_pow_pos _,
      fun _ => Nat.two_pow_pos _⟩, by dsimp [tS, Fits]; omega, fun _ _ => rfl⟩
  have hrelS : RSingleRel 1 1 3 4 src0 tS := by
    have hc : tS.toData.comap (Fin.castAdd 3) = sInit :=
      Data.ext (funext fun k => by simp [tS, k.isLt]) rfl
    exact ⟨⟨⟨fun _ => by simp [src0, Fits], fun _ => Nat.two_pow_pos _⟩, Nat.two_pow_pos _,
        fun _ _ => rfl⟩,
      htSb,
      hc ▸ ⟨hc ▸ htSb.1.comap _,
        fun _ => by simp [src0, Fits],
        by simpa [sInit, singleBaseReg, singleReg, Fin.ext_iff] using hbase.base_eq,
        by simpa [sInit, singleWidthReg, singleReg, Fin.ext_iff] using hbase.width_eq,
        fun i => by fin_cases i; simp [sInit, src0],
        hbase.packed⟩,
      by simp [tS, src0, packedWords], by simp [tS, src0]⟩
  have hrS := compileRCodeSingle_exec (isExact := true) (S_peak := 0) (by omega) (by omega)
    (by simp [Fits, packedWords]) hrelS (RDemonicExec.rand (dst := 0) (src := 0)
      (P := fun s => s.regs 0 ≤ 5) le_rfl (by simp [src0, Fits]) fun v hv => by
        simpa [RData.set, src0] using hv)
  exact hrS.mono le_rfl fun _ ⟨_, hv, hr, _⟩ => (hr.data_rel.reg_eq 0).trans_le hv

example :
    let prog : Code (wordBasis true) 1 := .op (.alu .width 0 Fin.elim0)
    let init1 : Data (bidirRegs 1 2) := (initBidir 1 2 0 5).write 0 7
    ∃ y₁ y₂, ExecBounded 3 (1 + packedWords 1 5 3) (standalonePackedCode true 2 prog)
        init1 y₁ (1 + (multiStepFactor 2 (maxConstBits prog) * 1 + 2)) ∧
      value (radix 3) (y₁.comap (Fin.castAdd 1)) (multiLimbList 1 6 0) = 5 ∧
      y₁.mem 0 = 7 ∧
      ExecBounded 3 (1 + packedWords 1 5 3) (compileBakeWidthCode true 2 5 prog)
        (initBidir 1 2 1 0) y₂
        (3 * (Nat.log 2 5 + 1) + (multiStepFactor 2 (maxConstBits prog) * 1 + 2)) ∧
      value (radix 3) (y₂.comap (Fin.castAdd 1)) (multiLimbList 1 6 0) = 5 := by
  intro prog init1
  have hsrc : ExecBoundedExact (B := wordBasis true) 5 1 prog (zeroData 1)
      ((zeroData 1).set 0 5) 1 :=
    .op trivial (by simp [Op.eval, wordBasis, Basis.exact, Data.put, Fits])
  have hm1 := zero_bidirRel (r := 1) (C := 2) (base := 0) (S := 1) (w₁ := 5) (w₂ := 3)
    (by omega) (by omega) (by omega)
  have hb1 : init1.Bounded 3 :=
    ⟨(zero_bidirBounded (base := 0) (w₁ := 5) (w₂ := 3) (by omega) (by omega)).1, fun a => by
      by_cases ha : a = 0 <;> simp [init1, initBidir, zeroData, ha, Fits]⟩
  obtain ⟨y₁, hy₁, _, hry₁, hmem⟩ := standalonePackedCode_execBounded (r := 1) (C := 2) (S := 1)
    (w₁ := 5) (w₂ := 3) (by omega) (by omega) (by decide) hb1
    hm1.width_eq hm1.src_regs_lt hm1.limbs_bounded hm1.reg_eq
    (packedMem_zero (by omega) fun a ha _ => by
      simp [init1, initBidir, zeroData, show a ≠ 0 by omega])
    hsrc
  have hm2 := zero_bidirRel (r := 1) (C := 2) (base := 1) (S := 1) (w₁ := 0) (w₂ := 3)
    (by omega) (by omega) (by omega)
  obtain ⟨y₂, hy₂, _, hry₂, _⟩ := compileBakeWidthCode_execBounded (r := 1) (C := 2) (base := 1)
    (S := 1) (w₁ := 5) (w₂ := 3) (by omega) (by omega) (by simp [Fits]) (by decide)
    (zero_bidirBounded (base := 1) (w₁ := 0) (w₂ := 3) (by omega) (by omega)) hm2.base_eq
    (fun _ => Nat.two_pow_pos _) hm2.limbs_bounded hm2.reg_eq
    (packedMem_zero (by omega) fun _ _ _ => rfl) hsrc
  exact ⟨y₁, y₂, hy₁, hry₁.reg_eq 0, hmem, hy₂, hry₂.reg_eq 0⟩

example :
    let mem0 : ℕ → ℕ | 0 => 5 | 1 => 3 | _ => 0
    let x0 : Data (packRegs 2) :=
      ((((Data.mk (fun _ => 0) mem0).set (packSrcBaseReg 2) 0).set (packDstBaseReg 2) 2).set
        (packWidthReg 2) 5).set (packCountReg 2) 2
    ∃ y, ExecBounded 3 6 (packInputCode 2) x0 y (2 * (189 * 2 + 33) + 3) ∧
      PackedMem 2 2 5 3 (fun i => mem0 i) y.mem := by
  intro mem0 x0
  have hb : x0.Bounded 3 :=
    ⟨fun i => by dsimp only [x0, Data.set_regs, Function.update]; split_ifs <;> simp [Fits],
      fun a => by rcases a with _ | _ | _ <;> simp [x0, mem0, Fits]⟩
  obtain ⟨y, hy, _, hpack, _⟩ := packInputCode_execBounded (C := 2) (srcBase := 0) (dstBase := 2)
    (w₁ := 5) (w₂ := 3) (n := 2) (L := 6) (by omega) (by omega) (by decide) (by omega)
    (by decide) (by omega) hb
    (by simp [x0, packSrcBaseReg, packDstBaseReg, packWidthReg, packCountReg, Fin.ext_iff])
    (by simp [x0, packDstBaseReg, packWidthReg, packCountReg, Fin.ext_iff])
    (by simp [x0, packWidthReg, packCountReg, Fin.ext_iff]) (by simp [x0])
    (fun i hi => by rcases i with _ | _ | _ <;> simp [x0, mem0, Fits])
    (fun k hk => by rcases k with _ | _ | _ | _ | _ <;> rfl)
  exact ⟨y, hy, by simpa [x0] using hpack⟩

example :
    ¬NextBounded (B := wordBasis true) 3 0 [.op (.load 0 0)] ⟨0, zeroData 1⟩ ⟨1, zeroData 1⟩ ∧
    ¬ExecutesBounded (B := wordBasis true) 3 0 [.op (.load 0 0), .halt 0] ⟨0, zeroData 1⟩ 0 2 ∧
    ¬(RCode.rand (B := wordBasis true) (r := 1) 0 0).IsRandFree := by
  refine ⟨fun ⟨_, hb⟩ => by simpa [Op.BoundedAccess, zeroData] using hb _ rfl, ?_, id⟩
  rintro ⟨t, m, hr, _, hm⟩
  cases hr with
  | refl => omega
  | @tail _ _ _ h0 h1 =>
    cases h0 with
    | refl => simpa [Op.BoundedAccess, zeroData] using h1.2 _ rfl
    | tail _ _ => omega

end CslibFrontierTests.WordRAMWordSizeCompile
