/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.WordSize.Compile
public import CslibFrontier.Computability.WordRAM.WordSize.Standalone
import CslibFrontier.Computability.WordRAM.MapOp

/-!
# Plain-import regression witnesses for `WordSize.Compile` and `WordSize.Standalone`

Exercises the public surface without `import all`: growing (`w₁ = 3 → w₂ = 4`) and shrinking
(`w₁ = 5 → w₂ = 3`) compilation, runtime-dispatched bidirectional `compileCode`, both `Basis.exact`
and `Basis.standard` (including truncating subtraction underflow and division by zero), `Op.width`
returning `w₁` instead of `w₂`, flat `Program` compilation with a jump and explicit memory-access
bound, `Basis.Simulates.exactStandard` transport, resizable `compileRCode` grow/shrink frontier
preservation, zero-extra-argument doubling, halving, baked-width, and standalone packed wrappers,
single-word output extraction, `M`-bit high-watermark corollaries, and `packInputCode`.
-/

namespace CslibFrontierTests.WordRAMWordSizeCompile

open Cslib.WordRAM
open Cslib.WordRAM.Multiword
open Cslib.WordRAM.Resizable
open Cslib.WordRAM.WordSize

private def zeroData (r : ℕ) : Data r := ⟨fun _ => 0, fun _ => 0⟩

private def initMulti (r d base w₁ : ℕ) : Data (multiRegs r d) :=
  ((zeroData (multiRegs r d)).set (multiBaseReg r d) base).set (multiWidthReg r d) w₁

private def initBidir (r C base w₁ : ℕ) : Data (bidirRegs r C) :=
  ((zeroData (bidirRegs r C)).set (Fin.castAdd r (multiBaseReg r (3 * C))) base).set
    (Fin.castAdd r (multiWidthReg r (3 * C))) w₁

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

private theorem zero_bidirComap {r C base w₁ : ℕ} :
    (initBidir r C base w₁).comap (Fin.castAdd r) = initMulti r (3 * C) base w₁ := by
  apply Data.ext
  · funext k
    simp only [initBidir, initMulti, Data.comap_regs, Data.set_regs]
    by_cases h1 : k = multiWidthReg r (3 * C)
    · subst h1; simp
    · by_cases h2 : k = multiBaseReg r (3 * C)
      · subst h2; simp [h1]
      · have h1' : Fin.castAdd r k ≠ Fin.castAdd r (multiWidthReg r (3 * C)) :=
          fun h => h1 (Fin.castAdd_injective _ _ h)
        have h2' : Fin.castAdd r k ≠ Fin.castAdd r (multiBaseReg r (3 * C)) :=
          fun h => h2 (Fin.castAdd_injective _ _ h)
        rw [Function.update_of_ne h1', Function.update_of_ne h2',
          Function.update_of_ne h1, Function.update_of_ne h2]
        rfl
  · rfl

/-- High-watermark arithmetic bounds instantiated at `C = 2`, `S = 3`, `w₁ = 5`, `w₂ = 4`. -/
public theorem highWatermark_witness :
    2 * 4 < 2 ^ 4 ∧ 1 + packedWords 3 5 4 < 2 ^ 4 ∧ 1 + packedWords 3 5 4 ≤ 2 ^ 4 :=
  ⟨mul_lt_two_pow_of_two_mul_le (C := 2) (w₂ := 4) (by decide),
   one_add_packedWords_lt_two_pow (M := 16) (by decide) (by decide) (by decide),
   one_add_packedWords_le_two_pow (M := 16) (by decide) (by decide) (by decide)⟩

private def storeLoadProg : Code (wordBasis true) 2 :=
  .seq (.op (.const 0 1)) <|
  .seq (.op (.const 1 6)) <|
  .seq (.op (.store 0 1)) <|
  .op (.load 0 0)

private theorem storeLoad_src :
    ∃ src', ExecBoundedExact (B := wordBasis true) 3 2 storeLoadProg (zeroData 2) src' 4 ∧
      src'.regs 0 = 6 := by
  let s1 : Data 2 := (zeroData 2).set 0 1
  let s2 : Data 2 := s1.set 1 6
  let s3 : Data 2 := s2.write 1 6
  let s4 : Data 2 := s3.set 0 6
  have h1 : ExecBoundedExact (B := wordBasis true) 3 2 (.op (.const 0 1)) (zeroData 2) s1 1 :=
    ExecBoundedExact.op trivial (by simp [Op.eval, Data.put, Fits, s1])
  have h2 : ExecBoundedExact (B := wordBasis true) 3 2 (.op (.const 1 6)) s1 s2 1 :=
    ExecBoundedExact.op trivial (by simp [Op.eval, Data.put, Fits, s2])
  have h3 : ExecBoundedExact (B := wordBasis true) 3 2 (.op (.store 0 1)) s2 s3 1 :=
    ExecBoundedExact.op (by simp [Op.BoundedAccess, s2, s1])
      (by simp [Op.eval, s3, s2, s1])
  have h4 : ExecBoundedExact (B := wordBasis true) 3 2 (.op (.load 0 0)) s3 s4 1 :=
    ExecBoundedExact.op (by simp [Op.BoundedAccess, s3, s2, s1])
      (by simp [Op.eval, s4, s3, s2, s1])
  exact ⟨s4, h1.seq (h2.seq (h3.seq h4)), by simp [s4]⟩

example :
    let init := ((zeroData (singleRegs 2)).set (singleBaseReg 2) 1).set (singleWidthReg 2) 3
    ∃ y, ExecBounded 4 (1 + packedWords 2 3 4) (compileCodeSingle true storeLoadProg) init y
        (singleStepFactor * 4) ∧
      y.regs (singleReg 2 0) = 6 := by
  intro init
  obtain ⟨src', hsrc, hreg⟩ := storeLoad_src
  have hb : init.Bounded 4 := by
    refine ⟨fun i => ?_, fun _ => Nat.two_pow_pos _⟩
    dsimp only [init, zeroData, Data.set_regs, Function.update]
    split_ifs <;> simp [Fits]
  have hrel : SingleRel 2 1 2 3 4 (zeroData 2) init :=
    ⟨hb, fun _ => Nat.two_pow_pos _,
     by simp [init, singleBaseReg, singleWidthReg, Fin.ext_iff],
     by simp [init],
     fun i => by
       have hi := i.isLt
       have h1 : singleReg 2 i ≠ singleWidthReg 2 := fun h => by
         have : i.val = 3 := congrArg Fin.val h; omega
       have h2 : singleReg 2 i ≠ singleBaseReg 2 := fun h => by
         have : i.val = 2 := congrArg Fin.val h; omega
       simp [init, zeroData, h1, h2],
     packedMem_zero (by omega) fun _ _ _ => rfl⟩
  obtain ⟨y, hy, hry, _⟩ :=
    compileCodeSingle_execBounded (by omega) (by omega) (by decide) hrel hsrc
  exact ⟨y, hy, hry.reg_eq 0 |>.trans hreg⟩

private def widthAndArithExact : Code (wordBasis true) 2 :=
  .seq (.op (.alu .width 0 Fin.elim0)) <|
  .seq (.op (.const 1 20)) <|
  .op (.alu (.bin .add) 0 ![0, 1])

private theorem widthAndArithExact_src :
    ∃ src', ExecBoundedExact (B := wordBasis true) 5 1 widthAndArithExact (zeroData 2) src' 3 ∧
      src'.regs 0 = 25 := by
  let s1 : Data 2 := (zeroData 2).set 0 5
  let s2 : Data 2 := s1.set 1 20
  let s3 : Data 2 := s2.set 0 25
  have h1 : ExecBoundedExact (B := wordBasis true) 5 1 (.op (.alu .width 0 Fin.elim0))
      (zeroData 2) s1 1 :=
    ExecBoundedExact.op trivial
      (by simp [Op.eval, wordBasis, Basis.exact, Data.put, Fits, s1])
  have h2 : ExecBoundedExact (B := wordBasis true) 5 1 (.op (.const 1 20)) s1 s2 1 :=
    ExecBoundedExact.op trivial (by simp [Op.eval, Data.put, Fits, s2])
  have h3 : ExecBoundedExact (B := wordBasis true) 5 1 (.op (.alu (.bin .add) 0 ![0, 1]))
      s2 s3 1 :=
    ExecBoundedExact.op trivial (by
      simp [Op.eval, wordBasis, Basis.exact, BinOp.evalExact,
        Data.put, Fits, s3, s2, s1])
  exact ⟨s3, h1.seq (h2.seq h3), by simp [s3]⟩

example :
    let init := initMulti 2 6 1 5
    ∃ y, ExecBounded 3 (1 + packedWords 1 5 3)
        ((compileCodeMulti true 2 widthAndArithExact).mapSimulates .exactStandard) init y
        (multiStepFactor 2 (maxConstBits widthAndArithExact) * 3) ∧
      value (radix 3) y (multiLimbList 2 6 0) = 25 := by
  obtain ⟨src', hsrc, hreg⟩ := widthAndArithExact_src
  obtain ⟨y, hy, hry, _⟩ := compileCodeMulti_execBounded (C := 2) (base := 1) (S := 1) (w₁ := 5)
    (w₂ := 3) (by omega) (by omega) (by decide) (zero_multiRel (by omega) (by omega) (by omega))
    hsrc
  exact ⟨y, hy.mapSimulates .exactStandard, hry.reg_eq 0 |>.trans hreg⟩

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
  let s1 : Data 2 := (zeroData 2).set 0 2
  let s2 : Data 2 := s1.set 1 5
  let s3 : Data 2 := s2.set 0 0
  let s4 : Data 2 := s3.set 1 7
  let s5 : Data 2 := s4.set 1 0
  have h1 : ExecBoundedExact (B := wordBasis false) 5 1 (.op (.const 0 2)) (zeroData 2) s1 1 :=
    ExecBoundedExact.op trivial (by simp [Op.eval, Data.put, Fits, s1])
  have h2 : ExecBoundedExact (B := wordBasis false) 5 1 (.op (.const 1 5)) s1 s2 1 :=
    ExecBoundedExact.op trivial (by simp [Op.eval, Data.put, Fits, s2])
  have h3 : ExecBoundedExact (B := wordBasis false) 5 1 (.op (.alu (.bin .sub) 0 ![0, 1]))
      s2 s3 1 :=
    ExecBoundedExact.op trivial (by
      simp [Op.eval, wordBasis, Basis.standard, BinOp.eval,
        Data.put, Fits, s3, s2, s1])
  have h4 : ExecBoundedExact (B := wordBasis false) 5 1 (.op (.const 1 7)) s3 s4 1 :=
    ExecBoundedExact.op trivial (by simp [Op.eval, Data.put, Fits, s4])
  have h5 : ExecBoundedExact (B := wordBasis false) 5 1 (.op (.alu (.bin .div) 1 ![1, 0]))
      s4 s5 1 :=
    ExecBoundedExact.op trivial (by
      simp [Op.eval, wordBasis, Basis.standard, BinOp.eval,
        Data.put, Fits, s5, s4, s3])
  have hs := h1.seq (h2.seq (h3.seq (h4.seq h5)))
  obtain ⟨y, hy, _, hry, hm⟩ := compileCode_execBounded (C := 2) (base := 1) (S := 1) (w₁ := 5)
    (w₂ := 3) (by omega) (by omega) (by decide) (zero_bidirBounded (by omega) (by omega))
    (zero_bidirComap ▸ zero_multiRel (by omega) (by omega) (by omega)) hs
  exact ⟨y, hy, hry.reg_eq 0 |>.trans (by simp [s5, s4, s3]),
    hry.reg_eq 1 |>.trans (by simp [s5]), hm 0 Nat.zero_lt_one⟩

example :
    ∃ y z, ExecBounded 4 (1 + packedWords 2 3 4) (compileCode true 2 storeLoadProg)
        (initBidir 2 2 1 3) y (singleStepFactor * 4 + 2 * (13 * 6 + 25) + 3) ∧
      ExecWithin 4 (extractOutputCode 2 2 0) (y.comap (Fin.castAdd 2)) z (30 * 2 + 16) ∧
      z.regs (flatOutReg 2 2) = 6 := by
  obtain ⟨src', hsrc, hreg⟩ := storeLoad_src
  obtain ⟨y, hy, _, hry, _⟩ := compileCode_execBounded (C := 2) (base := 1) (S := 2) (w₁ := 3)
    (w₂ := 4) (by omega) (by omega) (by decide) (zero_bidirBounded (by omega) (by omega))
    (zero_bidirComap ▸ zero_multiRel (by omega) (by omega) (by omega)) hsrc
  obtain ⟨z, hz, hzout, _⟩ := extractOutputCode_exec (by omega) 0 hry (by omega)
  exact ⟨y, z, hy, hz, hzout.trans hreg⟩

private def flatJumpProg : Program (wordBasis true) 1 :=
  [.op (.const 0 6), .jump 3, .op (.const 0 1), .halt 0]

example :
    ∃ m ≤ multiStepFactor 2 (programMaxConstBits flatJumpProg) * 3 + 30 * 2 + 18,
      ExecutesBounded 3 (1 + packedWords 1 5 3)
        (programExactToStandard (compileProgram true 2 flatJumpProg))
        ⟨0, initMulti 1 6 1 5⟩ 6 m := by
  have h1 : NextBounded 5 1 flatJumpProg ⟨0, zeroData 1⟩ ⟨1, (zeroData 1).set 0 6⟩ :=
    ⟨by simp [Next, step, flatJumpProg, Op.eval, Data.put, Fits], fun _ ho => by
      simp only [flatJumpProg, List.getElem?_cons_zero, Option.some.injEq, Instr.op.injEq] at ho
      subst ho; trivial⟩
  have h2 : NextBounded 5 1 flatJumpProg ⟨1, (zeroData 1).set 0 6⟩ ⟨3, (zeroData 1).set 0 6⟩ :=
    ⟨by simp [Next, step, flatJumpProg], fun _ ho => by simp [flatJumpProg] at ho⟩
  have hr1 : RunsBounded 5 1 flatJumpProg ⟨0, zeroData 1⟩ ⟨1, (zeroData 1).set 0 6⟩ 1 :=
    Relation.RelatesInSteps.tail _ _ _ 0 (Relation.RelatesInSteps.refl _) h1
  have hr2 : RunsBounded 5 1 flatJumpProg ⟨0, zeroData 1⟩ ⟨3, (zeroData 1).set 0 6⟩ 2 :=
    Relation.RelatesInSteps.tail _ _ _ 1 hr1 h2
  have hex : ExecutesBounded 5 1 flatJumpProg ⟨0, zeroData 1⟩ 6 3 :=
    ⟨⟨3, (zeroData 1).set 0 6⟩, 2, hr2, by simp [step, flatJumpProg], rfl⟩
  obtain ⟨m, hm, hrun⟩ := compileProgram_executesBounded_of_lt (C := 2) (base := 1) (w₁ := 5)
    (w₂ := 3) (by omega) (by omega) (by decide) (by omega)
    (zero_multiRel (by omega) (by omega) (by omega)) hex
  exact ⟨m, hm, hrun.exactToStandard⟩

private def growShrinkRProg : RCode (wordBasis true) 1 :=
  .seq (.grow 0) .shrink

example :
    let baseT := initBidir 1 2 1 5
    let tgt0 : RData (rBidirRegs 1 2) :=
      ⟨fun k => if hk : k.val < bidirRegs 1 2 then baseT.regs ⟨k.val, hk⟩ else 0, fun _ => 0, 1⟩
    RDemonicExec 3 (1 + packedWords 1 5 3) (compileRCode true 2 growShrinkRProg) tgt0
      (multiStepFactor 2 (rMaxConstBits growShrinkRProg) * 2 + 2)
      fun y => y.frontier = 1 ∧
        value (radix 3) ((y.comap (rBidirMultiMap 1 2)).toData.comap (Fin.castAdd 1))
          (multiLimbList 1 6 0) = 0 := by
  intro baseT tgt0
  let src0 : RData 1 := ⟨fun _ => 0, fun _ => 0, 0⟩
  have hgrow : RDemonicExec (B := wordBasis true) 5 1 (.grow 0) src0 1
      (fun s => s.frontier = 1 ∧ s.regs 0 = 0) :=
    RDemonicExec.grow (by dsimp [src0]; omega) (by dsimp [src0, Fits]; omega) fun _ _ =>
      ⟨rfl, rfl⟩
  have hsrc : RDemonicExec (B := wordBasis true) 5 1 growShrinkRProg src0 2
      (fun s => s.frontier = 0 ∧ s.regs 0 = 0) :=
    hgrow.seq fun s ⟨hsf, hsr⟩ => RDemonicExec.shrink (by omega) (by omega) ⟨by dsimp; omega, hsr⟩
  have htb : tgt0.Bounded 3 :=
    ⟨⟨fun k => by
        dsimp only [tgt0, RData.toData]; split_ifs with hk
        · exact (zero_bidirBounded (base := 1) (w₁ := 5) (w₂ := 3) (by omega) (by omega)).1
            ⟨k.val, hk⟩
        · exact Nat.two_pow_pos _,
      fun _ => Nat.two_pow_pos _⟩, by dsimp [tgt0, Fits]; omega, fun _ _ => rfl⟩
  have hcomap : (tgt0.comap (rBidirMultiMap 1 2)).toData.comap (Fin.castAdd 1) =
      initMulti 1 6 1 5 := by
    rw [show initMulti 1 6 1 5 = (initBidir 1 2 1 5).comap (Fin.castAdd 1) from
      (zero_bidirComap (r := 1) (C := 2) (base := 1) (w₁ := 5)).symm]
    apply Data.ext
    · funext k
      have hk := k.isLt
      have hk' : k.val < bidirRegs 1 2 := by dsimp [bidirRegs] at hk ⊢; omega
      have _ := hk'
      simp [tgt0, baseT, rBidirMultiMap]
      rfl
    · rfl
  have hrel : RMultiRel 1 6 1 5 3 src0 (tgt0.comap (rBidirMultiMap 1 2)) :=
    ⟨⟨⟨fun _ => Nat.two_pow_pos _, fun _ => Nat.two_pow_pos _⟩, Nat.two_pow_pos _, fun _ _ => rfl⟩,
     htb.comap _, hcomap ▸ zero_multiRel (by omega) (by omega) (by omega),
     by simp [tgt0, src0, packedWords],
     by simp [tgt0, src0, rBidirMultiMap, rMultiSizeReg, rMultiRegs, bidirRegs, multiRegs,
       multiScratchCount]⟩
  exact (compileRCode_exec (C := 2) (base := 1) (S_peak := 1) (w₁ := 5) (w₂ := 3) (by omega)
    (by omega) (by simp [Fits]) (by simp [Fits, packedWords]) (by decide) htb hrel hsrc).mono
    le_rfl
    fun y ⟨s', ⟨hsf, hsr⟩, _, hyr, _⟩ => ⟨hyr.frontier_eq.trans (by simp [hsf, packedWords]),
      hyr.data_rel.reg_eq 0 |>.trans hsr⟩

example :
    let init := (zeroData (bidirRegs 1 2)).set (Fin.castAdd 1 (multiBaseReg 1 6)) 1
    let prog : Code (wordBasis true) 1 := .op (.alu .width 0 Fin.elim0)
    ∃ y, ExecBounded 3 (1 + packedWords 1 6 3) (compileDoubleCode true prog) init y
        (multiStepFactor 2 (maxConstBits prog) * 1 + 4) ∧
      value (radix 3) (y.comap (Fin.castAdd 1)) (multiLimbList 1 6 0) = 6 := by
  intro init prog
  have hsrc : ExecBoundedExact (B := wordBasis true) 6 1 prog (zeroData 1)
      ((zeroData 1).set 0 6) 1 :=
    .op trivial (by simp [Op.eval, wordBasis, Basis.exact, Data.put, Fits])
  have hb : init.Bounded 3 := by
    refine ⟨fun i => ?_, fun _ => Nat.two_pow_pos _⟩
    dsimp only [init, zeroData, Data.set_regs, Function.update]
    split_ifs <;> simp [Fits]
  have hzeroLimb : ∀ k : Fin 6, init.regs (Fin.castAdd 1 (multiLimb 1 6 0 k)) = 0 := fun k => by
    have hk := k.isLt
    have hne : Fin.castAdd 1 (multiLimb 1 6 0 k) ≠ Fin.castAdd 1 (multiBaseReg 1 6) := fun h => by
      have hv := congrArg Fin.val h
      simp only [Fin.val_castAdd, multiLimb, multiBaseReg] at hv
      omega
    exact (Function.update_of_ne hne 1 (fun _ => 0))
  obtain ⟨y, hy, _, hry, _⟩ :=
    compileDoubleCode_execBounded (r := 1) (base := 1) (S := 1) (w₂ := 3) (by omega) (by decide)
      hb (by simp [init]) (fun _ => Nat.two_pow_pos _)
      (fun i a ha => by
        fin_cases i
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
        change (init.comap (Fin.castAdd 1)).regs (multiLimb 1 6 0 k) < radix 3
        have h0 := hzeroLimb k
        dsimp only [Data.comap_regs, Function.comp_apply]
        rw [h0]
        exact Nat.two_pow_pos _)
      (fun i => by
        fin_cases i
        exact value_eq_zero_of_forall fun a ha => by
          obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
          exact hzeroLimb k)
      (packedMem_zero (by omega) fun _ _ _ => rfl) hsrc
  exact ⟨y, hy, hry.reg_eq 0⟩

example :
    let init := (zeroData (singleRegs 1)).set (singleBaseReg 1) 1
    let prog : Code (wordBasis true) 1 := .op (.alu .width 0 Fin.elim0)
    ∃ y, ExecBounded 4 (1 + packedWords 1 2 4) (compileHalveCode true prog) init y
        (singleStepFactor * 1 + 3) ∧
      y.regs (singleReg 1 0) = 2 := by
  intro init prog
  have hsrc : ExecBoundedExact (B := wordBasis true) 2 1 prog (zeroData 1)
      ((zeroData 1).set 0 2) 1 :=
    .op trivial (by simp [Op.eval, wordBasis, Basis.exact, Data.put, Fits])
  have hb : init.Bounded 4 := by
    refine ⟨fun i => ?_, fun _ => Nat.two_pow_pos _⟩
    dsimp only [init, zeroData, Data.set_regs, Function.update]
    split_ifs <;> simp [Fits]
  obtain ⟨y, hy, hry, _⟩ :=
    compileHalveCode_execBounded (r := 1) (base := 1) (S := 1) (w₂ := 4) (by omega) (by decide)
      hb (by simp [init]) (fun _ => Nat.two_pow_pos _)
      (fun i => by fin_cases i; simp [init, zeroData, singleReg, singleBaseReg])
      (packedMem_zero (by omega) fun _ _ _ => rfl) hsrc
  exact ⟨y, hy, hry.reg_eq 0⟩

example :
    let prog : Code (wordBasis true) 1 := .op (.alu .width 0 Fin.elim0)
    let _ := bakeWidthCode 1 2 5
    ∃ y₁ y₂, ExecBounded 3 (1 + packedWords 1 5 3) (standalonePackedCode true 2 prog)
        (initBidir 1 2 0 5) y₁ (1 + (multiStepFactor 2 (maxConstBits prog) * 1 + 2)) ∧
      y₁.mem 0 = 0 ∧
      ExecBounded 3 (1 + packedWords 1 5 3) (compileBakeWidthCode true 2 5 prog)
        (initBidir 1 2 1 0) y₂
        (3 * (Nat.log 2 5 + 1) + (multiStepFactor 2 (maxConstBits prog) * 1 + 2)) := by
  intro prog _
  have hsrc : ExecBoundedExact (B := wordBasis true) 5 1 prog (zeroData 1)
      ((zeroData 1).set 0 5) 1 :=
    .op trivial (by simp [Op.eval, wordBasis, Basis.exact, Data.put, Fits])
  have hm1 : MultiRel 1 6 0 1 5 3 (zeroData 1) ((initBidir 1 2 0 5).comap (Fin.castAdd 1)) :=
    zero_bidirComap ▸ zero_multiRel (by omega) (by omega) (by omega)
  obtain ⟨y₁, hy₁, _, _, hmem⟩ := standalonePackedCode_execBounded (r := 1) (C := 2) (S := 1)
    (w₁ := 5) (w₂ := 3) (by omega) (by omega) (by decide)
    (zero_bidirBounded (base := 0) (w₁ := 5) (w₂ := 3) (by omega) (by omega))
    hm1.width_eq hm1.src_regs_lt hm1.limbs_bounded hm1.reg_eq
    (packedMem_zero (by omega) fun _ _ _ => rfl) hsrc
  have hm2 : MultiRel 1 6 1 1 0 3 (zeroData 1) ((initBidir 1 2 1 0).comap (Fin.castAdd 1)) :=
    zero_bidirComap ▸ zero_multiRel (by omega) (by omega) (by omega)
  obtain ⟨y₂, hy₂, _, _, _⟩ := compileBakeWidthCode_execBounded (r := 1) (C := 2) (base := 1)
    (S := 1) (w₁ := 5) (w₂ := 3) (by omega) (by omega) (by simp [Fits]) (by decide)
    (zero_bidirBounded (base := 1) (w₁ := 0) (w₂ := 3) (by omega) (by omega)) hm2.base_eq
    (fun _ => Nat.two_pow_pos _) hm2.limbs_bounded hm2.reg_eq
    (packedMem_zero (by omega) fun _ _ _ => rfl) hsrc
  exact ⟨y₁, y₂, hy₁, hmem, hy₂⟩

example :
    let mem0 : ℕ → ℕ | 0 => 5 | 1 => 3 | _ => 0
    let x0 : Data (packRegs 2) :=
      ((((Data.mk (fun _ => 0) mem0).set (packSrcBaseReg 2) 0).set (packDstBaseReg 2) 2).set
        (packWidthReg 2) 5).set (packCountReg 2) 2
    ∃ y, ExecBounded 3 6 (packInputCode 2) x0 y (2 * (189 * 2 + 33) + 3) ∧
      PackedMem 2 2 5 3 (fun i => mem0 i) y.mem := by
  intro mem0 x0
  have hb : x0.Bounded 3 := by
    refine ⟨fun i => ?_, fun a => ?_⟩
    · dsimp only [x0, Data.set_regs, Function.update]
      split_ifs <;> simp [Fits]
    · match a with
      | 0 => simp [x0, mem0, Fits]
      | 1 => simp [x0, mem0, Fits]
      | _ + 2 => simp [x0, mem0, Fits]
  obtain ⟨y, hy, _, hpack, _⟩ := packInputCode_execBounded (C := 2) (srcBase := 0) (dstBase := 2)
    (w₁ := 5) (w₂ := 3) (n := 2) (L := 6) (by omega) (by omega) (by decide) (by omega)
    (by decide) (by omega) hb
    (by simp [x0, packSrcBaseReg, packDstBaseReg, packWidthReg, packCountReg, Fin.ext_iff])
    (by simp [x0, packDstBaseReg, packWidthReg, packCountReg, Fin.ext_iff])
    (by simp [x0, packWidthReg, packCountReg, Fin.ext_iff])
    (by simp [x0])
    (fun i hi => by
      match i with
      | 0 => simp [x0, mem0]
      | 1 => simp [x0, mem0]
      | _ + 2 => omega)
    (fun k hk => by rcases k with _ | _ | _ | _ | _ <;> rfl)
  exact ⟨y, hy, by simpa [x0] using hpack⟩

end CslibFrontierTests.WordRAMWordSizeCompile
