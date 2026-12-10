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
compilation; runtime-dispatched bidirectional `compileCode`; both `Basis.exact` and
`Basis.standard` (including truncating subtraction underflow and division by zero on both paths);
`load`/`store` on both single-register and multi-limb paths; `Op.width` returning `w₁` instead of
`w₂`; flat `Program` compilation with memory access, a jump, saturation on `v ≥ 2 ^ w₂`, and
`programMapSimulates` transport; resizable `compileRCode` (both growing and shrinking),
`compileRCodeSingle` with native `RCode.rand`, and `compileRCodeMulti` shrinking; startup wrappers
initializing `w₁` or `base`; saturating single-word output extraction (`extractOutputCode`);
high-watermark arithmetic corollaries; `packInputCode` (shrinking and growing); negative predicate
boundaries; and plain-import unfolding equations and map injectivity lemmas for `WithRand` hooks.
-/

set_option linter.privateModule false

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

example : 2 * 4 < 2 ^ 4 ∧ 1 + packedWords 3 5 4 < 2 ^ 4 :=
  ⟨mul_lt_two_pow_of_two_mul_le (C := 2) (w₂ := 4) (by decide),
   one_add_packedWords_lt_two_pow (by decide) (by decide)⟩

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
  obtain ⟨z, hz, hzout, _⟩ := extractOutputCode_exec (by omega) 0 hry
  exact ⟨y, z, hy, hz, hzout.trans (by rw [hreg]; rfl)⟩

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
      subst ho
      trivial⟩
  have h2 : NextBounded 5 4 flatJumpProg ⟨1, s1⟩ ⟨2, s2⟩ :=
    ⟨by simp [Next, step, flatJumpProg, Op.eval, s1, s2], fun _ ho => by
      simp only [flatJumpProg, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Instr.op.injEq] at ho
      subst ho
      simp [Op.BoundedAccess, s1]⟩
  have h3 : NextBounded 5 4 flatJumpProg ⟨2, s2⟩ ⟨4, s2⟩ :=
    ⟨by simp [Next, step, flatJumpProg], fun _ ho => by simp [flatJumpProg] at ho⟩
  have hr : RunsBounded 5 4 flatJumpProg ⟨0, zeroData 1⟩ ⟨4, s2⟩ 3 :=
    ((Relation.RelatesInSteps.single h1).trans (.single h2)).trans (.single h3)
  have hex : ExecutesBounded 5 4 flatJumpProg ⟨0, zeroData 1⟩ 3 4 :=
    ⟨⟨4, s2⟩, 3, hr, by simp [step, flatJumpProg, s2, s1], rfl⟩
  obtain ⟨m, hm, hrun⟩ := compileProgram_executesBounded_of_lt (C := 2) (base := 1) (w₁ := 5)
    (w₂ := 3) (by omega) (by omega) (by decide) (by omega)
    (zero_multiRel (by omega) (by omega) (by omega)) hex
  exact ⟨m, hm, hrun.mapSimulates .exactStandard⟩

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
      have hk : k.val < bidirRegs 1 2 := by
        have := k.isLt
        dsimp [bidirRegs] at this ⊢
        omega
      dsimp only [RData.comap, Data.comap, RData.toData, tgt0, baseT, rBidirMultiMap,
        Function.comp_apply, Fin.castAdd, Fin.castLE]
      split_ifs <;> first | rfl | omega
    · rfl
  have hrel : RMultiRel 1 6 1 5 3 src0 (tgt0.comap (rBidirMultiMap 1 2)) :=
    ⟨⟨⟨fun _ => Nat.two_pow_pos _, fun _ => Nat.two_pow_pos _⟩, Nat.two_pow_pos _, fun _ _ => rfl⟩,
     htb.comap _, hcomap ▸ zero_multiRel (by omega) (by omega) (by omega),
     by simp [tgt0, src0, packedWords],
     by simp [tgt0, src0, rBidirMultiMap, rMultiSizeReg, rMultiRegs, bidirRegs, multiRegs,
       multiScratchCount]⟩
  exact (compileRCode_exec (C := 2) (base := 1) (S_peak := 1) (w₁ := 5) (w₂ := 3) (by omega)
    (by omega) (by simp [Fits, packedWords]) (by decide) htb hrel hsrc).mono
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
  have hm1 : MultiRel 1 6 0 1 5 3 (zeroData 1) ((initBidir 1 2 0 5).comap (Fin.castAdd 1)) :=
    zero_bidirComap ▸ zero_multiRel (by omega) (by omega) (by omega)
  have hb1 : init1.Bounded 3 :=
    ⟨(zero_bidirBounded (base := 0) (w₁ := 5) (w₂ := 3) (by omega) (by omega)).1, fun a => by
      by_cases ha : a = 0 <;> simp [init1, initBidir, zeroData, ha, Fits]⟩
  obtain ⟨y₁, hy₁, _, hry₁, hmem⟩ := standalonePackedCode_execBounded (r := 1) (C := 2) (S := 1)
    (w₁ := 5) (w₂ := 3) (by omega) (by omega) (by decide) hb1
    hm1.width_eq hm1.src_regs_lt hm1.limbs_bounded hm1.reg_eq
    (packedMem_zero (by omega) fun a ha _ => by
      simp [init1, initBidir, zeroData, show a ≠ 0 by omega])
    hsrc
  have hm2 : MultiRel 1 6 1 1 0 3 (zeroData 1) ((initBidir 1 2 1 0).comap (Fin.castAdd 1)) :=
    zero_bidirComap ▸ zero_multiRel (by omega) (by omega) (by omega)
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

/-! Additional regime and predicate-boundary witnesses. -/

private def initSingle (r base w₁ : ℕ) : Data (singleRegs r) :=
  ((zeroData (singleRegs r)).set (singleBaseReg r) base).set (singleWidthReg r) w₁

private theorem zero_singleRel {r base S w₁ w₂ : ℕ} (hw₂ : 0 < w₂) (hb : base < 2 ^ w₂)
    (hw : w₁ < 2 ^ w₂) : SingleRel r base S w₁ w₂ (zeroData r) (initSingle r base w₁) := by
  refine ⟨⟨fun i => ?_, fun _ => Nat.two_pow_pos _⟩, fun _ => Nat.two_pow_pos _, ?_,
    by simp [initSingle], fun i => ?_, packedMem_zero hw₂ fun _ _ _ => rfl⟩
  · dsimp only [initSingle, zeroData, Data.set_regs, Function.update]
    split_ifs <;> simp_all [Fits]
  · simp [initSingle, singleBaseReg, singleWidthReg, Fin.ext_iff]
  · have h1 : singleReg r i ≠ singleWidthReg r := fun h => by
      have := i.isLt
      have : i.val = r + 1 := congrArg Fin.val h
      omega
    have h2 : singleReg r i ≠ singleBaseReg r := fun h => by
      have := i.isLt
      have : i.val = r := congrArg Fin.val h
      omega
    simp [initSingle, zeroData, h1, h2]

-- `compileCodeSingle false` (`Basis.standard`, truncating sub and div by zero) growing.
example :
    ∃ y, ExecBounded 4 (1 + packedWords 1 3 4) (compileCodeSingle false standardEdgeProg)
        (initSingle 2 1 3) y (singleStepFactor * 5) ∧
      y.regs (singleReg 2 0) = 0 ∧ y.regs (singleReg 2 1) = 0 := by
  let s1 := (zeroData 2).set 0 2
  let s2 := s1.set 1 5
  let s3 := s2.set 0 0
  let s4 := s3.set 1 7
  let s5 := s4.set 1 0
  have h1 : ExecBoundedExact (B := wordBasis false) 3 1 (.op (.const 0 2)) (zeroData 2) s1 1 :=
    ExecBoundedExact.op trivial (by simp [Op.eval, Data.put, Fits, s1])
  have h2 : ExecBoundedExact (B := wordBasis false) 3 1 (.op (.const 1 5)) s1 s2 1 :=
    ExecBoundedExact.op trivial (by simp [Op.eval, Data.put, Fits, s2])
  have h3 : ExecBoundedExact (B := wordBasis false) 3 1 (.op (.alu (.bin .sub) 0 ![0, 1]))
      s2 s3 1 :=
    ExecBoundedExact.op trivial
      (by simp [Op.eval, wordBasis, Basis.standard, BinOp.eval, Data.put, Fits, s3, s2, s1])
  have h4 : ExecBoundedExact (B := wordBasis false) 3 1 (.op (.const 1 7)) s3 s4 1 :=
    ExecBoundedExact.op trivial (by simp [Op.eval, Data.put, Fits, s4])
  have h5 : ExecBoundedExact (B := wordBasis false) 3 1 (.op (.alu (.bin .div) 1 ![1, 0]))
      s4 s5 1 :=
    ExecBoundedExact.op trivial
      (by simp [Op.eval, wordBasis, Basis.standard, BinOp.eval, Data.put, Fits, s5, s4, s3])
  have hs := h1.seq (h2.seq (h3.seq (h4.seq h5)))
  obtain ⟨y, hy, hry, _⟩ := compileCodeSingle_execBounded (base := 1) (w₁ := 3) (w₂ := 4)
    (by omega) (by omega) (by decide) (zero_singleRel (by omega) (by omega) (by omega)) hs
  exact ⟨y, hy, (hry.reg_eq 0).trans (by simp [s5, s4, s3]), (hry.reg_eq 1).trans (by simp [s5])⟩

-- Multi-limb shrinking `load`/`store` via `compileCodeMulti true`.
example :
    ∃ y, ExecBounded 3 (1 + packedWords 2 5 3) (compileCodeMulti true 2 storeLoadProg)
        (initMulti 2 6 1 5) y (multiStepFactor 2 (maxConstBits storeLoadProg) * 4) ∧
      value (radix 3) y (multiLimbList 2 6 0) = 6 := by
  let s1 := (zeroData 2).set 0 1
  let s2 := s1.set 1 6
  let s3 := s2.write 1 6
  let s4 := s3.set 0 6
  have h1 : ExecBoundedExact (B := wordBasis true) 5 2 (.op (.const 0 1)) (zeroData 2) s1 1 :=
    ExecBoundedExact.op trivial (by simp [Op.eval, Data.put, Fits, s1])
  have h2 : ExecBoundedExact (B := wordBasis true) 5 2 (.op (.const 1 6)) s1 s2 1 :=
    ExecBoundedExact.op trivial (by simp [Op.eval, Data.put, Fits, s2])
  have h3 : ExecBoundedExact (B := wordBasis true) 5 2 (.op (.store 0 1)) s2 s3 1 :=
    ExecBoundedExact.op (by simp [Op.BoundedAccess, s2, s1]) (by simp [Op.eval, s3, s2, s1])
  have h4 : ExecBoundedExact (B := wordBasis true) 5 2 (.op (.load 0 0)) s3 s4 1 :=
    ExecBoundedExact.op (by simp [Op.BoundedAccess, s3, s2, s1]) (by simp [Op.eval, s4, s3, s2, s1])
  have hs := h1.seq (h2.seq (h3.seq h4))
  obtain ⟨y, hy, hry, _⟩ := compileCodeMulti_execBounded (C := 2) (base := 1) (w₁ := 5) (w₂ := 3)
    (by omega) (by omega) (by decide) (zero_multiRel (by omega) (by omega) (by omega)) hs
  exact ⟨y, hy, (hry.reg_eq 0).trans (by simp [s4])⟩

-- Equal width `w₁ = w₂ = 3` and zero width `w₁ = 0, w₂ = 3`.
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
    (zero_bidirComap ▸ zero_multiRel (by omega) (by omega) (by omega)) h1
  obtain ⟨y₂, hy₂, _, hry₂, _⟩ := compileCode_execBounded (C := 2) (base := 1) (S := 1) (w₁ := 0)
    (w₂ := 3) (by omega) (by omega) (by decide) (zero_bidirBounded (by omega) (by omega))
    (zero_bidirComap ▸ zero_multiRel (by omega) (by omega) (by omega)) h2
  exact ⟨⟨y₁, by simpa using hy₁, hry₁.reg_eq 0⟩, ⟨y₂, by simpa using hy₂, hry₂.reg_eq 0⟩⟩

-- Saturating flat-program output (`v = 20 ≥ 2 ^ 3 = 8`).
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
      subst ho
      trivial⟩
  have hex : ExecutesBounded 5 1 p ⟨0, zeroData 1⟩ 20 2 :=
    ⟨⟨1, (zeroData 1).set 0 20⟩, 1, .single h1, by simp [step, p], rfl⟩
  obtain ⟨tFin, m, _, _, hst, hrun, _, hval, _⟩ :=
    compileProgram_executesBounded (C := 2) (base := 1)
    (w₁ := 5) (w₂ := 3) (by omega) (by omega) (by decide)
    (zero_multiRel (by omega) (by omega) (by omega)) hex
  exact ⟨tFin, m, by simpa using hrun, by simpa using hst, hval⟩

-- Resizable `compileRCode` growing (`w₁ = 3 → w₂ = 4`).
example :
    let baseT := initBidir 1 2 1 3
    let tgt0 : RData (rBidirRegs 1 2) :=
      ⟨fun k => if hk : k.val < bidirRegs 1 2 then baseT.regs ⟨k.val, hk⟩ else 0, fun _ => 0, 1⟩
    RDemonicExec 4 (1 + packedWords 1 3 4) (compileRCode true 2 growShrinkRProg) tgt0
      (rSingleStepFactor * 2 + (13 * 6 + 25) + 3) (fun y => y.frontier = 1) := by
  intro baseT tgt0
  let src0 : RData 1 := ⟨fun _ => 0, fun _ => 0, 0⟩
  have hsrc : RDemonicExec (B := wordBasis true) 3 1 growShrinkRProg src0 2
      (fun s => s.frontier = 0) :=
    (RDemonicExec.grow (P := fun s => s.frontier = 1) (by dsimp [src0]; omega)
      (by dsimp [src0, Fits]; omega) fun _ _ => rfl).seq
      fun _ hf => RDemonicExec.shrink (by omega) (by omega) (by dsimp; omega)
  have htb : tgt0.Bounded 4 :=
    ⟨⟨fun k => by
        dsimp only [tgt0, RData.toData]
        split_ifs with hk
        · exact (zero_bidirBounded (base := 1) (w₁ := 3) (w₂ := 4)
            (by omega) (by omega)).1 ⟨k.val, hk⟩
        · exact Nat.two_pow_pos _,
      fun _ => Nat.two_pow_pos _⟩, by dsimp [tgt0, Fits]; omega, fun _ _ => rfl⟩
  have hcomap : (tgt0.comap (rBidirMultiMap 1 2)).toData.comap (Fin.castAdd 1) =
      initMulti 1 6 1 3 := by
    rw [(zero_bidirComap (r := 1) (C := 2) (base := 1) (w₁ := 3)).symm]
    refine Data.ext (funext fun k => ?_) rfl
    have hk : k.val < bidirRegs 1 2 := by have := k.isLt; dsimp [bidirRegs] at this ⊢; omega
    dsimp only [RData.comap, Data.comap, RData.toData, tgt0, baseT, rBidirMultiMap,
      Function.comp_apply, Fin.castAdd, Fin.castLE]
    split_ifs <;> first | rfl | omega
  have hrel : RMultiRel 1 6 1 3 4 src0 (tgt0.comap (rBidirMultiMap 1 2)) :=
    ⟨⟨⟨fun _ => Nat.two_pow_pos _, fun _ => Nat.two_pow_pos _⟩, Nat.two_pow_pos _, fun _ _ => rfl⟩,
      htb.comap _, hcomap ▸ zero_multiRel (by omega) (by omega) (by omega),
      by simp [tgt0, src0, packedWords],
      by simp [tgt0, src0, rBidirMultiMap, rMultiSizeReg, rMultiRegs, bidirRegs, multiRegs,
        multiScratchCount]⟩
  simpa using (compileRCode_exec (C := 2) (base := 1) (S_peak := 1) (w₁ := 3) (w₂ := 4) (by omega)
    (by omega) (by simp [Fits, packedWords]) (by decide) htb hrel hsrc).mono le_rfl
    fun _ ⟨_, hsf, _, hyr, _⟩ => hyr.frontier_eq.trans (by simp [hsf, packedWords])

-- Resizable `compileRCodeSingle` with native `RCode.rand` and `compileRCodeMulti` shrinking.
example :
    let tS : RData (rSingleRegs 1) :=
      ⟨fun k => if hk : k.val < singleRegs 1 then (initSingle 1 1 3).regs ⟨k.val, hk⟩ else 0,
        fun _ => 0, 1⟩
    let tM : RData (rMultiRegs 1 6) :=
      ⟨fun k => if hk : k.val < multiRegs 1 6 then (initMulti 1 6 1 5).regs ⟨k.val, hk⟩ else 0,
        fun _ => 0, 1⟩
    RDemonicExec 4 (1 + packedWords 0 3 4) (compileRCodeSingle true (.rand 0 0)) tS
      (rSingleStepFactor * 1) (fun y => y.regs (Fin.castAdd 3 (singleReg 1 0)) = 0) ∧
    RDemonicExec 3 (1 + packedWords 1 5 3) (compileRCodeMulti true 2 growShrinkRProg) tM
      (multiStepFactor 2 (rMaxConstBits growShrinkRProg) * 2) (fun y => y.frontier = 1) := by
  intro tS tM
  let src0 : RData 1 := ⟨fun _ => 0, fun _ => 0, 0⟩
  have hsb {w} : src0.Bounded w :=
    ⟨⟨fun _ => Nat.two_pow_pos _, fun _ => Nat.two_pow_pos _⟩, Nat.two_pow_pos _, fun _ _ => rfl⟩
  have htSb : tS.Bounded 4 :=
    ⟨⟨fun k => by
        dsimp only [tS, RData.toData]
        split_ifs with hk
        · exact (zero_singleRel (r := 1) (base := 1) (S := 0) (w₁ := 3) (w₂ := 4)
            (by omega) (by omega) (by omega)).tgt_bounded.1 ⟨k.val, hk⟩
        · exact Nat.two_pow_pos _,
      fun _ => Nat.two_pow_pos _⟩, by dsimp [tS, Fits]; omega, fun _ _ => rfl⟩
  have hrelS : RSingleRel 1 1 3 4 src0 tS :=
    ⟨hsb, htSb, by
      have hc : tS.toData.comap (Fin.castAdd 3) = initSingle 1 1 3 :=
        Data.ext (funext fun k => by simp [tS, k.isLt]) rfl
      exact hc ▸ zero_singleRel (by omega) (by omega) (by omega),
      by simp [tS, src0, packedWords], by simp [tS, src0]⟩
  have hrS := compileRCodeSingle_exec (isExact := true) (S_peak := 0) (by omega) (by omega)
    (by simp [Fits, packedWords]) hrelS (RDemonicExec.rand (dst := 0) (src := 0)
      (P := fun s => s.regs 0 = 0) le_rfl (by simp [src0, Fits]) fun v hv => by
        simpa [RData.set] using Nat.eq_zero_of_le_zero (by simpa [src0] using hv))
  have htMb : tM.Bounded 3 :=
    ⟨⟨fun k => by
        dsimp only [tM, RData.toData]
        split_ifs with hk
        · exact (zero_multiRel (r := 1) (d := 6) (base := 1) (S := 0) (w₁ := 5) (w₂ := 3)
            (by omega) (by omega) (by omega)).tgt_bounded.1 ⟨k.val, hk⟩
        · exact Nat.two_pow_pos _,
      fun _ => Nat.two_pow_pos _⟩, by dsimp [tM, Fits]; omega, fun _ _ => rfl⟩
  have hrelM : RMultiRel 1 6 1 5 3 src0 tM :=
    ⟨hsb, htMb, by
      have hc : tM.toData.comap (Fin.castAdd 1) = initMulti 1 6 1 5 :=
        Data.ext (funext fun k => by simp [tM, k.isLt]) rfl
      exact hc ▸ zero_multiRel (by omega) (by omega) (by omega),
      by simp [tM, src0, packedWords], by simp [tM, src0, rMultiSizeReg]⟩
  have hgs : RDemonicExec (B := wordBasis true) 5 1 growShrinkRProg src0 2
      (fun s => s.frontier = 0) :=
    (RDemonicExec.grow (P := fun s => s.frontier = 1) (by dsimp [src0]; omega)
      (by dsimp [src0, Fits]; omega) fun _ _ => rfl).seq
      fun _ hf => RDemonicExec.shrink (by omega) (by omega) (by dsimp; omega)
  have hrM := compileRCodeMulti_exec (C := 2) (by omega) (by omega)
    (by simp [Fits, packedWords]) (by decide) hrelM hgs
  exact ⟨hrS.mono le_rfl fun _ ⟨_, hv, hr, _⟩ => (hr.data_rel.reg_eq 0).trans (by simp [hv]),
    hrM.mono le_rfl fun _ ⟨_, hf, hr, _⟩ => hr.frontier_eq.trans (by simp [hf, packedWords])⟩

-- `packInputCode` in the growing regime (`w₁ = 2, w₂ = 4`).
example :
    let mem0 : ℕ → ℕ | 0 => 3 | 1 => 1 | _ => 0
    let x0 : Data (packRegs 2) :=
      ((((Data.mk (fun _ => 0) mem0).set (packSrcBaseReg 2) 0).set (packDstBaseReg 2) 2).set
        (packWidthReg 2) 2).set (packCountReg 2) 2
    ∃ y, ExecBounded 4 4 (packInputCode 2) x0 y (2 * (189 * 2 + 33) + 3) ∧
      PackedMem 2 2 2 4 mem0 y.mem := by
  intro mem0 x0
  have hb : x0.Bounded 4 :=
    ⟨fun i => by dsimp only [x0, Data.set_regs, Function.update]; split_ifs <;> simp [Fits],
      fun a => by rcases a with _ | _ | _ <;> simp [x0, mem0, Fits]⟩
  obtain ⟨y, hy, _, hpack, _⟩ := packInputCode_execBounded (C := 2) (srcBase := 0) (dstBase := 2)
    (w₁ := 2) (w₂ := 4) (n := 2) (L := 4) (by omega) (by omega) (by decide) (by omega) (by decide)
    (by omega) hb
    (by simp [x0, packSrcBaseReg, packDstBaseReg, packWidthReg, packCountReg, Fin.ext_iff])
    (by simp [x0, packDstBaseReg, packWidthReg, packCountReg, Fin.ext_iff])
    (by simp [x0, packWidthReg, packCountReg, Fin.ext_iff]) (by simp [x0])
    (fun i hi => by rcases i with _ | _ | _ <;> simp [x0, mem0])
    (fun k hk => by rw [show k = 0 by simpa [packedWords] using hk]; rfl)
  exact ⟨y, hy, by simpa [x0] using hpack⟩

-- Negative boundaries (`NextBounded`, `ExecutesBounded`, `IsRandFreeR`) and `WithRand` equations.
example :
    ¬NextBounded (B := wordBasis true) 3 0 [.op (.load 0 0)] ⟨0, zeroData 1⟩ ⟨1, zeroData 1⟩ ∧
    ¬ExecutesBounded (B := wordBasis true) 3 0 [.op (.load 0 0), .halt 0] ⟨0, zeroData 1⟩ 0 2 ∧
    ¬IsRandFreeR (B := wordBasis true) (r := 1) (.rand 0 0) := by
  refine ⟨fun ⟨_, hb⟩ => by simpa [Op.BoundedAccess, zeroData] using hb _ rfl, ?_, id⟩
  rintro ⟨t, m, hr, _, hm⟩
  cases hr with
  | refl => omega
  | @tail _ _ _ h0 h1 =>
    cases h0 with
    | refl => simpa [Op.BoundedAccess, zeroData] using h1.2 _ rfl
    | tail _ _ => omega

example (isExact : Bool) (C r : ℕ)
    (rs : Fin r → Fin r → RCode .exact (rSingleRegs r))
    (rm : Fin r → Fin r → RCode .exact (rMultiRegs r (3 * C))) :
    Function.Injective (rBidirMultiMap r C) ∧ Function.Injective (rBidirSingleMap r C) ∧
    (compileRCodeSingleWithRand isExact rs .shrink = compileRCodeSingle isExact .shrink) ∧
    (compileRCodeMultiWithRand isExact C rm .skip = .skip) ∧
    (compileRCodeMultiWithRand isExact C rm .shrink = compileRCodeMulti isExact C .shrink) ∧
    (flatOffset isExact C ([] : Program (wordBasis isExact) r) 0 = 0) ∧
    (@compileCodeWithRand_def = @compileCodeWithRand_def) ∧
    (@compileRCodeWithRand_def = @compileRCodeWithRand_def) ∧
    (@compileRCodeSingleWithRand_op = @compileRCodeSingleWithRand_op) ∧
    (@compileRCodeSingleWithRand_grow = @compileRCodeSingleWithRand_grow) ∧
    (@compileRCodeSingleWithRand_seq = @compileRCodeSingleWithRand_seq) ∧
    (@compileRCodeSingleWithRand_branch = @compileRCodeSingleWithRand_branch) ∧
    (@compileRCodeSingleWithRand_loop = @compileRCodeSingleWithRand_loop) ∧
    (@compileRCodeSingleWithRand_loopUntil = @compileRCodeSingleWithRand_loopUntil) ∧
    (@compileRCodeMultiWithRand_op = @compileRCodeMultiWithRand_op) ∧
    (@compileRCodeMultiWithRand_grow = @compileRCodeMultiWithRand_grow) ∧
    (@compileRCodeMultiWithRand_seq = @compileRCodeMultiWithRand_seq) ∧
    (@compileRCodeMultiWithRand_branch = @compileRCodeMultiWithRand_branch) ∧
    (@compileRCodeMultiWithRand_loop = @compileRCodeMultiWithRand_loop) ∧
    (@compileRCodeMultiWithRand_loopUntil = @compileRCodeMultiWithRand_loopUntil) ∧
    IsRegOnlyCode (extractOutputCode (r + 1) C 0) :=
  ⟨rBidirMultiMap_injective r C, rBidirSingleMap_injective r C, by simp, by simp, by simp, by simp,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    extractOutputCode_isRegOnlyCode (r + 1) C 0⟩

end CslibFrontierTests.WordRAMWordSizeCompile
