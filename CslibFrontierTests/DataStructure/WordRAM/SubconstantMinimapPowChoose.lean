/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapInit.PowChoose
import CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport

/-!
# Native Word-RAM Tests for `MinimapInit.PowChoose`

Verifies stub-rejecting parameter-free (`¬ReadsWidth`) native `ExecWithin 64` execution for
`initPowKProg` and `initChooseProg` on `U' = 4, n' = 2, idBits = 2, chooseUn = 6, X = 2`,
certifying `powK` values, `ChooseTabRep`, `y.mem ≠ x.mem`, `y ≠ x`, and sentinel `y.mem 80 = 42`.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.SubconstantMinimapPowChoose

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapReplace
open CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport

/-- Concrete `MinimapEnv` fixture for native tests (`w = 64, U' = 4, n' = 2`). -/
abbrev testInitMm : MinimapEnv :=
  { w := 64, streamBase := 5, uLeaf := 4, nLeaf := 2, spillRadix := Spillover.spillUniv 2 2,
    hdrBits := 16, subEntryBits := 8, mmTabBitOff := 200, subTabOff := 248 }

/-- Concrete `MinimapReplaceLayout` fixture for native tests. -/
abbrev testInitRep : MinimapReplaceLayout :=
  { subBits := 4, slotBits := 4, transSubOff := 440, transMetaOff := 632, relocOff := 1208 }

/-- Concrete `MinimapInitEnv` fixture for native tests (`idBits = 2, chooseUn = 6`). -/
abbrev testInitEnv : MinimapInitEnv :=
  { mm := testInitMm, rep := testInitRep, idBits := 2, chooseUn := 6,
    schemeOff := 3584, chooseOff := 100, elemOff := 3200, actOff := 3300, bufOff := 3400 }

private def testMem0 : ℕ → ℕ := fun a => if a = 80 then 42 else 0

private theorem testState0_wf : Memory.WellFormed 64 ⟨testMem0, 90⟩ where
  frontier_fits := by decide
  mem_fits _ := by
    dsimp only [testMem0]
    split_ifs <;> decide

private theorem testValid4 : testInitEnv.Valid 2 90 where
  idBits_pos := by decide
  uLeaf_eq := by decide
  nLeaf_pos := by decide
  two_mul_nLeaf_le_uLeaf := by decide
  chooseUn_eq := by decide
  spillRadix_eq := rfl
  spillRadix_pos := by decide
  hdrUniv_le_pow := by decide
  subEntry_lt_pow := by decide
  chooseUn_lt_pow := by decide
  two_nLeaf_lt_slotBits := by decide
  idBits_succ_le_w := by decide
  hdrBits_le_w := by decide
  subEntryBits_le_w := by decide
  subBits_le_w := by decide
  three_slotBits_le_w := by decide
  subTabOff_eq := by decide
  transSubOff_eq := by decide
  transMetaOff_eq := by decide
  relocOff_eq := by decide
  disjoint_slices := by
    simp only [BitDisjoint]
    decide
  endBit_fits := by decide
  frontier_le := by decide

private theorem not_mem_writeRegion_80 : (80 : ℕ) ∉ testInitEnv.writeRegion := by
  have hwr : packedWords testInitEnv.writeEndBit 1 64 = 56 := by decide
  intro h
  rw [MinimapInitEnv.writeRegion, hwr, Set.mem_Ico] at h
  dsimp only [testInitEnv, testInitMm] at h
  omega

private theorem readBitsAt_testMem0_zero {off k : ℕ} (hoff : off < 2500) :
    readBitsAt 5 off k 64 testMem0 = 0 := by
  have h1 : testMem0 (5 + off / 64) = 0 := by
    unfold testMem0
    split_ifs <;> omega
  have h2 : testMem0 (5 + off / 64 + 1) = 0 := by
    unfold testMem0
    split_ifs <;> omega
  dsimp only [readBitsAt, readBitSlice]
  rw [h1, h2]
  simp only [Nat.zero_shiftRight, Nat.zero_and, Nat.zero_shiftLeft, Nat.xor_zero]

/-- Native `ExecWithin 64` (`¬ReadsWidth`) test of `initPowKProg` on `U' = 4, n' = 2, X = 2`. -/
theorem test_native_initPowK :
    let env := testInitEnv
    ∃ (s₀ : Memory.State) (r C : ℕ) (frontier : Fin r)
      (src : Fin 21 → Fin r) (c : Code .exact r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.regs ∘ src = WordEncoding.encode env ∧ memoryState frontier x = s₀ ∧
      ExecWithin 64 c x y (C * (memoryCost (initPowKProg env) s₀ + 1)) ∧
      (∀ k ≤ 2, readBitsAt 5 (200 + k * 16) 16 64 y.mem = env.mm.spillRadix ^ k) ∧
      y.mem 80 = 42 ∧ y.mem ≠ x.mem ∧ y ≠ x := by
  have hft := initPowKProg_framedTriple (X := 2) (env := testInitEnv) (s := ⟨testMem0, 90⟩)
    testValid4 testState0_wf
  obtain ⟨r, C, frontier, src, _, c, hnw, hrun⟩ := runNativeShared realizes_initPowK
  obtain ⟨x, y, _, hsrc, hms, hex, hm, _⟩ := hrun 64 testInitEnv ⟨testMem0, 90⟩
    (fun i => by fin_cases i <;> decide) testState0_wf
    ⟨2, rfl, testValid4, testState0_wf⟩ hft.validHistory
  have hmy : y.mem = ((Memory.spec 64).clientState ⟨testMem0, 90⟩
      (initPowKProg testInitEnv)).mem := congrArg Memory.State.mem hm
  have ⟨_, _, hpow, _⟩ := hft.post
  have hmn : y.mem ≠ x.mem := fun heq => by
    have hmeq : y.mem = testMem0 := heq.trans (congrArg Memory.State.mem hms)
    have hp0 := (hpow 0 (by decide)).symm.trans
      (congrArg (fun m => readBitsAt 5 (200 + 0 * 16) 16 64 m) (hmy.symm.trans hmeq))
    rw [readBitsAt_testMem0_zero (by decide)] at hp0
    simp at hp0
  have h80 : y.mem 80 = 42 :=
    (congrFun hmy 80).trans ((hft.modifies.2 80 (by decide) not_mem_writeRegion_80).trans
      (by decide))
  exact ⟨⟨testMem0, 90⟩, r, C, frontier, src, c, x, y, hnw, hsrc, hms, hex,
    fun k hk => hmy ▸ hpow k hk, h80, hmn, fun heq => hmn (congrArg Data.mem heq)⟩

/-- Native `ExecWithin 64` (`¬ReadsWidth`) test of `initChooseProg` on `U' = 4, n' = 2, X = 2`. -/
theorem test_native_initChoose :
    let env := testInitEnv
    ∃ (s₀ : Memory.State) (r C : ℕ) (frontier : Fin r)
      (src : Fin 21 → Fin r) (c : Code .exact r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.regs ∘ src = WordEncoding.encode env ∧ memoryState frontier x = s₀ ∧
      ExecWithin 64 c x y (C * (memoryCost (initChooseProg env) s₀ + 1)) ∧
      ChooseTabRep env.mm env.rep env.chooseOff y.mem ∧
      y.mem 80 = 42 ∧ y.mem ≠ x.mem ∧ y ≠ x := by
  have hft := initChooseProg_framedTriple (X := 2) (env := testInitEnv) (s := ⟨testMem0, 90⟩)
    testValid4 testState0_wf
  obtain ⟨r, C, frontier, src, _, c, hnw, hrun⟩ := runNativeShared realizes_initChoose
  obtain ⟨x, y, _, hsrc, hms, hex, hm, _⟩ := hrun 64 testInitEnv ⟨testMem0, 90⟩
    (fun i => by fin_cases i <;> decide) testState0_wf
    ⟨2, rfl, testValid4, testState0_wf⟩ hft.validHistory
  have hmy : y.mem = ((Memory.spec 64).clientState ⟨testMem0, 90⟩
      (initChooseProg testInitEnv)).mem := congrArg Memory.State.mem hm
  have ⟨_, _, hch, _⟩ := hft.post
  have hmn : y.mem ≠ x.mem := fun heq => by
    have hmeq : y.mem = testMem0 := heq.trans (congrArg Memory.State.mem hms)
    have hc0 := (hch.choose_eq 0 (by decide) 0 (by decide)).symm.trans
      (congrArg (fun m => readBitsAt 5 (100 + (0 * 3 + 0) * 4) 4 64 m) (hmy.symm.trans hmeq))
    rw [readBitsAt_testMem0_zero (by decide)] at hc0
    simp at hc0
  have h80 : y.mem 80 = 42 :=
    (congrFun hmy 80).trans ((hft.modifies.2 80 (by decide) not_mem_writeRegion_80).trans
      (by decide))
  exact ⟨⟨testMem0, 90⟩, r, C, frontier, src, c, x, y, hnw, hsrc, hms, hex,
    hmy ▸ hch, h80, hmn, fun heq => hmn (congrArg Data.mem heq)⟩

end CslibFrontierTests.DataStructure.WordRAM.SubconstantMinimapPowChoose

end
