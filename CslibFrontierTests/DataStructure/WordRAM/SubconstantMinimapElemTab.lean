/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapInit.ElemTab
import CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport
import CslibFrontierTests.DataStructure.WordRAM.SubconstantMinimapPowChoose

/-!
# Native Word-RAM Tests for `MinimapInit.ElemTab`

Verifies stub-rejecting parameter-free (`¬ReadsWidth`) native `ExecWithin 64` execution for
`initElemProg` on `U' = 4, n' = 2, idBits = 2, chooseUn = 6, X = 2`, certifying `ElemTabRep`,
preserved `ChooseTabRep` (pre-state `s₀.mem` and post-state `y.mem`), `y.mem ≠ x.mem`, `y ≠ x`,
and preserved sentinel `s₀.mem 80 = 42` / `y.mem 80 = 42`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.DataStructure.WordRAM.SubconstantMinimapElemTab

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapReplace
open CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport
open CslibFrontierTests.DataStructure.WordRAM.SubconstantMinimapPowChoose

/-- Concrete `MinimapElemEnv` fixture reusing `testInitEnv` (`idBits = 2, elemOff = 3200`). -/
private abbrev testElemEnv : MinimapElemEnv :=
  { base := testInitEnv, idBits := 2, elemOff := 3200 }

private def testInitMem0 : ℕ → ℕ := fun a => if a = 80 then 42 else 0

private def testInitState0 : Memory.State := ⟨testInitMem0, 90⟩

private theorem testInitState0_wf : Memory.WellFormed 64 testInitState0 where
  frontier_fits := by decide
  mem_fits _ := by
    dsimp only [testInitState0, testInitMem0]
    split_ifs <;> decide

private theorem testElemValid : testElemEnv.Valid 2 90 where
  nLeaf_pos := by decide
  nLeaf_le_uLeaf := by decide
  spillRadix_eq := rfl
  spillRadix_pos := by decide
  hdrUniv_le_pow := by decide
  hdrBits_le_w := by decide
  subEntryBits_le_w := by decide
  subTabOff_eq := by decide
  two_nLeaf_lt_slotBits := by decide
  subBits_le_w := by decide
  three_slotBits_le_w := by decide
  transSubOff_eq := by decide
  transMetaOff_eq := by decide
  relocOff_eq := by decide
  two_mul_nLeaf_le_uLeaf := by decide
  chooseUn_eq := by decide
  chooseUn_lt_pow := by decide
  uLeaf_add_nLeaf_lt_pow := by decide
  tables_choose_disjoint := by
    simp only [DisjointIntervals]
    decide
  writeEndBit_fits := by decide
  frontier_le := by decide
  uLeaf_le_pow_idBits := by decide
  idBits_le_w := by decide
  pow_elem_disjoint := by
    simp only [DisjointIntervals]
    decide
  choose_elem_disjoint := by
    simp only [DisjointIntervals]
    decide
  elemWriteEndBit_fits := by decide
  elemFrontier_le := by decide

private theorem not_mem_initWriteRegion_80 : (80 : ℕ) ∉ testInitEnv.writeRegion := by
  have hwr : packedWords testInitEnv.writeEndBit 1 64 < 75 := by decide
  intro h
  change 80 ∈ Set.Ico 5 (5 + packedWords testInitEnv.writeEndBit 1 64) at h
  rw [Set.mem_Ico] at h
  omega

private theorem not_mem_writeRegion_80 : (80 : ℕ) ∉ testElemEnv.writeRegion := by
  have hwr : packedWords testElemEnv.writeEndBit 1 64 < 75 := by decide
  intro h
  change 80 ∈ Set.Ico 5 (5 + packedWords testElemEnv.writeEndBit 1 64) at h
  rw [Set.mem_Ico] at h
  omega

private theorem readBitsAt_testInitMem0_3202 : readBitsAt 5 3202 2 64 testInitMem0 = 0 := by
  have h1 : testInitMem0 55 = 0 := by decide
  have h2 : testInitMem0 56 = 0 := by decide
  dsimp only [readBitsAt, readBitSlice]
  rw [show 5 + 3202 / 64 = 55 by decide, h1, h2]
  simp only [Nat.zero_shiftRight, Nat.zero_and, Nat.zero_shiftLeft, Nat.xor_zero]

/-- Native `ExecWithin 64` (`¬ReadsWidth`) test of `initElemProg` on `U' = 4, n' = 2, X = 2`,
constructing the intermediate `ChooseTabRep` state directly from `initChooseProg_framedTriple`. -/
private theorem test_native_initElem :
    let env := testElemEnv
    ∃ (s₀ : Memory.State) (r C : ℕ) (frontier : Fin r)
      (src : Fin 18 → Fin r) (c : Code .exact r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.regs ∘ src = WordEncoding.encode env ∧ memoryState frontier x = s₀ ∧
      ChooseTabRep env.base.ctx.env env.base.ctx.layout env.base.chooseOff s₀.mem ∧
      s₀.mem 80 = 42 ∧
      ExecWithin 64 c x y (C * (memoryCost (initElemProg env) s₀ + 1)) ∧
      ElemTabRep env y.mem ∧
      ChooseTabRep env.base.ctx.env env.base.ctx.layout env.base.chooseOff y.mem ∧
      y.mem 80 = 42 ∧ y.mem ≠ x.mem ∧ y ≠ x := by
  have hch_ft := initChooseProg_framedTriple (X := 2) (env := testInitEnv) (s := testInitState0)
    testElemValid.toInitValid testInitState0_wf
  let s₀ : Memory.State := (Memory.spec 64).clientState testInitState0 (initChooseProg testInitEnv)
  obtain ⟨hwf₀, hfr₀, hch₀, hdisj₀⟩ := hch_ft.post
  have hv₀ : testElemEnv.Valid 2 s₀.frontier := hfr₀.symm ▸ testElemValid
  have hft := initElemProg_framedTriple (X := 2) (env := testElemEnv) (s := s₀) hv₀ hwf₀ hch₀
  obtain ⟨r, C, frontier, src, _, c, hnw, hrun⟩ := runNativeShared realizes_initElem
  obtain ⟨x, y, _, hsrc, hms, hex, hm, _⟩ := hrun 64 testElemEnv s₀
    (fun i => by fin_cases i <;> decide) hwf₀ ⟨2, rfl, hv₀, hwf₀, hch₀⟩ hft.validHistory
  have hmy : y.mem = ((Memory.spec 64).clientState s₀ (initElemProg testElemEnv)).mem :=
    congrArg Memory.State.mem hm
  have ⟨_, _, hch, hel, _⟩ := hft.post
  have h3202_0 : readBitsAt 5 3202 2 64 s₀.mem = 0 :=
    (hdisj₀ 3202 2 (Or.inr (by decide))).trans readBitsAt_testInitMem0_3202
  have hmn : y.mem ≠ x.mem := fun heq => by
    have hmeq : y.mem = s₀.mem := heq.trans (congrArg Memory.State.mem hms)
    have he1 := (hel ⟨0, by decide⟩ ⟨1, by decide⟩).symm.trans
      (congrArg (fun m => readBitsAt 5 (3200 + (0 * 2 + 1) * 2) 2 64 m) (hmy.symm.trans hmeq))
    dsimp only [testElemEnv, testInitEnv, testInitMm] at he1
    rw [show 3200 + (0 * 2 + 1) * 2 = 3202 by decide, h3202_0] at he1
    set S := (Cslib.BitString.subsetEquiv 4 2).symm ⟨0, by decide⟩
    have hlt := (S.val.orderEmbOfFin S.property).strictMono
      (by decide : (⟨0, by decide⟩ : Fin 2) < ⟨1, by decide⟩)
    change (S.val.orderEmbOfFin S.property ⟨0, by decide⟩).val <
      (S.val.orderEmbOfFin S.property ⟨1, by decide⟩).val at hlt
    change (S.val.orderEmbOfFin S.property ⟨1, by decide⟩).val = 0 at he1
    omega
  have h80_0 : s₀.mem 80 = 42 :=
    (hch_ft.modifies.2 80 (by decide) not_mem_initWriteRegion_80).trans (by decide)
  have h80 : y.mem 80 = 42 := (congrFun hmy 80).trans
    ((hft.modifies.2 80 (hfr₀.symm ▸ (by decide : 80 < 90)) not_mem_writeRegion_80).trans h80_0)
  exact ⟨s₀, r, C, frontier, src, c, x, y, hnw, hsrc, hms, hch₀, h80_0, hex,
    hmy ▸ hel, hmy ▸ hch, h80, hmn, fun heq => hmn (congrArg Data.mem heq)⟩

end CslibFrontierTests.DataStructure.WordRAM.SubconstantMinimapElemTab
