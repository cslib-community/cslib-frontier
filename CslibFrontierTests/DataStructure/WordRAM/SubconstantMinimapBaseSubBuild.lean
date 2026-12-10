/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapInit.BaseSubtablesBuild
import CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport
import CslibFrontierTests.DataStructure.WordRAM.SubconstantMinimapPowChoose
import CslibFrontierTests.DataStructure.WordRAM.SubconstantMinimapScanAct

/-!
# Native Word-RAM Tests for `MinimapInit.BaseSubtablesBuild`

Verifies stub-rejecting parameter-free (`¬ReadsWidth`) native `ExecWithin 64` execution for
`initBaseSubtablesGenProg` on `U' = 4, n' = 2, idBits = 2, chooseUn = 6, X = 2`, certifying
`powK[0] = 1`, `ChooseTabRep` (`4.choose 2 = 6`), `ElemTabRep`, `subTab` matching entry,
`y.mem ≠ x.mem` and `y ≠ x`, and sentinel word preservation `y.mem 80 = 42`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.DataStructure.WordRAM.SubconstantMinimapBaseSubBuild

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy
open Bitstream SchemeSampler LeafMinimap
open CslibFrontierTests.DataStructure.WordRAM KickTreeTestSupport SubconstantMinimapPowChoose
open SubconstantMinimapScanAct

private abbrev testBaseEnv : MinimapBaseSubEnv := { scan := testScanEnv, bufOff := 3400 }

private theorem dj {a b c d : ℕ} (h : b ≤ c ∨ d ≤ a := by decide) :
    DisjointIntervals a b c d := h

private theorem testBaseValid : testBaseEnv.Valid 2 90 :=
  { toScanValid := testScanValid
    scheme_tables_disjoint := dj, scheme_choose_disjoint := dj, scheme_elem_disjoint := dj,
    scheme_act_disjoint := dj, scheme_buf_disjoint := dj, tables_elem_disjoint := dj,
    tables_buf_disjoint := dj, choose_act_disjoint := dj, choose_buf_disjoint := dj,
    elem_buf_disjoint := dj, act_buf_disjoint := dj,
    baseEndBit_fits := by decide, baseFrontier_le := by decide }

private theorem not_mem_baseWriteRegion_80 : (80 : ℕ) ∉ testBaseEnv.writeRegion := fun h =>
  absurd (Set.mem_Ico.mp (show (80 : ℕ) ∈ Set.Ico _ _ from h)).2 (by decide)

private def initMem0 : ℕ → ℕ :=
  writeSlice 5 3584 3 64 (fun j => j % 6) 24 baseSentinelMem

private theorem initMem0_wf : Memory.WellFormed 64 ⟨initMem0, 90⟩ :=
  ⟨(by decide : Fits 64 90), fun a => writeSlice_lt_two_pow (by decide)
    (fun x => if h : x = 80 then h ▸ (by decide : baseSentinelMem 80 < 2 ^ 64)
      else by simp [baseSentinelMem, h]) a⟩

private theorem initMem0_80 : initMem0 80 = 42 := by
  dsimp only [initMem0]
  rw [writeSlice_outside (totalBits := 3656) (by decide) (by decide) (by decide) (by decide)]
  decide

private theorem initMem0_scheme (i : Fin 4) :
    IsPermSlice 5 (3584 + i.val * (6 * 3)) 3 64 6 (Equiv.refl (Fin 6)) initMem0 :=
  fun z => by
    have hz : i.val * 6 + z.val < 24 := by nlinarith [i.isLt, z.isLt]
    dsimp only [initMem0]
    rw [show 3584 + i.val * (6 * 3) + z.val * 3 = 3584 + (i.val * 6 + z.val) * 3 by omega,
      readBitsAt_writeSlice_self (by decide)
        (fun _ _ => (Nat.mod_lt _ (by decide)).trans (by decide)) hz,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt z.isLt]
    rfl

private theorem initMem0_powK0_zero : readBitsAt 5 200 16 64 initMem0 = 0 := by
  dsimp only [initMem0]
  rw [readBitsAt_writeSlice_disjoint (by decide) (Or.inl (by decide))]
  decide

private theorem testBaseEnv_fits : ∀ i, Fits testBaseEnv.mm.w (WordEncoding.encode testBaseEnv i) :=
  fun i => by
    fin_cases i
    all_goals decide

/-- Concrete native `ExecWithin 64` (`¬ReadsWidth`) end-to-end test for `initBaseSubtablesGenProg`
on `testBaseEnv` (`U' = 4, n' = 2, idBits = 2, chooseUn = 6, X = 2`), certifying `powK[0] = 1`,
`chooseTab[4, 2] = 6`, `elemTab` and `subTab` representations (`MinimapTablesRep`),
`y.mem ≠ x.mem`, `y ≠ x`, and sentinel word preservation `y.mem 80 = 42`. -/
theorem test_native_initBaseSubtablesGen :
    ∃ (s₀ : Memory.State) (r C : ℕ) (frontier : Fin r) (src : Fin 21 → Fin r)
      (c : Code .exact r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.regs ∘ src = WordEncoding.encode testBaseEnv ∧
      memoryState frontier x = s₀ ∧
      ExecWithin 64 c x y (C * (memoryCost (initBaseSubtablesGenProg testBaseEnv) s₀ + 1)) ∧
      readBitsAt 5 200 16 64 y.mem = 1 ∧
      readBitsAt 5 156 4 64 y.mem = 6 ∧
      ElemTabRep testBaseEnv.scan.elem y.mem ∧
      MinimapTablesRep testBaseEnv.mm 2 (fun _ => Equiv.refl (Fin 6)) y.mem ∧
      y.mem ≠ x.mem ∧ y ≠ x ∧ y.mem 80 = 42 := by
  have hft := initBaseSubtablesGenProg_ft (X := 2) (env := testBaseEnv)
    (scheme := fun _ => Equiv.refl (Fin 6)) (s := ⟨initMem0, 90⟩)
    testBaseValid initMem0_wf initMem0_scheme
  obtain ⟨r, C, frontier, src, _, c, hnw, hrun⟩ := runNativeShared realizes_initBaseSubtablesGen
  obtain ⟨x, y, _, hsrc, hms, hex, hm, _⟩ := hrun testBaseEnv.mm.w testBaseEnv ⟨initMem0, 90⟩
    testBaseEnv_fits initMem0_wf ⟨2, rfl, testBaseValid, initMem0_wf⟩ hft.validHistory
  rw [(rfl : testBaseEnv.mm.w = 64)] at hex
  have hmy : y.mem = ((Memory.spec testBaseEnv.mm.w).clientState ⟨initMem0, 90⟩
      (initBaseSubtablesGenProg testBaseEnv)).mem := congrArg Memory.State.mem hm
  obtain ⟨_, _, hrep, hch, helem, _⟩ := hft.post
  have hpow0 : readBitsAt 5 200 16 64 y.mem = 1 :=
    (congrArg (readBitsAt 5 200 16 64 ·) hmy).trans (hrep.powK_eq 0 (by decide))
  have hch42 : readBitsAt 5 156 4 64 y.mem = 6 :=
    (congrArg (readBitsAt 5 156 4 64 ·) hmy).trans (hch.choose_eq 4 (by decide) 2 (by decide))
  have hmn : y.mem ≠ x.mem := fun heq => one_ne_zero (hpow0.symm.trans ((congrArg
    (readBitsAt 5 200 16 64 ·) (heq.trans (congrArg Memory.State.mem hms))).trans
    initMem0_powK0_zero))
  exact ⟨⟨initMem0, 90⟩, r, C, frontier, src, c, x, y, hnw, hsrc, hms, hex, hpow0, hch42,
    hmy ▸ helem, hmy ▸ hrep, hmn, fun heq => hmn (congrArg Data.mem heq), by
      rw [congrFun hmy 80, hft.modifies.2 80 (by decide) not_mem_baseWriteRegion_80]
      exact initMem0_80⟩

end CslibFrontierTests.DataStructure.WordRAM.SubconstantMinimapBaseSubBuild
