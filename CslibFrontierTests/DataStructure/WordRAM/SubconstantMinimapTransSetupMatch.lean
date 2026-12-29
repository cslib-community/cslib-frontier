/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapInit.TransSetupMatch
import CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport
import CslibFrontierTests.DataStructure.WordRAM.SubconstantMinimapPowChoose
import CslibFrontierTests.DataStructure.WordRAM.SubconstantMinimapScanAct

/-!
# Native Word-RAM Tests for `MinimapInit.TransSetupMatch`

Verifies stub-rejecting parameter-free (`¬ReadsWidth`) native `ExecWithin 64` execution for
`setupSPrimeActProg` on `U' = 4, n' = 2, idBits = 2, chooseUn = 6, X = 2`, certifying
`y.mem ≠ x.mem`, `y ≠ x`, sentinel word preservation `y.mem 80 = 42`, output registers
`y.regs (dst 0) = 1` and `y.regs (dst 1) = 0`, and updated `act` bits at `3301`, `3302`, `3303`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.DataStructure.WordRAM.SubconstantMinimapTransSetupMatch

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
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

private noncomputable def initTransMem : ℕ → ℕ :=
  writeSlice 5 100 4 64 (fun idx => (idx / 3).choose (idx % 3)) 15
    (writeSlice 5 3200 2 64 elemEntryVal 12 baseSentinelMem)

private theorem initTransMem_wf : Memory.WellFormed 64 ⟨initTransMem, 90⟩ :=
  ⟨(by decide : Fits 64 90), fun a =>
    writeSlice_lt_two_pow (by decide) (writeSlice_lt_two_pow (by decide) (fun x =>
      if h : x = 80 then h ▸ (by decide : baseSentinelMem 80 < 2 ^ 64)
      else by simp [baseSentinelMem, h])) a⟩

private theorem initTransMem_80 : initTransMem 80 = 42 := by
  dsimp only [initTransMem]
  rw [writeSlice_outside (totalBits := 160) (by decide) (by decide) (by decide) (by decide),
    writeSlice_outside (totalBits := 3224) (by decide) (by decide) (by decide) (by decide)]
  decide

private theorem initTransMem_choose :
    ChooseTabRep testBaseEnv.mm testBaseEnv.rep 100 initTransMem :=
  ⟨fun m hm j hj => by
    dsimp only [testBaseEnv, testScanEnv, testElemEnv, testInitEnv] at hm hj
    have hlt : m * 3 + j < 15 := by omega
    have hdiv : (m * (2 + 1) + j) / 3 = m := by omega
    have hmod : (m * (2 + 1) + j) % 3 = j := by omega
    dsimp only [initTransMem, testBaseEnv, testScanEnv, testElemEnv, testInitEnv]
    rw [readBitsAt_writeSlice_self (by decide) (fun k hk => by
      have h1 : (k / 3).choose (k % 3) ≤ Nat.choose 4 (k % 3) :=
        Nat.choose_le_choose _ (by omega : k / 3 ≤ 4)
      have h2 : ∀ r : Fin 3, Nat.choose 4 r.val < 2 ^ 4 := by decide
      exact lt_of_le_of_lt h1 (h2 ⟨k % 3, Nat.mod_lt k (by decide)⟩)) hlt, hdiv, hmod]⟩

private theorem initTransMem_elem : ElemTabRep testBaseEnv.scan.elem initTransMem := fun si r => by
  have hch : testScanEnv.elem.base.ctx.env.uLeaf.choose testScanEnv.elem.base.ctx.env.nLeaf = 6 :=
    by decide
  have hsi : si.val < 6 := hch ▸ si.isLt
  have hr : r.val < 2 := r.isLt
  have hlt : si.val * 2 + r.val < 12 := by omega
  have hdiv : (si.val * 2 + r.val) / 2 = si.val := by omega
  have hmod : (si.val * 2 + r.val) % 2 = r.val := by omega
  dsimp only [initTransMem, testBaseEnv, testScanEnv, testElemEnv]
  rw [readBitsAt_writeSlice_disjoint (by decide) (Or.inr (by omega)),
    readBitsAt_writeSlice_self (by decide) (fun j _ => elemEntryVal_lt j) hlt]
  dsimp only [elemEntryVal]
  simp only [hdiv, hmod, hsi, ↓reduceDIte]
  rfl

private theorem initTransMem_act3301_zero : readBitsAt 5 3301 1 64 initTransMem = 0 := by
  dsimp only [initTransMem]
  rw [readBitsAt_writeSlice_disjoint (by decide) (Or.inr (by decide)),
    readBitsAt_writeSlice_disjoint (by decide) (Or.inr (by decide))]
  dsimp only [baseSentinelMem, readBitsAt, readBitSlice]
  rw [show 5 + 3301 / 64 = 56 by decide]
  decide

private theorem testBaseEnv_fits : ∀ i, Fits testBaseEnv.mm.w (WordEncoding.encode testBaseEnv i) :=
  fun i => by
    fin_cases i
    all_goals decide

private theorem testSetupInput_fits :
    ∀ i, Fits testBaseEnv.mm.w (WordEncoding.encode ((testBaseEnv, 0), (2, 1)) i) :=
  fits_prod (fits_prod testBaseEnv_fits fits_nat) (fits_prod fits_nat fits_nat)

private theorem test_S0_props :
    let S₀ := (Cslib.BitString.subsetEquiv 4 2).symm ⟨0, by decide⟩
    let a₀ := S₀.val.orderEmbOfFin S₀.property ⟨0, by decide⟩
    S₀.val = {2, 3} ∧ a₀ = 2 ∧ S₀.val.erase a₀ = {3} := by
  intro S₀ a₀
  have hS0 : S₀.val = ({2, 3} : Finset (Fin 4)) := congrArg Subtype.val
    ((Cslib.BitString.subsetEquiv 4 2).symm_apply_eq.mpr (Fin.ext
      ((Cslib.BitString.val_subsetEquiv ⟨{2, 3}, by decide⟩).trans (by decide)).symm))
  have hlt : a₀ < S₀.val.orderEmbOfFin S₀.property ⟨1, by decide⟩ :=
    (S₀.val.orderEmbOfFin S₀.property).strictMono (by decide : (0 : Fin 2) < 1)
  have hm0 : a₀ ∈ ({2, 3} : Finset (Fin 4)) :=
    hS0 ▸ S₀.val.orderEmbOfFin_mem S₀.property ⟨0, by decide⟩
  have hm1 : S₀.val.orderEmbOfFin S₀.property ⟨1, by decide⟩ ∈ ({2, 3} : Finset (Fin 4)) :=
    hS0 ▸ S₀.val.orderEmbOfFin_mem S₀.property ⟨1, by decide⟩
  have ha0 : a₀ = 2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.lt_def] at hm0 hm1 hlt ⊢
    omega
  exact ⟨hS0, ha0, (congrArg (·.erase a₀) hS0).trans
    (ha0 ▸ (by decide : ({2, 3} : Finset (Fin 4)).erase 2 = {3}))⟩

/-- Concrete native `ExecWithin 64` (`¬ReadsWidth`) test for `setupSPrimeActProg` on `testBaseEnv`
with replacement `(subIdx = 0, rOld = 0, xNew = 1)`, certifying `act` updates (`act[1] = 1`,
`act[2] = 0`, `act[3] = 1`), return registers (`y.regs (dst 0) = 1`, `y.regs (dst 1) = 0`),
`y.mem ≠ x.mem`, `y ≠ x`, and sentinel word preservation `y.mem 80 = 42`. -/
theorem test_native_setupSPrimeAct :
    ∃ (s₀ : Memory.State) (r C : ℕ) (frontier : Fin r) (src : Fin 24 → Fin r)
      (dst : Fin 2 → Fin r) (c : Code .exact r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.regs ∘ src = WordEncoding.encode ((testBaseEnv, 0), (2, 1)) ∧
      memoryState frontier x = s₀ ∧
      ExecWithin 64 c x y
        (C * (memoryCost (setupSPrimeActProg ((testBaseEnv, 0), (2, 1))) s₀ + 1)) ∧
      y.regs (dst 0) = 1 ∧ y.regs (dst 1) = 0 ∧
      readBitsAt 5 3301 1 64 y.mem = 1 ∧
      readBitsAt 5 3302 1 64 y.mem = 0 ∧
      readBitsAt 5 3303 1 64 y.mem = 1 ∧
      y.mem ≠ x.mem ∧ y ≠ x ∧ y.mem 80 = 42 := by
  let S₀ : { S : Finset (Fin testBaseEnv.mm.uLeaf) // S.card = testBaseEnv.mm.nLeaf } :=
    (Cslib.BitString.subsetEquiv testBaseEnv.mm.uLeaf testBaseEnv.mm.nLeaf).symm ⟨0, by decide⟩
  let a₀ := S₀.val.orderEmbOfFin S₀.property ⟨0, by decide⟩
  obtain ⟨_, hx0_eq, hS0_erase⟩ := test_S0_props
  have hxn : (1 : Fin 4) ∉ S₀.val.erase a₀ :=
    hS0_erase.symm ▸ (by decide : (1 : Fin 4) ∉ ({3} : Finset (Fin 4)))
  have hft := setupSPrimeActProg_ft (X := 2) (env := testBaseEnv) (subIdx := 0)
    (rOld := ⟨0, by decide⟩) (xNew := ⟨1, by decide⟩) (s := ⟨initTransMem, 90⟩)
    testBaseValid initTransMem_wf (by decide) initTransMem_elem initTransMem_choose hxn
  dsimp only at hft
  rw [show a₀.val = 2 from congrArg Fin.val hx0_eq] at hft
  obtain ⟨r, C, frontier, src, dst, c, hnw, hrun⟩ :=
    runNativeShared realizesBounded_setupSPrimeAct.toRealizes
  obtain ⟨x, y, _, hsrc, hms, hex, hm, hret⟩ := hrun testBaseEnv.mm.w ((testBaseEnv, 0), (2, 1))
    ⟨initTransMem, 90⟩ testSetupInput_fits initTransMem_wf
    ⟨2, 0, by decide, by decide, by decide, testBaseValid, rfl, initTransMem_wf,
      initTransMem_elem, initTransMem_choose, congrArg Fin.val hx0_eq.symm, hxn⟩
    hft.validHistory
  rw [(rfl : testBaseEnv.mm.w = 64)] at hex
  have hmy : y.mem = ((Memory.spec 64).clientState ⟨initTransMem, 90⟩
      (setupSPrimeActProg ((testBaseEnv, 0), (2, 1)))).mem := congrArg Memory.State.mem hm
  obtain ⟨_, _, hres1, hres2, ha, _, _⟩ := hft.post
  let S' : { T : Finset (Fin 4) // T.card = 2 } :=
    ⟨insert (1 : Fin 4) (S₀.val.erase a₀), sPrime_card_eq S₀.property ⟨0, by decide⟩ hxn⟩
  have hS' : insert (1 : Fin 4) (S₀.val.erase a₀) = {1, 3} :=
    (congrArg (insert (1 : Fin 4)) hS0_erase).trans
      (by decide : insert (1 : Fin 4) ({3} : Finset (Fin 4)) = {1, 3})
  have hd0 : y.regs (dst 0) = 1 := ((hret 0).trans hres1).trans ((congrArg
    (fun T => (Cslib.BitString.subsetEquiv 4 2 T).val) (Subtype.ext hS')).trans
    ((Cslib.BitString.val_subsetEquiv ⟨{1, 3}, by decide⟩).trans (by decide)))
  have hd1 : y.regs (dst 1) = 0 := by
    have hr := (hret 1).trans hres2
    let idx := (S'.val.orderIsoOfFin S'.property).symm ⟨1, Finset.mem_insert_self _ _⟩
    by_contra hne
    have h01 : (⟨0, by decide⟩ : Fin 2) < idx :=
      Fin.pos_of_ne_zero fun h => hne (hr.trans (congrArg Fin.val h))
    have hlt := (S'.val.orderEmbOfFin S'.property).strictMono h01
    have hme : S'.val.orderEmbOfFin S'.property ⟨0, by decide⟩ ∈ ({1, 3} : Finset (Fin 4)) :=
      hS' ▸ S'.val.orderEmbOfFin_mem S'.property ⟨0, by decide⟩
    have hap : (S'.val.orderEmbOfFin S'.property idx : Fin 4) = 1 :=
      congrArg Subtype.val ((S'.val.orderIsoOfFin S'.property).apply_symm_apply
        ⟨1, Finset.mem_insert_self _ _⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.lt_def] at hme hlt hap
    omega
  have ha1 : readBitsAt 5 3301 1 64 y.mem = 1 := (congrArg (readBitsAt 5 3301 1 64 ·) hmy).trans
    ((ha ⟨1, by decide⟩).trans
      (ite_eq_left (hS'.symm ▸ (by decide : (1 : Fin 4) ∈ ({1, 3} : Finset (Fin 4))))))
  have ha2 : readBitsAt 5 3302 1 64 y.mem = 0 := (congrArg (readBitsAt 5 3302 1 64 ·) hmy).trans
    ((ha ⟨2, by decide⟩).trans
      (ite_eq_right (hS'.symm ▸ (by decide : (2 : Fin 4) ∉ ({1, 3} : Finset (Fin 4))))))
  have ha3 : readBitsAt 5 3303 1 64 y.mem = 1 := (congrArg (readBitsAt 5 3303 1 64 ·) hmy).trans
    ((ha ⟨3, by decide⟩).trans
      (ite_eq_left (hS'.symm ▸ (by decide : (3 : Fin 4) ∈ ({1, 3} : Finset (Fin 4))))))
  have hmn : y.mem ≠ x.mem := fun heq => one_ne_zero (ha1.symm.trans ((congrArg
    (readBitsAt 5 3301 1 64 ·) (heq.trans (congrArg Memory.State.mem hms))).trans
    initTransMem_act3301_zero))
  exact ⟨⟨initTransMem, 90⟩, r, C, frontier, src, dst, c, x, y, hnw, hsrc, hms, hex, hd0, hd1,
    ha1, ha2, ha3, hmn, fun heq => hmn (congrArg Data.mem heq), (congrFun hmy 80).trans
      ((hft.modifies.2 80 (by decide) not_mem_baseWriteRegion_80).trans initTransMem_80)⟩

end CslibFrontierTests.DataStructure.WordRAM.SubconstantMinimapTransSetupMatch
