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
`y.mem ≠ x.mem`, `y ≠ x`, sentinel word preservation `y.mem 80 = 42`, and updated `act` bits
at `3301` and `3303`.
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
    (writeSlice 5 3584 3 64 (fun j => j % 6) 24
      (writeSlice 5 3200 2 64 elemEntryVal 12 baseSentinelMem))

private theorem initTransMem_wf : Memory.WellFormed 64 ⟨initTransMem, 90⟩ :=
  ⟨(by decide : Fits 64 90), fun a =>
    writeSlice_lt_two_pow (by decide) (writeSlice_lt_two_pow (by decide)
      (writeSlice_lt_two_pow (by decide) (fun x =>
        if h : x = 80 then h ▸ (by decide : baseSentinelMem 80 < 2 ^ 64)
        else by simp [baseSentinelMem, h]))) a⟩

private theorem initTransMem_80 : initTransMem 80 = 42 := by
  dsimp only [initTransMem]
  rw [writeSlice_outside (totalBits := 160) (by decide) (by decide) (by decide) (by decide),
    writeSlice_outside (totalBits := 3656) (by decide) (by decide) (by decide) (by decide),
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
    readBitsAt_writeSlice_disjoint (by decide) (Or.inl (by omega)),
    readBitsAt_writeSlice_self (by decide) (fun j _ => elemEntryVal_lt j) hlt]
  dsimp only [elemEntryVal]
  simp only [hdiv, hmod, hsi, ↓reduceDIte]
  rfl

private theorem initTransMem_act3301_zero : readBitsAt 5 3301 1 64 initTransMem = 0 := by
  dsimp only [initTransMem]
  rw [readBitsAt_writeSlice_disjoint (by decide) (Or.inr (by decide)),
    readBitsAt_writeSlice_disjoint (by decide) (Or.inl (by decide)),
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

/-- Concrete native `ExecWithin 64` (`¬ReadsWidth`) test for `setupSPrimeActProg` on `testBaseEnv`
with replacement `(subIdx = 0, rOld = 0, xNew = 1)`, certifying `act` updates, `y.mem ≠ x.mem`,
`y ≠ x`, and sentinel word preservation `y.mem 80 = 42`. -/
theorem test_native_setupSPrimeAct :
    ∃ (s₀ : Memory.State) (r C : ℕ) (frontier : Fin r) (src : Fin 24 → Fin r)
      (c : Code .exact r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.regs ∘ src = WordEncoding.encode ((testBaseEnv, 0), (2, 1)) ∧
      memoryState frontier x = s₀ ∧
      ExecWithin 64 c x y
        (C * (memoryCost (setupSPrimeActProg ((testBaseEnv, 0), (2, 1))) s₀ + 1)) ∧
      readBitsAt 5 3301 1 64 y.mem = 1 ∧
      readBitsAt 5 3303 1 64 y.mem = 1 ∧
      y.mem ≠ x.mem ∧ y ≠ x ∧ y.mem 80 = 42 := by
  have hS0 : (Cslib.BitString.subsetEquiv 4 2).symm ⟨0, by decide⟩ = ⟨{2, 3}, by decide⟩ :=
    (Cslib.BitString.subsetEquiv 4 2).symm_apply_eq.mpr (Fin.ext (by
      rw [Cslib.BitString.val_subsetEquiv]
      decide))
  let S₀ : { S : Finset (Fin testBaseEnv.mm.uLeaf) // S.card = testBaseEnv.mm.nLeaf } :=
    (Cslib.BitString.subsetEquiv testBaseEnv.mm.uLeaf testBaseEnv.mm.nLeaf).symm ⟨0, by decide⟩
  let a₀ := S₀.val.orderEmbOfFin S₀.property ⟨0, by decide⟩
  let a₁ := S₀.val.orderEmbOfFin S₀.property ⟨1, by decide⟩
  have hS0_val : S₀.val = ({2, 3} : Finset (Fin 4)) := congrArg Subtype.val hS0
  have ha0_mem : a₀ ∈ ({2, 3} : Finset (Fin 4)) :=
    hS0_val ▸ S₀.val.orderEmbOfFin_mem S₀.property ⟨0, by decide⟩
  have ha1_mem : a₁ ∈ ({2, 3} : Finset (Fin 4)) :=
    hS0_val ▸ S₀.val.orderEmbOfFin_mem S₀.property ⟨1, by decide⟩
  have hlt01 : a₀ < a₁ :=
    (S₀.val.orderEmbOfFin S₀.property).strictMono (by decide : (0 : Fin 2) < 1)
  have hx0_eq : a₀ = (2 : Fin 4) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.lt_def]
      at ha0_mem ha1_mem hlt01 ⊢
    omega
  have hxn : (1 : Fin 4) ∉ S₀.val.erase a₀ := by
    rw [hx0_eq, show S₀.val = {2, 3} from congrArg Subtype.val hS0]
    decide
  have hft := setupSPrimeActProg_ft (X := 2) (env := testBaseEnv) (subIdx := 0)
    (rOld := ⟨0, by decide⟩) (xNew := ⟨1, by decide⟩) (s := ⟨initTransMem, 90⟩)
    testBaseValid initTransMem_wf (by decide) initTransMem_elem initTransMem_choose hxn
  dsimp only at hft
  rw [show a₀.val = 2 from congrArg Fin.val hx0_eq] at hft
  obtain ⟨r, C, frontier, src, _, c, hnw, hrun⟩ := runNativeShared realizes_setupSPrimeAct
  obtain ⟨x, y, _, hsrc, hms, hex, hm, _⟩ := hrun testBaseEnv.mm.w ((testBaseEnv, 0), (2, 1))
    ⟨initTransMem, 90⟩ testSetupInput_fits initTransMem_wf
    ⟨2, 0, by decide, by decide, by decide, testBaseValid, rfl, initTransMem_wf,
      initTransMem_elem, initTransMem_choose, congrArg Fin.val hx0_eq.symm, hxn⟩
    hft.validHistory
  rw [(rfl : testBaseEnv.mm.w = 64)] at hex
  have hmy : y.mem = ((Memory.spec 64).clientState ⟨initTransMem, 90⟩
      (setupSPrimeActProg ((testBaseEnv, 0), (2, 1)))).mem := congrArg Memory.State.mem hm
  obtain ⟨_, _, _, _, ha, _, _⟩ := hft.post
  have ha1 : readBitsAt 5 3301 1 64 y.mem = 1 := by
    have h1 := ha ⟨1, by decide⟩
    change readBitsAt 5 3301 1 64 _ = _ at h1
    rw [congrArg (readBitsAt 5 3301 1 64 ·) hmy, h1, ite_eq_left (Finset.mem_insert_self _ _)]
  have ha3 : readBitsAt 5 3303 1 64 y.mem = 1 := by
    have h3 := ha ⟨3, by decide⟩
    change readBitsAt 5 3303 1 64 _ = _ at h3
    rw [congrArg (readBitsAt 5 3303 1 64 ·) hmy, h3]
    exact ite_eq_left (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun heq =>
      (by decide : (3 : Fin 4) ≠ 2) (heq.trans hx0_eq),
      congrArg Subtype.val hS0 ▸ (by decide : (3 : Fin 4) ∈ ({2, 3} : Finset (Fin 4)))⟩))
  have hmn : y.mem ≠ x.mem := fun heq => one_ne_zero (ha1.symm.trans ((congrArg
    (readBitsAt 5 3301 1 64 ·) (heq.trans (congrArg Memory.State.mem hms))).trans
    initTransMem_act3301_zero))
  exact ⟨⟨initTransMem, 90⟩, r, C, frontier, src, c, x, y, hnw, hsrc, hms, hex, ha1, ha3,
    hmn, fun heq => hmn (congrArg Data.mem heq), by
      rw [congrFun hmy 80, hft.modifies.2 80 (by decide) not_mem_baseWriteRegion_80]
      exact initTransMem_80⟩

end CslibFrontierTests.DataStructure.WordRAM.SubconstantMinimapTransSetupMatch
