/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapInit.TransRound
import CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport
import CslibFrontierTests.DataStructure.WordRAM.SubconstantMinimapPowChoose
import CslibFrontierTests.DataStructure.WordRAM.SubconstantMinimapScanAct

/-!
# Native Word-RAM Tests for `MinimapInit.TransRound`

Verifies stub-rejecting parameter-free (`¬ReadsWidth`) native `ExecWithin 64` execution for
`transCommitLoopProg` and `transRunRoundLoopProg` on `U' = 4, n' = 2, idBits = 2, chooseUn = 6`
and `X = 2` with replacement `(subIdx = 0, rOld = 0, xNew = 1)` writing `row = 0` of `relocTab`,
certifying nonzero slot population in `relocTab`, `y.mem ≠ x.mem`, `y ≠ x`, and sentinel word
`y.mem 80 = 42`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.DataStructure.WordRAM.SubconstantMinimapTransRound

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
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

private noncomputable def roundMem0 : ℕ → ℕ :=
  writeSlice 5 3303 1 64 (fun _ => 1) 3
    (writeBitsAt 5 3301 1 64
      (writeSlice 5 3584 3 64 (fun j => j % 6) 24
        (writeSlice 5 3200 2 64 elemEntryVal 12 baseSentinelMem)) 1)

private theorem roundMem0_wf : Memory.WellFormed 64 ⟨roundMem0, 90⟩ :=
  ⟨(by decide : Fits 64 90), fun a =>
    writeSlice_lt_two_pow (by decide) (fun b =>
      writeBitsAt_lt_two_pow (by decide)
        (writeSlice_lt_two_pow (by decide) (writeSlice_lt_two_pow (by decide) (fun x =>
          if h : x = 80 then h ▸ (by decide : baseSentinelMem 80 < 2 ^ 64)
          else by simp [baseSentinelMem, h]))) 1 b) a⟩

private theorem roundMem0_80 : roundMem0 80 = 42 := by
  dsimp only [roundMem0]
  rw [writeSlice_outside (totalBits := 3306) (by decide) (by decide) (by decide) (by decide),
    writeBitsAt_outside (totalBits := 3302) (by decide) (by decide) _ _ (by decide),
    writeSlice_outside (totalBits := 3656) (by decide) (by decide) (by decide) (by decide),
    writeSlice_outside (totalBits := 3224) (by decide) (by decide) (by decide) (by decide)]
  decide

private theorem roundMem0_elem : ElemTabRep testBaseEnv.scan.elem roundMem0 := fun si r => by
  have hch : testScanEnv.elem.base.ctx.env.uLeaf.choose testScanEnv.elem.base.ctx.env.nLeaf = 6 :=
    by decide
  have hsi : si.val < 6 := hch ▸ si.isLt
  have hr : r.val < 2 := r.isLt
  have hlt : si.val * 2 + r.val < 12 := by omega
  have hdiv : (si.val * 2 + r.val) / 2 = si.val := by omega
  have hmod : (si.val * 2 + r.val) % 2 = r.val := by omega
  dsimp only [roundMem0, testBaseEnv, testScanEnv, testElemEnv]
  rw [readBitsAt_writeSlice_disjoint (by decide) (Or.inl (by omega)),
    readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inr (by omega)),
    readBitsAt_writeSlice_disjoint (by decide) (Or.inl (by omega)),
    readBitsAt_writeSlice_self (by decide) (fun j _ => elemEntryVal_lt j) hlt]
  dsimp only [elemEntryVal]
  simp only [hdiv, hmod, hsi, ↓reduceDIte]
  rfl

private theorem roundMem0_sch (i : Fin testBaseEnv.mm.uLeaf) :
    IsPermSlice testBaseEnv.mm.streamBase
      (testBaseEnv.schemeOff + i.val * ((testBaseEnv.mm.uLeaf + testBaseEnv.mm.nLeaf) *
        (testBaseEnv.idBits + 1))) (testBaseEnv.idBits + 1) testBaseEnv.mm.w
      (testBaseEnv.mm.uLeaf + testBaseEnv.mm.nLeaf) (Equiv.refl (Fin 6)) roundMem0 := by
  intro z
  dsimp only [roundMem0, testBaseEnv, testScanEnv, testElemEnv, testInitEnv, testInitMm,
    MinimapBaseSubEnv.mm, MinimapBaseSubEnv.schemeOff, MinimapBaseSubEnv.idBits] at *
  have hi : i.val < 4 := i.isLt
  have hz : z.val < 6 := z.isLt
  have hlt : i.val * 6 + z.val < 24 := by omega
  have hmod : (i.val * 6 + z.val) % 6 = z.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt z.isLt
  rw [readBitsAt_writeSlice_disjoint (by decide) (Or.inr (by omega)),
    readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inl (by omega)),
    show 3584 + i.val * ((4 + 2) * (2 + 1)) + z.val * (2 + 1) =
      3584 + (i.val * 6 + z.val) * 3 by omega,
    readBitsAt_writeSlice_self (by decide)
      (fun j _ => (Nat.mod_lt j (by decide)).trans (by decide)) hlt, hmod]
  rfl

private theorem roundMem0_act0 (off : ℕ) (ho : off = 3300 ∨ off = 3302) :
    readBitsAt 5 off 1 64 roundMem0 = 0 := by
  dsimp only [roundMem0]
  rw [readBitsAt_writeSlice_disjoint (by decide) (Or.inl (by omega)),
    readBitsAt_writeBitsAt_of_disjoint (by decide) (by
      rcases ho with rfl | rfl
      all_goals decide),
    readBitsAt_writeSlice_disjoint (by decide) (Or.inl (by omega)),
    readBitsAt_writeSlice_disjoint (by decide) (Or.inr (by omega))]
  rcases ho with rfl | rfl
  all_goals
    dsimp only [baseSentinelMem, readBitsAt, readBitSlice]
    rw [show 5 + 3300 / 64 = 56 by decide]
    decide

private theorem roundMem0_actA (u : Fin 4) :
    readBitsAt testBaseEnv.mm.streamBase (testBaseEnv.actOff + u.val) 1 testBaseEnv.mm.w
      roundMem0 = if u ∈ ({1, 3} : Finset (Fin 4)) then 1 else 0 := by
  fin_cases u
  · exact roundMem0_act0 3300 (Or.inl rfl)
  · dsimp only [roundMem0, testBaseEnv, testScanEnv]
    rw [readBitsAt_writeSlice_disjoint (by decide) (Or.inl (by decide)),
      readBitsAt_writeBitsAt_self _ _ _ _ _ (by decide)]
    decide
  · exact roundMem0_act0 3302 (Or.inr rfl)
  · dsimp only [roundMem0, testBaseEnv, testScanEnv, MinimapBaseSubEnv.actOff]
    rw [show (3300 : ℕ) + 3 = 3303 + 0 * 1 by decide,
      readBitsAt_writeSlice_self (by decide) (fun _ _ => by decide) (by decide)]
    decide

private theorem roundMem0_actB (b : Fin 2) :
    readBitsAt testBaseEnv.mm.streamBase (testBaseEnv.actOff + testBaseEnv.mm.uLeaf + b.val) 1
      testBaseEnv.mm.w roundMem0 = 1 := by
  fin_cases b
  all_goals
    dsimp only [roundMem0, testBaseEnv, testScanEnv, testElemEnv, testInitEnv, testInitMm,
      MinimapBaseSubEnv.actOff, MinimapBaseSubEnv.mm]
  · rw [show (3300 : ℕ) + 4 + 0 = 3303 + 1 * 1 by decide,
      readBitsAt_writeSlice_self (by decide) (fun _ _ => by decide) (by decide)]
  · rw [show (3300 : ℕ) + 4 + 1 = 3303 + 2 * 1 by decide,
      readBitsAt_writeSlice_self (by decide) (fun _ _ => by decide) (by decide)]

private theorem roundMem0_reloc_zero (j : ℕ) (hj : j = 1208 ∨ j = 1218) :
    readBitsAt 5 j 4 64 roundMem0 = 0 := by
  rcases hj with rfl | rfl
  all_goals
    dsimp only [roundMem0]
    rw [readBitsAt_writeSlice_disjoint (by decide) (Or.inl (by omega)),
      readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inr (by omega)),
      readBitsAt_writeSlice_disjoint (by decide) (Or.inl (by omega)),
      readBitsAt_writeSlice_disjoint (by decide) (Or.inl (by omega))]
    dsimp only [baseSentinelMem, readBitsAt, readBitSlice]
    decide

private theorem testBaseEnv_fits : ∀ i, Fits testBaseEnv.mm.w (WordEncoding.encode testBaseEnv i) :=
  fun i => by
    fin_cases i
    all_goals decide

private theorem testRowArgs_fits :
    ∀ i, Fits testBaseEnv.mm.w (WordEncoding.encode (⟨⟨0, 0, 1⟩, 0⟩ : TransRowArgs) i) :=
  fun i => by
    fin_cases i
    all_goals decide

private theorem testCommitInput_fits :
    ∀ i, Fits testBaseEnv.mm.w
      (WordEncoding.encode (((testBaseEnv, (⟨⟨0, 0, 1⟩, 0⟩ : TransRowArgs)), 0), 2) i) :=
  fits_prod (fits_prod (fits_prod testBaseEnv_fits testRowArgs_fits) fits_nat) fits_nat

private theorem testRoundInput_fits :
    ∀ i, Fits testBaseEnv.mm.w
      (WordEncoding.encode (((testBaseEnv, (⟨⟨0, 0, 1⟩, 0⟩ : TransRowArgs)), 0), 4) i) :=
  fits_prod (fits_prod (fits_prod testBaseEnv_fits testRowArgs_fits) fits_nat) fits_nat

private theorem test_S0_props :
    let S₀ := (Cslib.BitString.subsetEquiv 4 2).symm ⟨0, by decide⟩
    let a₀ := S₀.val.orderEmbOfFin S₀.property ⟨0, by decide⟩
    S₀.val = {2, 3} ∧ a₀ = 2 ∧ S₀.val.orderEmbOfFin S₀.property ⟨1, by decide⟩ = 3 ∧
      insert (1 : Fin 4) (S₀.val.erase a₀) = {1, 3} ∧ (1 : Fin 4) ∉ S₀.val.erase a₀ := by
  intro S₀ a₀
  have hS0 : S₀.val = ({2, 3} : Finset (Fin 4)) := congrArg Subtype.val
    ((Cslib.BitString.subsetEquiv 4 2).symm_apply_eq.mpr (Fin.ext
      ((Cslib.BitString.val_subsetEquiv ⟨{2, 3}, by decide⟩).trans (by decide)).symm))
  have ha0_mem : a₀ ∈ ({2, 3} : Finset (Fin 4)) :=
    hS0 ▸ S₀.val.orderEmbOfFin_mem S₀.property ⟨0, by decide⟩
  have ha1_mem : S₀.val.orderEmbOfFin S₀.property ⟨1, by decide⟩ ∈ ({2, 3} : Finset (Fin 4)) :=
    hS0 ▸ S₀.val.orderEmbOfFin_mem S₀.property ⟨1, by decide⟩
  have hlt01 : a₀ < S₀.val.orderEmbOfFin S₀.property ⟨1, by decide⟩ :=
    (S₀.val.orderEmbOfFin S₀.property).strictMono (by decide : (0 : Fin 2) < 1)
  have hx01 : a₀ = (2 : Fin 4) ∧ S₀.val.orderEmbOfFin S₀.property ⟨1, by decide⟩ = (3 : Fin 4) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.lt_def]
      at ha0_mem ha1_mem hlt01 ⊢
    omega
  have hS'_eq : insert (1 : Fin 4) (S₀.val.erase a₀) = {1, 3} := by
    rw [hS0, hx01.1]
    decide
  have hxn : (1 : Fin 4) ∉ S₀.val.erase a₀ := by
    rw [hS0, hx01.1]
    decide
  exact ⟨hS0, hx01.1, hx01.2, hS'_eq, hxn⟩

private noncomputable def commitMem0 : ℕ → ℕ :=
  writeBitsAt 5 3404 4 64 roundMem0 2

private theorem commitMem0_wf : Memory.WellFormed 64 ⟨commitMem0, 90⟩ :=
  ⟨roundMem0_wf.frontier_fits, fun a =>
    writeBitsAt_lt_two_pow (base := 5) (bitPos := 3404) (k := 4) (w := 64) (by decide)
      (fun addr => roundMem0_wf.mem_fits addr) 2 a⟩

private theorem test_roundMatch_1 :
    DynamicMatching.roundMatchOpt (U' := 4) (n' := 2) (Equiv.swap ⟨4, by decide⟩ ⟨5, by decide⟩)
      ({1, 3} : Finset (Fin 4)) (Finset.univ : Finset (Fin 2)) 1 = none := by
  refine Option.eq_none_iff_forall_ne_some.mpr fun b hb => ?_
  rw [DynamicMatching.roundMatchOpt_eq_some_iff] at hb
  rcases hb with ⟨_, _, ⟨_, hmin⟩ | ⟨hmax, _⟩⟩
  · have hle := hmin (Fin.castAdd 2 (3 : Fin 4)) (Or.inl ⟨3, by decide, rfl⟩) (by decide)
    fin_cases b
    all_goals exact absurd hle (by decide)
  · exact absurd (hmax (Fin.castAdd 2 (3 : Fin 4)) (Or.inl ⟨3, by decide, rfl⟩)) (by decide)

private theorem test_roundMatch_3 :
    DynamicMatching.roundMatchOpt (U' := 4) (n' := 2) (Equiv.swap ⟨4, by decide⟩ ⟨5, by decide⟩)
      ({1, 3} : Finset (Fin 4)) (Finset.univ : Finset (Fin 2)) 3 = some ⟨1, by decide⟩ := by
  rw [DynamicMatching.roundMatchOpt_eq_some_iff]
  refine ⟨by decide, by decide, .inl ⟨by decide, fun z hz hlt => ?_⟩⟩
  rcases hz with ⟨a', ha', rfl⟩ | ⟨b', _, rfl⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ha'
    rcases ha' with rfl | rfl
    all_goals exact absurd hlt (by decide)
  · have hb01 : b' = 0 ∨ b' = 1 := by
      simp only [Fin.ext_iff]
      omega
    rcases hb01 with rfl | rfl
    all_goals decide

/-- Concrete native `ExecWithin 64` (`¬ReadsWidth`) test for `transCommitLoopProg` on `testBaseEnv`
with replacement `(subIdx = 0, rOld = 0, xNew = 1, row = 0)`, exercising both `none` (`r = 0`) and
`some 1` (`r = 1`), certifying `actA[3] = 0`, `actB[1] = 0`, `reloc[1] = 1`, `y.mem ≠ x.mem`,
`y ≠ x`, and sentinel word preservation `y.mem 80 = 42`. -/
theorem test_native_transCommitLoop :
    ∃ (s₀ : Memory.State) (r C : ℕ) (frontier : Fin r) (src : Fin 27 → Fin r)
      (c : Code .exact r) (x y : Data r),
      ¬c.ReadsWidth ∧
      x.regs ∘ src =
        WordEncoding.encode (((testBaseEnv, (⟨⟨0, 0, 1⟩, 0⟩ : TransRowArgs)), 0), 2) ∧
      memoryState frontier x = s₀ ∧
      ExecWithin 64 c x y (C * (memoryCost (transCommitLoopProg
        (((testBaseEnv, (⟨⟨0, 0, 1⟩, 0⟩ : TransRowArgs)), 0), 2)) s₀ + 1)) ∧
      readBitsAt 5 3303 1 64 y.mem = 0 ∧
      readBitsAt 5 3305 1 64 y.mem = 0 ∧
      readBitsAt 5 1218 4 64 y.mem = 1 ∧
      y.mem ≠ x.mem ∧ y ≠ x ∧ y.mem 80 = 42 := by
  let S₀ : { S : Finset (Fin testBaseEnv.mm.uLeaf) // S.card = testBaseEnv.mm.nLeaf } :=
    (Cslib.BitString.subsetEquiv testBaseEnv.mm.uLeaf testBaseEnv.mm.nLeaf).symm ⟨0, by decide⟩
  let a₀ := S₀.val.orderEmbOfFin S₀.property ⟨0, by decide⟩
  obtain ⟨_, _, ha1_eq, hS'_eq, hxn⟩ := test_S0_props
  let π : DynamicMatching.RoundPerm 4 2 := Equiv.swap ⟨4, by decide⟩ ⟨5, by decide⟩
  have helem : ElemTabRep testBaseEnv.scan.elem commitMem0 := fun si r => by
    have hsi : si.val < 6 := (by decide : testBaseEnv.mm.uLeaf.choose testBaseEnv.mm.nLeaf = 6) ▸
      si.isLt
    have hr : r.val < 2 := r.isLt
    dsimp only [commitMem0]
    rw [readBitsAt_writeBitsAt_of_disjoint (base := 5) (bitPos := 3404) (k := 4) (w := 64)
      (by decide) (Or.inr (by omega))]
    exact roundMem0_elem si r
  have hA0 : ∀ u : Fin 4, readBitsAt testBaseEnv.mm.streamBase (testBaseEnv.actOff + u.val) 1
      testBaseEnv.mm.w commitMem0 = if u ∈ insert (1 : Fin 4) (S₀.val.erase a₀) then 1 else 0 :=
    fun u => by
      have hu : u.val < 4 := u.isLt
      dsimp only [commitMem0, testBaseEnv, testScanEnv, MinimapBaseSubEnv.actOff,
        MinimapBaseSubEnv.mm]
      rw [readBitsAt_writeBitsAt_of_disjoint (w := 64) (by decide) (Or.inr (by omega))]
      exact hS'_eq ▸ roundMem0_actA u
  have hB0 : ∀ b : Fin 2, readBitsAt testBaseEnv.mm.streamBase
      (testBaseEnv.actOff + testBaseEnv.mm.uLeaf + b.val) 1 testBaseEnv.mm.w commitMem0 =
      if b ∈ (Finset.univ : Finset (Fin 2)) then 1 else 0 := fun b => by
    have hb : b.val < 2 := b.isLt
    dsimp only [commitMem0]
    rw [readBitsAt_writeBitsAt_of_disjoint (w := 64) (by decide) (Or.inr (by
      dsimp only [testBaseEnv, testScanEnv, testElemEnv, testInitEnv, testInitMm,
        MinimapBaseSubEnv.actOff, MinimapBaseSubEnv.mm]
      omega))]
    simpa only [Finset.mem_univ, ↓reduceIte] using roundMem0_actB b
  have hbuf0_0 : readBitsAt 5 3400 4 64 commitMem0 = 0 := by
    dsimp only [commitMem0]
    rw [readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inr (by decide))]
    dsimp only [roundMem0]
    rw [readBitsAt_writeSlice_disjoint (by decide) (Or.inr (by decide)),
      readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inl (by decide)),
      readBitsAt_writeSlice_disjoint (by decide) (Or.inl (by decide)),
      readBitsAt_writeSlice_disjoint (by decide) (Or.inr (by decide))]
    dsimp only [baseSentinelMem, readBitsAt, readBitSlice]
    decide
  have hbuf0_1 : readBitsAt 5 3404 4 64 commitMem0 = 2 := by
    dsimp only [commitMem0]
    rw [readBitsAt_writeBitsAt_self _ _ _ _ _ (by decide)]
  have hft := transCommitLoopProg_ft (X := 2) (subIdx := 0) (row := 0) (env := testBaseEnv)
    (π := π) (rOld := ⟨0, by decide⟩) (xNew := (1 : Fin 4)) (s := ⟨commitMem0, 90⟩)
    testBaseValid commitMem0_wf (by decide) (by decide) helem hxn Finset.Subset.rfl hA0 hB0
    (fun r => by
      dsimp only [S₀, a₀]
      dsimp only [testBaseEnv, testScanEnv, testElemEnv, testInitEnv, testInitMm,
        MinimapBaseSubEnv.mm, MinimapBaseSubEnv.bufOff, MinimapBaseSubEnv.rep]
      have hr01 : r = ⟨0, by decide⟩ ∨ r = ⟨1, by decide⟩ := by
        have hrlt : r.val < 2 := r.isLt
        simp only [Fin.ext_iff]
        omega
      rcases hr01 with rfl | rfl
      · have h0_eq : (sPrimeElemEquiv ((Cslib.BitString.subsetEquiv 4 2).symm ⟨0, by decide⟩)
            ⟨0, by decide⟩ hxn ⟨0, by decide⟩).val = (1 : Fin 4) :=
          sPrimeElemEquiv_apply_val S₀ ⟨0, by decide⟩ hxn ⟨0, by decide⟩
        rw [h0_eq, hS'_eq, test_roundMatch_1]
        exact hbuf0_0
      · have h1_eq : (sPrimeElemEquiv ((Cslib.BitString.subsetEquiv 4 2).symm ⟨0, by decide⟩)
            ⟨0, by decide⟩ hxn ⟨1, by decide⟩).val = (3 : Fin 4) :=
          (sPrimeElemEquiv_apply_val S₀ ⟨0, by decide⟩ hxn ⟨1, by decide⟩).trans ha1_eq
        rw [h1_eq, hS'_eq, test_roundMatch_3]
        exact hbuf0_1)
  obtain ⟨r, C, frontier, src, _, c, hnw, hrun⟩ := runNativeShared realizes_transCommitLoop
  obtain ⟨x, y, _, hsrc, hms, hex, hm, _⟩ := hrun testBaseEnv.mm.w
    (((testBaseEnv, (⟨⟨0, 0, 1⟩, 0⟩ : TransRowArgs)), 0), 2) ⟨commitMem0, 90⟩
    testCommitInput_fits commitMem0_wf hft.1 hft.2.validHistory
  rw [(rfl : testBaseEnv.mm.w = 64)] at hex
  have hmy : y.mem = ((Memory.spec 64).clientState ⟨commitMem0, 90⟩
      (transCommitLoopProg (((testBaseEnv, (⟨⟨0, 0, 1⟩, 0⟩ : TransRowArgs)), 0), 2))).mem :=
    congrArg Memory.State.mem hm
  obtain ⟨_, _, hAu, hBb, hrel, _⟩ := hft.2.post
  have hm3 : readBitsAt 5 3303 1 64 y.mem = 0 := by
    have h1 := ((congrArg (readBitsAt 5 3303 1 64 ·) hmy).trans (hAu ⟨3, by decide⟩)).trans
      (congrArg (fun T => if (3 : Fin 4) ∈ (DynamicMatching.roundStep π (T, Finset.univ)).1
        then 1 else 0) hS'_eq)
    rw [DynamicMatching.roundStep_fst] at h1
    have hnf : (3 : Fin 4) ∉ Finset.filter (fun a => (DynamicMatching.roundMatchOpt π
        ({1, 3} : Finset (Fin 4)) Finset.univ a).isNone) {1, 3} := fun hm => by
      have h2 := (Finset.mem_filter.mp hm).2
      rw [test_roundMatch_3] at h2
      exact absurd h2 (by decide)
    simpa only [hnf, ↓reduceIte] using h1
  have hm5 : readBitsAt 5 3305 1 64 y.mem = 0 := by
    have h1 := ((congrArg (readBitsAt 5 3305 1 64 ·) hmy).trans (hBb ⟨1, by decide⟩)).trans
      (congrArg (fun T => if (⟨1, by decide⟩ : Fin 2) ∈
        (DynamicMatching.roundStep π (T, Finset.univ)).2 then 1 else 0) hS'_eq)
    rw [DynamicMatching.roundStep_snd] at h1
    have hnf : (⟨1, by decide⟩ : Fin 2) ∉ Finset.filter
        (fun b => ∀ a ∈ ({1, 3} : Finset (Fin 4)), DynamicMatching.roundMatchOpt π {1, 3}
          Finset.univ a ≠ some b) Finset.univ := fun hm =>
      (Finset.mem_filter.mp hm).2 3 (by decide) test_roundMatch_3
    simpa only [hnf, ↓reduceIte] using h1
  have hrl : readBitsAt 5 1218 4 64 y.mem = 1 := by
    have h1 := (congrArg (readBitsAt 5 1218 4 64 ·) hmy).trans (hrel ⟨1, by decide⟩)
    dsimp only [testBaseEnv, testScanEnv, testElemEnv, testInitEnv, testInitMm,
      MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at h1
    have h1_eq : (sPrimeElemEquiv ((Cslib.BitString.subsetEquiv 4 2).symm ⟨0, by decide⟩)
        ⟨0, by decide⟩ hxn ⟨1, by decide⟩).val = (3 : Fin 4) :=
      (sPrimeElemEquiv_apply_val S₀ ⟨0, by decide⟩ hxn ⟨1, by decide⟩).trans ha1_eq
    rw [h1_eq, hS'_eq, test_roundMatch_3] at h1
    exact h1
  have hcm_reloc : readBitsAt 5 1218 4 64 commitMem0 = 0 :=
    (readBitsAt_writeBitsAt_of_disjoint (base := 5) (bitPos := 3404) (k := 4) (w := 64)
      (by decide) (Or.inr (by decide)) roundMem0 2).trans (roundMem0_reloc_zero 1218 (Or.inr rfl))
  have hmn : y.mem ≠ x.mem := fun heq => absurd
    (hrl.symm.trans ((congrArg (readBitsAt 5 1218 4 64 ·)
      (heq.trans (congrArg Memory.State.mem hms))).trans hcm_reloc)) (by decide)
  have hcm80 : commitMem0 80 = 42 :=
    (writeBitsAt_outside (base := 5) (totalBits := 3408) (bitPos := 3404) (k := 4) (w := 64)
      (by decide) (by decide) roundMem0 2 (by decide)).trans roundMem0_80
  have h80 : y.mem 80 = 42 := (congrFun hmy 80).trans
    ((hft.2.modifies.2 80 (by decide) not_mem_baseWriteRegion_80).trans hcm80)
  exact ⟨⟨commitMem0, 90⟩, r, C, frontier, src, c, x, y, hnw, hsrc, hms, hex, hm3, hm5, hrl, hmn,
    fun heq => hmn (congrArg Data.mem heq), h80⟩

/-- Concrete native `ExecWithin 64` (`¬ReadsWidth`) test for `transRunRoundLoopProg` on
`testBaseEnv` with `(subIdx = 0, rOld = 0, xNew = 1, row = 0)`, certifying nonzero `relocTab`
writes, `y.mem ≠ x.mem`, `y ≠ x`, and sentinel word preservation `y.mem 80 = 42`. -/
theorem test_native_transRunRoundLoop :
    ∃ (s₀ : Memory.State) (r C : ℕ) (frontier : Fin r) (src : Fin 27 → Fin r)
      (c : Code .exact r) (x y : Data r),
      ¬c.ReadsWidth ∧
      x.regs ∘ src =
        WordEncoding.encode (((testBaseEnv, (⟨⟨0, 0, 1⟩, 0⟩ : TransRowArgs)), 0), 4) ∧
      memoryState frontier x = s₀ ∧
      ExecWithin 64 c x y (C * (memoryCost (transRunRoundLoopProg
        (((testBaseEnv, (⟨⟨0, 0, 1⟩, 0⟩ : TransRowArgs)), 0), 4)) s₀ + 1)) ∧
      (readBitsAt 5 1208 4 64 y.mem ≠ 0 ∨ readBitsAt 5 1218 4 64 y.mem ≠ 0) ∧
      y.mem ≠ x.mem ∧ y ≠ x ∧ y.mem 80 = 42 := by
  let S₀ : { S : Finset (Fin testBaseEnv.mm.uLeaf) // S.card = testBaseEnv.mm.nLeaf } :=
    (Cslib.BitString.subsetEquiv testBaseEnv.mm.uLeaf testBaseEnv.mm.nLeaf).symm ⟨0, by decide⟩
  let a₀ := S₀.val.orderEmbOfFin S₀.property ⟨0, by decide⟩
  obtain ⟨_, _, _, hS'_eq, hxn⟩ := test_S0_props
  have hft := transRunRoundLoopProg_ft (X := 2) (subIdx := 0) (row := 0) (env := testBaseEnv)
    (scheme := fun _ => Equiv.refl (Fin 6)) (rOld := ⟨0, by decide⟩) (xNew := ⟨1, by decide⟩)
    (s := ⟨roundMem0, 90⟩) testBaseValid roundMem0_wf (by decide) (by decide) roundMem0_elem
    roundMem0_sch hxn (fun u => hS'_eq ▸ roundMem0_actA u) roundMem0_actB
  obtain ⟨r, C, frontier, src, _, c, hnw, hrun⟩ := runNativeShared realizes_transRunRoundLoop
  obtain ⟨x, y, _, hsrc, hms, hex, hm, _⟩ := hrun testBaseEnv.mm.w
    (((testBaseEnv, (⟨⟨0, 0, 1⟩, 0⟩ : TransRowArgs)), 0), 4) ⟨roundMem0, 90⟩ testRoundInput_fits
    roundMem0_wf hft.1 hft.2.validHistory
  rw [(rfl : testBaseEnv.mm.w = 64)] at hex
  have hmy : y.mem = ((Memory.spec 64).clientState ⟨roundMem0, 90⟩
      (transRunRoundLoopProg (((testBaseEnv, (⟨⟨0, 0, 1⟩, 0⟩ : TransRowArgs)), 0), 4))).mem :=
    congrArg Memory.State.mem hm
  obtain ⟨_, _, hrel, _⟩ := hft.2.post
  have hr0 := congrArg (readBitsAt 5 1208 4 64 ·) hmy |>.trans (hrel ⟨0, by decide⟩)
  have hr1 := congrArg (readBitsAt 5 1218 4 64 ·) hmy |>.trans (hrel ⟨1, by decide⟩)
  have hne : DynamicMatching.matching (fun _ : Fin 4 => Equiv.refl (Fin 6))
      (insert (1 : Fin 4) (S₀.val.erase a₀)) (sPrime_card_eq S₀.property ⟨0, by decide⟩ hxn).le
      (sPrimeElemEquiv S₀ ⟨0, by decide⟩ hxn ⟨0, by decide⟩) ≠
      DynamicMatching.matching (fun _ : Fin 4 => Equiv.refl (Fin 6))
      (insert (1 : Fin 4) (S₀.val.erase a₀)) (sPrime_card_eq S₀.property ⟨0, by decide⟩ hxn).le
      (sPrimeElemEquiv S₀ ⟨0, by decide⟩ hxn ⟨1, by decide⟩) :=
    (DynamicMatching.matching _ _ _).injective.ne
      ((sPrimeElemEquiv S₀ ⟨0, by decide⟩ hxn).injective.ne (by decide : (0 : Fin 2) ≠ 1))
  have hnz : readBitsAt 5 1208 4 64 y.mem ≠ 0 ∨ readBitsAt 5 1218 4 64 y.mem ≠ 0 := by
    by_cases h0 : readBitsAt 5 1208 4 64 y.mem = 0
    · refine Or.inr fun h1 => hne (Fin.ext ?_)
      exact (hr0.symm.trans h0).trans (hr1.symm.trans h1).symm
    · exact Or.inl h0
  have hmn : y.mem ≠ x.mem := fun heq => hnz.elim
    (fun h => h ((congrArg (readBitsAt 5 1208 4 64 ·)
      (heq.trans (congrArg Memory.State.mem hms))).trans (roundMem0_reloc_zero 1208 (Or.inl rfl))))
    (fun h => h ((congrArg (readBitsAt 5 1218 4 64 ·)
      (heq.trans (congrArg Memory.State.mem hms))).trans (roundMem0_reloc_zero 1218 (Or.inr rfl))))
  have h80 : y.mem 80 = 42 :=
    (congrFun hmy 80).trans
      ((hft.2.modifies.2 80 (by decide) not_mem_baseWriteRegion_80).trans roundMem0_80)
  exact ⟨⟨roundMem0, 90⟩, r, C, frontier, src, c, x, y, hnw, hsrc, hms, hex, hnz, hmn,
    fun heq => hmn (congrArg Data.mem heq), h80⟩

end CslibFrontierTests.DataStructure.WordRAM.SubconstantMinimapTransRound
