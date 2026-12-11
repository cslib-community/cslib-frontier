/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapInit.TransEmit
import CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport
import CslibFrontierTests.DataStructure.WordRAM.SubconstantMinimapScanAct

/-!
# Native Word-RAM Tests for `MinimapInit.TransEmit`

Verifies stub-rejecting parameter-free (`¬ReadsWidth`) native `ExecWithin 64` execution for
`transEmitRowProg` on `U' = 4, n' = 2, idBits = 2, chooseUn = 6, X = 2` with replacement
`(subIdx = 0, rOld = 0, xNew = 1)` emitting row `0` into `transSub`, `transMeta`, and `relocTab`,
certifying exact `transSub[0]` write, nonzero `newSub`, `y.mem ≠ x.mem`, `y ≠ x`, and sentinel word
preservation `y.mem 80 = 42`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.DataStructure.WordRAM.SubconstantMinimapTransEmit

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy
open Bitstream LeafMinimap LeafMinimapReplace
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

private abbrev testScheme : DynamicMatching.Scheme 4 2 := fun _ => Equiv.refl (Fin 6)

private noncomputable def subTabEntry (si : Fin (Nat.choose 4 2)) (u : Fin 4) : ℕ :=
  let S := (Cslib.BitString.subsetEquiv 4 2).symm si
  if hu : u ∈ S.val then
    1 + ((S.val.orderIsoOfFin S.property).symm ⟨u, hu⟩).val +
      2 * (DynamicMatching.matching testScheme S.val S.property.le ⟨u, hu⟩).val
  else 0

private noncomputable def subTabVal (j : ℕ) : ℕ :=
  if hj : j < 24 then
    subTabEntry ⟨j / 4, Nat.div_lt_of_lt_mul hj⟩ ⟨j % 4, Nat.mod_lt _ (by decide)⟩
  else 0

private theorem subTabVal_lt (j : ℕ) : subTabVal j < 2 ^ 8 := by
  dsimp only [subTabVal]
  split_ifs with hj
  · dsimp only [subTabEntry]
    split_ifs with hu
    · exact lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add_left (Nat.le_pred_of_lt (Fin.isLt _)) 1)
        (Nat.mul_le_mul_left 2 (Nat.le_pred_of_lt (Fin.isLt _)))) (by decide)
    · decide
  · decide

private theorem powKVal_lt (r : ℕ) (hr : r < 3) : testInitMm.spillRadix ^ r < 2 ^ 16 := by
  interval_cases r <;> decide

private abbrev rOld0 : Fin testBaseEnv.mm.nLeaf := ⟨0, by decide⟩
private abbrev xNew1 : Fin testBaseEnv.mm.uLeaf := ⟨1, by decide⟩
private theorem hsub0 : (0 : ℕ) < testBaseEnv.chooseUn := by decide
private theorem hrow0 :
    (0 : ℕ) < testBaseEnv.chooseUn * testBaseEnv.mm.nLeaf * testBaseEnv.mm.uLeaf := by
  decide

private noncomputable abbrev s0Val :
    { S : Finset (Fin testBaseEnv.mm.uLeaf) // S.card = testBaseEnv.mm.nLeaf } :=
  (Cslib.BitString.subsetEquiv testBaseEnv.mm.uLeaf testBaseEnv.mm.nLeaf).symm
    ⟨0, testBaseValid.chooseUn_eq ▸ hsub0⟩

private theorem s0Val_eq :
    (s0Val : { S : Finset (Fin 4) // S.card = 2 }) = ⟨{2, 3}, by decide⟩ :=
  (Cslib.BitString.subsetEquiv 4 2).symm_apply_eq.mpr (Fin.ext (by
    rw [Cslib.BitString.val_subsetEquiv]
    decide))

private theorem s0Val_mem {a : Fin 4} (ha : a ∈ s0Val.val) : a = (2 : Fin 4) ∨ a = (3 : Fin 4) := by
  have hset : (s0Val : { S : Finset (Fin 4) // S.card = 2 }).val = ({2, 3} : Finset (Fin 4)) :=
    congrArg Subtype.val s0Val_eq
  change a ∈ (s0Val : { S : Finset (Fin 4) // S.card = 2 }).val at ha
  rw [hset, Finset.mem_insert, Finset.mem_singleton] at ha
  exact ha

private theorem s0Val_ord0 :
    s0Val.val.orderEmbOfFin s0Val.property rOld0 = (2 : Fin 4) := by
  have ha0 := s0Val_mem (s0Val.val.orderEmbOfFin_mem s0Val.property rOld0)
  have ha1 := s0Val_mem (s0Val.val.orderEmbOfFin_mem s0Val.property ⟨1, by decide⟩)
  have hlt := (s0Val.val.orderEmbOfFin s0Val.property).strictMono
    (by decide : rOld0 < ⟨1, by decide⟩)
  simp only [Fin.ext_iff, Fin.lt_def] at ha0 ha1 hlt ⊢
  omega

private noncomputable def sPrime0 : { S : Finset (Fin 4) // S.card = 2 } :=
  ⟨insert (1 : Fin 4) (s0Val.val.erase (s0Val.val.orderEmbOfFin s0Val.property rOld0)),
    by
      have hset : (s0Val : { S : Finset (Fin 4) // S.card = 2 }).val =
          ({2, 3} : Finset (Fin 4)) := congrArg Subtype.val s0Val_eq
      rw [s0Val_ord0]
      change (insert (1 : Fin 4)
        ((s0Val : { S : Finset (Fin 4) // S.card = 2 }).val.erase (2 : Fin 4))).card = 2
      rw [hset]
      decide⟩

private noncomputable def relocSlot0 (r : Fin 2) : ℕ :=
  (DynamicMatching.matching testScheme sPrime0.val sPrime0.property.le
    ⟨if r = 0 then (1 : Fin 4) else (3 : Fin 4), by
      have hset : (s0Val : { S : Finset (Fin 4) // S.card = 2 }).val =
          ({2, 3} : Finset (Fin 4)) := congrArg Subtype.val s0Val_eq
      change _ ∈ insert (1 : Fin 4)
        (s0Val.val.erase (s0Val.val.orderEmbOfFin s0Val.property rOld0))
      rw [s0Val_ord0]
      rw [hset]
      fin_cases r <;> decide⟩).val

private noncomputable def emitMem0 : ℕ → ℕ :=
  writeBitsAt 5 1218 4 64
    (writeBitsAt 5 1208 4 64
      (writeSlice 5 3200 2 64 elemEntryVal 12
        (writeSlice 5 248 8 64 subTabVal 24
          (writeSlice 5 200 16 64 (fun r => testInitMm.spillRadix ^ r) 3 baseSentinelMem)))
      (relocSlot0 0))
    (relocSlot0 1)

private theorem emitMem0_wf : Memory.WellFormed 64 ⟨emitMem0, 90⟩ :=
  ⟨(by decide : Fits 64 90), fun a => by
    dsimp only [emitMem0]
    exact writeBitsAt_lt_two_pow (by decide)
      (writeBitsAt_lt_two_pow (by decide)
        (writeSlice_lt_two_pow (by decide)
          (writeSlice_lt_two_pow (by decide)
            (writeSlice_lt_two_pow (by decide) (fun x => by
              dsimp only [baseSentinelMem]
              split_ifs <;> decide)))) (relocSlot0 0)) (relocSlot0 1) a⟩

private theorem emitMem0_80 : emitMem0 80 = 42 := by
  dsimp only [emitMem0]
  rw [writeBitsAt_outside (totalBits := 1222) (by decide) (by decide) _ _ (by decide),
    writeBitsAt_outside (totalBits := 1212) (by decide) (by decide) _ _ (by decide),
    writeSlice_outside (totalBits := 3224) (by decide) (by decide) (by decide) (by decide),
    writeSlice_outside (totalBits := 440) (by decide) (by decide) (by decide) (by decide),
    writeSlice_outside (totalBits := 248) (by decide) (by decide) (by decide) (by decide)]
  decide

private theorem emitMem0_elem : ElemTabRep testBaseEnv.scan.elem emitMem0 := fun si r => by
  dsimp only [emitMem0, testBaseEnv, testScanEnv, testElemEnv, testInitEnv, testInitMm,
    MinimapScanEnv.elem, MinimapElemEnv.base, MinimapInitEnv.ctx, MinimapTablesCtx.env] at *
  have hch : Nat.choose 4 2 = 6 := by decide
  have hsi : si.val < 6 := hch ▸ si.isLt
  have hr : r.val < 2 := r.isLt
  have hlt : si.val * 2 + r.val < 12 := by omega
  have hdiv : (si.val * 2 + r.val) / 2 = si.val := by omega
  have hmod : (si.val * 2 + r.val) % 2 = r.val := by omega
  rw [readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inl (by omega)),
    readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inl (by omega)),
    readBitsAt_writeSlice_self (by decide) (fun j _ => elemEntryVal_lt j) hlt]
  dsimp only [elemEntryVal]
  simp only [hdiv, hmod, hsi, ↓reduceDIte]
  rfl

private theorem emitMem0_tables : MinimapTablesRep testBaseEnv.mm 2 testScheme emitMem0 :=
  { testScanValid.toEnvValid with
    powK_eq := fun r hr => by
      dsimp only [emitMem0, testBaseEnv, testScanEnv, testElemEnv, testInitEnv, testInitMm,
        MinimapBaseSubEnv.mm, MinimapScanEnv.elem, MinimapElemEnv.base, MinimapInitEnv.ctx,
        MinimapTablesCtx.env] at *
      rw [readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inr (by omega)),
        readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inr (by omega)),
        readBitsAt_writeSlice_disjoint (by decide) (Or.inl (by omega)),
        readBitsAt_writeSlice_disjoint (by decide) (Or.inl (by omega)),
        readBitsAt_writeSlice_self (by decide) powKVal_lt (by omega)]
    subTab_eq := fun subIdx u => by
      dsimp only [emitMem0, testBaseEnv, testScanEnv, testElemEnv, testInitEnv, testInitMm,
        MinimapBaseSubEnv.mm, MinimapScanEnv.elem, MinimapElemEnv.base, MinimapInitEnv.ctx,
        MinimapTablesCtx.env] at *
      have hsi : subIdx.val < 6 := (by decide : Nat.choose 4 2 = 6) ▸ subIdx.isLt
      have hu : u.val < 4 := u.isLt
      have hlt : subIdx.val * 4 + u.val < 24 := by omega
      have hdiv : (subIdx.val * 4 + u.val) / 4 = subIdx.val := by omega
      have hmod : (subIdx.val * 4 + u.val) % 4 = u.val := by omega
      have hsi' : (⟨(subIdx.val * 4 + u.val) / 4, Nat.div_lt_of_lt_mul hlt⟩ :
          Fin (Nat.choose 4 2)) = subIdx := Fin.ext hdiv
      have hu' : (⟨(subIdx.val * 4 + u.val) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = u :=
        Fin.ext hmod
      rw [readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inr (by omega)),
        readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inr (by omega)),
        readBitsAt_writeSlice_disjoint (by decide) (Or.inl (by omega)),
        readBitsAt_writeSlice_self (by decide) (fun j _ => subTabVal_lt j) hlt]
      dsimp only [subTabVal]
      rw [dite_eq_left hlt, hsi', hu']
      rfl }

private theorem emitMem0_transSub_zero : readBitsAt 5 440 4 64 emitMem0 = 0 := by
  dsimp only [emitMem0]
  rw [readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inr (by decide)),
    readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inr (by decide)),
    readBitsAt_writeSlice_disjoint (by decide) (Or.inl (by decide)),
    readBitsAt_writeSlice_disjoint (by decide) (Or.inr (by decide)),
    readBitsAt_writeSlice_disjoint (by decide) (Or.inr (by decide))]
  dsimp only [baseSentinelMem, readBitsAt, readBitSlice]
  decide

private theorem testBaseEnv_fits : ∀ i, Fits testBaseEnv.mm.w (WordEncoding.encode testBaseEnv i) :=
  fun i => by
    fin_cases i
    all_goals decide

private theorem emitMem0_reloc
    (hxn : xNew1 ∉ s0Val.val.erase (s0Val.val.orderEmbOfFin s0Val.property rOld0)) :
    ∀ r : Fin testBaseEnv.mm.nLeaf,
      readBitsAt testBaseEnv.mm.streamBase (testBaseEnv.rep.relocOff +
        (0 * (2 * testBaseEnv.mm.nLeaf) + r.val) * (2 + 2 * testBaseEnv.rep.slotBits))
        testBaseEnv.rep.slotBits testBaseEnv.mm.w emitMem0 =
      (DynamicMatching.matching testScheme
        (insert xNew1 (s0Val.val.erase (s0Val.val.orderEmbOfFin s0Val.property rOld0)))
        (sPrime_card_eq s0Val.property rOld0 hxn).le
        (sPrimeElemEquiv s0Val rOld0 hxn r)).val := fun r => by
  have hsp : (sPrimeElemEquiv s0Val rOld0 hxn r).val =
      if r = 0 then (1 : Fin 4) else (3 : Fin 4) := by
    rw [sPrimeElemEquiv_apply_val]
    fin_cases r
    · rfl
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide)),
        ite_eq_right_iff.mpr (fun h => absurd h (by decide))]
      dsimp only
      have hm := s0Val_mem (s0Val.val.orderEmbOfFin_mem s0Val.property ⟨1, by decide⟩)
      have hlt := (s0Val.val.orderEmbOfFin s0Val.property).strictMono
        (by decide : rOld0 < ⟨1, by decide⟩)
      rw [s0Val_ord0] at hlt
      simp only [Fin.ext_iff, Fin.lt_def] at hm hlt ⊢
      omega
  dsimp only [emitMem0, testBaseEnv, testScanEnv, testElemEnv, testInitEnv, testInitMm,
    testInitRep, MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep, MinimapScanEnv.elem,
    MinimapElemEnv.base, MinimapInitEnv.ctx, MinimapTablesCtx.env, MinimapTablesCtx.layout]
  fin_cases r
  · change readBitsAt 5 1208 4 64 _ = _
    rw [readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inr (by decide)),
      readBitsAt_writeBitsAt_self 5 1208 4 64 _ (show relocSlot0 0 < 2 ^ 4 from
        (Fin.isLt _).trans (by decide))]
    exact congrArg Fin.val (congrArg (DynamicMatching.matching testScheme sPrime0.val
      sPrime0.property.le) (Subtype.ext hsp.symm))
  · change readBitsAt 5 1218 4 64 _ = _
    rw [readBitsAt_writeBitsAt_self 5 1218 4 64 _ (show relocSlot0 1 < 2 ^ 4 from
      (Fin.isLt _).trans (by decide))]
    exact congrArg Fin.val (congrArg (DynamicMatching.matching testScheme sPrime0.val
      sPrime0.property.le) (Subtype.ext hsp.symm))

/-- Concrete native `ExecWithin 64` (`¬ReadsWidth`) test for `transEmitRowProg` on `testBaseEnv`
with replacement `(subIdx = 0, rOld = 0, xNew = 1)` at `row = 0`, certifying exact `transSub[0]`
write, nonzero `newSub`, `y.mem ≠ x.mem`, `y ≠ x`, and sentinel word preservation
`y.mem 80 = 42`. -/
theorem test_native_transEmitRow :
    let newSub := (Cslib.BitString.subsetEquiv 4 2 sPrime0).val
    let newRankX := ((sPrime0.val.orderIsoOfFin sPrime0.property).symm
      ⟨(1 : Fin 4), by
        change (1 : Fin 4) ∈ insert (1 : Fin 4) _
        exact Finset.mem_insert_self _ _⟩).val
    let inp : MinimapBaseSubEnv × TransEmitArgs := (testBaseEnv, ⟨0, 0, 0, newSub, newRankX⟩)
    ∃ (s₀ : Memory.State) (r C : ℕ) (frontier : Fin r) (src : Fin 26 → Fin r)
      (c : Code .exact r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.regs ∘ src = WordEncoding.encode inp ∧ memoryState frontier x = s₀ ∧
      ExecWithin 64 c x y (C * (memoryCost (transEmitRowProg inp) s₀ + 1)) ∧
      readBitsAt 5 440 4 64 y.mem = newSub ∧ newSub ≠ 0 ∧
      y.mem ≠ x.mem ∧ y ≠ x ∧ y.mem 80 = 42 := by
  intro newSub newRankX inp
  have hxn : xNew1 ∉ s0Val.val.erase (s0Val.val.orderEmbOfFin s0Val.property rOld0) := by
    rw [s0Val_ord0]
    change (1 : Fin 4) ∉ (s0Val : { S : Finset (Fin 4) // S.card = 2 }).val.erase (2 : Fin 4)
    rw [congrArg Subtype.val s0Val_eq]
    decide
  have hrel := emitMem0_reloc hxn
  have hft := transEmitRowProg_ft (X := 2) (env := testBaseEnv)
    (args := ⟨0, 0, 0, newSub, newRankX⟩) (scheme := testScheme) (rOld := rOld0) (xNew := xNew1)
    (s := ⟨emitMem0, 90⟩) testBaseValid emitMem0_wf hsub0 rfl hrow0 emitMem0_elem emitMem0_tables
    hxn rfl rfl hrel
  have hinp : ∀ i, Fits testBaseEnv.mm.w (WordEncoding.encode inp i) := fits_prod testBaseEnv_fits
    fun i => by
      fin_cases i <;> first
        | decide
        | exact show newSub < 2 ^ 64 from (Fin.isLt _).trans (by decide)
        | exact show newRankX < 2 ^ 64 from (Fin.isLt _).trans (by decide)
  obtain ⟨r, C, frontier, src, _, c, hnw, hrun⟩ := runNativeShared realizes_transEmitRow
  obtain ⟨x, y, _, hsrc, hms, hex, hm, _⟩ := hrun testBaseEnv.mm.w inp ⟨emitMem0, 90⟩ hinp
    emitMem0_wf ⟨2, testScheme, hsub0, by decide, xNew1, testBaseValid, rfl, hrow0,
      Fin.isLt _, Fin.isLt _, emitMem0_elem, emitMem0_tables, hxn, hrel⟩ hft.validHistory
  rw [(rfl : testBaseEnv.mm.w = 64)] at hex
  have hmy : y.mem = ((Memory.spec 64).clientState ⟨emitMem0, 90⟩ (transEmitRowProg inp)).mem :=
    congrArg Memory.State.mem hm
  have hts : readBitsAt 5 440 4 64 y.mem = newSub :=
    congrArg (readBitsAt 5 440 4 64 ·) hmy |>.trans hft.post.2.2.1
  have hns_nz : newSub ≠ 0 := by
    intro h0
    have hsp_eq : sPrime0 = s0Val := (Cslib.BitString.subsetEquiv 4 2).injective (Fin.ext
      (h0.trans (congrArg Fin.val ((Cslib.BitString.subsetEquiv 4 2).apply_symm_apply
        ⟨0, by decide⟩)).symm))
    have hmem : (1 : Fin 4) ∈ (s0Val : { S : Finset (Fin 4) // S.card = 2 }).val := by
      rw [← congrArg Subtype.val hsp_eq]
      exact Finset.mem_insert_self _ _
    have hset : (s0Val : { S : Finset (Fin 4) // S.card = 2 }).val = ({2, 3} : Finset (Fin 4)) :=
      congrArg Subtype.val s0Val_eq
    rw [hset] at hmem
    revert hmem
    decide
  have hmn : y.mem ≠ x.mem := fun heq => hns_nz
    (hts.symm.trans ((congrArg (readBitsAt 5 440 4 64 ·) (heq.trans (congrArg Memory.State.mem
      hms))).trans emitMem0_transSub_zero))
  have h80 : y.mem 80 = 42 :=
    (congrFun hmy 80).trans
      ((hft.modifies.2 80 (by decide) not_mem_baseWriteRegion_80).trans emitMem0_80)
  exact ⟨⟨emitMem0, 90⟩, r, C, frontier, src, c, x, y, hnw, hsrc, hms, hex, hts, hns_nz, hmn,
    fun heq => hmn (congrArg Data.mem heq), h80⟩

end CslibFrontierTests.DataStructure.WordRAM.SubconstantMinimapTransEmit
