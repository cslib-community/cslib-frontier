/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapInit.TransRound
import CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport
import CslibFrontierTests.DataStructure.WordRAM.SubconstantMinimapScanAct

/-!
# Native Word-RAM Tests for `MinimapInit.TransRound`

Verifies stub-rejecting parameter-free (`¬ReadsWidth`) native `ExecWithin 64` execution for
`transRunRoundLoopProg` on `U' = 4, n' = 2, idBits = 2, chooseUn = 6` and `X = 2` with replacement
`(subIdx = 0, rOld = 0, xNew = 1)` writing `row = 0` of `relocTab`, certifying nonzero slot
population in `relocTab`, `y.mem ≠ x.mem`, `y ≠ x`, and sentinel word `y.mem 80 = 42`.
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
