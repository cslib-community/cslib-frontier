/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapInit.BaseSubtables
import CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport
import CslibFrontierTests.DataStructure.WordRAM.SubconstantMinimapPowChoose
import CslibFrontierTests.DataStructure.WordRAM.SubconstantMinimapScanAct

/-!
# Native Word-RAM Tests for `MinimapInit.BaseSubtables`

Verifies stub-rejecting parameter-free (`¬ReadsWidth`) native `ExecWithin 64` execution for
`matchRoundLoopProg` and `commitRoundLoopProg` on `U' = 4, n' = 2, idBits = 2, chooseUn = 6,
X = 2`, certifying round matching into `buf` and `subTab`, active-bitmask commit clearing,
`y.mem ≠ x.mem` and `y ≠ x`, and sentinel word preservation `y.mem 80 = 42`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.DataStructure.WordRAM.SubconstantMinimapBaseSub

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy
open Bitstream SchemeSampler
open CslibFrontierTests.DataStructure.WordRAM KickTreeTestSupport SubconstantMinimapPowChoose
  SubconstantMinimapScanAct

/-- Concrete `MinimapBaseSubEnv` fixture extending `testScanEnv` with `bufOff = 3400`. -/
private abbrev testBaseEnv : MinimapBaseSubEnv := { scan := testScanEnv, bufOff := 3400 }

private theorem dj {a b c d : ℕ} (h : b ≤ c ∨ d ≤ a := by decide) :
    DisjointIntervals a b c d := h

private theorem testBaseValid : testBaseEnv.Valid 2 90 where
  toScanValid := testScanValid
  scheme_tables_disjoint := dj
  scheme_choose_disjoint := dj
  scheme_elem_disjoint := dj
  scheme_act_disjoint := dj
  scheme_buf_disjoint := dj
  tables_elem_disjoint := dj
  tables_buf_disjoint := dj
  choose_act_disjoint := dj
  choose_buf_disjoint := dj
  elem_buf_disjoint := dj
  act_buf_disjoint := dj
  baseEndBit_fits := by decide
  baseFrontier_le := by decide

private theorem not_mem_baseWriteRegion_80 : (80 : ℕ) ∉ testBaseEnv.writeRegion := fun h =>
  absurd (Set.mem_Ico.mp (show (80 : ℕ) ∈ Set.Ico _ _ from h)).2 (by decide)
private noncomputable abbrev baseSubS0 : { S : Finset (Fin 4) // S.card = 2 } :=
  (Cslib.BitString.subsetEquiv 4 2).symm ⟨0, by decide⟩
private noncomputable abbrev baseSubA0 : Fin 4 :=
  baseSubS0.val.orderEmbOfFin baseSubS0.property ⟨0, by decide⟩
private noncomputable abbrev baseSubA1 : Fin 4 :=
  baseSubS0.val.orderEmbOfFin baseSubS0.property ⟨1, by decide⟩

private theorem baseSubA0_mem : baseSubA0 ∈ baseSubS0.val := Finset.orderEmbOfFin_mem _ _ _
private theorem baseSubA1_mem : baseSubA1 ∈ baseSubS0.val := Finset.orderEmbOfFin_mem _ _ _

private theorem baseSubS0_mem_iff (u : Fin 4) :
    u ∈ baseSubS0.val ↔ u = baseSubA0 ∨ u = baseSubA1 := by
  refine ⟨fun hu => ?_, fun h => h.elim (· ▸ baseSubA0_mem) (· ▸ baseSubA1_mem)⟩
  let iso := baseSubS0.val.orderIsoOfFin baseSubS0.property
  have h01 := iso.apply_symm_apply ⟨u, hu⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp (iso.symm ⟨u, hu⟩).isLt with h0 | h1
  · exact .inl (congrArg Subtype.val (h01.symm.trans (congrArg iso
      (Fin.ext (Nat.lt_one_iff.mp h0) : iso.symm ⟨u, hu⟩ = ⟨0, by decide⟩))))
  · exact .inr (congrArg Subtype.val (h01.symm.trans (congrArg iso
      (Fin.ext h1 : iso.symm ⟨u, hu⟩ = ⟨1, by decide⟩))))

private noncomputable def testMem (actFn bufFn : ℕ → ℕ) : ℕ → ℕ :=
  writeSlice 5 3584 3 64 (fun j => j % 6) 24 (writeSlice 5 3400 4 64 bufFn 2
    (writeSlice 5 3300 1 64 actFn 6 (writeSlice 5 3200 2 64 elemEntryVal 12 baseSentinelMem)))

private theorem testMem_wf (actFn bufFn : ℕ → ℕ) :
    Memory.WellFormed 64 ⟨testMem actFn bufFn, 90⟩ :=
  ⟨(by decide : Fits 64 90), fun a => writeSlice_lt_two_pow (by decide)
    (writeSlice_lt_two_pow (by decide) (writeSlice_lt_two_pow (by decide)
      (writeSlice_lt_two_pow (by decide) fun x => if h : x = 80 then
        h ▸ (by decide : baseSentinelMem 80 < 2 ^ 64) else by simp [baseSentinelMem, h]))) a⟩

private theorem testMem_80 (actFn bufFn : ℕ → ℕ) : testMem actFn bufFn 80 = 42 := by
  dsimp only [testMem]
  rw [writeSlice_outside (totalBits := 3656) (by decide) (by decide) (by decide) (by decide),
    writeSlice_outside (totalBits := 3408) (by decide) (by decide) (by decide) (by decide),
    writeSlice_outside (totalBits := 3306) (by decide) (by decide) (by decide) (by decide),
    writeSlice_outside (totalBits := 3224) (by decide) (by decide) (by decide) (by decide)]
  decide

private theorem testMem_elemTabRep (actFn bufFn : ℕ → ℕ) :
    ElemTabRep testBaseEnv.scan.elem (testMem actFn bufFn) := fun si r => by
  have hsi : si.val < 6 := (by decide : testBaseEnv.chooseUn = 6) ▸ si.isLt
  have hr : r.val < 2 := r.isLt
  dsimp only [testMem]
  repeat rw [readBitsAt_writeSlice_disjoint (by decide) (Or.inl (by omega))]
  rw [readBitsAt_writeSlice_self (by decide) (fun j _ => elemEntryVal_lt j) (by omega)]
  dsimp only [elemEntryVal]
  simp only [show (si.val * 2 + r.val) / 2 = si.val by omega,
    show (si.val * 2 + r.val) % 2 = r.val by omega, hsi, ↓reduceDIte]
  rfl

private theorem testMem_scheme (actFn bufFn : ℕ → ℕ) (i : Fin 4) :
    IsPermSlice 5 (3584 + i.val * (6 * 3)) 3 64 6 (Equiv.refl (Fin 6)) (testMem actFn bufFn) :=
  fun z => by
    have hz : i.val * 6 + z.val < 24 := by nlinarith [i.isLt, z.isLt]
    dsimp only [testMem]
    rw [show 3584 + i.val * (6 * 3) + z.val * 3 = 3584 + (i.val * 6 + z.val) * 3 by omega,
      readBitsAt_writeSlice_self (by decide)
        (fun _ _ => (Nat.mod_lt _ (by decide)).trans (by decide)) hz,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt z.isLt]
    rfl

private theorem testMem_buf {actFn bufFn : ℕ → ℕ} (hbuf : ∀ j < 2, bufFn j < 2 ^ 4)
    {j : ℕ} (hj : j < 2) : readBitsAt 5 (3400 + j * 4) 4 64 (testMem actFn bufFn) = bufFn j := by
  dsimp only [testMem]
  exact (readBitsAt_writeSlice_disjoint (by decide) (Or.inl (by omega))).trans
    (readBitsAt_writeSlice_self (by decide) hbuf hj)

private theorem testMem_act {actFn bufFn : ℕ → ℕ} (hact : ∀ z < 6, actFn z < 2 ^ 1)
    {z : ℕ} (hz : z < 6) : readBitsAt 5 (3300 + z) 1 64 (testMem actFn bufFn) = actFn z := by
  dsimp only [testMem]
  repeat rw [readBitsAt_writeSlice_disjoint (by decide) (Or.inl (by omega))]
  rw [show 3300 + z = 3300 + z * 1 by omega]
  exact readBitsAt_writeSlice_self (by decide) hact hz

private noncomputable def roundActFn (z : ℕ) : ℕ :=
  if z = baseSubA0.val ∨ z = baseSubA1.val ∨ 4 ≤ z then 1 else 0

private noncomputable def roundMem0 : ℕ → ℕ := testMem roundActFn (fun _ => 3)

private theorem testMem_subTab_zero (actFn bufFn : ℕ → ℕ) (u : Fin 4) :
    readBitsAt 5 (248 + u.val * 8) 8 64 (testMem actFn bufFn) = 0 := by
  have hu : u.val < 4 := u.isLt
  dsimp only [testMem]
  repeat rw [readBitsAt_writeSlice_disjoint (by decide) (Or.inl (by omega))]
  dsimp only [baseSentinelMem, readBitsAt, readBitSlice]
  simp only [show 5 + (248 + u.val * 8) / 64 ≠ 80 by omega,
    show 5 + (248 + u.val * 8) / 64 + 1 ≠ 80 by omega, ↓reduceIte,
    Nat.zero_shiftRight, Nat.zero_and, Nat.zero_shiftLeft, Nat.xor_zero]

private theorem roundMatchOpt_pair_0 :
    DynamicMatching.roundMatchOpt (U' := 4) (n' := 2) (Equiv.refl (Fin (4 + 2)))
      baseSubS0.val Finset.univ baseSubA0 = none := by
  cases h : DynamicMatching.roundMatchOpt (U' := 4) (n' := 2) (Equiv.refl (Fin (4 + 2)))
      baseSubS0.val Finset.univ baseSubA0 with
  | none => rfl
  | some b =>
    rw [DynamicMatching.roundMatchOpt_eq_some_iff] at h
    rcases h with ⟨_, _, ⟨_, hnone⟩ | ⟨hle, _⟩⟩
    · exact absurd (hnone (Fin.castAdd 2 baseSubA1) (Or.inl ⟨baseSubA1, baseSubA1_mem, rfl⟩)
          ((baseSubS0.val.orderEmbOfFin baseSubS0.property).strictMono (by decide)))
        (not_le_of_gt (Nat.lt_of_lt_of_le baseSubA1.isLt (Nat.le_add_right 4 b.val)))
    · exact absurd (hle (Fin.natAdd 4 b) (Or.inr ⟨b, Finset.mem_univ _, rfl⟩))
        (not_le_of_gt (Nat.lt_of_lt_of_le baseSubA0.isLt (Nat.le_add_right 4 b.val)))

private theorem roundMatchOpt_pair_1 :
    DynamicMatching.roundMatchOpt (U' := 4) (n' := 2) (Equiv.refl (Fin (4 + 2)))
      baseSubS0.val Finset.univ baseSubA1 = some ⟨0, by decide⟩ := by
  rw [DynamicMatching.roundMatchOpt_eq_some_iff]
  refine ⟨baseSubA1_mem, Finset.mem_univ _,
    .inl ⟨Nat.lt_add_right 0 baseSubA1.isLt, fun z hz hlt => ?_⟩⟩
  dsimp only [Equiv.refl_apply] at hlt
  rcases hz with ⟨a', ha', rfl⟩ | ⟨b', _, rfl⟩
  · rcases (baseSubS0_mem_iff a').mp ha' with rfl | rfl
    · exact absurd (Fin.lt_def.mp hlt) (not_lt_of_gt ((baseSubS0.val.orderEmbOfFin
        baseSubS0.property).strictMono (by decide : (⟨0, by decide⟩ : Fin 2) < ⟨1, by decide⟩)))
    · exact absurd hlt (lt_irrefl _)
  · exact Fin.le_def.mpr (Nat.add_le_add_left (Nat.zero_le b'.val) 4)

private theorem testBaseEnv_fits : ∀ i, Fits testBaseEnv.mm.w (WordEncoding.encode testBaseEnv i) :=
  fun i => by
    fin_cases i
    all_goals decide

private theorem testMem_roundActFn_lt : ∀ z < 6, roundActFn z < 2 ^ 1 := fun z _ => by
  dsimp only [roundActFn]
  split_ifs
  all_goals decide

private theorem testMem_round_actA {bufFn : ℕ → ℕ} (u : Fin 4) :
    readBitsAt 5 (3300 + u.val) 1 64 (testMem roundActFn bufFn) =
      if u ∈ baseSubS0.val then 1 else 0 := by
  rw [testMem_act testMem_roundActFn_lt (Nat.lt_trans u.isLt (by decide))]
  dsimp only [roundActFn]
  have hu : u.val < 4 := u.isLt
  simp only [baseSubS0_mem_iff, Fin.ext_iff]
  split_ifs with h1 h2
  all_goals first | rfl | omega

private theorem testMem_round_actB {bufFn : ℕ → ℕ} (b : Fin 2) :
    readBitsAt 5 (3300 + 4 + b.val) 1 64 (testMem roundActFn bufFn) =
      if b ∈ Finset.univ then 1 else 0 :=
  (ite_eq_left (Finset.mem_univ b)).symm ▸ Nat.add_assoc 3300 4 b.val ▸
    (testMem_act testMem_roundActFn_lt (by omega)).trans
      (ite_eq_left (Or.inr (Or.inr (Nat.le_add_right 4 b.val))))

private theorem test_matchRound_hsubA (u : Fin 4) :
    let sch : DynamicMatching.Scheme 4 2 := fun _ => Equiv.refl (Fin (4 + 2))
    let S := (Cslib.BitString.subsetEquiv 4 2).symm ⟨0, by decide⟩
    readBitsAt 5 (248 + (0 * 4 + u.val) * 8) 8 64 roundMem0 =
      if hu : u ∈ S.val \ (DynamicMatching.stateAt sch S.val Finset.univ 0).1 then
        1 + ((S.val.orderIsoOfFin S.property).symm ⟨u, (Finset.mem_sdiff.mp hu).1⟩).val +
          2 * (DynamicMatching.matching sch S.val S.property.le
            ⟨u, (Finset.mem_sdiff.mp hu).1⟩).val else 0 := by
  intro sch S
  simp only [DynamicMatching.stateAt_zero, Finset.sdiff_self, Finset.notMem_empty, ↓reduceDIte,
    Nat.zero_mul, Nat.zero_add]
  exact testMem_subTab_zero _ _ u

private theorem test_matchRound_subTab1 :
    let sch : DynamicMatching.Scheme 4 2 := fun _ => Equiv.refl (Fin (4 + 2))
    let A' := (DynamicMatching.roundStep (sch ⟨0, by decide⟩) (baseSubS0.val, Finset.univ)).1
    (if hu : baseSubA1 ∈ baseSubS0.val \ A' then
      1 + ((baseSubS0.val.orderIsoOfFin baseSubS0.property).symm
          ⟨baseSubA1, (Finset.mem_sdiff.mp hu).1⟩).val +
        2 * (DynamicMatching.matching sch baseSubS0.val baseSubS0.property.le
          ⟨baseSubA1, (Finset.mem_sdiff.mp hu).1⟩).val else 0) = 2 := by
  intro sch A'
  have hmem : baseSubA1 ∈ baseSubS0.val \ A' := by
    dsimp only [A', sch]
    rw [Finset.mem_sdiff, DynamicMatching.roundStep_fst, Finset.mem_filter]
    exact ⟨baseSubA1_mem, fun h => Bool.false_ne_true
      ((congrArg Option.isNone roundMatchOpt_pair_1).symm.trans h.2)⟩
  have hma := DynamicMatching.matchOptOn_eq_some_of_roundMatchOpt sch baseSubS0.val Finset.univ
    (by decide : 0 < 4) (by rw [DynamicMatching.stateAt_zero]
                            exact roundMatchOpt_pair_1)
  have hm0 : (DynamicMatching.matching sch baseSubS0.val baseSubS0.property.le
      ⟨baseSubA1, baseSubA1_mem⟩).val = 0 := congrArg Fin.val (Option.some.inj
    ((DynamicMatching.matching_apply sch baseSubS0.val baseSubS0.property.le _).symm.trans
      ((congrFun (DynamicMatching.matchOpt_eq_matchOptOn _ _) _).trans hma)))
  have hi : ((baseSubS0.val.orderIsoOfFin baseSubS0.property).symm
      ⟨baseSubA1, (Finset.mem_sdiff.mp hmem).1⟩).val = 1 :=
    congrArg Fin.val ((baseSubS0.val.orderIsoOfFin _).symm_apply_apply ⟨1, by decide⟩)
  rw [dite_eq_left hmem, hi, hm0]

/-- Concrete native `ExecWithin 64` (`¬ReadsWidth`) test for `matchRoundLoopProg` on
`testBaseEnv`, `subIdx = 0`, `roundIdx = 0`, `n = 2`, certifying `buf[0] = 0`, `buf[1] = 1`,
`subTab[0, a1] = 2`, `y.mem ≠ x.mem`, `y ≠ x`, and sentinel `y.mem 80 = 42`. -/
theorem test_native_matchRoundLoop :
    ∃ (s₀ : Memory.State) (r C : ℕ) (frontier : Fin r) (src : Fin 25 → Fin r)
      (c : Code .exact r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.regs ∘ src = WordEncoding.encode (((testBaseEnv, 0, 0), 0), 2) ∧
      memoryState frontier x = s₀ ∧ ExecWithin 64 c x y
        (C * (memoryCost (matchRoundLoopProg (((testBaseEnv, 0, 0), 0), 2)) s₀ + 1)) ∧
      readBitsAt 5 3400 4 64 y.mem = 0 ∧ readBitsAt 5 3404 4 64 y.mem = 1 ∧
      (let S := (Cslib.BitString.subsetEquiv 4 2).symm ⟨0, by decide⟩
       readBitsAt 5 (248 + (S.val.orderEmbOfFin S.property ⟨1, by decide⟩).val * 8)
         8 64 y.mem = 2) ∧ y.mem ≠ x.mem ∧ y ≠ x ∧ y.mem 80 = 42 := by
  let sch : DynamicMatching.Scheme 4 2 := fun _ => Equiv.refl (Fin (4 + 2))
  have hft := matchRoundLoopProg_ft (X := 2) (subIdx := 0) (roundIdx := 0) (scheme := sch)
    (env := testBaseEnv) (s := ⟨roundMem0, 90⟩) testBaseValid (testMem_wf _ _) (by decide)
    (by decide) (testMem_elemTabRep _ _) (testMem_scheme _ _)
    (fun u => by
      rw [DynamicMatching.stateAt_zero]
      exact testMem_round_actA u)
    (fun b => by
      rw [DynamicMatching.stateAt_zero]
      exact testMem_round_actB b) test_matchRound_hsubA
  obtain ⟨r, C, frontier, src, _, c, hnw, hrun⟩ :=
    runNativeShared realizesBounded_matchRoundLoop.toRealizes
  obtain ⟨x, y, _, hsrc, hms, hex, hm, _⟩ := hrun testBaseEnv.mm.w
    (((testBaseEnv, 0, 0), 0), testBaseEnv.mm.nLeaf) ⟨roundMem0, 90⟩
    (fits_prod (fits_prod (fits_prod testBaseEnv_fits (fits_prod fits_nat fits_nat))
      fits_nat) fits_nat) (testMem_wf _ _) hft.1 hft.2.validHistory
  rw [(rfl : testBaseEnv.mm.nLeaf = 2)] at hsrc
  rw [(rfl : testBaseEnv.mm.w = 64), (rfl : testBaseEnv.mm.nLeaf = 2)] at hex
  have hmy : y.mem = ((Memory.spec testBaseEnv.mm.w).clientState ⟨roundMem0, 90⟩
      (matchRoundLoopProg (((testBaseEnv, 0, 0), 0), testBaseEnv.mm.nLeaf))).mem :=
    congrArg Memory.State.mem hm
  obtain ⟨_, _, hbuf, hsub, _⟩ := hft.2.post
  dsimp only [testBaseEnv, testScanEnv, testElemEnv, testInitEnv, testInitRep, testInitMm]
    at hbuf hsub
  have hb0 : readBitsAt 5 3400 4 64 y.mem = 0 := (congrArg (readBitsAt 5 3400 4 64 ·) hmy).trans
    ((hbuf ⟨0, by decide⟩).trans (by rw [DynamicMatching.stateAt_zero, roundMatchOpt_pair_0]))
  have hmn : y.mem ≠ x.mem := fun heq => (by decide : (3 : ℕ) ≠ 0) ((hb0.symm.trans ((congrArg
    (readBitsAt 5 3400 4 64 ·) (heq.trans (congrArg Memory.State.mem hms))).trans
    (testMem_buf (actFn := roundActFn) (fun _ _ => by decide) (j := 0) (by decide)))).symm)
  exact ⟨⟨roundMem0, 90⟩, r, C, frontier, src, c, x, y, hnw, hsrc, hms, hex, hb0,
    (congrArg (readBitsAt 5 3404 4 64 ·) hmy).trans ((hbuf ⟨1, by decide⟩).trans (by
      rw [DynamicMatching.stateAt_zero, roundMatchOpt_pair_1]
      rfl)),
    (congrArg (readBitsAt 5 (248 + baseSubA1.val * 8) 8 64 ·) hmy).trans (by
      have hs0 := hsub baseSubA1
      rw [Nat.zero_mul, Nat.zero_add, DynamicMatching.stateAt_zero] at hs0
      exact hs0.trans test_matchRound_subTab1),
    hmn, fun heq => hmn (congrArg Data.mem heq), by
      rw [congrFun hmy 80, hft.2.modifies.2 80 (by decide) not_mem_baseWriteRegion_80]
      dsimp only [roundMem0]
      exact testMem_80 _ _⟩

private def commitBufFn (j : ℕ) : ℕ := if j = 1 then 1 else 0
private noncomputable def commitMem0 : ℕ → ℕ := testMem roundActFn commitBufFn

private theorem test_commit_buf (r : Fin 2) :
    readBitsAt 5 (3400 + r.val * 4) 4 64 commitMem0 = if r.val = 1 then 1 else 0 :=
  testMem_buf (fun j _ => by
    dsimp only [commitBufFn]
    split_ifs
    all_goals decide) r.isLt

private theorem test_commit_st_facts :
    let st' := DynamicMatching.roundStep (Equiv.refl (Fin (4 + 2))) (baseSubS0.val, Finset.univ)
    baseSubA0 ∈ st'.1 ∧ baseSubA1 ∉ st'.1 ∧
      (⟨0, by decide⟩ : Fin 2) ∉ st'.2 ∧ (⟨1, by decide⟩ : Fin 2) ∈ st'.2 := by
  refine ⟨(DynamicMatching.roundStep_fst _ _ _ ▸ Finset.mem_filter).mpr
      ⟨baseSubA0_mem, roundMatchOpt_pair_0 ▸ rfl⟩,
    fun h => absurd ((Finset.mem_filter.mp (DynamicMatching.roundStep_fst _ _ _ ▸ h)).2.symm.trans
      (congrArg Option.isNone roundMatchOpt_pair_1)) (by decide),
    fun hc => by
      rw [DynamicMatching.roundStep_snd, Finset.mem_filter] at hc
      exact hc.2 baseSubA1 baseSubA1_mem roundMatchOpt_pair_1,
    (DynamicMatching.roundStep_snd _ _ _ ▸ Finset.mem_filter).mpr ⟨Finset.mem_univ _,
      fun a ha => (baseSubS0_mem_iff a).mp ha |>.elim
        (fun h => h ▸ roundMatchOpt_pair_0 ▸ by decide)
        (fun h => h ▸ roundMatchOpt_pair_1 ▸ by decide)⟩⟩

/-- Concrete native `ExecWithin 64` (`¬ReadsWidth`) test for `commitRoundLoopProg` on
`testBaseEnv`, `subIdx = 0`, `n = 2`, certifying active item `a0` & bin `1` remain active while
matched ball `a1` & bin `0` are cleared from `act`, `y.mem ≠ x.mem`, `y ≠ x`, `y.mem 80 = 42`. -/
theorem test_native_commitRoundLoop :
    ∃ (s₀ : Memory.State) (r C : ℕ) (frontier : Fin r) (src : Fin 24 → Fin r)
      (c : Code .exact r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.regs ∘ src = WordEncoding.encode (((testBaseEnv, 0), 0), 2) ∧
      memoryState frontier x = s₀ ∧ ExecWithin 64 c x y
        (C * (memoryCost (commitRoundLoopProg (((testBaseEnv, 0), 0), 2)) s₀ + 1)) ∧
      (let S := (Cslib.BitString.subsetEquiv 4 2).symm ⟨0, by decide⟩
       readBitsAt 5 (3300 + (S.val.orderEmbOfFin S.property ⟨0, by decide⟩).val) 1 64 y.mem = 1 ∧
       readBitsAt 5 (3300 + (S.val.orderEmbOfFin S.property ⟨1, by decide⟩).val) 1 64 y.mem = 0) ∧
      readBitsAt 5 3304 1 64 y.mem = 0 ∧ readBitsAt 5 3305 1 64 y.mem = 1 ∧
      y.mem ≠ x.mem ∧ y ≠ x ∧ y.mem 80 = 42 := by
  have hft := commitRoundLoopProg_ft (X := 2) (subIdx := 0) (env := testBaseEnv)
    (s := ⟨commitMem0, 90⟩) testBaseValid (testMem_wf _ _) (Nat.zero_lt_succ 5)
    (testMem_elemTabRep _ _) (A := baseSubS0.val) (B := Finset.univ) (Equiv.refl (Fin (4 + 2)))
    (fun u => testMem_round_actA u) (fun b => testMem_round_actB b) (fun r => by
      dsimp only [testBaseEnv, testScanEnv, testElemEnv, testInitEnv, testInitRep, testInitMm]
        at r ⊢
      rw [test_commit_buf r]
      fin_cases r
      · exact roundMatchOpt_pair_0.symm ▸ rfl
      · exact roundMatchOpt_pair_1.symm ▸ rfl) Finset.Subset.rfl
  obtain ⟨r, C, frontier, src, _, c, hnw, hrun⟩ :=
    runNativeShared realizesBounded_commitRoundLoop.toRealizes
  obtain ⟨x, y, _, hsrc, hms, hex, hm, _⟩ := hrun testBaseEnv.mm.w
    (((testBaseEnv, 0), 0), testBaseEnv.mm.nLeaf) ⟨commitMem0, 90⟩
    (fits_prod (fits_prod (fits_prod testBaseEnv_fits fits_nat) fits_nat) fits_nat)
    (testMem_wf _ _) hft.1 hft.2.validHistory
  rw [(rfl : testBaseEnv.mm.nLeaf = 2)] at hsrc
  rw [(rfl : testBaseEnv.mm.w = 64), (rfl : testBaseEnv.mm.nLeaf = 2)] at hex
  have hmy : y.mem = ((Memory.spec testBaseEnv.mm.w).clientState ⟨commitMem0, 90⟩
      (commitRoundLoopProg (((testBaseEnv, 0), 0), testBaseEnv.mm.nLeaf))).mem :=
    congrArg Memory.State.mem hm
  obtain ⟨_, _, hA', hB', _⟩ := hft.2.post
  dsimp only [testBaseEnv, testScanEnv, testElemEnv, testInitEnv, testInitMm] at hA' hB'
  obtain ⟨hst_a0, hst_a1, hst_b0, hst_b1⟩ := test_commit_st_facts
  have hb0 : readBitsAt 5 3304 1 64 y.mem = 0 := (congrArg (readBitsAt 5 3304 1 64 ·) hmy).trans
    ((hB' ⟨0, by decide⟩).trans (ite_eq_right hst_b0))
  have hmn : y.mem ≠ x.mem := fun heq => one_ne_zero (((hb0.symm.trans ((congrArg
    (fun m => readBitsAt 5 3304 1 64 m) (heq.trans (congrArg Memory.State.mem hms))).trans
    (testMem_act testMem_roundActFn_lt (z := 4) (by decide)))).trans
    (ite_eq_left (Or.inr (Or.inr le_rfl)))).symm)
  exact ⟨⟨commitMem0, 90⟩, r, C, frontier, src, c, x, y, hnw, hsrc, hms, hex,
    ⟨(congrArg (readBitsAt 5 (3300 + baseSubA0.val) 1 64 ·) hmy).trans
        ((hA' baseSubA0).trans (ite_eq_left hst_a0)),
      (congrArg (readBitsAt 5 (3300 + baseSubA1.val) 1 64 ·) hmy).trans
        ((hA' baseSubA1).trans (ite_eq_right hst_a1))⟩,
    hb0, (congrArg (readBitsAt 5 3305 1 64 ·) hmy).trans
      ((hB' ⟨1, by decide⟩).trans (ite_eq_left hst_b1)),
    hmn, fun heq => hmn (congrArg Data.mem heq), by
      rw [congrFun hmy 80, hft.2.modifies.2 80 (by decide) not_mem_baseWriteRegion_80]
      dsimp only [commitMem0]
      exact testMem_80 _ _⟩

end CslibFrontierTests.DataStructure.WordRAM.SubconstantMinimapBaseSub
