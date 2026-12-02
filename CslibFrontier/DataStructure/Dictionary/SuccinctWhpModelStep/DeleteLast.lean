/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SuccinctWhpModelStep.Invariants
import CslibFrontier.DataStructure.Dictionary.SuccinctWhpModelStep.MapRel
import CslibFrontier.DataStructure.Dictionary.SuccinctWhpModelStep.DeleteHelpers

/-!
# Fast-Mode Deletion Without Relocation (`fastDelete_afterDel_last_spec`)

This module proves `fastDelete_afterDel_last_spec`: when `fastFindLoc` locates key `u` at the
terminal bucket coordinate `loc_del = fs.bktCount b - 1`, `fastDeleteRemove` followed by
`fastDeleteShrink` preserves `CoreFastInv` (on `Function.update dict u none`), `OvermarsBucketInv`
on all other buckets, `PreOvermarsBucketInv` on bucket `b`, and `ValidEpochStagePreTick`.

## Main results

* `Cslib.DataStructure.Dictionary.SuccinctWhp.fastDelete_afterDel_last_spec`: invariant
  preservation for fast-mode deletion at the last occupied bucket coordinate.
-/

public section

namespace Cslib.DataStructure.Dictionary.SuccinctWhp

open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctWhp.ModelStepAux

/-- Intermediate `fsAfterDel` invariant when `fastFindLoc` finds `loc_del = loc_last`. -/
theorem fastDelete_afterDel_last_spec {c U V n_max : ℕ} {θ : SeedWhp c U n_max}
    {fs : FastState} {dict : State U} (hv : ValidFastState c U V n_max θ fs dict)
    (u : Fin U) {loc_del : ℕ}
    (hld_lt : loc_del < fs.bktCount (feistelBucket (bWhp n_max) (bktHash c U n_max θ.1) u.val))
    (hq_del : fs.quotArr
      (fs.physSlot n_max (feistelBucket (bWhp n_max) (bktHash c U n_max θ.1) u.val) loc_del) =
      keyQuotient (bWhp n_max) u.val)
    (hnot_lt : ¬(loc_del <
      fs.bktCount (feistelBucket (bWhp n_max) (bktHash c U n_max θ.1) u.val) - 1)) :
    let b := feistelBucket (bWhp n_max) (bktHash c U n_max θ.1) u.val
    let loc_last := fs.bktCount b - 1
    let fs1 := fastDeleteRemove c U n_max θ fs u b loc_del
    let fsA := fastDeleteShrink n_max b loc_last fs1
    CoreFastInv c U V n_max θ fsA (Function.update dict u none) ∧
    (∀ b' < numBucketsWhp n_max, b' ≠ b → OvermarsBucketInv c U n_max θ fsA b') ∧
    PreOvermarsBucketInv c U n_max θ fsA b ∧
    ValidEpochStagePreTick c U n_max θ fsA := by
  intro b loc_last
  set st_del := fs.locState b loc_del
  set fp_live_u := fpOfSalt c U n_max θ.2 (fs.bktSalt b) u
  set buf1 := (fastDeleteRemove c U n_max θ fs u b loc_del).buf
  set lIdx := fs.liveSliceIdx b
  set slices1 := fastDeleteLiveSlice n_max b st_del fp_live_u fs
  set slices2 := fastDeleteOvermarsSlice n_max b loc_del st_del fp_live_u fs slices1
  set rebActiveB : Bool :=
    decide (fs.rebStage = 2 ∧ fs.dirtyIdx < fs.dirtyCount ∧
      fs.dirtyBuckets fs.dirtyIdx = b ∧ fs.rebCandSalt < sMaxWhp c n_max ∧
      fs.rebCollision = 0)
  set slices3 := fastDeleteRebuildSlice n_max b loc_del st_del
    (fpOfSalt c U n_max θ.2 fs.rebCandSalt u) fs rebActiveB slices2
  set fs1_loc : FastState := { fs with buf := buf1, slices := slices3 }
  have hfs1_eq : fastDeleteRemove c U n_max θ fs u b loc_del = fs1_loc := rfl
  let fsA := fastDeleteShrink n_max b loc_last fs1_loc
  have hfsA_eq : fastDeleteShrink n_max b loc_last fs1_loc = fsA := rfl
  dsimp only
  rw [hfs1_eq, hfsA_eq]
  have hb : b < numBucketsWhp n_max := feistelBucket_lt _ _ _
  have hcnt : fs.bktCount b = loc_last + 1 := by dsimp only [b, loc_last] at hld_lt ⊢; omega
  have heq_ll : loc_del = loc_last := by dsimp only [b, loc_last] at hld_lt hnot_lt ⊢; omega
  obtain ⟨hrk_del, hfp_del⟩ := keyHashes_of_quotient_match (θ := θ) hq_del
  have hsl2_eq : slices2 = slices1 := by
    dsimp only [slices2, fastDeleteOvermarsSlice]
    refine ite_eq_right fun ⟨_, hlt_c, _⟩ => ?_
    rcases hv.overmars_valid b hb with ⟨_, _⟩ | ⟨_, _, hcur_lt, _⟩ <;> omega
  have hsl3_eq : slices3 = slices1 := by
    dsimp only [slices3, fastDeleteRebuildSlice]
    rw [hsl2_eq]
    refine ite_eq_right fun hcond => ?_
    simp only [rebActiveB, Bool.and_eq_true, decide_eq_true_eq] at hcond
    obtain ⟨⟨hs2, _, hdb, hcs, _⟩, hlt_r, _⟩ := hcond
    have hstg := hv.stage_valid
    dsimp only [ValidEpochStage] at hstg
    simp only [hs2, Nat.reduceEqDiff, ↓reduceIte] at hstg
    obtain ⟨hcur_or, _⟩ := hstg.2.2.2.2.2.2 hcs
    rw [hdb] at hcur_or
    rcases hcur_or with ⟨hc0, _⟩ | ⟨_, hc_lt, _⟩ <;> omega
  obtain ⟨hlr_b, hor_b, hro_ne⟩ := hv.roles_valid b hb
  have hl_ne_other : ∀ b' < numBucketsWhp n_max, b' ≠ b → ∀ r < 3, 3 * b' + r ≠ lIdx :=
    fun _ _ hbb _ hr => sliceIdx_ne hr hlr_b fun h => absurd h hbb
  have hsl_other {idx : ℕ} (hne : idx ≠ lIdx) : fsA.slices idx = fs.slices idx := by
    change slices3 idx = fs.slices idx
    rw [hsl3_eq]
    dsimp only [slices1, fastDeleteLiveSlice]
    split
    · exact Function.update_of_ne hne _ _
    · rfl
  have hcntA_b : fsA.bktCount b = loc_last := Function.update_self _ _ _
  have hfp_eq : ∀ salt b', fsA.fpAt c U n_max θ salt b' = fs.fpAt c U n_max θ salt b' :=
    fun salt b' => fpAt_eq_of_fields rfl rfl salt b'
  have hrk_eq : fsA.rKeyAt c U n_max θ = fs.rKeyAt c U n_max θ := rKeyAt_eq_of_fields rfl rfl
  have hls_pres : ∀ b' < numBucketsWhp n_max, ∀ loc < fsA.bktCount b',
      fsA.locState b' loc = fs.locState b' loc := by
    intro b' _ loc hloc
    dsimp only [fsA, fastDeleteShrink, fs1_loc] at hloc ⊢
    rcases eq_or_ne b' b with rfl | hbb
    · rw [Function.update_self] at hloc ⊢
      exact Function.update_of_ne (Nat.ne_of_lt hloc) _ _
    · simp [hbb]
  have hcnt_lt_orig : ∀ {b' loc}, loc < fsA.bktCount b' → loc < fs.bktCount b' :=
    fun hloc => lt_of_lt_update_le (by omega) hloc
  refine fastDelete_afterDel_of_slices (fs' := fsA) (fun _ l => l) hv rfl hcnt
      (hcnt ▸ hld_lt) hq_del rfl rfl rfl rfl rfl rfl rfl
      (by dsimp only [fsA, fastDeleteShrink, fs1_loc]; split_ifs <;> rfl)
      (by dsimp only [fsA, fastDeleteShrink, fs1_loc]; split_ifs <;> rfl)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hv.qv_global
      (fun b' loc hna => by
        dsimp only [fsA, fastDeleteShrink, fs1_loc] at hna ⊢
        rcases eq_or_ne b' b with rfl | hbb
        · rw [Function.update_self] at hna ⊢
          rcases eq_or_ne loc loc_last with rfl | hll
          · simp
          · rw [Function.update_of_ne hll]
            exact hv.locState_inactive b loc fun ⟨_, hlt⟩ => hna ⟨hb, by omega⟩
        · simp only [Function.update_of_ne hbb] at hna ⊢; exact hv.locState_inactive b' loc hna)
      (fun b' hb' l hl =>
        ⟨hcnt_lt_orig hl, hls_pres b' hb' l hl, fun salt => congrFun (hfp_eq salt b') l,
          congrFun (congrFun hrk_eq b') l, rfl, rfl, rfl, fun _ => rfl, fun hbb => by
            rw [hbb, hcntA_b] at hl; omega⟩)
      (fun _ _ h => h) (fun loc hloc hne => ⟨loc, by omega, rfl⟩)
      (fun _ _ _ _ _ => rfl) (fun h => absurd h hnot_lt)
      (fun b' hb' hbb r hr => hsl_other (hl_ne_other b' hb' hbb r hr))
      (fun _ _ _ => rfl) ?_
      (fun hep => by dsimp only; rw [ite_eq_right hnot_lt]; exact buf_del_at_ep fs.buf hep) ?_ ?_
  · obtain ⟨lm0, hvl0, hrl0⟩ := hv.live_valid b hb
    rw [hcnt] at hrl0; rw [hfp_eq]
    dsimp only [fsA, fastDeleteShrink, fs1_loc, FastState.liveSliceIdx]
    rw [hsl3_eq]; simp only [Function.update_self]
    dsimp only [slices1, fastDeleteLiveSlice, lIdx, FastState.liveSliceIdx, fp_live_u]
    rw [← hfp_del (fs.bktSalt b)]
    by_cases hinL : inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) st_del = true
    · refine ⟨_, ?_, (sliceMapRel_delete_last hrl0 (heq_ll ▸ hinL)).congr (fun _ _ => rfl)
        fun loc hlt => by rw [Function.update_of_ne (Nat.ne_of_lt hlt)]; exact Iff.rfl⟩
      rw [ite_eq_left hinL, Function.update_self, heq_ll]
      exact hvl0.delete_spec hv.hth (hv.liveInsCount_le hb) (fpAt_lt θ fs _ b loc_last)
    · refine ⟨_, ?_, (sliceMapRel_skip_last hrl0 (heq_ll ▸ hinL)).congr (fun _ _ => rfl)
        fun loc hlt => by rw [Function.update_of_ne (Nat.ne_of_lt hlt)]; exact Iff.rfl⟩
      rw [ite_eq_right hinL]; exact hvl0
  · intro _ _ hcur_lt _ hins ⟨omM, hv_om, hr_om⟩
    have hcur_le : fs.overmarsCursor b ≤ loc_last := by omega
    refine ⟨by change 16 * fs.overmarsInsCount b ≤ _; omega, omM, ?_, ?_⟩
    · have hne : fs.overmarsSliceIdx b ≠ lIdx := sliceIdx_ne hor_b hlr_b fun _ => hro_ne.symm
      change ValidWhpSlice n_max (fs.overmarsInsCount b) (fsA.slices (fs.overmarsSliceIdx b)) omM
      rwa [hsl_other hne]
    · rw [hfp_eq]
      exact hr_om.congr (fun _ _ => rfl) fun loc hlt => by
        rw [hls_pres b hb loc (hcntA_b.symm ▸ hlt.trans_le hcur_le)]
  · intro _ hd2 hd3 hreb hcs
    obtain ⟨hcur_r, rm, hvr, hrr⟩ := hreb hcs
    set bc := fs.dirtyBuckets fs.dirtyIdx
    have hbc : bc < numBucketsWhp n_max := hd3 fs.dirtyIdx hd2
    have hne_rl : fs.rebSliceIdx bc ≠ lIdx :=
      sliceIdx_ne (rebRole_props (hv.roles_valid bc hbc).1 (hv.roles_valid bc hbc).2.1
        (hv.roles_valid bc hbc).2.2).1 hlr_b fun hbb => by
          rw [hbb]; exact (rebRole_props hlr_b hor_b hro_ne).2.1
    have hcnt_bc : fsA.bktCount bc ≤ fs.bktCount bc ∧ fs.rebScanCursor ≤ fsA.bktCount bc := by
      dsimp only [fsA, fastDeleteShrink, fs1_loc]
      rcases eq_or_ne bc b with hbb | hbb
      · rw [hbb] at hcur_r ⊢; rw [Function.update_self]
        rcases hcur_r with ⟨hc0, _⟩ | ⟨_, hc_lt, _⟩ <;> omega
      · rw [Function.update_of_ne hbb]
        rcases hcur_r with ⟨hc0, _⟩ | ⟨_, hc_lt, _⟩ <;> omega
    have hpre : ∀ l < min (fs.bktCount bc) fs.rebScanCursor, l < fsA.bktCount bc :=
      fun l hl => by omega
    change ((fs.rebScanCursor = 0 ∧ fs.rebInsCount = 0) ∨
      (16 ≤ fs.rebScanCursor ∧ fs.rebScanCursor ≤ fsA.bktCount bc ∧
        16 * fs.rebInsCount ≤ 17 * fs.rebScanCursor)) ∧
      ∃ rebMap, ValidWhpSlice n_max fs.rebInsCount (fsA.slices (fs.rebSliceIdx bc)) rebMap ∧
        SliceMapRel (fsA.fpAt c U n_max θ fs.rebCandSalt bc)
          (fun loc => fsA.locState bc loc = 1 ∨ fsA.locState bc loc = 2 + fs.oldEp)
          (min (fsA.bktCount bc) fs.rebScanCursor) rebMap
    rw [hfp_eq, hsl_other hne_rl,
      show min (fsA.bktCount bc) fs.rebScanCursor = min (fs.bktCount bc) fs.rebScanCursor by omega]
    refine ⟨?_, rm, hvr, hrr.congr (fun _ _ => rfl) fun loc hlt => by
      rw [hls_pres bc hbc loc (hpre loc hlt)]⟩
    rcases hcur_r with ⟨hc0, hi0⟩ | ⟨h16, _, hins⟩
    · exact Or.inl ⟨hc0, hi0⟩
    · exact Or.inr ⟨h16, hcnt_bc.2, by omega⟩

end Cslib.DataStructure.Dictionary.SuccinctWhp

end
