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

/-!
# Per-Bucket Shadow-Rebuild Step Preservation (`overmarsStep_spec`)

This module proves `overmarsStep_spec` for `SuccinctWhpModel`: advancing the per-bucket Overmars
shadow B+-tree scan by `16` coordinates (and swapping `liveRole` / `overmarsRole` upon completion)
restores `OvermarsBucketInv` on bucket `b` while preserving `CoreFastInv`, `OvermarsBucketInv` on
all other buckets, `ValidEpochStage`, and `ValidEpochStagePreTick`.

## Main results

* `Cslib.DataStructure.Dictionary.SuccinctWhp.overmarsStep_spec`: background per-bucket shadow
  rebuild preserves `CoreFastInv`, `OvermarsBucketInv`, and `ValidEpochStage` /
  `ValidEpochStagePreTick`.
-/

public section

namespace Cslib.DataStructure.Dictionary.SuccinctWhp

open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient

private abbrev mkOvermarsState (fs : FastState) (b cur ins : ℕ) (sl : BTreeSlice) : FastState :=
  { fs with
    overmarsActive := Function.update fs.overmarsActive b 1
    overmarsCursor := Function.update fs.overmarsCursor b cur
    overmarsInsCount := Function.update fs.overmarsInsCount b ins
    slices := Function.update fs.slices (fs.overmarsSliceIdx b) sl }

private theorem epochStages_of_overmarsUpdate {c U n_max : ℕ} {θ : SeedWhp c U n_max}
    {fs : FastState} {lr or_ lic oa oc oi : ℕ → ℕ} {sl : ℕ → BTreeSlice}
    (hsl : ∀ bc < numBucketsWhp n_max,
      sl (3 * bc + (3 - lr bc - or_ bc)) = fs.slices (fs.rebSliceIdx bc)) :
    let fs' : FastState :=
      { fs with
        liveRole := lr, overmarsRole := or_, liveInsCount := lic
        overmarsActive := oa, overmarsCursor := oc, overmarsInsCount := oi
        slices := sl }
    (ValidEpochStage c U n_max θ fs → ValidEpochStage c U n_max θ fs') ∧
    (ValidEpochStagePreTick c U n_max θ fs → ValidEpochStagePreTick c U n_max θ fs') := by
  intro fs'
  have hfp (salt bc : ℕ) : fs'.fpAt c U n_max θ salt bc = fs.fpAt c U n_max θ salt bc :=
    fpAt_eq_of_fields rfl rfl salt bc
  constructor <;> intro h <;>
    dsimp only [ValidEpochStage, ValidEpochStagePreTick] at h ⊢ <;>
    (by_cases hs2 : fs.rebStage = 2
     · have hs2' : fs'.rebStage = 2 := hs2
       simp only [hs2, hs2', show ¬(2 = 0) by decide, show ¬(2 = 1) by decide, ↓reduceIte] at h ⊢
       obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6, hreb⟩ := h
       refine ⟨hd1, hd2, hd3, hd4, hd5, hd6, fun hlt => ?_⟩
       obtain ⟨hcur_r, hinj_r, rm, hvr, hrr⟩ := hreb hlt
       have hbc := hd3 fs.dirtyIdx hd2
       rw [hfp]
       exact ⟨hcur_r, hinj_r, rm, by
         change ValidWhpSlice n_max fs.rebInsCount
           (sl (3 * fs.dirtyBuckets fs.dirtyIdx +
             (3 - lr (fs.dirtyBuckets fs.dirtyIdx) - or_ (fs.dirtyBuckets fs.dirtyIdx)))) rm
         rwa [hsl _ hbc], hrr⟩
     · have hs2' : fs'.rebStage ≠ 2 := hs2
       simp only [hs2, hs2', ↓reduceIte] at h ⊢
       exact h)

/-- Bounded-fuel invariant for `overmarsScanSteps` over `rem` coordinates of bucket `b`. -/
private theorem overmarsScanSteps_spec {c U n_max b : ℕ} (hth : whpThreshold c ≤ n_max)
    (θ : SeedWhp c U n_max) (fs : FastState)
    (hcnt_le : fs.bktCount b ≤ 3 * (slabScale n_max) ^ 12)
    (hinj : ∀ l₁ < fs.bktCount b, ∀ l₂ < fs.bktCount b,
      inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fs.locState b l₁) = true →
      inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fs.locState b l₂) = true →
      fs.fpAt c U n_max θ (fs.bktSalt b) b l₁ = fs.fpAt c U n_max θ (fs.bktSalt b) b l₂ →
      l₁ = l₂)
    (rem cur0 ins0 : ℕ) (sl0 : BTreeSlice) (omMap0 : ℕ → Option ℕ)
    (hins_ub : ins0 + rem ≤ 8 * (slabScale n_max) ^ 12)
    (hv0 : ValidWhpSlice n_max ins0 sl0 omMap0)
    (hrel0 : SliceMapRel (fs.fpAt c U n_max θ (fs.bktSalt b) b)
      (fun loc => inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fs.locState b loc) = true)
      (min (fs.bktCount b) cur0) omMap0) :
    ∃ sl' cur' ins' omMap',
      overmarsScanSteps c U n_max θ b rem (mkOvermarsState fs b cur0 ins0 sl0) =
        mkOvermarsState fs b cur' ins' sl' ∧
      cur' = cur0 + rem ∧
      ins' ≤ ins0 + rem ∧
      ValidWhpSlice n_max ins' sl' omMap' ∧
      SliceMapRel (fs.fpAt c U n_max θ (fs.bktSalt b) b)
        (fun loc => inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fs.locState b loc) = true)
        (min (fs.bktCount b) cur') omMap' := by
  induction rem generalizing cur0 ins0 sl0 omMap0 with
  | zero => exact ⟨sl0, cur0, ins0, omMap0, rfl, rfl, le_rfl, hv0, hrel0⟩
  | succ rem ih =>
    set fs0 := mkOvermarsState fs b cur0 ins0 sl0
    have hfp0 : fs0.fpAt c U n_max θ (fs0.bktSalt b) b = fs.fpAt c U n_max θ (fs.bktSalt b) b :=
      fpAt_eq_of_fields rfl rfl _ _
    have hstep : ∃ sl1 ins1 omMap1,
        overmarsScanSteps c U n_max θ b (rem + 1) fs0 =
          overmarsScanSteps c U n_max θ b rem (mkOvermarsState fs b (cur0 + 1) ins1 sl1) ∧
        ins1 ≤ ins0 + 1 ∧
        ValidWhpSlice n_max ins1 sl1 omMap1 ∧
        SliceMapRel (fs.fpAt c U n_max θ (fs.bktSalt b) b)
          (fun loc =>
            inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fs.locState b loc) = true)
          (min (fs.bktCount b) (cur0 + 1)) omMap1 := by
      have hcur0 : fs0.overmarsCursor b = cur0 := Function.update_self _ _ _
      have hins0 : fs0.overmarsInsCount b = ins0 := Function.update_self _ _ _
      have hsl0 : fs0.slices (fs0.overmarsSliceIdx b) = sl0 := Function.update_self _ _ _
      dsimp only [overmarsScanSteps]
      simp only [hcur0, hins0, hsl0, hfp0,
        show fs0.bktCount = fs.bktCount from rfl,
        show fs0.rebStage = fs.rebStage from rfl,
        show fs0.oldEp = fs.oldEp from rfl,
        show fs0.rebDoneFlag = fs.rebDoneFlag from rfl,
        show fs0.locState = fs.locState from rfl]
      by_cases hcond : cur0 < fs.bktCount b ∧
          inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fs.locState b cur0) = true
      · rw [ite_eq_left hcond]
        obtain ⟨hcur_lt, hlive_cur⟩ := hcond
        rw [Nat.min_eq_right hcur_lt.le] at hrel0
        have hval_lt : cur0 < 2 ^ valLaneBitsWhp n_max := by rw [two_pow_valLaneBitsWhp]; omega
        have hins1 := hv0.insert_spec hth (by omega) (fpAt_lt θ fs (fs.bktSalt b) b cur0) hval_lt
        have hrel1 := hrel0.step_true hlive_cur fun loc hlt hpl heq =>
          Nat.ne_of_lt hlt (hinj loc (hlt.trans hcur_lt) cur0 hcur_lt hpl hlive_cur heq)
        refine ⟨_, _, _, ?_, le_rfl, hins1.2, Nat.min_eq_right (Nat.succ_le_of_lt hcur_lt) ▸ hrel1⟩
        congr 1
        dsimp only [fs0, mkOvermarsState, FastState.overmarsSliceIdx]
        rw [Function.update_idem, Function.update_idem, Function.update_idem]
      · rw [ite_eq_right hcond]
        have hrel1 : SliceMapRel (fs.fpAt c U n_max θ (fs.bktSalt b) b)
            (fun loc =>
              inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fs.locState b loc) = true)
            (min (fs.bktCount b) (cur0 + 1)) omMap0 := by
          by_cases hcur_lt : cur0 < fs.bktCount b
          · rw [Nat.min_eq_right hcur_lt.le] at hrel0
            rw [Nat.min_eq_right (Nat.succ_le_of_lt hcur_lt)]
            exact hrel0.step_false fun hl => hcond ⟨hcur_lt, hl⟩
          · have hge : fs.bktCount b ≤ cur0 := Nat.not_lt.mp hcur_lt
            rw [Nat.min_eq_left hge] at hrel0
            rwa [Nat.min_eq_left (hge.trans (Nat.le_succ cur0))]
        refine ⟨sl0, ins0, omMap0, ?_, Nat.le_succ _, hv0, hrel1⟩
        congr 1
        dsimp only [fs0, mkOvermarsState]
        rw [Function.update_idem]
    obtain ⟨sl1, ins1, omMap1, hstep_eq, hins1_le, hv1, hrel1⟩ := hstep
    obtain ⟨sl', cur', ins', omMap', heq', hcur', hins', hv', hrel'⟩ :=
      ih (cur0 + 1) ins1 sl1 omMap1 (by omega) hv1 hrel1
    exact ⟨sl', cur', ins', omMap', hstep_eq.trans heq', by omega, by omega, hv', hrel'⟩

/-- Single-bucket Overmars update preserving `CoreFastInv`, off-bucket `OvermarsBucketInv`, and
both `ValidEpochStage` and `ValidEpochStagePreTick`, shared by the swap and continue branches of
`overmarsStep`. -/
private theorem overmarsBucketUpdate_spec {c U V n_max b : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {dict : State U}
    {lr or_ lic oa oc oi : ℕ → ℕ} {sl1 : BTreeSlice}
    (hc : CoreFastInv c U V n_max θ fs dict)
    (hb : b < numBucketsWhp n_max)
    (hom_other : ∀ b' < numBucketsWhp n_max, b' ≠ b → OvermarsBucketInv c U n_max θ fs b')
    (hrolesB : lr b < 3 ∧ or_ b < 3 ∧ lr b ≠ or_ b)
    (hsum : lr b + or_ b = fs.liveRole b + fs.overmarsRole b)
    (hother : ∀ b', b' ≠ b →
      lr b' = fs.liveRole b' ∧ or_ b' = fs.overmarsRole b' ∧
      lic b' = fs.liveInsCount b' ∧ oa b' = fs.overmarsActive b' ∧
      oc b' = fs.overmarsCursor b' ∧ oi b' = fs.overmarsInsCount b')
    (hliveB : ∃ liveMap,
      ValidWhpSlice n_max (lic b)
        (Function.update fs.slices (fs.overmarsSliceIdx b) sl1 (3 * b + lr b)) liveMap ∧
      SliceMapRel (fs.fpAt c U n_max θ (fs.bktSalt b) b)
        (fun loc => inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fs.locState b loc) = true)
        (fs.bktCount b) liveMap)
    (homB :
      OvermarsBucketInv c U n_max θ
        { fs with
          liveRole := lr, overmarsRole := or_, liveInsCount := lic
          overmarsActive := oa, overmarsCursor := oc, overmarsInsCount := oi
          slices := Function.update fs.slices (fs.overmarsSliceIdx b) sl1 } b) :
    let fs' : FastState :=
      { fs with
        liveRole := lr, overmarsRole := or_, liveInsCount := lic
        overmarsActive := oa, overmarsCursor := oc, overmarsInsCount := oi
        slices := Function.update fs.slices (fs.overmarsSliceIdx b) sl1 }
    CoreFastInv c U V n_max θ fs' dict ∧
    (∀ b' < numBucketsWhp n_max, OvermarsBucketInv c U n_max θ fs' b') ∧
    (ValidEpochStage c U n_max θ fs → ValidEpochStage c U n_max θ fs') ∧
    (ValidEpochStagePreTick c U n_max θ fs → ValidEpochStagePreTick c U n_max θ fs') ∧
    fs'.curEp = fs.curEp ∧
    fs'.epochClock = fs.epochClock ∧
    fs'.rebStage = fs.rebStage ∧
    fs'.buf = fs.buf := by
  intro fs'
  obtain ⟨hlr_lt, hor_lt, hro_ne⟩ := hc.roles_valid b hb
  obtain ⟨hstage, hpreTick⟩ := epochStages_of_overmarsUpdate (θ := θ) (fs := fs)
    (lr := lr) (or_ := or_) (lic := lic) (oa := oa) (oc := oc) (oi := oi) (sl := fs'.slices)
    fun bc hbc => by
      obtain ⟨hlr', hor', hne'⟩ := hc.roles_valid bc hbc
      have hridx : 3 * bc + (3 - lr bc - or_ bc) = fs.rebSliceIdx bc := by
        dsimp only [FastState.rebSliceIdx, FastState.rebRole]
        rcases eq_or_ne bc b with rfl | hbb
        · omega
        · obtain ⟨h1, h2, _⟩ := hother bc hbb
          rw [h1, h2]
      rw [hridx]
      exact Function.update_of_ne (sliceIdx_ne (by dsimp only [FastState.rebRole]; omega) hor_lt
        fun h => by subst h; dsimp only [FastState.rebRole]; omega) _ _
  refine ⟨?_, ?_, hstage, hpreTick, rfl, rfl, rfl, rfl⟩
  · refine { hc with
      roles_valid := fun b' hb' => by
        dsimp only [fs']
        rcases eq_or_ne b' b with rfl | hbb
        · exact hrolesB
        · obtain ⟨h1, h2, _⟩ := hother b' hbb
          rw [h1, h2]
          exact hc.roles_valid b' hb'
      live_valid := fun b' hb' => by
        rcases eq_or_ne b' b with rfl | hbb
        · obtain ⟨lm, hvl, hrl⟩ := hliveB
          exact ⟨lm, hvl, by rwa [fpAt_eq_of_fields (fs₁ := fs') (fs₂ := fs) rfl rfl]⟩
        · obtain ⟨h1, _, h3, _⟩ := hother b' hbb
          obtain ⟨lm, hvl, hrl⟩ := hc.live_valid b' hb'
          refine ⟨lm, ?_, by rwa [fpAt_eq_of_fields (fs₁ := fs') (fs₂ := fs) rfl rfl]⟩
          dsimp only [FastState.liveSliceIdx, FastState.overmarsSliceIdx, fs']
          rw [h1, h3,
            Function.update_of_ne
              (sliceIdx_ne (hc.roles_valid b' hb').1 hor_lt fun h => absurd h hbb)]
          exact hvl }
  · intro b' hb'
    rcases eq_or_ne b' b with rfl | hbb
    · exact homB
    · obtain ⟨_, h2, h3, h4, h5, h6⟩ := hother b' hbb
      refine (hom_other b' hb' hbb).of_eq_on (fpAt_eq_of_fields rfl rfl _ _) rfl rfl rfl rfl rfl
        h3 h4 h5 h6 ?_
      dsimp only [FastState.overmarsSliceIdx, fs']
      rw [h2,
        Function.update_of_ne
          (sliceIdx_ne (hc.roles_valid b' hb').2.1 hor_lt fun h => absurd h hbb)]

/-- `overmarsStep` on bucket `b < numBucketsWhp n_max` restores `OvermarsBucketInv` on `b` while
preserving `CoreFastInv`, `OvermarsBucketInv` on all `b' ≠ b`, `ValidEpochStage`, and
`ValidEpochStagePreTick`. -/
theorem overmarsStep_spec {c U V n_max b : ℕ} {θ : SeedWhp c U n_max}
    {fs : FastState} {dict : State U}
    (hc : CoreFastInv c U V n_max θ fs dict)
    (hb : b < numBucketsWhp n_max)
    (hom_other : ∀ b' < numBucketsWhp n_max, b' ≠ b → OvermarsBucketInv c U n_max θ fs b')
    (hom_b : PreOvermarsBucketInv c U n_max θ fs b) :
    let fs' := overmarsStep c U n_max θ b fs
    CoreFastInv c U V n_max θ fs' dict ∧
    (∀ b' < numBucketsWhp n_max, OvermarsBucketInv c U n_max θ fs' b') ∧
    (ValidEpochStage c U n_max θ fs → ValidEpochStage c U n_max θ fs') ∧
    (ValidEpochStagePreTick c U n_max θ fs → ValidEpochStagePreTick c U n_max θ fs') ∧
    fs'.curEp = fs.curEp ∧
    fs'.epochClock = fs.epochClock ∧
    fs'.rebStage = fs.rebStage ∧
    fs'.buf = fs.buf := by
  have hL12 : 4096 ≤ (slabScale n_max) ^ 12 := Nat.pow_le_pow_left (two_le_slabScale n_max) 12
  have hcnt_3L : fs.bktCount b ≤ 3 * (slabScale n_max) ^ 12 :=
    (hc.bktCount_le b hb).trans totalLocalCoordsWhp_le_three_mul
  obtain ⟨hlr_lt, hor_lt, hro_ne⟩ := hc.roles_valid b hb
  unfold overmarsStep
  dsimp only
  by_cases hnoop : fs.overmarsActive b = 0 ∧ ¬(5 * (slabScale n_max) ^ 12 ≤ fs.liveInsCount b)
  · have hact_eq : overmarsAfterActivate n_max b fs = fs :=
      ite_eq_right fun ⟨_, h⟩ => hnoop.2 h
    rw [hact_eq, ite_eq_right (by omega : ¬(fs.overmarsActive b = 1))]
    refine ⟨hc, fun b' hb' => ?_, id, id, rfl, rfl, rfl, rfl⟩
    rcases eq_or_ne b' b with rfl | hbb
    · exact Or.inl ⟨hnoop.1, Nat.lt_of_not_le hnoop.2⟩
    · exact hom_other b' hb' hbb
  · have hact : ∃ cur0 ins0 sl0 omMap0,
        overmarsAfterActivate n_max b fs = mkOvermarsState fs b cur0 ins0 sl0 ∧
        cur0 ≤ fs.bktCount b ∧
        16 * (fs.liveInsCount b - 5 * (slabScale n_max) ^ 12) ≤ cur0 + 16 ∧
        16 * ins0 ≤ 17 * cur0 ∧
        ValidWhpSlice n_max ins0 sl0 omMap0 ∧
        SliceMapRel (fs.fpAt c U n_max θ (fs.bktSalt b) b)
          (fun loc =>
            inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fs.locState b loc) = true)
          (min (fs.bktCount b) cur0) omMap0 := by
      rcases hom_b with ⟨ha0, hlic_le⟩ | ⟨ha1, _, hcur_le, hlin, hins_le, omMap0, hv0, hrel0⟩
      · have htrig : 5 * (slabScale n_max) ^ 12 ≤ fs.liveInsCount b :=
          by_contra fun h => hnoop ⟨ha0, h⟩
        refine ⟨0, 0, resetBTreeSlice (fs.slices (fs.overmarsSliceIdx b)), fun _ => none,
          ite_eq_left ⟨ha0, htrig⟩, Nat.zero_le _, by omega, by omega,
          validWhpSlice_zero _ 0 _, ?_⟩
        rw [Nat.min_zero]
        exact SliceMapRel.empty_of_not _ _ 0 fun _ h => absurd h (Nat.not_lt_zero _)
      · refine ⟨fs.overmarsCursor b, fs.overmarsInsCount b, fs.slices (fs.overmarsSliceIdx b),
          omMap0, ?_, hcur_le, hlin, hins_le, hv0, hrel0⟩
        dsimp only [overmarsAfterActivate, mkOvermarsState]
        rw [ite_eq_right (by omega : ¬(fs.overmarsActive b = 0 ∧ _)),
          Function.update_eq_self_iff.mpr ha1.symm,
          Function.update_eq_self, Function.update_eq_self, Function.update_eq_self]
    obtain ⟨cur0, ins0, sl0, omMap0, hfs0_eq, hcur0_le, hlin0, hins0, hv0, hrel0⟩ := hact
    rw [hfs0_eq, ite_eq_left (show (mkOvermarsState fs b cur0 ins0 sl0).overmarsActive b = 1 from
      Function.update_self _ _ _)]
    obtain ⟨sl1, cur1, ins1, omMap1, hscan_eq, hcur1, hins1, hv1, hrel1⟩ :=
      overmarsScanSteps_spec hc.hth θ fs hcnt_3L (hc.live_fp_inj b hb) 16 cur0 ins0 sl0 omMap0
        (by omega) hv0 hrel0
    rw [hscan_eq]
    have hcur1_eq : (mkOvermarsState fs b cur1 ins1 sl1).overmarsCursor b = cur1 :=
      Function.update_self _ _ _
    by_cases hdone : fs.bktCount b ≤ cur1
    · rw [ite_eq_left (hcur1_eq.symm ▸ hdone)]
      rw [Nat.min_eq_left hdone] at hrel1
      have hroles_sw : Function.update fs.liveRole b (fs.overmarsRole b) b < 3 ∧
          Function.update fs.overmarsRole b (fs.liveRole b) b < 3 ∧
          Function.update fs.liveRole b (fs.overmarsRole b) b ≠
            Function.update fs.overmarsRole b (fs.liveRole b) b := by
        simp only [Function.update_self]
        exact ⟨hor_lt, hlr_lt, hro_ne.symm⟩
      have hsum_sw : Function.update fs.liveRole b (fs.overmarsRole b) b +
          Function.update fs.overmarsRole b (fs.liveRole b) b =
          fs.liveRole b + fs.overmarsRole b := by
        simp only [Function.update_self]
        exact Nat.add_comm _ _
      refine overmarsBucketUpdate_spec hc hb hom_other hroles_sw hsum_sw
        (fun b' hbb => ⟨Function.update_of_ne hbb _ _, Function.update_of_ne hbb _ _,
          Function.update_of_ne hbb _ _,
          (Function.update_of_ne hbb _ _).trans (Function.update_of_ne hbb _ _),
          (Function.update_of_ne hbb _ _).trans (Function.update_of_ne hbb _ _),
          (Function.update_of_ne hbb _ _).trans (Function.update_of_ne hbb _ _)⟩)
        ⟨omMap1, by
          dsimp only [FastState.overmarsSliceIdx]
          simp only [Function.update_self]
          exact hv1, hrel1⟩
        (Or.inl ⟨Function.update_self _ _ _, by
          simp only [Function.update_self]
          omega⟩)
    · rw [ite_eq_right (hcur1_eq.symm ▸ hdone)]
      have hcur_lt_b : cur1 < fs.bktCount b := Nat.lt_of_not_le hdone
      rw [Nat.min_eq_right hcur_lt_b.le] at hrel1
      obtain ⟨lm, hvl, hrl⟩ := hc.live_valid b hb
      have homB : OvermarsBucketInv c U n_max θ (mkOvermarsState fs b cur1 ins1 sl1) b := by
        refine Or.inr ?_
        dsimp only [mkOvermarsState, FastState.overmarsSliceIdx]
        simp only [Function.update_self]
        rw [fpAt_eq_of_fields rfl rfl]
        exact ⟨trivial, by omega, hcur_lt_b, by omega, by omega, omMap1, hv1, hrel1⟩
      exact overmarsBucketUpdate_spec hc hb hom_other ⟨hlr_lt, hor_lt, hro_ne⟩ rfl
        (fun b' hbb => ⟨rfl, rfl, rfl, Function.update_of_ne hbb _ _,
          Function.update_of_ne hbb _ _, Function.update_of_ne hbb _ _⟩)
        ⟨lm, by
          dsimp only [FastState.overmarsSliceIdx]
          rw [Function.update_of_ne (sliceIdx_ne hlr_lt hor_lt fun _ => hro_ne)]
          exact hvl, hrl⟩ homB

end Cslib.DataStructure.Dictionary.SuccinctWhp

end
