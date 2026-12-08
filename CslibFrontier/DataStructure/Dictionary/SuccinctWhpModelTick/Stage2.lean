/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SuccinctWhpModelStep
-- `import all`: reads private invariant-transfer helper `step_of_inLiveTree_eq` from `Common`.
import all CslibFrontier.DataStructure.Dictionary.SuccinctWhpModelTick.Common

/-!
# Epoch Rebuild Stage 2 (Candidate-Salt Scanning and Live-Slice Swap)

Internal correctness proofs for `rebScanSteps` and `epochTickStage2`
[BenderFarachColtonKuszmaulKuszmaul2024].

## Main results

* `Cslib.DataStructure.Dictionary.SuccinctWhp.epochTickStage2_spec`: Stage 2 preserves
  `CoreFastInv` and `OvermarsBucketInv` and restores `ValidEpochStage`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul,
  *Modern Hashing Made Simple*, Sections 3–5][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.SuccinctWhp

open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Finset
open scoped BigOperators

/-- A rebuild scan either finds two scanned coordinates with the same fingerprint, or extends
the partial inverse to the scanned prefix and charges at most one insertion per step. -/
theorem rebScanSteps_spec {c U n_max b : ℕ} (hth : whpThreshold c ≤ n_max)
    (θ : SeedWhp c U n_max) (rem : ℕ) (fs : FastState)
    (hcoll0 : fs.rebCollision = 0)
    (hcnt_le : fs.bktCount b ≤ 3 * (slabScale n_max) ^ 12)
    (hins_ub : fs.rebInsCount + rem ≤ 8 * (slabScale n_max) ^ 12)
    (hreb0 : ∃ rebMap,
      ValidWhpSlice n_max fs.rebInsCount (fs.slices (fs.rebSliceIdx b)) rebMap ∧
      SliceMapRel (fs.fpAt c U n_max θ fs.rebCandSalt b)
        (fun loc => fs.locState b loc = 1 ∨ fs.locState b loc = 2 + fs.oldEp)
        (min (fs.bktCount b) fs.rebScanCursor) rebMap) :
    (∃ sl' cur' ins',
      rebScanSteps c U n_max θ b rem fs =
        { fs with
          slices := Function.update fs.slices (fs.rebSliceIdx b) sl'
          rebScanCursor := cur'
          rebInsCount := ins'
          rebCollision := 1 } ∧
      cur' < fs.bktCount b ∧ (fs.locState b cur' = 1 ∨ fs.locState b cur' = 2 + fs.oldEp) ∧
      ∃ prev < cur', (fs.locState b prev = 1 ∨ fs.locState b prev = 2 + fs.oldEp) ∧
        fs.fpAt c U n_max θ fs.rebCandSalt b prev = fs.fpAt c U n_max θ fs.rebCandSalt b cur') ∨
    (∃ sl' ins' rebMap',
      rebScanSteps c U n_max θ b rem fs =
        { fs with
          slices := Function.update fs.slices (fs.rebSliceIdx b) sl'
          rebScanCursor := fs.rebScanCursor + rem
          rebInsCount := ins' } ∧
      ins' ≤ fs.rebInsCount + rem ∧
      ValidWhpSlice n_max ins' sl' rebMap' ∧
      SliceMapRel (fs.fpAt c U n_max θ fs.rebCandSalt b)
        (fun loc => fs.locState b loc = 1 ∨ fs.locState b loc = 2 + fs.oldEp)
        (min (fs.bktCount b) (fs.rebScanCursor + rem)) rebMap') := by
  induction rem generalizing fs with
  | zero =>
    obtain ⟨rm, hvr, hrr⟩ := hreb0
    exact Or.inr ⟨fs.slices (fs.rebSliceIdx b), fs.rebInsCount, rm,
      by simp [rebScanSteps], le_rfl, hvr, by simpa using hrr⟩
  | succ rem ih =>
    obtain ⟨rm0, hvr0, hrr0⟩ := hreb0
    set cur := fs.rebScanCursor
    set rIdx := fs.rebSliceIdx b
    set fp := fs.fpAt c U n_max θ fs.rebCandSalt b cur
    have hfp_lt : fp < 2 ^ fpBitsWhp n_max := fpAt_lt θ fs _ b cur
    by_cases hcol : cur < fs.bktCount b ∧
        (fs.locState b cur = 1 ∨ fs.locState b cur = 2 + fs.oldEp) ∧
        ∃ prev, btreeLookup (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
          (fs.slices rIdx) fp = some prev
    · obtain ⟨hlt, htag, prev, hlk⟩ := hcol
      obtain ⟨hprev_lt, hprev_tag, hfp⟩ := (hrr0.2 fp prev).mp
        ((hvr0.lookup_eq hth (by omega) hfp_lt).symm.trans hlk)
      refine Or.inl ⟨fs.slices rIdx, cur, fs.rebInsCount, ?_, hlt, htag, prev,
        hprev_lt.trans_le (Nat.min_le_right _ _), hprev_tag, hfp⟩
      dsimp only [rebScanSteps]
      rw [ite_eq_right (not_not.mpr hcoll0), ite_eq_left ⟨hlt, htag⟩, hlk]
      cases rem <;> simp [rebScanSteps, cur, rIdx]
    · obtain ⟨sl₁, ins₁, rm₁, hstep_eq, hins₁, hv₁, hr₁⟩ :
          ∃ sl₁ ins₁ rm₁,
            rebScanSteps c U n_max θ b (rem + 1) fs =
              rebScanSteps c U n_max θ b rem
                { fs with
                  slices := Function.update fs.slices rIdx sl₁
                  rebScanCursor := cur + 1
                  rebInsCount := ins₁ } ∧
            ins₁ ≤ fs.rebInsCount + 1 ∧ ValidWhpSlice n_max ins₁ sl₁ rm₁ ∧
            SliceMapRel (fs.fpAt c U n_max θ fs.rebCandSalt b)
              (fun loc => fs.locState b loc = 1 ∨ fs.locState b loc = 2 + fs.oldEp)
              (min (fs.bktCount b) (cur + 1)) rm₁ := by
        dsimp only [rebScanSteps]
        rw [ite_eq_right (not_not.mpr hcoll0)]
        by_cases hact : cur < fs.bktCount b ∧
            (fs.locState b cur = 1 ∨ fs.locState b cur = 2 + fs.oldEp)
        · rw [ite_eq_left hact]
          cases hlk : btreeLookup (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
              (fs.slices rIdx) fp with
          | some prev => exact absurd ⟨hact.1, hact.2, prev, hlk⟩ hcol
          | none =>
            have hcur_val : cur < 2 ^ valLaneBitsWhp n_max := by
              rw [two_pow_valLaneBitsWhp n_max]; omega
            rw [Nat.min_eq_right hact.1.le] at hrr0
            refine ⟨_, fs.rebInsCount + 1, Function.update rm0 fp (some cur), rfl, le_rfl,
              (hvr0.insert_spec hth (by omega) hfp_lt hcur_val).2, ?_⟩
            rw [Nat.min_eq_right (Nat.succ_le_of_lt hact.1)]
            exact hrr0.step_true hact.2
              ((hrr0.1 fp).mp ((hvr0.lookup_eq hth (by omega) hfp_lt).symm.trans hlk))
        · rw [ite_eq_right hact]
          refine ⟨fs.slices rIdx, fs.rebInsCount, rm0, by rw [Function.update_eq_self],
            Nat.le_succ _, hvr0, ?_⟩
          by_cases hlt : cur < fs.bktCount b
          · rw [Nat.min_eq_right hlt.le] at hrr0
            rw [Nat.min_eq_right (Nat.succ_le_of_lt hlt)]
            exact hrr0.step_false fun hp => hact ⟨hlt, hp⟩
          · rwa [show min (fs.bktCount b) (cur + 1) = min (fs.bktCount b) cur by omega]
      rw [hstep_eq]
      set fs1 : FastState :=
        { fs with
          slices := Function.update fs.slices rIdx sl₁
          rebScanCursor := cur + 1
          rebInsCount := ins₁ }
      have hfp1 : fs1.fpAt c U n_max θ fs1.rebCandSalt b =
          fs.fpAt c U n_max θ fs.rebCandSalt b := fpAt_eq_of_fields rfl rfl _ _
      have hr1_idx : fs1.rebSliceIdx b = rIdx := rfl
      rcases ih fs1 hcoll0 hcnt_le (by dsimp only [fs1]; omega)
        ⟨rm₁, by rw [hr1_idx]; dsimp only [fs1]; rw [Function.update_self]; exact hv₁,
          by dsimp only [fs1]; rw [hfp1]; exact hr₁⟩ with
        ⟨sl', cur', ins', heq, hcol'⟩ | ⟨sl', ins', rm', heq, hins', hv', hr'⟩
      · exact Or.inl ⟨sl', cur', ins',
          by simpa only [hr1_idx, fs1, Function.update_idem] using heq, hcol'⟩
      · dsimp only [fs1] at hins' hr'
        have hadd : cur + 1 + rem = cur + (rem + 1) := by omega
        rw [hfp1, hadd] at hr'
        exact Or.inr ⟨sl', ins', rm',
          by simpa only [hr1_idx, fs1, Function.update_idem, hadd] using heq,
          by omega, hv', hr'⟩

private theorem rebSlice_disjoint {c U V n_max b : ℕ} {θ : SeedWhp c U n_max}
    {fs : FastState} {dict : State U} (hc : CoreFastInv c U V n_max θ fs dict)
    (hb : b < numBucketsWhp n_max) :
    (fs.rebRole b < 3 ∧ fs.rebRole b ≠ fs.liveRole b ∧ fs.rebRole b ≠ fs.overmarsRole b) ∧
    (∀ b' < numBucketsWhp n_max, fs.liveSliceIdx b' ≠ fs.rebSliceIdx b) ∧
    (∀ b' < numBucketsWhp n_max, fs.overmarsSliceIdx b' ≠ fs.rebSliceIdx b) := by
  obtain ⟨_, _, _⟩ := hc.roles_valid b hb
  have hrr : fs.rebRole b < 3 ∧ fs.rebRole b ≠ fs.liveRole b ∧
      fs.rebRole b ≠ fs.overmarsRole b := by
    dsimp only [FastState.rebRole]; omega
  exact ⟨hrr,
    fun b' hb' => sliceIdx_ne (hc.roles_valid b' hb').1 hrr.1 fun h => h ▸ hrr.2.1.symm,
    fun b' hb' => sliceIdx_ne (hc.roles_valid b' hb').2.1 hrr.1 fun h => h ▸ hrr.2.2.symm⟩

/-- Swapping a completed Stage-2 rebuild slice into `liveRole b` preserves `CoreFastInv` and
`OvermarsBucketInv`. -/
private theorem epochTickStage2Swap_spec {c U V n_max b : ℕ} {θ : SeedWhp c U n_max}
    {fsScan : FastState} {dict : State U} {rm' : ℕ → Option ℕ}
    (hc : CoreFastInv c U V n_max θ fsScan dict)
    (hom : ∀ b' < numBucketsWhp n_max, OvermarsBucketInv c U n_max θ fsScan b')
    (hb : b < numBucketsWhp n_max) (hs2 : fsScan.rebStage = 2)
    (hcs_lt : fsScan.rebCandSalt < sMaxWhp c n_max)
    (hins_lt5 : fsScan.rebInsCount < 5 * (slabScale n_max) ^ 12)
    (hv' : ValidWhpSlice n_max fsScan.rebInsCount (fsScan.slices (fsScan.rebSliceIdx b)) rm')
    (hrr' : SliceMapRel (fsScan.fpAt c U n_max θ fsScan.rebCandSalt b)
      (fun loc => fsScan.locState b loc = 1 ∨ fsScan.locState b loc = 2 + fsScan.oldEp)
      (fsScan.bktCount b) rm') :
    let fsSw := epochTickStage2Swap b fsScan
    CoreFastInv c U V n_max θ fsSw dict ∧
    (∀ b' < numBucketsWhp n_max, OvermarsBucketInv c U n_max θ fsSw b') := by
  intro fsSw
  obtain ⟨_, hor_b, _⟩ := hc.roles_valid b hb
  obtain ⟨hrr_b, _, hne_om_r⟩ := rebSlice_disjoint hc hb
  have hfp_sw : ∀ s, fsSw.fpAt c U n_max θ s = fsScan.fpAt c U n_max θ s :=
    fun s => funext fun _ => fpAt_eq_of_fields rfl rfl s _
  have hlive (b' : ℕ) (hb' : b' < numBucketsWhp n_max) :
      ∃ lm,
        ValidWhpSlice n_max (fsSw.liveInsCount b') (fsSw.slices (fsSw.liveSliceIdx b')) lm ∧
        SliceMapRel (fsSw.fpAt c U n_max θ (fsSw.bktSalt b') b')
          (fun loc => inLiveTree fsSw.rebStage fsSw.oldEp (fsSw.rebDoneFlag b')
            (fsSw.locState b' loc) = true) (fsSw.bktCount b') lm := by
    rw [show fsSw.rebStage = 2 from hs2, hfp_sw]
    rcases eq_or_ne b b' with rfl | hbb
    · have hl_idx : fsSw.liveSliceIdx b = fsScan.rebSliceIdx b := by
        simp only [fsSw, epochTickStage2Swap, FastState.liveSliceIdx, FastState.rebSliceIdx,
          Function.update_self]
      rw [hl_idx, show fsSw.slices (fsScan.rebSliceIdx b) =
        fsScan.slices (fsScan.rebSliceIdx b) from Function.update_of_ne (hne_om_r b hb).symm _ _]
      simp only [fsSw, epochTickStage2Swap, Function.update_self]
      exact ⟨rm', hv', hrr'.congr (fun _ _ => rfl) fun loc _ => by
        simp only [inLiveTree, FastState.oldEp, beq_self_eq_true, Bool.and_true, Bool.true_or,
          Bool.or_eq_true, beq_iff_eq]⟩
    · have hl_idx : fsSw.liveSliceIdx b' = fsScan.liveSliceIdx b' := by
        simp only [fsSw, epochTickStage2Swap, FastState.liveSliceIdx,
          Function.update_of_ne hbb.symm]
      have hne_lo : fsScan.liveSliceIdx b' ≠ fsScan.overmarsSliceIdx b :=
        sliceIdx_ne (hc.roles_valid b' hb').1 hor_b fun h => absurd h hbb.symm
      rw [hl_idx, show fsSw.slices (fsScan.liveSliceIdx b') =
        fsScan.slices (fsScan.liveSliceIdx b') from Function.update_of_ne hne_lo _ _]
      simp only [fsSw, epochTickStage2Swap, Function.update_of_ne hbb.symm, ← hs2]
      exact hc.live_valid b' hb'
  refine ⟨{ hc with
      rebCollision_zero := rfl
      roles_valid := fun b' hb' => by
        rcases eq_or_ne b b' with rfl | hbb
        · simpa only [fsSw, epochTickStage2Swap, Function.update_self] using
            ⟨hrr_b.1, hor_b, hrr_b.2.2⟩
        · simpa only [fsSw, epochTickStage2Swap, Function.update_of_ne hbb.symm] using
            hc.roles_valid b' hb'
      bktSalt_lt := fun b' hb' => by
        rcases eq_or_ne b b' with rfl | hbb
        · simpa only [fsSw, epochTickStage2Swap, Function.update_self] using hcs_lt
        · simpa only [fsSw, epochTickStage2Swap, Function.update_of_ne hbb.symm] using
            hc.bktSalt_lt b' hb'
      live_fp_inj := fun b' hb' _ hl₁ _ hl₂ hin₁ hin₂ hfeq =>
        let ⟨_, _, hrel⟩ := hlive b' hb'
        hrel.inj hl₁ hl₂ hin₁ hin₂ hfeq
      live_valid := hlive }, fun b' hb' => ?_⟩
  rcases eq_or_ne b b' with rfl | hbb
  · exact .inl ⟨by simp only [fsSw, epochTickStage2Swap, Function.update_self],
      by simpa only [fsSw, epochTickStage2Swap, Function.update_self] using hins_lt5⟩
  · have hne_om2 : fsScan.overmarsSliceIdx b' ≠ fsScan.overmarsSliceIdx b :=
      sliceIdx_ne (hc.roles_valid b' hb').2.1 hor_b fun h => absurd h hbb.symm
    have hu_ne : ∀ (f : ℕ → ℕ) v, Function.update f b v b' = f b' :=
      fun _ _ => Function.update_of_ne hbb.symm _ _
    exact (hom b' hb').of_eq_on
      (by rw [hfp_sw]; exact congrArg (fsScan.fpAt c U n_max θ · b') (hu_ne _ _))
      rfl rfl (hu_ne _ _) rfl rfl (hu_ne _ _) (hu_ne _ _) (hu_ne _ _) (hu_ne _ _)
      (Function.update_of_ne hne_om2 _ _)

/-- Stage-2 tick scans 16 coordinates under `rebCandSalt` and swaps collision-free slices. -/
theorem epochTickStage2_spec {c U V n_max : ℕ} {θ : SeedWhp c U n_max}
    {fs : FastState} {dict : State U}
    (hc : CoreFastInv c U V n_max θ fs dict)
    (hom : ∀ b < numBucketsWhp n_max, OvermarsBucketInv c U n_max θ fs b)
    (hs2 : fs.rebStage = 2)
    (hpre : ValidEpochStagePreTick c U n_max θ fs) :
    let fs1 := epochTickStage2 c U n_max θ fs
    CoreFastInv c U V n_max θ fs1 dict ∧
    (∀ b < numBucketsWhp n_max, OvermarsBucketInv c U n_max θ fs1 b) ∧
    ValidEpochStage c U n_max θ fs1 ∧
    fs1.epochClock = fs.epochClock := by
  have hL12 : 4096 ≤ (slabScale n_max) ^ 12 := Nat.pow_le_pow_left (two_le_slabScale n_max) 12
  simp only [ValidEpochStagePreTick, hs2, Nat.reduceEqDiff, ↓reduceIte] at hpre
  rcases hpre with ⟨hd1, hd2, hd3, hd4, hd5, hd6, hreb⟩
  have reset_step {s0 : FastState} (dIdx1 salt1 : ℕ) (sl0 : BTreeSlice)
      (hc0 : CoreFastInv c U V n_max θ s0 dict)
      (hom0 : ∀ b' < numBucketsWhp n_max, OvermarsBucketInv c U n_max θ s0 b')
      (hs2_0 : s0.rebStage = 2) (hclk0 : s0.epochClock = fs.epochClock)
      (hd1' : s0.dirtyCount ≤ 2 * sMaxWhp c n_max) (hd2' : dIdx1 < s0.dirtyCount)
      (hd3' : ∀ j < s0.dirtyCount, s0.dirtyBuckets j < numBucketsWhp n_max)
      (hd4' : ∀ j₁ < s0.dirtyCount, ∀ j₂ < s0.dirtyCount,
        s0.dirtyBuckets j₁ = s0.dirtyBuckets j₂ → j₁ = j₂)
      (hd5' : ∀ j < s0.dirtyCount,
        (j < dIdx1 → s0.rebDoneFlag (s0.dirtyBuckets j) = 1) ∧
        (dIdx1 ≤ j → s0.rebDoneFlag (s0.dirtyBuckets j) = 0))
      (hd6' : ∀ b' < numBucketsWhp n_max, ∀ loc < s0.bktCount b',
        s0.locState b' loc = 2 + s0.oldEp → ∃ j < s0.dirtyCount, s0.dirtyBuckets j = b') :
      let s1 : FastState :=
        { s0 with
          dirtyIdx := dIdx1
          slices := Function.update s0.slices (s0.rebSliceIdx (s0.dirtyBuckets dIdx1))
            (resetBTreeSlice sl0)
          rebScanCursor := 0, rebInsCount := 0, rebCandSalt := salt1, rebCollision := 0 }
      CoreFastInv c U V n_max θ s1 dict ∧
      (∀ b' < numBucketsWhp n_max, OvermarsBucketInv c U n_max θ s1 b') ∧
      ValidEpochStage c U n_max θ s1 ∧ s1.epochClock = fs.epochClock := by
    intro s1
    obtain ⟨_, hne_live, hne_om⟩ := rebSlice_disjoint hc0 (hd3' dIdx1 hd2')
    refine step_of_inLiveTree_eq hc0 hom0 hc0.epochClock_lt hc0.rebStage_le rfl rfl
      (fun b' hb' => Function.update_of_ne (hne_live b' hb') _ _)
      (fun b' hb' => Function.update_of_ne (hne_om b' hb') _ _)
      (fun _ _ _ _ => rfl) hc0.bufOld_valid ?_ hclk0
    dsimp only [ValidEpochStage, s1, FastState.rebSliceIdx, FastState.rebRole, FastState.oldEp]
    simp only [hs2_0, Nat.reduceEqDiff, ↓reduceIte, Function.update_self, Nat.min_zero]
    exact ⟨hd1', hd2', hd3', hd4', hd5', hd6', fun _ => ⟨Or.inl ⟨trivial, trivial⟩,
      fun _ hl => absurd hl (Nat.not_lt_zero _), fun _ => none, validWhpSlice_zero _ 0 _,
      SliceMapRel.empty_of_not _ _ 0 fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩
  unfold epochTickStage2 epochTickStage2PostScan; dsimp only
  rw [ite_eq_left hd2]
  set b := fs.dirtyBuckets fs.dirtyIdx
  have hb : b < numBucketsWhp n_max := hd3 _ hd2
  obtain ⟨_, hne_live_r, hne_om_r⟩ := rebSlice_disjoint hc hb
  set rIdx := fs.rebSliceIdx b
  by_cases hcs_lt : fs.rebCandSalt < sMaxWhp c n_max
  · rw [ite_eq_left hcs_lt]
    obtain ⟨hcur_r, _, rm0, hvr0, hrr0⟩ := hreb hcs_lt
    have hcnt_3L : fs.bktCount b ≤ 3 * (slabScale n_max) ^ 12 :=
      (hc.bktCount_le b hb).trans totalLocalCoordsWhp_le_three_mul
    have hins_ub : fs.rebInsCount + 16 ≤ 8 * (slabScale n_max) ^ 12 := by
      rcases hcur_r with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
    rcases rebScanSteps_spec hc.hth θ 16 fs hc.rebCollision_zero hcnt_3L hins_ub
      ⟨rm0, hvr0, hrr0⟩ with
      ⟨sl_c, _, _, hscan_c, _⟩ | ⟨sl', ins', rm', hscan_ok, hins_le', hv', hrr'⟩
    · rw [hscan_c]
      dsimp only [FastState.rebSliceIdx, FastState.rebRole, rIdx, b]
      rw [ite_eq_left (by decide)]
      simpa only [Function.update_idem, Function.update_self, FastState.rebSliceIdx,
        FastState.rebRole] using
        reset_step fs.dirtyIdx (fs.rebCandSalt + 1) sl_c hc hom hs2 rfl hd1 hd2 hd3 hd4 hd5 hd6
    · rw [hscan_ok]
      dsimp only
      rw [ite_eq_right (not_not.mpr hc.rebCollision_zero)]
      set fsScan : FastState :=
        { fs with
          slices := Function.update fs.slices rIdx sl'
          rebScanCursor := fs.rebScanCursor + 16
          rebInsCount := ins' }
      obtain ⟨hc_scan, hom_scan⟩ := core_and_om_of_inLiveTree_eq fsScan hc hom hc.epochClock_lt
        hc.rebStage_le hc.rebCollision_zero rfl
        (fun b' hb' => Function.update_of_ne (hne_live_r b' hb') _ _)
        (fun b' hb' => Function.update_of_ne (hne_om_r b' hb') _ _)
        (fun _ _ _ _ => rfl) hc.bufOld_valid
      have hv_scan : ValidWhpSlice n_max fsScan.rebInsCount
          (fsScan.slices (fsScan.rebSliceIdx b)) rm' := by
        change ValidWhpSlice n_max ins' (Function.update fs.slices rIdx sl' rIdx) rm'
        rwa [Function.update_self]
      have hfp_scan : fsScan.fpAt c U n_max θ fsScan.rebCandSalt b =
          fs.fpAt c U n_max θ fs.rebCandSalt b := fpAt_eq_of_fields rfl rfl _ _
      by_cases hdone_b : fs.bktCount b ≤ fs.rebScanCursor + 16
      · rw [ite_eq_left hdone_b]
        rw [Nat.min_eq_left hdone_b] at hrr'
        have hins'_lt5 : ins' < 5 * (slabScale n_max) ^ 12 := by
          rcases hcur_r with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
        set fsSw : FastState := epochTickStage2Swap b fsScan
        obtain ⟨hSw_core, hSw_om⟩ := epochTickStage2Swap_spec hc_scan hom_scan hb hs2 hcs_lt
          hins'_lt5 hv_scan (hfp_scan ▸ hrr')
        have hd5_Sw : ∀ j < fsSw.dirtyCount,
            (j < fs.dirtyIdx + 1 → fsSw.rebDoneFlag (fsSw.dirtyBuckets j) = 1) ∧
            (fs.dirtyIdx + 1 ≤ j → fsSw.rebDoneFlag (fsSw.dirtyBuckets j) = 0) := fun j hj => by
          dsimp only [fsSw, epochTickStage2Swap]
          rcases eq_or_ne j fs.dirtyIdx with rfl | hjd
          · exact ⟨fun _ => Function.update_self .., fun hge => by omega⟩
          · rw [Function.update_of_ne fun heq => hjd (hd4 j hj fs.dirtyIdx hd2 heq)]
            exact ⟨fun hlt => (hd5 j hj).1 (by omega), fun hge => (hd5 j hj).2 (by omega)⟩
        dsimp only [epochTickStage2AfterSwap]
        by_cases hall_done : fsSw.dirtyCount ≤ fs.dirtyIdx + 1
        · rw [ite_eq_left hall_done]
          have hbo := hc.bufOld_valid
          simp only [hs2, Nat.reduceLeDiff, ↓reduceIte] at hbo
          refine step_of_inLiveTree_eq hSw_core hSw_om hc.epochClock_lt
            (Nat.le_add_left 3 2) rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
            (fun b' hb' loc hloc => by
              change inLiveTree 3 fs.oldEp (fsSw.rebDoneFlag b') (fs.locState b' loc) =
                inLiveTree fsSw.rebStage fs.oldEp (fsSw.rebDoneFlag b') (fs.locState b' loc)
              rw [show fsSw.rebStage = 2 from hs2]
              by_cases hst : fs.locState b' loc = 2 + fs.oldEp
              · obtain ⟨j, hj, hdb_j⟩ := hd6 b' hb' loc hloc hst
                have hdf1 : fsSw.rebDoneFlag b' = 1 :=
                  hdb_j ▸ (hd5_Sw j hj).1 (by change fs.dirtyCount ≤ _ at hall_done; omega)
                simp only [inLiveTree, hst, hdf1, beq_self_eq_true, Bool.and_true, Bool.true_or,
                  Bool.or_true]
              · simp only [inLiveTree, beq_false_of_ne hst, Bool.false_and])
            (by simp only [FastState.oldEp, le_refl, ↓reduceIte]; exact hbo) ?_ rfl
          simp only [ValidEpochStage, Nat.reduceEqDiff, ↓reduceIte]
          exact ⟨Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
        · rw [ite_eq_right hall_done]
          exact reset_step (fs.dirtyIdx + 1) 0
            (fsSw.slices (fsSw.rebSliceIdx (fsSw.dirtyBuckets (fs.dirtyIdx + 1))))
            hSw_core hSw_om hs2 rfl hd1 (Nat.lt_of_not_le hall_done) hd3 hd4 hd5_Sw hd6
      · rw [ite_eq_right hdone_b]
        refine ⟨hc_scan, hom_scan, ?_, rfl⟩
        simp only [ValidEpochStage, hs2, Nat.reduceEqDiff, ↓reduceIte]
        exact ⟨hd1, hd2, hd3, hd4, hd5, hd6, fun _ =>
          ⟨Or.inr ⟨by omega, Nat.lt_of_not_le hdone_b,
            by rcases hcur_r with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega⟩,
           hfp_scan ▸ (fun _ h₁ _ h₂ => hrr'.inj h₁ h₂), rm', hv_scan, hfp_scan ▸ hrr'⟩⟩
  · rw [ite_eq_right hcs_lt]
    refine ⟨hc, hom, ?_, rfl⟩
    simp only [ValidEpochStage, hs2, Nat.reduceEqDiff, ↓reduceIte]
    exact ⟨hd1, hd2, hd3, hd4, hd5, hd6, fun h => absurd h hcs_lt⟩


end Cslib.DataStructure.Dictionary.SuccinctWhp

end
