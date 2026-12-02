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
# Fast-Mode Deletion With Swap-Last Relocation (`fastDelete_afterDel_reloc_spec`)

This module proves `fastDelete_afterDel_reloc_spec`: when `fastFindLoc` locates key `u` at an
interior coordinate `loc_del < fs.bktCount b - 1`, `fastDeleteRemove` followed by
`fastDeleteMoveLast` and `fastDeleteShrink` relocates the terminal item `loc_last` into `loc_del`
across physical arrays, epoch buffers, the live B+-tree, the Overmars shadow B+-tree, and any
in-progress Stage-2 bucket rebuild, preserving `CoreFastInv`, `OvermarsBucketInv` on other buckets,
`PreOvermarsBucketInv` on bucket `b`, and `ValidEpochStagePreTick`.

## Main results

* `Cslib.DataStructure.Dictionary.SuccinctWhp.fastDelete_afterDel_reloc_spec`: invariant
  preservation for fast-mode deletion with last-element relocation.
-/

public section

namespace Cslib.DataStructure.Dictionary.SuccinctWhp

open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctWhp.ModelStepAux

/-- Coordinate in `fs` whose item occupies `(b', l)` after relocating `(b, loc_last)` into
`(b, loc_del)`. -/
private abbrev relocOrig (b loc_del loc_last b' l : ℕ) : ℕ :=
  if b' = b ∧ l = loc_del then loc_last else l

private theorem fastDeleteLiveSlice_ne {n_max b tag fp idx : ℕ} {fs : FastState}
    (h : idx ≠ fs.liveSliceIdx b) :
    fastDeleteLiveSlice n_max b tag fp fs idx = fs.slices idx := by
  dsimp only [fastDeleteLiveSlice]; split_ifs <;> [exact Function.update_of_ne h _ _; rfl]

private theorem fastDeleteOvermarsSlice_ne {n_max b loc tag fp idx : ℕ} {fs : FastState}
    {slices : ℕ → BTreeSlice} (h : idx ≠ fs.overmarsSliceIdx b) :
    fastDeleteOvermarsSlice n_max b loc tag fp fs slices idx = slices idx := by
  dsimp only [fastDeleteOvermarsSlice]; split_ifs <;> [exact Function.update_of_ne h _ _; rfl]

private theorem fastDeleteRebuildSlice_ne {n_max b loc tag fp idx : ℕ} {fs : FastState}
    {rebActive : Bool} {slices : ℕ → BTreeSlice} (h : idx ≠ fs.rebSliceIdx b) :
    fastDeleteRebuildSlice n_max b loc tag fp fs rebActive slices idx = slices idx := by
  dsimp only [fastDeleteRebuildSlice]; split_ifs <;> [exact Function.update_of_ne h _ _; rfl]

private theorem fastDeleteMoveLiveSlice_ne {n_max b loc_del loc_last fp idx : ℕ} {fs : FastState}
    (h : idx ≠ fs.liveSliceIdx b) :
    fastDeleteMoveLiveSlice n_max b loc_del loc_last fp fs idx = fs.slices idx := by
  dsimp only [fastDeleteMoveLiveSlice]; split_ifs <;> [exact Function.update_of_ne h _ _; rfl]

private theorem fastDeleteMoveSlices_ne {n_max b loc_del loc_last fp idx : ℕ} {fs : FastState}
    (h : idx ≠ fs.overmarsSliceIdx b) :
    (fastDeleteMoveSlices n_max b loc_del loc_last fp fs).1 idx =
      fastDeleteMoveLiveSlice n_max b loc_del loc_last fp fs idx := by
  dsimp only [fastDeleteMoveSlices]; split_ifs <;> first | rfl | exact Function.update_of_ne h _ _

private theorem fastDeleteMoveRebuild_ne {n_max b loc_del loc_last tag fp idx : ℕ} {fs : FastState}
    {rebActive : Bool} {slices : ℕ → BTreeSlice} (h : idx ≠ fs.rebSliceIdx b) :
    (fastDeleteMoveRebuild n_max b loc_del loc_last tag fp fs rebActive slices).slices idx =
      slices idx := by
  dsimp only [fastDeleteMoveRebuild]
  split_ifs <;> (try split) <;> first | rfl | exact Function.update_of_ne h _ _

/-- Coordinate and array transport for `fastDeleteShrink ∘ fastDeleteMoveLast ∘ fastDeleteRemove`:
every active coordinate `(b', l)` in `fsA` holds the item from
`(b', relocOrig b loc_del loc_last b' l)` in `fs`, and `relocOrig` is injective on active
coordinates and avoids `(b, loc_del)`. -/
private theorem fastDeleteReloc_coord_eq {c U V n_max b loc_del loc_last : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {dict : State U} {u : Fin U} {rebActiveB : Bool}
    (hv : ValidFastState c U V n_max θ fs dict) (hb : b < numBucketsWhp n_max)
    (hcnt : fs.bktCount b = loc_last + 1) (hlt_ll : loc_del < loc_last) :
    let fsA := fastDeleteShrink n_max b loc_last
      (fastDeleteMoveLast c U n_max θ b loc_del loc_last rebActiveB
        (fastDeleteRemove c U n_max θ fs u b loc_del))
    (∀ b' < numBucketsWhp n_max, ∀ l < fsA.bktCount b',
      let o := relocOrig b loc_del loc_last b' l
      o < fs.bktCount b' ∧
      fsA.locState b' l = fs.locState b' o ∧
      (∀ salt, fsA.fpAt c U n_max θ salt b' l = fs.fpAt c U n_max θ salt b' o) ∧
      fsA.rKeyAt c U n_max θ b' l = fs.rKeyAt c U n_max θ b' o ∧
      fsA.keyValAt c U n_max θ.1 b' l = fs.keyValAt c U n_max θ.1 b' o ∧
      fsA.quotArr (fs.physSlot n_max b' l) = fs.quotArr (fs.physSlot n_max b' o) ∧
      fsA.valArr (fs.physSlot n_max b' l) = fs.valArr (fs.physSlot n_max b' o) ∧
      (b' ≠ b → o = l) ∧
      (b' = b → o ≠ loc_del)) ∧
    (∀ {b' l₁ l₂}, l₁ < fsA.bktCount b' → l₂ < fsA.bktCount b' →
      relocOrig b loc_del loc_last b' l₁ = relocOrig b loc_del loc_last b' l₂ → l₁ = l₂) := by
  intro fsA
  obtain ⟨_, hphys_inj⟩ := hv.physSlot_lt_and_inj
  refine ⟨fun b' hb' l hl => ?_, fun {b' l₁ l₂} h₁ h₂ heq => ?_⟩
  · have hlt_orig : l < fs.bktCount b' := lt_of_lt_update_le (by omega) hl
    have hqv : fsA.quotArr (fs.physSlot n_max b' l) =
          fs.quotArr (fs.physSlot n_max b' (relocOrig b loc_del loc_last b' l)) ∧
        fsA.valArr (fs.physSlot n_max b' l) =
          fs.valArr (fs.physSlot n_max b' (relocOrig b loc_del loc_last b' l)) := by
      by_cases hbd : b' = b ∧ l = loc_del
      · rw [hbd.1, hbd.2]; simp only [relocOrig, and_self, ↓reduceIte]
        exact ⟨Function.update_self _ _ _, Function.update_self _ _ _⟩
      · simp only [relocOrig, hbd, ↓reduceIte]
        have hp_ne : fs.physSlot n_max b' l ≠ fs.physSlot n_max b loc_del := fun heq =>
          hbd (hphys_inj b' hb' l hlt_orig b hb loc_del (by omega) heq)
        exact ⟨Function.update_of_ne hp_ne _ _, Function.update_of_ne hp_ne _ _⟩
    have hls : fsA.locState b' l = fs.locState b' (relocOrig b loc_del loc_last b' l) := by
      rcases eq_or_ne b' b with rfl | hbb
      · have hl' : l < loc_last := by
          simpa only [fsA, fastDeleteShrink, Function.update_self] using hl
        dsimp only [fsA, fastDeleteShrink, fastDeleteMoveLast, fastDeleteRemove]
        rw [Function.update_self, Function.update_of_ne (Nat.ne_of_lt hl'), Function.update_self]
        by_cases hld : l = loc_del <;> [subst hld; skip] <;> simp [relocOrig, *]
      · simp [relocOrig, hbb, fsA, fastDeleteShrink, fastDeleteMoveLast, fastDeleteRemove]
    have hkv : fsA.keyValAt c U n_max θ.1 b' l =
        fs.keyValAt c U n_max θ.1 b' (relocOrig b loc_del loc_last b' l) :=
      congrArg (feistelReconstruct _ _ b') hqv.1
    refine ⟨?_, hls, fun salt => by dsimp only [FastState.fpAt]; rw [hkv],
      by dsimp only [FastState.rKeyAt]; rw [hkv], hkv, hqv.1, hqv.2,
      fun hne => ite_eq_right fun h => hne h.1, ?_⟩
    · by_cases hbd : b' = b ∧ l = loc_del
      · rw [hbd.1, hbd.2]; simp only [relocOrig, and_self, ↓reduceIte]; omega
      · simp only [relocOrig, hbd, ↓reduceIte]; exact hlt_orig
    · rintro rfl; simp only [relocOrig, true_and]; split_ifs <;> omega
  · rcases eq_or_ne b' b with rfl | hbb
    · rw [show fsA.bktCount b' = loc_last from Function.update_self _ _ _] at h₁ h₂
      simp only [relocOrig, true_and] at heq; split_ifs at heq <;> omega
    · simpa only [relocOrig, hbb, false_and, ↓reduceIte] using heq

/-- Overmars shadow-slice preservation across `fastDeleteMoveSlices` on bucket `b` when
`overmarsActive b = 1` and `overmarsCursor b ≤ loc_last`. -/
private theorem fastDeleteMoveSlices_overmars_spec {c n_max b loc_del loc_last : ℕ}
    {fs1 : FastState} {f f' : ℕ → ℕ} {P' : ℕ → Prop}
    {sl0 : BTreeSlice} {omM : ℕ → Option ℕ}
    (hth : whpThreshold c ≤ n_max)
    (hcnt_3L : loc_last + 1 ≤ 3 * (slabScale n_max) ^ 12)
    (hloc_val : loc_del < 2 ^ valLaneBitsWhp n_max)
    (hfp_lt : ∀ loc, f loc < 2 ^ fpBitsWhp n_max)
    (ha1 : fs1.overmarsActive b = 1) (hcur_lt : fs1.overmarsCursor b < loc_last + 1)
    (hins : 16 * fs1.overmarsInsCount b + 16 ≤ 17 * fs1.overmarsCursor b)
    (hno_coll :
      inLiveTree fs1.rebStage fs1.oldEp (fs1.rebDoneFlag b) (fs1.locState b loc_last) = true →
      ∀ l < fs1.overmarsCursor b, l ≠ loc_del →
        inLiveTree fs1.rebStage fs1.oldEp (fs1.rebDoneFlag b) (fs1.locState b l) = true →
        f l ≠ f loc_last)
    (hv_om : ValidWhpSlice n_max (fs1.overmarsInsCount b) sl0 omM)
    (hr_om : SliceMapRel f
      (fun loc => inLiveTree fs1.rebStage fs1.oldEp (fs1.rebDoneFlag b)
        (fs1.locState b loc) = true) (fs1.overmarsCursor b) omM)
    (hf_pres : ∀ l < fs1.overmarsCursor b, l ≠ loc_del → f' l = f l)
    (hf_del : f' loc_del = f loc_last)
    (hP_pres : ∀ l < fs1.overmarsCursor b, l ≠ loc_del →
      (P' l ↔ inLiveTree fs1.rebStage fs1.oldEp (fs1.rebDoneFlag b) (fs1.locState b l) = true))
    (hP_del : P' loc_del ↔
      inLiveTree fs1.rebStage fs1.oldEp (fs1.rebDoneFlag b) (fs1.locState b loc_last) = true)
    (hsl_eq : fastDeleteMoveLiveSlice n_max b loc_del loc_last (f loc_last) fs1
        (fs1.overmarsSliceIdx b) =
      if loc_del < fs1.overmarsCursor b ∧
          inLiveTree fs1.rebStage fs1.oldEp (fs1.rebDoneFlag b) (fs1.locState b loc_del) = true then
        btreeDelete (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max) sl0 (f loc_del)
      else sl0) :
    let omPair := fastDeleteMoveSlices n_max b loc_del loc_last (f loc_last) fs1
    16 * omPair.2 b ≤ 17 * fs1.overmarsCursor b ∧
    ∃ omMap, ValidWhpSlice n_max (omPair.2 b) (omPair.1 (fs1.overmarsSliceIdx b)) omMap ∧
      SliceMapRel f' P' (fs1.overmarsCursor b) omMap := by
  intro omPair
  have hoi_ub : fs1.overmarsInsCount b ≤ 8 * (slabScale n_max) ^ 12 := by omega
  have hnll : ¬(loc_last < fs1.overmarsCursor b) := by omega
  by_cases hld_cur : loc_del < fs1.overmarsCursor b
  · simp only [hld_cur, true_and] at hsl_eq
    have hv1 := hsl_eq.symm ▸ validWhpSlice_delete_if hv_om hth hoi_ub (hfp_lt loc_del)
      (P := inLiveTree fs1.rebStage fs1.oldEp (fs1.rebDoneFlag b) (fs1.locState b loc_del) = true)
    have hr2 := sliceMapRel_relocate_prefix hr_om hld_cur hno_coll hf_pres hf_del hP_pres hP_del
    dsimp only [omPair, fastDeleteMoveSlices] at hr2 ⊢
    by_cases hin_l :
        inLiveTree fs1.rebStage fs1.oldEp (fs1.rebDoneFlag b) (fs1.locState b loc_last) = true
    · rw [ite_eq_left ⟨ha1, hin_l⟩, ite_eq_right hnll, ite_eq_left hld_cur]
      dsimp only; rw [Function.update_self, Function.update_self]; rw [ite_eq_left hin_l] at hr2
      exact ⟨by omega, _, (hv1.insert_spec hth hoi_ub (hfp_lt loc_last) hloc_val).2, hr2⟩
    · rw [ite_eq_right (fun ⟨_, h⟩ => hin_l h)]; dsimp only; rw [ite_eq_right hin_l] at hr2
      exact ⟨by omega, _, hv1, hr2⟩
  · have hom_eq : omPair =
        (fastDeleteMoveLiveSlice n_max b loc_del loc_last (f loc_last) fs1,
         fs1.overmarsInsCount) := by
      dsimp only [omPair, fastDeleteMoveSlices]
      rw [ite_eq_right hnll, ite_eq_right hld_cur, ite_self]
    rw [hom_eq]; dsimp only; rw [hsl_eq, ite_eq_right (fun ⟨h, _⟩ => hld_cur h)]
    exact ⟨by omega, omM, hv_om, hr_om.congr
      (fun l hl => hf_pres l hl fun h => hld_cur (h ▸ hl))
      (fun l hl => hP_pres l hl fun h => hld_cur (h ▸ hl))⟩

/-- Stage-2 candidate-rebuild preservation across `fastDeleteMoveRebuild` when `rebActiveB = true`
and `rebScanCursor ≤ loc_last`: handles untouched prefix (`¬ loc_del < cur`), non-rebuilt last item,
collision-triggered candidate reset (`btreeLookup = some _`), and collision-free insertion. -/
private theorem fastDeleteMoveRebuild_spec {c n_max b loc_del loc_last : ℕ}
    {fs : FastState} {f f' : ℕ → ℕ → ℕ} {P' : ℕ → Prop}
    {sl0 : BTreeSlice} {slices : ℕ → BTreeSlice} {rm0 : ℕ → Option ℕ}
    (hth : whpThreshold c ≤ n_max)
    (hcnt_3L : loc_last + 1 ≤ 3 * (slabScale n_max) ^ 12)
    (hloc_val : loc_del < 2 ^ valLaneBitsWhp n_max)
    (hfp_lt : ∀ loc, f fs.rebCandSalt loc < 2 ^ fpBitsWhp n_max)
    (hcur_r : (fs.rebScanCursor = 0 ∧ fs.rebInsCount = 0) ∨
      (16 ≤ fs.rebScanCursor ∧ fs.rebScanCursor < loc_last + 1 ∧
       16 * fs.rebInsCount + 16 ≤ 17 * fs.rebScanCursor))
    (hvr0 : ValidWhpSlice n_max fs.rebInsCount sl0 rm0)
    (hrr0 : SliceMapRel (f fs.rebCandSalt)
      (fun loc => fs.locState b loc = 1 ∨ fs.locState b loc = 2 + fs.oldEp)
      (min (loc_last + 1) fs.rebScanCursor) rm0)
    (hf_pres : ∀ l < fs.rebScanCursor, l ≠ loc_del → f' fs.rebCandSalt l = f fs.rebCandSalt l)
    (hf_del : f' fs.rebCandSalt loc_del = f fs.rebCandSalt loc_last)
    (hP_pres : ∀ l < fs.rebScanCursor, l ≠ loc_del →
      (P' l ↔ fs.locState b l = 1 ∨ fs.locState b l = 2 + fs.oldEp))
    (hP_del : P' loc_del ↔ fs.locState b loc_last = 1 ∨ fs.locState b loc_last = 2 + fs.oldEp)
    (hsl_eq : slices (fs.rebSliceIdx b) =
      if loc_del < fs.rebScanCursor ∧
          (fs.locState b loc_del = 1 ∨ fs.locState b loc_del = 2 + fs.oldEp) then
        btreeDelete (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
          sl0 (f fs.rebCandSalt loc_del)
      else sl0) :
    let r := fastDeleteMoveRebuild n_max b loc_del loc_last (fs.locState b loc_last)
      (f fs.rebCandSalt loc_last) fs true slices
    ((r.cursor = 0 ∧ r.insertions = 0) ∨
     (16 ≤ r.cursor ∧ r.cursor ≤ loc_last ∧ 16 * r.insertions ≤ 17 * r.cursor)) ∧
    ∃ rebMap, ValidWhpSlice n_max r.insertions (r.slices (fs.rebSliceIdx b)) rebMap ∧
      SliceMapRel (f' r.salt) P' (min loc_last r.cursor) rebMap := by
  intro r
  have hcur_le : fs.rebScanCursor ≤ loc_last := by omega
  have hnll : ¬(loc_last < fs.rebScanCursor) := by omega
  have hri_ub : fs.rebInsCount ≤ 8 * (slabScale n_max) ^ 12 := by omega
  rw [Nat.min_eq_right (by omega : fs.rebScanCursor ≤ loc_last + 1)] at hrr0
  by_cases hld_r : loc_del < fs.rebScanCursor
  · simp only [hld_r, true_and] at hsl_eq
    have hv_r1 : ValidWhpSlice n_max fs.rebInsCount (slices (fs.rebSliceIdx b))
        (if fs.locState b loc_del = 1 ∨ fs.locState b loc_del = 2 + fs.oldEp then
          Function.update rm0 (f fs.rebCandSalt loc_del) none else rm0) :=
      hsl_eq.symm ▸ validWhpSlice_delete_if hvr0 hth hri_ub (hfp_lt loc_del)
        (P := fs.locState b loc_del = 1 ∨ fs.locState b loc_del = 2 + fs.oldEp)
    by_cases hpl_r : fs.locState b loc_last = 1 ∨ fs.locState b loc_last = 2 + fs.oldEp
    · have hlk_eq := hv_r1.lookup_eq hth hri_ub (hfp_lt loc_last)
      dsimp only [r, fastDeleteMoveRebuild]
      rw [Bool.true_and, decide_eq_true hpl_r, ite_eq_left rfl, ite_eq_right hnll,
        ite_eq_left hld_r]
      cases hlk : btreeLookup (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
          (slices (fs.rebSliceIdx b)) (f fs.rebCandSalt loc_last) with
      | some _ =>
        dsimp only; rw [Nat.min_zero, Function.update_self]
        exact ⟨Or.inl ⟨rfl, rfl⟩, fun _ => none, validWhpSlice_zero _ 0 _,
          SliceMapRel.empty_of_not _ _ 0 fun _ h => absurd h (Nat.not_lt_zero _)⟩
      | none =>
        dsimp only; rw [Nat.min_eq_right hcur_le, Function.update_self]
        have hno_coll := sliceMapRel_delete_eq_none_ne hrr0 hld_r (hlk_eq.symm.trans hlk)
        have hrel := sliceMapRel_relocate_prefix hrr0 hld_r (fun _ => hno_coll)
          hf_pres hf_del hP_pres hP_del
        dsimp only at hrel; rw [ite_eq_left hpl_r] at hrel
        exact ⟨Or.inr ⟨by omega, hcur_le, by omega⟩, _,
          (hv_r1.insert_spec hth hri_ub (hfp_lt loc_last) hloc_val).2, hrel⟩
    · dsimp only [r, fastDeleteMoveRebuild]
      rw [Bool.true_and, decide_eq_false hpl_r, ite_eq_right (by decide)]
      dsimp only; rw [Nat.min_eq_right hcur_le]
      have hrel := sliceMapRel_relocate_prefix hrr0 hld_r (fun h => absurd h hpl_r)
        hf_pres hf_del hP_pres hP_del
      dsimp only at hrel; rw [ite_eq_right hpl_r] at hrel
      exact ⟨Or.inr ⟨by omega, hcur_le, by omega⟩, _, hv_r1, hrel⟩
  · have hr_eq : r = ⟨slices, fs.rebCandSalt, fs.rebScanCursor, fs.rebInsCount⟩ := by
      dsimp only [r, fastDeleteMoveRebuild]
      by_cases h : (true && decide (fs.locState b loc_last = 1 ∨
          fs.locState b loc_last = 2 + fs.oldEp)) = true
      · rw [ite_eq_left h, ite_eq_right hnll, ite_eq_right hld_r]
      · rw [ite_eq_right h]
    rw [hr_eq]; dsimp only
    rw [Nat.min_eq_right hcur_le, hsl_eq, ite_eq_right (fun ⟨h, _⟩ => hld_r h)]
    exact ⟨by omega, rm0, hvr0, hrr0.congr
      (fun l hl => hf_pres l hl fun h => hld_r (h ▸ hl))
      (fun l hl => hP_pres l hl fun h => hld_r (h ▸ hl))⟩

/-- Intermediate `fsAfterDel` invariant when `fastFindLoc` finds `loc_del < loc_last`. -/
theorem fastDelete_afterDel_reloc_spec {c U V n_max : ℕ} {θ : SeedWhp c U n_max}
    {fs : FastState} {dict : State U} (hv : ValidFastState c U V n_max θ fs dict)
    (u : Fin U) {loc_del : ℕ}
    (hld_lt : loc_del < fs.bktCount (feistelBucket (bWhp n_max) (bktHash c U n_max θ.1) u.val))
    (hq_del : fs.quotArr
      (fs.physSlot n_max (feistelBucket (bWhp n_max) (bktHash c U n_max θ.1) u.val) loc_del) =
      keyQuotient (bWhp n_max) u.val)
    (hlt_ll : loc_del <
      fs.bktCount (feistelBucket (bWhp n_max) (bktHash c U n_max θ.1) u.val) - 1) :
    let b := feistelBucket (bWhp n_max) (bktHash c U n_max θ.1) u.val
    let loc_last := fs.bktCount b - 1
    let rebActiveB : Bool :=
      decide (fs.rebStage = 2 ∧ fs.dirtyIdx < fs.dirtyCount ∧
        fs.dirtyBuckets fs.dirtyIdx = b ∧ fs.rebCandSalt < sMaxWhp c n_max ∧
        fs.rebCollision = 0)
    let fs1 := fastDeleteRemove c U n_max θ fs u b loc_del
    let fs2 := fastDeleteMoveLast c U n_max θ b loc_del loc_last rebActiveB fs1
    let fsA := fastDeleteShrink n_max b loc_last fs2
    CoreFastInv c U V n_max θ fsA (Function.update dict u none) ∧
    (∀ b' < numBucketsWhp n_max, b' ≠ b → OvermarsBucketInv c U n_max θ fsA b') ∧
    PreOvermarsBucketInv c U n_max θ fsA b ∧
    ValidEpochStagePreTick c U n_max θ fsA := by
  intro b loc_last rebActiveB fs1 fs2 fsA
  have hb : b < numBucketsWhp n_max := feistelBucket_lt _ _ _
  have hld_lt_b : loc_del < fs.bktCount b := hld_lt
  have hlt_ll_b : loc_del < loc_last := hlt_ll
  have hcnt : fs.bktCount b = loc_last + 1 := by dsimp only [loc_last] at hlt_ll_b ⊢; omega
  have hcnt_3L : fs.bktCount b ≤ 3 * (slabScale n_max) ^ 12 :=
    (hv.bktCount_le b hb).trans totalLocalCoordsWhp_le_three_mul
  have hloc_val : loc_del < 2 ^ valLaneBitsWhp n_max := by rw [two_pow_valLaneBitsWhp]; omega
  obtain ⟨hrk_del, hfp_del⟩ := keyHashes_of_quotient_match (θ := θ) hq_del
  obtain ⟨horig, horig_inj⟩ := fastDeleteReloc_coord_eq (u := u) (rebActiveB := rebActiveB)
    hv hb hcnt hlt_ll_b
  have hcntA_b : fsA.bktCount b = loc_last := Function.update_self _ _ _
  have hcntA_other {b' : ℕ} (hbb : b' ≠ b) : fsA.bktCount b' = fs.bktCount b' :=
    Function.update_of_ne hbb _ _
  have hne_orig {b' l} (hb' : b' < numBucketsWhp n_max) (hl : l < fsA.bktCount b')
      (hne : ¬(b' = b ∧ l = loc_del)) :
      fsA.locState b' l = fs.locState b' l ∧
      (∀ salt, fsA.fpAt c U n_max θ salt b' l = fs.fpAt c U n_max θ salt b' l) := by
    obtain ⟨_, hs, hf, _⟩ := horig b' hb' l hl
    rw [show relocOrig b loc_del loc_last b' l = l from ite_eq_right hne] at hs hf
    exact ⟨hs, hf⟩
  have hdel_orig : fsA.locState b loc_del = fs.locState b loc_last ∧
      (∀ salt, fsA.fpAt c U n_max θ salt b loc_del = fs.fpAt c U n_max θ salt b loc_last) := by
    obtain ⟨_, hs, hf, _⟩ := horig b hb loc_del (hcntA_b.symm ▸ hlt_ll_b)
    rw [show relocOrig b loc_del loc_last b loc_del = loc_last from ite_eq_left ⟨rfl, rfl⟩] at hs hf
    exact ⟨hs, hf⟩
  -- Slice non-interference across `fastDeleteRemove` and `fastDeleteMoveLast`
  obtain ⟨hlr_b, hor_b, hro_ne⟩ := hv.roles_valid b hb
  have hrr_b := rebRole_props hlr_b hor_b hro_ne
  set lIdx := fs.liveSliceIdx b
  set omIdx := fs.overmarsSliceIdx b
  set rIdx := fs.rebSliceIdx b
  have hl_ne_om : lIdx ≠ omIdx := sliceIdx_ne hlr_b hor_b fun _ => hro_ne
  have hl_ne_r : lIdx ≠ rIdx := sliceIdx_ne hlr_b hrr_b.1 fun _ => hrr_b.2.1.symm
  have hom_ne_r : omIdx ≠ rIdx := sliceIdx_ne hor_b hrr_b.1 fun _ => hrr_b.2.2.symm
  have hfp1_live : fs1.fpAt c U n_max θ (fs1.bktSalt b) b loc_last =
      fs.fpAt c U n_max θ (fs.bktSalt b) b loc_last :=
    congrFun (fpAt_eq_of_fields (fs₁ := fs1) (fs₂ := fs) rfl rfl (fs.bktSalt b) b) loc_last
  have hfp1_cand : fs1.fpAt c U n_max θ fs1.rebCandSalt b loc_last =
      fs.fpAt c U n_max θ fs.rebCandSalt b loc_last :=
    congrFun (fpAt_eq_of_fields (fs₁ := fs1) (fs₂ := fs) rfl rfl fs.rebCandSalt b) loc_last
  have hfs1_l : fs1.slices lIdx =
      if inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fs.locState b loc_del) = true then
        btreeDelete (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
          (fs.slices lIdx) (fs.fpAt c U n_max θ (fs.bktSalt b) b loc_del)
      else fs.slices lIdx := by
    change fastDeleteRebuildSlice _ _ _ _ _ _ _ (fastDeleteOvermarsSlice _ _ _ _ _ _
      (fastDeleteLiveSlice _ _ _ _ _)) lIdx = _
    rw [fastDeleteRebuildSlice_ne hl_ne_r, fastDeleteOvermarsSlice_ne hl_ne_om, hfp_del]
    dsimp only [fastDeleteLiveSlice]; split_ifs <;> [exact Function.update_self _ _ _; rfl]
  have hsl_other : ∀ b' < numBucketsWhp n_max, b' ≠ b → ∀ r < 3,
      fsA.slices (3 * b' + r) = fs.slices (3 * b' + r) := fun b' _ hbb r hr => by
    have h1 := sliceIdx_ne hr hlr_b fun h => absurd h hbb
    have h2 := sliceIdx_ne hr hor_b fun h => absurd h hbb
    have h3 := sliceIdx_ne hr hrr_b.1 fun h => absurd h hbb
    change (fastDeleteMoveRebuild _ _ _ _ _ _ _ _ _).slices _ = _
    rw [fastDeleteMoveRebuild_ne (fs := fs1) h3, fastDeleteMoveSlices_ne (fs := fs1) h2,
      fastDeleteMoveLiveSlice_ne (fs := fs1) h1]
    change fastDeleteRebuildSlice _ _ _ _ _ _ _ (fastDeleteOvermarsSlice _ _ _ _ _ _
      (fastDeleteLiveSlice _ _ _ _ _)) _ = _
    rw [fastDeleteRebuildSlice_ne h3, fastDeleteOvermarsSlice_ne h2, fastDeleteLiveSlice_ne h1]
  refine fastDelete_afterDel_of_slices (fs' := fsA) (relocOrig b loc_del loc_last) hv rfl
      hcnt (hcnt ▸ hld_lt_b) hq_del rfl rfl rfl rfl rfl rfl rfl
      (by dsimp only [fsA, fastDeleteShrink, fs2, fs1]; split_ifs <;> rfl)
      (by dsimp only [fsA, fastDeleteShrink, fs2, fs1]; split_ifs <;> rfl)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (fun p => by
        change Function.update fs.quotArr (fs.physSlot n_max b loc_del)
            (fs.quotArr (fs.physSlot n_max b loc_last)) p < 2 ^ quotBitsWhp U n_max ∧
          Function.update fs.valArr (fs.physSlot n_max b loc_del)
            (fs.valArr (fs.physSlot n_max b loc_last)) p < max V 1
        by_cases hp : p = fs.physSlot n_max b loc_del
        · subst hp; rw [Function.update_self, Function.update_self]; exact hv.qv_global _
        · rw [Function.update_of_ne hp, Function.update_of_ne hp]; exact hv.qv_global p)
      (fun b' loc hna => by
        rcases eq_or_ne b' b with rfl | hbb
        · dsimp only [fsA, fastDeleteShrink, fs2, fastDeleteMoveLast, fs1, fastDeleteRemove]
          rw [Function.update_self]
          by_cases hll : loc = loc_last
          · rw [hll, Function.update_self]
          · have hne_d : loc ≠ loc_del := fun hd => hna ⟨hb, hcntA_b.symm ▸ hd ▸ hlt_ll_b⟩
            rw [Function.update_of_ne hll, Function.update_self, Function.update_of_ne hne_d]
            exact hv.locState_inactive b loc fun ⟨_, hlt⟩ => hna ⟨hb, hcntA_b.symm ▸ by omega⟩
        · rw [hcntA_other hbb] at hna
          dsimp only [fsA, fastDeleteShrink, fs2, fastDeleteMoveLast, fs1, fastDeleteRemove]
          rw [Function.update_of_ne hbb, Function.update_of_ne hbb]
          exact hv.locState_inactive b' loc hna)
      horig horig_inj
      (fun loc hloc hne => by
        by_cases hll : loc = loc_last
        · exact ⟨loc_del, hlt_ll_b, hll ▸ ite_eq_left ⟨rfl, rfl⟩⟩
        · exact ⟨loc, by omega, ite_eq_right fun ⟨_, h⟩ => hne h⟩)
      (fun heq => absurd heq (Nat.ne_of_lt hlt_ll_b))
      (fun _ => ⟨fun _ _ _ _ hne => ite_eq_right hne, ite_eq_left ⟨rfl, rfl⟩⟩)
      hsl_other
      (fun b' _ hbb => by
        change (fastDeleteMoveSlices _ _ _ _ _ _).2 b' = _
        dsimp only [fastDeleteMoveSlices]
        split_ifs <;> first | rfl | exact Function.update_of_ne hbb _ _)
      ?_ (fun {ep} hep => by
        have hrk1 : fs1.rKeyAt c U n_max θ b loc_last = fs.rKeyAt c U n_max θ b loc_last :=
          congrFun (congrFun (rKeyAt_eq_of_fields (fs₁ := fs1) (fs₂ := fs) rfl rfl) b) loc_last
        dsimp only; rw [ite_eq_left hlt_ll_b]
        change fs2.buf ep = _
        rw [show fs2.buf ep = _ from buf_ins_at_ep fs1.buf hep,
          show fs1.buf ep = _ from buf_del_at_ep fs.buf hep, hrk1]
        rfl) ?_ ?_
  · obtain ⟨lm0, hvl0, hrl0⟩ := hv.live_valid b hb
    rw [hcnt] at hrl0
    have hlic := hv.liveInsCount_le hb
    obtain ⟨hm1_some, hr2⟩ := sliceMapRel_relocate_full hrl0 hlt_ll_b
      (f' := fsA.fpAt c U n_max θ (fs.bktSalt b) b)
      (P' := fun loc => inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fsA.locState b loc) =
        true)
      (fun loc hlt hne => (hne_orig hb (hcntA_b.symm ▸ hlt) fun ⟨_, h⟩ => hne h).2 _)
      (hdel_orig.2 _)
      (fun loc hlt hne => by rw [(hne_orig hb (hcntA_b.symm ▸ hlt) fun ⟨_, h⟩ => hne h).1])
      (by rw [hdel_orig.1])
    have hv1 := hfs1_l.symm ▸ validWhpSlice_delete_if hvl0 hv.hth hlic
      (fpAt_lt θ fs (fs.bktSalt b) b loc_del)
      (P := inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fs.locState b loc_del) = true)
    rw [hcntA_b]
    refine ⟨_, ?_, hr2⟩
    change ValidWhpSlice n_max (fs.liveInsCount b)
      ((fastDeleteMoveRebuild _ _ _ _ _ _ _ _ _).slices lIdx) _
    rw [fastDeleteMoveRebuild_ne (fs := fs1) hl_ne_r, fastDeleteMoveSlices_ne (fs := fs1) hl_ne_om]
    dsimp only [fastDeleteMoveLiveSlice]
    rw [hfp1_live]
    change ValidWhpSlice n_max (fs.liveInsCount b)
      ((if inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fs.locState b loc_last) = true then
        Function.update fs1.slices lIdx (btreeUpdate _ _ _ (fs1.slices lIdx) _ loc_del)
      else fs1.slices) lIdx) _
    by_cases hin :
        inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fs.locState b loc_last) = true
    · rw [ite_eq_left hin, ite_eq_left hin, Function.update_self]
      have hupd := hv1.update_spec hv.hth hlic (fpAt_lt θ fs (fs.bktSalt b) b loc_last) hloc_val
      rwa [ite_eq_left (hm1_some hin)] at hupd
    · rw [ite_eq_right hin, ite_eq_right hin]; exact hv1
  · intro ha1 _ hcur_lt _ hins ⟨omM, hv_om, hr_om⟩
    have hcur_le : fs.overmarsCursor b ≤ loc_last := by omega
    obtain ⟨hins', omM', hv_om', hr_om'⟩ := fastDeleteMoveSlices_overmars_spec (fs1 := fs1)
      (f := fs.fpAt c U n_max θ (fs.bktSalt b) b) (f' := fsA.fpAt c U n_max θ (fs.bktSalt b) b)
      (P' := fun loc => inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fsA.locState b loc) =
        true)
      hv.hth (hcnt ▸ hcnt_3L) hloc_val (fpAt_lt θ fs _ b) ha1 (hcnt ▸ hcur_lt) hins
      (fun hpl l hl _ hpl_l heq => Nat.ne_of_lt (hl.trans_le hcur_le)
        (hv.live_fp_inj b hb l (hl.trans hcur_lt) loc_last (by omega) hpl_l hpl heq))
      hv_om hr_om
      (fun l hl hne => (hne_orig hb (hcntA_b.symm ▸ hl.trans_le hcur_le) fun ⟨_, h⟩ => hne h).2 _)
      (hdel_orig.2 _)
      (fun l hl hne => by
        rw [(hne_orig hb (hcntA_b.symm ▸ hl.trans_le hcur_le) fun ⟨_, h⟩ => hne h).1]
        exact Iff.rfl)
      (by rw [hdel_orig.1]; exact Iff.rfl)
      (by
        change fastDeleteMoveLiveSlice _ _ _ _ _ fs1 omIdx = _
        rw [fastDeleteMoveLiveSlice_ne (fs := fs1) hl_ne_om.symm]
        change fastDeleteRebuildSlice _ _ _ _ _ _ _ (fastDeleteOvermarsSlice _ _ _ _ _ _
          (fastDeleteLiveSlice _ _ _ _ _)) omIdx = _
        rw [fastDeleteRebuildSlice_ne hom_ne_r, hfp_del]
        dsimp only [fastDeleteOvermarsSlice]
        by_cases hc : loc_del < fs1.overmarsCursor b ∧
            inLiveTree fs1.rebStage fs1.oldEp (fs1.rebDoneFlag b) (fs1.locState b loc_del) = true
        · have hc0 : loc_del < fs.overmarsCursor b ∧
              inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fs.locState b loc_del) = true :=
            hc
          rw [ite_eq_left ⟨ha1, hc0⟩, ite_eq_left hc, Function.update_self,
            fastDeleteLiveSlice_ne hl_ne_om.symm]
        · have hc0 : ¬(loc_del < fs.overmarsCursor b ∧
              inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fs.locState b loc_del) = true) :=
            hc
          rw [ite_eq_right fun h => hc0 h.2, ite_eq_right hc,
            fastDeleteLiveSlice_ne hl_ne_om.symm])
    change 16 * ((fastDeleteMoveSlices _ _ _ _ _ _).2 b) ≤ 17 * fs.overmarsCursor b ∧
      ∃ omMap, ValidWhpSlice n_max ((fastDeleteMoveSlices _ _ _ _ _ _).2 b)
        ((fastDeleteMoveRebuild _ _ _ _ _ _ _ _ _).slices omIdx) omMap ∧ _
    rw [fastDeleteMoveRebuild_ne (fs := fs1) hom_ne_r, hfp1_live]
    exact ⟨hins', omM', hv_om', hr_om'⟩
  · intro hs2 hd2 hd3 hreb hcs_new
    set bc := fs.dirtyBuckets fs.dirtyIdx
    have hbc : bc < numBucketsWhp n_max := hd3 fs.dirtyIdx hd2
    rcases eq_or_ne bc b with hbb | hbb
    · have hcs0 : fs.rebCandSalt < sMaxWhp c n_max := by
        by_contra hge
        have hrbf : rebActiveB = false := decide_eq_false fun h => hge h.2.2.2.1
        have hcs_eq : fsA.rebCandSalt = fs.rebCandSalt := by
          dsimp only [fsA, fastDeleteShrink, fs2, fastDeleteMoveLast, fastDeleteMoveRebuild]
          rw [hrbf]; rfl
        exact hge (hcs_eq ▸ hcs_new)
      have hrbt : rebActiveB = true :=
        decide_eq_true ⟨hs2, hd2, hbb, hcs0, hv.rebCollision_zero⟩
      obtain ⟨hcur_r, rm0, hvr0, hrr0⟩ := hreb hcs0
      rw [hbb] at hcur_r hvr0 hrr0
      have hcur_le : fs.rebScanCursor ≤ loc_last := by omega
      obtain ⟨hcur', rm', hvr', hrr'⟩ := fastDeleteMoveRebuild_spec (fs := fs)
        (f := fun s => fs.fpAt c U n_max θ s b) (f' := fun s => fsA.fpAt c U n_max θ s b)
        (P' := fun loc => fsA.locState b loc = 1 ∨ fsA.locState b loc = 2 + fs.oldEp)
        (slices := (fastDeleteMoveSlices n_max b loc_del loc_last
          (fs1.fpAt c U n_max θ (fs1.bktSalt b) b loc_last) fs1).1)
        hv.hth (hcnt ▸ hcnt_3L) hloc_val (fpAt_lt θ fs _ b) (hcnt ▸ hcur_r) hvr0 (hcnt ▸ hrr0)
        (fun l hl hne =>
          (hne_orig hb (hcntA_b.symm ▸ hl.trans_le hcur_le) fun ⟨_, h⟩ => hne h).2 _)
        (hdel_orig.2 _)
        (fun l hl hne => by
          rw [(hne_orig hb (hcntA_b.symm ▸ hl.trans_le hcur_le) fun ⟨_, h⟩ => hne h).1])
        (by rw [hdel_orig.1])
        (by
          rw [fastDeleteMoveSlices_ne (fs := fs1) hom_ne_r.symm,
            fastDeleteMoveLiveSlice_ne (fs := fs1) hl_ne_r.symm]
          change fastDeleteRebuildSlice _ _ _ _ _ _ rebActiveB (fastDeleteOvermarsSlice _ _ _ _ _ _
            (fastDeleteLiveSlice _ _ _ _ _)) rIdx = _
          rw [hfp_del]
          dsimp only [fastDeleteRebuildSlice]
          simp only [hrbt, Bool.true_and, decide_eq_true_eq]
          split_ifs <;> [rw [Function.update_self]; skip] <;>
            rw [fastDeleteOvermarsSlice_ne hom_ne_r.symm, fastDeleteLiveSlice_ne hl_ne_r.symm])
      dsimp only
      rw [hbb, hcntA_b]
      change _ ∧ ∃ rebMap,
        ValidWhpSlice n_max fsA.rebInsCount (fsA.slices (fs.rebSliceIdx b)) rebMap ∧ _
      dsimp only [fsA, fastDeleteShrink, fs2, fastDeleteMoveLast]
      rw [hrbt, hfp1_cand]
      exact ⟨hcur', rm', hvr', hrr'⟩
    · have hrbf : rebActiveB = false := decide_eq_false fun h => hbb h.2.2.1
      have hreb_inact : fsA.rebCandSalt = fs.rebCandSalt ∧ fsA.rebScanCursor = fs.rebScanCursor ∧
          fsA.rebInsCount = fs.rebInsCount := by
        dsimp only [fsA, fastDeleteShrink, fs2, fastDeleteMoveLast, fastDeleteMoveRebuild]
        rw [hrbf]; exact ⟨rfl, rfl, rfl⟩
      obtain ⟨hsalt, hcur, hins⟩ := hreb_inact
      have hsl_bc : fsA.slices (fsA.rebSliceIdx bc) = fs.slices (fs.rebSliceIdx bc) :=
        hsl_other bc hbc hbb (fs.rebRole bc)
          (rebRole_props (hv.roles_valid bc hbc).1 (hv.roles_valid bc hbc).2.1
            (hv.roles_valid bc hbc).2.2).1
      rw [hsalt] at hcs_new
      obtain ⟨hcur_r, rm0, hvr0, hrr0⟩ := hreb hcs_new
      dsimp only
      rw [hcntA_other hbb, hsalt, hcur, hins, hsl_bc]
      exact ⟨by omega, rm0, hvr0, hrr0.congr
        (fun l hl => (hne_orig hbc (hcntA_other hbb ▸ hl.trans_le (Nat.min_le_left _ _))
          fun ⟨h, _⟩ => hbb h).2 _)
        (fun l hl => by rw [(hne_orig hbc (hcntA_other hbb ▸ hl.trans_le (Nat.min_le_left _ _))
          fun ⟨h, _⟩ => hbb h).1])⟩

end Cslib.DataStructure.Dictionary.SuccinctWhp

end
