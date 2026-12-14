/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochAccessProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochTierProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop

/-!
# Large-Epoch SWAR B+-Tree Operations (`LargeEpochBTreeOpsProg`)

Intermediate Word-RAM realization building block toward `#5356`
([BenderFarachColtonKuszmaulKuszmaul2024], Sections 4–6) stacked atop `LargeEpochAccessProg`.
Wraps the `pBase`-addressed `BTreeEpochLayout` slice operations (`fastBTreeResetProg`,
`fastBTreeLookupProg`, `fastBTreeDeleteProg`, `fastBTreeUpdateProg`, and `fastBTreeInsertProg`)
with named `word_enc_structure` inputs, `Memory.FramedTriple` specs preserving `FastLayoutReady`,
and parameter-free `RealizesBounded .exact` certificates (`¬ReadsWidth`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastBTreeSliceArgs`,
  `FastBTreeKeyArgs`, `FastBTreeKVArgs`: word-encoded argument records for `pBase`-addressed
  SWAR B+-tree slice operations.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBTreeResetProg`,
  `FastBTreeResetPre`: bucket-slice reset (`(b, role)`) via `pBase` (`S = r.hdrOwnedSet B`).
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBTreeLookupProg`,
  `FastBTreeQueryPre`: read-only fingerprint lookup via `pBase` (`S = ∅`).
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBTreeDeleteProg`:
  lazy fingerprint deletion via `pBase` (`S = r.nodeOwnedSet B`).
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBTreeUpdateProg`,
  `FastBTreeKVPre`: in-place fingerprint value overwrite via `pBase` (`S = r.nodeOwnedSet B`).
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBTreeInsertProg`:
  proactive-split fingerprint insertion via `pBase` (`S = r.ownedSet B`).

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBTreeResetProg_framedTriple`,
  `realizesBounded_fastBTreeReset`: exact `Memory.FramedTriple` (`S = r.hdrOwnedSet B`) and
  `RealizesBounded .exact` certificate for `fastBTreeResetProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBTreeLookupProg_framedTriple`,
  `realizesBounded_fastBTreeLookup`: exact `Memory.FramedTriple` (`S = ∅`) and
  `RealizesBounded .exact` certificate for `fastBTreeLookupProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBTreeDeleteProg_framedTriple`,
  `realizesBounded_fastBTreeDelete`: exact `Memory.FramedTriple` (`S = r.nodeOwnedSet B`) and
  `RealizesBounded .exact` certificate for `fastBTreeDeleteProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBTreeUpdateProg_framedTriple`,
  `realizesBounded_fastBTreeUpdate`: exact `Memory.FramedTriple` (`S = r.nodeOwnedSet B`) and
  `RealizesBounded .exact` certificate for `fastBTreeUpdateProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBTreeInsertProg_framedTriple`,
  `realizesBounded_fastBTreeInsert`: exact `Memory.FramedTriple` (`S = r.ownedSet B`) and
  `RealizesBounded .exact` certificate for `fastBTreeInsertProg`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 4–6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

/-! ## Section 1: Argument Records and Shared Layout Helpers -/

/-- Argument record for `fastBTreeResetProg` (`pBase`, bucket `b`, slice `role`). -/
structure FastBTreeSliceArgs where
  /-- Base word address of the 64-word static epoch parameter block. -/
  pBase : ℕ
  /-- Bucket index `b < numBucketsWhp N`. -/
  b : ℕ
  /-- Rotating slice role `role < 3`. -/
  role : ℕ
  deriving DecidableEq

/-- Faithful 3-word register encoding of `FastBTreeSliceArgs`. -/
word_enc_structure encFastBTreeSliceArgs : FastBTreeSliceArgs where
  pBase : wordWords, b : wordWords, role : wordWords

instance : WordEncoding FastBTreeSliceArgs := ⟨3, encFastBTreeSliceArgs⟩

/-- Argument record for `fastBTreeLookupProg` and `fastBTreeDeleteProg`
(`pBase`, bucket `b`, slice `role`, fingerprint `fp`). -/
structure FastBTreeKeyArgs where
  /-- Base word address of the 64-word static epoch parameter block. -/
  pBase : ℕ
  /-- Bucket index `b < numBucketsWhp N`. -/
  b : ℕ
  /-- Rotating slice role `role < 3`. -/
  role : ℕ
  /-- Salted B+-tree fingerprint `fp < 2 ^ fpBitsWhp N`. -/
  fp : ℕ
  deriving DecidableEq

/-- Faithful 4-word register encoding of `FastBTreeKeyArgs`. -/
word_enc_structure encFastBTreeKeyArgs : FastBTreeKeyArgs where
  pBase : wordWords, b : wordWords, role : wordWords, fp : wordWords

instance : WordEncoding FastBTreeKeyArgs := ⟨4, encFastBTreeKeyArgs⟩

/-- Argument record for `fastBTreeUpdateProg` and `fastBTreeInsertProg`
(`pBase`, bucket `b`, slice `role`, fingerprint `fp`, payload `val`). -/
structure FastBTreeKVArgs where
  /-- Base word address of the 64-word static epoch parameter block. -/
  pBase : ℕ
  /-- Bucket index `b < numBucketsWhp N`. -/
  b : ℕ
  /-- Rotating slice role `role < 3`. -/
  role : ℕ
  /-- Salted B+-tree fingerprint `fp < 2 ^ fpBitsWhp N`. -/
  fp : ℕ
  /-- Value lane payload `val < 2 ^ valLaneBitsWhp N`. -/
  val : ℕ
  deriving DecidableEq

/-- Faithful 5-word register encoding of `FastBTreeKVArgs`. -/
word_enc_structure encFastBTreeKVArgs : FastBTreeKVArgs where
  pBase : wordWords, b : wordWords, role : wordWords, fp : wordWords, val : wordWords

instance : WordEncoding FastBTreeKVArgs := ⟨5, encFastBTreeKVArgs⟩

private theorem load_bt_client {fl : FastEpochLayout} {w b role : ℕ} {s : Memory.State}
    (hr : FastLayoutReady w fl s) (hb : b < numBucketsWhp fl.N) (hrole : role < 3) :
    (Memory.spec 0).clientResult s (loadBTreeSliceRefProg (fl.pBase, (b, role))) =
      fl.btL.toSliceRef b role ∧
    (Memory.spec 0).clientState s (loadBTreeSliceRefProg (fl.pBase, (b, role))) = s := by
  obtain ⟨_, _, hr_eq, hs_eq, _, _, hl_res, hl_st⟩ :=
    (loadBTreeSliceRefProg_framedTriple hr hb hrole).exists_eq
  exact ⟨hr_eq.trans hl_res, hs_eq.trans hl_st⟩

private theorem bt_owns {fl : FastEpochLayout} {w fr b role a : ℕ} (hv : fl.Valid w fr)
    (ha : a ∈ (fl.btL.toSliceRef b role).ownedSet fl.btL.toPoolBounds) :
    fl.OwnsFastAddr a := by
  have hbt := hv.bt_valid
  have hdisj0 := hbt.hdisj0
  have hdisj1 := hbt.hdisj1
  have hdisj2 := hbt.hdisj2
  have hend : offBTreeVals fl.c fl.w fl.N +
      packedWords (totalBTreeNodesWhp fl.N) (valsWordBitsWhp fl.N) fl.w ≤
      offPageDir fl.c fl.w fl.N := by wram_omega
  have hbm : offBktMeta fl.c fl.w fl.N ≤ offBktMeta fl.c fl.w fl.N := le_rfl
  dsimp only [BTreeSliceRef.ownedSet, BTreeSliceRef.hdrOwnedSet, BTreeSliceRef.nodeOwnedSet,
    BTreeSliceRef.seg, BTreeEpochLayout.toSliceRef, BTreeEpochLayout.toPoolBounds,
    BTreeEpochLayout.totalNodes, totalBTreeNodesWhp, FastEpochLayout.btL,
    epochBTreeLayout] at ha hdisj0 hdisj1 hdisj2 hend
  rcases ha with h | ((h | h) | h) <;> rw [Set.mem_Ico] at h
  · exact Or.inr (Or.inr (Or.inl ⟨h.1, by omega⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))

private theorem fast_bt_call_ready {α : Type} {w c₂ b role : ℕ} {fl : FastEpochLayout}
    {S : Set ℕ} {s₀ : Memory.State} (hr : FastLayoutReady w fl s₀)
    (hb : b < numBucketsWhp fl.N) (hrole : role < 3)
    (k : BTreeSliceRef → Memory.Prog α)
    {P₁ P₂ P₃ P₄ : α → Memory.State → Prop}
    (hk : Memory.FramedTriple w s₀ (k (fl.btL.toSliceRef b role)) c₂ S fun r t =>
      t.frontier = s₀.frontier ∧ P₁ r t ∧ P₂ r t ∧ P₃ r t ∧ P₄ r t ∧
      Memory.WellFormed w t)
    (hsub : S ⊆ (fl.btL.toSliceRef b role).ownedSet fl.btL.toPoolBounds) :
    Memory.FramedTriple w s₀ (do
      let r ← loadBTreeSliceRefProg (fl.pBase, (b, role))
      k r) (15 + c₂) S fun r t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
        P₁ r t ∧ P₂ r t ∧ P₃ r t ∧ P₄ r t := by
  have hl := loadBTreeSliceRefProg_framedTriple hr hb hrole
  have hstep : Memory.FramedTriple w s₀ (do
      let r ← loadBTreeSliceRefProg (fl.pBase, (b, role))
      k r) (15 + c₂) S fun r t =>
        t.frontier = s₀.frontier ∧ P₁ r t ∧ P₂ r t ∧ P₃ r t ∧ P₄ r t ∧
        Memory.WellFormed w t := by
    refine Memory.FramedTriple.bind_same (c₂ := c₂)
      ((hl.frame_mono (Set.empty_subset S)).mono le_rfl fun _ _ ⟨hr_eq, hs_eq⟩ => ?_)
    rw [hr_eq, hs_eq]
    exact hk
  exact Memory.Triple.mono hstep le_rfl fun _ t ⟨hmod, hwt, h1, h2, h3, h4, hwf'⟩ =>
    ⟨hmod, hwf', hwt,
      FastLayoutReady.of_modifies hr hwt (fun _ ha => bt_owns hr.1 (hsub ha)) hmod,
      h1, h2, h3, h4⟩

private theorem bt_query_setup {fl : FastEpochLayout} {w fr b role insCount : ℕ}
    {sl : BTreeSlice} {mapFn : ℕ → Option ℕ}
    (hv : fl.Valid w fr) (hb : b < numBucketsWhp fl.N) (hrole : role < 3)
    (hins : insCount ≤ 8 * slabScale fl.N ^ 12) (hv_sl : ValidWhpSlice fl.N insCount sl mapFn) :
    let r := fl.btL.toSliceRef b role
    r.Valid fl.btL.toPoolBounds w ∧
    sl.alloc + hMaxBTree + 2 ≤ fl.btL.toPoolBounds.nSlice ∧
    BTreeSliceValid r.fpBits r.wValLane r.tMin sl mapFn := by
  obtain ⟨halloc, hvalid⟩ := toBTreeSliceValid hv.thresh_le hins hv_sl
  have hrv := (hv.w_eq ▸ hv.bt_valid).toSliceRefValid hb hrole
  dsimp only [BTreeEpochLayout.toSliceRef, BTreeEpochLayout.toPoolBounds,
    FastEpochLayout.btL, epochBTreeLayout] at hrv ⊢
  exact ⟨hrv, by omega, hvalid⟩

/-! ## Section 2: `pBase`-Addressed B+-Tree Operations -/

/-- Reset B+-tree slice `(args.b, args.role)` to `zeroBTreeSlice` via `pBase` (`cost ≤ 23`,
`S = r.hdrOwnedSet fl.btL.toPoolBounds`, `¬ReadsWidth`). -/
def fastBTreeResetProg : FastBTreeSliceArgs → Memory.Prog Unit
  | args => do
    let r ← loadBTreeSliceRefProg (args.pBase, (args.b, args.role))
    resetBTreeSliceLayoutProg r

/-- Word-RAM safety precondition for `fastBTreeResetProg`. -/
@[expose] def FastBTreeResetPre (w : ℕ) (args : FastBTreeSliceArgs) (s : Memory.State) : Prop :=
  ∃ fl : FastEpochLayout,
    fl.pBase = args.pBase ∧ FastLayoutReady w fl s ∧
    args.b < numBucketsWhp fl.N ∧ args.role < 3

/-- `Memory.FramedTriple` for `fastBTreeResetProg` (`cost ≤ 23`,
`S = (fl.btL.toSliceRef args.b args.role).hdrOwnedSet fl.btL.toPoolBounds`), preserving
`Memory.WellFormed`, `frontier`, `FastLayoutReady`, all other slices, and non-`(args.b, args.role)`
bucket metadata slots. -/
theorem fastBTreeResetProg_framedTriple {fl : FastEpochLayout} {w : ℕ}
    {args : FastBTreeSliceArgs} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hr : FastLayoutReady w fl s₀) (hp : args.pBase = fl.pBase)
    (hb : args.b < numBucketsWhp fl.N) (hrole : args.role < 3) :
    let r := fl.btL.toSliceRef args.b args.role
    Memory.FramedTriple w s₀ (fastBTreeResetProg args) 23
      (r.hdrOwnedSet fl.btL.toPoolBounds) fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
        r.MemRep fl.btL.nSlice zeroBTreeSlice t.mem ∧
        ValidWhpSlice fl.N 0 zeroBTreeSlice (fun _ => none) ∧
        (∀ b' < numBucketsWhp fl.N, ∀ role' < 3, (b' ≠ args.b ∨ role' ≠ args.role) →
          ∀ sl₂, (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ s₀.mem →
            (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ t.mem) ∧
        (∀ slot < 16 * numBucketsWhp fl.N,
          slot ≠ 16 * args.b + 6 + 2 * args.role → slot ≠ 16 * args.b + 7 + 2 * args.role →
          readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w t.mem
            slot =
            readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w s₀.mem
              slot) := by
  have hv := hr.1
  have hbt := framedTriple_resetBTreeSlice (N := fl.N) (hv.w_eq ▸ hv.bt_valid) hwf
    (bt_inFrontier hv) hb hrole
  dsimp only [FastEpochLayout.btL, epochBTreeLayout] at hbt
  unfold fastBTreeResetProg
  dsimp only
  rw [hp]
  exact fast_bt_call_ready hr hb hrole resetBTreeSliceLayoutProg hbt Set.subset_union_left

/-- Parameter-free `RealizesBounded .exact` certificate for `fastBTreeResetProg`. -/
theorem realizesBounded_fastBTreeReset :
    RealizesBounded .exact fastBTreeResetProg (WordEncoding.encode (α := FastBTreeSliceArgs))
      (WordEncoding.encode (α := Unit)) FastBTreeResetPre (fun _ _ => 0) := by
  have hl := realizesBounded_loadBTreeSliceRef
  have hrst := realizesBounded_resetBTreeSliceLayout
  realize
  all_goals
    rcases d with ⟨pBase, b, role⟩
    obtain ⟨fl, rfl, hr, hb, hrole⟩ := h
    obtain ⟨hl_res, hl_st⟩ := load_bt_client hr hb hrole
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult, hl_res,
      hl_st] at *
    first | exact ⟨fl, rfl, hr⟩
          | exact ⟨fl.btL.toPoolBounds, (hr.1.w_eq ▸ hr.1.bt_valid).toSliceRefValid hb hrole⟩

/-- Read-only fingerprint lookup in B+-tree slice `(args.b, args.role)` via `pBase`
(`cost ≤ 277`, `S = ∅`, `¬ReadsWidth`). -/
def fastBTreeLookupProg : FastBTreeKeyArgs → Memory.Prog (ℕ × ℕ)
  | args => do
    let r ← loadBTreeSliceRefProg (args.pBase, (args.b, args.role))
    btreeLookupLayoutProg (r, args.fp)

/-- Word-RAM safety precondition for `fastBTreeLookupProg` and `fastBTreeDeleteProg`. -/
@[expose] def FastBTreeQueryPre (w : ℕ) (args : FastBTreeKeyArgs) (s : Memory.State) : Prop :=
  ∃ (fl : FastEpochLayout) (insCount : ℕ) (sl : BTreeSlice) (mapFn : ℕ → Option ℕ),
    fl.pBase = args.pBase ∧ FastLayoutReady w fl s ∧
    args.b < numBucketsWhp fl.N ∧ args.role < 3 ∧
    insCount ≤ 8 * slabScale fl.N ^ 12 ∧
    (fl.btL.toSliceRef args.b args.role).MemRep fl.btL.nSlice sl s.mem ∧
    ValidWhpSlice fl.N insCount sl mapFn ∧
    args.fp < 2 ^ fpBitsWhp fl.N

/-- Read-only `Memory.FramedTriple` for `fastBTreeLookupProg` (`cost ≤ 277`, `S = ∅`). -/
theorem fastBTreeLookupProg_framedTriple {fl : FastEpochLayout} {w insCount : ℕ}
    {sl : BTreeSlice} {mapFn : ℕ → Option ℕ} {args : FastBTreeKeyArgs} {s₀ : Memory.State}
    (hr : FastLayoutReady w fl s₀) (hp : args.pBase = fl.pBase)
    (hb : args.b < numBucketsWhp fl.N) (hrole : args.role < 3)
    (hins : insCount ≤ 8 * slabScale fl.N ^ 12)
    (hrep : (fl.btL.toSliceRef args.b args.role).MemRep fl.btL.nSlice sl s₀.mem)
    (hv_sl : ValidWhpSlice fl.N insCount sl mapFn) (hfp : args.fp < 2 ^ fpBitsWhp fl.N) :
    Memory.FramedTriple w s₀ (fastBTreeLookupProg args) 277 ∅ fun res t =>
      res = (match mapFn args.fp with | some v => (1, v) | none => (0, 0)) ∧ t = s₀ := by
  have hv := hr.1
  have hl := loadBTreeSliceRefProg_framedTriple hr hb hrole
  have hlu := framedTriple_btreeLookup (hv.w_eq ▸ hv.bt_valid) ⟨rfl, rfl, rfl, rfl⟩
    (bt_inFrontier hv) hb hrole hv.thresh_le hins hrep hv_sl hfp
  unfold fastBTreeLookupProg
  dsimp only
  rw [hp]
  framed_triple

/-- Parameter-free `RealizesBounded .exact` certificate for `fastBTreeLookupProg`. -/
theorem realizesBounded_fastBTreeLookup :
    RealizesBounded .exact fastBTreeLookupProg (WordEncoding.encode (α := FastBTreeKeyArgs))
      (WordEncoding.encode (α := ℕ × ℕ)) FastBTreeQueryPre (fun _ _ => 0) := by
  have hl := realizesBounded_loadBTreeSliceRef
  have hlu := realizesBounded_btreeLookupLayout
  realize
  all_goals
    rcases d with ⟨pBase, b, role, fp⟩
    obtain ⟨fl, insCount, sl, mapFn, rfl, hr, hb, hrole, hins, hrep, hv_sl, hfp⟩ := h
    obtain ⟨hl_res, hl_st⟩ := load_bt_client hr hb hrole
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult, hl_res,
      hl_st] at *
    first
    | exact ⟨fl, rfl, hr⟩
    | (obtain ⟨hrv, _, hvalid⟩ := bt_query_setup hr.1 hb hrole hins hv_sl
       exact ⟨fl.btL.toPoolBounds, sl, mapFn, hrv, hrep, hvalid, hfp⟩)

/-- Lazy fingerprint deletion in B+-tree slice `(args.b, args.role)` via `pBase`
(`cost ≤ 289`, `S = r.nodeOwnedSet fl.btL.toPoolBounds`, `¬ReadsWidth`). -/
def fastBTreeDeleteProg : FastBTreeKeyArgs → Memory.Prog Unit
  | args => do
    let r ← loadBTreeSliceRefProg (args.pBase, (args.b, args.role))
    btreeDeleteLayoutProg (r, args.fp)

/-- `Memory.FramedTriple` for `fastBTreeDeleteProg` (`cost ≤ 289`,
`S = (fl.btL.toSliceRef args.b args.role).nodeOwnedSet fl.btL.toPoolBounds`), preserving
`Memory.WellFormed`, `frontier`, `FastLayoutReady`, all other slices, and bucket scalars. -/
theorem fastBTreeDeleteProg_framedTriple {fl : FastEpochLayout} {w insCount : ℕ}
    {sl : BTreeSlice} {mapFn : ℕ → Option ℕ} {args : FastBTreeKeyArgs} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hr : FastLayoutReady w fl s₀) (hp : args.pBase = fl.pBase)
    (hb : args.b < numBucketsWhp fl.N) (hrole : args.role < 3)
    (hins : insCount ≤ 8 * slabScale fl.N ^ 12)
    (hrep : (fl.btL.toSliceRef args.b args.role).MemRep fl.btL.nSlice sl s₀.mem)
    (hv_sl : ValidWhpSlice fl.N insCount sl mapFn) (hfp : args.fp < 2 ^ fpBitsWhp fl.N) :
    let r := fl.btL.toSliceRef args.b args.role
    let sl' := btreeDelete (fpBitsWhp fl.N) (valLaneBitsWhp fl.N) (tMinWhp fl.N) sl args.fp
    Memory.FramedTriple w s₀ (fastBTreeDeleteProg args) 289
      (r.nodeOwnedSet fl.btL.toPoolBounds) fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
        r.MemRep fl.btL.nSlice sl' t.mem ∧
        ValidWhpSlice fl.N insCount sl' (Function.update mapFn args.fp none) ∧
        (∀ b' < numBucketsWhp fl.N, ∀ role' < 3, (b' ≠ args.b ∨ role' ≠ args.role) →
          ∀ sl₂, (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ s₀.mem →
            (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ t.mem) ∧
        (∀ slot < 16 * numBucketsWhp fl.N,
          readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w t.mem
            slot =
            readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w s₀.mem
              slot) := by
  have hv := hr.1
  have hbt := framedTriple_btreeDelete (hv.w_eq ▸ hv.bt_valid) ⟨rfl, rfl, rfl, rfl⟩ hwf
    (bt_inFrontier hv) hb hrole hv.thresh_le hins hrep hv_sl hfp
  dsimp only [FastEpochLayout.btL, epochBTreeLayout] at hbt
  unfold fastBTreeDeleteProg
  dsimp only
  rw [hp]
  exact fast_bt_call_ready hr hb hrole (fun r => btreeDeleteLayoutProg (r, args.fp)) hbt
    Set.subset_union_right

/-- Parameter-free `RealizesBounded .exact` certificate for `fastBTreeDeleteProg`. -/
theorem realizesBounded_fastBTreeDelete :
    RealizesBounded .exact fastBTreeDeleteProg (WordEncoding.encode (α := FastBTreeKeyArgs))
      (WordEncoding.encode (α := Unit)) FastBTreeQueryPre (fun _ _ => 0) := by
  have hl := realizesBounded_loadBTreeSliceRef
  have hdel := realizesBounded_btreeDeleteLayout
  realize
  all_goals
    rcases d with ⟨pBase, b, role, fp⟩
    obtain ⟨fl, insCount, sl, mapFn, rfl, hr, hb, hrole, hins, hrep, hv_sl, hfp⟩ := h
    obtain ⟨hl_res, hl_st⟩ := load_bt_client hr hb hrole
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult, hl_res,
      hl_st] at *
    first
    | exact ⟨fl, rfl, hr⟩
    | (obtain ⟨hrv, _, hvalid⟩ := bt_query_setup hr.1 hb hrole hins hv_sl
       exact ⟨fl.btL.toPoolBounds, sl, mapFn, hrv, hrep, hvalid, hfp⟩)

/-- In-place payload update in B+-tree slice `(args.b, args.role)` via `pBase` (`cost ≤ 289`,
`S = r.nodeOwnedSet fl.btL.toPoolBounds`, `¬ReadsWidth`). -/
def fastBTreeUpdateProg : FastBTreeKVArgs → Memory.Prog Unit
  | args => do
    let r ← loadBTreeSliceRefProg (args.pBase, (args.b, args.role))
    btreeUpdateLayoutProg ((r, args.fp), args.val)

/-- Shared Word-RAM safety precondition for `fastBTreeUpdateProg` and `fastBTreeInsertProg`. -/
@[expose] def FastBTreeKVPre (w : ℕ) (args : FastBTreeKVArgs) (s : Memory.State) : Prop :=
  ∃ (fl : FastEpochLayout) (insCount : ℕ) (sl : BTreeSlice) (mapFn : ℕ → Option ℕ),
    fl.pBase = args.pBase ∧ FastLayoutReady w fl s ∧
    args.b < numBucketsWhp fl.N ∧ args.role < 3 ∧
    insCount ≤ 8 * slabScale fl.N ^ 12 ∧
    (fl.btL.toSliceRef args.b args.role).MemRep fl.btL.nSlice sl s.mem ∧
    ValidWhpSlice fl.N insCount sl mapFn ∧
    args.fp < 2 ^ fpBitsWhp fl.N ∧
    args.val < 2 ^ valLaneBitsWhp fl.N

/-- `Memory.FramedTriple` for `fastBTreeUpdateProg` (`cost ≤ 289`,
`S = (fl.btL.toSliceRef args.b args.role).nodeOwnedSet fl.btL.toPoolBounds`), preserving
`Memory.WellFormed`, `frontier`, `FastLayoutReady`, all other slices, and bucket scalars. -/
theorem fastBTreeUpdateProg_framedTriple {fl : FastEpochLayout} {w insCount : ℕ}
    {sl : BTreeSlice} {mapFn : ℕ → Option ℕ} {args : FastBTreeKVArgs} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hr : FastLayoutReady w fl s₀) (hp : args.pBase = fl.pBase)
    (hb : args.b < numBucketsWhp fl.N) (hrole : args.role < 3)
    (hins : insCount ≤ 8 * slabScale fl.N ^ 12)
    (hrep : (fl.btL.toSliceRef args.b args.role).MemRep fl.btL.nSlice sl s₀.mem)
    (hv_sl : ValidWhpSlice fl.N insCount sl mapFn)
    (hfp : args.fp < 2 ^ fpBitsWhp fl.N) (hval : args.val < 2 ^ valLaneBitsWhp fl.N) :
    let r := fl.btL.toSliceRef args.b args.role
    let sl' :=
      btreeUpdate (fpBitsWhp fl.N) (valLaneBitsWhp fl.N) (tMinWhp fl.N) sl args.fp args.val
    Memory.FramedTriple w s₀ (fastBTreeUpdateProg args) 289
      (r.nodeOwnedSet fl.btL.toPoolBounds) fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
        r.MemRep fl.btL.nSlice sl' t.mem ∧
        ValidWhpSlice fl.N insCount sl'
          (if (mapFn args.fp).isSome then Function.update mapFn args.fp (some args.val)
            else mapFn) ∧
        (∀ b' < numBucketsWhp fl.N, ∀ role' < 3, (b' ≠ args.b ∨ role' ≠ args.role) →
          ∀ sl₂, (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ s₀.mem →
            (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ t.mem) ∧
        (∀ slot < 16 * numBucketsWhp fl.N,
          readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w t.mem
            slot =
            readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w s₀.mem
              slot) := by
  have hv := hr.1
  have hbt := framedTriple_btreeUpdate (hv.w_eq ▸ hv.bt_valid) ⟨rfl, rfl, rfl, rfl⟩ hwf
    (bt_inFrontier hv) hb hrole hv.thresh_le hins hrep hv_sl hfp hval
  dsimp only [FastEpochLayout.btL, epochBTreeLayout] at hbt
  unfold fastBTreeUpdateProg
  dsimp only
  rw [hp]
  exact fast_bt_call_ready hr hb hrole (fun r => btreeUpdateLayoutProg ((r, args.fp), args.val))
    hbt Set.subset_union_right

/-- Parameter-free `RealizesBounded .exact` certificate for `fastBTreeUpdateProg`. -/
theorem realizesBounded_fastBTreeUpdate :
    RealizesBounded .exact fastBTreeUpdateProg (WordEncoding.encode (α := FastBTreeKVArgs))
      (WordEncoding.encode (α := Unit)) FastBTreeKVPre (fun _ _ => 0) := by
  have hl := realizesBounded_loadBTreeSliceRef
  have hupd := realizesBounded_btreeUpdateLayout
  realize
  all_goals
    rcases d with ⟨pBase, b, role, fp, val⟩
    obtain ⟨fl, insCount, sl, mapFn, rfl, hr, hb, hrole, hins, hrep, hv_sl, hfp, hval⟩ := h
    obtain ⟨hl_res, hl_st⟩ := load_bt_client hr hb hrole
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult, hl_res,
      hl_st] at *
    first
    | exact ⟨fl, rfl, hr⟩
    | (obtain ⟨hrv, _, hvalid⟩ := bt_query_setup hr.1 hb hrole hins hv_sl
       exact ⟨fl.btL.toPoolBounds, sl, mapFn, hrv, hrep, hvalid, hfp, hval⟩)

/-- Proactive-split insertion in B+-tree slice `(args.b, args.role)` via `pBase` (`cost ≤ 2441`,
`S = r.ownedSet fl.btL.toPoolBounds`, `¬ReadsWidth`). -/
def fastBTreeInsertProg : FastBTreeKVArgs → Memory.Prog Unit
  | args => do
    let r ← loadBTreeSliceRefProg (args.pBase, (args.b, args.role))
    btreeInsertLayoutProg ((r, args.fp), args.val)

/-- `Memory.FramedTriple` for `fastBTreeInsertProg` (`cost ≤ 2441`,
`S = (fl.btL.toSliceRef args.b args.role).ownedSet fl.btL.toPoolBounds`), advancing `insCount`
to `insCount + 1` and preserving `Memory.WellFormed`, `frontier`, `FastLayoutReady`, all other
slices, and non-`(args.b, args.role)` bucket metadata slots. -/
theorem fastBTreeInsertProg_framedTriple {fl : FastEpochLayout} {w insCount : ℕ}
    {sl : BTreeSlice} {mapFn : ℕ → Option ℕ} {args : FastBTreeKVArgs} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hr : FastLayoutReady w fl s₀) (hp : args.pBase = fl.pBase)
    (hb : args.b < numBucketsWhp fl.N) (hrole : args.role < 3)
    (hins : insCount ≤ 8 * slabScale fl.N ^ 12)
    (hrep : (fl.btL.toSliceRef args.b args.role).MemRep fl.btL.nSlice sl s₀.mem)
    (hv_sl : ValidWhpSlice fl.N insCount sl mapFn)
    (hfp : args.fp < 2 ^ fpBitsWhp fl.N) (hval : args.val < 2 ^ valLaneBitsWhp fl.N) :
    let r := fl.btL.toSliceRef args.b args.role
    let sl' :=
      btreeInsert (fpBitsWhp fl.N) (valLaneBitsWhp fl.N) (tMinWhp fl.N) sl args.fp args.val
    Memory.FramedTriple w s₀ (fastBTreeInsertProg args) 2441
      (r.ownedSet fl.btL.toPoolBounds) fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
        r.MemRep fl.btL.nSlice sl' t.mem ∧
        ValidWhpSlice fl.N (insCount + 1) sl' (Function.update mapFn args.fp (some args.val)) ∧
        (∀ b' < numBucketsWhp fl.N, ∀ role' < 3, (b' ≠ args.b ∨ role' ≠ args.role) →
          ∀ sl₂, (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ s₀.mem →
            (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ t.mem) ∧
        (∀ slot < 16 * numBucketsWhp fl.N,
          slot ≠ 16 * args.b + 6 + 2 * args.role → slot ≠ 16 * args.b + 7 + 2 * args.role →
          readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w t.mem
            slot =
            readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w s₀.mem
              slot) := by
  have hv := hr.1
  have hbt := framedTriple_btreeInsert (hv.w_eq ▸ hv.bt_valid) ⟨rfl, rfl, rfl, rfl⟩ hwf
    (bt_inFrontier hv) hb hrole hv.thresh_le hins hrep hv_sl hfp hval
  dsimp only [FastEpochLayout.btL, epochBTreeLayout] at hbt
  unfold fastBTreeInsertProg
  dsimp only
  rw [hp]
  exact fast_bt_call_ready hr hb hrole (fun r => btreeInsertLayoutProg ((r, args.fp), args.val))
    hbt Set.Subset.rfl

/-- Parameter-free `RealizesBounded .exact` certificate for `fastBTreeInsertProg`. -/
theorem realizesBounded_fastBTreeInsert :
    RealizesBounded .exact fastBTreeInsertProg (WordEncoding.encode (α := FastBTreeKVArgs))
      (WordEncoding.encode (α := Unit)) FastBTreeKVPre (fun _ _ => 0) := by
  have hl := realizesBounded_loadBTreeSliceRef
  have hins_lb := realizesBounded_btreeInsertLayout
  realize
  all_goals
    rcases d with ⟨pBase, b, role, fp, val⟩
    obtain ⟨fl, insCount, sl, mapFn, rfl, hr, hb, hrole, hins, hrep, hv_sl, hfp, hval⟩ := h
    obtain ⟨hl_res, hl_st⟩ := load_bt_client hr hb hrole
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult, hl_res,
      hl_st] at *
    first
    | exact ⟨fl, rfl, hr⟩
    | (obtain ⟨hrv, halloc, hvalid⟩ := bt_query_setup hr.1 hb hrole hins hv_sl
       exact ⟨fl.btL.toPoolBounds, sl, mapFn, hrv, hrep, hvalid, halloc, hfp, hval⟩)

/-! ## Section 3: Unconditional Non-Vacuity & Execution Witnesses -/

private example :
    ∃ (w : ℕ) (fl : FastEpochLayout) (s₀ s₁ s₂ s₃ s₄ : Memory.State),
      FastBTreeResetPre w ⟨fl.pBase, 0, 0⟩ s₀ ∧
      s₁ = (Memory.spec 0).clientState s₀ (fastBTreeResetProg ⟨fl.pBase, 0, 0⟩) ∧
      s₂ = (Memory.spec 0).clientState s₁ (fastBTreeInsertProg ⟨fl.pBase, 0, 0, 0, 7⟩) ∧
      s₃ = (Memory.spec 0).clientState s₂ (fastBTreeUpdateProg ⟨fl.pBase, 0, 0, 0, 9⟩) ∧
      s₄ = (Memory.spec 0).clientState s₂ (fastBTreeDeleteProg ⟨fl.pBase, 0, 0, 0⟩) ∧
      (Memory.spec 0).clientResult s₂ (fastBTreeLookupProg ⟨fl.pBase, 0, 0, 0⟩) = (1, 7) ∧
      (Memory.spec 0).clientResult s₃ (fastBTreeLookupProg ⟨fl.pBase, 0, 0, 0⟩) = (1, 9) ∧
      (Memory.spec 0).clientResult s₄ (fastBTreeLookupProg ⟨fl.pBase, 0, 0, 0⟩) = (0, 0) := by
  obtain ⟨w, fl, s₀, -, -, -, hwf₀, hr₀, -, -⟩ := FastEpochLayout.exists_ready_wellFormed_witness
  have hb : 0 < numBucketsWhp fl.N := Nat.two_pow_pos _
  have hr0 : (0 : ℕ) < 3 := by decide
  have hfp : 0 < 2 ^ fpBitsWhp fl.N := Nat.two_pow_pos _
  have hval9 : 9 < 2 ^ valLaneBitsWhp fl.N := by
    have := Dynamic.one_le_logLogFactor fl.N
    unfold valLaneBitsWhp
    exact (by decide : 9 < 2 ^ 20).trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hval7 : 7 < 2 ^ valLaneBitsWhp fl.N := lt_trans (by decide) hval9
  have hins1 : 1 ≤ 8 * slabScale fl.N ^ 12 :=
    Nat.mul_pos (by decide) (pow_pos (lt_of_lt_of_le (by decide) (two_le_slabScale fl.N)) 12)
  obtain ⟨_, s₁, -, hs₁, -, -, hwf₁, -, hr₁, hrep₁, hvsl₁, -, -⟩ :=
    (fastBTreeResetProg_framedTriple (args := ⟨fl.pBase, 0, 0⟩) hwf₀ hr₀ rfl hb hr0).exists_eq
  obtain ⟨_, s₂, -, hs₂, -, -, hwf₂, -, hr₂, hrep₂, hvsl₂, -, -⟩ :=
    (fastBTreeInsertProg_framedTriple (args := ⟨fl.pBase, 0, 0, 0, 7⟩) hwf₁ hr₁ rfl hb hr0
      (Nat.zero_le _) hrep₁ hvsl₁ hfp hval7).exists_eq
  obtain ⟨sl₂, hrep₂, hvsl₂⟩ : ∃ sl₂ : BTreeSlice,
      (fl.btL.toSliceRef 0 0).MemRep fl.btL.nSlice sl₂ s₂.mem ∧
      ValidWhpSlice fl.N (0 + 1) sl₂ (Function.update (fun _ => none) 0 (some 7)) :=
    ⟨_, hrep₂, hvsl₂⟩
  obtain ⟨_, s₃, -, hs₃, -, -, -, -, hr₃, hrep₃, hvsl₃, -, -⟩ :=
    (fastBTreeUpdateProg_framedTriple (args := ⟨fl.pBase, 0, 0, 0, 9⟩) hwf₂ hr₂ rfl hb hr0
      hins1 hrep₂ hvsl₂ hfp hval9).exists_eq
  obtain ⟨_, s₄, -, hs₄, -, -, -, -, hr₄, hrep₄, hvsl₄, -, -⟩ :=
    (fastBTreeDeleteProg_framedTriple (args := ⟨fl.pBase, 0, 0, 0⟩) hwf₂ hr₂ rfl hb hr0
      hins1 hrep₂ hvsl₂ hfp).exists_eq
  obtain ⟨r₂, _, hrr₂, -, -, -, hr2_eq, -⟩ :=
    (fastBTreeLookupProg_framedTriple (args := ⟨fl.pBase, 0, 0, 0⟩) hr₂ rfl hb hr0
      hins1 hrep₂ hvsl₂ hfp).exists_eq
  obtain ⟨r₃, _, hrr₃, -, -, -, hr3_eq, -⟩ :=
    (fastBTreeLookupProg_framedTriple (args := ⟨fl.pBase, 0, 0, 0⟩) hr₃ rfl hb hr0
      hins1 hrep₃ hvsl₃ hfp).exists_eq
  obtain ⟨r₄, _, hrr₄, -, -, -, hr4_eq, -⟩ :=
    (fastBTreeLookupProg_framedTriple (args := ⟨fl.pBase, 0, 0, 0⟩) hr₄ rfl hb hr0
      hins1 hrep₄ hvsl₄ hfp).exists_eq
  simp only [Function.update_self] at hr2_eq
  simp only [Function.update_self, Option.isSome_some, ↓reduceIte] at hr3_eq
  simp only [Function.update_self] at hr4_eq
  exact ⟨w, fl, s₀, s₁, s₂, s₃, s₄, ⟨fl, rfl, hr₀, hb, hr0⟩, hs₁.symm, hs₂.symm, hs₃.symm,
    hs₄.symm, hrr₂.trans hr2_eq, hrr₃.trans hr3_eq, hrr₄.trans hr4_eq⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
