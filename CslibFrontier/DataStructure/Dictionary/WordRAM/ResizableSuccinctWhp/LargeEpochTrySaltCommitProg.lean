/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochShadowCommitProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochTrySaltBaseProg
import CslibFrontier.Tactic.WramOmega

/-!
# Large-Epoch Candidate Salt-Search Commit (`LargeEpochTrySaltCommitProg`)

Intermediate Word-RAM realization layer ([BenderFarachColtonKuszmaulKuszmaul2024], Sections 5–6)
toward `#5356` and `#3167`, built atop `LargeEpochShadowCommitProg` and `LargeEpochTrySaltBaseProg`.
Provides `commitTrySaltProg`, which promotes the winning candidate salt `trySalt` and rotated slice
`(tryRoleOf (curRole tryBkt), tryIns)` into bucket `tryBkt` while clearing try-salt metadata
(`tryAct := 0`, `tryPos := 0`, `tryIns := 0`; no-op when out of bounds), certified with a
`Memory.FramedTriple` specification (`cost ≤ 51`,
`S = fl.mp.bktMetaReg ∪ {fl.metaBase + 2, fl.metaBase + 6, fl.metaBase + 9}`), a parameter-free
`RealizesBounded .exact` certificate (`¬ReadsWidth`, `O(memoryCost + 1)` native Word-RAM
instructions), an unconditional `FastEpochInvGen` preservation theorem on all hash seeds, and a
closed non-vacuity witness.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.commitTrySaltProg`: non-exposed
  `@[irreducible]` candidate salt-search commit transition (`bktSalt := trySalt`,
  `curRole := tryRoleOf (curRole tryBkt)`, `curIns := tryIns`, clearing `tryAct`/`tryPos`/`tryIns`).

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.commitTrySaltProg_framedTriple`,
  `realizesBounded_commitTrySalt`, `commitTrySaltProg_inv`: `Memory.FramedTriple` (`cost ≤ 51`),
  `RealizesBounded .exact` (`¬ReadsWidth`), and unconditional `FastEpochInvGen` preservation on
  all hash seeds for `commitTrySaltProg`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 5–6][BenderFarachColtonKuszmaulKuszmaul2024]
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
open Cslib.DataStructure.HashFamily Cslib.DataStructure.HashFamily.WordRAM

/-! ## Section 1: Try-Meta Clearing & Bucket Salt-Lane Write Steps -/

private def clearTryMetaProg (pBase : ℕ) : Memory.Prog Unit := do
  fastWriteMetaProg ((pBase, 6), 0)
  fastWriteMetaProg ((pBase, 9), 0)
  fastWriteMetaProg ((pBase, 2), 0)

private theorem clearTryMetaProg_ft {fl : FastEpochLayout} {w : ℕ} {s₀ : Memory.State}
    (hr : FastLayoutReady w fl s₀) (hwf : Memory.WellFormed w s₀) :
    Memory.FramedTriple w s₀ (clearTryMetaProg fl.pBase) 6
      {fl.metaBase + 2, fl.metaBase + 6, fl.metaBase + 9} fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
        BktSlotsPres fl 16 s₀.mem t.mem ∧
        extractFastMeta fl t.mem =
          { extractFastMeta fl s₀.mem with tryAct := 0, tryPos := 0, tryIns := 0 } := by
  have hz : Fits w 0 := hr.1.fits_of_lt_2048 (by decide)
  have hs6 : ({fl.metaBase + 6} : Set ℕ) ⊆
      {fl.metaBase + 2, fl.metaBase + 6, fl.metaBase + 9} := by
    intro _ h
    rcases h with rfl
    exact Or.inr (Or.inl rfl)
  have hs9 : ({fl.metaBase + 9} : Set ℕ) ⊆
      {fl.metaBase + 2, fl.metaBase + 6, fl.metaBase + 9} := by
    intro _ h
    rcases h with rfl
    exact Or.inr (Or.inr rfl)
  have hs2 : ({fl.metaBase + 2} : Set ℕ) ⊆
      {fl.metaBase + 2, fl.metaBase + 6, fl.metaBase + 9} := by
    intro _ h
    rcases h with rfl
    exact Or.inl rfl
  unfold clearTryMetaProg
  refine Memory.FramedTriple.bind_same (c₂ := 4)
    (((writeMeta_scalar_step hr hwf (Or.inr (Or.inl rfl)) hz).frame_mono hs6).mono le_rfl
      fun _ s₁ ⟨hwf₁, hfr₁, hr₁, hsl₁, _, hfm₁⟩ => ?_)
  refine Memory.FramedTriple.bind_same (c₂ := 2)
    (((writeMeta_scalar_step hr₁ hwf₁ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hz).frame_mono
      hs9).mono le_rfl fun _ s₂ ⟨hwf₂, hfr₂, hr₂, hsl₂, _, hfm₂⟩ => ?_)
  exact ((writeMeta_scalar_step hr₂ hwf₂ (Or.inl rfl) hz).frame_mono hs2).mono le_rfl
    fun _ t ⟨hwf₃, hfr₃, hr₃, hsl₃, _, hfm₃⟩ => by
      simp only [setScalarMeta, ↓reduceIte, Nat.reduceEqDiff] at hfm₁ hfm₂ hfm₃
      exact ⟨hwf₃, hfr₃.trans (hfr₂.trans hfr₁), hr₃,
        fun slot hs hk => (hsl₃ slot hs hk).trans ((hsl₂ slot hs hk).trans (hsl₁ slot hs hk)),
        by rw [hfm₃, hfm₂, hfm₁]⟩

private theorem realizesBounded_clearTryMeta :
    RealizesBounded .exact clearTryMetaProg (WordEncoding.encode (α := ℕ))
      (WordEncoding.encode (α := Unit)) FastProgPre (fun _ _ => 0) := by
  have hw := realizesBounded_fastWriteMeta
  unfold clearTryMetaProg
  realize
  all_goals
    obtain ⟨fl, rfl, hr⟩ := h
    have hz : Fits w 0 := hr.1.fits_of_lt_2048 (by decide)
    obtain ⟨hwf₁, hr₁⟩ := fastWriteMeta_client_ok hr hmem (by decide : 2 ≤ 6 ∧ 6 < 10) hz
    obtain ⟨_, hr₂⟩ := fastWriteMeta_client_ok hr₁ hwf₁ (by decide : 2 ≤ 9 ∧ 9 < 10) hz
    first
    | exact ⟨fl, rfl, hr⟩
    | exact ⟨fl, rfl, hr₁⟩
    | exact ⟨fl, rfl, hr₂⟩
    | exact hr.1.fits_of_lt_2048 (by decide)

private theorem writeBktSaltLane_step {fl : FastEpochLayout} {w b val : ℕ}
    {s : Memory.State} (hr : FastLayoutReady w fl s) (hwf : Memory.WellFormed w s)
    (hb : b < numBucketsWhp fl.N) (hval : val ≤ fl.N) :
    Memory.FramedTriple w s (fastWriteBktLaneProg ⟨fl.pBase, b, 5, val⟩) 10
      fl.mp.bktMetaReg fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s.frontier ∧ FastLayoutReady w fl t ∧
        (∀ slot < 16 * numBucketsWhp fl.N, slot ≠ 16 * b + 5 →
          readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w t.mem
            slot =
            readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w s.mem
              slot) ∧
        extractFastMeta fl t.mem =
          { extractFastMeta fl s.mem with
            bktSalt := Function.update (extractFastMeta fl s.mem).bktSalt b val } := by
  have hw : 0 < fl.w := hr.1.w_eq ▸ hr.1.io_valid.hw
  have h32 : 32 ≤ offBktMeta fl.c fl.w fl.N := by wram_omega
  have hlt : val < 2 ^ globalPtrBits fl.N :=
    lt_of_le_of_lt hval (lt_of_lt_of_le (Nat.lt_succ_self fl.N)
      (Nat.le_pow_clog Nat.one_lt_two (fl.N + 1)))
  refine (fastWriteBktLaneProg_framedTriple hr hwf rfl hb (Or.inl rfl) hval).mono le_rfl
    fun _ t ⟨_, ht, hwt, hrt⟩ => ?_
  subst ht
  let m' := writePacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w
    s.mem (16 * b + 5) val
  have hsc (k : ℕ) (hk : k < 32) : m' (fl.metaBase + k) = s.mem (fl.metaBase + k) :=
    writePacked_outside hw s.mem (by omega : 16 * b + 5 < 16 * numBucketsWhp fl.N) val (by omega)
  have hslot {x0 l0'} (hne : 16 * x0 + l0' ≠ 16 * b + 5) := readPacked_writePacked_of_ne
    (base := fl.metaBase + offBktMeta fl.c fl.w fl.N) (k := globalPtrBits fl.N) hw s.mem hne val
  have hbs : (fun x => if x < numBucketsWhp fl.N then
        readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w m'
          (16 * x + 5) else 0) =
      Function.update (extractFastMeta fl s.mem).bktSalt b val := by
    ext x
    unfold extractFastMeta
    by_cases hx : x < numBucketsWhp fl.N
    · by_cases hx' : x = b
      · subst hx'
        simp only [hx, ↓reduceIte, Function.update_self]
        exact readPacked_writePacked_self _ _ _ s.mem _ hlt
      · simp only [hx, ↓reduceIte, Function.update_of_ne hx']
        exact hslot (by omega)
    · rw [Function.update_of_ne (show x ≠ b from fun he => hx (he ▸ hb))]
      simp only [hx, ↓reduceIte]
  have hlane (l0 : ℕ) (hl0 : 12 ≤ l0 ∧ l0 < 16) :
      (fun x => if x < numBucketsWhp fl.N then
        readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w m'
          (16 * x + l0) else 0) =
      (fun x => if x < numBucketsWhp fl.N then
        readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w s.mem
          (16 * x + l0) else 0) := by
    ext x
    split_ifs with hx
    · exact hslot (by omega)
    · rfl
  refine ⟨hwt, rfl, hrt, fun _ _ hne => readPacked_writePacked_of_ne hw s.mem hne val, ?_⟩
  change extractFastMeta fl m' =
    { extractFastMeta fl s.mem with
      bktSalt := Function.update (extractFastMeta fl s.mem).bktSalt b val }
  unfold extractFastMeta at hbs
  unfold extractFastMeta
  simp only [hsc 2 (by decide), hsc 3 (by decide), hsc 4 (by decide), hsc 5 (by decide),
    hsc 6 (by decide), hsc 7 (by decide), hsc 8 (by decide), hsc 9 (by decide), hbs,
    hlane 12 (by decide), hlane 13 (by decide), hlane 14 (by decide), hlane 15 (by decide)]

/-! ## Section 2: `commitTrySaltProg`, Specification, `RealizesBounded`, and Invariant -/

private def commitTrySaltBody (pBase b ts ti : ℕ) : Memory.Prog Unit := do
  let cRole ← fastReadBktLaneProg (pBase, (b, 12))
  let tRole ← tryRoleProg cRole
  fastWriteBktLaneProg ⟨pBase, b, 5, ts⟩
  fastWriteBktLaneProg ⟨pBase, b, 12, tRole⟩
  fastWriteBktLaneProg ⟨pBase, b, 13, ti⟩
  clearTryMetaProg pBase

private theorem commitTry_bt_nod_eq {fl : FastEpochLayout} {w b' role' : ℕ}
    {s₀ t : Memory.State} (hv : fl.Valid w s₀.frontier)
    (hmod : Memory.Modifies (fl.mp.bktMetaReg ∪ {fl.metaBase + 2, fl.metaBase + 6, fl.metaBase + 9})
      s₀ t) :
    ∀ a ∈ (fl.btL.toSliceRef b' role').nodeOwnedSet fl.btL.toPoolBounds,
      t.mem a = s₀.mem a := fun a ha_nod => by
  have hbds := shadow_owned_mem_bounds hv (Or.inl (Or.inr ha_nod))
  have hdisj : fl.metaBase + offBTreeMeta fl.c fl.w fl.N ≤ a ∧
      a < fl.metaBase + offTrieChild fl.c fl.w fl.N 0 := by
    rcases hbds with hbm | hbt
    · exfalso
      have hdisj1 : offBTreeMeta fl.c fl.w fl.N ≤ offBTreeKeys fl.c fl.w fl.N :=
        le_trans (Nat.le_add_right _ _) hv.bt_valid.hdisj1
      have hdisj2 : offBTreeKeys fl.c fl.w fl.N ≤ offBTreeVals fl.c fl.w fl.N :=
        le_trans (Nat.le_add_right _ _) hv.bt_valid.hdisj2
      dsimp only [BTreeSliceRef.nodeOwnedSet, BTreeSliceRef.seg, BTreeEpochLayout.toSliceRef,
        FastEpochLayout.btL, epochBTreeLayout, Set.mem_union, Set.mem_Ico] at ha_nod
      have ha_ge : fl.metaBase + offBTreeMeta fl.c fl.w fl.N ≤ a := by
        rcases ha_nod with (h | h) | h <;> rw [Set.mem_Ico] at h <;> omega
      wram_omega
    · exact hbt
  have hfr_a : a < s₀.frontier := by
    have := offEpochEnd_eq_epochMetaWordsWhp (c := fl.c) (w := fl.w) hv.thresh_le
    have := hv.meta_frontier
    wram_omega
  exact hmod.2 a hfr_a fun haS => by
    dsimp only [FastEpochLayout.mp, epochBpMetaLayout, BlockPoolLayout.bktMetaReg,
      BlockPoolLayout.reg, BlockPoolLayout.endOf] at haS
    have hob : offBktMeta fl.c fl.w fl.N + packedWords (16 * numBucketsWhp fl.N)
        (globalPtrBits fl.N) fl.w = offSlabDir fl.c fl.w fl.N := rfl
    rcases haS with haS | rfl | rfl | rfl
    · rw [Set.mem_Ico] at haS
      wram_omega
    all_goals wram_omega

private theorem commitTry_bt_preserves {fl : FastEpochLayout} {w b : ℕ} {s₀ t : Memory.State}
    (hv : fl.Valid w s₀.frontier)
    (hmod : Memory.Modifies (fl.mp.bktMetaReg ∪ {fl.metaBase + 2, fl.metaBase + 6, fl.metaBase + 9})
      s₀ t)
    (hslots : ∀ slot < 16 * numBucketsWhp fl.N,
      slot ≠ 16 * b + 5 → slot ≠ 16 * b + 12 → slot ≠ 16 * b + 13 →
      readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w t.mem slot =
        readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w
          s₀.mem slot) :
    ∀ b' < numBucketsWhp fl.N, ∀ role' < 3, ∀ sl₂,
      (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ s₀.mem →
      (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ t.mem := by
  intro b' hb' role' hrole' sl₂ hrep
  have hrv := hv.bt_valid.toSliceRefValid hb' hrole'
  obtain ⟨ha, hh0, hh1, hn⟩ := hrep
  have hhdr_idx : (fl.btL.toSliceRef b' role').hdrIdx = 16 * b' + 6 + 2 * role' := rfl
  have hslot_eq {l0 : ℕ} (hl0 : l0 = 6 + 2 * role' ∨ l0 = 7 + 2 * role') :
      readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w t.mem
        (16 * b' + l0) =
      readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w s₀.mem
        (16 * b' + l0) :=
    hslots (16 * b' + l0) (by omega) (by omega) (by omega) (by omega)
  have hnod_eq := commitTry_bt_nod_eq (b' := b') (role' := role') hv hmod
  refine ⟨ha, ?_, ?_, fun u hu => ?_⟩
  · dsimp only [BTreeSliceRef.rdHdr, BTreeEpochLayout.toSliceRef, FastEpochLayout.btL,
      epochBTreeLayout] at hh0 ⊢
    rw [show 16 * b' + 6 + 2 * role' = 16 * b' + (6 + 2 * role') from by omega] at hh0 ⊢
    exact (hslot_eq (Or.inl rfl)).trans hh0
  · dsimp only [BTreeSliceRef.rdHdr, BTreeEpochLayout.toSliceRef, FastEpochLayout.btL,
      epochBTreeLayout] at hh1 ⊢
    rw [show 16 * b' + 6 + 2 * role' + 1 = 16 * b' + (7 + 2 * role') from by omega] at hh1 ⊢
    exact (hslot_eq (Or.inr rfl)).trans hh1
  · have hidx := lt_of_lt_of_le (Nat.add_lt_add_left (lt_of_lt_of_le hu ha) _)
      (hrv.hnodeRange : (fl.btL.toSliceRef b' role').nodeBase + fl.btL.nSlice ≤
        fl.btL.toPoolBounds.totalNodes)
    have hM := readPacked_congr hrv.w_pos (hidx := hidx) fun a ha_m =>
      hnod_eq a (Or.inl (Or.inl ⟨ha_m.1, ha_m.2⟩))
    have hK := readPacked_congr hrv.w_pos (hidx := hidx) fun a ha_k =>
      hnod_eq a (Or.inl (Or.inr ⟨ha_k.1, ha_k.2⟩))
    have hV := readPacked_congr hrv.w_pos (hidx := hidx) fun a ha_v =>
      hnod_eq a (Or.inr ⟨ha_v.1, ha_v.2⟩)
    rw [← hn u hu]
    dsimp only [BTreeSliceRef.rdNode, BTreeSliceRef.rdMeta, BTreeSliceRef.rdKeys,
      BTreeSliceRef.rdVals]
    rw [hM, hK, hV]

private theorem largeEpoch_tryCommit_bounds {fl : FastEpochLayout} {w fr : ℕ}
    (hv : fl.Valid w fr) :
    3 ≤ fl.N ∧ sMaxWhp fl.c fl.N ≤ fl.N ∧ 6 * slabScale fl.N ^ 12 ≤ fl.N := by
  have h2 := two_le_slabScale fl.N
  have h8L12 : 8 * slabScale fl.N ^ 12 ≤ qEpochWhp fl.N :=
    (Nat.mul_le_mul_right _ ((by decide : 8 ≤ 2 ^ 6).trans
      (Nat.pow_le_pow_left h2 6))).trans_eq
      (by rw [qEpochWhp, show 18 = 6 + 12 from rfl, pow_add])
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h6q, _, _⟩ :=
    largeEpoch_param_bounds hv.thresh_le (hv.fits_U.of_le hv.N_le_U)
  have hsmax : sMaxWhp fl.c fl.N ≤ fl.N := by
    have hL2 := Nat.pow_le_pow_right (by omega : 0 < slabScale fl.N) (by decide : 2 ≤ 12)
    have hs1 := Nat.mul_le_mul_right (slabScale fl.N) (cEff_add_four_le_scaleWhp hv.thresh_le).2
    rw [← sq] at hs1
    exact hs1.trans (hL2.trans (by omega))
  have h1_L12 : 1 ≤ slabScale fl.N ^ 12 := Nat.one_le_pow 12 (slabScale fl.N) (by omega)
  exact ⟨by omega, hsmax, by omega⟩

private theorem commitTrySaltBody_ft {fl : FastEpochLayout} {w b ts ti : ℕ}
    {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀) (hr : FastLayoutReady w fl s₀)
    (hb : b < numBucketsWhp fl.N) (hts : ts ≤ fl.N) (hti : ti ≤ fl.N) :
    let fm := extractFastMeta fl s₀.mem
    let tRole := tryRoleOf (fm.curRole b)
    Memory.FramedTriple w s₀ (commitTrySaltBody fl.pBase b ts ti) 43
      (fl.mp.bktMetaReg ∪ {fl.metaBase + 2, fl.metaBase + 6, fl.metaBase + 9}) fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
        (∀ slot < 16 * numBucketsWhp fl.N,
          slot ≠ 16 * b + 5 → slot ≠ 16 * b + 12 → slot ≠ 16 * b + 13 →
          readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w t.mem
            slot =
          readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w s₀.mem
            slot) ∧
        extractFastMeta fl t.mem =
          { fm with
            tryAct := 0
            tryPos := 0
            tryIns := 0
            bktSalt := Function.update fm.bktSalt b ts
            curRole := Function.update fm.curRole b tRole
            curIns := Function.update fm.curIns b ti } := by
  dsimp only
  set fm := extractFastMeta fl s₀.mem
  set tRole := tryRoleOf (fm.curRole b)
  set S := fl.mp.bktMetaReg ∪ {fl.metaBase + 2, fl.metaBase + 6, fl.metaBase + 9}
  have hl12 : readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w
      s₀.mem (16 * b + 12) = fm.curRole b := by
    simp only [fm, extractFastMeta, hb, ↓reduceIte]
  have htr_le : tRole ≤ fl.N :=
    (tryRoleOf_lt_and_ne _).1.le.trans (largeEpoch_tryCommit_bounds hr.1).1
  have hl := (fastReadBktLaneProg_framedTriple hr hb (by decide : 12 < 16)).frame_mono
    (Set.empty_subset S)
  have htr := (tryRoleProg_ft (w := w) (r := fm.curRole b) (s := s₀)).frame_mono
    (Set.empty_subset S)
  unfold commitTrySaltBody
  refine Memory.FramedTriple.bind_same (c₂ := 36) (hl.mono le_rfl fun _ _ ⟨hcr, hst⟩ => ?_)
  rw [hcr, hst, hl12]
  refine Memory.FramedTriple.bind_same (c₂ := 36) (htr.mono le_rfl fun _ _ ⟨htr', hst⟩ => ?_)
  rw [htr', hst]
  refine Memory.FramedTriple.bind_same (c₂ := 26)
    (((writeBktSaltLane_step hr hwf hb hts).frame_mono Set.subset_union_left).mono le_rfl
      fun _ s₁ ⟨hwf₁, hfr₁, hr₁, hsl₁, hfm₁⟩ => ?_)
  refine Memory.FramedTriple.bind_same (c₂ := 16)
    (((writeBktLane_shadow_step hr₁ hwf₁ hb ⟨by decide, by decide⟩ htr_le).frame_mono
      Set.subset_union_left).mono le_rfl fun _ s₂ ⟨hwf₂, hfr₂, hr₂, hsl₂, hfm₂⟩ => ?_)
  refine Memory.FramedTriple.bind_same (c₂ := 6)
    (((writeBktLane_shadow_step hr₂ hwf₂ hb ⟨by decide, by decide⟩ hti).frame_mono
      Set.subset_union_left).mono le_rfl fun _ s₃ ⟨hwf₃, hfr₃, hr₃, hsl₃, hfm₃⟩ => ?_)
  exact ((clearTryMetaProg_ft hr₃ hwf₃).frame_mono (Set.subset_union_right : _ ⊆ S)).mono le_rfl
    fun _ t ⟨hwf₄, hfr₄, hr₄, hsl₄, hfm₄⟩ => by
      simp only [setBktLaneMeta, ↓reduceIte, Nat.reduceEqDiff] at hfm₂ hfm₃
      exact ⟨hwf₄, hfr₄.trans (hfr₃.trans (hfr₂.trans hfr₁)), hr₄,
        fun slot hs h5 h12 h13 => (hsl₄ slot hs (by omega)).trans
          ((hsl₃ slot hs h13).trans ((hsl₂ slot hs h12).trans (hsl₁ slot hs h5))),
        by rw [hfm₄, hfm₃, hfm₂, hfm₁]⟩

/-- Commit winning candidate salt `trySalt` and rotated slice `(tryRoleOf (curRole tryBkt),
tryIns)` into bucket `tryBkt` and clear `tryAct := 0`, `tryPos := 0`, `tryIns := 0` (`cost ≤ 51`,
`S = fl.mp.bktMetaReg ∪ {fl.metaBase + 2, fl.metaBase + 6, fl.metaBase + 9}`). Out-of-bounds
indices or values (`b ≥ numBucketsWhp fl.N ∨ ts > fl.N ∨ ti > fl.N`) are total no-ops. -/
@[irreducible] def commitTrySaltProg (pBase : ℕ) : Memory.Prog Unit := do
  let b ← fastReadMetaProg (pBase, 7)
  let ts ← fastReadMetaProg (pBase, 8)
  let ti ← fastReadMetaProg (pBase, 2)
  let mCount ← Memory.read (pBase + 11)
  let nCap ← Memory.read (pBase + 0)
  if b < mCount ∧ ts ≤ nCap ∧ ti ≤ nCap then
    commitTrySaltBody pBase b ts ti
  else
    pure ()

/-- `Memory.FramedTriple` specification for `commitTrySaltProg` (`cost ≤ 51`,
`S = fl.mp.bktMetaReg ∪ {fl.metaBase + 2, fl.metaBase + 6, fl.metaBase + 9}`). -/
theorem commitTrySaltProg_framedTriple {fl : FastEpochLayout} {w : ℕ} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hr : FastLayoutReady w fl s₀)
    (hb : (extractFastMeta fl s₀.mem).tryBkt < numBucketsWhp fl.N)
    (hts : (extractFastMeta fl s₀.mem).trySalt ≤ fl.N)
    (hti : (extractFastMeta fl s₀.mem).tryIns ≤ fl.N) :
    let fm := extractFastMeta fl s₀.mem
    Memory.FramedTriple w s₀ (commitTrySaltProg fl.pBase) 51
      (fl.mp.bktMetaReg ∪ {fl.metaBase + 2, fl.metaBase + 6, fl.metaBase + 9}) fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
        BktSlotsPres fl 5 s₀.mem t.mem ∧
        extractFastMeta fl t.mem =
          { fm with
            tryAct := 0
            tryPos := 0
            tryIns := 0
            bktSalt := Function.update fm.bktSalt fm.tryBkt fm.trySalt
            curRole := Function.update fm.curRole fm.tryBkt (tryRoleOf (fm.curRole fm.tryBkt))
            curIns := Function.update fm.curIns fm.tryBkt fm.tryIns } ∧
        (∀ b' < numBucketsWhp fl.N, ∀ role' < 3, ∀ sl₂,
          (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ s₀.mem →
          (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ t.mem) := by
  dsimp only
  set fm := extractFastMeta fl s₀.mem
  set S := fl.mp.bktMetaReg ∪ {fl.metaBase + 2, fl.metaBase + 6, fl.metaBase + 9}
  have hp_fr : fl.pBase + 64 ≤ s₀.frontier :=
    hr.1.pBase_lt_meta.trans (le_trans (Nat.le_add_right _ _) hr.1.meta_frontier)
  have h11 : s₀.mem (fl.pBase + 11) = numBucketsWhp fl.N := hr.2.1 11 (by decide)
  have h0 : s₀.mem fl.pBase = fl.N := by
    simpa only [Nat.add_zero, FastEpochLayout.paramWord] using hr.2.1 0 (by decide)
  have hm7 := (fastReadMetaProg_framedTriple hr (by decide : 7 < 18)).frame_mono
    (Set.empty_subset S)
  have hm8 := (fastReadMetaProg_framedTriple hr (by decide : 8 < 18)).frame_mono
    (Set.empty_subset S)
  have hm2 := (fastReadMetaProg_framedTriple hr (by decide : 2 < 18)).frame_mono
    (Set.empty_subset S)
  have hm11 := (Memory.FramedTriple.read (w := w) (s := s₀)
    (Q := fun r t => r = s₀.mem (fl.pBase + 11) ∧ t = s₀) (by omega) ⟨rfl, rfl⟩).frame_mono
    (Set.empty_subset S)
  have hm0 := (Memory.FramedTriple.read (w := w) (s := s₀)
    (Q := fun r t => r = s₀.mem fl.pBase ∧ t = s₀) (by omega) ⟨rfl, rfl⟩).frame_mono
    (Set.empty_subset S)
  unfold commitTrySaltProg
  refine Memory.FramedTriple.bind_same (c₂ := 49) (hm7.mono le_rfl fun _ _ ⟨h, hst⟩ => ?_)
  rw [h, hst]
  refine Memory.FramedTriple.bind_same (c₂ := 47) (hm8.mono le_rfl fun _ _ ⟨h, hst⟩ => ?_)
  rw [h, hst]
  refine Memory.FramedTriple.bind_same (c₂ := 45) (hm2.mono le_rfl fun _ _ ⟨h, hst⟩ => ?_)
  rw [h, hst]
  refine Memory.FramedTriple.bind_same (c₂ := 44) (hm11.mono le_rfl fun _ _ ⟨h, hst⟩ => ?_)
  rw [h, hst, h11]
  refine Memory.FramedTriple.bind_same (c₂ := 43) (hm0.mono le_rfl fun _ _ ⟨h, hst⟩ => ?_)
  rw [h, hst, Nat.add_zero, h0, ite_eq_left ⟨hb, hts, hti⟩]
  exact Memory.Triple.mono (commitTrySaltBody_ft hwf hr hb hts hti) le_rfl
    fun _ t ⟨hmod, hwt, hfr, hrt, hslots, hfm⟩ =>
      ⟨hmod, hwt, hfr, hrt, fun slot hs hm => hslots slot hs (by omega) (by omega) (by omega),
        hfm, commitTry_bt_preserves hr.1 hmod hslots⟩

/-- Parameter-free `RealizesBounded .exact` certificate for `commitTrySaltProg` (`¬ReadsWidth`,
so native Word-RAM instruction cost is `O(memoryCost + 1)`). -/
theorem realizesBounded_commitTrySalt :
    RealizesBounded .exact commitTrySaltProg (WordEncoding.encode (α := ℕ))
      (WordEncoding.encode (α := Unit)) FastProgPre (fun _ _ => 0) := by
  have hrm := realizesBounded_fastReadMeta
  have hrl := realizesBounded_fastReadBktLane
  have htr := realizesBounded_tryRole
  have hwl := realizesBounded_fastWriteBktLane
  have hcl := realizesBounded_clearTryMeta
  unfold commitTrySaltProg commitTrySaltBody
  realize
  all_goals
    obtain ⟨fl, rfl, hr⟩ := h
    have hp_fr : fl.pBase + 64 ≤ s.frontier :=
      hr.1.pBase_lt_meta.trans (le_trans (Nat.le_add_right _ _) hr.1.meta_frontier)
    have h11 : s.mem (fl.pBase + 11) = numBucketsWhp fl.N := hr.2.1 11 (by decide)
    have h0 : s.mem fl.pBase = fl.N := by
      simpa only [Nat.add_zero, FastEpochLayout.paramWord] using hr.2.1 0 (by decide)
    have hrm7 := client_of_load_framedTriple (fastReadMetaProg_framedTriple hr (by decide : 7 < 18))
    have hrm8 := client_of_load_framedTriple (fastReadMetaProg_framedTriple hr (by decide : 8 < 18))
    have hrm2 := client_of_load_framedTriple (fastReadMetaProg_framedTriple hr (by decide : 2 < 18))
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult] at hrm7 hrm8 hrm2
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
      hrm7.1, hrm7.2, hrm8.1, hrm8.2, hrm2.1, hrm2.2, h11, h0] at *
    first
    | exact hmem.frontier_fits.of_le (by omega)
    | exact ⟨fl, rfl, hr⟩
    | (have hb : s.mem (fl.metaBase + 7) < numBucketsWhp fl.N := by omega
       have hts : s.mem (fl.metaBase + 8) ≤ fl.N := by omega
       have hti : s.mem (fl.metaBase + 2) ≤ fl.N := by omega
       have hrl_c := client_of_load_framedTriple
         (fastReadBktLaneProg_framedTriple hr hb (by decide : 12 < 16))
       have htr_c := client_of_load_framedTriple (tryRoleProg_ft (w := w)
         (r := (Memory.spec 0).clientResult s (fastReadBktLaneProg (fl.pBase,
           (s.mem (fl.metaBase + 7), 12)))) (s := s))
       simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult] at hrl_c htr_c
       simp only [hrl_c.1] at htr_c
       obtain ⟨_, s₁, -, hs₁, -, -, -, -, hwf₁, hr₁⟩ := (fastWriteBktLaneProg_framedTriple
         (args := ⟨fl.pBase, s.mem (fl.metaBase + 7), 5, s.mem (fl.metaBase + 8)⟩)
         hr hmem rfl hb (Or.inl rfl) hts).exists_eq
       obtain ⟨_, s₂, -, hs₂, -, -, -, -, hwf₂, hr₂⟩ := (fastWriteBktLaneProg_framedTriple
         (args := ⟨fl.pBase, s.mem (fl.metaBase + 7), 12,
           tryRoleOf ((Memory.spec 0).clientResult s (fastReadBktLaneProg (fl.pBase,
             (s.mem (fl.metaBase + 7), 12))))⟩)
         hr₁ hwf₁ rfl hb (Or.inr (show 12 ≤ 12 ∧ 12 < 16 from by decide))
         ((tryRoleOf_lt_and_ne _).1.le.trans (largeEpoch_tryCommit_bounds hr.1).1)).exists_eq
       obtain ⟨_, s₃, -, hs₃, -, -, -, -, -, hr₃⟩ := (fastWriteBktLaneProg_framedTriple
         (args := ⟨fl.pBase, s.mem (fl.metaBase + 7), 13, s.mem (fl.metaBase + 2)⟩)
         hr₂ hwf₂ rfl hb (Or.inr (show 12 ≤ 13 ∧ 13 < 16 from by decide)) hti).exists_eq
       simp only [StateTransitionSpec.clientState] at hs₁ hs₂ hs₃
       simp only [hrl_c.1] at hs₂ hs₃
       repeat rw [hrl_c.1]
       repeat rw [hrl_c.2]
       repeat rw [htr_c.1]
       repeat rw [htr_c.2]
       repeat rw [hs₁]
       repeat rw [hs₂]
       repeat rw [hs₃]
       first
       | exact ⟨fl, rfl, hr⟩
       | exact ⟨fl, rfl, hr₁⟩
       | exact ⟨fl, rfl, hr₂⟩
       | exact ⟨fl, rfl, hr₃⟩)

private theorem commitTry_bt_sound_rest {fl : FastEpochLayout} {bp : BlockPoolState}
    {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s t : Memory.State} {curTr oldTr : BufTrie}
    {mapCur mapOld : ℕ → Option (ℕ × ℕ)} {b' loc' : ℕ} {u' : Fin fl.U} {fp' : ℕ}
    {slackCur slack : ℕ} {mapBTree : ℕ → ℕ → Option ℕ} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {hsalt_b : (extractFastMeta fl t.mem).bktSalt b' < sMaxWhp fl.c fl.N}
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp s.mem
      (fun b hb => (hinv.bkt_meta_bounds b hb).bktSalt_lt) curTr oldTr mapCur mapOld mapBTree)
    (hsub : (extractFastMeta fl s.mem).subStep < qEpochWhp fl.N / 2)
    (hkey' : ∀ b'' < numBucketsWhp fl.N, ∀ loc'' < bp.bktCount b'',
      fastKeyAt fl bp θ_bkt t.mem b'' loc'' = fastKeyAt fl bp θ_bkt s.mem b'' loc'')
    (hb' : b' < numBucketsWhp fl.N) (hl' : loc' < bp.bktCount b')
    (hfp : fpHash fl.c fl.U fl.N θ_fp
      ⟨(extractFastMeta fl t.mem).bktSalt b', hsalt_b⟩ u' = fp')
    (hk' : fastKeyAt fl bp θ_bkt s.mem b' loc' = u'.val)
    (hd1 : ∀ b₁ l₁, mapCur (fpReducedKey fl.c fl.U fl.N θ_fp u') = some (b₁, l₁) →
      fastKeyAt fl bp θ_bkt s.mem b₁ l₁ ≠ u'.val)
    (hd2 : ∀ b₂ l₂, mapOld (fpReducedKey fl.c fl.U fl.N θ_fp u') = some (b₂, l₂) →
      fastKeyAt fl bp θ_bkt s.mem b₂ l₂ ≠ u'.val) :
    loc' < bp.bktCount b' ∧ ∃ u : Fin fl.U,
      fpHash fl.c fl.U fl.N θ_fp ⟨(extractFastMeta fl t.mem).bktSalt b', hsalt_b⟩ u = fp' ∧
      fastKeyAt fl bp θ_bkt t.mem b' loc' = u.val ∧
      (∀ b₁ l₁, mapCur (fpReducedKey fl.c fl.U fl.N θ_fp u) = some (b₁, l₁) →
        fastKeyAt fl bp θ_bkt t.mem b₁ l₁ ≠ u.val) ∧
      (∀ b₂ l₂, mapOld (fpReducedKey fl.c fl.U fl.N θ_fp u) = some (b₂, l₂) →
        fastKeyAt fl bp θ_bkt t.mem b₂ l₂ ≠ u.val) := by
  refine ⟨hl', u', hfp, (hkey' b' hb' loc' hl').trans hk', fun b₁ l₁ hm₁ => ?_,
    fun b₂ l₂ hm₂ => ?_⟩
  · have hc1 := htiers.cur_tier.sound _ _ _ hm₁
    rw [hkey' b₁ hc1.1 l₁ hc1.2.1]
    exact hd1 b₁ l₁ hm₁
  · have hh := htiers.old_half
    rw [ite_eq_left hsub] at hh
    obtain ⟨_, hb₂, hl₂, _⟩ := hh.2.2.2.2.2 _ b₂ l₂ hm₂
    rw [hkey' b₂ hb₂ l₂ hl₂]
    exact hd2 b₂ l₂ hm₂

private theorem commitTry_bt_slice_inv {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState}
    {slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {s t : Memory.State} {curTr oldTr : BufTrie}
    {mapCur mapOld : ℕ → Option (ℕ × ℕ)} {mapBTree : ℕ → ℕ → Option ℕ} {slTry : BTreeSlice}
    {tryMap : ℕ → Option ℕ}
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp s.mem
      (fun b hb => (hinv.bkt_meta_bounds b hb).bktSalt_lt) curTr oldTr mapCur mapOld mapBTree)
    (hta1 : (extractFastMeta fl s.mem).tryAct = 1)
    (htp_cnt : (extractFastMeta fl s.mem).tryPos = bp.bktCount (extractFastMeta fl s.mem).tryBkt)
    (hsalt_t : ∀ b' < numBucketsWhp fl.N, (extractFastMeta fl t.mem).bktSalt b' < sMaxWhp fl.c fl.N)
    (hfm : extractFastMeta fl t.mem =
      { extractFastMeta fl s.mem with
        tryAct := 0, tryPos := 0, tryIns := 0,
        bktSalt := Function.update (extractFastMeta fl s.mem).bktSalt
          (extractFastMeta fl s.mem).tryBkt (extractFastMeta fl s.mem).trySalt,
        curRole := Function.update (extractFastMeta fl s.mem).curRole
          (extractFastMeta fl s.mem).tryBkt
          (tryRoleOf ((extractFastMeta fl s.mem).curRole (extractFastMeta fl s.mem).tryBkt)),
        curIns := Function.update (extractFastMeta fl s.mem).curIns
          (extractFastMeta fl s.mem).tryBkt (extractFastMeta fl s.mem).tryIns })
    (hbt_pres : ∀ b' < numBucketsWhp fl.N, ∀ role' < 3, ∀ sl₂,
      (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ s.mem →
      (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ t.mem)
    (hkey' : ∀ b' < numBucketsWhp fl.N, ∀ loc' < bp.bktCount b',
      fastKeyAt fl bp θ_bkt t.mem b' loc' = fastKeyAt fl bp θ_bkt s.mem b' loc')
    (hrepT : (fl.btL.toSliceRef (extractFastMeta fl s.mem).tryBkt
        (tryRoleOf ((extractFastMeta fl s.mem).curRole
          (extractFastMeta fl s.mem).tryBkt))).MemRep fl.btL.nSlice slTry s.mem)
    (hvT : ValidWhpSlice fl.N (extractFastMeta fl s.mem).tryIns slTry tryMap)
    (hsT : ∀ fp loc, tryMap fp = some loc → loc < (extractFastMeta fl s.mem).tryPos ∧
      ∃ u : Fin fl.U, fastKeyAt fl bp θ_bkt s.mem (extractFastMeta fl s.mem).tryBkt loc = u.val ∧
        mapBTree (extractFastMeta fl s.mem).tryBkt
          (fpHash fl.c fl.U fl.N θ_fp
            ⟨(extractFastMeta fl s.mem).bktSalt (extractFastMeta fl s.mem).tryBkt,
              (hinv.bkt_meta_bounds _ (htiers.try_inv hta1).tryBkt_lt).bktSalt_lt⟩ u) =
          some loc ∧
        fpHash fl.c fl.U fl.N θ_fp
          ⟨(extractFastMeta fl s.mem).trySalt, (htiers.try_inv hta1).trySalt_lt⟩ u = fp) :
    ∀ (b' : ℕ) (hb' : b' < numBucketsWhp fl.N), FastBTreeSliceInv fl bp θ_bkt θ_fp t.mem mapCur
      mapOld b' (hsalt_t b' hb')
      (Function.update mapBTree (extractFastMeta fl s.mem).tryBkt tryMap b') := by
  set fm := extractFastMeta fl s.mem
  have ht_inv := htiers.try_inv hta1
  have hbs_fn := congrArg FastEpochMeta.bktSalt hfm
  have hrl_fn := congrArg FastEpochMeta.curRole hfm
  have hci_fn := congrArg FastEpochMeta.curIns hfm
  intro b' hb'
  by_cases he : b' = fm.tryBkt
  · subst he
    have hsalt_tb := (congrFun hbs_fn fm.tryBkt).trans (Function.update_self _ _ _)
    have hrl_tb := (congrFun hrl_fn fm.tryBkt).trans (Function.update_self _ _ _)
    have hci_tb := (congrFun hci_fn fm.tryBkt).trans (Function.update_self _ _ _)
    have hbt_tb : (fl.btL.toSliceRef fm.tryBkt
        ((extractFastMeta fl t.mem).curRole fm.tryBkt)).MemRep fl.btL.nSlice slTry t.mem := by
      rw [hrl_tb]
      exact hbt_pres fm.tryBkt hb' _ (tryRoleOf_lt_and_ne _).1 slTry hrepT
    have hv_tb : ValidWhpSlice fl.N ((extractFastMeta fl t.mem).curIns fm.tryBkt)
        slTry (Function.update mapBTree fm.tryBkt tryMap fm.tryBkt) := by
      rw [hci_tb, Function.update_self]
      exact hvT
    refine ⟨⟨slTry, hbt_tb, hv_tb⟩, fun fp' loc' hm => ?_⟩
    rw [Function.update_self] at hm
    obtain ⟨hl_tp, u', hk', hmb_old, hfp_ts⟩ := hsT fp' loc' hm
    obtain ⟨_, u_old, _, hk_old, hd1, hd2⟩ :=
      (htiers.bt_tier fm.tryBkt hb').sound _ loc' hmb_old
    rw [Fin.ext (hk_old.symm.trans hk')] at hd1 hd2
    exact commitTry_bt_sound_rest hinv htiers ht_inv.subStep_lt hkey' hb' (htp_cnt ▸ hl_tp)
      ((congrArg (fun x : Fin (sMaxWhp fl.c fl.N) => fpHash fl.c fl.U fl.N θ_fp x u')
        (Fin.ext hsalt_tb)).trans hfp_ts) hk' hd1 hd2
  · have hbs_ne := (congrFun hbs_fn b').trans (Function.update_of_ne he _ _)
    have hrl_ne := (congrFun hrl_fn b').trans (Function.update_of_ne he _ _)
    have hci_ne := (congrFun hci_fn b').trans (Function.update_of_ne he _ _)
    obtain ⟨sl', hrep', hv'⟩ := (htiers.bt_tier b' hb').slice
    have hbt_ne : (fl.btL.toSliceRef b' ((extractFastMeta fl t.mem).curRole b')).MemRep
        fl.btL.nSlice sl' t.mem := by
      rw [hrl_ne]
      exact hbt_pres b' hb' _ (hinv.bkt_meta_bounds b' hb').curRole_lt sl' hrep'
    have hv_ne : ValidWhpSlice fl.N ((extractFastMeta fl t.mem).curIns b')
        sl' (Function.update mapBTree fm.tryBkt tryMap b') := by
      rw [hci_ne, Function.update_of_ne he]
      exact hv'
    refine ⟨⟨sl', hbt_ne, hv_ne⟩, fun fp' loc' hm => ?_⟩
    rw [Function.update_of_ne he] at hm
    obtain ⟨hl', u', hfp', hk', hd1, hd2⟩ := (htiers.bt_tier b' hb').sound fp' loc' hm
    exact commitTry_bt_sound_rest hinv htiers ht_inv.subStep_lt hkey' hb' hl'
      ((congrArg (fun x : Fin (sMaxWhp fl.c fl.N) => fpHash fl.c fl.U fl.N θ_fp x u')
        (Fin.ext hbs_ne)).trans hfp') hk' hd1 hd2

private theorem commitTry_bt_complete {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState}
    {slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {s t : Memory.State} {curTr oldTr : BufTrie}
    {mapCur mapOld : ℕ → Option (ℕ × ℕ)} {mapBTree : ℕ → ℕ → Option ℕ}
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp s.mem
      (fun b hb => (hinv.bkt_meta_bounds b hb).bktSalt_lt) curTr oldTr mapCur mapOld mapBTree)
    (hta1 : (extractFastMeta fl s.mem).tryAct = 1)
    (htp_cnt : (extractFastMeta fl s.mem).tryPos = bp.bktCount (extractFastMeta fl s.mem).tryBkt)
    (hsalt_t : ∀ b' < numBucketsWhp fl.N, (extractFastMeta fl t.mem).bktSalt b' < sMaxWhp fl.c fl.N)
    (hfm : extractFastMeta fl t.mem =
      { extractFastMeta fl s.mem with
        tryAct := 0, tryPos := 0, tryIns := 0,
        bktSalt := Function.update (extractFastMeta fl s.mem).bktSalt
          (extractFastMeta fl s.mem).tryBkt (extractFastMeta fl s.mem).trySalt,
        curRole := Function.update (extractFastMeta fl s.mem).curRole
          (extractFastMeta fl s.mem).tryBkt
          (tryRoleOf ((extractFastMeta fl s.mem).curRole (extractFastMeta fl s.mem).tryBkt)),
        curIns := Function.update (extractFastMeta fl s.mem).curIns
          (extractFastMeta fl s.mem).tryBkt (extractFastMeta fl s.mem).tryIns })
    (hbt_pres : ∀ b' < numBucketsWhp fl.N, ∀ role' < 3, ∀ sl₂,
      (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ s.mem →
      (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ t.mem)
    (hkey' : ∀ b' < numBucketsWhp fl.N, ∀ loc' < bp.bktCount b',
      fastKeyAt fl bp θ_bkt t.mem b' loc' = fastKeyAt fl bp θ_bkt s.mem b' loc') :
    ∃ mapBTree' : ℕ → ℕ → Option ℕ,
      (∀ (b' : ℕ) (hb' : b' < numBucketsWhp fl.N), FastBTreeSliceInv fl bp θ_bkt θ_fp t.mem mapCur
        mapOld b' (hsalt_t b' hb') (mapBTree' b')) ∧
      (∀ (b' : ℕ) (hb' : b' < numBucketsWhp fl.N), ∀ loc' < bp.bktCount b',
        ∃ u : Fin fl.U, fastKeyAt fl bp θ_bkt t.mem b' loc' = u.val ∧
          (mapCur (fpReducedKey fl.c fl.U fl.N θ_fp u) = some (b', loc') ∨
            mapOld (fpReducedKey fl.c fl.U fl.N θ_fp u) = some (b', loc') ∨
            mapBTree' b' (fpHash fl.c fl.U fl.N θ_fp
              ⟨(extractFastMeta fl t.mem).bktSalt b', hsalt_t b' hb'⟩ u) = some loc')) ∧
      (∀ b' ≠ (extractFastMeta fl s.mem).tryBkt, mapBTree' b' = mapBTree b') := by
  set fm := extractFastMeta fl s.mem
  have ht_inv := htiers.try_inv hta1
  obtain ⟨slTry, tryMap, hrepT, hvT, hsT, hcT⟩ := ht_inv.slice_refines
  have hbs_fn := congrArg FastEpochMeta.bktSalt hfm
  have hsalt_tb : (extractFastMeta fl t.mem).bktSalt fm.tryBkt = fm.trySalt :=
    (congrFun hbs_fn fm.tryBkt).trans (Function.update_self _ _ _)
  refine ⟨Function.update mapBTree fm.tryBkt tryMap,
    commitTry_bt_slice_inv hinv htiers hta1 htp_cnt hsalt_t hfm hbt_pres hkey' hrepT hvT hsT,
    fun b' hb' loc' hloc' => ?_, fun _ he => Function.update_of_ne he _ _⟩
  obtain ⟨u', hk', ht'⟩ := htiers.complete b' hb' loc' hloc'
  refine ⟨u', (hkey' b' hb' loc' hloc').trans hk', ?_⟩
  rcases ht' with h1 | h2 | h3
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · right
    right
    by_cases he : b' = fm.tryBkt
    · subst he
      rw [Function.update_self, congrArg (fun x : Fin (sMaxWhp fl.c fl.N) =>
          fpHash fl.c fl.U fl.N θ_fp x u') (Fin.ext hsalt_tb :
            (⟨_, hsalt_t fm.tryBkt hb'⟩ : Fin (sMaxWhp fl.c fl.N)) =
              ⟨fm.trySalt, ht_inv.trySalt_lt⟩)]
      exact hcT loc' (htp_cnt.symm ▸ hloc') u' hk' h3
    · have hbs_ne : (extractFastMeta fl t.mem).bktSalt b' = fm.bktSalt b' :=
        (congrFun hbs_fn b').trans (Function.update_of_ne he _ _)
      rw [Function.update_of_ne he, congrArg (fun x : Fin (sMaxWhp fl.c fl.N) =>
          fpHash fl.c fl.U fl.N θ_fp x u') (Fin.ext hbs_ne :
            (⟨_, hsalt_t b' hb'⟩ : Fin (sMaxWhp fl.c fl.N)) =
              ⟨fm.bktSalt b', (hinv.bkt_meta_bounds b' hb').bktSalt_lt⟩)]
      exact h3

private theorem commitTry_bkt_meta_bounds {slackCur : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {s t : Memory.State}
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs)
    (hs_lt : (extractFastMeta fl s.mem).trySalt < sMaxWhp fl.c fl.N)
    (hti_5L : (extractFastMeta fl s.mem).tryIns ≤ 5 * slabScale fl.N ^ 12)
    (hfm : extractFastMeta fl t.mem =
      { extractFastMeta fl s.mem with
        tryAct := 0, tryPos := 0, tryIns := 0,
        bktSalt := Function.update (extractFastMeta fl s.mem).bktSalt
          (extractFastMeta fl s.mem).tryBkt (extractFastMeta fl s.mem).trySalt,
        curRole := Function.update (extractFastMeta fl s.mem).curRole
          (extractFastMeta fl s.mem).tryBkt
          (tryRoleOf ((extractFastMeta fl s.mem).curRole (extractFastMeta fl s.mem).tryBkt)),
        curIns := Function.update (extractFastMeta fl s.mem).curIns
          (extractFastMeta fl s.mem).tryBkt (extractFastMeta fl s.mem).tryIns }) :
    ∀ b' < numBucketsWhp fl.N, FastBucketMetaBounds (extractFastMeta fl t.mem) fl.c fl.N b' := by
  intro b' hb'
  have hbm0 := hinv.bkt_meta_bounds b' hb'
  have h2_L : 2 ≤ slabScale fl.N := two_le_slabScale fl.N
  have h1_L12 : 1 ≤ slabScale fl.N ^ 12 := Nat.one_le_pow 12 (slabScale fl.N) (by omega)
  by_cases he : b' = (extractFastMeta fl s.mem).tryBkt
  · subst he
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hfm]
      dsimp only
      rw [Function.update_self]
      exact hs_lt
    · rw [hfm]
      dsimp only
      rw [Function.update_self]
      exact (tryRoleOf_lt_and_ne _).1
    · rw [hfm]
      dsimp only
      rw [Function.update_self]
      omega
    · intro _ _
      rw [hfm]
      dsimp only
      rw [Function.update_self]
      omega
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hfm]
      dsimp only
      rw [Function.update_of_ne he]
      exact hbm0.bktSalt_lt
    · rw [hfm]
      dsimp only
      rw [Function.update_of_ne he]
      exact hbm0.curRole_lt
    · rw [hfm]
      dsimp only
      rw [Function.update_of_ne he]
      exact hbm0.curIns_le
    · intro hsc _
      rw [hfm] at hsc ⊢
      dsimp only at hsc ⊢
      rw [Function.update_of_ne he]
      exact hbm0.idle_curIns_lt hsc (fun ⟨_, h2⟩ => he h2.symm)

private theorem commitTry_shadow_pres {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState}
    {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s₀ t : Memory.State} {curTr oldTr : BufTrie} {mapCur mapOld : ℕ → Option (ℕ × ℕ)}
    {mapBTree mapBTree' : ℕ → ℕ → Option ℕ}
    {bs0 : ∀ b < numBucketsWhp fl.N, (extractFastMeta fl s₀.mem).bktSalt b < sMaxWhp fl.c fl.N}
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp s₀.mem bs0 curTr oldTr mapCur mapOld
      mapBTree)
    (hta1 : (extractFastMeta fl s₀.mem).tryAct = 1)
    (hfm : extractFastMeta fl t.mem =
      { extractFastMeta fl s₀.mem with
        tryAct := 0, tryPos := 0, tryIns := 0,
        bktSalt := Function.update (extractFastMeta fl s₀.mem).bktSalt
          (extractFastMeta fl s₀.mem).tryBkt (extractFastMeta fl s₀.mem).trySalt,
        curRole := Function.update (extractFastMeta fl s₀.mem).curRole
          (extractFastMeta fl s₀.mem).tryBkt
          (tryRoleOf ((extractFastMeta fl s₀.mem).curRole (extractFastMeta fl s₀.mem).tryBkt)),
        curIns := Function.update (extractFastMeta fl s₀.mem).curIns
          (extractFastMeta fl s₀.mem).tryBkt (extractFastMeta fl s₀.mem).tryIns })
    (hbt_pres : ∀ b' < numBucketsWhp fl.N, ∀ role' < 3, ∀ sl₂,
      (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ s₀.mem →
      (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ t.mem)
    (hmap_ne : ∀ b' ≠ (extractFastMeta fl s₀.mem).tryBkt, mapBTree' b' = mapBTree b') :
    ∀ b' < numBucketsWhp fl.N, (extractFastMeta fl t.mem).shadowCode b' ≠ 0 →
      FastShadowCompInv fl bp t.mem mapBTree' b' := by
  set fm := extractFastMeta fl s₀.mem
  have ht_inv := htiers.try_inv hta1
  intro b' hb' hsc'
  rw [hfm] at hsc'
  dsimp only at hsc'
  have hne : b' ≠ fm.tryBkt := fun he => hsc' (he ▸ ht_inv.shadowCode_zero)
  obtain ⟨h1, _, h3, h4, slSh, shMap, hrep_s, hv_s, heq_s⟩ := htiers.shadow b' hb' hsc'
  have hrl_ne := (congrFun (congrArg FastEpochMeta.curRole hfm) b').trans
    (Function.update_of_ne hne _ _)
  have hci_ne := (congrFun (congrArg FastEpochMeta.curIns hfm) b').trans
    (Function.update_of_ne hne _ _)
  have hshi_ne := congrFun (congrArg FastEpochMeta.shadowIns hfm) b'
  have hshc_ne := congrFun (congrArg FastEpochMeta.shadowCode hfm) b'
  refine
    { shPos_lt := by
        rw [hfm]
        exact h1
      not_try := by
        rw [hfm]
        exact fun ⟨h0, _⟩ => Nat.zero_ne_one h0
      work_le := by
        rw [hfm]
        exact h3
      cur_excess_le := by
        rw [hci_ne, hfm]
        dsimp only
        exact h4
      slice_refines := ⟨slSh, shMap, by
        rw [hrl_ne]
        exact hbt_pres b' hb' _ (shadowRoleOf_lt_and_ne _).1 slSh hrep_s, by
        rw [hshi_ne]
        exact hv_s, by
        rw [hmap_ne b' hne, hshc_ne]
        exact heq_s⟩ }

/-- Committing the winning candidate salt on `tryBkt` (`commitTrySaltProg fl.pBase`) preserves
`FastEpochInvGen` unconditionally on all hash seeds whenever `tryAct = 1` and
`tryPos = bp.bktCount tryBkt`. -/
theorem commitTrySaltProg_inv {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState}
    {w slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s₀.mem s_abs)
    (hta1 : (extractFastMeta fl s₀.mem).tryAct = 1)
    (htp_cnt : (extractFastMeta fl s₀.mem).tryPos =
      bp.bktCount (extractFastMeta fl s₀.mem).tryBkt) :
    let fm := extractFastMeta fl s₀.mem
    Memory.FramedTriple w s₀ (commitTrySaltProg fl.pBase) 51
      (fl.mp.bktMetaReg ∪ {fl.metaBase + 2, fl.metaBase + 6, fl.metaBase + 9}) fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
        FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp t.mem s_abs ∧
        extractFastMeta fl t.mem =
          { fm with
            tryAct := 0
            tryPos := 0
            tryIns := 0
            bktSalt := Function.update fm.bktSalt fm.tryBkt fm.trySalt
            curRole := Function.update fm.curRole fm.tryBkt (tryRoleOf (fm.curRole fm.tryBkt))
            curIns := Function.update fm.curIns fm.tryBkt fm.tryIns } := by
  dsimp only
  set fm := extractFastMeta fl s₀.mem
  obtain ⟨curTr, oldTr, mapCur, mapOld, mapBTree, htiers⟩ := hinv.tiers
  have ht_inv := htiers.try_inv hta1
  have hb := ht_inv.tryBkt_lt
  obtain ⟨_, hsmax_N, h6L_N⟩ := largeEpoch_tryCommit_bounds hv
  have hts_N : fm.trySalt ≤ fl.N := ht_inv.trySalt_lt.le.trans hsmax_N
  have hti_5L : fm.tryIns ≤ 5 * slabScale fl.N ^ 12 := by
    have hwork := ht_inv.work_le
    have hsub0 : bp.bktCount fm.tryBkt - fm.tryPos = 0 := by rw [htp_cnt, Nat.sub_self]
    rw [hsub0, mul_zero, add_zero] at hwork
    dsimp only [fm]
    omega
  have h2_L : 2 ≤ slabScale fl.N := two_le_slabScale fl.N
  have h1_L12 : 1 ≤ slabScale fl.N ^ 12 := Nat.one_le_pow 12 (slabScale fl.N) (by omega)
  have hti_6L : fm.tryIns < 6 * slabScale fl.N ^ 12 := by omega
  have hti_N : fm.tryIns ≤ fl.N := hti_6L.le.trans h6L_N
  have hS : ∀ a ∈ fl.mp.bktMetaReg ∪ {fl.metaBase + 2, fl.metaBase + 6, fl.metaBase + 9},
      TrySaltMemBound fl a := fun a ha => by
    rcases ha with ha | rfl | rfl | rfl
    · exact shadow_owned_mem_tryBound (b := 0) (shRole := 0) hv (Or.inr ha)
    all_goals exact Or.inl ⟨by omega, by omega⟩
  refine Memory.Triple.mono (commitTrySaltProg_framedTriple hwf (hinv.ready hv rfl) hb hts_N hti_N)
    le_rfl fun _ t ⟨hmod, hwt, hfr, _, hsl, hfm, hbt_pres⟩ => ?_
  obtain ⟨hpt', hsys', hsb', hsf', href', hN', hm1', htr', hkey'⟩ := shadow_frame_preserves hv hS
    hmod hsl hinv.param_table hinv.bp_inv hinv.seed_bkt hinv.seed_fp hinv.refines
  obtain ⟨hcur', hold_rep', hold_half'⟩ := shadow_cur_old_preserves htiers htr' hkey'
    (by rw [hfm]) (by rw [hfm]) (by rw [hfm]) (fun hnsub => absurd ht_inv.subStep_lt hnsub)
  have hbm' := commitTry_bkt_meta_bounds hinv ht_inv.trySalt_lt hti_5L hfm
  obtain ⟨mapBTree', hbt', hcomp', hmap_ne⟩ := commitTry_bt_complete hinv htiers hta1 htp_cnt
    (fun b' hb' => (hbm' b' hb').bktSalt_lt) hfm hbt_pres hkey'
  have hcb := congrArg FastEpochMeta.curBufRole hfm
  have hss := congrArg FastEpochMeta.subStep hfm
  have hta0 := congrArg FastEpochMeta.tryAct hfm
  refine ⟨hmod, hwt, hfr,
    { param_table := hpt', hdr_N := hN'.trans hinv.hdr_N, mode_zero := hm1'.trans hinv.mode_zero,
      seed_bkt := hsb', seed_fp := hsf', bp_inv := hsys', bkt_le_capMax := hinv.bkt_le_capMax,
      refines := href', role_lt := hcb ▸ hinv.role_lt, subStep_lt := hss ▸ hinv.subStep_lt,
      bkt_meta_bounds := hbm', tiers := ?_ },
    hfm⟩
  refine ⟨curTr, oldTr, mapCur, mapOld, mapBTree', hcur', hss ▸ htiers.cur_item_le,
    htiers.cur_node_le, hold_rep', hold_half', hbt', hcomp',
    commitTry_shadow_pres htiers hta1 hfm hbt_pres hmap_ne,
    hta0 ▸ Nat.zero_le _, fun hta => ?_⟩
  rw [hfm] at hta
  cases hta

/-! ## Section 3: Unconditional Non-Vacuity & Execution Witness -/

private example :
    ∃ (w : ℕ) (fl : FastEpochLayout) (s₀ s₁ s₂ : Memory.State),
      FastProgPre w fl.pBase s₀ ∧
      s₁ = (Memory.spec 0).clientState s₀ (startTrySaltProg (fl.pBase, 0)) ∧
      s₂ = (Memory.spec 0).clientState s₁ (commitTrySaltProg fl.pBase) ∧
      (extractFastMeta fl s₁.mem).tryAct = 1 ∧
      (extractFastMeta fl s₂.mem).tryAct = 0 ∧
      (extractFastMeta fl s₂.mem).curRole 0 = 2 := by
  obtain ⟨w, fl, s₀, -, hmb, -, hwf₀, hr₀, hm₀, -⟩ :=
    FastEpochLayout.exists_ready_wellFormed_witness
  have hb0 : 0 < numBucketsWhp fl.N := Nat.two_pow_pos _
  obtain ⟨_, s₁, -, hs₁, -, -, hwf₁, _, hr₁, _, hfm₁, -⟩ :=
    (startTrySaltProg_framedTriple hwf₀ hr₀ hb0).exists_eq
  have htb1 := congrArg FastEpochMeta.tryBkt hfm₁
  have hts1 := congrArg FastEpochMeta.trySalt hfm₁
  have hti1 := congrArg FastEpochMeta.tryIns hfm₁
  obtain ⟨_, s₂, -, hs₂, -, -, _, _, _, _, hfm₂, -⟩ :=
    (commitTrySaltProg_framedTriple hwf₁ hr₁ (htb1 ▸ hb0) (hts1 ▸ Nat.zero_le _)
      (hti1 ▸ Nat.zero_le _)).exists_eq
  have hcr0 : (extractFastMeta fl s₀.mem).curRole 0 = 0 := by
    simp only [extractFastMeta, hb0, ↓reduceIte]
    exact readPacked_zero (hm₀ _ (by omega)) (hm₀ _ (by omega))
  refine ⟨w, fl, s₀, s₁, s₂, ⟨fl, rfl, hr₀⟩, hs₁.symm, hs₂.symm,
    by rw [hfm₁], by rw [hfm₂], ?_⟩
  rw [hfm₂, hfm₁]
  dsimp only
  rw [Function.update_self, hcr0]
  decide

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end

