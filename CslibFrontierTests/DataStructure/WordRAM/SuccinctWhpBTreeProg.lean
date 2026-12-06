/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg.Helpers
import CslibFrontier.Tactic.Realize

/-!
# Client Tests for `SuccinctWhpBTreeProg` Layout Generalization

Exercises all tracks of the layout-parameterized B+-tree library:
0. Unconditional concrete ground-term `BTreeSliceRef.Valid` witness at tight `w = 36`
   (`groundRef_valid_and_fits`, `groundRef_empty_memRep`).
1. SOSA track (`hdrIdx = 16 * b + 10 + 2 * role`, `nodeBase = (3 * b + role) * nS`): framing
   slice `2` across `btreeInsertLayoutProg` on slice `0`, plus `MemRep.extract_eq` with
   `btreeInsert_nodes_eq_of_ge_alloc`.
2. SODA track (`hdrIdx = 2 * u₁`, `hdrCap = 2 * N₁`, `nodeBase = u₁ * nS`, `totalNodes = N₁ * nS`,
   `hdrBits = wValLane`): `Memory.FramedTriple` and `Memory.RWConfined` across two slices,
   preserving slice `1` via `other_slice_memRep`.
3. `RealizesBounded.exact` client composition via `realize` over all four
   `realizesBounded_btree{Lookup,Update,Delete,Insert}Layout` primitives.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.SuccinctWhpBTreeProg

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.StateTransitionSpec (clientState_bind clientResult_bind)
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct
open Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

/-! ## 0. Unconditional concrete `BTreeSliceRef.Valid` ground-term witness -/

section GroundWitness

@[expose] def groundRef : BTreeSliceRef :=
  { base := 0, offHdr := 0, offMeta := 3, offKeys := 6, offVals := 9,
    hdrBits := 1, w := 36, wMeta := 4, wKeys := 18, wVals := 6,
    fpBits := 1, wValLane := 1, tMin := 3, hdrIdx := 0, nodeBase := 0 }

@[expose] def groundBounds : BTreePoolBounds :=
  { hdrCap := 2, totalNodes := 1, nSlice := 1 }

@[expose] def emptyBTreeSlice : BTreeSlice :=
  { alloc := 0, root := 0, nodes := fun _ => ⟨0, 0, 0⟩ }

theorem groundRef_valid_and_fits :
    groundRef.Valid groundBounds 36 ∧ ∀ i, Fits 36 (encode groundRef i) := by
  have hpacked :
      packedWords 2 1 36 = 3 ∧ packedWords 1 4 36 = 3 ∧
      packedWords 1 18 36 = 3 ∧ packedWords 1 6 36 = 3 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
  have hv : groundRef.Valid groundBounds 36 := by
    refine ⟨rfl, by decide, by decide, by decide, rfl, rfl, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
    · change 0 + packedWords 2 1 36 ≤ 3
      rw [hpacked.1]
    · change 3 + packedWords 1 4 36 ≤ 6
      rw [hpacked.2.1]
    · change 6 + packedWords 1 18 36 ≤ 9
      rw [hpacked.2.2.1]
    · change groundRef.endAddr groundBounds < 2 ^ 36
      dsimp only [BTreeSliceRef.endAddr, groundRef, groundBounds]
      rw [hpacked.2.2.2]
      decide
  exact ⟨hv, hv.fits_encode⟩

theorem groundRef_empty_memRep :
    groundRef.MemRep groundBounds.nSlice emptyBTreeSlice (fun _ => 0) ∧
    BTreeSliceValid groundRef.fpBits groundRef.wValLane groundRef.tMin
      emptyBTreeSlice (fun _ => none) := by
  refine ⟨⟨by decide, ?_, ?_, fun _ hu => absurd hu (Nat.not_lt_zero _)⟩, Or.inl ⟨rfl, rfl⟩⟩
  · dsimp only [BTreeSliceRef.rdHdr, readPacked, groundRef, emptyBTreeSlice]
    decide
  · dsimp only [BTreeSliceRef.rdHdr, readPacked, groundRef, emptyBTreeSlice]
    decide

theorem groundRef_reset_framedTriple {s : Memory.State}
    (hwf : Memory.WellFormed 36 s) (hfr : groundRef.inFrontier groundBounds s.frontier) :
    Memory.FramedTriple 36 s (resetBTreeSliceLayoutProg groundRef) 8
      (groundRef.hdrOwnedSet groundBounds)
      fun _ t =>
        groundRef.MemRep groundBounds.nSlice emptyBTreeSlice t.mem ∧
        groundRef.HdrEntryFrame groundBounds true s.mem t.mem ∧
        Memory.WellFormed 36 t := by
  refine Triple.mono (framedTriple_resetBTreeSliceLayout groundRef_valid_and_fits.1 hwf hfr)
    le_rfl ?_
  rintro _ t ⟨hmod, hrep, hhef, hwf'⟩
  exact ⟨hmod, ⟨hrep.1, hrep.2.1, hrep.2.2.1, fun _ hu => absurd hu (Nat.not_lt_zero _)⟩,
    hhef, hwf'⟩

private def resetGroundProg : Unit → Memory.Prog Unit
  | () => resetBTreeSliceLayoutProg groundRef

private theorem groundRef_reset_realizesBounded :
    RealizesBounded .exact resetGroundProg
      (encode (α := Unit)) (encode (α := Unit)) (fun w _ _ => w = 36) (fun _ _ => 0) := by
  unfold resetGroundProg
  realize [realizesBounded_resetBTreeSliceLayout]
  all_goals
    rcases h with rfl
    first | exact ⟨groundBounds, groundRef_valid_and_fits.1⟩ | decide

end GroundWitness

/-! ## 1. SOSA slice framing and `extractBTreeSlice` preservation -/

private theorem sosa_insert_slice0_other_slice
    {c U V w n_max base q val : ℕ} {sl₀ sl₂ : BTreeSlice} {s : Memory.State}
    (hth : whpThreshold c ≤ n_max)
    (hr0_nb : (whpBTreeSliceRef (mkWhpCoreParams c U V w n_max) base 0).nodeBase = 0)
    (hr2_nb : (whpBTreeSliceRef (mkWhpCoreParams c U V w n_max) base 2).nodeBase =
      2 * (whpBTreePoolBounds n_max).nSlice)
    (hrep0' : (whpBTreeSliceRef (mkWhpCoreParams c U V w n_max) base 0).MemRep
      (whpBTreePoolBounds n_max).nSlice
      (btreeInsert (whpBTreeSliceRef (mkWhpCoreParams c U V w n_max) base 0).fpBits
        (whpBTreeSliceRef (mkWhpCoreParams c U V w n_max) base 0).wValLane
        (whpBTreeSliceRef (mkWhpCoreParams c U V w n_max) base 0).tMin sl₀ q val)
      ((Memory.spec 0).clientState s
        (btreeInsertLayoutProg
          ((whpBTreeSliceRef (mkWhpCoreParams c U V w n_max) base 0, q), val))).mem)
    (hnef0 : (whpBTreeSliceRef (mkWhpCoreParams c U V w n_max) base 0).NodeEntryFrame
      (whpBTreePoolBounds n_max)
      (btreeInsert (whpBTreeSliceRef (mkWhpCoreParams c U V w n_max) base 0).fpBits
        (whpBTreeSliceRef (mkWhpCoreParams c U V w n_max) base 0).wValLane
        (whpBTreeSliceRef (mkWhpCoreParams c U V w n_max) base 0).tMin sl₀ q val).alloc
      s.mem
      ((Memory.spec 0).clientState s
        (btreeInsertLayoutProg
          ((whpBTreeSliceRef (mkWhpCoreParams c U V w n_max) base 0, q), val))).mem)
    (hhef0 : (whpBTreeSliceRef (mkWhpCoreParams c U V w n_max) base 0).HdrEntryFrame
      (whpBTreePoolBounds n_max) true s.mem
      ((Memory.spec 0).clientState s
        (btreeInsertLayoutProg
          ((whpBTreeSliceRef (mkWhpCoreParams c U V w n_max) base 0, q), val))).mem)
    (hrep₂ : BTreeSliceMemRep base c U V w n_max 2 sl₂ s.mem) :
    BTreeSliceMemRep base c U V w n_max 2 sl₂
      ((Memory.spec 0).clientState s
        (btreeInsertLayoutProg
          ((whpBTreeSliceRef (mkWhpCoreParams c U V w n_max) base 0, q), val))).mem := by
  have hM : 1 ≤ numBucketsWhp n_max := by
    have := (large_bounds_lt_n_max hth).1
    omega
  let cp := mkWhpCoreParams c U V w n_max
  let r0 := whpBTreeSliceRef cp base 0
  let r2 := whpBTreeSliceRef cp base 2
  let B := whpBTreePoolBounds n_max
  have hr2_rep := (whpBTreeSliceRef_memRep_iff (base := base) (U := U) (V := V) (w := w)
    (sIdx := 2) (sl := sl₂) (m := s.mem) hth).mp hrep₂
  have hoth2 := other_slice_memRep (r := r0) (r' := r2) (B := B) (tR := true)
    (bd := (btreeInsert r0.fpBits r0.wValLane r0.tMin sl₀ q val).alloc)
    rfl rfl
    (by
      dsimp [r2, B, whpBTreeSliceRef, whpBTreePoolBounds]
      omega)
    (by
      dsimp [r0, r2, whpBTreeSliceRef]
      omega)
    (fun _ => by
      dsimp [r0, r2, whpBTreeSliceRef]
      omega)
    (by
      have htot_eq : totalBTreeNodesWhp n_max = 3 * numBucketsWhp n_max * nSliceWhp n_max := by
        unfold totalBTreeNodesWhp
        ring
      change r2.nodeBase + B.nSlice ≤ totalBTreeNodesWhp n_max
      rw [hr2_nb, htot_eq]
      change 2 * nSliceWhp n_max + nSliceWhp n_max ≤ 3 * numBucketsWhp n_max * nSliceWhp n_max
      rw [show 2 * nSliceWhp n_max + nSliceWhp n_max = 3 * nSliceWhp n_max by ring]
      calc 3 * nSliceWhp n_max = (3 * 1) * nSliceWhp n_max := by ring
        _ ≤ (3 * numBucketsWhp n_max) * nSliceWhp n_max :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hM))
    (Or.inr (by
      rw [hr0_nb, hr2_nb]
      have hbd : (btreeInsert r0.fpBits r0.wValLane r0.tMin sl₀ q val).alloc ≤
          (whpBTreePoolBounds n_max).nSlice := hrep0'.1
      omega))
    hhef0 hnef0 hr2_rep
  exact (whpBTreeSliceRef_memRep_iff (base := base) (U := U) (V := V) (w := w)
    (sIdx := 2) hth).mpr hoth2

theorem sosa_insert_slice0_frames_slice2_and_extracts
    {c U V w n_max base ins₀ q val : ℕ} {sl₂ : BTreeSlice} {mf₀ : ℕ → Option ℕ}
    {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hins₀ : ins₀ ≤ 8 * (slabScale n_max) ^ 12)
    (ha_ext : (extractBTreeSlice (whpBTreeSliceRef (mkWhpCoreParams c U V w n_max) base 0)
      (nSliceWhp n_max) s.mem).alloc + hMaxBTree + 2 ≤ nSliceWhp n_max)
    (hv₀ : ValidWhpSlice n_max ins₀
      (extractBTreeSlice (whpBTreeSliceRef (mkWhpCoreParams c U V w n_max) base 0)
        (nSliceWhp n_max) s.mem) mf₀)
    (hrep₂ : BTreeSliceMemRep base c U V w n_max 2 sl₂ s.mem)
    (hq : q < 2 ^ fpBitsWhp n_max) (hval : val < 2 ^ valLaneBitsWhp n_max) :
    let cp := mkWhpCoreParams c U V w n_max
    let r0 := whpBTreeSliceRef cp base 0
    let r2 := whpBTreeSliceRef cp base 2
    let B := whpBTreePoolBounds n_max
    let sl0 := extractBTreeSlice r0 B.nSlice s.mem
    let s' := (Memory.spec 0).clientState s (btreeInsertLayoutProg ((r0, q), val))
    r0.hdrIdx = 16 * 0 + 10 + 2 * 0 ∧
    r2.hdrIdx = 16 * 0 + 10 + 2 * 2 ∧
    r0.nodeBase = (3 * 0 + 0) * B.nSlice ∧
    r2.nodeBase = (3 * 0 + 2) * B.nSlice ∧
    BTreeSliceMemRep base c U V w n_max 2 sl₂ s'.mem ∧
    extractBTreeSlice r0 B.nSlice s'.mem =
      btreeInsert r0.fpBits r0.wValLane r0.tMin sl0 q val := by
  have hth := henv.2.2.2.1
  let cp := mkWhpCoreParams c U V w n_max
  let r0 := whpBTreeSliceRef cp base 0
  let r2 := whpBTreeSliceRef cp base 2
  let B := whpBTreePoolBounds n_max
  let sl0 := extractBTreeSlice r0 B.nSlice s.mem
  have hr0_val := valid_whpBTreeSliceRef henv (by
    have := (large_bounds_lt_n_max hth).1
    omega : 0 < 3 * numBucketsWhp n_max)
  have ha0 : r0.rdHdr s.mem r0.hdrIdx ≤ B.nSlice := by
    have hlt := (hv₀.alloc_and_height_lt hth hins₀).1
    change sl0.alloc + hMaxBTree + 4 < B.nSlice at hlt
    change sl0.alloc ≤ B.nSlice
    omega
  have hr0_fp : r0.fpBits = fpBitsWhp n_max := by
    dsimp only [r0, whpBTreeSliceRef]
    exact wp_large_fpBits hth
  have hr0_wv : r0.wValLane = valLaneBitsWhp n_max := by
    dsimp only [r0, whpBTreeSliceRef]
    exact wp_large_wVal hth
  have hr0_t : r0.tMin = tMinWhp n_max := by
    dsimp only [r0, whpBTreeSliceRef]
    exact wp_large_tMin hth
  have hr0_nb : r0.nodeBase = 0 := Nat.zero_mul _
  have hr2_nb : r2.nodeBase = 2 * B.nSlice := by
    dsimp only [r2, B, whpBTreeSliceRef, whpBTreePoolBounds]
    rw [wp_large_nSlice hth]
  have hr0_rep : r0.MemRep B.nSlice sl0 s.mem := extractBTreeSlice_memRep ha0
  have hr0_sl : BTreeSliceValid r0.fpBits r0.wValLane r0.tMin sl0 mf₀ := by
    rw [hr0_fp, hr0_wv, hr0_t]
    exact (toBTreeSliceValid hth hins₀ hv₀).2
  have hq' : q < 2 ^ r0.fpBits := hr0_fp ▸ hq
  have hv' : val < 2 ^ r0.wValLane := hr0_wv ▸ hval
  obtain ⟨_, _, _, hrep0', hnef0, hhef0, _⟩ :=
    btreeInsertLayoutProg_spec hr0_val hr0_rep hr0_sl ha_ext hq' hv' (s := s)
  refine ⟨rfl, rfl, ?_, by rw [hr2_nb],
    sosa_insert_slice0_other_slice hth hr0_nb hr2_nb hrep0' hnef0 hhef0 hrep₂, ?_⟩
  · rw [hr0_nb]
    simp
  refine hrep0'.extract_eq hr0_val.hnodeRange hnef0 fun u hu => ?_
  have halloc_val : sl0.alloc + 1 < 2 ^ r0.wValLane := by
    have h1 : sl0.alloc + hMaxBTree + 2 ≤ B.nSlice := ha_ext
    have h2 : B.nSlice < 2 ^ r0.wValLane := hr0_val.hnSliceVal
    omega
  rw [btreeInsert_nodes_eq_of_ge_alloc (Nat.le_trans (by decide) hr0_val.htMin) hr0_val.hkeyCap
    halloc_val hq' hr0_sl hu]
  rfl

/-! ## 2. SODA 2-slice `FramedTriple` + `RWConfined` framing -/

theorem soda_two_slice_update_framedTriple
    {r0 r1 : BTreeSliceRef} {B : BTreePoolBounds} {w N1 q newVal : ℕ}
    {sl0 sl1 : BTreeSlice} {mf0 : ℕ → Option ℕ} {s : Memory.State}
    (hoff : r1.toBTreeArrayOffsets = r0.toBTreeArrayOffsets)
    (hwid : r1.toBTreeWordWidths = r0.toBTreeWordWidths)
    (hhdr0 : r0.hdrIdx = 2 * 0) (hhdr1 : r1.hdrIdx = 2 * 1)
    (hnb0 : r0.nodeBase = 0 * B.nSlice) (hnb1 : r1.nodeBase = 1 * B.nSlice)
    (hcap : B.hdrCap = 2 * N1) (htot : B.totalNodes = N1 * B.nSlice) (hN1 : 2 ≤ N1)
    (hhb : r0.hdrBits = r0.wValLane)
    (hv0 : r0.Valid B w) (hwf : Memory.WellFormed w s) (hfr : r0.inFrontier B s.frontier)
    (hrep0 : r0.MemRep B.nSlice sl0 s.mem) (hrep1 : r1.MemRep B.nSlice sl1 s.mem)
    (hval0 : BTreeSliceValid r0.fpBits r0.wValLane r0.tMin sl0 mf0)
    (hq : q < 2 ^ r0.fpBits) (hval : newVal < 2 ^ r0.wValLane) :
    Memory.RWConfined (r0.ownedSet B) (r0.nodeOwnedSet B) s
      (btreeUpdateLayoutProg ((r0, q), newVal)) ∧
    Memory.FramedTriple w s (btreeUpdateLayoutProg ((r0, q), newVal)) 274 (r0.nodeOwnedSet B)
      fun _ t =>
        r0.MemRep B.nSlice (btreeUpdate r0.fpBits r0.wValLane r0.tMin sl0 q newVal) t.mem ∧
        r1.MemRep B.nSlice sl1 t.mem ∧
        Memory.WellFormed w t := by
  have _ := hhb
  obtain ⟨_, _, hrw, _, _, _⟩ := btreeUpdateLayoutProg_spec hv0 hrep0 hval0 hq hval (s := s)
  have hft := framedTriple_btreeUpdateLayout hv0 hwf hfr hrep0 hval0 hq hval
  refine ⟨hrw, Triple.mono hft le_rfl ?_⟩
  rintro _ t ⟨hmod, hrep0', hnef0, hwf'⟩
  refine ⟨hmod, hrep0', ?_, hwf'⟩
  have hhef0 : r0.HdrEntryFrame B true s.mem t.mem := by
    intro i hi _ _
    have hdisj0 := hv0.hdisj0
    have hdisj1 := hv0.hdisj1
    have hdisj2 := hv0.hdisj2
    have hhdr_end := hv0.hdr_end_le.trans hfr
    have hmem_t : ∀ a ∈ r0.seg r0.offHdr B.hdrCap r0.hdrBits, t.mem a = s.mem a := by
      intro a ha
      simp only [BTreeSliceRef.seg, Set.mem_Ico] at ha
      have ha_fr : a < s.frontier := by omega
      have ha_no : a ∉ r0.nodeOwnedSet B := by
        simp only [BTreeSliceRef.nodeOwnedSet, BTreeSliceRef.seg, Set.mem_union, Set.mem_Ico]
        omega
      exact hmod.2 a ha_fr ha_no
    exact readPacked_congr hv0.w_pos (hidx := hi) hmem_t
  have hrep1' := other_slice_memRep (r := r0) (r' := r1) (B := B) (tR := true) (bd := sl0.alloc)
    hoff hwid (by omega) (by omega) (fun _ => by omega) (by nlinarith)
    (Or.inr (by
      have := hrep0.1
      omega)) hhef0 hnef0 hrep1
  exact hrep1'

/-! ## 3. `RealizesBounded.exact` composition over all four layout primitives -/

private def layoutFourOpsProg : (BTreeSliceRef × (ℕ × ℕ)) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((r, (q, val)), newVal) => do
    btreeUpdateLayoutProg ((r, q), newVal)
    let hit ← btreeLookupLayoutProg (r, q)
    btreeDeleteLayoutProg (r, q)
    btreeInsertLayoutProg ((r, q), val)
    pure hit

private def LayoutFourOpsPre (w : ℕ) :
    (BTreeSliceRef × (ℕ × ℕ)) × ℕ → Memory.State → Prop
  | ((r, (q, val)), newVal), s =>
    ∃ B sl mf,
      r.Valid B w ∧
      r.MemRep B.nSlice sl s.mem ∧
      BTreeSliceValid r.fpBits r.wValLane r.tMin sl mf ∧
      sl.alloc + hMaxBTree + 2 ≤ B.nSlice ∧
      q < 2 ^ r.fpBits ∧
      val < 2 ^ r.wValLane ∧
      newVal < 2 ^ r.wValLane

private theorem btreeSliceValid_update {r : BTreeSliceRef} {B : BTreePoolBounds} {w q newVal : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} (hv : r.Valid B w)
    (hvalid : BTreeSliceValid r.fpBits r.wValLane r.tMin sl mf)
    (hq : q < 2 ^ r.fpBits) (hval : newVal < 2 ^ r.wValLane) :
    let sl' := btreeUpdate r.fpBits r.wValLane r.tMin sl q newVal
    let mf' := if (mf q).isSome then Function.update mf q (some newVal) else mf
    BTreeSliceValid r.fpBits r.wValLane r.tMin sl' mf' ∧ sl'.alloc = sl.alloc := by
  have ht3 := hv.htMin
  rcases hvalid with ⟨ha0, rfl⟩ | ⟨ha1, T, hrt, hht, hT⟩
  · refine ⟨Or.inl ⟨by simp [btreeUpdate, ha0], ?_⟩, by simp [btreeUpdate, ha0]⟩
    simp
  · obtain ⟨hal, T', hrt', hht', _, hT'⟩ := btreeUpdate_subtree_spec (by omega) hv.hkeyCap
      ha1 hrt hT hht.le hq hval
    exact ⟨Or.inr ⟨hal ▸ ha1, T', hrt', hht' ▸ hht, hT'⟩, hal⟩

private theorem btreeSliceValid_delete {r : BTreeSliceRef} {B : BTreePoolBounds} {w q : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} (hv : r.Valid B w)
    (hvalid : BTreeSliceValid r.fpBits r.wValLane r.tMin sl mf) (hq : q < 2 ^ r.fpBits) :
    let sl' := btreeDelete r.fpBits r.wValLane r.tMin sl q
    BTreeSliceValid r.fpBits r.wValLane r.tMin sl' (Function.update mf q none) ∧
    sl'.alloc = sl.alloc := by
  have ht3 := hv.htMin
  rcases hvalid with ⟨ha0, rfl⟩ | ⟨ha1, T, hrt, hht, hT⟩
  · refine ⟨Or.inl ⟨by simp [btreeDelete, ha0], ?_⟩, by simp [btreeDelete, ha0]⟩
    funext k
    by_cases hk : k = q
    · simp [hk]
    · simp [hk]
  · obtain ⟨hal, T', hrt', hht', _, hT'⟩ := btreeDelete_subtree_spec (by omega) hv.hkeyCap
      ha1 hrt hT hht.le hq
    exact ⟨Or.inr ⟨hal ▸ ha1, T', hrt', hht' ▸ hht, hT'⟩, hal⟩

private theorem realizesBounded_layoutFourOps :
    RealizesBounded .exact layoutFourOpsProg
      (encode (α := (BTreeSliceRef × (ℕ × ℕ)) × ℕ)) (encode (α := ℕ × ℕ))
      LayoutFourOpsPre (fun _ _ => 0) := by
  unfold layoutFourOpsProg
  realize [realizesBounded_btreeUpdateLayout, realizesBounded_btreeLookupLayout,
    realizesBounded_btreeDeleteLayout, realizesBounded_btreeInsertLayout]
  all_goals
    rcases d with ⟨⟨r, ⟨q, val⟩⟩, newVal⟩
    obtain ⟨B, sl, mf, hv, hrep, hvalid, halloc, hq, hval, hnewVal⟩ := h
    obtain ⟨_, _, _, hrep1, _, _⟩ :=
      btreeUpdateLayoutProg_spec hv hrep hvalid hq hnewVal (s := s)
    obtain ⟨hvalid1, hal1⟩ := btreeSliceValid_update hv hvalid hq hnewVal
    set s1 := (Memory.spec 0).clientState s (btreeUpdateLayoutProg ((r, q), newVal))
    set sl1 := btreeUpdate r.fpBits r.wValLane r.tMin sl q newVal
    obtain ⟨hst2, _, _, _⟩ := btreeLookupLayoutProg_spec hv hrep1 hvalid1 hq (s := s1)
    set s2 := (Memory.spec 0).clientState s1 (btreeLookupLayoutProg (r, q))
    have hrep2 : r.MemRep B.nSlice sl1 s2.mem := by rwa [hst2]
    obtain ⟨_, _, _, hrep3, _, _⟩ := btreeDeleteLayoutProg_spec hv hrep2 hvalid1 hq (s := s2)
    obtain ⟨hvalid3, hal3⟩ := btreeSliceValid_delete hv hvalid1 hq
    first
    | exact ⟨B, sl, mf, hv, hrep, hvalid, hq, hnewVal⟩
    | exact ⟨B, sl1, _, hv, hrep1, hvalid1, hq⟩
    | exact ⟨B, sl1, _, hv, hrep2, hvalid1, hq⟩
    | exact ⟨B, _, _, hv, hrep3, hvalid3, by omega, hq, hval⟩

end CslibFrontierTests.DataStructure.WordRAM.SuccinctWhpBTreeProg
