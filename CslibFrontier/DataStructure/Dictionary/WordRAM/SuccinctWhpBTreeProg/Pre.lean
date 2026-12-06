/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg.Layout

/-!
# Shared Preconditions for SWAR Top-Down B+-Tree `Memory.Prog` Operations

Defines the parameter-free input/state preconditions `BTreeQueryGenPre` (for read/delete queries)
and `BTreeModGenPre` (for key-value update and proactive-split insertion).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.BTreeQueryGenPre`: shared precondition for
  `btreeLookupGenProg` and `btreeDeleteGenProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.BTreeModGenPre`: shared precondition for
  `btreeUpdateGenProg` and `btreeInsertGenProg`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctWhp

/-- Shared precondition for `btreeLookupGenProg` and `btreeDeleteGenProg`
(`d = (((cp, base), sIdx), q)`). -/
@[expose] def BTreeQueryGenPre (w : ℕ) :
    ((WhpCoreParams × ℕ) × ℕ) × ℕ → Memory.State → Prop
  | (((cp, base), sIdx), q), s =>
    ∃ c U V w₀ n_max insCount sl mapFn,
      WhpLargeEnv c U V w₀ n_max w base ∧
      cp = mkWhpCoreParams c U V w₀ n_max ∧
      sIdx < 3 * numBucketsWhp n_max ∧
      insCount ≤ 8 * (slabScale n_max) ^ 12 ∧
      BTreeSliceMemRep base c U V w₀ n_max sIdx sl s.mem ∧
      ValidWhpSlice n_max insCount sl mapFn ∧
      q < 2 ^ fpBitsWhp n_max

/-- Precondition for `btreeUpdateGenProg` and `btreeInsertGenProg`
(`d = ((((cp, base), sIdx), q), val)`). -/
@[expose] def BTreeModGenPre (w : ℕ) :
    (((WhpCoreParams × ℕ) × ℕ) × ℕ) × ℕ → Memory.State → Prop
  | ((((cp, base), sIdx), q), val), s =>
    ∃ c U V w₀ n_max insCount sl mapFn,
      WhpLargeEnv c U V w₀ n_max w base ∧
      cp = mkWhpCoreParams c U V w₀ n_max ∧
      sIdx < 3 * numBucketsWhp n_max ∧
      insCount ≤ 8 * (slabScale n_max) ^ 12 ∧
      BTreeSliceMemRep base c U V w₀ n_max sIdx sl s.mem ∧
      ValidWhpSlice n_max insCount sl mapFn ∧
      q < 2 ^ fpBitsWhp n_max ∧
      val < 2 ^ valLaneBitsWhp n_max

/-- Layout-parameterized precondition for `btreeLookupLayoutProg`, `btreeDeleteLayoutProg`, and
`btreeLocateHitLayoutProg` (`d = (r, q)`). -/
@[expose] def BTreeLayoutQueryPre (w : ℕ) : BTreeSliceRef × ℕ → Memory.State → Prop
  | (r, q), s =>
    ∃ B sl mf,
      r.Valid B w ∧
      r.MemRep B.nSlice sl s.mem ∧
      BTreeSliceValid r.fpBits r.wValLane r.tMin sl mf ∧
      q < 2 ^ r.fpBits

/-- Layout-parameterized precondition for `btreeUpdateLayoutProg` (`d = ((r, q), v)`). -/
@[expose] def BTreeLayoutUpdatePre (w : ℕ) : (BTreeSliceRef × ℕ) × ℕ → Memory.State → Prop
  | ((r, q), v), s =>
    ∃ B sl mf,
      r.Valid B w ∧
      r.MemRep B.nSlice sl s.mem ∧
      BTreeSliceValid r.fpBits r.wValLane r.tMin sl mf ∧
      q < 2 ^ r.fpBits ∧
      v < 2 ^ r.wValLane

/-- Layout-parameterized precondition for `btreeInsertLayoutProg` (`d = ((r, q), v)`). -/
@[expose] def BTreeLayoutInsertPre (w : ℕ) : (BTreeSliceRef × ℕ) × ℕ → Memory.State → Prop
  | ((r, q), v), s =>
    ∃ B sl mf,
      r.Valid B w ∧
      r.MemRep B.nSlice sl s.mem ∧
      BTreeSliceValid r.fpBits r.wValLane r.tMin sl mf ∧
      sl.alloc + hMaxBTree + 2 ≤ B.nSlice ∧
      q < 2 ^ r.fpBits ∧
      v < 2 ^ r.wValLane

theorem BTreeQueryGenPre.toLayout {w : ℕ} {cp : WhpCoreParams} {base sIdx q : ℕ}
    {s : Memory.State} (h : BTreeQueryGenPre w (((cp, base), sIdx), q) s) :
    WhpLargeEnvGen w cp base ∧ sIdx < 3 * wpM cp ∧
      BTreeLayoutQueryPre w (whpBTreeSliceRef cp base sIdx, q) s := by
  obtain ⟨c, U, V, w₀, n_max, insCount, sl, mf, henv, rfl, hsIdx, hins, hrep, hv, hq⟩ := h
  rcases henv.2.2.1 with rfl
  have hth := henv.2.2.2.1
  have hvalid := (toBTreeSliceValid hth hins hv).2
  have hmem := (whpBTreeSliceRef_memRep_iff (base := base) (U := U) (V := V) (w := w)
    (sIdx := sIdx) (sl := sl) (m := s.mem) hth).mp hrep
  refine ⟨⟨c, U, V, w, n_max, henv, rfl⟩, ?_,
    whpBTreePoolBounds n_max, sl, mf, valid_whpBTreeSliceRef henv hsIdx, hmem,
    by simpa only [whpBTreeSliceRef, wp_large_fpBits hth, wp_large_wVal hth, wp_large_tMin hth]
      using hvalid,
    ?_⟩
  · rw [wp_large_M hth]
    exact hsIdx
  · simpa only [whpBTreeSliceRef, wp_large_fpBits hth] using hq

theorem BTreeModGenPre.toLayoutUpdate {w : ℕ} {cp : WhpCoreParams} {base sIdx q val : ℕ}
    {s : Memory.State} (h : BTreeModGenPre w ((((cp, base), sIdx), q), val) s) :
    WhpLargeEnvGen w cp base ∧ sIdx < 3 * wpM cp ∧
      BTreeLayoutUpdatePre w ((whpBTreeSliceRef cp base sIdx, q), val) s := by
  obtain ⟨c, U, V, w₀, n_max, insCount, sl, mf, henv, rfl, hsIdx, hins, hrep, hv, hq, hval⟩ := h
  rcases henv.2.2.1 with rfl
  have hth := henv.2.2.2.1
  have hvalid := (toBTreeSliceValid hth hins hv).2
  have hmem := (whpBTreeSliceRef_memRep_iff (base := base) (U := U) (V := V) (w := w)
    (sIdx := sIdx) (sl := sl) (m := s.mem) hth).mp hrep
  refine ⟨⟨c, U, V, w, n_max, henv, rfl⟩, ?_,
    whpBTreePoolBounds n_max, sl, mf, valid_whpBTreeSliceRef henv hsIdx, hmem,
    by simpa only [whpBTreeSliceRef, wp_large_fpBits hth, wp_large_wVal hth, wp_large_tMin hth]
      using hvalid,
    ?_, ?_⟩
  · rw [wp_large_M hth]
    exact hsIdx
  · simpa only [whpBTreeSliceRef, wp_large_fpBits hth] using hq
  · simpa only [whpBTreeSliceRef, wp_large_wVal hth] using hval

theorem BTreeModGenPre.toLayoutInsert {w : ℕ} {cp : WhpCoreParams} {base sIdx q val : ℕ}
    {s : Memory.State} (h : BTreeModGenPre w ((((cp, base), sIdx), q), val) s) :
    WhpLargeEnvGen w cp base ∧ sIdx < 3 * wpM cp ∧
      BTreeLayoutInsertPre w ((whpBTreeSliceRef cp base sIdx, q), val) s := by
  obtain ⟨c, U, V, w₀, n_max, insCount, sl, mf, henv, rfl, hsIdx, hins, hrep, hv, hq, hval⟩ := h
  rcases henv.2.2.1 with rfl
  have hth := henv.2.2.2.1
  obtain ⟨halloc_lt, hvalid⟩ := toBTreeSliceValid hth hins hv
  have hmem := (whpBTreeSliceRef_memRep_iff (base := base) (U := U) (V := V) (w := w)
    (sIdx := sIdx) (sl := sl) (m := s.mem) hth).mp hrep
  refine ⟨⟨c, U, V, w, n_max, henv, rfl⟩, ?_,
    whpBTreePoolBounds n_max, sl, mf, valid_whpBTreeSliceRef henv hsIdx, hmem,
    by simpa only [whpBTreeSliceRef, wp_large_fpBits hth, wp_large_wVal hth, wp_large_tMin hth]
      using hvalid,
    ?_, ?_, ?_⟩
  · rw [wp_large_M hth]
    exact hsIdx
  · dsimp [whpBTreePoolBounds]
    omega
  · simpa only [whpBTreeSliceRef, wp_large_fpBits hth] using hq
  · simpa only [whpBTreeSliceRef, wp_large_wVal hth] using hval

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
