/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg.Layout
import CslibFrontier.Computability.WordRAM.Realization.LoopCongr
import CslibFrontier.Tactic.ValidProg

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

open Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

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
  obtain ⟨hr_val, hr_rep, hr_sl, hq', _⟩ := whpBTreeSlice_gen_setup henv hsIdx hins hv hrep hq
  refine ⟨⟨c, U, V, w, n_max, henv, rfl⟩, ?_,
    whpBTreePoolBounds n_max, sl, mf, hr_val, hr_rep, hr_sl, hq'⟩
  rw [wp_large_M hth]
  exact hsIdx

theorem BTreeModGenPre.toLayoutUpdate {w : ℕ} {cp : WhpCoreParams} {base sIdx q val : ℕ}
    {s : Memory.State} (h : BTreeModGenPre w ((((cp, base), sIdx), q), val) s) :
    WhpLargeEnvGen w cp base ∧ sIdx < 3 * wpM cp ∧
      BTreeLayoutUpdatePre w ((whpBTreeSliceRef cp base sIdx, q), val) s := by
  obtain ⟨c, U, V, w₀, n_max, insCount, sl, mf, henv, rfl, hsIdx, hins, hrep, hv, hq, hval⟩ := h
  rcases henv.2.2.1 with rfl
  have hth := henv.2.2.2.1
  obtain ⟨hr_val, hr_rep, hr_sl, hq', _⟩ := whpBTreeSlice_gen_setup henv hsIdx hins hv hrep hq
  refine ⟨⟨c, U, V, w, n_max, henv, rfl⟩, ?_,
    whpBTreePoolBounds n_max, sl, mf, hr_val, hr_rep, hr_sl, hq', ?_⟩
  · rw [wp_large_M hth]
    exact hsIdx
  · simpa only [whpBTreeSliceRef, wp_large_wVal hth] using hval

theorem BTreeModGenPre.toLayoutInsert {w : ℕ} {cp : WhpCoreParams} {base sIdx q val : ℕ}
    {s : Memory.State} (h : BTreeModGenPre w ((((cp, base), sIdx), q), val) s) :
    WhpLargeEnvGen w cp base ∧ sIdx < 3 * wpM cp ∧
      BTreeLayoutInsertPre w ((whpBTreeSliceRef cp base sIdx, q), val) s := by
  obtain ⟨c, U, V, w₀, n_max, insCount, sl, mf, henv, rfl, hsIdx, hins, hrep, hv, hq, hval⟩ := h
  rcases henv.2.2.1 with rfl
  have hth := henv.2.2.2.1
  have halloc_lt := (toBTreeSliceValid hth hins hv).1
  obtain ⟨hr_val, hr_rep, hr_sl, hq', _⟩ := whpBTreeSlice_gen_setup henv hsIdx hins hv hrep hq
  refine ⟨⟨c, U, V, w, n_max, henv, rfl⟩, ?_,
    whpBTreePoolBounds n_max, sl, mf, hr_val, hr_rep, hr_sl, ?_, hq', ?_⟩
  · rw [wp_large_M hth]
    exact hsIdx
  · dsimp [whpBTreePoolBounds]
    omega
  · simpa only [whpBTreeSliceRef, wp_large_wVal hth] using hval

/-- Combined refinement, cost, confinement, frame, and valid-history/well-formedness theorem for a
read-only locate phase `locProg` followed by either `pure ()` (leaving `sl` unchanged) or an
in-place single-node write `writeBTreeNodeLayoutProg ((r, leafIdx), nd')`. -/
theorem btreeLocateOptWrite_spec {α : Type} {r : BTreeSliceRef} {B : BTreePoolBounds}
    {w : ℕ} {sl sl' : BTreeSlice} {s : Memory.State}
    {locProg : Memory.Prog α} {k : α → Memory.Prog Unit}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (hrw : Memory.RWConfined (r.ownedSet B) ∅ s locProg)
    (hbranch :
      (k ((Memory.spec 0).clientResult s locProg) = pure () ∧ sl' = sl) ∨
      ∃ leafIdx nd',
        k ((Memory.spec 0).clientResult s locProg) = writeBTreeNodeLayoutProg ((r, leafIdx), nd') ∧
        leafIdx < sl.alloc ∧
        nd'.metaWord < 2 ^ r.wMeta ∧ nd'.keysWord < 2 ^ r.wKeys ∧ nd'.valsWord < 2 ^ r.wVals ∧
        sl' = { sl with nodes := Function.update sl.nodes leafIdx nd' }) :
    let prog := locProg >>= k
    let s' := (Memory.spec 0).clientState s prog
    s'.frontier = s.frontier ∧
    memoryCost prog s ≤ memoryCost locProg s + 12 ∧
    Memory.RWConfined (r.ownedSet B) (r.nodeOwnedSet B) s prog ∧
    r.MemRep B.nSlice sl' s'.mem ∧
    r.NodeEntryFrame B sl.alloc s.mem s'.mem ∧
    (∀ a, a ∉ r.nodeOwnedSet B → s'.mem a = s.mem a) ∧
    (Memory.WellFormed w s → r.inFrontier B s.frontier →
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
      Memory.WellFormed w s') := by
  have hst : (Memory.spec 0).clientState s locProg = s := hrw.clientState_eq_of_empty (w := 0)
  rcases hbranch with ⟨hk, hsl'⟩ | ⟨leafIdx, nd', hk, hleaf_lt, hm_lt, hk_lt, hv_lt, hsl'⟩
  · subst hsl'
    have hs'_eq : (Memory.spec 0).clientState s (locProg >>= k) = s := by
      rw [StateTransitionSpec.clientState_bind, hst, hk]
      rfl
    have hmc' : memoryCost (locProg >>= k) s ≤ memoryCost locProg s + 12 := by
      prog_cost [hst, hk]
    have hrw' : Memory.RWConfined (r.ownedSet B) (r.nodeOwnedSet B) s (locProg >>= k) :=
      Memory.RWConfined.bind_same (hrw.mono Set.Subset.rfl (Set.empty_subset _)) (by
        rw [hst, hk]
        exact Memory.RWConfined.pure _)
    refine ⟨congrArg Memory.State.frontier hs'_eq, hmc', hrw', hs'_eq.symm ▸ hrep, ?_,
      fun a _ => congrArg (fun t => t.mem a) hs'_eq, fun hwf hfr => ?_⟩
    · rw [hs'_eq]
      exact BTreeSliceRef.NodeEntryFrame.refl r B _ s.mem
    · refine ⟨(validHistory_bind' w _ _ _).mpr
        ⟨Memory.rwConfined_readOnly_validHistory hrw (hv.ownedSet_lt_frontier hfr), ?_⟩,
        hs'_eq.symm ▸ hwf⟩
      rw [hst, hk]
      exact trivial
  · subst hsl'
    have hs'_eq : (Memory.spec 0).clientState s (locProg >>= k) =
        (Memory.spec 0).clientState s (writeBTreeNodeLayoutProg ((r, leafIdx), nd')) := by
      rw [StateTransitionSpec.clientState_bind, hst, hk]
    have hmc' : memoryCost (locProg >>= k) s ≤ memoryCost locProg s + 12 := by
      prog_cost [hst, hk, memoryCost_writeBTreeNodeLayout]
    have hrw' : Memory.RWConfined (r.ownedSet B) (r.nodeOwnedSet B) s (locProg >>= k) :=
      Memory.RWConfined.bind_same (hrw.mono Set.Subset.rfl (Set.empty_subset _)) (by
        rw [hst, hk]
        exact (rwConfined_writeBTreeNodeLayout hv.w_pos (hleaf_lt.trans_le hrep.1)
          hv.hnodeRange).mono Set.subset_union_right Set.Subset.rfl)
    obtain ⟨hfr, hrep', hnef, hout⟩ :=
      writeBTreeNodeLayout_inPlace_memRep hv hrep hleaf_lt hm_lt hk_lt hv_lt (s := s)
    refine ⟨hs'_eq.symm ▸ hfr, hmc', hrw', hs'_eq.symm ▸ hrep', hs'_eq.symm ▸ hnef,
      fun a ha => hs'_eq.symm ▸ hout a ha, fun hwf hfr' => ?_⟩
    obtain ⟨_, _, hvh_w, hwf_w, _⟩ := writeBTreeNodeLayoutProg_spec hv hwf hfr'
      (hleaf_lt.trans_le hrep.1) hm_lt hk_lt hv_lt (s := s)
    refine ⟨(validHistory_bind' w _ _ _).mpr
      ⟨Memory.rwConfined_readOnly_validHistory hrw (hv.ownedSet_lt_frontier hfr'), ?_⟩,
      hs'_eq.symm ▸ hwf_w⟩
    rw [hst, hk]
    exact hvh_w

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
