/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg.Pre
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Computability.WordRAM.Realization.LoopFrame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg.LocateHit
import CslibFrontier.Tactic.Realize

/-!
# Certified SWAR B+-Tree Lookup (`btreeLookupLayoutProg`, `btreeLookupGenProg`)

Layout-parameterized and static-`SuccinctWhp` `Memory.Prog` implementations, `O(1)`
specifications, `Memory.RWConfined`/`Memory.FramedTriple` frames, and `RealizesBounded .exact`
certificates for `btreeLookup`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.btreeLookupLayoutProg`:
  layout-parameterized `Memory.Prog` implementation of `btreeLookup`.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.btreeLookupGenProg`:
  parameter-free `SuccinctWhp` `Memory.Prog` wrapper for `btreeLookup`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.btreeLookupLayoutProg_spec`,
  `framedTriple_btreeLookupLayout`, `realizesBounded_btreeLookupLayout`: layout-level exact
  refinement, `memoryCost ≤ 262`, confinement, and `RealizesBounded .exact`.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.btreeLookupGenProg_spec`,
  `realizesBounded_btreeLookupGen`, `realizes_btreeLookupGen`: backward-compatible static
  `SuccinctWhp` specification and realization certificates.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Finset
open scoped BigOperators
open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.StateTransitionSpec (clientState_bind clientResult_bind)
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

/-- Layout-parameterized `btreeLookup` (`d = (r, q)`), returning `(1, val)` on hit or `(0, 0)` on
miss. -/
@[irreducible] def btreeLookupLayoutProg : BTreeSliceRef × ℕ → Memory.Prog (ℕ × ℕ)
  | (r, q) => do
    let loc ← btreeLocateHitLayoutProg (r, q)
    let (hitFlag, rest) := loc
    let ((_, rank), nd) := rest
    let z0 ← pure 0
    if hitFlag = z0 then
      pure (z0, z0)
    else do
      let v_r ← laneGetGenProg ((r.wValLane, nd.valsWord), rank)
      let z1 ← pure 1
      pure (z1, v_r)

theorem btreeLookupLayoutProg_spec {r : BTreeSliceRef} {B : BTreePoolBounds} {w q : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (hvalid : BTreeSliceValid r.fpBits r.wValLane r.tMin sl mf) (hq : q < 2 ^ r.fpBits) :
    let prog := btreeLookupLayoutProg (r, q)
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog =
      (match mf q with | some v => (1, v) | none => (0, 0)) ∧
    memoryCost prog s ≤ 262 ∧
    Memory.RWConfined (r.ownedSet B) ∅ s prog := by
  obtain ⟨hst, hmc, hrw, hres⟩ := btreeLocateHitLayoutProg_spec hv hrep hvalid hq (s := s)
  rcases hres with ⟨hres0, hmap0, _, _⟩ |
      ⟨leafIdx, rank, hres1, _, _, _, _, _, _, _, hmap1, _, _⟩
  · have hrw' : Memory.RWConfined (r.ownedSet B) ∅ s (btreeLookupLayoutProg (r, q)) := by
      unfold btreeLookupLayoutProg
      refine Memory.RWConfined.bind_same hrw ?_
      rw [hst, hres0]
      exact Memory.RWConfined.pure _
    refine ⟨hrw'.clientState_eq_of_empty (w := 0), ?_, ?_, hrw'⟩
    · unfold btreeLookupLayoutProg
      rw [clientResult_bind, hst, hres0, hmap0]
      rfl
    · unfold btreeLookupLayoutProg
      rw [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, hst, hres0]
      simpa [memoryCost_pure] using hmc
  · have hrw' : Memory.RWConfined (r.ownedSet B) ∅ s (btreeLookupLayoutProg (r, q)) := by
      unfold btreeLookupLayoutProg
      refine Memory.RWConfined.bind_same hrw ?_
      rw [hst, hres1]
      simp only [pure_bind]
      rw [ite_eq_right Nat.one_ne_zero]
      exact Memory.RWConfined.bind_same (rwConfined_laneGetGenProg _ _ _ _)
        (Memory.RWConfined.pure _)
    refine ⟨hrw'.clientState_eq_of_empty (w := 0), ?_, ?_, hrw'⟩
    · unfold btreeLookupLayoutProg
      rw [clientResult_bind, hst, hres1, hmap1]
      simp [laneGetGenProg_eq_pure, StateTransitionSpec.clientResult_pure (D := Memory.spec 0)]
    · unfold btreeLookupLayoutProg
      rw [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, hst, hres1]
      simpa [laneGetGenProg_eq_pure, memoryCost_pure] using hmc

theorem framedTriple_btreeLookupLayout {r : BTreeSliceRef} {B : BTreePoolBounds} {w q : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hfr : r.inFrontier B s.frontier) (hrep : r.MemRep B.nSlice sl s.mem)
    (hvalid : BTreeSliceValid r.fpBits r.wValLane r.tMin sl mf) (hq : q < 2 ^ r.fpBits) :
    Memory.FramedTriple w s (btreeLookupLayoutProg (r, q)) 262 ∅
      fun res t => res = (match mf q with | some v => (1, v) | none => (0, 0)) ∧ t = s := by
  obtain ⟨hst, hres, hmc, hrw⟩ := btreeLookupLayoutProg_spec hv hrep hvalid hq
  refine framedTriple_iff_realization.mpr
    ⟨Memory.rwConfined_readOnly_validHistory hrw (hv.ownedSet_lt_frontier hfr),
     hmc, ?_, hres, hst⟩
  rw [hst]
  exact Memory.Modifies.refl ∅ s

theorem realizesBounded_btreeLookupLayout :
    RealizesBounded .exact btreeLookupLayoutProg
      (encode (α := BTreeSliceRef × ℕ)) (encode (α := ℕ × ℕ))
      BTreeLayoutQueryPre (fun _ _ => 0) := by
  unfold btreeLookupLayoutProg
  realize [realizesBounded_btreeLocateHitLayout, realizesBounded_laneGetGen]
  all_goals
    rcases d with ⟨r, q⟩
    dsimp only [BTreeLayoutQueryPre] at h
    obtain ⟨B, sl, mf, hv, hrep, hvalid, hq⟩ := h
    rcases hv.hwEq with rfl
    have hw := hv.w_pos
    try first
      | exact Nat.one_lt_two_pow hw.ne'
      | exact ⟨B, sl, mf, hv, hrep, hvalid, hq⟩
  · have h2v := hv.h2val
    have ht := hv.htMin
    nlinarith
  · obtain ⟨_, _, _, hres⟩ := btreeLocateHitLayoutProg_spec hv hrep hvalid hq (s := s)
    rcases hres with ⟨hres0, _⟩ | ⟨leafIdx, rank, hres1, _, hrc, hcnt_le, _⟩
    · simp_all
    · simp only [hres1] at *
      exact ((Nat.mul_le_mul_right _ (hrc.le.trans (by omega : metaCount _ ≤ 2 * r.tMin))).trans_lt
        hv.h2val).trans Nat.lt_two_pow_self

/-- Parameter-free `btreeLookup` (`d = (((cp, base), sIdx), q)`), returning `(1, val)` on hit or
`(0, 0)` on miss. -/
@[irreducible] def btreeLookupGenProg :
    ((WhpCoreParams × ℕ) × ℕ) × ℕ → Memory.Prog (ℕ × ℕ)
  | (((cp, base), sIdx), q) => do
    let r ← whpBTreeSliceRefProg ((cp, base), sIdx)
    btreeLookupLayoutProg (r, q)

theorem btreeLookupGenProg_spec {c U V w n_max base sIdx insCount q : ℕ}
    {sl : BTreeSlice} {mapFn : ℕ → Option ℕ} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hsIdx : sIdx < 3 * numBucketsWhp n_max)
    (hins : insCount ≤ 8 * (slabScale n_max) ^ 12)
    (hrep : BTreeSliceMemRep base c U V w n_max sIdx sl s.mem)
    (hv : ValidWhpSlice n_max insCount sl mapFn)
    (hq : q < 2 ^ fpBitsWhp n_max) :
    let prog := btreeLookupGenProg (((mkWhpCoreParams c U V w n_max, base), sIdx), q)
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog =
      (match mapFn q with | some v => (1, v) | none => (0, 0)) ∧
    memoryCost prog s ≤ 262 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  have hth := henv.2.2.2.1
  let r := whpBTreeSliceRef (mkWhpCoreParams c U V w n_max) base sIdx
  have hr_val := valid_whpBTreeSliceRef henv hsIdx
  have hr_rep := (whpBTreeSliceRef_memRep_iff (base := base) (U := U) (V := V) (w := w)
    (sIdx := sIdx) (sl := sl) (m := s.mem) hth).mp hrep
  have hr_sl := (toBTreeSliceValid hth hins hv).2
  have hq' : q < 2 ^ r.fpBits := by simpa only [r, whpBTreeSliceRef, wp_large_fpBits hth] using hq
  have hval' : BTreeSliceValid r.fpBits r.wValLane r.tMin sl mapFn := by
    simpa only [r, whpBTreeSliceRef, wp_large_fpBits hth, wp_large_wVal hth,
      wp_large_tMin hth] using hr_sl
  obtain ⟨hst, hres, hmc, hrw⟩ := btreeLookupLayoutProg_spec hr_val hr_rep hval' hq' (s := s)
  unfold btreeLookupGenProg
  dsimp only
  rw [whpBTreeSliceRefProg_eq_pure, pure_bind]
  refine ⟨hst, hres, hmc, fun ⟨_, hf⟩ => ?_⟩
  have hend : r.endAddr (whpBTreePoolBounds n_max) ≤ base + largeSpaceWhp c U V w n_max := by
    have := (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.2.2.2.2.2.2.2.2.1
    dsimp [r, BTreeSliceRef.endAddr, whpBTreeSliceRef, whpBTreePoolBounds]
    rw [wp_large_offBtVals hth, wp_large_valsWordBits hth, wp_large_w hth]
    omega
  exact Memory.rwConfined_readOnly_validHistory hrw
    (hr_val.ownedSet_lt_frontier (hend.trans hf))

private theorem BTreeQueryGenPre.toGenAndLayout {w base sIdx q : ℕ} {cp : WhpCoreParams}
    {s : Memory.State} (h : BTreeQueryGenPre w (((cp, base), sIdx), q) s) :
    (WhpLargeEnvGen w cp base ∧ sIdx < 3 * wpM cp) ∧
    BTreeLayoutQueryPre w
      ((Memory.spec 0).clientResult s (whpBTreeSliceRefProg ((cp, base), sIdx)), q)
      ((Memory.spec 0).clientState s (whpBTreeSliceRefProg ((cp, base), sIdx))) := by
  rw [whpBTreeSliceRefProg_eq_pure, StateTransitionSpec.clientState_pure (D := Memory.spec 0),
    StateTransitionSpec.clientResult_pure (D := Memory.spec 0)]
  obtain ⟨h1, h2, h3⟩ := h.toLayout
  exact ⟨⟨h1, h2⟩, h3⟩

private theorem realizesBounded_btreeLookupGen :
    RealizesBounded .exact btreeLookupGenProg
      (encode (α := ((WhpCoreParams × ℕ) × ℕ) × ℕ))
      (encode (α := ℕ × ℕ))
      BTreeQueryGenPre
      (fun _ _ => 0) := by
  unfold btreeLookupGenProg
  realize [realizesBounded_whpBTreeSliceRef, realizesBounded_btreeLookupLayout]
  all_goals
    rcases d with ⟨⟨⟨cp, base⟩, sIdx⟩, q⟩
    dsimp only
    have hl := BTreeQueryGenPre.toGenAndLayout h
    first | exact hl.1.1 | exact hl.1.2 | exact hl.2

theorem realizes_btreeLookupGen :
    Realizes .exact btreeLookupGenProg
      (encode (α := ((WhpCoreParams × ℕ) × ℕ) × ℕ))
      (encode (α := ℕ × ℕ))
      BTreeQueryGenPre
      (fun _ _ => 0) :=
  realizesBounded_btreeLookupGen.toRealizes

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
