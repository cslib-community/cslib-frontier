/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.PagedSlabPool.Basic
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.PagedSlabPool.View
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.UpdateSimp

/-!
# Paged Slab Pool: O(1) Query and Cell Read/Write Operations

This module defines the four O(1) non-allocating `PagedSlabPool` operations (`hasPageQuotaProg`,
`readOwnerProg`, `readCellProg`, `writeCellProg`), their framed correctness-and-cost
specifications (`FramedTriple`), and their uniform parameter-free `Realizes .exact` certificates.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.hasPageQuotaProg`: O(1) page-quota check.
* `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.readOwnerProg`: O(1) slab owner lookup.
* `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.readCellProg`: O(1) cell read.
* `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.writeCellProg`: O(1) in-place cell write.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.framedTriple_hasPageQuotaProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.framedTriple_readOwnerProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.framedTriple_readCellProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.framedTriple_writeCellProg`: framed
  correctness-and-cost specifications.
* `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.realizes_hasPageQuotaProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.realizes_readOwnerProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.realizes_readCellProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.realizes_writeCellProg`: uniform
  parameter-free `Realizes .exact` certificates with zero local work.

## Implementation notes

Each operation guards all packed-array accesses against `SlabPoolConfig` bounds so `realize`
discharges word-width safety from `SlabPoolEnv` alone, independent of `SlabPoolRep`. The write
proof updates a `SlabView` snapshot on the `arena` region and re-establishes `SlabPoolRep` via
`SlabPoolRep.congr_view`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.IntrusiveDListPool
open Finset

/-! ## `Memory.Prog` Operations -/

/-- Query whether the slab pool has remaining page quota (`1` if `totalPages < c.maxPages`,
`0` otherwise). -/
@[expose] def hasPageQuotaProg (c : SlabPoolConfig) : Memory.Prog ℕ := do
  let hd ← Memory.read (c.base + c.freeHeadOff)
  let bp ← Memory.read (c.base + c.bumpOff)
  if hd ≠ 0 ∨ bp < c.maxPages then pure 1 else pure 0

/-- Read the owner field of slab `a.k` in class `a.cl` (with slabs-per-page `a.spp`). -/
@[expose] def readOwnerProg (a : SlabSlotArgs) : Memory.Prog ℕ :=
  let c := a.cfg
  if a.cl < c.numClasses ∧ 0 < a.spp ∧ a.spp ≤ c.maxSlabsPerPage then
    let p := a.k / a.spp
    let s := a.k % a.spp
    if p < c.maxPages then do
      let pg ← readPackedGenProg
        (((c.base, c.clsPageOff), (c.ptrBits, c.w)), a.cl * c.maxPages + p)
      if pg < c.maxPages then
        readPackedGenProg
          (((c.base, c.ownerOff), (c.ownerBits, c.w)), pg * c.maxSlabsPerPage + s)
      else pure 0
    else pure 0
  else pure 0

/-- Read cell `a.j` of slab `a.k` in class `a.cl` (with geometry `(a.spp, a.sc)`). -/
@[expose] def readCellProg (a : SlabCellArgs) : Memory.Prog ℕ :=
  let c := a.cfg
  if a.cl < c.numClasses ∧ 0 < a.spp ∧ a.spp ≤ c.maxSlabsPerPage ∧
      a.sc ≤ c.pageCells / a.spp ∧ a.j < a.sc then
    let p := a.k / a.spp
    let s := a.k % a.spp
    if p < c.maxPages then do
      let pg ← readPackedGenProg
        (((c.base, c.clsPageOff), (c.ptrBits, c.w)), a.cl * c.maxPages + p)
      if pg < c.maxPages then
        readPackedGenProg
          (((c.base, c.arenaOff), (c.cellBits, c.w)), pg * c.pageCells + s * a.sc + a.j)
      else pure 0
    else pure 0
  else pure 0

/-- Write `a.v` into cell `a.j` of slab `a.k` in class `a.cl` (with geometry `(a.spp, a.sc)`). -/
@[expose] def writeCellProg (a : SlabWriteArgs) : Memory.Prog Unit :=
  let c := a.cfg
  if a.cl < c.numClasses ∧ 0 < a.spp ∧ a.spp ≤ c.maxSlabsPerPage ∧
      a.sc ≤ c.pageCells / a.spp ∧ a.j < a.sc then
    let p := a.k / a.spp
    let s := a.k % a.spp
    if p < c.maxPages then do
      let pg ← readPackedGenProg
        (((c.base, c.clsPageOff), (c.ptrBits, c.w)), a.cl * c.maxPages + p)
      if pg < c.maxPages then
        writePackedGenProg
          ((((c.base, c.arenaOff), (c.cellBits, c.w)), pg * c.pageCells + s * a.sc + a.j), a.v)
      else pure ()
    else pure ()
  else pure ()

/-! ## `FramedTriple` Specifications -/

/-- Framed specification for `hasPageQuotaProg`: reads `freeHead` and `bump` in cost `2` with no
writes and returns `1` iff `totalPages c.numClasses g sl < c.maxPages`. -/
theorem framedTriple_hasPageQuotaProg {w : ℕ} {c : SlabPoolConfig} {g : ℕ → ℕ × ℕ}
    {sl : ℕ → List SlabEntry} {s : Memory.State} (henv : SlabPoolEnv w c)
    (hall : c.Allocated s) (hrep : SlabPoolRep c g sl s.mem) :
    Memory.FramedTriple w s (hasPageQuotaProg c) 2 ∅ fun r s' =>
      r = (if totalPages c.numClasses g sl < c.maxPages then 1 else 0) ∧ s' = s := by
  have _ := henv.w_pos
  have ha0 : c.base + c.freeHeadOff < s.frontier := hall 0
  have ha1 : c.base + c.bumpOff < s.frontier := hall 1
  unfold hasPageQuotaProg
  framed_walk
  all_goals
    have hq := hrep.poolInv.hasQuota_iff
    rw [hrep.card_activePages_eq_totalPages] at hq
    split_ifs <;> simp_all

/-- Framed specification for `readOwnerProg`: reads the owner of slab `a.k` in class `a.cl` in
cost `4` with no writes. -/
theorem framedTriple_readOwnerProg {w : ℕ} {a : SlabSlotArgs} {g : ℕ → ℕ × ℕ}
    {sl : ℕ → List SlabEntry} {s : Memory.State} (henv : SlabPoolEnv w a.cfg)
    (hall : a.cfg.Allocated s) (hrep : SlabPoolRep a.cfg g sl s.mem) (hgeom : GeomValid a.cfg g)
    (hcl : a.cl < a.cfg.numClasses) (hspp : a.spp = (g a.cl).1)
    (hk : a.k < (sl a.cl).length) :
    Memory.FramedTriple w s (readOwnerProg a) 4 ∅ fun r s' =>
      r = (sl a.cl)[a.k].owner ∧ s' = s := by
  let c := a.cfg
  have hspp_pos := hgeom.spp_pos a.cl hcl
  have hspp_le := hgeom.spp_le a.cl hcl
  have hp_lt : a.k / a.spp < c.maxPages := hspp ▸ hrep.page_idx_lt hcl hk
  have hcp_idx : a.cl * c.maxPages + a.k / a.spp < c.numClasses * c.maxPages :=
    hspp ▸ hrep.clsPage_idx_lt hcl hk
  have hpg_lt : readPacked (c.base + c.clsPageOff) c.ptrBits c.w s.mem
      (a.cl * c.maxPages + a.k / a.spp) < c.maxPages := hspp ▸ hrep.physPage_lt hcl hk
  have hown_idx : readPacked (c.base + c.clsPageOff) c.ptrBits c.w s.mem
      (a.cl * c.maxPages + a.k / a.spp) * c.maxSlabsPerPage + a.k % a.spp <
      c.maxPages * c.maxSlabsPerPage :=
    hspp ▸ slab_owner_idx_lt hgeom hcl (hrep.physPage_lt hcl hk)
  dsimp only [readOwnerProg]
  rw [ite_eq_left ⟨hcl, hspp ▸ hspp_pos, hspp ▸ hspp_le⟩, ite_eq_left hp_lt]
  change Memory.FramedTriple w s _ (2 + 2) _ _
  refine FramedTriple.call_eq (framedTriple_slabRead .clsPage henv hall hcp_idx)
    (Set.empty_subset _) ?_
  dsimp only [SlabSlot.off, SlabSlot.bits]
  rw [ite_eq_left hpg_lt]
  refine FramedTriple.call_eq_tail (framedTriple_slabRead .owner henv hall hown_idx)
    (Set.empty_subset _) ⟨?_, rfl⟩
  have hslot := (hrep.slot_rep a.cl hcl a.k hk).owner_eq
  rwa [← hspp] at hslot

/-- Bundled bounds for a single cell access `(cl, k, j)` inside `PagedSlabPool`. -/
private structure SlabCellIndices (c : SlabPoolConfig) (m : ℕ → ℕ)
    (cl spp sc k j : ℕ) : Prop where
  j_lt : j < sc
  sc_le_div : sc ≤ c.pageCells / spp
  page_lt : k / spp < c.maxPages
  clsPage_lt : cl * c.maxPages + k / spp < c.numClasses * c.maxPages
  physPage_lt : readPacked (c.base + c.clsPageOff) c.ptrBits c.w m
    (cl * c.maxPages + k / spp) < c.maxPages
  arena_lt : readPacked (c.base + c.clsPageOff) c.ptrBits c.w m
    (cl * c.maxPages + k / spp) * c.pageCells + k % spp * sc + j < c.maxPages * c.pageCells

private theorem slab_cell_indices {c : SlabPoolConfig} {g : ℕ → ℕ × ℕ} {sl : ℕ → List SlabEntry}
    {m : ℕ → ℕ} {cl spp sc k j : ℕ}
    (hrep : SlabPoolRep c g sl m) (hgeom : GeomValid c g) (hcl : cl < c.numClasses)
    (hspp : spp = (g cl).1) (hsc : sc = (g cl).2) (hk : k < (sl cl).length)
    (hj : j < (sl cl)[k].cells.length) :
    SlabCellIndices c m cl spp sc k j := by
  have hj_g : j < (g cl).2 := (hrep.slot_rep cl hcl k hk).cells_length ▸ hj
  exact ⟨hsc ▸ hj_g, hspp ▸ hsc ▸ hgeom.sc_le_div hcl, hspp ▸ hrep.page_idx_lt hcl hk,
    hspp ▸ hrep.clsPage_idx_lt hcl hk, hspp ▸ hrep.physPage_lt hcl hk,
    hspp ▸ hsc ▸ slab_arena_idx_lt hgeom hcl (hrep.physPage_lt hcl hk) hj_g⟩

/-- Framed specification for `readCellProg`: reads cell `a.j` of slab `a.k` in class `a.cl` in
cost `4` with no writes. -/
theorem framedTriple_readCellProg {w : ℕ} {a : SlabCellArgs} {g : ℕ → ℕ × ℕ}
    {sl : ℕ → List SlabEntry} {s : Memory.State} (henv : SlabPoolEnv w a.cfg)
    (hall : a.cfg.Allocated s) (hrep : SlabPoolRep a.cfg g sl s.mem) (hgeom : GeomValid a.cfg g)
    (hcl : a.cl < a.cfg.numClasses) (hspp : a.spp = (g a.cl).1) (hsc : a.sc = (g a.cl).2)
    (hk : a.k < (sl a.cl).length) (hj : a.j < (sl a.cl)[a.k].cells.length) :
    Memory.FramedTriple w s (readCellProg a) 4 ∅ fun r s' =>
      r = (sl a.cl)[a.k].cells[a.j] ∧ s' = s := by
  have hspp_pos := hgeom.spp_pos a.cl hcl
  have hspp_le := hgeom.spp_le a.cl hcl
  have hidx := slab_cell_indices hrep hgeom hcl hspp hsc hk hj
  dsimp only [readCellProg]
  rw [ite_eq_left ⟨hcl, hspp ▸ hspp_pos, hspp ▸ hspp_le, hidx.sc_le_div, hidx.j_lt⟩,
    ite_eq_left hidx.page_lt]
  change Memory.FramedTriple w s _ (2 + 2) _ _
  refine FramedTriple.call_eq (framedTriple_slabRead .clsPage henv hall hidx.clsPage_lt)
    (Set.empty_subset _) ?_
  dsimp only [SlabSlot.off, SlabSlot.bits]
  rw [ite_eq_left hidx.physPage_lt]
  refine FramedTriple.call_eq_tail (framedTriple_slabRead .arena henv hall hidx.arena_lt)
    (Set.empty_subset _) ⟨?_, rfl⟩
  have hcell := (hrep.slot_rep a.cl hcl a.k hk).cell_eq a.j hj
  rwa [← hspp, ← hsc] at hcell

private theorem slabPoolRep_writeCell_unchanged_slot {c : SlabPoolConfig} {g : ℕ → ℕ × ℕ}
    {sl : ℕ → List SlabEntry} {v : SlabView}
    {m : ℕ → ℕ} (hrep : SlabPoolRep c g sl m) (hgeom : GeomValid c g) (hv : SlabView.Matches c v m)
    (hinj_v : ClsPageInj c (fun cl => classPages (sl cl).length (g cl).1) v.cp)
    (hcp_eq : ∀ cl' < c.numClasses, ∀ p < classPages (sl cl').length (g cl').1,
      readPacked (c.base + c.clsPageOff) c.ptrBits c.w m (cl' * c.maxPages + p) =
      v.cp (cl' * c.maxPages + p))
    {cl k j val cl' k' : ℕ} (hcl : cl < c.numClasses) (hk : k < (sl cl).length)
    (hj_sc : j < (g cl).2) (hcl' : cl' < c.numClasses) (hk' : k' < (sl cl').length)
    (hne_slot : cl' ≠ cl ∨ k' ≠ k) :
    SlabSlotRep c v.ow
      (Function.update v.ar
        (v.cp (cl * c.maxPages + k / (g cl).1) * c.pageCells + k % (g cl).1 * (g cl).2 + j) val)
      (v.cp (cl' * c.maxPages + k' / (g cl').1)) (k' % (g cl').1) (g cl').2 (sl cl')[k'] := by
  have hslot_old := hrep.slot_rep cl' hcl' k' hk'
  have hpg_eq := hcp_eq cl' hcl' (k' / (g cl').1) (div_lt_classPages hk')
  have hpg_lt := hv.physPage_lt hrep hcl' hk'
  refine ⟨hslot_old.owner_lt, hslot_old.cells_length,
    (hv.ow_eq _ (slab_owner_idx_lt hgeom hcl' hpg_lt)).symm.trans (hpg_eq ▸ hslot_old.owner_eq),
    hslot_old.cell_lt, fun j' hj' => ?_⟩
  have hne := slab_arena_slot_ne hgeom hinj_v hcl' hcl hk' hk (hslot_old.cells_length ▸ hj') hj_sc
    (Or.inl hne_slot)
  rw [Function.update_of_ne hne]
  exact (hv.ar_eq _ (slab_arena_idx_lt hgeom hcl' hpg_lt (hslot_old.cells_length ▸ hj'))).symm.trans
    (hpg_eq ▸ hslot_old.cell_eq j' hj')

private theorem slabPoolRep_writeCell_self {c : SlabPoolConfig} {g : ℕ → ℕ × ℕ}
    {sl : ℕ → List SlabEntry} {v : SlabView} {m : ℕ → ℕ}
    {cl k j val : ℕ} (hrep : SlabPoolRep c g sl m) (hgeom : GeomValid c g)
    (hv : SlabView.Matches c v m) (hcl : cl < c.numClasses) (hk : k < (sl cl).length)
    (hj : j < (sl cl)[k].cells.length) (hval : val < 2 ^ c.cellBits) :
    SlabSlotRep c v.ow
      (Function.update v.ar
        (v.cp (cl * c.maxPages + k / (g cl).1) * c.pageCells + k % (g cl).1 * (g cl).2 + j) val)
      (v.cp (cl * c.maxPages + k / (g cl).1)) (k % (g cl).1) (g cl).2
      (((sl cl).set k ((sl cl)[k].setCell j val))[k]'((List.length_set).symm ▸ hk)) := by
  have hslot_old := hrep.slot_rep cl hcl k hk
  have hpg_lt := hv.physPage_lt hrep hcl hk
  have hpg_eq := hv.cp_eq _ (hrep.clsPage_idx_lt hcl hk)
  simp only [List.getElem_set_self (by simpa [List.length_set] using hk), SlabEntry.setCell]
  refine ⟨hslot_old.owner_lt, by rw [List.length_set, hslot_old.cells_length], ?_,
    fun j' hj' => ?_, fun j' hj' => ?_⟩
  · rw [← hv.ow_eq _ (slab_owner_idx_lt hgeom hcl hpg_lt), ← hpg_eq]
    exact hslot_old.owner_eq
  · by_cases hj_eq : j' = j
    · subst hj_eq
      rw [List.getElem_set_self (by simpa [List.length_set] using hj)]
      exact hval
    · rw [List.getElem_set_ne (Ne.symm hj_eq)]
      exact hslot_old.cell_lt j' (by simpa [List.length_set] using hj')
  · by_cases hj_eq : j' = j
    · subst hj_eq
      rw [List.getElem_set_self (by simpa [List.length_set] using hj)]
      update_simp
    · rw [List.getElem_set_ne (Ne.symm hj_eq)]
      update_simp
      have hj'_sc : j' < (g cl).2 := by
        rw [List.length_set] at hj'
        exact hslot_old.cells_length ▸ hj'
      rw [← hv.ar_eq _ (slab_arena_idx_lt hgeom hcl hpg_lt hj'_sc), ← hpg_eq]
      exact hslot_old.cell_eq j' (by simpa [List.length_set] using hj')

private theorem slabPoolRep_writeCell_view {c : SlabPoolConfig} {g : ℕ → ℕ × ℕ}
    {sl : ℕ → List SlabEntry} {v : SlabView} {m m' : ℕ → ℕ}
    {cl spp sc k j val : ℕ} (hrep : SlabPoolRep c g sl m) (hgeom : GeomValid c g)
    (hv : SlabView.Matches c v m) (hcl : cl < c.numClasses)
    (hspp : spp = (g cl).1) (hsc : sc = (g cl).2) (hk : k < (sl cl).length)
    (hj : j < (sl cl)[k].cells.length) (hval : val < 2 ^ c.cellBits)
    (hm' : SlabView.Matches c
      (SlabSlot.arena.upd v
        (v.cp (cl * c.maxPages + k / spp) * c.pageCells + k % spp * sc + j) val) m') :
    SlabPoolRep c g (Function.update sl cl ((sl cl).set k ((sl cl)[k].setCell j val))) m' := by
  dsimp only [SlabSlot.upd] at hm'
  -- In-place cell writes leave all class lengths, active pages, and page mappings unchanged.
  have hlen_fn : ∀ cl',
      (Function.update sl cl ((sl cl).set k ((sl cl)[k].setCell j val)) cl').length =
      (sl cl').length := by
    intro cl'
    by_cases h : cl' = cl
    · subst h
      rw [Function.update_self, List.length_set]
    · rw [Function.update_of_ne h]
  have hcp_eq := SlabView.cp_eq_of_rep hrep hv
  have hinj_v := SlabView.cp_inj_of_rep hrep hcp_eq
  refine SlabPoolRep.congr_view hgeom hm' ?_ (fun cl' hcl' => by
    rw [hlen_fn]
    exact (hv.cc_eq cl' hcl').symm.trans (hrep.clsCount_eq cl' hcl'))
    (fun c1 hc1 c2 hc2 p1 hp1 p2 hp2 heq => by
      dsimp only at hp1 hp2
      rw [hlen_fn] at hp1 hp2
      exact hinj_v c1 hc1 c2 hc2 p1 hp1 p2 hp2 heq) fun cl' hcl' k' hk' => ?_
  · dsimp only
    rw [activePagesView_eq_activePages (fun cl' _ => by rw [hlen_fn]) hcp_eq]
    exact hrep.poolInv_view hv
  · -- Verify the updated slot `(cl, k)` and every untouched slot `(cl', k')`.
    have hj_sc : j < (g cl).2 := (hrep.slot_rep cl hcl k hk).cells_length ▸ hj
    by_cases hcl_eq : cl' = cl
    · subst hcl_eq
      simp only [Function.update_self] at hk' ⊢
      by_cases hk_eq : k' = k
      · subst hk_eq
        rw [hspp, hsc]
        exact slabPoolRep_writeCell_self hrep hgeom hv hcl hk hj hval
      · simp only [List.getElem_set_ne (Ne.symm hk_eq)]
        rw [hspp, hsc]
        exact slabPoolRep_writeCell_unchanged_slot hrep hgeom hv hinj_v hcp_eq hcl hk hj_sc
          hcl' (by simpa [List.length_set] using hk') (Or.inr hk_eq)
    · simp only [Function.update_of_ne hcl_eq] at hk' ⊢
      rw [hspp, hsc]
      exact slabPoolRep_writeCell_unchanged_slot hrep hgeom hv hinj_v hcp_eq hcl hk hj_sc
        hcl' hk' (Or.inl hcl_eq)

/-- Framed specification for `writeCellProg`: sets cell `a.j` of slab `a.k` in class `a.cl` to
`a.v`, preserves the frontier and `WellFormed w`, and runs in cost at most `6`. -/
theorem framedTriple_writeCellProg {w : ℕ} {a : SlabWriteArgs} {g : ℕ → ℕ × ℕ}
    {sl : ℕ → List SlabEntry} {s : Memory.State} (henv : SlabPoolEnv w a.cfg)
    (hwf : Memory.WellFormed w s) (hall : a.cfg.Allocated s) (hrep : SlabPoolRep a.cfg g sl s.mem)
    (hgeom : GeomValid a.cfg g) (hcl : a.cl < a.cfg.numClasses) (hspp : a.spp = (g a.cl).1)
    (hsc : a.sc = (g a.cl).2) (hk : a.k < (sl a.cl).length)
    (hj : a.j < (sl a.cl)[a.k].cells.length) (hval : a.v < 2 ^ a.cfg.cellBits) :
    Memory.FramedTriple w s (writeCellProg a) 6 a.cfg.footprint fun _ s' =>
      SlabPoolRep a.cfg g
        (Function.update sl a.cl ((sl a.cl).set a.k ((sl a.cl)[a.k].setCell a.j a.v))) s'.mem ∧
      s'.frontier = s.frontier ∧ Memory.WellFormed w s' := by
  let c := a.cfg
  let v := SlabView.ofMem c s.mem
  have hv : SlabView.Matches c v s.mem := SlabView.ofMem_matches c s.mem
  have hspp_pos := hgeom.spp_pos a.cl hcl
  have hspp_le := hgeom.spp_le a.cl hcl
  have hidx := slab_cell_indices hrep hgeom hcl hspp hsc hk hj
  have hpg_lt : v.cp (a.cl * c.maxPages + a.k / a.spp) < c.maxPages :=
    (hv.cp_eq _ hidx.clsPage_lt) ▸ hidx.physPage_lt
  have har_idx : v.cp (a.cl * c.maxPages + a.k / a.spp) * c.pageCells +
      a.k % a.spp * a.sc + a.j < c.maxPages * c.pageCells :=
    (hv.cp_eq _ hidx.clsPage_lt) ▸ hidx.arena_lt
  dsimp only [writeCellProg]
  rw [ite_eq_left ⟨hcl, hspp ▸ hspp_pos, hspp ▸ hspp_le, hidx.sc_le_div, hidx.j_lt⟩,
    ite_eq_left hidx.page_lt]
  change Memory.FramedTriple w s _ (2 + 4) _ _
  refine FramedTriple.call_eq (framedTriple_slabRead .clsPage henv hall hidx.clsPage_lt)
    (Set.empty_subset _) ?_
  dsimp only [SlabSlot.off, SlabSlot.bits]
  rw [hv.cp_eq _ hidx.clsPage_lt, ite_eq_left hpg_lt]
  refine (framedTriple_slabWrite .arena henv hwf hall hv har_idx hval).mono le_rfl
    fun _ s' ⟨hfr', hwf', hv'⟩ => ?_
  exact ⟨slabPoolRep_writeCell_view hrep hgeom hv hcl hspp hsc hk hj hval hv', hfr', hwf'⟩

/-! ## Uniform Parameter-Free `Realizes .exact` Certificates -/

/-- Uniform parameter-free `Realizes .exact` certificate for `hasPageQuotaProg`. -/
theorem realizes_hasPageQuotaProg :
    Realizes .exact hasPageQuotaProg slabPoolConfigWords WordEncoding.encode
      (fun w c _ => SlabPoolEnv w c) (fun _ _ => 0) := by
  realize
  all_goals first
    | exact Nat.one_lt_two_pow h.w_pos.ne'
    | exact h.fits.wordFits 0 rfl
    | exact h.fits.wordFits 1 rfl

/-- Uniform parameter-free `Realizes .exact` certificate for `readOwnerProg`. -/
theorem realizes_readOwnerProg :
    Realizes .exact readOwnerProg slabSlotArgsWords WordEncoding.encode
      (fun w a _ => SlabPoolEnv w a.cfg) (fun _ _ => 0) := by
  realize [realizes_readPackedGen]
  all_goals first
    | (refine h.slotSafe .clsPage ?_
       dsimp only [SlabSlot.len]
       rw [Nat.mul_comm]
       exact Nat.mul_add_lt_mul_of_lt_of_lt (by omega) (by omega))
    | (refine h.slotSafe .owner ?_
       dsimp only [SlabSlot.len]
       rw [Nat.mul_comm]
       exact Nat.mul_add_lt_mul_of_lt_of_lt (by omega)
         (lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)))
    | (refine lt_trans ?_ h.clsPageCap_fits
       rw [Nat.mul_comm]
       exact Nat.mul_add_lt_mul_of_lt_of_lt (by omega) (by omega))
    | (refine lt_trans ?_ h.maxSlabs_fits
       rw [Nat.mul_comm]
       exact Nat.mul_add_lt_mul_of_lt_of_lt (by omega)
         (lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)))
    | omega

/-- Uniform parameter-free `Realizes .exact` certificate for `readCellProg`. -/
theorem realizes_readCellProg :
    Realizes .exact readCellProg slabCellArgsWords WordEncoding.encode
      (fun w a _ => SlabPoolEnv w a.cfg) (fun _ _ => 0) := by
  realize [realizes_readPackedGen]
  all_goals first
    | (refine h.slotSafe .clsPage ?_
       dsimp only [SlabSlot.len]
       rw [Nat.mul_comm]
       exact Nat.mul_add_lt_mul_of_lt_of_lt (by omega) (by omega))
    | exact h.slotSafe .arena
        (slab_arena_idx_lt_total (by omega) (by omega) (by omega) (by omega))
    | (refine lt_trans ?_ h.clsPageCap_fits
       rw [Nat.mul_comm]
       exact Nat.mul_add_lt_mul_of_lt_of_lt (by omega) (by omega))
    | exact lt_trans (slab_arena_idx_lt_total (by omega) (by omega) (by omega) (by omega))
        h.arenaCap_fits
    | omega

/-- Uniform parameter-free `Realizes .exact` certificate for `writeCellProg`. -/
theorem realizes_writeCellProg :
    Realizes .exact writeCellProg slabWriteArgsWords WordEncoding.encode
      (fun w a _ => SlabPoolEnv w a.cfg) (fun _ _ => 0) := by
  realize [realizes_readPackedGen, realizes_writePackedGen]
  all_goals first
    | (refine h.slotSafe .clsPage ?_
       dsimp only [SlabSlot.len]
       rw [Nat.mul_comm]
       exact Nat.mul_add_lt_mul_of_lt_of_lt (by omega) (by omega))
    | exact h.slotSafe .arena
        (slab_arena_idx_lt_total (by omega) (by omega) (by omega) (by omega))
    | (refine lt_trans ?_ h.clsPageCap_fits
       rw [Nat.mul_comm]
       exact Nat.mul_add_lt_mul_of_lt_of_lt (by omega) (by omega))
    | exact lt_trans (slab_arena_idx_lt_total (by omega) (by omega) (by omega) (by omega))
        h.arenaCap_fits
    | omega

end Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool

end
