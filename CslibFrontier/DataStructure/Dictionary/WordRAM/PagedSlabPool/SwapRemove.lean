/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.PagedSlabPool.Basic
import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.PagedSlabPool.View
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.UpdateSimp

/-!
# Paged Slab Pool: Swap-Remove and Tail-Page Reclamation

This module defines `swapRemoveSlabProg`, its framed correctness-and-cost specification
(`framedTriple_swapRemoveSlabProg`, cost at most `6 * a.sc + 22`), and its uniform parameter-free
`Realizes .exact` certificate (`realizes_swapRemoveSlabProg`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.swapRemoveSlabProg`: removes slab `a.k`
  from class `a.cl` by relocating the last slab into slot `a.k` (when `a.k + 1 < cnt`) and
  reclaiming the tail page when `kLast % a.spp = 0`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.framedTriple_swapRemoveSlabProg`: framed
  correctness-and-cost specification preserving `SlabPoolRep`, `frontier`, and `WellFormed w` in
  cost at most `6 * a.sc + 22`.
* `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.realizes_swapRemoveSlabProg`: uniform
  parameter-free `Realizes .exact` certificate with zero local work.

## Implementation notes

The proof decomposes swap-removal into three phases linked by `SwapSlotUpdate` and `SwapCopyPost`:
1. Optional cell-by-cell relocation of the last slab (`framedTriple_copyCellLoop`,
   `framedTriple_swapRemoveSlabProg_copy`).
2. Decrementing `clsCount[a.cl]` and conditionally pushing an emptied tail page back to the
   freelist (`framedTriple_swapRemoveSlabProg_reclaim`, `framedTriple_swapRemoveSlabProg_tail`).
3. Reconstructing `SlabPoolRep` via `SlabPoolRep.congr_view` (`slabPoolRep_swapRemove_view`).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.IntrusiveDListPool
open Finset

/-! ## `swapRemoveSlabProg` Definition -/

private def copyCellBody :
    ((((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ → Memory.Prog Unit
  | (((((base, arenaOff), (cellBits, w)), srcBase), dstBase), j) => do
    let v ← readPackedGenProg (((base, arenaOff), (cellBits, w)), srcBase + j)
    writePackedGenProg ((((base, arenaOff), (cellBits, w)), dstBase + j), v)

/-- Remove slab `a.k` from class `a.cl` by copying the last slab into slot `a.k` (when
`a.k + 1 < cnt`) and reclaiming the tail page when it becomes empty. -/
def swapRemoveSlabProg (a : SlabRemoveArgs) : Memory.Prog (ℕ × ℕ) :=
  let c := a.cfg
  if a.cl < c.numClasses ∧ 0 < a.spp ∧ a.spp ≤ c.maxSlabsPerPage ∧
      a.sc ≤ c.pageCells / a.spp then do
    let cnt ← readPackedGenProg (((c.base, c.clsCountOff), (c.ptrBits, c.w)), a.cl)
    if 0 < cnt ∧ a.k < cnt then do
      let kLast := cnt - 1
      let pLast := kLast / a.spp
      let sLast := kLast % a.spp
      if pLast < c.maxPages then do
        let pgLast ← readPackedGenProg
          (((c.base, c.clsPageOff), (c.ptrBits, c.w)), a.cl * c.maxPages + pLast)
        if pgLast < c.maxPages then do
          let ret ←
            if a.k < kLast then do
              let pDst := a.k / a.spp
              let sDst := a.k % a.spp
              if pDst < c.maxPages then do
                let pgDst ← readPackedGenProg
                  (((c.base, c.clsPageOff), (c.ptrBits, c.w)), a.cl * c.maxPages + pDst)
                if pgDst < c.maxPages then do
                  let lastOwn ← readPackedGenProg
                    (((c.base, c.ownerOff), (c.ownerBits, c.w)),
                      pgLast * c.maxSlabsPerPage + sLast)
                  writePackedGenProg
                    ((((c.base, c.ownerOff), (c.ownerBits, c.w)),
                      pgDst * c.maxSlabsPerPage + sDst), lastOwn)
                  Realization.forRangeProg copyCellBody
                    ((((c.base, c.arenaOff), (c.cellBits, c.w)),
                      pgLast * c.pageCells + sLast * a.sc),
                      pgDst * c.pageCells + sDst * a.sc) a.sc
                  pure (1, lastOwn)
                else pure (0, 0)
              else pure (0, 0)
            else pure (0, 0)
          writePackedGenProg ((((c.base, c.clsCountOff), (c.ptrBits, c.w)), a.cl), kLast)
          if sLast = 0 then
            poolPushProg ⟨c.base, c.freeHeadOff, c.freeNextOff, c.ptrBits, c.w, pgLast⟩
          else pure ()
          pure ret
        else pure (0, 0)
      else pure (0, 0)
    else pure (0, 0)
  else pure (0, 0)

/-! ## Cell-Copy Loop and Swap-Remove Invariant Helpers -/

section SwapRemoveHelpers

variable {w : ℕ} {c : SlabPoolConfig} {g : ℕ → ℕ × ℕ} {sl : ℕ → List SlabEntry}

/-- Expected return pair of `swapRemoveSlabProg`: `(1, lastOwner)` when relocating,
otherwise `(0, 0)`. -/
private def swapRemoveRet (sl : ℕ → List SlabEntry) (cl k : ℕ) : ℕ × ℕ :=
  if h : k + 1 < (sl cl).length then
    (1, ((sl cl)[(sl cl).length - 1]'(Nat.sub_lt (Nat.zero_lt_of_lt h) Nat.one_pos)).owner)
  else (0, 0)

/-- View-level agreement of owner/arena maps `(ow', ar')` after relocating the last slab of class
`cl` into slot `k` (when `k + 1 < (sl cl).length`) while preserving all other surviving slots. -/
private structure SwapSlotUpdate (c : SlabPoolConfig) (g : ℕ → ℕ × ℕ) (sl : ℕ → List SlabEntry)
    (v : SlabView) (cl k : ℕ) (ow' ar' : ℕ → ℕ) : Prop where
  reloc_owner : k + 1 < (sl cl).length →
    ow' (v.cp (cl * c.maxPages + k / (g cl).1) * c.maxSlabsPerPage + k % (g cl).1) =
      v.ow (v.cp (cl * c.maxPages + ((sl cl).length - 1) / (g cl).1) * c.maxSlabsPerPage +
        ((sl cl).length - 1) % (g cl).1)
  reloc_cell : k + 1 < (sl cl).length → ∀ j < (g cl).2,
    ar' (v.cp (cl * c.maxPages + k / (g cl).1) * c.pageCells + k % (g cl).1 * (g cl).2 + j) =
      v.ar (v.cp (cl * c.maxPages + ((sl cl).length - 1) / (g cl).1) * c.pageCells +
        ((sl cl).length - 1) % (g cl).1 * (g cl).2 + j)
  owner_keep : ∀ cl' < c.numClasses, ∀ k' < (sl cl').length, (cl' ≠ cl ∨ k' ≠ k) →
    ow' (v.cp (cl' * c.maxPages + k' / (g cl').1) * c.maxSlabsPerPage + k' % (g cl').1) =
      v.ow (v.cp (cl' * c.maxPages + k' / (g cl').1) * c.maxSlabsPerPage + k' % (g cl').1)
  cell_keep : ∀ cl' < c.numClasses, ∀ k' < (sl cl').length, (cl' ≠ cl ∨ k' ≠ k) →
    ∀ j < (g cl').2,
    ar' (v.cp (cl' * c.maxPages + k' / (g cl').1) * c.pageCells +
        k' % (g cl').1 * (g cl').2 + j) =
      v.ar (v.cp (cl' * c.maxPages + k' / (g cl').1) * c.pageCells +
        k' % (g cl').1 * (g cl').2 + j)

/-- Intermediate state established after the optional relocation branch of `swapRemoveSlabProg`. -/
private structure SwapCopyPost (w : ℕ) (c : SlabPoolConfig) (g : ℕ → ℕ × ℕ)
    (sl : ℕ → List SlabEntry) (v : SlabView) (s : Memory.State) (cl k : ℕ)
    (ret : ℕ × ℕ) (s' : Memory.State) : Prop where
  ret_eq : ret = swapRemoveRet sl cl k
  frontier_eq : s'.frontier = s.frontier
  wf : Memory.WellFormed w s'
  ex_maps : ∃ ow' ar', SlabView.Matches c { v with ow := ow', ar := ar' } s'.mem ∧
    SwapSlotUpdate c g sl v cl k ow' ar'

private theorem framedTriple_copyCellBody {v : SlabView} {srcBase dstBase j : ℕ}
    {s : Memory.State} (henv : SlabPoolEnv w c) (hwf : Memory.WellFormed w s) (hall : c.Allocated s)
    (hv : SlabView.Matches c v s.mem) (hsrc : srcBase + j < c.maxPages * c.pageCells)
    (hdst : dstBase + j < c.maxPages * c.pageCells) :
    Memory.FramedTriple w s
      (copyCellBody (((((c.base, c.arenaOff), (c.cellBits, c.w)), srcBase), dstBase), j))
      6 c.footprint fun () s' =>
        s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
        SlabView.Matches c { v with ar := Function.update v.ar (dstBase + j) (v.ar (srcBase + j)) }
          s'.mem := by
  dsimp only [copyCellBody]
  have hr := framedTriple_slabRead .arena henv hall hsrc
  have hlt : v.ar (srcBase + j) < 2 ^ c.cellBits := by
    rw [← hv.ar_eq _ hsrc]
    exact readPacked_lt _ _ _ _ _
  obtain ⟨_, s', -, -, hwr, -, hfr, hwf', hv'⟩ :=
    (framedTriple_slabWrite .arena henv hwf hall hv hdst hlt).exists_eq
  dsimp only [SlabSlot.off, SlabSlot.bits] at hr hwr
  framed_triple [hv.ar_eq _ hsrc]

private theorem framedTriple_copyCellLoop {v : SlabView} {srcBase dstBase sc : ℕ}
    {s : Memory.State} (henv : SlabPoolEnv w c) (hwf : Memory.WellFormed w s) (hall : c.Allocated s)
    (hv : SlabView.Matches c v s.mem)
    (hsrc_lt : ∀ j < sc, srcBase + j < c.maxPages * c.pageCells)
    (hdst_lt : ∀ j < sc, dstBase + j < c.maxPages * c.pageCells)
    (hdisj : ∀ j₁ < sc, ∀ j₂ < sc, srcBase + j₁ ≠ dstBase + j₂) :
    Memory.FramedTriple w s (Realization.forRangeProg copyCellBody
      ((((c.base, c.arenaOff), (c.cellBits, c.w)), srcBase), dstBase) sc)
      (6 * sc) c.footprint fun () s' =>
        s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧ ∃ ar',
          SlabView.Matches c { v with ar := ar' } s'.mem ∧
          (∀ idx < c.maxPages * c.pageCells, (∀ j < sc, idx ≠ dstBase + j) → ar' idx = v.ar idx) ∧
          (∀ j < sc, ar' (dstBase + j) = v.ar (srcBase + j)) := by
  let inv : ℕ → Memory.State → Prop := fun i t =>
    t.frontier = s.frontier ∧ Memory.WellFormed w t ∧ ∃ ar',
      SlabView.Matches c { v with ar := ar' } t.mem ∧
      (∀ idx < c.maxPages * c.pageCells, (∀ j' < i, idx ≠ dstBase + j') → ar' idx = v.ar idx) ∧
      (∀ j' < i, ar' (dstBase + j') = v.ar (srcBase + j'))
  refine Realization.forRangeProg_framed_triple inv
    ⟨rfl, hwf, v.ar, hv, fun _ _ _ => rfl, fun _ h => nomatch h⟩
    (fun j hj t ⟨hfr_t, hwf_t, ar', hvt, hkeep, hcopy⟩ _ => ?_)
    fun _ h _ => h
  have hall_t : c.Allocated t := hall.mono (by rw [hfr_t])
  refine (framedTriple_copyCellBody henv hwf_t hall_t hvt (hsrc_lt j hj)
    (hdst_lt j hj)).mono le_rfl fun () t' ⟨hfr', hwf', hv'⟩ => ?_
  refine ⟨hfr'.trans hfr_t, hwf', Function.update ar' (dstBase + j) (ar' (srcBase + j)),
    hv', fun idx hidx hne => ?_, fun j' hj' => ?_⟩
  · update_simp [hne j (Nat.lt_succ_self j)]
    exact hkeep idx hidx (fun j' hj' => hne j' (Nat.lt_succ_of_lt hj'))
  · by_cases hji : j' = j
    · subst hji
      update_simp
      exact hkeep _ (hsrc_lt j' hj) (fun k hk => hdisj j' hj k (hk.trans hj))
    · update_simp
      exact hcopy j' (by omega)

private theorem slabPoolRep_swapRemove_act_zero {v : SlabView} {m : ℕ → ℕ} {cl k : ℕ}
    (hrep : SlabPoolRep c g sl m) (hgeom : GeomValid c g)
    (hcl : cl < c.numClasses) (hk : k < (sl cl).length)
    (hs0 : ((sl cl).length - 1) % (g cl).1 = 0)
    (hcp_eq : ∀ cl' < c.numClasses, ∀ p < classPages (sl cl').length (g cl').1,
      readPacked (c.base + c.clsPageOff) c.ptrBits c.w m (cl' * c.maxPages + p) =
      v.cp (cl' * c.maxPages + p)) :
    activePagesView c
        (fun cl' => classPages (Function.update sl cl (swapRemove (sl cl) k) cl').length (g cl').1)
        v.cp =
      (activePages c g sl m).erase (v.cp (cl * c.maxPages + ((sl cl).length - 1) / (g cl).1)) := by
  have hspp_pos := hgeom.spp_pos cl hcl
  have hpred := classPages_pred hspp_pos (Nat.zero_lt_of_lt hk)
  have hpLast_eq : ((sl cl).length - 1) / (g cl).1 = classPages ((sl cl).length - 1) (g cl).1 :=
    div_eq_classPages_of_mod_eq_zero hspp_pos hs0
  ext pg
  simp only [activePages, activePagesView, Finset.mem_erase, Finset.mem_biUnion, Finset.mem_range,
    Finset.mem_image]
  constructor
  · rintro ⟨cl', hcl', p, hp, rfl⟩
    have hinj := SlabView.cp_inj_of_rep hrep hcp_eq
    have hp_old : p < classPages (sl cl').length (g cl').1 := by
      by_cases hc : cl' = cl
      · subst hc
        rw [Function.update_self, swapRemove_length] at hp
        rw [hpred, ite_eq_left hs0]
        omega
      · simpa [Function.update_of_ne hc] using hp
    refine ⟨fun heq => ?_, cl', hcl', p, hp_old, hcp_eq cl' hcl' p hp_old⟩
    obtain ⟨hc, hp_eq⟩ := hinj cl' hcl' cl hcl p hp_old _
      (div_lt_classPages (Nat.sub_lt (Nat.zero_lt_of_lt hk) Nat.one_pos)) heq
    subst hc
    rw [Function.update_self, swapRemove_length, ← hpLast_eq] at hp
    omega
  · rintro ⟨hne, cl', hcl', p, hp, rfl⟩
    refine ⟨cl', hcl', p, ?_, (hcp_eq cl' hcl' p hp).symm⟩
    by_cases hc : cl' = cl
    · subst hc
      rw [Function.update_self, swapRemove_length]
      rw [hpred, ite_eq_left hs0] at hp
      have hne_p : p ≠ ((sl cl').length - 1) / (g cl').1 := fun h => hne (by
        rw [h]
        exact hcp_eq cl' hcl' _ (div_lt_classPages
          (Nat.sub_lt (Nat.zero_lt_of_lt hk) Nat.one_pos)))
      omega
    · simpa [Function.update_of_ne hc] using hp

private theorem slabPoolRep_swapRemove_pool {v : SlabView} {m : ℕ → ℕ} {cl k : ℕ}
    (hrep : SlabPoolRep c g sl m) (hgeom : GeomValid c g) (hv : SlabView.Matches c v m)
    (hcl : cl < c.numClasses) (hk : k < (sl cl).length) :
    PoolInv c.maxPages
      (activePagesView c
        (fun cl' => classPages (Function.update sl cl (swapRemove (sl cl) k) cl').length (g cl').1)
        v.cp)
      (if ((sl cl).length - 1) % (g cl).1 = 0 then
        v.cp (cl * c.maxPages + ((sl cl).length - 1) / (g cl).1) + 1 else v.fh)
      v.bp
      (if ((sl cl).length - 1) % (g cl).1 = 0 then
        Function.update v.fn (v.cp (cl * c.maxPages + ((sl cl).length - 1) / (g cl).1)) v.fh
        else v.fn) := by
  have hspp_pos := hgeom.spp_pos cl hcl
  have hcp_eq := SlabView.cp_eq_of_rep hrep hv
  have hpool_v := hrep.poolInv_view hv
  have hpred := classPages_pred hspp_pos (Nat.zero_lt_of_lt hk)
  -- Case split on whether the removed last slot empties the tail page.
  by_cases hs0 : ((sl cl).length - 1) % (g cl).1 = 0
  · have hpg_mem : v.cp (cl * c.maxPages + ((sl cl).length - 1) / (g cl).1) ∈
        activePages c g sl m := by
      rw [← hcp_eq cl hcl _ (div_lt_classPages (Nat.sub_lt (Nat.zero_lt_of_lt hk) Nat.one_pos))]
      simp only [activePages, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
      exact ⟨cl, hcl, ((sl cl).length - 1) / (g cl).1,
        div_lt_classPages (Nat.sub_lt (Nat.zero_lt_of_lt hk) Nat.one_pos), rfl⟩
    simp only [hs0, ↓reduceIte]
    rw [slabPoolRep_swapRemove_act_zero hrep hgeom hcl hk hs0 hcp_eq]
    exact (hpool_v.free hpg_mem).2
  · simp only [hs0, ↓reduceIte]
    rw [activePagesView_eq_activePages (fun cl' _ => by
      by_cases hc : cl' = cl
      · subst hc
        rw [Function.update_self, swapRemove_length, hpred, ite_eq_right hs0]
      · rw [Function.update_of_ne hc]) hcp_eq]
    exact hpool_v

private theorem slabPoolRep_swapRemove_slots {v : SlabView} {m : ℕ → ℕ} {cl k : ℕ}
    {ow' ar' : ℕ → ℕ} (hrep : SlabPoolRep c g sl m) (hgeom : GeomValid c g)
    (hv : SlabView.Matches c v m) (hcl : cl < c.numClasses) (hk : k < (sl cl).length)
    (hcp_eq : ∀ cl' < c.numClasses, ∀ p < classPages (sl cl').length (g cl').1,
      readPacked (c.base + c.clsPageOff) c.ptrBits c.w m (cl' * c.maxPages + p) =
      v.cp (cl' * c.maxPages + p))
    (hupd : SwapSlotUpdate c g sl v cl k ow' ar') :
    ∀ cl' < c.numClasses,
      ∀ (k' : ℕ) (hk' : k' < (Function.update sl cl (swapRemove (sl cl) k) cl').length),
        SlabSlotRep c ow' ar' (v.cp (cl' * c.maxPages + k' / (g cl').1)) (k' % (g cl').1) (g cl').2
          (Function.update sl cl (swapRemove (sl cl) k) cl')[k'] := by
  intro cl' hcl' k' hk'
  have hk'_old : k' < (sl cl').length := by
    by_cases hc : cl' = cl
    · subst hc
      simp only [Function.update_self, swapRemove_length] at hk'
      omega
    · simpa [Function.update_of_ne hc] using hk'
  -- Distinguish the relocated target `(cl, k)` from all untouched surviving slots.
  by_cases hreloc : cl' = cl ∧ k' = k
  · rcases hreloc with ⟨rfl, rfl⟩
    have hlt1 : k' + 1 < (sl cl').length := by
      simp only [Function.update_self, swapRemove_length] at hk'
      omega
    have hel : (Function.update sl cl' (swapRemove (sl cl') k') cl')[k'] =
        (sl cl')[(sl cl').length - 1]'(Nat.sub_lt (Nat.zero_lt_of_lt hk) Nat.one_pos) := by
      simp only [Function.update_self]
      exact swapRemove_getElem_self hlt1
        (by rwa [← Function.update_self cl' (swapRemove (sl cl') k') sl])
    rw [hel]
    have hkl_lt : (sl cl').length - 1 < (sl cl').length :=
      Nat.sub_lt (Nat.zero_lt_of_lt hk) Nat.one_pos
    have hslot := hrep.slot_rep cl' hcl' ((sl cl').length - 1) hkl_lt
    have hcpL := hcp_eq cl' hcl' _ (div_lt_classPages hkl_lt)
    have hpgL := hv.physPage_lt hrep hcl' hkl_lt
    refine ⟨hslot.owner_lt, hslot.cells_length, ?_, hslot.cell_lt, fun j hj => ?_⟩
    · rw [hupd.reloc_owner hlt1, ← hv.ow_eq _ (slab_owner_idx_lt hgeom hcl' hpgL), ← hcpL]
      exact hslot.owner_eq
    · have hj_sc : j < (g cl').2 := hslot.cells_length ▸ hj
      rw [hupd.reloc_cell hlt1 j hj_sc, ← hv.ar_eq _ (slab_arena_idx_lt hgeom hcl' hpgL hj_sc),
        ← hcpL]
      exact hslot.cell_eq j hj
  · have hel : (Function.update sl cl (swapRemove (sl cl) k) cl')[k'] = (sl cl')[k'] := by
      by_cases hc : cl' = cl
      · subst hc
        have hne_k : k' ≠ k := fun h => hreloc ⟨rfl, h⟩
        simp only [Function.update_self]
        exact swapRemove_getElem_ne (by rwa [← Function.update_self cl' (swapRemove (sl cl') k) sl])
          hne_k
      · simp [Function.update_of_ne hc]
    rw [hel]
    have hslot := hrep.slot_rep cl' hcl' k' hk'_old
    have hcp_k' := hcp_eq cl' hcl' _ (div_lt_classPages hk'_old)
    have hpg_k' := hv.physPage_lt hrep hcl' hk'_old
    refine ⟨hslot.owner_lt, hslot.cells_length, ?_, hslot.cell_lt, fun j hj => ?_⟩
    · rw [hupd.owner_keep cl' hcl' k' hk'_old (not_and_or.mp hreloc),
        ← hv.ow_eq _ (slab_owner_idx_lt hgeom hcl' hpg_k'), ← hcp_k']
      exact hslot.owner_eq
    · have hj_sc : j < (g cl').2 := hslot.cells_length ▸ hj
      rw [hupd.cell_keep cl' hcl' k' hk'_old (not_and_or.mp hreloc) j hj_sc,
        ← hv.ar_eq _ (slab_arena_idx_lt hgeom hcl' hpg_k' hj_sc), ← hcp_k']
      exact hslot.cell_eq j hj

private theorem slabPoolRep_swapRemove_view {v : SlabView} {m m' : ℕ → ℕ} {cl k : ℕ}
    {ow' ar' : ℕ → ℕ} (hrep : SlabPoolRep c g sl m) (hgeom : GeomValid c g)
    (hv : SlabView.Matches c v m) (hcl : cl < c.numClasses) (hk : k < (sl cl).length)
    (hupd : SwapSlotUpdate c g sl v cl k ow' ar')
    (hm' : SlabView.Matches c { v with
      fh := if ((sl cl).length - 1) % (g cl).1 = 0 then
        v.cp (cl * c.maxPages + ((sl cl).length - 1) / (g cl).1) + 1 else v.fh,
      fn := if ((sl cl).length - 1) % (g cl).1 = 0 then
        Function.update v.fn (v.cp (cl * c.maxPages + ((sl cl).length - 1) / (g cl).1)) v.fh
        else v.fn,
      cc := Function.update v.cc cl ((sl cl).length - 1),
      ow := ow',
      ar := ar' } m') :
    SlabPoolRep c g (Function.update sl cl (swapRemove (sl cl) k)) m' := by
  have hcp_eq := SlabView.cp_eq_of_rep hrep hv
  have hinj := SlabView.cp_inj_of_rep hrep hcp_eq
  have hpred := classPages_pred (hgeom.spp_pos cl hcl) (Nat.zero_lt_of_lt hk)
  have hp_old : ∀ cl' p,
      p < classPages (Function.update sl cl (swapRemove (sl cl) k) cl').length (g cl').1 →
      p < classPages (sl cl').length (g cl').1 := by
    intro cl' p hp
    by_cases h : cl' = cl
    · subst h
      simp only [Function.update_self, swapRemove_length] at hp
      rw [hpred]
      split_ifs at * <;> omega
    · simpa [Function.update_of_ne h] using hp
  refine SlabPoolRep.congr_view hgeom hm'
    (slabPoolRep_swapRemove_pool hrep hgeom hv hcl hk) (fun cl' hcl' => ?_)
    (fun c1 hc1 c2 hc2 p1 hp1 p2 hp2 =>
      hinj c1 hc1 c2 hc2 p1 (hp_old c1 p1 hp1) p2 (hp_old c2 p2 hp2))
    (slabPoolRep_swapRemove_slots (v := v) hrep hgeom hv hcl hk hcp_eq hupd)
  · by_cases h : cl' = cl
    · subst h
      simp [Function.update_self, swapRemove_length]
    · simp [Function.update_of_ne h, (hv.cc_eq cl' hcl').symm.trans (hrep.clsCount_eq cl' hcl')]

private theorem swapRemove_copy_preserves {a : SlabRemoveArgs} {v : SlabView} {m : ℕ → ℕ}
    {ar' : ℕ → ℕ} (hrep : SlabPoolRep a.cfg g sl m) (hgeom : GeomValid a.cfg g)
    (hv : SlabView.Matches a.cfg v m) (hcl : a.cl < a.cfg.numClasses)
    (hspp : a.spp = (g a.cl).1) (hsc : a.sc = (g a.cl).2) (hk : a.k < (sl a.cl).length)
    (hkeep : ∀ idx < a.cfg.maxPages * a.cfg.pageCells,
      (∀ j < a.sc,
        v.cp (a.cl * a.cfg.maxPages + a.k / a.spp) * a.cfg.pageCells +
          a.k % a.spp * a.sc + j ≠ idx) →
      ar' idx = v.ar idx)
    {cl' k' : ℕ} (hcl' : cl' < a.cfg.numClasses) (hk' : k' < (sl cl').length)
    (hne : cl' ≠ a.cl ∨ k' ≠ a.k) :
    Function.update v.ow
        (v.cp (a.cl * a.cfg.maxPages + a.k / a.spp) * a.cfg.maxSlabsPerPage + a.k % a.spp)
        (v.ow (v.cp (a.cl * a.cfg.maxPages + ((sl a.cl).length - 1) / a.spp) *
          a.cfg.maxSlabsPerPage + ((sl a.cl).length - 1) % a.spp))
        (v.cp (cl' * a.cfg.maxPages + k' / (g cl').1) * a.cfg.maxSlabsPerPage + k' % (g cl').1) =
      v.ow (v.cp (cl' * a.cfg.maxPages + k' / (g cl').1) * a.cfg.maxSlabsPerPage +
        k' % (g cl').1) ∧
    ∀ j < (g cl').2,
      ar' (v.cp (cl' * a.cfg.maxPages + k' / (g cl').1) * a.cfg.pageCells +
          k' % (g cl').1 * (g cl').2 + j) =
        v.ar (v.cp (cl' * a.cfg.maxPages + k' / (g cl').1) * a.cfg.pageCells +
          k' % (g cl').1 * (g cl').2 + j) := by
  have h1 := hv.cp_eq _ (hrep.clsPage_idx_lt hcl' hk')
  have h2 := hv.cp_eq _ (hrep.clsPage_idx_lt hcl hk)
  have hpg_k' := hv.physPage_lt hrep hcl' hk'
  have hne_ow : v.cp (cl' * a.cfg.maxPages + k' / (g cl').1) * a.cfg.maxSlabsPerPage +
      k' % (g cl').1 ≠
      v.cp (a.cl * a.cfg.maxPages + a.k / a.spp) * a.cfg.maxSlabsPerPage + a.k % a.spp := by
    rw [hspp, ← h1, ← h2]
    exact slab_owner_slot_ne hgeom hrep.clsPage_inj hcl' hcl hk' hk hne
  refine ⟨Function.update_of_ne hne_ow _ _, fun j hj =>
    hkeep _ (slab_arena_idx_lt hgeom hcl' hpg_k' hj) fun j' hj' => by
      rw [hspp, hsc, ← h1, ← h2]
      exact slab_arena_slot_ne hgeom hrep.clsPage_inj hcl hcl' hk hk' (hsc ▸ hj') hj
        (Or.inl (hne.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)))⟩

private theorem swapRemove_copy_disj {m : ℕ → ℕ} {v : SlabView} {cl k spp sc : ℕ}
    (hrep : SlabPoolRep c g sl m) (hgeom : GeomValid c g) (hv : SlabView.Matches c v m)
    (hcl : cl < c.numClasses) (hspp : spp = (g cl).1) (hsc : sc = (g cl).2)
    (hk : k < (sl cl).length) (hk_last_ne : k < (sl cl).length - 1)
    (hcp_dst : cl * c.maxPages + k / spp < c.numClasses * c.maxPages) :
    ∀ j₁ < sc, ∀ j₂ < sc,
      v.cp (cl * c.maxPages + ((sl cl).length - 1) / spp) * c.pageCells +
          ((sl cl).length - 1) % spp * sc + j₁ ≠
        v.cp (cl * c.maxPages + k / spp) * c.pageCells + k % spp * sc + j₂ := by
  intro j₁ hj₁ j₂ hj₂
  have hcp_last : cl * c.maxPages + ((sl cl).length - 1) / (g cl).1 < c.numClasses * c.maxPages :=
    hrep.clsPage_idx_lt hcl (by omega)
  have h1 := hv.cp_eq _ hcp_last
  rw [← hspp] at h1
  have h2 := hv.cp_eq _ hcp_dst
  rw [← h1, ← h2]
  simpa [← hspp, ← hsc] using slab_arena_slot_ne hgeom hrep.clsPage_inj hcl hcl
    (by omega : (sl cl).length - 1 < (sl cl).length) hk (hsc ▸ hj₁) (hsc ▸ hj₂)
    (Or.inl (Or.inr (by omega)))

private theorem framedTriple_swapRemoveSlabProg_copy {a : SlabRemoveArgs} {v : SlabView}
    {s : Memory.State} (henv : SlabPoolEnv w a.cfg) (hwf : Memory.WellFormed w s)
    (hall : a.cfg.Allocated s) (hrep : SlabPoolRep a.cfg g sl s.mem) (hgeom : GeomValid a.cfg g)
    (hv : SlabView.Matches a.cfg v s.mem) (hcl : a.cl < a.cfg.numClasses)
    (hspp : a.spp = (g a.cl).1) (hsc : a.sc = (g a.cl).2) (hk : a.k < (sl a.cl).length) :
    Memory.FramedTriple w s (if a.k < (sl a.cl).length - 1 then do
        let pDst := a.k / a.spp
        let sDst := a.k % a.spp
        if pDst < a.cfg.maxPages then do
          let pgDst ← readPackedGenProg
            (((a.cfg.base, a.cfg.clsPageOff), (a.cfg.ptrBits, a.cfg.w)),
              a.cl * a.cfg.maxPages + pDst)
          if pgDst < a.cfg.maxPages then do
            let lastOwn ← readPackedGenProg
              (((a.cfg.base, a.cfg.ownerOff), (a.cfg.ownerBits, a.cfg.w)),
                v.cp (a.cl * a.cfg.maxPages + ((sl a.cl).length - 1) / a.spp) *
                  a.cfg.maxSlabsPerPage + ((sl a.cl).length - 1) % a.spp)
            writePackedGenProg
              ((((a.cfg.base, a.cfg.ownerOff), (a.cfg.ownerBits, a.cfg.w)),
                pgDst * a.cfg.maxSlabsPerPage + sDst), lastOwn)
            Realization.forRangeProg copyCellBody
              ((((a.cfg.base, a.cfg.arenaOff), (a.cfg.cellBits, a.cfg.w)),
                v.cp (a.cl * a.cfg.maxPages + ((sl a.cl).length - 1) / a.spp) * a.cfg.pageCells +
                  ((sl a.cl).length - 1) % a.spp * a.sc),
                pgDst * a.cfg.pageCells + sDst * a.sc) a.sc
            pure (1, lastOwn)
          else pure (0, 0)
        else pure (0, 0)
      else pure (0, 0)) (6 * a.sc + 8) a.cfg.footprint
      fun ret s' => SwapCopyPost w a.cfg g sl v s a.cl a.k ret s' := by
  let kLast := (sl a.cl).length - 1
  let pgLast := v.cp (a.cl * a.cfg.maxPages + kLast / a.spp)
  by_cases hlt : a.k < kLast
  · -- Relocate the last slab's owner and `a.sc` cells into slot `a.k`.
    have hlt1 : a.k + 1 < (sl a.cl).length := by omega
    rw [ite_eq_left hlt]
    have hpDst_lt : a.k / a.spp < a.cfg.maxPages := hspp ▸ hrep.page_idx_lt hcl hk
    have hcp_dst : a.cl * a.cfg.maxPages + a.k / a.spp < a.cfg.numClasses * a.cfg.maxPages :=
      hspp ▸ hrep.clsPage_idx_lt hcl hk
    have hpgDst_lt : v.cp (a.cl * a.cfg.maxPages + a.k / a.spp) < a.cfg.maxPages :=
      hspp ▸ hv.physPage_lt hrep hcl hk
    have hpgLast_lt : pgLast < a.cfg.maxPages := by
      dsimp only [pgLast]
      exact hspp ▸ hv.physPage_lt hrep hcl (by omega : kLast < (sl a.cl).length)
    have hlast_ow_idx : pgLast * a.cfg.maxSlabsPerPage + kLast % a.spp <
        a.cfg.maxPages * a.cfg.maxSlabsPerPage :=
      hspp ▸ (slab_owner_idx_lt hgeom hcl hpgLast_lt :
        pgLast * a.cfg.maxSlabsPerPage + kLast % (g a.cl).1 <
          a.cfg.maxPages * a.cfg.maxSlabsPerPage)
    have hdst_ow_idx : v.cp (a.cl * a.cfg.maxPages + a.k / a.spp) * a.cfg.maxSlabsPerPage +
        a.k % a.spp < a.cfg.maxPages * a.cfg.maxSlabsPerPage :=
      hspp ▸ slab_owner_idx_lt hgeom hcl (hspp ▸ hpgDst_lt)
    have hr1 := framedTriple_slabRead .clsPage henv hall hcp_dst
    have hr2 := framedTriple_slabRead .owner henv hall hlast_ow_idx
    have hlast_own_eq : v.ow (pgLast * a.cfg.maxSlabsPerPage + kLast % a.spp) =
        (sl a.cl)[kLast].owner := by
      have hcpL := hv.cp_eq _ (hspp ▸ hrep.clsPage_idx_lt hcl (by omega : kLast < (sl a.cl).length))
      rw [← hv.ow_eq _ hlast_ow_idx]
      dsimp only [pgLast]
      rw [← hcpL, hspp]
      exact (hrep.slot_rep a.cl hcl kLast (by omega)).owner_eq
    obtain ⟨_, s₁, -, -, hw1, -, hfr₁, hwf₁, hv₁⟩ := (framedTriple_slabWrite .owner henv hwf hall
      hv hdst_ow_idx ((hv.ow_eq _ hlast_ow_idx) ▸ readPacked_lt _ _ _ _ _)).exists_eq
    dsimp only [SlabSlot.upd] at hv₁
    obtain ⟨_, s₂, -, -, hcp, -, hfr₂, hwf₂, ar', hv₂, hkeep, hcopy⟩ := (framedTriple_copyCellLoop
      henv hwf₁ (hall.mono (by rw [hfr₁])) hv₁
      (fun j hj => hspp ▸ hsc ▸ slab_arena_idx_lt hgeom hcl (hspp ▸ hpgLast_lt) (hsc ▸ hj))
      (fun j hj => hspp ▸ hsc ▸ slab_arena_idx_lt hgeom hcl (hspp ▸ hpgDst_lt) (hsc ▸ hj))
      (swapRemove_copy_disj hrep hgeom hv hcl hspp hsc hk hlt hcp_dst)).exists_eq
    dsimp only [SlabSlot.off, SlabSlot.bits] at hr1 hr2 hw1
    framed_triple [hpDst_lt, hv.cp_eq _ hcp_dst, hpgDst_lt, hv.ow_eq _ hlast_ow_idx]
    have hkeep' : ∀ idx < a.cfg.maxPages * a.cfg.pageCells,
        (∀ j < a.sc, v.cp (a.cl * a.cfg.maxPages + a.k / a.spp) * a.cfg.pageCells +
          a.k % a.spp * a.sc + j ≠ idx) → ar' idx = v.ar idx :=
      fun idx hidx hne' => hkeep idx hidx fun j hj => (hne' j hj).symm
    exact ⟨by simp [swapRemoveRet, hlt1, kLast, hlast_own_eq], hfr₂.trans hfr₁, hwf₂, _, ar', hv₂,
      fun _ => by simp [pgLast, kLast, hspp, Function.update_self],
      fun _ j hj => by simpa [hspp, hsc] using hcopy j (hsc ▸ hj),
      fun _ hcl' _ hk' hne =>
        (swapRemove_copy_preserves hrep hgeom hv hcl hspp hsc hk hkeep' hcl' hk' hne).1,
      fun _ hcl' _ hk' hne =>
        (swapRemove_copy_preserves hrep hgeom hv hcl hspp hsc hk hkeep' hcl' hk' hne).2⟩
  · -- Removing the last slot itself requires no relocation writes.
    have hlt1 : ¬(a.k + 1 < (sl a.cl).length) := by omega
    rw [ite_eq_right hlt]
    refine (FramedTriple.pure ⟨by simp [swapRemoveRet, hlt1], rfl, hwf, v.ow, v.ar, hv,
      fun h => absurd h hlt1, fun h => absurd h hlt1, fun _ _ _ _ _ => rfl,
      fun _ _ _ _ _ _ _ => rfl⟩ : Memory.FramedTriple _ _ _ 0 _ _).mono
      (Nat.zero_le _) fun _ _ => id

private theorem framedTriple_swapRemoveSlabProg_reclaim {v : SlabView} {sLast pgLast : ℕ}
    {s : Memory.State} (henv : SlabPoolEnv w c) (hwf : Memory.WellFormed w s)
    (hall : c.Allocated s) (hv : SlabView.Matches c v s.mem) (hpg_lt : pgLast < c.maxPages)
    (hfh_lt : v.fh < 2 ^ c.ptrBits) :
    Memory.FramedTriple w s (if sLast = 0 then
        poolPushProg ⟨c.base, c.freeHeadOff, c.freeNextOff, c.ptrBits, c.w, pgLast⟩
      else pure ()) 6 c.footprint fun _ s' =>
        s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧ SlabView.Matches c { v with
          fh := if sLast = 0 then pgLast + 1 else v.fh,
          fn := if sLast = 0 then Function.update v.fn pgLast v.fh else v.fn } s'.mem := by
  have hw_c : 0 < c.w := henv.w_eq ▸ henv.w_pos
  by_cases hs0 : sLast = 0
  · simp only [hs0, ↓reduceIte]
    exact (framedTriple_poolPushProg (R := c.region) 0 2 (by decide) henv.w_eq henv.w_pos
      henv.ptrBits_le henv.maxPages_lt hwf hall henv.disjoint (base := c.base)
      (fhOff := c.freeHeadOff) (nextOff := c.freeNextOff) rfl rfl hpg_lt
      (hv.fh_eq ▸ hfh_lt)).mono le_rfl fun _ s' ⟨hfr', hwf', hfh', hfn', hother⟩ =>
        ⟨hfr', hwf', hfh',
        (hother 1 (by decide) (by decide) _ le_rfl (Nat.lt_succ_self _)).trans hv.bp_eq,
        fun x hx => (hfn' x hx).trans (by
          by_cases hxp : x = pgLast
          · subst hxp
            simp [hv.fh_eq]
          · simp [Function.update_of_ne hxp, hv.fn_eq x hx]),
        fun _ h => (region_readPacked_of_mem_eq hw_c (hother 3 (by decide) (by decide)) rfl h).trans
          (hv.cc_eq _ h),
        fun _ h => (region_readPacked_of_mem_eq hw_c (hother 4 (by decide) (by decide)) rfl h).trans
          (hv.cp_eq _ h),
        fun _ h => (region_readPacked_of_mem_eq hw_c (hother 5 (by decide) (by decide)) rfl h).trans
          (hv.ow_eq _ h),
        fun _ h => (region_readPacked_of_mem_eq hw_c (hother 6 (by decide) (by decide)) rfl h).trans
          (hv.ar_eq _ h)⟩
  · simp only [hs0, ↓reduceIte]
    exact FramedTriple.pure ⟨rfl, hwf, hv⟩

private theorem framedTriple_swapRemoveSlabProg_tail {a : SlabRemoveArgs} {v : SlabView}
    {s s₁ : Memory.State} {ret : ℕ × ℕ} (henv : SlabPoolEnv w a.cfg) (hall₁ : a.cfg.Allocated s₁)
    (hrep : SlabPoolRep a.cfg g sl s.mem) (hgeom : GeomValid a.cfg g)
    (hv : SlabView.Matches a.cfg v s.mem) (hcl : a.cl < a.cfg.numClasses)
    (hspp : a.spp = (g a.cl).1) (hk : a.k < (sl a.cl).length)
    (hspp_pos : 0 < (g a.cl).1) (hspp_le : (g a.cl).1 ≤ a.cfg.maxSlabsPerPage)
    (hpLast_lt : ((sl a.cl).length - 1) / a.spp < a.cfg.maxPages)
    (hpgLast_lt : v.cp (a.cl * a.cfg.maxPages + ((sl a.cl).length - 1) / a.spp) < a.cfg.maxPages)
    (hcopy : SwapCopyPost w a.cfg g sl v s a.cl a.k ret s₁) :
    Memory.FramedTriple w s₁ (writePackedGenProg
        ((((a.cfg.base, a.cfg.clsCountOff), (a.cfg.ptrBits, a.cfg.w)), a.cl),
          (sl a.cl).length - 1) >>= fun _ =>
      (if ((sl a.cl).length - 1) % a.spp = 0 then
          poolPushProg ⟨a.cfg.base, a.cfg.freeHeadOff, a.cfg.freeNextOff, a.cfg.ptrBits, a.cfg.w,
            v.cp (a.cl * a.cfg.maxPages + ((sl a.cl).length - 1) / a.spp)⟩
        else pure ()) >>= fun _ => pure ret) (4 + (6 + 0)) a.cfg.footprint fun res s' =>
      (if h : a.k + 1 < (sl a.cl).length then
        res = (1, ((sl a.cl)[(sl a.cl).length - 1]'(Nat.sub_lt (Nat.zero_lt_of_lt h)
          Nat.one_pos)).owner)
      else res = (0, 0)) ∧
      SlabPoolRep a.cfg g (Function.update sl a.cl (swapRemove (sl a.cl) a.k)) s'.mem ∧
      s'.frontier = s.frontier ∧ Memory.WellFormed w s' := by
  obtain ⟨ow', ar', hv₁, hupd⟩ := hcopy.ex_maps
  have hkLast_lt_pb : (sl a.cl).length - 1 < 2 ^ a.cfg.ptrBits := by
    have := ((Nat.div_lt_iff_lt_mul (hspp ▸ hspp_pos)).mp hpLast_lt).trans_le
      (Nat.mul_le_mul_left _ (hspp ▸ hspp_le))
    exact lt_of_lt_of_le (by omega) (le_of_lt henv.maxSlabs_lt)
  -- Decrement `clsCount[a.cl]` and conditionally reclaim the now-empty tail page.
  obtain ⟨_, s₂, -, -, hw1, -, hfr₂, hwf₂, hv₂⟩ :=
    (framedTriple_slabWrite .clsCount henv hcopy.wf hall₁ hv₁ hcl hkLast_lt_pb).exists_eq
  have hall₂ : a.cfg.Allocated s₂ := hall₁.mono (by rw [hfr₂])
  have hfh_lt : v.fh < 2 ^ a.cfg.ptrBits :=
    lt_of_le_of_lt (hv.fh_eq ▸ (PoolInv.freeHead_le hrep.poolInv).trans
      hrep.poolInv.bp_le) henv.maxPages_lt
  obtain ⟨_, s₃, -, -, hrec, -, hfr₃, hwf₃, hv₃⟩ :=
    (framedTriple_swapRemoveSlabProg_reclaim henv hwf₂ hall₂ hv₂ hpgLast_lt hfh_lt).exists_eq
  dsimp only [SlabSlot.off, SlabSlot.bits] at hw1
  framed_triple
  refine ⟨?_, slabPoolRep_swapRemove_view hrep hgeom hv hcl hk hupd
    (by simpa [← hspp, SlabSlot.upd] using hv₃),
    hfr₃.trans (hfr₂.trans hcopy.frontier_eq), hwf₃⟩
  have hret := hcopy.ret_eq
  dsimp only [swapRemoveRet] at hret
  split_ifs at hret ⊢ <;> exact hret

end SwapRemoveHelpers

/-! ## `FramedTriple` Specification and `Realizes .exact` Certificate -/

/-- Framed specification for `swapRemoveSlabProg`: removes slab `a.k` from class `a.cl` by
copying the last slab into slot `a.k` (when `a.k + 1 < (sl a.cl).length`) and reclaiming the tail
page when it becomes empty, preserves the frontier and `WellFormed w`, and runs in cost at most
`6 * a.sc + 22`. -/
theorem framedTriple_swapRemoveSlabProg {w : ℕ} {a : SlabRemoveArgs} {g : ℕ → ℕ × ℕ}
    {sl : ℕ → List SlabEntry} {s : Memory.State} (henv : SlabPoolEnv w a.cfg)
    (hwf : Memory.WellFormed w s) (hall : a.cfg.Allocated s) (hrep : SlabPoolRep a.cfg g sl s.mem)
    (hgeom : GeomValid a.cfg g) (hcl : a.cl < a.cfg.numClasses) (hspp : a.spp = (g a.cl).1)
    (hsc : a.sc = (g a.cl).2) (hk : a.k < (sl a.cl).length) :
    Memory.FramedTriple w s (swapRemoveSlabProg a) (6 * a.sc + 22) a.cfg.footprint fun res s' =>
      (if h : a.k + 1 < (sl a.cl).length then
        res = (1, ((sl a.cl)[(sl a.cl).length - 1]'(Nat.sub_lt (Nat.zero_lt_of_lt h)
          Nat.one_pos)).owner)
      else res = (0, 0)) ∧
      SlabPoolRep a.cfg g (Function.update sl a.cl (swapRemove (sl a.cl) a.k)) s'.mem ∧
      s'.frontier = s.frontier ∧ Memory.WellFormed w s' := by
  let c := a.cfg
  let v := SlabView.ofMem c s.mem
  have hv : SlabView.Matches c v s.mem := SlabView.ofMem_matches c s.mem
  have hspp_pos := hgeom.spp_pos a.cl hcl
  have hspp_le := hgeom.spp_le a.cl hcl
  have hsc_div : a.sc ≤ c.pageCells / a.spp := hspp ▸ hsc ▸ hgeom.sc_le_div hcl
  have hkLast_lt : (sl a.cl).length - 1 < (sl a.cl).length :=
    Nat.sub_lt (Nat.zero_lt_of_lt hk) Nat.one_pos
  have hpLast_lt : ((sl a.cl).length - 1) / a.spp < c.maxPages :=
    hspp ▸ hrep.page_idx_lt hcl hkLast_lt
  have hcp_last : a.cl * c.maxPages + ((sl a.cl).length - 1) / a.spp <
      c.numClasses * c.maxPages := hspp ▸ hrep.clsPage_idx_lt hcl hkLast_lt
  have hpgLast_lt : v.cp (a.cl * c.maxPages + ((sl a.cl).length - 1) / a.spp) < c.maxPages :=
    hspp ▸ hv.physPage_lt hrep hcl hkLast_lt
  -- Step through the header reads (`clsCount` and tail `clsPage`), then compose copy + tail.
  have hr1 := framedTriple_slabRead .clsCount henv hall hcl
  have hr2 := framedTriple_slabRead .clsPage henv hall hcp_last
  dsimp only [SlabSlot.off, SlabSlot.bits] at hr1 hr2
  refine (?_ : Memory.FramedTriple w s _ (2 + (2 + ((6 * a.sc + 8) + (4 + (6 + 0)))))
    _ _).mono (by omega) fun _ _ h => h
  dsimp only [swapRemoveSlabProg]
  rw [ite_eq_left ⟨hcl, hspp ▸ hspp_pos, hspp ▸ hspp_le, hsc_div⟩]
  framed_triple_step
  rw [hrep.clsCount_eq a.cl hcl, ite_eq_left ⟨Nat.zero_lt_of_lt hk, hk⟩, ite_eq_left hpLast_lt]
  framed_triple_step
  rw [hv.cp_eq _ hcp_last, ite_eq_left hpgLast_lt]
  simpa only [ite_bind, bind_assoc, pure_bind] using
    FramedTriple.call (framedTriple_swapRemoveSlabProg_copy henv hwf hall hrep hgeom hv hcl
      hspp hsc hk) Set.Subset.rfl
      fun ret s₁ hcopy _ =>
        framedTriple_swapRemoveSlabProg_tail henv (hall.mono (by rw [hcopy.frontier_eq])) hrep
          hgeom hv hcl hspp hk hspp_pos hspp_le hpLast_lt hpgLast_lt hcopy

private def copyCellBodySafe (w : ℕ)
    (q : (((((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ)) (_s : Memory.State) : Prop :=
  let (((((base, arenaOff), (cellBits, cw)), srcBase), dstBase), j) := q
  ∃ N : ℕ, cw = w ∧ 0 < w ∧ cellBits ≤ w ∧ srcBase + j < N ∧ dstBase + j < N ∧
    Fits w (srcBase + j) ∧ Fits w (dstBase + j) ∧
    Fits w (base + arenaOff + packedWords N cellBits w)

private theorem realizes_copyCellBody :
    Realizes .exact copyCellBody WordEncoding.encode WordEncoding.encode
      copyCellBodySafe (fun _ _ => 0) := by
  realize [realizes_readPackedGen, realizes_writePackedGen]
  all_goals
    rcases h with ⟨N, rfl, hw, hcb, hsrc, hdst, hsj, hdj, hfit⟩
    first
    | exact ⟨N, rfl, hw, hcb, hsrc, hfit⟩
    | exact ⟨N, rfl, hw, hcb, hdst, hfit⟩
    | exact hsj | exact hdj

private theorem realizes_copyCellLoop :
    Realizes .exact (fun (env, sc) => Realization.forRangeProg copyCellBody env sc)
      WordEncoding.encode WordEncoding.encode
      (fun w (((((base, arenaOff), (cellBits, cw)), srcBase), dstBase), sc) _ =>
        ∃ N : ℕ, cw = w ∧ 0 < w ∧ cellBits ≤ w ∧
          (∀ j < sc, srcBase + j < N) ∧ (∀ j < sc, dstBase + j < N) ∧
          Fits w N ∧ Fits w (base + arenaOff + packedWords N cellBits w))
      (fun _ _ => 0) :=
  Realization.realizes_forRangeProg_stateless realizes_copyCellBody
    (fun _ _ => by
      dsimp only [copyCellBody, memoryCost, StateTransitionSpec.totalCost,
        StateTransitionSpec.clientHistory, StateTransitionSpec.runClient,
        readPackedGenProg, readPackedProg]
      simp [Memory.spec, Memory.charge])
    fun _ _ _ _ _ ⟨N, hcw, hw, hcb, hsrc, hdst, hN, hfit⟩ k hk _ =>
      ⟨N, hcw, hw, hcb, hsrc k hk, hdst k hk, (hsrc k hk).trans hN, (hdst k hk).trans hN, hfit⟩

private theorem slab_arena_base_fits {w pg s spp sc pageCells maxPages : ℕ}
    (hpg : pg < maxPages) (hspp : 0 < spp) (hsc : sc ≤ pageCells / spp)
    (hcap : Fits w (maxPages * pageCells)) :
    Fits w (pg * pageCells + s % spp * sc) := by
  by_cases hpc : pageCells = 0
  · have : sc = 0 := by
      rw [hpc, Nat.zero_div] at hsc
      exact Nat.eq_zero_of_le_zero hsc
    simp only [hpc, this, Nat.mul_zero, Nat.add_zero]
    exact Nat.two_pow_pos w
  · by_cases hsc0 : sc = 0
    · simp only [hsc0, Nat.mul_zero, Nat.add_zero]
      exact lt_trans (Nat.mul_lt_mul_of_pos_right hpg (Nat.pos_of_ne_zero hpc)) hcap
    · have hmul : spp * sc ≤ pageCells :=
        Nat.mul_comm sc spp ▸ (Nat.le_div_iff_mul_le hspp).mp hsc
      have h2 : s % spp * sc < pageCells :=
        (Nat.mul_lt_mul_of_pos_right (Nat.mod_lt s hspp) (Nat.pos_of_ne_zero hsc0)).trans_le hmul
      exact lt_trans (by simpa only [Nat.mul_comm] using Nat.mul_add_lt_mul_of_lt_of_lt hpg h2) hcap

/-- Uniform parameter-free `Realizes .exact` certificate for `swapRemoveSlabProg`. -/
theorem realizes_swapRemoveSlabProg :
    Realizes .exact swapRemoveSlabProg slabRemoveArgsWords WordEncoding.encode
      (fun w a _ => SlabPoolEnv w a.cfg) (fun _ _ => 0) := by
  realize [realizes_poolPushProg, realizes_readPackedGen, realizes_writePackedGen,
    realizes_copyCellLoop]
  all_goals first
    | exact h.w_eq | exact h.w_pos | exact h.ptrBits_le
    | exact ⟨d.cfg.maxPages, h.maxPages_lt, by omega, h.freeNextEnd_fits⟩
    | exact h.fits.wordFits 0 rfl
    | (refine h.slotSafe .clsCount ?_
       dsimp only [SlabSlot.len]
       omega)
    | (refine h.slotSafe .clsPage ?_
       dsimp only [SlabSlot.len]
       rw [Nat.mul_comm]
       exact Nat.mul_add_lt_mul_of_lt_of_lt (by omega) (by omega))
    | (refine h.slotSafe .owner ?_
       dsimp only [SlabSlot.len]
       rw [Nat.mul_comm]
       exact Nat.mul_add_lt_mul_of_lt_of_lt (by omega)
         (lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)))
    | exact ⟨d.cfg.maxPages * d.cfg.pageCells, h.w_eq, h.w_pos, h.cellBits_le,
        fun j hj => slab_arena_idx_lt_total (by omega) (by omega) (by omega) hj,
        fun j hj => slab_arena_idx_lt_total (by omega) (by omega) (by omega) hj,
        h.arenaCap_fits, by simpa only [← h.w_eq, SlabPoolConfig.region] using h.fits 6⟩
    | (refine lt_trans ?_ h.clsPageCap_fits
       rw [Nat.mul_comm]
       exact Nat.mul_add_lt_mul_of_lt_of_lt (by omega) (by omega))
    | (refine lt_trans ?_ h.maxSlabs_fits
       rw [Nat.mul_comm]
       exact Nat.mul_add_lt_mul_of_lt_of_lt (by omega)
         (lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)))
    | exact slab_arena_base_fits (by omega) (by omega) (by omega) h.arenaCap_fits
    | fits [h.maxPages_fits, h.maxSlabs_fits]
    | omega

end Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool

end
