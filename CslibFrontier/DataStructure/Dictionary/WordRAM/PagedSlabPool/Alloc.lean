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
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Paged Slab Pool: Slab Allocation Operation

This module defines `allocSlabProg`, its framed correctness-and-cost specification
(`framedTriple_allocSlabProg`, cost at most `19`), and its uniform parameter-free `Realizes .exact`
certificate (`realizes_allocSlabProg`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.allocSlabProg`: allocates a new slab in
  size class `a.cl` with owner `a.owner`, popping a fresh page from the page pool when
  `cnt % a.spp = 0`, and returns its new slab index.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.framedTriple_allocSlabProg`: framed
  correctness-and-cost specification preserving `SlabPoolRep`, `frontier`, and `WellFormed w` in
  cost at most `19`.
* `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.realizes_allocSlabProg`: uniform
  parameter-free `Realizes .exact` certificate with zero local work.

## Implementation notes

The proof factors the page-acquisition phase (`slab_alloc_getPage_fresh` vs.
`slab_alloc_getPage_reuse`) behind a single intermediate postcondition structure `AllocPagePost`,
and then completes the owner and class-count writes uniformly in `framedTriple_allocSlabProg_tail`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.IntrusiveDListPool
open Finset

/-! ## `allocSlabProg` Definition -/

/-- Allocate a new slab in class `a.cl` with owner `a.owner`, allocating a page if needed, and
return its new slab index. -/
def allocSlabProg (a : SlabAllocArgs) : Memory.Prog ℕ :=
  let c := a.cfg
  if a.cl < c.numClasses ∧ 0 < a.spp ∧ a.spp ≤ c.maxSlabsPerPage then do
    let cnt ← readPackedGenProg (((c.base, c.clsCountOff), (c.ptrBits, c.w)), a.cl)
    if cnt < c.maxPages * c.maxSlabsPerPage then do
      let p := cnt / a.spp
      let s := cnt % a.spp
      if p < c.maxPages then do
        let pg ←
          if s = 0 then do
            let pgNew ← poolPopProg
              ⟨c.base, c.freeHeadOff, c.bumpOff, c.freeNextOff, c.ptrBits, c.w, c.maxPages⟩
            if pgNew < c.maxPages then do
              writePackedGenProg
                ((((c.base, c.clsPageOff), (c.ptrBits, c.w)), a.cl * c.maxPages + p), pgNew)
              pure pgNew
            else pure 0
          else
            readPackedGenProg
              (((c.base, c.clsPageOff), (c.ptrBits, c.w)), a.cl * c.maxPages + p)
        if pg < c.maxPages then do
          writePackedGenProg
            ((((c.base, c.ownerOff), (c.ownerBits, c.w)), pg * c.maxSlabsPerPage + s), a.owner)
          writePackedGenProg
            ((((c.base, c.clsCountOff), (c.ptrBits, c.w)), a.cl), cnt + 1)
          pure cnt
        else pure 0
      else pure 0
    else pure 0
  else pure 0

/-! ## Page-Acquisition and Representation Update Helpers -/

section AllocHelpers

variable {w : ℕ} {c : SlabPoolConfig} {g : ℕ → ℕ × ℕ} {sl : ℕ → List SlabEntry}

/-- Per-class page counts after appending one slab to class `cl`. -/
private abbrev allocPageCount (g : ℕ → ℕ × ℕ) (sl : ℕ → List SlabEntry) (cl cl' : ℕ) : ℕ :=
  if cl' = cl then classPages ((sl cl).length + 1) (g cl).1
  else classPages (sl cl').length (g cl').1

private theorem activePagesView_congr_count {cp : ℕ → ℕ} {lenA lenB : ℕ → ℕ}
    (hlen : ∀ cl', lenA cl' = lenB cl') :
    activePagesView c lenA cp = activePagesView c lenB cp := by
  ext x
  simp only [activePagesView, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  constructor <;> rintro ⟨cl, hcl, q, hq, rfl⟩ <;> refine ⟨cl, hcl, q, ?_, rfl⟩
  · rwa [← hlen cl]
  · rwa [hlen cl]

/-- Intermediate state established after acquiring (or reusing) the target page `pg` for a new
slab in class `cl`, before writing the slab owner and incremented class count. -/
private structure AllocPagePost (w : ℕ) (c : SlabPoolConfig) (g : ℕ → ℕ × ℕ)
    (sl : ℕ → List SlabEntry) (s : Memory.State) (cl spp pg : ℕ) (s' : Memory.State) : Prop where
  pg_lt : pg < c.maxPages
  frontier_eq : s'.frontier = s.frontier
  wf : Memory.WellFormed w s'
  poolInv : PoolInv c.maxPages
    (activePagesView c (allocPageCount g sl cl) (SlabView.ofMem c s'.mem).cp)
    (SlabView.ofMem c s'.mem).fh (SlabView.ofMem c s'.mem).bp (SlabView.ofMem c s'.mem).fn
  cc_eq : ∀ cl' < c.numClasses, (SlabView.ofMem c s'.mem).cc cl' = (sl cl').length
  cp_inj : ClsPageInj c (allocPageCount g sl cl) (SlabView.ofMem c s'.mem).cp
  cp_new : (SlabView.ofMem c s'.mem).cp (cl * c.maxPages + (sl cl).length / spp) = pg
  cp_old : ∀ cl' < c.numClasses, ∀ k' < (sl cl').length,
    (SlabView.ofMem c s'.mem).cp (cl' * c.maxPages + k' / (g cl').1) =
      readPacked (c.base + c.clsPageOff) c.ptrBits c.w s.mem (cl' * c.maxPages + k' / (g cl').1)
  ar_old : ∀ i < c.maxPages * c.pageCells,
    (SlabView.ofMem c s'.mem).ar i = readPacked (c.base + c.arenaOff) c.cellBits c.w s.mem i
  ow_old : ∀ i < c.maxPages * c.maxSlabsPerPage,
    (SlabView.ofMem c s'.mem).ow i = readPacked (c.base + c.ownerOff) c.ownerBits c.w s.mem i

private theorem slab_alloc_activePages_eq {m : ℕ → ℕ} {v₁ v₂ : SlabView} {cl spp pg : ℕ}
    (hrep : SlabPoolRep c g sl m) (hgeom : GeomValid c g) (hcl : cl < c.numClasses)
    (hspp : spp = (g cl).1) (hmod : (sl cl).length % spp = 0)
    (hp_lt : (sl cl).length / spp < c.maxPages)
    (hcp₁ : ∀ i < c.numClasses * c.maxPages,
      v₁.cp i = readPacked (c.base + c.clsPageOff) c.ptrBits c.w m i)
    (hcp₂ : ∀ i < c.numClasses * c.maxPages,
      v₂.cp i = Function.update v₁.cp (cl * c.maxPages + (sl cl).length / spp) pg i) :
    activePagesView c (allocPageCount g sl cl) v₂.cp = insert pg (activePages c g sl m) := by
  have hp_eq : (sl cl).length / spp = classPages (sl cl).length (g cl).1 :=
    hspp ▸ div_eq_classPages_of_mod_eq_zero (hspp ▸ hgeom.spp_pos cl hcl) hmod
  have hcp_idx : cl * c.maxPages + (sl cl).length / spp < c.numClasses * c.maxPages := by nlinarith
  ext x
  simp only [activePages, activePagesView, allocPageCount, Finset.mem_insert, Finset.mem_biUnion,
    Finset.mem_range, Finset.mem_image]
  constructor
  · -- Forward inclusion: the new page index gives `pg`; all prior indices stay in `activePages`.
    rintro ⟨cl', hcl', q, hq, rfl⟩
    by_cases hc_eq : cl' = cl
    · rcases hc_eq with rfl
      simp only [ite_true, classPages_succ (hgeom.spp_pos cl' hcl'), hspp ▸ hmod] at hq
      by_cases hq_eq : q = classPages (sl cl').length (g cl').1
      · subst hq_eq
        left
        rw [hcp₂ _ (hp_eq ▸ hcp_idx), ← hp_eq, Function.update_self]
      · right
        have hq_lt : q < classPages (sl cl').length (g cl').1 := by omega
        have hne : cl' * c.maxPages + q ≠ cl' * c.maxPages + (sl cl').length / spp := by
          rw [hp_eq]
          omega
        refine ⟨cl', hcl', q, hq_lt, ?_⟩
        have hcp_le := hrep.classPages_le_maxPages hcl'
        rw [hcp₂ _ (by nlinarith), Function.update_of_ne hne]
        exact (hcp₁ _ (by nlinarith)).symm
    · simp only [ite_eq_right hc_eq] at hq
      right
      have hql := lt_of_lt_of_le hq (hrep.classPages_le_maxPages hcl')
      have hne : cl' * c.maxPages + q ≠ cl * c.maxPages + (sl cl).length / spp := by
        intro heq
        obtain ⟨_, hc'⟩ := Nat.eq_of_add_mul_eq hql hp_lt
          ((Nat.add_comm _ _).trans (heq.trans (Nat.add_comm _ _)))
        exact hc_eq hc'
      refine ⟨cl', hcl', q, hq, ?_⟩
      rw [hcp₂ _ (by nlinarith), Function.update_of_ne hne]
      exact (hcp₁ _ (by nlinarith)).symm
  · -- Reverse inclusion: `pg` is witnessed at `(cl, cnt / spp)`, old pages at their old indices.
    rintro (rfl | ⟨cl', hcl', q, hq, rfl⟩)
    · refine ⟨cl, hcl, (sl cl).length / spp, ?_, ?_⟩
      · simp only [ite_true, classPages_succ (hgeom.spp_pos cl hcl), hspp ▸ hmod]
        omega
      · exact (hcp₂ _ hcp_idx).trans (Function.update_self _ _ _)
    · have hql := lt_of_lt_of_le hq (hrep.classPages_le_maxPages hcl')
      refine ⟨cl', hcl', q, ?_, ?_⟩
      · split_ifs with hc_eq
        · subst hc_eq
          rw [classPages_succ (hgeom.spp_pos cl' hcl'), ite_eq_left (hspp ▸ hmod)]
          omega
        · exact hq
      · have hne : cl' * c.maxPages + q ≠ cl * c.maxPages + (sl cl).length / spp := by
          intro heq
          obtain ⟨hq', hc'⟩ := Nat.eq_of_add_mul_eq hql hp_lt
            ((Nat.add_comm _ _).trans (heq.trans (Nat.add_comm _ _)))
          subst hc'
          rw [hp_eq] at hq'
          omega
        rw [hcp₂ _ (by nlinarith), Function.update_of_ne hne]
        exact hcp₁ _ (by nlinarith)

private theorem slab_alloc_cp_val_old {m : ℕ → ℕ} {v₁ v₂ : SlabView} {cl spp pg cl' q : ℕ}
    (hrep : SlabPoolRep c g sl m) (hgeom : GeomValid c g) (hcl : cl < c.numClasses)
    (hspp : spp = (g cl).1) (hmod : (sl cl).length % spp = 0)
    (hp_lt : (sl cl).length / spp < c.maxPages)
    (hcp₁ : ∀ i < c.numClasses * c.maxPages,
      v₁.cp i = readPacked (c.base + c.clsPageOff) c.ptrBits c.w m i)
    (hcp₂ : ∀ i < c.numClasses * c.maxPages,
      v₂.cp i = Function.update v₁.cp (cl * c.maxPages + (sl cl).length / spp) pg i)
    (hcl' : cl' < c.numClasses) (hq : q < allocPageCount g sl cl cl')
    (hne : cl' ≠ cl ∨ q ≠ (sl cl).length / spp) :
    q < classPages (sl cl').length (g cl').1 ∧
      v₂.cp (cl' * c.maxPages + q) =
        readPacked (c.base + c.clsPageOff) c.ptrBits c.w m (cl' * c.maxPages + q) := by
  have hp_eq : (sl cl).length / spp = classPages (sl cl).length (g cl).1 :=
    hspp ▸ div_eq_classPages_of_mod_eq_zero (hspp ▸ hgeom.spp_pos cl hcl) hmod
  have hq_old : q < classPages (sl cl').length (g cl').1 := by
    by_cases hc : cl' = cl
    · subst hc
      simp only [allocPageCount, ite_true, classPages_succ (hgeom.spp_pos cl' hcl'),
        hspp ▸ hmod] at hq
      have hqne : q ≠ classPages (sl cl').length (g cl').1 := by
        rcases hne with h | h
        · exact absurd rfl h
        · rw [← hp_eq]
          exact h
      omega
    · simpa only [allocPageCount, ite_eq_right hc] using hq
  have hql := lt_of_lt_of_le hq_old (hrep.classPages_le_maxPages hcl')
  have hidx_ne : cl' * c.maxPages + q ≠ cl * c.maxPages + (sl cl).length / spp := by
    intro heq
    obtain ⟨hq', hc'⟩ := Nat.eq_of_add_mul_eq hql hp_lt
      ((Nat.add_comm _ _).trans (heq.trans (Nat.add_comm _ _)))
    rcases hne with h | h
    · exact h hc'
    · exact h hq'
  refine ⟨hq_old, ?_⟩
  rw [hcp₂ _ (by nlinarith), Function.update_of_ne hidx_ne]
  exact hcp₁ _ (by nlinarith)

private theorem slab_alloc_cp_inj {m : ℕ → ℕ} {v₁ v₂ : SlabView} {cl spp pg : ℕ}
    (hrep : SlabPoolRep c g sl m) (hgeom : GeomValid c g) (hcl : cl < c.numClasses)
    (hspp : spp = (g cl).1) (hmod : (sl cl).length % spp = 0)
    (hp_lt : (sl cl).length / spp < c.maxPages) (hpg_act : pg ∉ activePages c g sl m)
    (hcp₁ : ∀ i < c.numClasses * c.maxPages,
      v₁.cp i = readPacked (c.base + c.clsPageOff) c.ptrBits c.w m i)
    (hcp₂ : ∀ i < c.numClasses * c.maxPages,
      v₂.cp i = Function.update v₁.cp (cl * c.maxPages + (sl cl).length / spp) pg i) :
    ClsPageInj c (allocPageCount g sl cl) v₂.cp := by
  intro c1 hc1 c2 hc2 p1 hp1 p2 hp2 heq
  have hcp_idx : cl * c.maxPages + (sl cl).length / spp < c.numClasses * c.maxPages := by nlinarith
  have hnew : v₂.cp (cl * c.maxPages + (sl cl).length / spp) = pg :=
    (hcp₂ _ hcp_idx).trans (Function.update_self _ _ _)
  by_cases h1 : c1 = cl ∧ p1 = (sl cl).length / spp
  · by_cases h2 : c2 = cl ∧ p2 = (sl cl).length / spp
    · exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
    · obtain ⟨hp2_old, hv2_eq⟩ := slab_alloc_cp_val_old hrep hgeom hcl hspp hmod hp_lt hcp₁ hcp₂
        hc2 hp2 (not_and_or.mp h2)
      exfalso
      apply hpg_act
      have h1' : v₂.cp (c1 * c.maxPages + p1) = pg := h1.1 ▸ h1.2 ▸ hnew
      rw [← h1', heq, hv2_eq]
      simp only [activePages, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
      exact ⟨c2, hc2, p2, hp2_old, rfl⟩
  · obtain ⟨hp1_old, hv1_eq⟩ := slab_alloc_cp_val_old hrep hgeom hcl hspp hmod hp_lt hcp₁ hcp₂
      hc1 hp1 (not_and_or.mp h1)
    by_cases h2 : c2 = cl ∧ p2 = (sl cl).length / spp
    · exfalso
      apply hpg_act
      have h2' : v₂.cp (c2 * c.maxPages + p2) = pg := h2.1 ▸ h2.2 ▸ hnew
      rw [← h2', ← heq, hv1_eq]
      simp only [activePages, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
      exact ⟨c1, hc1, p1, hp1_old, rfl⟩
    · obtain ⟨hp2_old, hv2_eq⟩ := slab_alloc_cp_val_old hrep hgeom hcl hspp hmod hp_lt hcp₁ hcp₂
        hc2 hp2 (not_and_or.mp h2)
      exact hrep.clsPage_inj c1 hc1 c2 hc2 p1 hp1_old p2 hp2_old
        (hv1_eq.symm.trans (heq.trans hv2_eq))

private theorem div_lt_maxPages_of_total {cl spp : ℕ} (hcl : cl < c.numClasses)
    (hspp : spp = (g cl).1) (hspp_pos : 0 < (g cl).1) (hmod : (sl cl).length % spp = 0)
    (htp : totalPages c.numClasses g sl < c.maxPages) : (sl cl).length / spp < c.maxPages := by
  dsimp only [totalPages] at htp
  have hle : classPages (sl cl).length (g cl).1 ≤
      ∑ x ∈ Finset.range c.numClasses, classPages (sl x).length (g x).1 :=
    Finset.single_le_sum (f := fun x => classPages (sl x).length (g x).1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hcl)
  have hp_eq : (sl cl).length / spp = classPages (sl cl).length (g cl).1 := by
    rw [hspp]
    exact div_eq_classPages_of_mod_eq_zero hspp_pos (hspp ▸ hmod)
  omega

private theorem slab_alloc_getPage_fresh {s : Memory.State} {cl spp : ℕ}
    (henv : SlabPoolEnv w c) (hwf : Memory.WellFormed w s) (hall : c.Allocated s)
    (hrep : SlabPoolRep c g sl s.mem) (hgeom : GeomValid c g)
    (hcl : cl < c.numClasses) (hspp : spp = (g cl).1)
    (hmod : (sl cl).length % spp = 0) (htp : totalPages c.numClasses g sl < c.maxPages) :
    Memory.FramedTriple w s (do
      let pgNew ← poolPopProg
        ⟨c.base, c.freeHeadOff, c.bumpOff, c.freeNextOff, c.ptrBits, c.w, c.maxPages⟩
      if pgNew < c.maxPages then do
        writePackedGenProg
          ((((c.base, c.clsPageOff), (c.ptrBits, c.w)), cl * c.maxPages + (sl cl).length / spp),
            pgNew)
        pure pgNew
      else pure 0) 9 c.footprint fun pg s' => AllocPagePost w c g sl s cl spp pg s' := by
  have hw_c : 0 < c.w := henv.w_eq ▸ henv.w_pos
  have hlt : #(activePages c g sl s.mem) < c.maxPages := by
    rwa [hrep.card_activePages_eq_totalPages]
  -- Pop a fresh page `pg` from the page pool and preserve the four non-pool packed arrays.
  obtain ⟨pg, s₁, -, -, hpop, -, hpg_lt, hpg_act, hfr₁, hwf₁, hpool₁, hmem₁⟩ :=
    (framedTriple_poolPopProg (R := c.region) 0 1 2 (by decide) (by decide) (by decide)
      henv.w_eq henv.w_pos henv.ptrBits_le henv.maxPages_lt hwf hall henv.disjoint
      rfl rfl rfl hrep.poolInv hlt).exists_eq
  have hcongr : ∀ (s0 : SlabSlot), s0.reg ≠ 0 → s0.reg ≠ 1 → ∀ x < s0.len c,
      readPacked (c.base + s0.off c) (s0.bits c) c.w s₁.mem x =
      readPacked (c.base + s0.off c) (s0.bits c) c.w s.mem x := fun s0 h0 h1 _ hx =>
    region_readPacked_of_mem_eq hw_c (hmem₁ s0.reg h0 h1) (s0.reg_eq c) hx
  have hcc₁ := hcongr .clsCount (by decide) (by decide)
  have hcp₁ := hcongr .clsPage (by decide) (by decide)
  have hown₁ := hcongr .owner (by decide) (by decide)
  have har₁ := hcongr .arena (by decide) (by decide)
  dsimp only [SlabSlot.off, SlabSlot.bits, SlabSlot.len] at hcc₁ hcp₁ hown₁ har₁
  -- Record `pg` into `clsPage[cl * maxPages + p]` and establish `AllocPagePost`.
  have hall₁ : c.Allocated s₁ := hall.mono (by rw [hfr₁])
  let v₁ := SlabView.ofMem c s₁.mem
  have hv₁ : SlabView.Matches c v₁ s₁.mem := SlabView.ofMem_matches c s₁.mem
  have hp_lt := div_lt_maxPages_of_total hcl hspp (hgeom.spp_pos cl hcl) hmod htp
  have hcp_idx : cl * c.maxPages + (sl cl).length / spp < c.numClasses * c.maxPages := by nlinarith
  obtain ⟨_, s₂, -, -, hwcp, -, hfr₂, hwf₂, hv₂⟩ := (framedTriple_slabWrite .clsPage henv hwf₁ hall₁
    hv₁ hcp_idx (hpg_lt.trans henv.maxPages_lt)).exists_eq
  framed_triple [hpg_lt]
  have hcp₂ : ∀ i < c.numClasses * c.maxPages, (SlabView.ofMem c s₂.mem).cp i =
      Function.update v₁.cp (cl * c.maxPages + (sl cl).length / spp) pg i :=
    fun i hi => hv₂.cp_eq i hi
  refine ⟨hpg_lt, hfr₂.trans hfr₁, hwf₂, ?_,
    fun cl' hcl' => (hv₂.cc_eq cl' hcl').trans ((hcc₁ cl' hcl').trans (hrep.clsCount_eq cl' hcl')),
    slab_alloc_cp_inj hrep hgeom hcl hspp hmod hp_lt hpg_act hcp₁ hcp₂,
    (hcp₂ _ hcp_idx).trans (Function.update_self _ _ _), fun cl' hcl' k' hk' => ?_,
    fun i hi => (hv₂.ar_eq i hi).trans (har₁ i hi),
    fun i hi => (hv₂.ow_eq i hi).trans (hown₁ i hi)⟩
  · have hbp_le := hpool₁.bp_le
    rw [slab_alloc_activePages_eq hrep hgeom hcl hspp hmod hp_lt hcp₁ hcp₂,
      ← (SlabView.ofMem_matches c s₂.mem).fh_eq, ← (SlabView.ofMem_matches c s₂.mem).bp_eq,
      hv₂.fh_eq, hv₂.bp_eq]
    exact hpool₁.congr_next (fun x hx _ => (hv₂.fn_eq x (lt_of_lt_of_le hx hbp_le)).symm)
  · have hq_old := div_lt_classPages (spp := (g cl').1) hk'
    have hne : cl' ≠ cl ∨ k' / (g cl').1 ≠ (sl cl).length / spp := by
      by_cases hc : cl' = cl
      · subst hc
        have := div_eq_classPages_of_mod_eq_zero (hgeom.spp_pos cl' hcl') (hspp ▸ hmod)
        refine Or.inr ?_
        rw [hspp]
        omega
      · exact Or.inl hc
    have hq_new : k' / (g cl').1 < allocPageCount g sl cl cl' := by
      dsimp only [allocPageCount]
      split_ifs with hc
      · subst hc
        rw [classPages_succ (hgeom.spp_pos cl' hcl'), ite_eq_left (hspp ▸ hmod)]
        omega
      · exact hq_old
    exact (slab_alloc_cp_val_old hrep hgeom hcl hspp hmod hp_lt hcp₁ hcp₂ hcl' hq_new hne).2

private theorem slab_alloc_getPage_reuse {s : Memory.State} {cl spp : ℕ}
    (henv : SlabPoolEnv w c) (hwf : Memory.WellFormed w s) (hall : c.Allocated s)
    (hrep : SlabPoolRep c g sl s.mem) (hgeom : GeomValid c g)
    (hcl : cl < c.numClasses) (hspp : spp = (g cl).1) (hmod : (sl cl).length % spp ≠ 0) :
    Memory.FramedTriple w s (readPackedGenProg
      (((c.base, c.clsPageOff), (c.ptrBits, c.w)), cl * c.maxPages + (sl cl).length / spp))
      9 c.footprint fun pg s' => AllocPagePost w c g sl s cl spp pg s' := by
  have hp_lt_cp : (sl cl).length / (g cl).1 < classPages (sl cl).length (g cl).1 :=
    div_lt_classPages_of_mod_ne_zero (hgeom.spp_pos cl hcl) (hspp ▸ hmod)
  have hp_lt : (sl cl).length / spp < c.maxPages :=
    hspp ▸ lt_of_lt_of_le hp_lt_cp (hrep.classPages_le_maxPages hcl)
  have hcp_idx : cl * c.maxPages + (sl cl).length / spp < c.numClasses * c.maxPages := by nlinarith
  have hpg_lt : readPacked (c.base + c.clsPageOff) c.ptrBits c.w s.mem
      (cl * c.maxPages + (sl cl).length / spp) < c.maxPages := by
    refine hrep.poolInv.mem_lt ?_
    simp only [activePages, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    exact ⟨cl, hcl, (sl cl).length / (g cl).1, hp_lt_cp, by rw [← hspp]⟩
  have hr := framedTriple_slabRead .clsPage henv hall hcp_idx
  refine (hr.mono (by omega) fun r s' ⟨hr_eq, hs'⟩ => ?_).frame_mono (Set.empty_subset _)
  rw [hs', hr_eq]
  have hcp_rng : ∀ cl', allocPageCount g sl cl cl' = classPages (sl cl').length (g cl').1 := by
    intro cl'
    dsimp only [allocPageCount]
    by_cases hc : cl' = cl
    · subst hc
      rw [ite_eq_left rfl, classPages_succ (hgeom.spp_pos cl' hcl), ite_eq_right (hspp ▸ hmod)]
    · rw [ite_eq_right hc]
  have hact : activePagesView c (allocPageCount g sl cl) (SlabView.ofMem c s.mem).cp =
      activePages c g sl s.mem := by
    rw [activePagesView_congr_count hcp_rng]
    rfl
  refine ⟨hpg_lt, rfl, hwf, hact ▸ hrep.poolInv, hrep.clsCount_eq,
    fun c1 hc1 c2 hc2 p1 hp1 p2 hp2 heq => ?_, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl⟩
  rw [hcp_rng c1] at hp1
  rw [hcp_rng c2] at hp2
  exact hrep.clsPage_inj c1 hc1 c2 hc2 p1 hp1 p2 hp2 heq

private theorem slab_alloc_getPage {s : Memory.State} {cl spp : ℕ}
    (henv : SlabPoolEnv w c) (hwf : Memory.WellFormed w s) (hall : c.Allocated s)
    (hrep : SlabPoolRep c g sl s.mem) (hgeom : GeomValid c g)
    (hcl : cl < c.numClasses) (hspp : spp = (g cl).1)
    (hquota : (sl cl).length % spp = 0 → totalPages c.numClasses g sl < c.maxPages) :
    Memory.FramedTriple w s (if (sl cl).length % spp = 0 then do
        let pgNew ← poolPopProg
          ⟨c.base, c.freeHeadOff, c.bumpOff, c.freeNextOff, c.ptrBits, c.w, c.maxPages⟩
        if pgNew < c.maxPages then do
          writePackedGenProg
            ((((c.base, c.clsPageOff), (c.ptrBits, c.w)), cl * c.maxPages + (sl cl).length / spp),
              pgNew)
          pure pgNew
        else pure 0
      else readPackedGenProg
        (((c.base, c.clsPageOff), (c.ptrBits, c.w)), cl * c.maxPages + (sl cl).length / spp))
      9 c.footprint fun pg s' => AllocPagePost w c g sl s cl spp pg s' := by
  by_cases hm : (sl cl).length % spp = 0
  · rw [ite_eq_left hm]
    exact slab_alloc_getPage_fresh henv hwf hall hrep hgeom hcl hspp hm (hquota hm)
  · rw [ite_eq_right hm]
    exact slab_alloc_getPage_reuse henv hwf hall hrep hgeom hcl hspp hm

private theorem alloc_length_eq (sl : ℕ → List SlabEntry) (cl : ℕ) (e : SlabEntry) (cl' : ℕ) :
    (Function.update sl cl (sl cl ++ [e]) cl').length =
      if cl' = cl then (sl cl).length + 1 else (sl cl').length := by
  by_cases h : cl' = cl
  · subst h
    simp [Function.update_self]
  · simp [h]

private theorem slabPoolRep_alloc_slot_old {v : SlabView} {m : ℕ → ℕ} {cl pg own : ℕ} {cs : List ℕ}
    (hrep : SlabPoolRep c g sl m) (hgeom : GeomValid c g)
    (hcl : cl < c.numClasses) (hcp_pg : v.cp (cl * c.maxPages + (sl cl).length / (g cl).1) = pg)
    (hcp_len : ∀ cl', classPages ((Function.update sl cl (sl cl ++ [⟨own, cs⟩])) cl').length
      (g cl').1 = allocPageCount g sl cl cl')
    (hpool : PoolInv c.maxPages (activePagesView c (allocPageCount g sl cl) v.cp) v.fh v.bp v.fn)
    (hinj : ClsPageInj c (allocPageCount g sl cl) v.cp)
    (hcp_old : ∀ cl' < c.numClasses, ∀ k' < (sl cl').length,
      v.cp (cl' * c.maxPages + k' / (g cl').1) =
        readPacked (c.base + c.clsPageOff) c.ptrBits c.w m (cl' * c.maxPages + k' / (g cl').1))
    (har_old : ∀ i < c.maxPages * c.pageCells,
      v.ar i = readPacked (c.base + c.arenaOff) c.cellBits c.w m i)
    (how_old : ∀ i < c.maxPages * c.maxSlabsPerPage,
      v.ow i = readPacked (c.base + c.ownerOff) c.ownerBits c.w m i)
    {cl' k' : ℕ} (hcl' : cl' < c.numClasses) (hk_old : k' < (sl cl').length)
    (hne : cl' ≠ cl ∨ k' ≠ (sl cl).length) :
    SlabSlotRep c
      (Function.update v.ow (pg * c.maxSlabsPerPage + (sl cl).length % (g cl).1) own) v.ar
      (v.cp (cl' * c.maxPages + k' / (g cl').1)) (k' % (g cl').1) (g cl').2 (sl cl')[k'] := by
  let sl' := Function.update sl cl (sl cl ++ [⟨own, cs⟩])
  have hk'_sl : k' < (sl' cl').length := by
    rw [alloc_length_eq]
    split_ifs with hc
    · subst hc
      omega
    · exact hk_old
  have hpg_lt : v.cp (cl' * c.maxPages + k' / (g cl').1) < c.maxPages := by
    refine hpool.mem_lt ?_
    simp only [activePagesView, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    exact ⟨cl', hcl', k' / (g cl').1, (hcp_len cl') ▸ div_lt_classPages hk'_sl, rfl⟩
  have hinj_sl' : ClsPageInj c (fun cl => classPages (sl' cl).length (g cl).1) v.cp :=
    fun c1 hc1 c2 hc2 p1 hp1 p2 hp2 => hinj c1 hc1 c2 hc2 p1 (hcp_len c1 ▸ hp1)
      p2 (hcp_len c2 ▸ hp2)
  have hk_new_lt : (sl cl).length < (sl' cl).length := by simp [sl']
  have hne_ow := slab_owner_slot_ne hgeom hinj_sl' hcl' hcl hk'_sl hk_new_lt hne
  rw [hcp_pg] at hne_ow
  have hslot := hrep.slot_rep cl' hcl' k' hk_old
  refine ⟨hslot.owner_lt, hslot.cells_length, ?_, hslot.cell_lt, fun j hj => ?_⟩
  · rw [Function.update_of_ne hne_ow, how_old _ (slab_owner_idx_lt hgeom hcl' hpg_lt),
      hcp_old cl' hcl' k' hk_old]
    exact hslot.owner_eq
  · rw [har_old _ (slab_arena_idx_lt hgeom hcl' hpg_lt (hslot.cells_length ▸ hj)),
      hcp_old cl' hcl' k' hk_old]
    exact hslot.cell_eq j hj

private theorem slabPoolRep_alloc_view {s s₂ : Memory.State} {m' : ℕ → ℕ} {cl spp pg own : ℕ}
    {cs : List ℕ} (hrep : SlabPoolRep c g sl s.mem) (hgeom : GeomValid c g)
    (hcl : cl < c.numClasses) (hspp : spp = (g cl).1) (hown_lt : own < 2 ^ c.ownerBits)
    (hcs_len : cs.length = (g cl).2) (hcs_lt : ∀ x ∈ cs, x < 2 ^ c.cellBits)
    (hcs_mem : ∀ (j : ℕ) (hj : j < cs.length),
      (SlabView.ofMem c s₂.mem).ar
        (pg * c.pageCells + (sl cl).length % (g cl).1 * (g cl).2 + j) = cs[j])
    (hpost : AllocPagePost w c g sl s cl spp pg s₂)
    (hm' : SlabView.Matches c
      { SlabView.ofMem c s₂.mem with
        cc := Function.update (SlabView.ofMem c s₂.mem).cc cl ((sl cl).length + 1),
        ow := Function.update (SlabView.ofMem c s₂.mem).ow
          (pg * c.maxSlabsPerPage + (sl cl).length % (g cl).1) own } m') :
    SlabPoolRep c g (Function.update sl cl (sl cl ++ [⟨own, cs⟩])) m' := by
  let sl' := Function.update sl cl (sl cl ++ [⟨own, cs⟩])
  have hcp_len : ∀ cl', classPages (sl' cl').length (g cl').1 = allocPageCount g sl cl cl' := by
    intro cl'
    rw [alloc_length_eq]
    dsimp only [allocPageCount]
    split_ifs with hc
    · subst hc
      rfl
    · rfl
  let v := SlabView.ofMem c s₂.mem
  let v' : SlabView := { v with
    cc := Function.update v.cc cl ((sl cl).length + 1),
    ow := Function.update v.ow (pg * c.maxSlabsPerPage + (sl cl).length % (g cl).1) own }
  change SlabView.Matches c v' m' at hm'
  -- Lift `AllocPagePost` into `SlabPoolRep` for the appended slab list `sl'`.
  refine SlabPoolRep.congr_view hgeom hm' ?_ (fun cl' hcl' => ?_)
    (fun c1 hc1 c2 hc2 p1 hp1 p2 hp2 =>
      hpost.cp_inj c1 hc1 c2 hc2 p1 (hcp_len c1 ▸ hp1) p2 (hcp_len c2 ▸ hp2))
    fun cl' hcl' k' hk' => ?_
  · rw [activePagesView_congr_count hcp_len]
    exact hpost.poolInv
  · by_cases h : cl' = cl
    · subst h
      simp only [v', Function.update_self, List.length_append, List.length_singleton]
    · simp only [v', Function.update_of_ne h]
      exact hpost.cc_eq cl' hcl'
  · have hcp_pg : v.cp (cl * c.maxPages + (sl cl).length / (g cl).1) = pg := hspp ▸ hpost.cp_new
    by_cases hnew : cl' = cl ∧ k' = (sl cl).length
    · rcases hnew with ⟨rfl, hk_len⟩
      have hel : (sl' cl')[k'] = ⟨own, cs⟩ := by
        subst hk_len
        simp [sl', Function.update_self]
      rw [hel, hk_len]
      dsimp only [v']
      rw [hcp_pg]
      exact ⟨hown_lt, hcs_len, Function.update_self _ _ _,
        fun j hj => hcs_lt _ (List.getElem_mem hj), hcs_mem⟩
    · have hk_old : k' < (sl cl').length := by
        rw [alloc_length_eq] at hk'
        split_ifs at hk' with hc
        · subst hc
          have hne_k : k' ≠ (sl cl').length := fun h => hnew ⟨rfl, h⟩
          omega
        · exact hk'
      have hel : (sl' cl')[k'] = (sl cl')[k'] := by
        by_cases hc : cl' = cl
        · subst hc
          simp [sl', Function.update_self, List.getElem_append_left hk_old]
        · simp [sl', Function.update_of_ne hc]
      rw [hel]
      exact slabPoolRep_alloc_slot_old hrep hgeom hcl hcp_pg hcp_len
        hpost.poolInv hpost.cp_inj hpost.cp_old hpost.ar_old hpost.ow_old
        hcl' hk_old (not_and_or.mp hnew)

private theorem framedTriple_allocSlabProg_tail {a : SlabAllocArgs} {s₀ s₂ : Memory.State} {pg : ℕ}
    (henv : SlabPoolEnv w a.cfg) (hall₂ : a.cfg.Allocated s₂)
    (hrep : SlabPoolRep a.cfg g sl s₀.mem) (hgeom : GeomValid a.cfg g)
    (hcl : a.cl < a.cfg.numClasses) (hspp : a.spp = (g a.cl).1)
    (hown : a.owner < 2 ^ a.cfg.ownerBits)
    (hcnt_lt : (sl a.cl).length < a.cfg.maxPages * a.cfg.maxSlabsPerPage)
    (hpost : AllocPagePost w a.cfg g sl s₀ a.cl a.spp pg s₂) :
    Memory.FramedTriple w s₂ (if pg < a.cfg.maxPages then do
        writePackedGenProg
          ((((a.cfg.base, a.cfg.ownerOff), (a.cfg.ownerBits, a.cfg.w)),
            pg * a.cfg.maxSlabsPerPage + (sl a.cl).length % a.spp), a.owner)
        writePackedGenProg
          ((((a.cfg.base, a.cfg.clsCountOff), (a.cfg.ptrBits, a.cfg.w)), a.cl),
            (sl a.cl).length + 1)
        pure (sl a.cl).length
      else pure 0) (4 + (4 + 0)) a.cfg.footprint fun kNew s' =>
        kNew = (sl a.cl).length ∧ ∃ cs : List ℕ, cs.length = (g a.cl).2 ∧
        (∀ v ∈ cs, v < 2 ^ a.cfg.cellBits) ∧
        SlabPoolRep a.cfg g (Function.update sl a.cl (sl a.cl ++ [⟨a.owner, cs⟩])) s'.mem ∧
        s'.frontier = s₀.frontier ∧ Memory.WellFormed w s' := by
  let v₂ := SlabView.ofMem a.cfg s₂.mem
  have hv₂ : SlabView.Matches a.cfg v₂ s₂.mem := SlabView.ofMem_matches a.cfg s₂.mem
  have how_idx : pg * a.cfg.maxSlabsPerPage + (sl a.cl).length % a.spp <
      a.cfg.maxPages * a.cfg.maxSlabsPerPage := hspp ▸ slab_owner_idx_lt hgeom hcl hpost.pg_lt
  -- Write the new slab's owner handle, then increment `clsCount[a.cl]`.
  obtain ⟨_, s₃, -, -, hw1, -, hfr₃, hwf₃, hv₃⟩ :=
    (framedTriple_slabWrite .owner henv hpost.wf hall₂ hv₂ how_idx hown).exists_eq
  have hall₃ : a.cfg.Allocated s₃ := hall₂.mono (by rw [hfr₃])
  have hcnt1_lt : (sl a.cl).length + 1 < 2 ^ a.cfg.ptrBits :=
    lt_of_le_of_lt hcnt_lt henv.maxSlabs_lt
  obtain ⟨_, s₄, -, -, hw2, -, hfr₄, hwf₄, hv₄⟩ :=
    (framedTriple_slabWrite .clsCount henv hwf₃ hall₃ hv₃ hcl hcnt1_lt).exists_eq
  -- Read back the pre-existing arena slice to form the logical cell list `cs`.
  let cs : List ℕ := List.ofFn fun (j : Fin (g a.cl).2) =>
    v₂.ar (pg * a.cfg.pageCells + (sl a.cl).length % (g a.cl).1 * (g a.cl).2 + j.val)
  have hcs_len : cs.length = (g a.cl).2 := List.length_ofFn
  have hcs_lt : ∀ v ∈ cs, v < 2 ^ a.cfg.cellBits := by
    intro v hv
    rcases List.mem_ofFn.mp hv with ⟨j, rfl⟩
    exact readPacked_lt _ _ _ _ _
  have hcs_mem : ∀ (j : ℕ) (hj : j < cs.length),
      v₂.ar (pg * a.cfg.pageCells + (sl a.cl).length % (g a.cl).1 * (g a.cl).2 + j) = cs[j] :=
    fun j hj => by simp [cs, List.getElem_ofFn]
  framed_triple [hpost.pg_lt]
  exact ⟨rfl, cs, hcs_len, hcs_lt,
    slabPoolRep_alloc_view hrep hgeom hcl hspp hown hcs_len hcs_lt hcs_mem hpost
      (by simpa [← hspp, SlabSlot.upd] using hv₄),
    hfr₄.trans (hfr₃.trans hpost.frontier_eq), hwf₄⟩

end AllocHelpers

/-! ## `FramedTriple` Specification and `Realizes .exact` Certificate -/

/-- Framed specification for `allocSlabProg`: allocates a slab in class `a.cl` with owner
`a.owner` (allocating a page iff `(sl a.cl).length % a.spp = 0`), preserves the frontier and
`WellFormed w`, and runs in cost at most `19`. -/
theorem framedTriple_allocSlabProg {w : ℕ} {a : SlabAllocArgs} {g : ℕ → ℕ × ℕ}
    {sl : ℕ → List SlabEntry} {s : Memory.State} (henv : SlabPoolEnv w a.cfg)
    (hwf : Memory.WellFormed w s) (hall : a.cfg.Allocated s) (hrep : SlabPoolRep a.cfg g sl s.mem)
    (hgeom : GeomValid a.cfg g) (hcl : a.cl < a.cfg.numClasses) (hspp : a.spp = (g a.cl).1)
    (hown : a.owner < 2 ^ a.cfg.ownerBits)
    (hquota : (sl a.cl).length % a.spp = 0 → totalPages a.cfg.numClasses g sl < a.cfg.maxPages) :
    Memory.FramedTriple w s (allocSlabProg a) 19 a.cfg.footprint fun kNew s' =>
      kNew = (sl a.cl).length ∧ ∃ cs : List ℕ, cs.length = (g a.cl).2 ∧
      (∀ v ∈ cs, v < 2 ^ a.cfg.cellBits) ∧
      SlabPoolRep a.cfg g (Function.update sl a.cl (sl a.cl ++ [⟨a.owner, cs⟩])) s'.mem ∧
      s'.frontier = s.frontier ∧ Memory.WellFormed w s' := by
  have hspp_pos := hgeom.spp_pos a.cl hcl
  have hspp_le := hgeom.spp_le a.cl hcl
  have hp_lt : (sl a.cl).length / a.spp < a.cfg.maxPages := by
    by_cases hm : (sl a.cl).length % a.spp = 0
    · exact div_lt_maxPages_of_total hcl hspp hspp_pos hm (hquota hm)
    · exact hspp ▸ lt_of_lt_of_le (div_lt_classPages_of_mod_ne_zero hspp_pos (hspp ▸ hm))
        (hrep.classPages_le_maxPages hcl)
  have hcnt_lt : (sl a.cl).length < a.cfg.maxPages * a.cfg.maxSlabsPerPage :=
    ((Nat.div_lt_iff_lt_mul (hspp ▸ hspp_pos)).mp hp_lt).trans_le
      (Nat.mul_le_mul_left _ (hspp ▸ hspp_le))
  -- Read `clsCount[a.cl]`, acquire/reuse the target page, and finish with owner/count writes.
  dsimp only [allocSlabProg]
  rw [ite_eq_left ⟨hcl, hspp ▸ hspp_pos, hspp ▸ hspp_le⟩]
  have hr1 := framedTriple_slabRead .clsCount henv hall hcl
  change Memory.FramedTriple w s _ (2 + (9 + (4 + (4 + 0)))) _ _
  refine FramedTriple.call_eq hr1 (Set.empty_subset _) ?_
  dsimp only [SlabSlot.off, SlabSlot.bits]
  rw [hrep.clsCount_eq a.cl hcl, ite_eq_left hcnt_lt, ite_eq_left hp_lt]
  let k : ℕ → Memory.Prog ℕ := fun pg =>
    if pg < a.cfg.maxPages then do
      writePackedGenProg
        ((((a.cfg.base, a.cfg.ownerOff), (a.cfg.ownerBits, a.cfg.w)),
          pg * a.cfg.maxSlabsPerPage + (sl a.cl).length % a.spp), a.owner)
      writePackedGenProg
        ((((a.cfg.base, a.cfg.clsCountOff), (a.cfg.ptrBits, a.cfg.w)), a.cl),
          (sl a.cl).length + 1)
      pure (sl a.cl).length
    else pure 0
  have hcall : Memory.FramedTriple w s (_ >>= k) (9 + (4 + (4 + 0))) a.cfg.footprint
      fun kNew s' => kNew = (sl a.cl).length ∧ ∃ cs : List ℕ, cs.length = (g a.cl).2 ∧
        (∀ v ∈ cs, v < 2 ^ a.cfg.cellBits) ∧
        SlabPoolRep a.cfg g (Function.update sl a.cl (sl a.cl ++ [⟨a.owner, cs⟩])) s'.mem ∧
        s'.frontier = s.frontier ∧ Memory.WellFormed w s' :=
    FramedTriple.call (slab_alloc_getPage henv hwf hall hrep hgeom hcl hspp hquota)
      Set.Subset.rfl fun pg s₂ hpost _ =>
        framedTriple_allocSlabProg_tail henv (hall.mono (by rw [hpost.frontier_eq])) hrep hgeom
          hcl hspp hown hcnt_lt hpost
  simpa only [k, ite_bind, bind_assoc, pure_bind] using hcall

/-- Uniform parameter-free `Realizes .exact` certificate for `allocSlabProg`. -/
theorem realizes_allocSlabProg :
    Realizes .exact allocSlabProg slabAllocArgsWords WordEncoding.encode
      (fun w a _ => SlabPoolEnv w a.cfg) (fun _ _ => 0) := by
  realize [realizes_poolPopProg, realizes_readPackedGen, realizes_writePackedGen]
  all_goals first
    | exact h.w_eq | exact h.w_pos | exact h.ptrBits_le | exact h.maxPages_lt
    | exact h.fits.wordFits 0 rfl | exact h.fits.wordFits 1 rfl | exact h.freeNextEnd_fits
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
    | (refine lt_trans ?_ h.clsPageCap_fits
       rw [Nat.mul_comm]
       exact Nat.mul_add_lt_mul_of_lt_of_lt (by omega) (by omega))
    | (refine lt_trans ?_ h.maxSlabs_fits
       rw [Nat.mul_comm]
       exact Nat.mul_add_lt_mul_of_lt_of_lt (by omega)
         (lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)))
    | fits [h.maxPages_fits, h.maxSlabs_fits]
    | omega

end Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool

end
