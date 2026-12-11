/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.PagedSlabPool.Basic
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.StrideOmega
import Mathlib.Tactic.Linarith

/-!
# Paged Slab Pool: Pure View Snapshot, Framed Packed Primitives, and Index Lemmas

This module provides shared proof infrastructure consumed by the `PagedSlabPool` operation modules
(`Ops`, `Alloc`, and `SwapRemove`): pure 7-region memory snapshots (`SlabView`), packed-array slot
descriptors (`SlabSlot`), framed read/write triples, active-page injectivity and slot-disjointness
lemmas, and Word-RAM realization safety helpers.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.SlabView`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.SlabView.ofMem`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.SlabView.Matches`: pure 7-region view of
  Word-RAM memory and its named-field agreement predicate.
* `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.activePagesView`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.ClsPageInj`: view-parameterized active page
  finset and class-page injectivity predicate.
* `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.SlabSlot`: tag indexing the 5 bit-packed
  arrays of a `SlabPoolConfig` (`freeNext`, `clsCount`, `clsPage`, `owner`, `arena`).

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.SlabPoolRep.congr_view`: reconstructs
  `SlabPoolRep` from a matching `SlabView`.
* `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.framedTriple_slabRead`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.framedTriple_slabWrite`: uniform framed
  specifications for bit-packed reads and writes across all 5 `SlabSlot` arrays.
* `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.slab_owner_slot_ne`,
  `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.slab_arena_slot_ne`: injectivity of packed
  owner and arena indices across distinct logical slabs/cells.

## Implementation notes

Operation proofs update memory through `SlabView.Matches` rather than reasoning directly on nested
`writePacked` compositions: each framed packed write updates exactly one field of `SlabView` via
`SlabSlot.upd` while leaving the other 6 regions intact, and `SlabPoolRep.congr_view` lifts the
final view back to `SlabPoolRep`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.IntrusiveDListPool
open Finset

/-! ## Pure Memory Snapshot and View Predicates -/

/-- Pure 7-region snapshot of a `PagedSlabPool` in Word-RAM memory. -/
structure SlabView where
  /-- Value at `freeHeadOff`. -/
  fh : ℕ
  /-- Value at `bumpOff`. -/
  bp : ℕ
  /-- Packed `freeNext` successor map. -/
  fn : ℕ → ℕ
  /-- Packed per-class slab count map. -/
  cc : ℕ → ℕ
  /-- Packed class-to-page table. -/
  cp : ℕ → ℕ
  /-- Packed per-slab owner map. -/
  ow : ℕ → ℕ
  /-- Packed cell arena map. -/
  ar : ℕ → ℕ

/-- Extract the pure `SlabView` snapshot of Word-RAM memory `m` under layout `c`. -/
@[expose] def SlabView.ofMem (c : SlabPoolConfig) (m : ℕ → ℕ) : SlabView :=
  ⟨m (c.base + c.freeHeadOff), m (c.base + c.bumpOff),
    readPacked (c.base + c.freeNextOff) c.ptrBits c.w m,
    readPacked (c.base + c.clsCountOff) c.ptrBits c.w m,
    readPacked (c.base + c.clsPageOff) c.ptrBits c.w m,
    readPacked (c.base + c.ownerOff) c.ownerBits c.w m,
    readPacked (c.base + c.arenaOff) c.cellBits c.w m⟩

/-- Agreement of a pure `SlabView` snapshot `v` with Word-RAM memory `m` on all 7 regions of `c`. -/
structure SlabView.Matches (c : SlabPoolConfig) (v : SlabView) (m : ℕ → ℕ) : Prop where
  /-- Free-list head word matches `v.fh`. -/
  fh_eq : m (c.base + c.freeHeadOff) = v.fh
  /-- Bump pointer word matches `v.bp`. -/
  bp_eq : m (c.base + c.bumpOff) = v.bp
  /-- Packed `freeNext` entries match `v.fn`. -/
  fn_eq : ∀ x < c.maxPages, readPacked (c.base + c.freeNextOff) c.ptrBits c.w m x = v.fn x
  /-- Packed `clsCount` entries match `v.cc`. -/
  cc_eq : ∀ cl < c.numClasses, readPacked (c.base + c.clsCountOff) c.ptrBits c.w m cl = v.cc cl
  /-- Packed `clsPage` entries match `v.cp`. -/
  cp_eq : ∀ i < c.numClasses * c.maxPages,
    readPacked (c.base + c.clsPageOff) c.ptrBits c.w m i = v.cp i
  /-- Packed `owner` entries match `v.ow`. -/
  ow_eq : ∀ i < c.maxPages * c.maxSlabsPerPage,
    readPacked (c.base + c.ownerOff) c.ownerBits c.w m i = v.ow i
  /-- Packed `arena` entries match `v.ar`. -/
  ar_eq : ∀ i < c.maxPages * c.pageCells,
    readPacked (c.base + c.arenaOff) c.cellBits c.w m i = v.ar i

theorem SlabView.ofMem_matches (c : SlabPoolConfig) (m : ℕ → ℕ) :
    SlabView.Matches c (SlabView.ofMem c m) m :=
  ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Finset of active physical page indices determined by per-class page counts `pageCount` and
class-page table `cp`. -/
@[expose] def activePagesView (c : SlabPoolConfig) (pageCount : ℕ → ℕ) (cp : ℕ → ℕ) : Finset ℕ :=
  (Finset.range c.numClasses).biUnion fun cl =>
    (Finset.range (pageCount cl)).image fun p => cp (cl * c.maxPages + p)

/-- Injectivity of class-page lookup `cp` across all active `(cl, p)` pairs within `pageCount`. -/
@[expose] def ClsPageInj (c : SlabPoolConfig) (pageCount : ℕ → ℕ) (cp : ℕ → ℕ) : Prop :=
  ∀ cl₁ < c.numClasses, ∀ cl₂ < c.numClasses,
    ∀ p₁ < pageCount cl₁, ∀ p₂ < pageCount cl₂,
    cp (cl₁ * c.maxPages + p₁) = cp (cl₂ * c.maxPages + p₂) → cl₁ = cl₂ ∧ p₁ = p₂

theorem activePagesView_congr_count {c : SlabPoolConfig} {cp : ℕ → ℕ} {lenA lenB : ℕ → ℕ}
    (hlen : ∀ cl', lenA cl' = lenB cl') :
    activePagesView c lenA cp = activePagesView c lenB cp := by
  ext x
  simp only [activePagesView, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  constructor <;> rintro ⟨cl, hcl, q, hq, rfl⟩ <;> refine ⟨cl, hcl, q, ?_, rfl⟩
  · rwa [← hlen cl]
  · rwa [hlen cl]

/-! ## `PoolInv` and Index-Bound Helpers -/

theorem poolInv_bp_le {cap : ℕ} {act : Finset ℕ} {fh bp : ℕ} {next : ℕ → ℕ}
    (hpool : PoolInv cap act fh bp next) : bp ≤ cap := by
  rcases hpool with ⟨_, _, _, _, hbp, _⟩
  exact hbp

theorem poolInv_mem_lt {cap : ℕ} {act : Finset ℕ} {fh bp : ℕ} {next : ℕ → ℕ}
    (hpool : PoolInv cap act fh bp next) {x : ℕ} (hx : x ∈ act) : x < cap := by
  rcases hpool with ⟨_, _, _, hact, hbp, _⟩
  exact lt_of_lt_of_le (hact x hx) hbp

section ViewLemmas

variable {c : SlabPoolConfig} {g : ℕ → ℕ × ℕ} {sl : ℕ → List SlabEntry} {v : SlabView} {m : ℕ → ℕ}

theorem SlabPoolRep.page_idx_lt (hrep : SlabPoolRep c g sl m)
    {cl k : ℕ} (hcl : cl < c.numClasses) (hk : k < (sl cl).length) :
    k / (g cl).1 < c.maxPages :=
  lt_of_lt_of_le (div_lt_classPages hk) (hrep.classPages_le_maxPages hcl)

theorem SlabPoolRep.clsPage_idx_lt (hrep : SlabPoolRep c g sl m)
    {cl k : ℕ} (hcl : cl < c.numClasses) (hk : k < (sl cl).length) :
    cl * c.maxPages + k / (g cl).1 < c.numClasses * c.maxPages := by
  have hp_lt := hrep.page_idx_lt hcl hk
  nlinarith

theorem SlabPoolRep.physPage_lt (hrep : SlabPoolRep c g sl m)
    {cl k : ℕ} (hcl : cl < c.numClasses) (hk : k < (sl cl).length) :
    readPacked (c.base + c.clsPageOff) c.ptrBits c.w m (cl * c.maxPages + k / (g cl).1) <
      c.maxPages := by
  refine poolInv_mem_lt hrep.poolInv ?_
  simp only [activePages, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  exact ⟨cl, hcl, k / (g cl).1, div_lt_classPages hk, rfl⟩

private theorem SlabView.cp_le_maxPages
    (hpool : PoolInv c.maxPages
      (activePagesView c (fun cl => classPages (sl cl).length (g cl).1) v.cp) v.fh v.bp v.fn)
    (hinj : ClsPageInj c (fun cl => classPages (sl cl).length (g cl).1) v.cp) :
    ∀ cl < c.numClasses, classPages (sl cl).length (g cl).1 ≤ c.maxPages := by
  intro cl hcl
  have hcard : #(activePagesView c (fun cl => classPages (sl cl).length (g cl).1) v.cp) ≤
      c.maxPages := hpool.card_le.trans (poolInv_bp_le hpool)
  have hid : #(Finset.range (classPages (sl cl).length (g cl).1)) =
      classPages (sl cl).length (g cl).1 := Finset.card_range _
  have hinj_cl : Set.InjOn (fun p => v.cp (cl * c.maxPages + p))
      (Finset.range (classPages (sl cl).length (g cl).1)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.coe_range, Set.mem_Iio] at hp₁ hp₂
    exact (hinj cl hcl cl hcl p₁ hp₁ p₂ hp₂ heq).2
  dsimp only [activePagesView] at hcard
  rw [Finset.card_biUnion] at hcard
  · rw [← hid, ← Finset.card_image_of_injOn hinj_cl]
    exact (Finset.single_le_sum (f := fun cl =>
        #((Finset.range (classPages (sl cl).length (g cl).1)).image fun p =>
          v.cp (cl * c.maxPages + p)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hcl)).trans hcard
  · intro cl₁ hc1 cl₂ hc2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro pg hp1 hp2
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_coe] at hp1 hp2 hc1 hc2
    rcases hp1 with ⟨p₁, hp₁, rfl⟩
    rcases hp2 with ⟨p₂, hp₂, heq⟩
    exact hne (hinj cl₂ hc2 cl₁ hc1 p₂ hp₂ p₁ hp₁ heq).1.symm

theorem activePagesView_eq_activePages {pageCount : ℕ → ℕ}
    (hcnt : ∀ cl < c.numClasses, pageCount cl = classPages (sl cl).length (g cl).1)
    (hcp : ∀ cl < c.numClasses, ∀ p < classPages (sl cl).length (g cl).1,
      readPacked (c.base + c.clsPageOff) c.ptrBits c.w m (cl * c.maxPages + p) =
        v.cp (cl * c.maxPages + p)) :
    activePagesView c pageCount v.cp = activePages c g sl m := by
  ext pg
  simp only [activePages, activePagesView, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨cl, hcl, p, hp, rfl⟩
    rw [hcnt cl hcl] at hp
    exact ⟨cl, hcl, p, hp, hcp cl hcl p hp⟩
  · rintro ⟨cl, hcl, p, hp, rfl⟩
    exact ⟨cl, hcl, p, hcnt cl hcl ▸ hp, (hcp cl hcl p hp).symm⟩

theorem SlabPoolRep.poolInv_view (hrep : SlabPoolRep c g sl m) (hv : SlabView.Matches c v m) :
    PoolInv c.maxPages (activePages c g sl m) v.fh v.bp v.fn := by
  rw [← hv.fh_eq, ← hv.bp_eq]
  exact hrep.poolInv.congr_next
    (fun x hx _ => hv.fn_eq x (lt_of_lt_of_le hx (poolInv_bp_le hrep.poolInv)))

theorem SlabPoolRep.congr_view (hgeom : GeomValid c g) (hm : SlabView.Matches c v m)
    (hpool : PoolInv c.maxPages
      (activePagesView c (fun cl => classPages (sl cl).length (g cl).1) v.cp) v.fh v.bp v.fn)
    (hcnt : ∀ cl < c.numClasses, v.cc cl = (sl cl).length)
    (hinj : ClsPageInj c (fun cl => classPages (sl cl).length (g cl).1) v.cp)
    (hslots : ∀ cl < c.numClasses, ∀ (k : ℕ) (hk : k < (sl cl).length),
      SlabSlotRep c v.ow v.ar (v.cp (cl * c.maxPages + k / (g cl).1)) (k % (g cl).1) (g cl).2
        (sl cl)[k]) :
    SlabPoolRep c g sl m := by
  have hbp_le := poolInv_bp_le hpool
  have hcp_le := SlabView.cp_le_maxPages hpool hinj
  have hcp_eq : ∀ cl < c.numClasses, ∀ p < classPages (sl cl).length (g cl).1,
      readPacked (c.base + c.clsPageOff) c.ptrBits c.w m (cl * c.maxPages + p) =
      v.cp (cl * c.maxPages + p) := fun cl hcl p hp =>
    hm.cp_eq (cl * c.maxPages + p) (by
      have := hcp_le cl hcl
      nlinarith)
  have hact := (activePagesView_eq_activePages (fun _ _ => rfl) hcp_eq).symm
  -- Lift each of the four `SlabPoolRep` fields from view `v` to memory `m`.
  refine ⟨?_, fun cl hcl => (hm.cc_eq cl hcl).trans (hcnt cl hcl),
    fun cl₁ h1 cl₂ h2 p₁ hp1 p₂ hp2 heq =>
      hinj cl₁ h1 cl₂ h2 p₁ hp1 p₂ hp2
        (by rw [← hcp_eq cl₁ h1 p₁ hp1, ← hcp_eq cl₂ h2 p₂ hp2, heq]),
    fun cl hcl k hk => ?_⟩
  · rw [hact, hm.fh_eq, hm.bp_eq]
    exact hpool.congr_next (fun x hx _ => (hm.fn_eq x (lt_of_lt_of_le hx hbp_le)).symm)
  · have hslot := hslots cl hcl k hk
    have hspp_pos := hgeom.spp_pos cl hcl
    have hspp_le := hgeom.spp_le cl hcl
    have hmul_le := hgeom.cells_le cl hcl
    have hp_lt := div_lt_classPages (spp := (g cl).1) hk
    have hpg_lt : v.cp (cl * c.maxPages + k / (g cl).1) < c.maxPages := by
      refine poolInv_mem_lt hpool ?_
      simp only [activePagesView, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
      exact ⟨cl, hcl, k / (g cl).1, hp_lt, rfl⟩
    have hs_lt : k % (g cl).1 < (g cl).1 := Nat.mod_lt k hspp_pos
    rw [hcp_eq cl hcl (k / (g cl).1) hp_lt]
    refine ⟨hslot.owner_lt, hslot.cells_length, (hm.ow_eq _ (by nlinarith)).trans hslot.owner_eq,
      hslot.cell_lt, fun j hj => ?_⟩
    have hj_sc : j < (g cl).2 := hslot.cells_length ▸ hj
    have hsc_le : (k % (g cl).1 + 1) * (g cl).2 ≤ (g cl).1 * (g cl).2 :=
      Nat.mul_le_mul_right _ hs_lt
    exact (hm.ar_eq _ (by nlinarith)).trans (hslot.cell_eq j hj)

theorem SlabView.cp_eq_of_rep (hrep : SlabPoolRep c g sl m) (hv : SlabView.Matches c v m) :
    ∀ cl' < c.numClasses, ∀ p < classPages (sl cl').length (g cl').1,
      readPacked (c.base + c.clsPageOff) c.ptrBits c.w m (cl' * c.maxPages + p) =
      v.cp (cl' * c.maxPages + p) := fun cl' hcl' p hp =>
  hv.cp_eq _ (by
    have := lt_of_lt_of_le hp (hrep.classPages_le_maxPages hcl')
    nlinarith)

theorem SlabView.cp_inj_of_rep (hrep : SlabPoolRep c g sl m)
    (hcp_eq : ∀ cl' < c.numClasses, ∀ p < classPages (sl cl').length (g cl').1,
      readPacked (c.base + c.clsPageOff) c.ptrBits c.w m (cl' * c.maxPages + p) =
      v.cp (cl' * c.maxPages + p)) :
    ClsPageInj c (fun cl => classPages (sl cl).length (g cl).1) v.cp :=
  fun c1 hc1 c2 hc2 p1 hp1 p2 hp2 heq => hrep.clsPage_inj c1 hc1 c2 hc2 p1 hp1 p2 hp2
    ((hcp_eq c1 hc1 p1 hp1).trans (heq.trans (hcp_eq c2 hc2 p2 hp2).symm))

theorem SlabView.Matches.physPage_lt (hrep : SlabPoolRep c g sl m) (hv : SlabView.Matches c v m)
    {cl k : ℕ} (hcl : cl < c.numClasses) (hk : k < (sl cl).length) :
    v.cp (cl * c.maxPages + k / (g cl).1) < c.maxPages := by
  rw [← hv.cp_eq _ (hrep.clsPage_idx_lt hcl hk)]
  exact hrep.physPage_lt hcl hk

theorem slab_owner_idx_lt (hgeom : GeomValid c g) {cl k pg : ℕ} (hcl : cl < c.numClasses)
    (hpg : pg < c.maxPages) :
    pg * c.maxSlabsPerPage + k % (g cl).1 < c.maxPages * c.maxSlabsPerPage := by
  have hm_lt : k % (g cl).1 < c.maxSlabsPerPage :=
    lt_of_lt_of_le (Nat.mod_lt _ (hgeom.spp_pos cl hcl)) (hgeom.spp_le cl hcl)
  nlinarith

theorem slab_arena_idx_lt (hgeom : GeomValid c g) {cl k j pg : ℕ} (hcl : cl < c.numClasses)
    (hpg : pg < c.maxPages) (hj : j < (g cl).2) :
    pg * c.pageCells + k % (g cl).1 * (g cl).2 + j < c.maxPages * c.pageCells := by
  have h1 : (k % (g cl).1 + 1) * (g cl).2 ≤ (g cl).1 * (g cl).2 :=
    Nat.mul_le_mul_right _ (Nat.mod_lt _ (hgeom.spp_pos cl hcl))
  have h2 := hgeom.cells_le cl hcl
  nlinarith

theorem slab_owner_slot_ne {cp : ℕ → ℕ} (hgeom : GeomValid c g)
    (hinj : ClsPageInj c (fun cl => classPages (sl cl).length (g cl).1) cp)
    {cl₁ cl₂ k₁ k₂ : ℕ} (hcl₁ : cl₁ < c.numClasses) (hcl₂ : cl₂ < c.numClasses)
    (hk₁ : k₁ < (sl cl₁).length) (hk₂ : k₂ < (sl cl₂).length) (hne : cl₁ ≠ cl₂ ∨ k₁ ≠ k₂) :
    cp (cl₁ * c.maxPages + k₁ / (g cl₁).1) * c.maxSlabsPerPage + k₁ % (g cl₁).1 ≠
      cp (cl₂ * c.maxPages + k₂ / (g cl₂).1) * c.maxSlabsPerPage + k₂ % (g cl₂).1 := by
  intro heq
  have hspp₁ := hgeom.spp_pos cl₁ hcl₁
  have hle₁ := hgeom.spp_le cl₁ hcl₁
  have hspp₂ := hgeom.spp_pos cl₂ hcl₂
  have hle₂ := hgeom.spp_le cl₂ hcl₂
  obtain ⟨hm, hq⟩ := Nat.eq_of_add_mul_eq
    (lt_of_lt_of_le (Nat.mod_lt _ hspp₁) hle₁) (lt_of_lt_of_le (Nat.mod_lt _ hspp₂) hle₂)
    ((Nat.add_comm _ _).trans (heq.trans (Nat.add_comm _ _)))
  obtain ⟨hcl_eq, hp_eq⟩ := hinj cl₁ hcl₁ cl₂ hcl₂ (k₁ / (g cl₁).1)
    (div_lt_classPages hk₁) (k₂ / (g cl₂).1) (div_lt_classPages hk₂) hq
  subst hcl_eq
  have hk_eq : k₁ = k₂ := by stride_omega
  rcases hne with h | h
  · exact h rfl
  · exact h hk_eq

theorem slab_arena_slot_ne {cp : ℕ → ℕ} (hgeom : GeomValid c g)
    (hinj : ClsPageInj c (fun cl => classPages (sl cl).length (g cl).1) cp)
    {cl₁ cl₂ k₁ k₂ j₁ j₂ : ℕ} (hcl₁ : cl₁ < c.numClasses) (hcl₂ : cl₂ < c.numClasses)
    (hk₁ : k₁ < (sl cl₁).length) (hk₂ : k₂ < (sl cl₂).length)
    (hj₁ : j₁ < (g cl₁).2) (hj₂ : j₂ < (g cl₂).2)
    (hne : (cl₁ ≠ cl₂ ∨ k₁ ≠ k₂) ∨ j₁ ≠ j₂) :
    cp (cl₁ * c.maxPages + k₁ / (g cl₁).1) * c.pageCells + k₁ % (g cl₁).1 * (g cl₁).2 + j₁ ≠
      cp (cl₂ * c.maxPages + k₂ / (g cl₂).1) * c.pageCells + k₂ % (g cl₂).1 * (g cl₂).2 + j₂ := by
  intro heq
  have hspp₁ := hgeom.spp_pos cl₁ hcl₁
  have hmul₁ := hgeom.cells_le cl₁ hcl₁
  have hspp₂ := hgeom.spp_pos cl₂ hcl₂
  have hmul₂ := hgeom.cells_le cl₂ hcl₂
  have hb₁ : k₁ % (g cl₁).1 * (g cl₁).2 + j₁ < c.pageCells := by stride_omega
  have hb₂ : k₂ % (g cl₂).1 * (g cl₂).2 + j₂ < c.pageCells := by stride_omega
  rw [Nat.add_assoc _ (_ * _), Nat.add_assoc _ (_ * _)] at heq
  obtain ⟨hoff, hq⟩ := Nat.eq_of_add_mul_eq hb₁ hb₂
    ((Nat.add_comm _ _).trans (heq.trans (Nat.add_comm _ _)))
  obtain ⟨hcl_eq, hp_eq⟩ := hinj cl₁ hcl₁ cl₂ hcl₂ (k₁ / (g cl₁).1)
    (div_lt_classPages hk₁) (k₂ / (g cl₂).1) (div_lt_classPages hk₂) hq
  subst hcl_eq
  obtain ⟨hj_eq, hm⟩ := Nat.eq_of_add_mul_eq hj₁ hj₂
    ((Nat.add_comm _ _).trans (hoff.trans (Nat.add_comm _ _)))
  have hk_eq : k₁ = k₂ := by stride_omega
  rcases hne with (h | h) | h
  · exact h rfl
  · exact h hk_eq
  · exact h hj_eq

end ViewLemmas

/-! ## Packed-Array Slot Descriptors and Framed Read/Write Primitives -/

/-- Tag identifying one of the 5 bit-packed arrays of a `SlabPoolConfig`. -/
inductive SlabSlot where
  /-- Packed free-page successor array (`freeNextOff`). -/
  | freeNext
  /-- Packed per-class slab count array (`clsCountOff`). -/
  | clsCount
  /-- Packed class-to-page table (`clsPageOff`). -/
  | clsPage
  /-- Packed per-slab owner array (`ownerOff`). -/
  | owner
  /-- Packed cell arena (`arenaOff`). -/
  | arena

/-- Region index in `Fin 7` corresponding to `SlabSlot`. -/
@[expose] def SlabSlot.reg : SlabSlot → Fin 7
  | .freeNext => 2
  | .clsCount => 3
  | .clsPage => 4
  | .owner => 5
  | .arena => 6

/-- Word offset of the packed array selected by `SlabSlot`. -/
@[expose] def SlabSlot.off (c : SlabPoolConfig) : SlabSlot → ℕ
  | .freeNext => c.freeNextOff
  | .clsCount => c.clsCountOff
  | .clsPage => c.clsPageOff
  | .owner => c.ownerOff
  | .arena => c.arenaOff

/-- Logical element capacity of the packed array selected by `SlabSlot`. -/
@[expose] def SlabSlot.len (c : SlabPoolConfig) : SlabSlot → ℕ
  | .freeNext => c.maxPages
  | .clsCount => c.numClasses
  | .clsPage => c.numClasses * c.maxPages
  | .owner => c.maxPages * c.maxSlabsPerPage
  | .arena => c.maxPages * c.pageCells

/-- Element bit-width of the packed array selected by `SlabSlot`. -/
@[expose] def SlabSlot.bits (c : SlabPoolConfig) : SlabSlot → ℕ
  | .freeNext | .clsCount | .clsPage => c.ptrBits
  | .owner => c.ownerBits
  | .arena => c.cellBits

/-- Update the single field of `SlabView` corresponding to `SlabSlot`. -/
@[expose] def SlabSlot.upd (v : SlabView) (idx val : ℕ) : SlabSlot → SlabView
  | .freeNext => { v with fn := Function.update v.fn idx val }
  | .clsCount => { v with cc := Function.update v.cc idx val }
  | .clsPage => { v with cp := Function.update v.cp idx val }
  | .owner => { v with ow := Function.update v.ow idx val }
  | .arena => { v with ar := Function.update v.ar idx val }

private theorem SlabSlot.bits_le {w : ℕ} {c : SlabPoolConfig} (sl : SlabSlot)
    (henv : SlabPoolEnv w c) : sl.bits c ≤ w := by
  cases sl <;> first | exact henv.ptrBits_le | exact henv.ownerBits_le | exact henv.cellBits_le

theorem SlabSlot.reg_eq (c : SlabPoolConfig) (sl : SlabSlot) :
    c.region sl.reg =
      (c.base + sl.off c, c.base + sl.off c + packedWords (sl.len c) (sl.bits c) c.w) := by
  cases sl <;> rfl

theorem framedTriple_slabRead {w : ℕ} {c : SlabPoolConfig} {idx : ℕ}
    {s : Memory.State} (sl : SlabSlot) (henv : SlabPoolEnv w c) (hall : c.Allocated s)
    (hidx : idx < sl.len c) :
    Memory.FramedTriple w s
      (readPackedGenProg (((c.base, sl.off c), (sl.bits c, c.w)), idx)) 2 ∅ fun r s' =>
      r = readPacked (c.base + sl.off c) (sl.bits c) c.w s.mem idx ∧ s' = s :=
  framedTriple_regionReadPacked henv.w_eq henv.w_pos hall sl.reg (sl.reg_eq c) hidx

theorem framedTriple_slabWrite {w : ℕ} {c : SlabPoolConfig} {v : SlabView}
    {idx val : ℕ} {s : Memory.State} (sl : SlabSlot) (henv : SlabPoolEnv w c)
    (hwf : Memory.WellFormed w s) (hall : c.Allocated s) (hv : SlabView.Matches c v s.mem)
    (hidx : idx < sl.len c) (hval : val < 2 ^ sl.bits c) :
    Memory.FramedTriple w s
      (writePackedGenProg ((((c.base, sl.off c), (sl.bits c, c.w)), idx), val))
      4 c.footprint fun _ s' => s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
        SlabView.Matches c (sl.upd v idx val) s'.mem := by
  have hw_c : 0 < c.w := henv.w_eq ▸ henv.w_pos
  have hi := sl.reg_eq c
  refine (framedTriple_regionWritePacked henv.w_eq henv.w_pos (sl.bits_le henv) hwf hall
    sl.reg hi hidx).mono le_rfl fun _ s' ⟨hmem', hfr', hwf'⟩ => ?_
  have hother := region_writePacked_mem_ne hw_c henv.disjoint hi hmem' hidx
  obtain ⟨hfh, hbp⟩ := (region_writePacked_wordPair_eq hw_c henv.disjoint hi hmem' hidx 0 1
    (by cases sl <;> decide) (by cases sl <;> decide) rfl rfl hv.fh_eq hv.bp_eq)
  -- Dispatch by written array: update the target field and preserve the other 4 packed arrays.
  cases sl
  · exact ⟨hfr', hwf', hfh, hbp,
      fun x hx => hmem' ▸ readPacked_write_update hw_c hval v.fn s.mem (hv.fn_eq x hx),
      region_writePacked_slot_ne hw_c _ 3 (by decide) hother rfl hv.cc_eq,
      region_writePacked_slot_ne hw_c _ 4 (by decide) hother rfl hv.cp_eq,
      region_writePacked_slot_ne hw_c _ 5 (by decide) hother rfl hv.ow_eq,
      region_writePacked_slot_ne hw_c _ 6 (by decide) hother rfl hv.ar_eq⟩
  · exact ⟨hfr', hwf', hfh, hbp,
      region_writePacked_slot_ne hw_c _ 2 (by decide) hother rfl hv.fn_eq,
      fun x hx => hmem' ▸ readPacked_write_update hw_c hval v.cc s.mem (hv.cc_eq x hx),
      region_writePacked_slot_ne hw_c _ 4 (by decide) hother rfl hv.cp_eq,
      region_writePacked_slot_ne hw_c _ 5 (by decide) hother rfl hv.ow_eq,
      region_writePacked_slot_ne hw_c _ 6 (by decide) hother rfl hv.ar_eq⟩
  · exact ⟨hfr', hwf', hfh, hbp,
      region_writePacked_slot_ne hw_c _ 2 (by decide) hother rfl hv.fn_eq,
      region_writePacked_slot_ne hw_c _ 3 (by decide) hother rfl hv.cc_eq,
      fun x hx => hmem' ▸ readPacked_write_update hw_c hval v.cp s.mem (hv.cp_eq x hx),
      region_writePacked_slot_ne hw_c _ 5 (by decide) hother rfl hv.ow_eq,
      region_writePacked_slot_ne hw_c _ 6 (by decide) hother rfl hv.ar_eq⟩
  · exact ⟨hfr', hwf', hfh, hbp,
      region_writePacked_slot_ne hw_c _ 2 (by decide) hother rfl hv.fn_eq,
      region_writePacked_slot_ne hw_c _ 3 (by decide) hother rfl hv.cc_eq,
      region_writePacked_slot_ne hw_c _ 4 (by decide) hother rfl hv.cp_eq,
      fun x hx => hmem' ▸ readPacked_write_update hw_c hval v.ow s.mem (hv.ow_eq x hx),
      region_writePacked_slot_ne hw_c _ 6 (by decide) hother rfl hv.ar_eq⟩
  · exact ⟨hfr', hwf', hfh, hbp,
      region_writePacked_slot_ne hw_c _ 2 (by decide) hother rfl hv.fn_eq,
      region_writePacked_slot_ne hw_c _ 3 (by decide) hother rfl hv.cc_eq,
      region_writePacked_slot_ne hw_c _ 4 (by decide) hother rfl hv.cp_eq,
      region_writePacked_slot_ne hw_c _ 5 (by decide) hother rfl hv.ow_eq,
      fun x hx => hmem' ▸ readPacked_write_update hw_c hval v.ar s.mem (hv.ar_eq x hx)⟩

/-! ## Word-RAM Realization Safety Helpers -/

theorem slab_cnt_lt_of_div {cnt spp maxP maxS : ℕ} (hspp_pos : 0 < spp)
    (hspp_le : spp ≤ maxS) (hp : cnt / spp < maxP) : cnt < maxP * maxS := by
  have h1 : cnt < maxP * spp := by stride_omega
  stride_omega

theorem mul_add_lt_mul_of_lt {a A b B : ℕ} (ha : a < A) (hb : b < B) :
    a * B + b < A * B := by stride_omega

theorem slab_arena_idx_lt_total {pg s spp sc pageCells maxPages j : ℕ}
    (hpg : pg < maxPages) (hspp : 0 < spp) (hsc : sc ≤ pageCells / spp) (hj : j < sc) :
    pg * pageCells + s % spp * sc + j < maxPages * pageCells := by
  have hmul : spp * sc ≤ pageCells := by stride_omega
  have h2 : s % spp * sc + j < pageCells := by stride_omega
  stride_omega

theorem slab_arena_base_fits {w pg s spp sc pageCells maxPages : ℕ}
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
      exact lt_trans (mul_add_lt_mul_of_lt hpg (Nat.pos_of_ne_zero hpc)) hcap
    · have hmul : spp * sc ≤ pageCells := by stride_omega
      have h2 : s % spp * sc < pageCells := by stride_omega
      exact lt_trans (mul_add_lt_mul_of_lt hpg h2) hcap

section EnvSafety

variable {w : ℕ} {c : SlabPoolConfig}

theorem SlabPoolEnv.maxPages_fits (h : SlabPoolEnv w c) : Fits w c.maxPages :=
  h.maxPages_lt.trans_le (Nat.pow_le_pow_right two_pos h.ptrBits_le)

theorem SlabPoolEnv.maxSlabs_fits (h : SlabPoolEnv w c) :
    Fits w (c.maxPages * c.maxSlabsPerPage) :=
  h.maxSlabs_lt.trans_le (Nat.pow_le_pow_right two_pos h.ptrBits_le)

theorem SlabPoolEnv.freeNextEnd_fits (h : SlabPoolEnv w c) :
    Fits w (c.base + c.freeNextOff + packedWords c.maxPages c.ptrBits w) := by
  simpa only [h.w_eq, SlabPoolConfig.region] using h.fits 2

theorem SlabPoolEnv.clsCountSafe (h : SlabPoolEnv w c) {cl : ℕ} (hcl : cl < c.numClasses) :
    ∃ N', w = c.w ∧ 0 < w ∧ c.ptrBits ≤ w ∧ cl < N' ∧
      c.base + c.clsCountOff + packedWords N' c.ptrBits w < 2 ^ w :=
  h.fits.packedSafe h.w_eq.symm h.w_pos h.ptrBits_le 3 rfl hcl

theorem SlabPoolEnv.clsPageSafe (h : SlabPoolEnv w c) {idx : ℕ}
    (hidx : idx < c.numClasses * c.maxPages) :
    ∃ N', w = c.w ∧ 0 < w ∧ c.ptrBits ≤ w ∧ idx < N' ∧
      c.base + c.clsPageOff + packedWords N' c.ptrBits w < 2 ^ w :=
  h.fits.packedSafe h.w_eq.symm h.w_pos h.ptrBits_le 4 rfl hidx

theorem SlabPoolEnv.ownerSafe (h : SlabPoolEnv w c) {idx : ℕ}
    (hidx : idx < c.maxPages * c.maxSlabsPerPage) :
    ∃ N', w = c.w ∧ 0 < w ∧ c.ownerBits ≤ w ∧ idx < N' ∧
      c.base + c.ownerOff + packedWords N' c.ownerBits w < 2 ^ w :=
  h.fits.packedSafe h.w_eq.symm h.w_pos h.ownerBits_le 5 rfl hidx

theorem SlabPoolEnv.arenaSafe (h : SlabPoolEnv w c) {idx : ℕ}
    (hidx : idx < c.maxPages * c.pageCells) :
    ∃ N', w = c.w ∧ 0 < w ∧ c.cellBits ≤ w ∧ idx < N' ∧
      c.base + c.arenaOff + packedWords N' c.cellBits w < 2 ^ w :=
  h.fits.packedSafe h.w_eq.symm h.w_pos h.cellBits_le 6 rfl hidx

end EnvSafety

end Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool

end
