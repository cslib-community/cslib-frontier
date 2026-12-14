/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.BridgeMath

/-!
# Canonical Leaf Ordering and Leaf-ID-Sorted Rebuild Snapshots (`Section 5`)

This module defines the pure canonical leaf ordering (`canonLeafKey`, `canonLeafSortedList`) and
bottom-up waiting-list model (`canonIdxRank`, `canonUnplacedDown`, `rawWaitFromSorted`,
`canonSubtreeWaitEntries`) used by the Word-RAM rebuild pass ([LiLiangYuZhou2024], Section 5)
independently of `DynamicMatching.Scheme` and `WordRAM`.

## Comparison with `TreeSchedule.canonicalStoreLvl`

`TreeSchedule.canonicalStoreLvl` (`TreeBuild`) selects at each node `(m, u)` the
`tableCap m` smallest unplaced keys in `Fin P.paddedUniv` order (`takeFinset`). In contrast, the
Word-RAM rebuild orders active keys by `canonLeafKey` (`(nodeAt depth x, idAt depth x)`) so that
compressed leaf IDs can be radix-sorted directly without inverting the Feistel permutations, and
`canonUnplacedDown` overflows keys beyond the first `tableCap m` entries in each node's fiber
according to that sorted order (`canonIdxRank`). Whenever key order and `canonLeafKey` order
disagree at a node with more than `tableCap m` unplaced keys, the two storage-level selections
differ. Thus `rawWaitFromSorted` and `canonSubtreeWaitEntries` model the Word-RAM
leaf-ID-sorted rebuild rather than `buildTreeFromSeeds`.

## Main definitions

* `Cslib.DataStructure.Dictionary.SubconstantRedundancy.canonLeafKey`,
  `canonLeafSortedList`: lexicographic leaf-sorting key and canonical duplicate-free listing of
  `g.activeAt S lvl0 hlvl0 u₀`.
* `Cslib.DataStructure.Dictionary.SubconstantRedundancy.canonIdxRank`,
  `canonUnplacedDown`, `rawWaitFromSorted`, `canonSubtreeWaitEntries`: canonical bottom-up
  overflow set and rebuilt waiting-list snapshot for leaf-ID-sorted items.

## Main results

* `Cslib.DataStructure.Dictionary.SubconstantRedundancy.canonLeafKey_le_iff`,
  `canonLeafKey_injOn`, `list_ofFn_eq_canonLeafSortedList`: lexicographic order equivalence,
  injectivity from leaf-ID injectivity, and canonical list uniqueness.
* `Cslib.DataStructure.Dictionary.SubconstantRedundancy.length_rawWaitFromSorted`,
  `length_rawWaitFromSorted_depth`, `nodup_fst_rawWaitFromSorted`: exact overflow cardinality
  per node `(j, u)`, exact leaf-level overflow count `#(activeAt S depth u) - nLow depth`, and
  key duplicate-freeness under level-`j` ID injectivity.

## Implementation notes

`mem_canonLeafSortedList`, `length_canonLeafSortedList`, `nodup_canonLeafSortedList`,
`pairwise_canonLeafSortedList`, `mem_rawWaitFromSorted`, `rawWaitFromSorted_eq_of_list_eq`, and
`canonSubtreeWaitEntries_eq_rawWaitFromSorted` provide unconditional permutation and congruence
interface lemmas for `canonLeafSortedList`, `rawWaitFromSorted`, and `canonSubtreeWaitEntries`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.SubconstantRedundancy

open Cslib.DataStructure
open Cslib.DataStructure.Dictionary
open Finset

/-! ## Section 1: Canonical Leaf Ordering (`canonLeafKey`, `canonLeafSortedList`) -/

/-- Lexicographic integer key `(nodeAt depth x, idAt depth x)` ordering leaf-routed items. -/
@[expose] noncomputable def canonLeafKey (P : TreeSchedule) (g : P.SeedAssignment)
    (x : Fin P.paddedUniv) : ℕ :=
  (g.nodeAt P.depth le_rfl x).val * 2 ^ P.idBits P.depth +
    (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl x).val

/-- `canonLeafKey` compares lexicographically on `(nodeAt depth, idAt depth)`. -/
theorem canonLeafKey_le_iff (P : TreeSchedule) (g : P.SeedAssignment)
    (x y : Fin P.paddedUniv) :
    canonLeafKey P g x ≤ canonLeafKey P g y ↔
      (g.nodeAt P.depth le_rfl x).val < (g.nodeAt P.depth le_rfl y).val ∨
        ((g.nodeAt P.depth le_rfl x).val = (g.nodeAt P.depth le_rfl y).val ∧
         (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl x).val ≤
           (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl y).val) := by
  dsimp only [canonLeafKey]
  set B := 2 ^ P.idBits P.depth
  set nx := (g.nodeAt P.depth le_rfl x).val
  set ny := (g.nodeAt P.depth le_rfl y).val
  set ix := (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl x).val
  set iy := (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl y).val
  have hix : ix < B := (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl x).isLt
  have hiy : iy < B := (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl y).isLt
  constructor
  · intro hle
    have hle' : nx * B + ix ≤ ny * B + iy := hle
    by_cases hlt : nx < ny
    · exact Or.inl hlt
    · by_cases heq : nx = ny
      · rw [heq] at hle'
        exact Or.inr ⟨heq, by omega⟩
      · have hgt : ny + 1 ≤ nx := by omega
        have hm := Nat.mul_le_mul_right B hgt
        rw [Nat.add_mul, Nat.one_mul] at hm
        omega
  · rintro (hlt | ⟨heq, hile⟩)
    · change nx * B + ix ≤ ny * B + iy
      have h1 : nx + 1 ≤ ny := hlt
      have hm := Nat.mul_le_mul_right B h1
      rw [Nat.add_mul, Nat.one_mul] at hm
      omega
    · change nx * B + ix ≤ ny * B + iy
      rw [heq]
      omega

/-- Under leaf-ID injectivity on every leaf under `(lvl0, u₀)`, `canonLeafKey` is injective on
`g.activeAt S lvl0 hlvl0 u₀`. -/
theorem canonLeafKey_injOn {P : TreeSchedule} {g : P.SeedAssignment}
    {S : Finset (Fin P.paddedUniv)} {lvl0 : ℕ} {hlvl0 : lvl0 ≤ P.depth}
    {u₀ : Fin (P.numNodes lvl0)}
    (hinj_leaf : ∀ u : Fin (P.numNodes P.depth), P.InSubtree lvl0 u₀ P.depth u →
      Set.InjOn (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl)
        (g.activeAt S P.depth le_rfl u)) :
    Set.InjOn (canonLeafKey P g) (g.activeAt S lvl0 hlvl0 u₀) := by
  intro x hx y hy hkeq
  have h1 := (canonLeafKey_le_iff P g x y).mp hkeq.le
  have h2 := (canonLeafKey_le_iff P g y x).mp hkeq.ge
  have hne : (g.nodeAt P.depth le_rfl x).val = (g.nodeAt P.depth le_rfl y).val := by omega
  have hie : (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl x).val =
      (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl y).val := by omega
  let u := g.nodeAt P.depth le_rfl x
  have hsub : P.InSubtree lvl0 u₀ P.depth u := by
    refine ⟨hlvl0, ?_⟩
    rw [g.ancestorAt_nodeAt hlvl0 le_rfl x]
    exact (TreeSchedule.SeedAssignment.mem_activeAt_iff.mp hx).2
  have hx_u : x ∈ g.activeAt S P.depth le_rfl u :=
    TreeSchedule.SeedAssignment.mem_activeAt_iff.mpr
      ⟨(TreeSchedule.SeedAssignment.mem_activeAt_iff.mp hx).1, rfl⟩
  have hy_u : y ∈ g.activeAt S P.depth le_rfl u :=
    TreeSchedule.SeedAssignment.mem_activeAt_iff.mpr
      ⟨(TreeSchedule.SeedAssignment.mem_activeAt_iff.mp hy).1, (Fin.ext hne).symm⟩
  exact hinj_leaf u hsub hx_u hy_u (Fin.ext hie)

private abbrev canonLeafRel (P : TreeSchedule) (g : P.SeedAssignment)
    (x y : Fin P.paddedUniv) : Prop :=
  canonLeafKey P g x < canonLeafKey P g y ∨
    (canonLeafKey P g x = canonLeafKey P g y ∧ x ≤ y)

private instance isTrans_canonLeafRel (P : TreeSchedule) (g : P.SeedAssignment) :
    IsTrans (Fin P.paddedUniv) (canonLeafRel P g) :=
  ⟨fun _ _ _ h1 h2 => by
    rcases h1 with hlt1 | ⟨heq1, hle1⟩
    · rcases h2 with hlt2 | ⟨heq2, _⟩
      · exact Or.inl (hlt1.trans hlt2)
      · exact Or.inl (heq2 ▸ hlt1)
    · rcases h2 with hlt2 | ⟨heq2, hle2⟩
      · exact Or.inl (heq1.symm ▸ hlt2)
      · exact Or.inr ⟨heq1.trans heq2, hle1.trans hle2⟩⟩

private instance antisymm_canonLeafRel (P : TreeSchedule) (g : P.SeedAssignment) :
    Std.Antisymm (canonLeafRel P g) :=
  ⟨fun _ _ h1 h2 => by
    rcases h1 with hlt1 | ⟨_, hle1⟩
    · rcases h2 with hlt2 | ⟨_, _⟩
      · exact False.elim (Nat.lt_asymm hlt1 hlt2)
      · exact False.elim (by omega)
    · rcases h2 with hlt2 | ⟨_, hle2⟩
      · exact False.elim (by omega)
      · exact le_antisymm hle1 hle2⟩

private instance total_canonLeafRel (P : TreeSchedule) (g : P.SeedAssignment) :
    Std.Total (canonLeafRel P g) :=
  ⟨fun x y => by
    rcases lt_trichotomy (canonLeafKey P g x) (canonLeafKey P g y) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases le_total x y with hxy | hyx
      · exact Or.inl (Or.inr ⟨heq, hxy⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hyx⟩)
    · exact Or.inr (Or.inl hgt)⟩

/-- Canonical duplicate-free list of `g.activeAt S lvl0 hlvl0 u₀` sorted lexicographically by
`(canonLeafKey P g x, x)`. -/
noncomputable def canonLeafSortedList (P : TreeSchedule) (g : P.SeedAssignment)
    (S : Finset (Fin P.paddedUniv)) (lvl0 : ℕ) (hlvl0 : lvl0 ≤ P.depth)
    (u₀ : Fin (P.numNodes lvl0)) : List (Fin P.paddedUniv) :=
  (g.activeAt S lvl0 hlvl0 u₀).sort (canonLeafRel P g)

/-- Membership in `canonLeafSortedList` coincides unconditionally with `g.activeAt`. -/
theorem mem_canonLeafSortedList {P : TreeSchedule} {g : P.SeedAssignment}
    {S : Finset (Fin P.paddedUniv)} {lvl0 : ℕ} {hlvl0 : lvl0 ≤ P.depth}
    {u₀ : Fin (P.numNodes lvl0)} {x : Fin P.paddedUniv} :
    x ∈ canonLeafSortedList P g S lvl0 hlvl0 u₀ ↔ x ∈ g.activeAt S lvl0 hlvl0 u₀ := by
  dsimp only [canonLeafSortedList]
  exact Finset.mem_sort _

/-- Length of `canonLeafSortedList` equals `(g.activeAt S lvl0 hlvl0 u₀).card`. -/
theorem length_canonLeafSortedList {P : TreeSchedule} {g : P.SeedAssignment}
    {S : Finset (Fin P.paddedUniv)} {lvl0 : ℕ} {hlvl0 : lvl0 ≤ P.depth}
    {u₀ : Fin (P.numNodes lvl0)} :
    (canonLeafSortedList P g S lvl0 hlvl0 u₀).length =
      (g.activeAt S lvl0 hlvl0 u₀).card := by
  dsimp only [canonLeafSortedList]
  exact Finset.length_sort _

/-- `canonLeafSortedList` is unconditionally duplicate-free. -/
theorem nodup_canonLeafSortedList {P : TreeSchedule} {g : P.SeedAssignment}
    {S : Finset (Fin P.paddedUniv)} {lvl0 : ℕ} {hlvl0 : lvl0 ≤ P.depth}
    {u₀ : Fin (P.numNodes lvl0)} :
    (canonLeafSortedList P g S lvl0 hlvl0 u₀).Nodup := by
  dsimp only [canonLeafSortedList]
  exact Finset.sort_nodup _ _

/-- `canonLeafSortedList` is pairwise sorted by `(canonLeafKey P g x, x)`. -/
theorem pairwise_canonLeafSortedList {P : TreeSchedule} {g : P.SeedAssignment}
    {S : Finset (Fin P.paddedUniv)} {lvl0 : ℕ} {hlvl0 : lvl0 ≤ P.depth}
    {u₀ : Fin (P.numNodes lvl0)} :
    (canonLeafSortedList P g S lvl0 hlvl0 u₀).Pairwise fun x y =>
      canonLeafKey P g x < canonLeafKey P g y ∨
        (canonLeafKey P g x = canonLeafKey P g y ∧ x ≤ y) := by
  dsimp only [canonLeafSortedList]
  exact Finset.pairwise_sort _ _

/-- Any injective listing `xk : Fin len → Fin P.paddedUniv` of `g.activeAt S lvl0 hlvl0 u₀` that is
monotone in `canonLeafKey` equals `canonLeafSortedList P g S lvl0 hlvl0 u₀`. -/
theorem list_ofFn_eq_canonLeafSortedList {P : TreeSchedule} {g : P.SeedAssignment}
    {S : Finset (Fin P.paddedUniv)} {lvl0 len : ℕ} {hlvl0 : lvl0 ≤ P.depth}
    {u₀ : Fin (P.numNodes lvl0)} {xk : Fin len → Fin P.paddedUniv}
    (hinj_key : Set.InjOn (canonLeafKey P g) (g.activeAt S lvl0 hlvl0 u₀))
    (hxk_inj : Function.Injective xk)
    (hxk_img : Finset.univ.image xk = g.activeAt S lvl0 hlvl0 u₀)
    (hxk_mono : ∀ k₁ k₂ : Fin len, k₁.val ≤ k₂.val →
      canonLeafKey P g (xk k₁) ≤ canonLeafKey P g (xk k₂)) :
    List.ofFn xk = canonLeafSortedList P g S lvl0 hlvl0 u₀ := by
  let A := g.activeAt S lvl0 hlvl0 u₀
  let xs := canonLeafSortedList P g S lvl0 hlvl0 u₀
  have hmem_ofFn : ∀ x, x ∈ List.ofFn xk ↔ x ∈ A := fun x => by
    dsimp only [A]
    rw [List.mem_ofFn, ← hxk_img]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
  have hp_ofFn : (List.ofFn xk).Pairwise (fun a b => canonLeafKey P g a < canonLeafKey P g b) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.length_ofFn] at hi hj
    rw [List.getElem_ofFn, List.getElem_ofFn]
    have hle := hxk_mono ⟨i, hi⟩ ⟨j, hj⟩ hij.le
    have hne : xk ⟨i, hi⟩ ≠ xk ⟨j, hj⟩ := fun he => by
      have hi_eq := hxk_inj he
      simp only [Fin.mk.injEq] at hi_eq
      omega
    have hkne := mt (hinj_key ((hmem_ofFn _).mp (List.mem_ofFn.mpr ⟨⟨i, hi⟩, rfl⟩))
      ((hmem_ofFn _).mp (List.mem_ofFn.mpr ⟨⟨j, hj⟩, rfl⟩))) hne
    omega
  have hp_can : xs.Pairwise (fun a b => canonLeafKey P g a < canonLeafKey P g b) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hrel := (List.pairwise_iff_getElem.mp pairwise_canonLeafSortedList) i j hi hj hij
    have hne : xs[i] ≠ xs[j] := fun he =>
      absurd (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp
        (nodup_canonLeafSortedList : xs.Nodup)) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) he)) hij.ne
    have ha : xs[i] ∈ A := mem_canonLeafSortedList.mp (List.getElem_mem hi)
    have hb : xs[j] ∈ A := mem_canonLeafSortedList.mp (List.getElem_mem hj)
    rcases hrel with hlt | ⟨heq, _⟩
    · exact hlt
    · exact False.elim (hne (hinj_key ha hb heq))
  have hperm : List.Perm (List.ofFn xk) xs :=
    (List.perm_ext_iff_of_nodup (hp_ofFn.imp fun h => ne_of_apply_ne _ h.ne)
      nodup_canonLeafSortedList).mpr fun x =>
      (hmem_ofFn x).trans mem_canonLeafSortedList.symm
  exact List.Perm.eq_of_pairwise
    (fun _ _ _ _ h1 h2 => absurd (h1.trans h2) (Nat.lt_irrefl _)) hp_ofFn hp_can hperm

/-! ## Section 2: Bottom-Up Overflow and Waiting-List Model (`rawWaitFromSorted`) -/

/-- Canonical fiber rank counting predecessors in `U` with equal key under `f`. -/
@[expose] def canonIdxRank {len : ℕ} (U : Finset (Fin len)) (f : Fin len → ℕ)
    (k : Fin len) : ℕ :=
  (U.filter fun i => i < k ∧ f i = f k).card

/-- Canonical bottom-up overflow set over the bottom `rem` levels of the tree, placing up to
`tableCap m` items per node `(m, u)` in index order of `xk` (`canonLeafKey` order when `xk` is
sorted) and overflowing the remainder. See the module docstring for how this differs from
`TreeSchedule.canonicalStoreLvl`. -/
@[expose] noncomputable def canonUnplacedDown (P : TreeSchedule) (g : P.SeedAssignment) {len : ℕ}
    (xk : Fin len → Fin P.paddedUniv) : (rem : ℕ) → rem ≤ P.depth → Finset (Fin len)
  | 0, _ => Finset.univ
  | rem + 1, hrem =>
    let U := canonUnplacedDown P g xk rem (Nat.le_of_succ_le hrem)
    let m := P.depth - rem
    have hm : m ≤ P.depth := Nat.sub_le _ _
    U.filter fun k => P.tableCap m ≤ canonIdxRank U (fun i => (g.nodeAt m hm (xk i)).val) k

/-- Canonical waiting-list entries produced by the leaf-ID-sorted rebuild at node `(j, u)` on
sorted item function `xk` (independent of `DynamicMatching.Scheme`). -/
@[expose] noncomputable def rawWaitFromSorted (P : TreeSchedule) (g : P.SeedAssignment) {len : ℕ}
    (xk : Fin len → Fin P.paddedUniv) (j : ℕ) (h2j : 2 ≤ j) (hj : j ≤ P.depth)
    (u : Fin (P.numNodes j)) : List (ℕ × ℕ) :=
  let hrem : P.depth - j + 1 ≤ P.depth := by omega
  let U_j1 := canonUnplacedDown P g xk (P.depth - j + 1) hrem
  let OV_u := U_j1.filter fun i => g.nodeAt j hj (xk i) = u
  ((List.finRange len).filter fun i => decide (i ∈ OV_u)).reverse.map fun i =>
    ((g.idAt j (Nat.le_of_lt h2j) hj (xk i)).val,
     (g.idAt (j - 1) (by omega) (by omega) (xk i)).val)

/-- Membership characterization for `rawWaitFromSorted`. -/
theorem mem_rawWaitFromSorted {P : TreeSchedule} {g : P.SeedAssignment} {len : ℕ}
    {xk : Fin len → Fin P.paddedUniv} {j : ℕ} (h2j : 2 ≤ j) (hj : j ≤ P.depth)
    {u : Fin (P.numNodes j)} {c p : ℕ} :
    (c, p) ∈ rawWaitFromSorted P g xk j h2j hj u ↔
      ∃ i ∈ canonUnplacedDown P g xk (P.depth - j + 1) (by omega),
        g.nodeAt j hj (xk i) = u ∧
        (g.idAt j (Nat.le_of_lt h2j) hj (xk i)).val = c ∧
        (g.idAt (j - 1) (by omega) (by omega) (xk i)).val = p := by
  dsimp only [rawWaitFromSorted]
  simp only [List.mem_map, List.mem_reverse, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq, Finset.mem_filter, Prod.mk.injEq, and_assoc]

/-- `rawWaitFromSorted` depends only on `List.ofFn xk`. -/
theorem rawWaitFromSorted_eq_of_list_eq {P : TreeSchedule} {g : P.SeedAssignment} {len₁ len₂ : ℕ}
    {xk₁ : Fin len₁ → Fin P.paddedUniv} {xk₂ : Fin len₂ → Fin P.paddedUniv}
    (heq : List.ofFn xk₁ = List.ofFn xk₂)
    (j : ℕ) (h2j : 2 ≤ j) (hj : j ≤ P.depth) (u : Fin (P.numNodes j)) :
    rawWaitFromSorted P g xk₁ j h2j hj u = rawWaitFromSorted P g xk₂ j h2j hj u := by
  have hlen : len₁ = len₂ := by
    have hcon := congrArg List.length heq
    rw [List.length_ofFn, List.length_ofFn] at hcon
    exact hcon
  subst hlen
  have hfun := List.ofFn_inj.mp heq
  subst hfun
  rfl

private theorem card_filter_rank_ge {len : ℕ} (F : Finset (Fin len)) (cap : ℕ) :
    (F.filter fun k => cap ≤ (F.filter (· < k)).card).card = F.card - cap := by
  induction hn : F.card generalizing F with
  | zero =>
    rw [Finset.card_eq_zero.mp hn, Finset.filter_empty, Finset.card_empty, Nat.zero_sub]
  | succ n ih =>
    have hne : F.Nonempty := Finset.card_pos.mp (by omega)
    let mx := F.max' hne
    let F' := F.erase mx
    have hF'_card : F'.card = n := by
      rw [Finset.card_erase_of_mem (F.max'_mem hne), hn]
      omega
    have hlt_mx : ∀ k ∈ F', k < mx := fun k hk =>
      lt_of_le_of_ne (F.le_max' k (Finset.mem_of_mem_erase hk)) (Finset.ne_of_mem_erase hk)
    have hfilt_sub : ∀ k ∈ F', F.filter (· < k) = F'.filter (· < k) := fun k hk => by
      ext i
      simp only [F', Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨hi, hik⟩ => ⟨⟨(hik.trans (hlt_mx k hk)).ne, hi⟩, hik⟩,
        fun ⟨⟨_, hi⟩, hik⟩ => ⟨hi, hik⟩⟩
    have hfilt_mx : F.filter (· < mx) = F' := by
      ext i
      simp only [F', Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨hi, him⟩ => ⟨him.ne, hi⟩,
        fun ⟨hne_i, hi⟩ => ⟨hi, hlt_mx i (Finset.mem_erase.mpr ⟨hne_i, hi⟩)⟩⟩
    have hih := ih F' hF'_card
    let G := F.filter fun k => cap ≤ (F.filter (· < k)).card
    let G' := F'.filter fun k => cap ≤ (F'.filter (· < k)).card
    have her : G.erase mx = G' := by
      ext k
      simp only [G, G', F', Finset.mem_erase, Finset.mem_filter]
      constructor
      · rintro ⟨hkm, hkF, hcr⟩
        exact ⟨⟨hkm, hkF⟩, (hfilt_sub k (Finset.mem_erase.mpr ⟨hkm, hkF⟩)) ▸ hcr⟩
      · rintro ⟨⟨hkm, hkF⟩, hcr⟩
        exact ⟨hkm, hkF, (hfilt_sub k (Finset.mem_erase.mpr ⟨hkm, hkF⟩)).symm ▸ hcr⟩
    have hmx : mx ∈ G ↔ cap ≤ n := by
      dsimp only [G]
      rw [Finset.mem_filter, hfilt_mx, hF'_card]
      exact and_iff_right (F.max'_mem hne)
    change G.card = n + 1 - cap
    by_cases hcap : cap ≤ n
    · have hcard := Finset.card_erase_add_one (hmx.mpr hcap)
      rw [her, hih] at hcard
      omega
    · have heq := Finset.erase_eq_of_notMem (mt hmx.mp hcap)
      change G.card = n + 1 - cap
      rw [← heq, her]
      change G'.card = n - cap at hih
      rw [hih]
      omega

/-- Exact per-node overflow cardinality: `(rawWaitFromSorted P g xk j h2j hj u).length` equals
`(U_j ∩ {nodeAt j = u}).card - P.tableCap j`, where `U_j` is the unplaced set below level `j`. -/
theorem length_rawWaitFromSorted {P : TreeSchedule} {g : P.SeedAssignment} {len : ℕ}
    {xk : Fin len → Fin P.paddedUniv} {j : ℕ} (h2j : 2 ≤ j) (hj : j ≤ P.depth)
    (u : Fin (P.numNodes j)) :
    let hrem : P.depth - j ≤ P.depth := Nat.sub_le _ _
    let U_j := canonUnplacedDown P g xk (P.depth - j) hrem
    (rawWaitFromSorted P g xk j h2j hj u).length =
      (U_j.filter fun i => g.nodeAt j hj (xk i) = u).card - P.tableCap j := by
  intro hrem U_j
  let hrem1 : P.depth - j + 1 ≤ P.depth := by omega
  let U_j1 := canonUnplacedDown P g xk (P.depth - j + 1) hrem1
  let OV_u := U_j1.filter fun i => g.nodeAt j hj (xk i) = u
  let F := U_j.filter fun i => g.nodeAt j hj (xk i) = u
  have hnodup : ((List.finRange len).filter fun i => decide (i ∈ OV_u)).Nodup :=
    (List.nodup_finRange len).filter _
  have htoFin : ((List.finRange len).filter fun i => decide (i ∈ OV_u)).toFinset = OV_u := by
    ext i
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  have hlen_ov : (rawWaitFromSorted P g xk j h2j hj u).length = OV_u.card := by
    dsimp only [rawWaitFromSorted]
    rw [List.length_map, List.length_reverse, ← List.toFinset_card_of_nodup hnodup, htoFin]
  have hnode_eq : ∀ (m : ℕ) (hm : m ≤ P.depth), m = j → ∀ x,
      (g.nodeAt m hm x).val = (g.nodeAt j hj x).val := by
    rintro _ _ rfl _
    rfl
  have hfn_eq : (fun i => (g.nodeAt (P.depth - (P.depth - j)) (Nat.sub_le _ _) (xk i)).val) =
      fun i => (g.nodeAt j hj (xk i)).val :=
    funext fun i => hnode_eq _ _ (by omega) (xk i)
  have hOV_eq : OV_u = F.filter fun k => P.tableCap j ≤ (F.filter (· < k)).card := by
    ext k
    simp only [OV_u, F, U_j1, canonUnplacedDown, Finset.mem_filter, show P.depth - (P.depth - j) = j
      from by omega, hfn_eq]
    have hcard_eq : (hk : k ∈ F) → canonIdxRank U_j (fun i => (g.nodeAt j hj (xk i)).val) k =
        (F.filter (· < k)).card := fun hk => by
      have hkn := (Finset.mem_filter.mp hk).2
      dsimp only [canonIdxRank]
      congr 1
      ext i
      simp only [F, Finset.mem_filter]
      exact ⟨fun ⟨hiU, hik, heq⟩ => ⟨⟨hiU, Fin.ext (heq.trans (congrArg Fin.val hkn))⟩, hik⟩,
        fun ⟨⟨hiU, hi_node⟩, hik⟩ => ⟨hiU, hik, congrArg Fin.val (hi_node.trans hkn.symm)⟩⟩
    exact ⟨fun ⟨⟨hkU, hrank⟩, hnode⟩ => ⟨⟨hkU, hnode⟩, hcard_eq (Finset.mem_filter.mpr
        ⟨hkU, hnode⟩) ▸ hrank⟩,
      fun ⟨⟨hkU, hnode⟩, hrank⟩ => ⟨⟨hkU, (hcard_eq (Finset.mem_filter.mpr ⟨hkU, hnode⟩)).symm ▸
        hrank⟩, hnode⟩⟩
  rw [hlen_ov, hOV_eq, card_filter_rank_ge F (P.tableCap j)]

/-- At leaf level `P.depth`, when `List.ofFn xk = canonLeafSortedList P g S lvl0 hlvl0 u₀` and
leaf `u` lies in `InSubtree lvl0 u₀`, `(rawWaitFromSorted P g xk P.depth ... u).length` equals
`#(g.activeAt S P.depth le_rfl u) - P.nLow P.depth`. -/
theorem length_rawWaitFromSorted_depth {P : TreeSchedule} {g : P.SeedAssignment}
    {S : Finset (Fin P.paddedUniv)} {lvl0 len : ℕ} {hlvl0 : lvl0 ≤ P.depth}
    {u₀ : Fin (P.numNodes lvl0)} {xk : Fin len → Fin P.paddedUniv}
    (hlist : List.ofFn xk = canonLeafSortedList P g S lvl0 hlvl0 u₀)
    {u : Fin (P.numNodes P.depth)} (hsub : P.InSubtree lvl0 u₀ P.depth u) :
    (rawWaitFromSorted P g xk P.depth P.two_le_depth le_rfl u).length =
      (g.activeAt S P.depth le_rfl u).card - P.nLow P.depth := by
  have hnodup_fn : (List.ofFn xk).Nodup := hlist ▸ nodup_canonLeafSortedList
  have hxk_inj : Function.Injective xk := List.nodup_ofFn.mp hnodup_fn
  have hxk_img : Finset.univ.image xk = g.activeAt S lvl0 hlvl0 u₀ := by
    ext x
    rw [Finset.mem_image]
    have hmem : (∃ i : Fin len, xk i = x) ↔ x ∈ List.ofFn xk := List.mem_ofFn.symm
    rw [← mem_canonLeafSortedList (P := P) (g := g) (S := S) (hlvl0 := hlvl0) (u₀ := u₀),
      ← hlist]
    simp only [Finset.mem_univ, true_and]
    exact hmem
  have hlen := length_rawWaitFromSorted (g := g) P.two_le_depth le_rfl (xk := xk) u
  have hU0 : canonUnplacedDown P g xk (P.depth - P.depth) (Nat.sub_le _ _) = Finset.univ := by
    simp only [Nat.sub_self, canonUnplacedDown]
  have hcap : P.tableCap P.depth = P.nLow P.depth := by
    dsimp only [TreeSchedule.tableCap]
    have h2 := P.two_le_depth
    rw [ite_eq_right (by omega), ite_eq_right (lt_irrefl _)]
  have himg_u : (Finset.univ.filter fun i => g.nodeAt P.depth le_rfl (xk i) = u).image xk =
      g.activeAt S P.depth le_rfl u := by
    ext x
    rw [Finset.mem_image, TreeSchedule.SeedAssignment.mem_activeAt_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hi_f := Finset.mem_filter.mp hi
      have hx_sub : xk i ∈ g.activeAt S lvl0 hlvl0 u₀ :=
        hxk_img ▸ Finset.mem_image_of_mem xk (Finset.mem_univ i)
      exact ⟨(TreeSchedule.SeedAssignment.mem_activeAt_iff.mp hx_sub).1, hi_f.2⟩
    · rintro ⟨hxS, hnx⟩
      have hx_sub : x ∈ g.activeAt S lvl0 hlvl0 u₀ := by
        rw [TreeSchedule.SeedAssignment.mem_activeAt_iff]
        refine ⟨hxS, ?_⟩
        rw [← g.ancestorAt_nodeAt hlvl0 le_rfl x, hnx]
        exact hsub.2
      rw [← hxk_img, Finset.mem_image] at hx_sub
      rcases hx_sub with ⟨i, _, rfl⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnx⟩, rfl⟩
  rw [hlen, hU0, hcap, ← Finset.card_image_of_injective _ hxk_inj, himg_u]

/-- When `xk` injects into `S` and `g.idAt j _ hj` is injective on `g.activeAt S j hj u`, the
compressed keys `(·.1)` in `rawWaitFromSorted P g xk j h2j hj u` are duplicate-free. -/
theorem nodup_fst_rawWaitFromSorted {P : TreeSchedule} {g : P.SeedAssignment}
    {S : Finset (Fin P.paddedUniv)} {len : ℕ} {xk : Fin len → Fin P.paddedUniv}
    (hxk_inj : Function.Injective xk) (hxk_mem : ∀ i, xk i ∈ S)
    {j : ℕ} (h2j : 2 ≤ j) (hj : j ≤ P.depth) (u : Fin (P.numNodes j))
    (hinj_id : Set.InjOn (g.idAt j (Nat.le_of_lt h2j) hj) (g.activeAt S j hj u)) :
    ((rawWaitFromSorted P g xk j h2j hj u).map Prod.fst).Nodup := by
  dsimp only [rawWaitFromSorted]
  rw [List.map_map]
  have hnd : (((List.finRange len).filter fun i => decide (i ∈
      (canonUnplacedDown P g xk (P.depth - j + 1) (by omega)).filter
        fun k => g.nodeAt j hj (xk k) = u)).reverse).Nodup :=
    List.nodup_reverse.mpr ((List.nodup_finRange len).filter _)
  refine hnd.map_on ?_
  intro i₁ hi₁ i₂ hi₂ heq
  rw [List.mem_reverse, List.mem_filter] at hi₁ hi₂
  simp only [List.mem_finRange, true_and, decide_eq_true_eq, Finset.mem_filter] at hi₁ hi₂
  have hx₁ : xk i₁ ∈ g.activeAt S j hj u :=
    TreeSchedule.SeedAssignment.mem_activeAt_iff.mpr ⟨hxk_mem i₁, hi₁.2⟩
  have hx₂ : xk i₂ ∈ g.activeAt S j hj u :=
    TreeSchedule.SeedAssignment.mem_activeAt_iff.mpr ⟨hxk_mem i₂, hi₂.2⟩
  exact hxk_inj (hinj_id hx₁ hx₂ (Fin.ext heq))

/-- Canonical waiting-list entries inside `(lvl0, u₀)` for `(P, g, S)`, evaluated on
`canonLeafSortedList P g S lvl0 hlvl0 u₀` at valid coordinates `2 ≤ j ≤ P.depth` and
`v < P.numNodes j` (yielding `[]` out of bounds; callers restrict to `InSubtree lvl0 u₀`). -/
noncomputable def canonSubtreeWaitEntries (P : TreeSchedule) (g : P.SeedAssignment)
    (S : Finset (Fin P.paddedUniv)) (lvl0 : ℕ) (hlvl0 : lvl0 ≤ P.depth)
    (u₀ : Fin (P.numNodes lvl0)) : WaitEntries :=
  let xs := canonLeafSortedList P g S lvl0 hlvl0 u₀
  let xk : Fin xs.length → Fin P.paddedUniv := fun i => xs[i.val]'i.isLt
  fun j v =>
    if hc : 2 ≤ j ∧ j ≤ P.depth ∧ v < P.numNodes j then
      rawWaitFromSorted P g xk j hc.1 hc.2.1 ⟨v, hc.2.2⟩
    else []

/-- When `List.ofFn xk` equals `canonLeafSortedList P g S lvl0 hlvl0 u₀`,
`canonSubtreeWaitEntries` at valid `(j, u)` agrees with `rawWaitFromSorted P g xk j h2j hj u`. -/
theorem canonSubtreeWaitEntries_eq_rawWaitFromSorted {P : TreeSchedule}
    {g : P.SeedAssignment} {S : Finset (Fin P.paddedUniv)}
    {lvl0 : ℕ} {hlvl0 : lvl0 ≤ P.depth} {u₀ : Fin (P.numNodes lvl0)}
    {len : ℕ} {xk : Fin len → Fin P.paddedUniv}
    (hlist : List.ofFn xk = canonLeafSortedList P g S lvl0 hlvl0 u₀)
    {j : ℕ} (h2j : 2 ≤ j) (hj : j ≤ P.depth) (u : Fin (P.numNodes j)) :
    canonSubtreeWaitEntries P g S lvl0 hlvl0 u₀ j u.val =
      rawWaitFromSorted P g xk j h2j hj u := by
  dsimp only [canonSubtreeWaitEntries]
  rw [dite_eq_left ⟨h2j, hj, u.isLt⟩,
    rawWaitFromSorted_eq_of_list_eq (List.ofFn_getElem.trans hlist.symm)]

/-! ## Section 3: Non-Degenerate Witness -/

private def smallWaitSched : TreeSchedule where
  univ := 1
  valBound := 1
  cap := 4
  depth := 2
  branchBits := fun _ => 1
  nFloor := fun ℓ => if ℓ = 0 then 4 else if ℓ = 1 then 2 else 1
  delta := fun _ => 0
  idBits := fun ℓ => if ℓ = 1 then 3 else 2
  quotOne := 1
  epsInv := 1
  alphaInv := 1
  val_pos := le_rfl
  two_le_cap := by decide
  two_le_depth := le_rfl
  quotOne_pos := le_rfl
  nFloor_zero := rfl
  nFloor_pos := fun ℓ _ => by
    split_ifs
    · decide
    · decide
    · exact le_rfl
  branchBits_pos := fun _ _ => le_rfl
  delta_lt_nFloor := fun ℓ _ _ => by
    split_ifs
    · decide
    · decide
    · decide
  nFloor_step_le := fun ℓ hℓ => by
    obtain rfl | rfl : ℓ = 0 ∨ ℓ = 1 := by omega
    · decide
    · decide
  inner_cap_le := fun _ h2 hlt => absurd (h2.trans_lt hlt) (lt_irrefl _)
  root_cap_le := by decide
  idBits_step_le := fun ℓ h1 hlt => by
    obtain rfl : ℓ = 1 := by omega
    decide
  nHigh_le_two_pow_idBits := fun ℓ h1 hℓ => by
    obtain rfl | rfl : ℓ = 1 ∨ ℓ = 2 := by omega
    · decide
    · decide
  univ_le_padded := by decide

private example :
    ∃ (P : TreeSchedule) (g : P.SeedAssignment) (S : Finset (Fin P.paddedUniv))
      (u : Fin (P.numNodes P.depth)) (idPrev : ℕ),
      (canonLeafSortedList P g S P.depth le_rfl u).length = 2 ∧
      canonSubtreeWaitEntries P g S P.depth le_rfl u P.depth u.val = [(1, idPrev)] := by
  let P := smallWaitSched
  let g : P.SeedAssignment :=
    ⟨fun _ _ _ => Classical.choice (Fintype.card_pos_iff.mp Fintype.card_pos)⟩
  let h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  let u : Fin (P.numNodes P.depth) := ⟨0, P.numNodes_pos P.depth⟩
  let e := g.levelCoordEquiv P.depth h1d le_rfl
  let xk : Fin 2 → Fin P.paddedUniv := fun k =>
    e.symm ⟨u, ⟨k.val, Nat.lt_of_lt_of_le k.isLt (by decide)⟩, ⟨0, P.quotUniv_pos P.depth⟩⟩
  have hid : ∀ k, (g.idAt P.depth h1d le_rfl (xk k)).val = k.val :=
    fun k => congrArg (fun c => c.id.val) (e.apply_symm_apply _)
  have hnd : ∀ k, g.nodeAt P.depth le_rfl (xk k) = u := fun k =>
    (g.levelCoordEquiv_node h1d le_rfl _).symm.trans
      (congrArg TreeSchedule.LevelCoord.node (e.apply_symm_apply _))
  have hkey : ∀ k, canonLeafKey P g (xk k) = k.val := fun k => by
    dsimp only [canonLeafKey]
    rw [hnd k, hid k]
    exact Nat.zero_add _
  let S : Finset (Fin P.paddedUniv) := Finset.univ.image xk
  have hact : g.activeAt S P.depth le_rfl u = S := by
    ext y
    rw [TreeSchedule.SeedAssignment.mem_activeAt_iff]
    refine ⟨fun ⟨hy, _⟩ => hy, fun hy => ⟨hy, ?_⟩⟩
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
    exact hnd k
  have hlist : List.ofFn xk = canonLeafSortedList P g S P.depth le_rfl u := by
    refine list_ofFn_eq_canonLeafSortedList ?_ ?_ hact.symm ?_
    · intro a ha b hb heq
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hact ▸ ha)
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hact ▸ hb)
      rw [hkey i, hkey j] at heq
      exact congrArg xk (Fin.ext heq)
    · intro a b h
      have h' := congrArg (fun z => (g.idAt P.depth h1d le_rfl z).val) h
      rw [hid a, hid b] at h'
      exact Fin.ext h'
    · intro a b hle
      rw [hkey a, hkey b]
      exact hle
  refine ⟨P, g, S, u, (g.idAt (P.depth - 1) (by decide) (by decide) (xk 1)).val,
    hlist ▸ List.length_ofFn, ?_⟩
  rw [canonSubtreeWaitEntries_eq_rawWaitFromSorted hlist P.two_le_depth le_rfl u]
  dsimp only [rawWaitFromSorted]
  have hOV0 : (0 : Fin 2) ∉ canonUnplacedDown P g xk (P.depth - P.depth + 1) (by decide) := by
    intro hm
    have hr := (Finset.mem_filter.mp hm).2
    dsimp only [canonIdxRank] at hr
    rw [Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun i hi =>
      absurd (Finset.mem_filter.mp hi).2.1 (by omega))] at hr
    exact absurd hr (by decide)
  have hOV1 : (1 : Fin 2) ∈ canonUnplacedDown P g xk (P.depth - P.depth + 1) (by decide) := by
    dsimp only [canonUnplacedDown, canonIdxRank, TreeSchedule.tableCap]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by decide, congrArg _ ((hnd 0).trans (hnd 1).symm)⟩⟩⟩
  rw [show List.finRange 2 = [0, 1] from rfl]
  simp only [List.filter_cons, Finset.mem_filter, hOV0, false_and, decide_false, Bool.false_eq_true,
    ite_false, hOV1, hnd 1, and_self, decide_true, ite_true, List.filter_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.map_cons, List.map_nil]
  exact congrArg (fun x => [(x, _)]) (hid 1)

end Cslib.DataStructure.Dictionary.SubconstantRedundancy
