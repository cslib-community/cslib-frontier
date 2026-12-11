/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.Partition.DjpOps
public import CslibFrontier.Algorithms.Lean.Query.MinimumSpanningForest.Contraction.Robust
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.PriorityQueue.WordRAM.SoftHeap.Insert
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.ValidProg
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Setup, CSR, Dynamic-DJP Tree, and Soft-Heap Expansion Specifications

Verifies helper invariants (`remDeg`, `djpVertsList`, `extendDJP`), stride-4 writers
(`partWriteStride4_spec`, `partCopyIndexedEdge_spec`), workspace initialization (`partSetup_spec`),
and Soft-Heap incident-edge expansion (`partTryInsertEdge_spec`, `partExpandVertex_iter_spec`,
`partExpandVertex_spec`) for the `ε = 1 / 16` (`partRankThreshold = 8`) dynamic DJP partition
subroutine.

## Main definitions

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.remDeg`: remaining CSR degree sum outside
  vertex set `S`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.djpVertsList`: ordered vertex list
  `[root, vOut 0, ..., vOut (numSteps - 1)]` of a `DynamicDJPTree`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.extendDJP`: extends a `DynamicDJPTree` by one
  popped cross edge `(vIn, vOut)`.

## Main results

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.partWriteStride4_spec`,
  `partCopyIndexedEdge_spec`, `partSetup_spec`: setup and stride-4 edge-copy specifications.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.partTryInsertEdge_spec`,
  `partExpandVertex_iter_spec`, `partExpandVertex_spec`: Soft-Heap edge insertion and vertex
  expansion specifications with `2450`-per-half-edge amortized cost bound.
-/

public section

namespace Cslib.Algorithms.WordRAM.MinimumSpanningForest

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.Algorithms.Lean.Kruskal Cslib.Query.MinimumSpanningForest
open Cslib.DataStructure.PriorityQueue.WordRAM.SoftHeap

/-! ## Soft-Heap Forest, CSR, Memory Framing, and Dynamic-DJP Helpers -/

/-- Item membership in `forestItems roots` iff paired with some corrupted key in
`forestEntries roots`. -/
private theorem mem_forestItems_iff {it : SHItem} {roots : List SHTree} :
    it ∈ forestItems roots ↔ ∃ c, (it, c) ∈ forestEntries roots := by
  simp [forestItems, Prod.exists]

/-- Live item count in `forestItems roots` is at most `h.itemCount - ic₀`. -/
theorem shInv_forestItems_length_le {w ic₀ nc₀ maxItems maxNodes : ℕ}
    {h : SHHandle} {roots : List SHTree} {created : ℕ → ℕ} {s : Memory.State}
    (hinv : SHInv w ic₀ nc₀ maxItems maxNodes h roots created s) :
    (forestItems roots).length ≤ h.itemCount - ic₀ := by
  have hlen : (forestItemIds roots).length = (forestItems roots).length := by
    simp [forestItemIds, forestItems, forestEntries, SHTree.itemIds, SHTree.allItems]
  have hnd : ((forestItemIds roots).map (fun id => id - (ic₀ + 1))).Nodup := by
    refine List.Nodup.map_on ?_ hinv.itemIds_nodup
    intro a ha b hb _
    have ha' := (hinv.itemIds_range a ha).1
    have hb' := (hinv.itemIds_range b hb).1
    omega
  have hsub : ((forestItemIds roots).map (fun id => id - (ic₀ + 1))).toFinset ⊆
      Finset.range (h.itemCount - ic₀) := by
    intro y hy
    rw [List.mem_toFinset, List.mem_map] at hy
    rcases hy with ⟨id, hid, rfl⟩
    have hid' := hinv.itemIds_range id hid
    exact Finset.mem_range.mpr (by omega)
  calc (forestItems roots).length = (forestItemIds roots).length := hlen.symm
    _ = ((forestItemIds roots).map (fun id => id - (ic₀ + 1))).length := by simp
    _ = ((forestItemIds roots).map (fun id => id - (ic₀ + 1))).toFinset.card :=
      (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (Finset.range (h.itemCount - ic₀)).card := Finset.card_le_card hsub
    _ = h.itemCount - ic₀ := Finset.card_range _

/-- Total CSR degree sum across `Fin n` equals `2 * es.length`. -/
private theorem csr_deg_sum_eq {n : ℕ} {offBase adjBase : ℕ} {es : List (IndexedEdge n)}
    {mem : ℕ → ℕ} (hcsr : HoldsUndirCSR offBase adjBase es mem) :
    (∑ u : Fin n, (mem (offBase + u.val + 1) - mem (offBase + u.val))) = 2 * es.length := by
  have hsum : ∀ k ≤ n, (∀ j < k, mem (offBase + j) ≤ mem (offBase + j + 1)) →
      (∑ i : Fin k, (mem (offBase + i.val + 1) - mem (offBase + i.val))) =
        mem (offBase + k) - mem offBase := by
    intro k
    induction k with
    | zero => intro _ _; simp
    | succ k ih =>
      intro hk hmono
      rw [Fin.sum_univ_castSucc]
      have hk1 := ih (by omega) fun j hj => hmono j (by omega)
      have hle_last := hmono k (Nat.lt_succ_self k)
      have h0_le : mem offBase ≤ mem (offBase + k) := by
        clear hk1 hle_last hk ih
        induction k with
        | zero => simp
        | succ m ihm =>
          have h1 := hmono m (by omega)
          have h2 := ihm (fun j hj => hmono j (by omega))
          rw [show offBase + (m + 1) = offBase + m + 1 by omega]
          omega
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [show offBase + (k + 1) = offBase + k + 1 by omega]
      omega
  have hdeg := hsum n (le_refl n) fun j hj => hcsr.off_mono ⟨j, hj⟩
  rw [hcsr.off_zero, hcsr.off_end, Nat.sub_zero] at hdeg
  exact hdeg

/-- Remaining CSR half-edge degree sum over vertices outside `S`. -/
@[expose] def remDeg (n offBase : ℕ) (mem : ℕ → ℕ) (S : Finset (Fin n)) : ℕ :=
  ∑ u : Fin n, if u ∈ S then 0 else mem (offBase + u.val + 1) - mem (offBase + u.val)

/-- Empty vertex set leaves all `2 * es.length` CSR half-edges unexpanded. -/
theorem remDeg_empty {n offBase adjBase : ℕ} {es : List (IndexedEdge n)} {mem : ℕ → ℕ}
    (hcsr : HoldsUndirCSR offBase adjBase es mem) :
    remDeg n offBase mem ∅ = 2 * es.length := by
  dsimp only [remDeg]
  simp only [Finset.notMem_empty, ↓reduceIte]
  exact csr_deg_sum_eq hcsr

/-- Inserting a fresh vertex `x ∉ S` subtracts `deg(x)` from `remDeg`. -/
theorem remDeg_insert {n offBase : ℕ} {mem : ℕ → ℕ} {S : Finset (Fin n)}
    {x : Fin n} (hx : x ∉ S) :
    remDeg n offBase mem (insert x S) + (mem (offBase + x.val + 1) - mem (offBase + x.val)) =
      remDeg n offBase mem S := by
  dsimp only [remDeg]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
  conv_rhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
  simp only [Finset.mem_insert_self, ↓reduceIte, hx, zero_add]
  have hrest :
      (∑ u ∈ Finset.univ.erase x,
        if u ∈ insert x S then 0 else mem (offBase + u.val + 1) - mem (offBase + u.val)) =
      (∑ u ∈ Finset.univ.erase x,
        if u ∈ S then 0 else mem (offBase + u.val + 1) - mem (offBase + u.val)) := by
    refine Finset.sum_congr rfl fun u hu => ?_
    have hne : u ≠ x := Finset.ne_of_mem_erase hu
    simp [Finset.mem_insert, hne]
  rw [hrest]; omega

/-- Congruence lemma for `remDeg` when offsets agree on `[offBase, offBase + n]`. -/
theorem remDeg_congr {n offBase : ℕ} {m₁ m₂ : ℕ → ℕ} (S : Finset (Fin n))
    (hagree : ∀ k ≤ n, m₂ (offBase + k) = m₁ (offBase + k)) :
    remDeg n offBase m₂ S = remDeg n offBase m₁ S := by
  dsimp only [remDeg]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h1 := hagree u.val (by omega)
  have h2 := hagree (u.val + 1) (by omega)
  rw [← Nat.add_assoc] at h2
  rw [h1, h2]

/-- Antitonicity of `remDeg` with respect to vertex-set inclusion. -/
theorem remDeg_anti {n offBase : ℕ} {mem : ℕ → ℕ} {S T : Finset (Fin n)} (hsub : S ⊆ T) :
    remDeg n offBase mem T ≤ remDeg n offBase mem S := by
  dsimp only [remDeg]
  refine Finset.sum_le_sum fun u _ => ?_
  by_cases huT : u ∈ T
  · simp [huT]
  · have huS : u ∉ S := fun hs => huT (hsub hs)
    simp [huT, huS]

/-- Extracts out-of-set memory agreement from `Memory.Modifies` and preserved frontier. -/
theorem mem_eq_of_modifies_frontier {α : Type} {w : ℕ} {S : Set ℕ} {s : Memory.State}
    {prog : Memory.Prog α}
    (hv : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog))
    (hmod : Memory.Modifies S s ((Memory.spec 0).clientState s prog))
    (hfr : ((Memory.spec 0).clientState s prog).frontier = s.frontier) :
    ∀ x, x ∉ S → ((Memory.spec 0).clientState s prog).mem x = s.mem x := by
  intro x hxS
  by_cases hx : x < s.frontier
  · exact hmod.2 x hx hxS
  · have ha : ((Memory.spec w).clientState s prog).frontier ≤ x := by
      rw [clientState_width w, hfr]; omega
    simpa only [clientState_width w] using Memory.mem_clientState_of_frontier_le s prog hv ha

/-- Ordered vertex list `[root, vOut 0, ..., vOut (numSteps - 1)]` of `D`. -/
@[expose] def djpVertsList {n : ℕ} (D : DynamicDJPTree n) : List (Fin n) :=
  D.root :: (List.finRange D.numSteps).map D.vOut

/-- Length of `djpVertsList D` equals `D.numSteps + 1`. -/
theorem djpVertsList_length {n : ℕ} (D : DynamicDJPTree n) :
    (djpVertsList D).length = D.numSteps + 1 := by
  simp [djpVertsList]

/-- Membership characterization for `D.treeVerts k` (`k ≤ D.numSteps`). -/
private theorem mem_djpVerts_iff_mem_list {n : ℕ} (D : DynamicDJPTree n) :
    ∀ k ≤ D.numSteps, ∀ x : Fin n,
      x ∈ D.treeVerts k ↔ x = D.root ∨ ∃ j : Fin D.numSteps, j.val < k ∧ D.vOut j = x := by
  intro k hk x
  induction k with
  | zero => simp [DynamicDJPTree.treeVerts, djpVerts]
  | succ k ih =>
    dsimp only [DynamicDJPTree.treeVerts, djpVerts]
    have hk_lt : k < D.numSteps := Nat.lt_of_succ_le hk
    simp only [hk_lt, ↓reduceDIte, Finset.mem_insert]
    rw [ih (Nat.le_of_lt hk_lt)]
    constructor
    · rintro (rfl | rfl | ⟨j, hj, rfl⟩)
      · exact .inr ⟨⟨k, hk_lt⟩, Nat.lt_succ_self k, rfl⟩
      · exact .inl rfl
      · exact .inr ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact .inr (.inl rfl)
      · by_cases hj_eq : j.val = k
        · exact .inl (by rw [show j = ⟨k, hk_lt⟩ from Fin.ext hj_eq])
        · exact .inr (.inr ⟨j, by omega, rfl⟩)

/-- Membership in `djpVertsList D` iff membership in `D.treeVerts D.numSteps`. -/
theorem mem_djpVertsList_iff {n : ℕ} (D : DynamicDJPTree n) (x : Fin n) :
    x ∈ djpVertsList D ↔ x ∈ D.treeVerts D.numSteps := by
  rw [mem_djpVerts_iff_mem_list D D.numSteps le_rfl x]
  simp only [djpVertsList, List.mem_cons, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro (rfl | ⟨j, hj⟩)
    · exact .inl rfl
    · exact .inr ⟨j, j.isLt, hj⟩
  · rintro (rfl | ⟨j, _, hj⟩)
    · exact .inl rfl
    · exact .inr ⟨j, hj⟩

/-- Cardinality of `D.treeVerts k` is `k + 1` for `k ≤ D.numSteps`. -/
theorem djpVerts_card {n : ℕ} (D : DynamicDJPTree n) :
    ∀ k ≤ D.numSteps, (D.treeVerts k).card = k + 1 := by
  intro k hk
  induction k with
  | zero => simp [DynamicDJPTree.treeVerts, djpVerts]
  | succ k ih =>
    have hkn : k < D.numSteps := Nat.lt_of_succ_le hk
    dsimp only [DynamicDJPTree.treeVerts, djpVerts]
    simp only [hkn, ↓reduceDIte]
    rw [Finset.card_insert_of_notMem (D.vOut_not_mem ⟨k, hkn⟩), ih hkn.le]

/-- Any `DynamicDJPTree` visits at most `n` distinct vertices (`D.numSteps + 1 ≤ n`). -/
theorem djp_numSteps_add_one_le {n : ℕ} (D : DynamicDJPTree n) :
    D.numSteps + 1 ≤ n := by
  calc D.numSteps + 1 = (D.treeVerts D.numSteps).card := (djpVerts_card D D.numSteps le_rfl).symm
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
    _ = n := Fintype.card_fin n

/-- `djpVertsList D` has no duplicate vertices. -/
theorem djpVertsList_nodup {n : ℕ} (D : DynamicDJPTree n) :
    (djpVertsList D).Nodup := by
  have hv_mem : ∀ k : Fin D.numSteps, D.vOut k ∈ D.treeVerts (k.val + 1) := by
    intro k
    rw [mem_djpVerts_iff_mem_list D (k.val + 1) k.isLt]
    exact .inr ⟨k, Nat.lt_succ_self _, rfl⟩
  have hroot_mem : ∀ k ≤ D.numSteps, D.root ∈ D.treeVerts k := fun k hk => by
    rw [mem_djpVerts_iff_mem_list D k hk]; exact .inl rfl
  have hinj : Function.Injective D.vOut := by
    intro i j hij
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · have him := mem_djpVerts_mono D.root D.vOut hlt (hv_mem i)
      rw [hij] at him; exact absurd him (D.vOut_not_mem j)
    · exact Fin.ext heq
    · have hjm := mem_djpVerts_mono D.root D.vOut hgt (hv_mem j)
      rw [← hij] at hjm; exact absurd hjm (D.vOut_not_mem i)
  refine List.nodup_cons.mpr ⟨?_, (List.nodup_finRange D.numSteps).map hinj⟩
  intro hmem
  simp only [List.mem_map, List.mem_finRange, true_and] at hmem
  rcases hmem with ⟨k, hk⟩
  have hr := hroot_mem k.val k.isLt.le
  rw [← hk] at hr
  exact D.vOut_not_mem k hr

/-- `(k + 1)`-th entry of `djpVertsList D` is `D.vOut k`. -/
theorem djpVertsList_getElem_succ {n : ℕ} (D : DynamicDJPTree n) (k : Fin D.numSteps) :
    (djpVertsList D)[k.val + 1]'(by rw [djpVertsList_length]; omega) = D.vOut k := by
  simp [djpVertsList]

/-- Prefix vertex sets after extending `vOut` by one step agree with `D.treeVerts` up to
`D.numSteps`. -/
theorem djpVerts_extend_eq {n : ℕ} (D : DynamicDJPTree n) (vOut : Fin n) :
    ∀ m ≤ D.numSteps,
      djpVerts D.root (fun k' : Fin (D.numSteps + 1) =>
        if hk' : k'.val < D.numSteps then D.vOut ⟨k'.val, hk'⟩ else vOut) m =
      D.treeVerts m := by
  intro m hm_le
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp only [djpVerts, DynamicDJPTree.treeVerts] at ih ⊢
    have hlt : m < D.numSteps := Nat.lt_of_succ_le hm_le
    simp only [Nat.lt_succ_of_lt hlt, ↓reduceDIte, hlt]
    rw [ih hlt.le]

/-- Appends one popped cross edge `(vIn, vOut)` to a `DynamicDJPTree`. -/
@[expose] def extendDJP {n : ℕ} (D : DynamicDJPTree n) (e : IndexedEdge n) (wPop : ℕ)
    (vIn vOut : Fin n) (hew : e.weight ≤ wPop)
    (hm : (e.u = vIn ∧ e.v = vOut) ∨ (e.v = vIn ∧ e.u = vOut))
    (hvin : vIn ∈ D.treeVerts D.numSteps) (hvout : vOut ∉ D.treeVerts D.numSteps)
    (hfut : ∀ s : Fin D.numSteps,
      (e.u ∈ D.treeVerts s.val ↔ e.v ∉ D.treeVerts s.val) → D.wPop s ≤ wPop) :
    DynamicDJPTree n where
  numSteps := D.numSteps + 1
  root := D.root
  edge k := if hk : k.val < D.numSteps then D.edge ⟨k.val, hk⟩ else e.toWeighted
  wPop k := if hk : k.val < D.numSteps then D.wPop ⟨k.val, hk⟩ else wPop
  vIn k := if hk : k.val < D.numSteps then D.vIn ⟨k.val, hk⟩ else vIn
  vOut k := if hk : k.val < D.numSteps then D.vOut ⟨k.val, hk⟩ else vOut
  edge_weight_le_wPop k :=
    if hk : k.val < D.numSteps then
      have he' : (if hk : k.val < D.numSteps then D.edge ⟨k.val, hk⟩ else e.toWeighted) =
          D.edge ⟨k.val, hk⟩ := dite_eq_left hk
      have hw' : (if hk : k.val < D.numSteps then D.wPop ⟨k.val, hk⟩ else wPop) =
          D.wPop ⟨k.val, hk⟩ := dite_eq_left hk
      (congrArg₂ (· ≤ ·) (congrArg WeightedEdge.weight he') hw').mpr
        (D.edge_weight_le_wPop ⟨k.val, hk⟩)
    else
      have he' : (if hk : k.val < D.numSteps then D.edge ⟨k.val, hk⟩ else e.toWeighted) =
          e.toWeighted := dite_eq_right hk
      have hw' : (if hk : k.val < D.numSteps then D.wPop ⟨k.val, hk⟩ else wPop) =
          wPop := dite_eq_right hk
      (congrArg₂ (· ≤ ·) (congrArg WeightedEdge.weight he') hw').mpr hew
  ends_match k :=
    if hk : k.val < D.numSteps then
      have he' : (if hk : k.val < D.numSteps then D.edge ⟨k.val, hk⟩ else e.toWeighted) =
          D.edge ⟨k.val, hk⟩ := dite_eq_left hk
      have hi' : (if hk : k.val < D.numSteps then D.vIn ⟨k.val, hk⟩ else vIn) =
          D.vIn ⟨k.val, hk⟩ := dite_eq_left hk
      have ho' : (if hk : k.val < D.numSteps then D.vOut ⟨k.val, hk⟩ else vOut) =
          D.vOut ⟨k.val, hk⟩ := dite_eq_left hk
      (D.ends_match ⟨k.val, hk⟩).imp
        (fun ⟨h1, h2⟩ =>
          ⟨(congrArg WeightedEdge.u he').trans (h1.trans hi'.symm),
            (congrArg WeightedEdge.v he').trans (h2.trans ho'.symm)⟩)
        (fun ⟨h1, h2⟩ =>
          ⟨(congrArg WeightedEdge.v he').trans (h1.trans hi'.symm),
            (congrArg WeightedEdge.u he').trans (h2.trans ho'.symm)⟩)
    else
      have he' : (if hk : k.val < D.numSteps then D.edge ⟨k.val, hk⟩ else e.toWeighted) =
          e.toWeighted := dite_eq_right hk
      have hi' : (if hk : k.val < D.numSteps then D.vIn ⟨k.val, hk⟩ else vIn) =
          vIn := dite_eq_right hk
      have ho' : (if hk : k.val < D.numSteps then D.vOut ⟨k.val, hk⟩ else vOut) =
          vOut := dite_eq_right hk
      hm.imp
        (fun ⟨h1, h2⟩ =>
          ⟨(congrArg WeightedEdge.u he').trans (h1.trans hi'.symm),
            (congrArg WeightedEdge.v he').trans (h2.trans ho'.symm)⟩)
        (fun ⟨h1, h2⟩ =>
          ⟨(congrArg WeightedEdge.v he').trans (h1.trans hi'.symm),
            (congrArg WeightedEdge.u he').trans (h2.trans ho'.symm)⟩)
  vIn_mem k :=
    if hk : k.val < D.numSteps then
      have hi' : (if hk : k.val < D.numSteps then D.vIn ⟨k.val, hk⟩ else vIn) =
          D.vIn ⟨k.val, hk⟩ := dite_eq_left hk
      Eq.mpr (congrArg₂ (· ∈ ·) hi' (djpVerts_extend_eq D vOut k.val hk.le))
        (D.vIn_mem ⟨k.val, hk⟩)
    else
      have hi' : (if hk : k.val < D.numSteps then D.vIn ⟨k.val, hk⟩ else vIn) =
          vIn := dite_eq_right hk
      have hk_eq : k.val = D.numSteps :=
        Nat.le_antisymm (Nat.lt_succ_iff.mp k.isLt) (Nat.not_lt.mp hk)
      Eq.mpr (congrArg₂ (· ∈ ·) hi'
        ((congrArg (djpVerts D.root _) hk_eq).trans
          (djpVerts_extend_eq D vOut D.numSteps le_rfl)))
        hvin
  vOut_not_mem k :=
    if hk : k.val < D.numSteps then
      have ho' : (if hk : k.val < D.numSteps then D.vOut ⟨k.val, hk⟩ else vOut) =
          D.vOut ⟨k.val, hk⟩ := dite_eq_left hk
      Eq.mpr (congrArg Not (congrArg₂ (· ∈ ·) ho' (djpVerts_extend_eq D vOut k.val hk.le)))
        (D.vOut_not_mem ⟨k.val, hk⟩)
    else
      have ho' : (if hk : k.val < D.numSteps then D.vOut ⟨k.val, hk⟩ else vOut) =
          vOut := dite_eq_right hk
      have hk_eq : k.val = D.numSteps :=
        Nat.le_antisymm (Nat.lt_succ_iff.mp k.isLt) (Nat.not_lt.mp hk)
      Eq.mpr (congrArg Not (congrArg₂ (· ∈ ·) ho'
        ((congrArg (djpVerts D.root _) hk_eq).trans
          (djpVerts_extend_eq D vOut D.numSteps le_rfl))))
        hvout
  djp_future s s' hlt hcross :=
    have hs_lt : s.val < D.numSteps := Nat.lt_of_lt_of_le hlt (Nat.lt_succ_iff.mp s'.isLt)
    have hve := djpVerts_extend_eq D vOut s.val hs_lt.le
    have hws : (if hk : s.val < D.numSteps then D.wPop ⟨s.val, hk⟩ else wPop) =
        D.wPop ⟨s.val, hs_lt⟩ := dite_eq_left hs_lt
    if hs' : s'.val < D.numSteps then
      have he' : (if hk : s'.val < D.numSteps then D.edge ⟨s'.val, hk⟩ else e.toWeighted) =
          D.edge ⟨s'.val, hs'⟩ := dite_eq_left hs'
      have hws' : (if hk : s'.val < D.numSteps then D.wPop ⟨s'.val, hk⟩ else wPop) =
          D.wPop ⟨s'.val, hs'⟩ := dite_eq_left hs'
      (congrArg₂ (· ≤ ·) hws hws').mpr
        (D.djp_future ⟨s.val, hs_lt⟩ ⟨s'.val, hs'⟩ hlt
          (Eq.mp (congrArg₂ Iff
            (congrArg₂ (· ∈ ·) (congrArg WeightedEdge.u he') hve)
            (congrArg Not (congrArg₂ (· ∈ ·) (congrArg WeightedEdge.v he') hve))) hcross))
    else
      have he' : (if hk : s'.val < D.numSteps then D.edge ⟨s'.val, hk⟩ else e.toWeighted) =
          e.toWeighted := dite_eq_right hs'
      have hws' : (if hk : s'.val < D.numSteps then D.wPop ⟨s'.val, hk⟩ else wPop) =
          wPop := dite_eq_right hs'
      (congrArg₂ (· ≤ ·) hws hws').mpr
        (hfut ⟨s.val, hs_lt⟩
          (Eq.mp (congrArg₂ Iff
            (congrArg₂ (· ∈ ·) (congrArg WeightedEdge.u he') hve)
            (congrArg Not (congrArg₂ (· ∈ ·) (congrArg WeightedEdge.v he') hve))) hcross))

/-- Prefix vertex sets of `extendDJP` agree with `D` for `k ≤ D.numSteps`. -/
theorem extendDJP_treeVerts_le {n : ℕ} (D : DynamicDJPTree n) (e : IndexedEdge n)
    (wPop : ℕ) (vIn vOut : Fin n) (hew hm hvin hvout hfut) (k : ℕ) (hk : k ≤ D.numSteps) :
    (extendDJP D e wPop vIn vOut hew hm hvin hvout hfut).treeVerts k = D.treeVerts k :=
  djpVerts_extend_eq D vOut k hk

/-- Entries of `djpVertsList (extendDJP D ...)` agree with `djpVertsList D` on indices
`< D.numSteps + 1` and equal `vOut` at index `D.numSteps + 1`. -/
theorem djpVertsList_extend_getElem {n : ℕ} (D : DynamicDJPTree n) (e : IndexedEdge n)
    (wPop : ℕ) (vIn vOut : Fin n) (hew hm hvin hvout hfut) (k : ℕ) (hk : k < D.numSteps + 2) :
    (djpVertsList (extendDJP D e wPop vIn vOut hew hm hvin hvout hfut))[k]'(by
      rw [djpVertsList_length]
      exact hk) =
    if h : k < D.numSteps + 1 then
      (djpVertsList D)[k]'(by rw [djpVertsList_length]; exact h)
    else vOut := by
  split_ifs with h
  · rcases k with _ | j
    · simp [djpVertsList, extendDJP]
    · have hj : j < D.numSteps := by omega
      rw [djpVertsList_getElem_succ _ ⟨j, Nat.lt_succ_of_lt hj⟩,
        djpVertsList_getElem_succ D ⟨j, hj⟩]
      simp [extendDJP, hj]
  · have hkeq : k = D.numSteps + 1 := by omega
    subst hkeq
    rw [djpVertsList_getElem_succ _ ⟨D.numSteps, Nat.lt_succ_self _⟩]
    simp [extendDJP]

/-- Final vertex set of `extendDJP` inserts `vOut` into `D.treeVerts D.numSteps`. -/
theorem extendDJP_treeVerts_succ {n : ℕ} (D : DynamicDJPTree n) (e : IndexedEdge n)
    (wPop : ℕ) (vIn vOut : Fin n) (hew hm hvin hvout hfut) :
    (extendDJP D e wPop vIn vOut hew hm hvin hvout hfut).treeVerts (D.numSteps + 1) =
      insert vOut (D.treeVerts D.numSteps) := by
  change djpVerts (extendDJP D e wPop vIn vOut hew hm hvin hvout hfut).root
    (extendDJP D e wPop vIn vOut hew hm hvin hvout hfut).vOut (D.numSteps + 1) = _
  rw [djpVerts]
  have hlt : D.numSteps < (extendDJP D e wPop vIn vOut hew hm hvin hvout hfut).numSteps :=
    Nat.lt_succ_self _
  simp only [hlt, ↓reduceDIte]
  have hv : (extendDJP D e wPop vIn vOut hew hm hvin hvout hfut).vOut ⟨D.numSteps, hlt⟩ =
      vOut := by
    simp [extendDJP]
  rw [hv]
  exact congrArg (insert vOut)
    (extendDJP_treeVerts_le D e wPop vIn vOut hew hm hvin hvout hfut D.numSteps le_rfl)

/-- Tree edge list of `extendDJP` appends `e.toWeighted` to `D.treeEdges`. -/
theorem extendDJP_treeEdges {n : ℕ} (D : DynamicDJPTree n) (e : IndexedEdge n)
    (wPop : ℕ) (vIn vOut : Fin n) (hew hm hvin hvout hfut) :
    (extendDJP D e wPop vIn vOut hew hm hvin hvout hfut).treeEdges =
      D.treeEdges ++ [e.toWeighted] := by
  dsimp only [DynamicDJPTree.treeEdges]
  refine List.ext_getElem (by simp [extendDJP]) fun i hi1 hi2 => ?_
  simp only [List.length_map, List.length_finRange, extendDJP] at hi1
  by_cases hi : i < D.numSteps
  · simp [extendDJP, hi, List.getElem_append_left]
  · have hieq : i = D.numSteps := by omega
    subst hieq
    simp [extendDJP, List.getElem_append_right]

/-- Extracting one item from a nodup Soft-Heap forest preserves edge-ID uniqueness. -/
theorem forestItems_nodup_of_perm {it₀ : SHItem} {roots₁ roots₀ : List SHTree}
    (hperm : (it₀ :: forestItems roots₁).Perm (forestItems roots₀))
    (hnd : ((forestItems roots₀).map SHItem.val).Nodup) :
    ((forestItems roots₁).map SHItem.val).Nodup := by
  rw [← (hperm.map SHItem.val).nodup_iff, List.map_cons] at hnd
  exact (List.nodup_cons.mp hnd).2

/-- Any item from `roots₀` other than popped edge `eIdx` survives into `roots'`. -/
theorem forest_mem_of_pop_ne {m : ℕ} {it₀ : SHItem} {roots₀ roots₁ roots' : List SHTree}
    {eIdx e' : Fin m} {p₀ : SHItem × ℕ}
    (hperm : (it₀ :: forestItems roots₁).Perm (forestItems roots₀))
    (hkeep : ∀ it ∈ forestItems roots₁, it ∈ forestItems roots')
    (he_id : it₀.val = eIdx.val) (hp₀ : p₀ ∈ forestEntries roots₀) (hp₀_id : p₀.1.val = e'.val)
    (hne : e' ≠ eIdx) : ∃ p ∈ forestEntries roots', p.1.val = e'.val := by
  rcases List.mem_cons.mp (hperm.symm.subset (mem_forestItems_iff.mpr ⟨p₀.2, hp₀⟩)) with
    rfl | hmem1
  · exact absurd (Fin.ext (hp₀_id.symm.trans he_id)) hne
  · rcases mem_forestItems_iff.mp (hkeep p₀.1 hmem1) with ⟨c', hc'⟩
    exact ⟨(p₀.1, c'), hc', hp₀_id⟩

/-! ## Stride-4 Writers and `partSetup` Specification -/

/-- Specification of `partWriteStride4`: writes `(a, b, c, eid)` at `dst + 4 * idx` in cost `4`. -/
theorem partWriteStride4_spec {w dst idx a b c eid : ℕ} {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hfa : Fits w a) (hfb : Fits w b) (hfc : Fits w c) (hfid : Fits w eid)
    (hlt : dst + 4 * idx + 3 < s.frontier) :
    let prog := partWriteStride4 ⟨dst, idx, a, b, c, eid⟩
    let s' := (Memory.spec 0).clientState s prog
    partWriteStride4Safe w ⟨dst, idx, a, b, c, eid⟩ s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s = 4 ∧
    s'.frontier = s.frontier ∧
    Memory.WellFormed w s' ∧
    (∀ x, ¬(dst + 4 * idx ≤ x ∧ x < dst + 4 * idx + 4) → s'.mem x = s.mem x) ∧
    s'.mem (dst + 4 * idx) = a ∧ s'.mem (dst + 4 * idx + 1) = b ∧
    s'.mem (dst + 4 * idx + 2) = c ∧ s'.mem (dst + 4 * idx + 3) = eid := by
  obtain ⟨hvh, -, hfr, hS, h0, h1, h2, h3⟩ := FramedTriple.realization_of_frontier_eq (w := w)
    (s := s) (c := 4) (p := partWriteStride4 ⟨dst, idx, a, b, c, eid⟩)
    (S := {x | dst + 4 * idx ≤ x ∧ x < dst + 4 * idx + 4})
    (Q := fun _ t => t.mem (dst + 4 * idx) = a ∧ t.mem (dst + 4 * idx + 1) = b ∧
      t.mem (dst + 4 * idx + 2) = c ∧ t.mem (dst + 4 * idx + 3) = eid) (by
    rw [partWriteStride4_def]; framed_triple
    exact ⟨rfl, by update_simp, by update_simp, by update_simp, by update_simp⟩)
  refine ⟨by rw [partWriteStride4Safe_def]; exact ⟨h16, hlt⟩, hvh, ?_, hfr,
    wellFormed_clientState hwf hvh, fun x hx => by_contra fun h => hx (hS x h), h0, h1, h2, h3⟩
  prog_cost [partWriteStride4_def]

/-- Specification of `partCopyIndexedEdge`: copies one stride-4 edge from `srcBase + 4 * srcIdx`
to `dstBase + 4 * dstIdx` in cost `8` while framing other memory cells. -/
theorem partCopyIndexedEdge_spec {w srcBase dstBase srcIdx dstIdx : ℕ} {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hs_lt : srcBase + 4 * srcIdx + 3 < s.frontier)
    (hd_lt : dstBase + 4 * dstIdx + 3 < s.frontier) :
    let prog := partCopyIndexedEdge ⟨srcBase, dstBase, srcIdx, dstIdx⟩
    let s' := (Memory.spec 0).clientState s prog
    partCopyIndexedEdgeSafe w ⟨srcBase, dstBase, srcIdx, dstIdx⟩ s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 8 ∧
    s'.frontier = s.frontier ∧
    Memory.WellFormed w s' ∧
    (∀ a, ¬(dstBase + 4 * dstIdx ≤ a ∧ a < dstBase + 4 * dstIdx + 4) → s'.mem a = s.mem a) ∧
    (s'.mem (dstBase + 4 * dstIdx) = s.mem (srcBase + 4 * srcIdx) ∧
     s'.mem (dstBase + 4 * dstIdx + 1) = s.mem (srcBase + 4 * srcIdx + 1) ∧
     s'.mem (dstBase + 4 * dstIdx + 2) = s.mem (srcBase + 4 * srcIdx + 2) ∧
     s'.mem (dstBase + 4 * dstIdx + 3) = s.mem (srcBase + 4 * srcIdx + 3)) := by
  obtain ⟨-, hvh_w, hc_w, hfr_w, hwf_w, hmod_w, h0, h1, h2, h3⟩ := partWriteStride4_spec h16 hwf
    (hwf.mem_fits (srcBase + 4 * srcIdx)) (hwf.mem_fits (srcBase + 4 * srcIdx + 1))
    (hwf.mem_fits (srcBase + 4 * srcIdx + 2)) (hwf.mem_fits (srcBase + 4 * srcIdx + 3)) hd_lt
  have hft_w := FramedTriple.of_realization (S := Set.univ) hvh_w hfr_w fun _ _ => trivial
  obtain ⟨hvh, hc, -, hst⟩ := (framedTriple_iff_realization (w := w) (s := s) (c := 8)
    (p := partCopyIndexedEdge ⟨srcBase, dstBase, srcIdx, dstIdx⟩) (S := Set.univ)
    (Q := fun _ t => t = (Memory.spec 0).clientState s (partWriteStride4 ⟨dstBase, dstIdx,
      s.mem (srcBase + 4 * srcIdx), s.mem (srcBase + 4 * srcIdx + 1),
      s.mem (srcBase + 4 * srcIdx + 2), s.mem (srcBase + 4 * srcIdx + 3)⟩))).mp (by
    rw [partCopyIndexedEdge_def]; framed_triple)
  refine ⟨by rw [partCopyIndexedEdgeSafe_def]; exact ⟨h16, hs_lt, hd_lt⟩, hvh, hc,
    hst ▸ hfr_w, hst ▸ hwf_w, fun a ha => hst ▸ hmod_w a ha, hst ▸ h0, hst ▸ h1, hst ▸ h2,
    hst ▸ h3⟩

/-- Name the realization result and final state of a sub-program together with a framed triple
fixing them, for composing sequential stages without repeating the sub-program expression. -/
theorem stage_triple {α : Type} {w : ℕ} {s : Memory.State} {p : Memory.Prog α}
    (hv : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p)) :
    ∃ r t, (Memory.spec 0).clientResult s p = r ∧ (Memory.spec 0).clientState s p = t ∧
      FramedTriple w s p (memoryCost p s) Set.univ fun r' t' => r' = r ∧ t' = t :=
  ⟨_, _, rfl, rfl, FramedTriple.univ_of_realization hv le_rfl rfl rfl⟩

/-- Framed specification of `partCopyIndexedEdge` copying input edge `e` into slot `c` of a
stride-4 output array at `dst`. -/
theorem partCopyIndexedEdge_framed {w n : ℕ} (L : PartLayout w n) {t : Memory.State}
    {e : Fin L.es.length} {dst c : ℕ} (hin : HoldsIndexedEdges L.edgeBase L.es t.mem)
    (hfit : ∀ x < L.bufBase, Fits w (t.mem x)) (hdst : dst + 4 * c + 3 < t.frontier)
    (hsrc : L.bufBase ≤ t.frontier) :
    FramedTriple w t (partCopyIndexedEdge ⟨L.edgeBase, dst, e.val, c⟩) 8
      (Set.Ico (dst + 4 * c) (dst + 4 * c + 4))
      fun _ t' => t'.frontier = t.frontier ∧
        HoldsIndexedEdges (dst + 4 * c) [L.es[e.val]'e.isLt] t'.mem := by
  obtain ⟨hu, hv, hw, hid⟩ := hin e.val e.isLt
  have := e.isLt
  have := L.edge_lt_bufBase
  simp only [partCopyIndexedEdge_def, partWriteStride4_def]
  framed_walk
  iterate 4 exact hfit _ (by omega)
  refine ⟨rfl, fun j hj => ?_⟩
  obtain rfl : j = 0 := by simpa using hj
  simp only [List.getElem_singleton, Nat.mul_zero, Nat.add_zero]
  update_simp
  exact ⟨hu, hv, hw, hid⟩

attribute [local wram_arith] partSHFuel shFuelBound partRankThreshold

/-- Specification of `partSetup`: constructs CSR, allocates Soft-Heap pool (`rankThreshold = 8`),
zeros initial `dead`, `inCur`, and `edgeState` arrays, and yields a validated `PartLayout`. -/
theorem partSetup_spec {w n edgeBase maxsize : ℕ} {es : List (IndexedEdge n)}
    {s : Memory.State} (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hn_pos : 1 ≤ n) (hmax_pos : 1 ≤ maxsize)
    (hin : HoldsIndexedEdges edgeBase es s.mem)
    (hin_lt : edgeBase + 4 * es.length ≤ s.frontier)
    (hfit : Fits w (s.frontier + 1100 * (es.length + n + 1))) :
    let prog := partSetup ⟨n, es.length, edgeBase, maxsize⟩
    let res := (Memory.spec 0).clientResult s prog
    let s' := (Memory.spec 0).clientState s prog
    partSetupSafe w ⟨n, es.length, edgeBase, maxsize⟩ s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 17 * es.length + 8 * n + 9 ∧
    res.env.n = n ∧ res.env.m = es.length ∧ res.env.edgeBase = edgeBase ∧
    res.env.maxsize = maxsize ∧
    res.env.bufBase = s.frontier + (2 * n + 4 * es.length + 1) +
      (3 * (2 * es.length + 1) + 12 * (4 * es.length + 1)) ∧
    res.sh = ⟨res.sh.itemBase, res.sh.nodeBase, 0, 0, 0, partRankThreshold⟩ ∧
    s'.frontier = res.env.bufBase + (14 * n + 14 * es.length) ∧
    Memory.WellFormed w s' ∧
    (∀ a < s.frontier, s'.mem a = s.mem a) ∧
    HoldsIndexedEdges edgeBase es s'.mem ∧
    HoldsUndirCSR res.env.offBase res.env.adjBase es s'.mem ∧
    SHInv w 0 0 (2 * es.length) (4 * es.length) res.sh [] (fun _ => 0) s' ∧
    (∀ j < 2 * n, s'.mem (res.env.bufBase + j) = 0) ∧
    (∀ j < es.length, s'.mem (res.env.bufBase + 14 * n + j) = 0) ∧
    ∃ L : PartLayout w n,
      L.toEnv = res.env ∧ L.es = es ∧ L.edgeBase = edgeBase ∧ L.maxsize = maxsize ∧
      L.offBase = res.env.offBase ∧ L.adjBase = res.env.adjBase ∧
      L.itemBase = res.sh.itemBase ∧ L.nodeBase = res.sh.nodeBase ∧
      L.bufBase = res.env.bufBase ∧ L.initFrontier = s.frontier := by
  let m := es.length
  have hft_csr := buildUndirCSR_spec h16 hwf hin hin_lt (by fits)
  obtain ⟨-, -, -, hcsr1, hcsr2, hfr1, hwf1, hcsr_hold⟩ := framedTriple_iff_realization.mp hft_csr
  set csr := (Memory.spec 0).clientResult s (buildUndirCSR ⟨n, m, edgeBase⟩)
  set s1 := (Memory.spec 0).clientState s (buildUndirCSR ⟨n, m, edgeBase⟩)
  obtain ⟨hv_pool, hm_pool, hp1, hp2, hfr2, hmod2, hwf2⟩ :=
    allocPool_spec (maxItems := 2 * m) (maxNodes := 4 * m) hwf1 (by fits)
  set pool := (Memory.spec 0).clientResult s1 (allocPool (2 * m) (4 * m))
  set s2 := (Memory.spec 0).clientState s1 (allocPool (2 * m) (4 * m))
  let bufBase := s2.frontier
  let s3 : Memory.State := ⟨s2.mem, bufBase + (14 * n + 14 * m)⟩
  have hfit_buf : Fits w (bufBase + (14 * n + 14 * m)) := by dsimp only [bufBase]; fits
  have hwf3 : Memory.WellFormed w s3 := ⟨hfit_buf, fun a => hwf2.mem_fits a⟩
  have hft_z1 := fillConstProg_spec (base := bufBase) (val := 0) (count := 2 * n) hwf3
    (by fits) (by fits) (by dsimp only [s3]; omega)
  obtain ⟨hv_z1, -, hmod_z1, hfr4, hwf4, hval4⟩ := framedTriple_iff_realization.mp hft_z1
  set s4 := (Memory.spec 0).clientState s3 (fillConstProg bufBase 0 (2 * n))
  have hft_z2 := fillConstProg_spec (base := bufBase + 14 * n) (val := 0) (count := m) hwf4
    (by fits) (by fits) (by rw [hfr4]; dsimp only [s3]; omega)
  obtain ⟨hv_z2, -, hmod_z2, hfr5, hwf5, hval5⟩ := framedTriple_iff_realization.mp hft_z2
  set s5 := (Memory.spec 0).clientState s4 (fillConstProg (bufBase + 14 * n) 0 m)
  have hagree_z1 : ∀ x, x ∉ Set.Ico bufBase (bufBase + 2 * n) → s4.mem x = s3.mem x :=
    mem_eq_of_modifies_frontier hv_z1 hmod_z1 hfr4
  have hagree_z2 : ∀ x, x ∉ Set.Ico (bufBase + 14 * n) (bufBase + 14 * n + m) →
      s5.mem x = s4.mem x :=
    mem_eq_of_modifies_frontier hv_z2 hmod_z2 hfr5
  have hft_pool : FramedTriple w s1 (allocPool (2 * m) (4 * m)) 2 ∅ fun r t => r = pool ∧ t = s2 :=
    framedTriple_iff_realization.mpr
      ⟨hv_pool, hm_pool.le, ⟨by rw [hfr2]; omega, fun a ha _ => hmod2 a ha⟩, rfl, rfl⟩
  obtain ⟨hv_all, hcost_all, hmod_all, hres_eq, hs'_eq⟩ := (framedTriple_iff_realization
    (w := w) (s := s) (p := partSetup ⟨n, m, edgeBase, maxsize⟩) (c := 17 * es.length + 8 * n + 9)
    (S := Set.Ici s.frontier) (Q := fun r t => r = ⟨⟨n, m, edgeBase, maxsize, csr.offBase,
      csr.adjBase, bufBase⟩, ⟨pool.1, pool.2, 0, 0, 0, partRankThreshold⟩⟩ ∧ t = s5)).mp (by
    rw [partSetup_def]; framed_triple)
  have hs5_below_s1 : ∀ a < s1.frontier, s5.mem a = s1.mem a := fun a ha =>
    ((hagree_z2 a (by region_omega)).trans (hagree_z1 a (by region_omega))).trans (hmod2 a ha)
  have hs5_below_init : ∀ a < s.frontier, s5.mem a = s.mem a := fun a ha => by
    rw [← hs'_eq]; exact hmod_all.2 a ha (not_le.mpr ha)
  have hin' : HoldsIndexedEdges edgeBase es s5.mem :=
    hin.congr fun a _ ha => hs5_below_init a (by omega)
  have hcsr' : HoldsUndirCSR csr.offBase csr.adjBase es s5.mem :=
    hcsr_hold.congr (fun a _ ha => hs5_below_s1 a (by omega))
      (fun a _ ha => hs5_below_s1 a (by omega))
  have hsh' : SHInv w 0 0 (2 * m) (4 * m) ⟨pool.1, pool.2, 0, 0, 0, partRankThreshold⟩
      [] (fun _ => 0) s5 :=
    shInit_inv h16 hwf5 (by omega) (by omega)
      (by rw [hp1, hfr5, hfr4]; dsimp only [s3, bufBase]; rw [hfr2]; omega)
      (by rw [hp2, hfr5, hfr4]; dsimp only [s3, bufBase]; rw [hfr2]; omega)
      (by rw [hp1, hp2]; exact Or.inl (by omega))
      (by dsimp only [shFuelBound, partRankThreshold]; exact hfit.of_le (by omega))
  have hedges_in : ∀ j < m, s.mem (edgeBase + 4 * j) < n ∧ s.mem (edgeBase + 4 * j + 1) < n :=
    fun j hj => ⟨(hin j hj).1 ▸ es[j].u.isLt, (hin j hj).2.1 ▸ es[j].v.isLt⟩
  have hsafe : partSetupSafe w ⟨n, m, edgeBase, maxsize⟩ s := by
    rw [partSetupSafe_def]; dsimp only [m]
    exact ⟨h16, hin_lt, by fits, hedges_in, by rw [hfr1]; fits, hfit_buf, by fits, by fits⟩
  have hval4' : ∀ j < 2 * n, s5.mem (bufBase + j) = 0 := fun j hj =>
    (hagree_z2 _ (by region_omega)).trans (hval4 j hj)
  let L : PartLayout w n :=
    { es := es, edgeBase := edgeBase, maxsize := maxsize, offBase := csr.offBase,
      adjBase := csr.adjBase, itemBase := pool.1, nodeBase := pool.2, bufBase := bufBase,
      initFrontier := s.frontier, h16 := h16, hmax_pos := hmax_pos, hn_pos := hn_pos,
      hin_lt := hin_lt, hoff_ge := le_of_eq hcsr1.symm,
      hoff_adj := by rw [hcsr1, hcsr2]; omega,
      hadj_it := by rw [hcsr2, hp1, hfr1]; omega,
      hit_nd := by rw [hp1, hp2],
      hnd_buf := by dsimp only [bufBase]; rw [hp2, hfr2],
      hfit_end := by dsimp only [bufBase, m]; rw [hfr2, hfr1]; fits,
      hfit_fuel := by wram_omega }
  dsimp only
  rw [hres_eq, hs'_eq]
  refine ⟨hsafe, hv_all, hcost_all, rfl, rfl, rfl, rfl, ?_, rfl, by rw [hfr5, hfr4], hwf5,
    hs5_below_init, hin', hcsr', hsh', hval4', hval5, L, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩
  dsimp only [bufBase]; rw [hfr2, hfr1]; dsimp only [m]; omega

/-! ## Dynamic Soft-Heap Vertex Expansion (`partTryInsertEdge`, `partExpandVertex`) -/

/-- Specification of `partTryInsertEdge`: conditionally inserts an active cross edge into the
Soft Heap with amortized slack `≤ 2445` (`3` reads + `2440` at `rankThreshold = 8`). -/
theorem partTryInsertEdge_spec {w n : ℕ} (L : PartLayout w n)
    (cid nb eIdx ic₀ nc₀ : ℕ) (h : SHHandle) (roots : List SHTree) (created : ℕ → ℕ)
    (s : Memory.State) (hfr : s.frontier = L.bufBase + (14 * n + 14 * L.es.length))
    (hrt : h.rankThreshold = partRankThreshold)
    (hsh : SHInv w ic₀ nc₀ (2 * L.es.length) (4 * L.es.length) h roots created s)
    (hin_edges : HoldsIndexedEdges L.edgeBase L.es s.mem)
    (he_lt : eIdx < L.es.length) (hnb_lt : nb < n)
    (hcap : h.itemCount < 2 * L.es.length ∨
      s.mem (L.bufBase + 14 * n + eIdx) ≠ 0 ∨ s.mem (L.bufBase + n + nb) = cid) :
    let d : PartTryInsertArgs := ⟨L.edgeBase, L.bufBase, n, L.es.length, cid, nb, eIdx, h⟩
    let prog := partTryInsertEdge d
    let h' := (Memory.spec 0).clientResult s prog
    let s' := (Memory.spec 0).clientState s prog
    partTryInsertEdgeSafe w d s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    s'.frontier = s.frontier ∧
    Memory.WellFormed w s' ∧
    (∀ a, s'.mem a ≠ s.mem a → InSHPool ic₀ nc₀ (2 * L.es.length) (4 * L.es.length) h a) ∧
    h'.itemBase = h.itemBase ∧ h'.nodeBase = h.nodeBase ∧
    h'.rankThreshold = partRankThreshold ∧
    ∃ roots' created',
      SHInv w ic₀ nc₀ (2 * L.es.length) (4 * L.es.length) h' roots' created' s' ∧
      (memoryCost prog s : ℚ) + totalPhi partRankThreshold roots' ≤
        totalPhi partRankThreshold roots + 2445 ∧
      (∀ p ∈ forestEntries roots',
        (∃ c₀, (p.1, c₀) ∈ forestEntries roots ∧ c₀ ≤ p.2) ∨
        (s.mem (L.bufBase + 14 * n + eIdx) = 0 ∧ s.mem (L.bufBase + n + nb) ≠ cid ∧
          p.1 = ⟨h.itemCount + 1, eIdx, L.es[eIdx].weight⟩ ∧ L.es[eIdx].weight ≤ p.2)) ∧
      (s.mem (L.bufBase + 14 * n + eIdx) = 0 → s.mem (L.bufBase + n + nb) ≠ cid →
        h'.itemCount = h.itemCount + 1 ∧
        (forestItems roots').Perm
          (⟨h.itemCount + 1, eIdx, L.es[eIdx].weight⟩ :: forestItems roots)) ∧
      (¬(s.mem (L.bufBase + 14 * n + eIdx) = 0 ∧ s.mem (L.bufBase + n + nb) ≠ cid) →
        h' = h ∧ s' = s ∧ roots' = roots ∧ created' = created) := by
  let m := L.es.length
  let d : PartTryInsertArgs := ⟨L.edgeBase, L.bufBase, n, m, cid, nb, eIdx, h⟩
  have h16 := L.h16
  have hwf := hsh.wf
  have hfuel_fit : Fits w (500 * (2 * m + 1)) := by
    simpa [partSHFuel, shFuelBound, partRankThreshold] using L.hfit_fuel
  have hst_lt : L.bufBase + 14 * n + eIdx < s.frontier := by rw [hfr]; omega
  have hnb_fr : L.bufBase + n + nb < s.frontier := by rw [hfr]; omega
  have he_lt_fr : L.edgeBase + 4 * eIdx + 2 < s.frontier := by
    have := L.edge_lt_itemBase; have := L.hit_nd; have := L.hnd_buf; rw [hfr]; omega
  by_cases hcond : s.mem (L.bufBase + 14 * n + eIdx) = 0 ∧ s.mem (L.bufBase + n + nb) ≠ cid
  · obtain ⟨hst, hnb⟩ := hcond
    have hcap_lt : h.itemCount < 2 * m := by omega
    have hfuel_ge : shFuelBound h.rankThreshold (2 * m) ≤ 500 * (2 * m + 1) := by
      rw [hrt]; dsimp only [shFuelBound, partRankThreshold]; exact le_rfl
    have hins_all := shInsert_spec (val := eIdx) (origKey := s.mem (L.edgeBase + 4 * eIdx + 2))
      hsh hcap_lt (by fits [L.hfit_end]) (by fits) hfuel_ge hfuel_fit
    rcases hins_all with ⟨hv_ins, hsafe_ins, h_ib, h_nb, h_ic, _h_nc, h_rt, h_sfr, h_mod,
      roots', created', hsh', hperm', hent', hpot'⟩
    have hsafe : partTryInsertEdgeSafe w d s := by
      simp only [partTryInsertEdgeSafe_def, d]
      exact ⟨h16, hfuel_fit, by fits, hst_lt, fun _ => ⟨hnb_fr, fun _ => ⟨he_lt_fr, hsafe_ins⟩⟩⟩
    set insP := shInsert (h, eIdx, s.mem (L.edgeBase + 4 * eIdx + 2), 500 * (2 * m + 1))
    have hft_ins := FramedTriple.of_realization (S := Set.univ) hv_ins h_sfr fun _ _ => trivial
    obtain ⟨hvh, hcost, -, hres_eq, hs'_eq⟩ := (framedTriple_iff_realization (w := w) (s := s)
      (p := partTryInsertEdge d) (S := Set.univ) (c := 3 + memoryCost insP s)
      (Q := fun r t => r = (Memory.spec 0).clientResult s insP ∧
        t = (Memory.spec 0).clientState s insP)).mp (by
      rw [partTryInsertEdge_def]; dsimp only [d]; framed_triple)
    have hwt_eq : s.mem (L.edgeBase + 4 * eIdx + 2) = L.es[eIdx].weight :=
      (hin_edges eIdx he_lt).2.2.1
    rw [hwt_eq] at hperm'
    dsimp only [d] at hres_eq hs'_eq hcost ⊢
    rw [hres_eq, hs'_eq]
    refine ⟨hsafe, hvh, h_sfr, hsh'.wf, h_mod, h_ib, h_nb, h_rt.trans hrt, roots', created', hsh',
      ?_, fun p hp => ?_, fun _ _ => ⟨h_ic, hperm'⟩, fun hnot => absurd ⟨hst, hnb⟩ hnot⟩
    · rw [hrt] at hpot'
      have : ((partRankThreshold : ℕ) : ℚ) = 8 := by norm_num [partRankThreshold]
      cast_linarith
    · rcases hent' p hp with ⟨hp1, hp2⟩ | hc₀
      · exact .inr ⟨hst, hnb, hp1.trans (by rw [hwt_eq]), hwt_eq ▸ hp2⟩
      · exact .inl hc₀
  · have hsafe : partTryInsertEdgeSafe w d s := by
      simp only [partTryInsertEdgeSafe_def, d]
      exact ⟨h16, hfuel_fit, by fits, hst_lt, fun h0 =>
        ⟨hnb_fr, fun hne => absurd ⟨h0, hne⟩ hcond⟩⟩
    obtain ⟨hvh, hcost_le, -, hres_eq, hs'_eq⟩ := (framedTriple_iff_realization (w := w) (s := s)
      (p := partTryInsertEdge d) (S := ∅) (c := 2) (Q := fun r t => r = h ∧ t = s)).mp (by
      rw [partTryInsertEdge_def]; dsimp only [d]
      refine FramedTriple.read_bind (c := 1) hst_lt
        (FramedTriple.ite (fun hst => ?_) fun _ => FramedTriple.pure ⟨rfl, rfl⟩)
      exact FramedTriple.read_bind hnb_fr (FramedTriple.ite (fun hne => absurd ⟨hst, hne⟩ hcond)
        fun _ => FramedTriple.pure ⟨rfl, rfl⟩))
    have hc : (memoryCost (partTryInsertEdge d) s : ℚ) ≤ 2 := by exact_mod_cast hcost_le
    dsimp only [d] at hres_eq hs'_eq hc ⊢
    rw [hres_eq, hs'_eq]
    exact ⟨hsafe, hvh, rfl, hwf, fun a hne => absurd rfl hne, rfl, rfl, hrt, roots, created, hsh,
      by linarith, fun p hp => .inl ⟨p.2, hp, le_rfl⟩, fun h0 hne => absurd ⟨h0, hne⟩ hcond,
      fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩

/-- Distinct positions of vertex `u`'s CSR adjacency slice in a loopless multigraph hold distinct
edge indices. -/
private theorem csr_slice_edgeId_inj {n offBase adjBase : ℕ} {es : List (IndexedEdge n)}
    {mem : ℕ → ℕ} (hcsr : HoldsUndirCSR offBase adjBase es mem)
    (hsimp : ∀ i : Fin es.length, es[i.val].u ≠ es[i.val].v) (u : Fin n) {p q : ℕ}
    (hp₁ : mem (offBase + u.val) ≤ p) (hp₂ : p < mem (offBase + u.val + 1))
    (hq₁ : mem (offBase + u.val) ≤ q) (hq₂ : q < mem (offBase + u.val + 1))
    (h : mem (adjBase + 2 * p + 1) = mem (adjBase + 2 * q + 1)) : p = q := by
  have hperm := (hcsr.adj_perm u).map Prod.snd
  simp only [List.map_append, List.map_map, Function.comp_def] at hperm
  have := (List.nodup_map_iff_inj_on List.nodup_range).mp (hperm.nodup_iff.mpr <|
    List.nodup_append.mpr ⟨((List.nodup_finRange _).filter _).map Fin.val_injective,
      ((List.nodup_finRange _).filter _).map Fin.val_injective, by
        rintro _ hx _ hy rfl
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
        obtain ⟨j, hj, hij⟩ := List.mem_map.mp hy
        obtain rfl : i = j := (Fin.ext hij).symm
        simp only [List.mem_filter, decide_eq_true_eq] at hi hj
        exact hsimp i (hi.2.trans hj.2.symm)⟩)
    (p - mem (offBase + u.val)) (List.mem_range.mpr (by omega))
    (q - mem (offBase + u.val)) (List.mem_range.mpr (by omega))
    (by rwa [Nat.add_sub_cancel' hp₁, Nat.add_sub_cancel' hq₁])
  omega

/-- Loop invariant of `partExpandVertex_iter_spec` after `k` steps from position `j₀`, with
Soft-Heap forest `roots` and creation stamps `created`. -/
structure ExpandIterInv {w n : ℕ} (L : PartLayout w n)
    (cid ic₀ nc₀ : ℕ) (u : Fin n) (h₀ hInit : SHHandle) (roots₀ rootsInit : List SHTree)
    (s₀ : Memory.State) (edgeState0 : ℕ → ℕ) (j₀ k : ℕ)
    (st : PartExpandState) (s : Memory.State) (roots : List SHTree) (created : ℕ → ℕ) :
    Prop where
  /-- Current CSR cursor equals `j₀ + k`. -/
  hidx : st.idx = j₀ + k
  /-- Memory frontier is unchanged from `s₀`. -/
  hfr : s.frontier = s₀.frontier
  /-- All modified addresses lie inside `h₀`'s Soft-Heap pool. -/
  hmod : ∀ x, s.mem x ≠ s₀.mem x →
    InSHPool ic₀ nc₀ (2 * L.es.length) (4 * L.es.length) h₀ x
  /-- Soft-Heap item pool base matches `h₀`. -/
  hib : st.sh.itemBase = h₀.itemBase
  /-- Soft-Heap node pool base matches `h₀`. -/
  hnb : st.sh.nodeBase = h₀.nodeBase
  /-- Soft-Heap rank threshold equals `partRankThreshold`. -/
  hrt : st.sh.rankThreshold = partRankThreshold
  /-- Soft-Heap item count does not decrease. -/
  hic_ge : hInit.itemCount ≤ st.sh.itemCount
  /-- At most `k` items were inserted across `k` steps. -/
  hic_le : st.sh.itemCount ≤ hInit.itemCount + k
  /-- Soft-Heap structural invariant holds in `s`. -/
  hsh : SHInv w ic₀ nc₀ (2 * L.es.length) (4 * L.es.length) st.sh roots created s
  /-- Forest items carry pairwise distinct edge IDs. -/
  hnd : ((forestItems roots).map SHItem.val).Nodup
  /-- Forest item count grows by the number of inserted items. -/
  hlen : (forestItems roots).length =
    (forestItems rootsInit).length + (st.sh.itemCount - hInit.itemCount)
  /-- All initially present forest items survive. -/
  hkeep : ∀ it ∈ forestItems rootsInit, it ∈ forestItems roots
  /-- Every forest entry came from `roots₀` or an earlier CSR slot of `u`. -/
  hprev : ∀ p ∈ forestEntries roots,
    p.1.val ∈ (forestItems roots₀).map SHItem.val ∨
    ∃ t, s₀.mem (L.offBase + u.val) ≤ t ∧ t < j₀ + k ∧
      s₀.mem (L.adjBase + 2 * t + 1) = p.1.val
  /-- Every forest entry either survived from `rootsInit` or was inserted from `[j₀, j₀ + k)`. -/
  hent : ∀ p ∈ forestEntries roots,
    (∃ c₀, (p.1, c₀) ∈ forestEntries rootsInit ∧ c₀ ≤ p.2) ∨
    ∃ t : ℕ, j₀ ≤ t ∧ t < j₀ + k ∧
      ∃ eIdx : Fin L.es.length, s₀.mem (L.adjBase + 2 * t) < n ∧
        s₀.mem (L.adjBase + 2 * t + 1) = eIdx.val ∧
        p.1.val = eIdx.val ∧ p.1.origKey = L.es[eIdx].weight ∧ p.1.origKey ≤ p.2 ∧
        edgeState0 eIdx.val = 0 ∧
        s₀.mem (L.bufBase + n + s₀.mem (L.adjBase + 2 * t)) ≠ cid
  /-- Every active cross half-edge in `[j₀, j₀ + k)` has an entry in `roots`. -/
  hcov : ∀ t : ℕ, j₀ ≤ t → t < j₀ + k →
    let nb := s₀.mem (L.adjBase + 2 * t)
    let eIdx := s₀.mem (L.adjBase + 2 * t + 1)
    edgeState0 eIdx = 0 → s₀.mem (L.bufBase + n + nb) ≠ cid →
    ∃ p ∈ forestEntries roots,
      p.1.val = eIdx ∧ ∃ hlt : eIdx < L.es.length,
        p.1.origKey = (L.es[eIdx]'hlt).weight ∧ p.1.origKey ≤ p.2

/-- Preserves edge-ID uniqueness, forest item count, and item survival across one
`partTryInsertEdge` step of `ExpandIterInv`. -/
theorem ExpandIterInv.step_forest_props {w n : ℕ} {L : PartLayout w n}
    {cid ic₀ nc₀ : ℕ} {u : Fin n} {h₀ hInit : SHHandle} {roots₀ rootsInit : List SHTree}
    {s₀ s : Memory.State} {edgeState0 : ℕ → ℕ} {j₀ t : ℕ}
    {st : PartExpandState} {roots roots₁ : List SHTree} {created : ℕ → ℕ} {sh₁ : SHHandle}
    (W : ExpandIterInv L cid ic₀ nc₀ u h₀ hInit roots₀ rootsInit s₀ edgeState0 j₀ t st s roots
      created)
    (hcsr₀ : HoldsUndirCSR L.offBase L.adjBase L.es s₀.mem)
    (hsimp : ∀ e : Fin L.es.length, (L.es[e.val]'e.isLt).u ≠ (L.es[e.val]'e.isLt).v)
    (hno_dup₀ : ∀ p ∈ forestEntries roots₀,
      ∃ eIdx : Fin L.es.length, p.1.val = eIdx.val ∧
        ((L.es[eIdx.val]'eIdx.isLt).u = u ∨ (L.es[eIdx.val]'eIdx.isLt).v = u →
          ∃ nb : Fin n, (((L.es[eIdx.val]'eIdx.isLt).u = u ∧ (L.es[eIdx.val]'eIdx.isLt).v = nb) ∨
            ((L.es[eIdx.val]'eIdx.isLt).v = u ∧ (L.es[eIdx.val]'eIdx.isLt).u = nb)) ∧
            s₀.mem (L.bufBase + n + nb.val) = cid))
    {i : Fin L.es.length} {x : Fin n}
    (hj₁ : s₀.mem (L.offBase + u.val) ≤ j₀ + t) (hj₂ : j₀ + t < s₀.mem (L.offBase + u.val + 1))
    (hx : s₀.mem (L.adjBase + 2 * (j₀ + t)) = x.val)
    (hi : s₀.mem (L.adjBase + 2 * (j₀ + t) + 1) = i.val)
    (hends : ((L.es[i.val]'i.isLt).u = u ∧ (L.es[i.val]'i.isLt).v = x) ∨
      ((L.es[i.val]'i.isLt).v = u ∧ (L.es[i.val]'i.isLt).u = x))
    (htry_ins : edgeState0 (s₀.mem (L.adjBase + 2 * (j₀ + t) + 1)) = 0 →
      s₀.mem (L.bufBase + n + s₀.mem (L.adjBase + 2 * (j₀ + t))) ≠ cid →
      sh₁.itemCount = st.sh.itemCount + 1 ∧
      (forestItems roots₁).Perm
        (⟨st.sh.itemCount + 1, i.val, (L.es[i.val]'i.isLt).weight⟩ :: forestItems roots))
    (htry_skip : ¬(edgeState0 (s₀.mem (L.adjBase + 2 * (j₀ + t) + 1)) = 0 ∧
      s₀.mem (L.bufBase + n + s₀.mem (L.adjBase + 2 * (j₀ + t))) ≠ cid) →
      sh₁ = st.sh ∧ roots₁ = roots) :
    st.sh.itemCount ≤ sh₁.itemCount ∧ sh₁.itemCount ≤ st.sh.itemCount + 1 ∧
    ((forestItems roots₁).map SHItem.val).Nodup ∧
    (forestItems roots₁).length =
      (forestItems rootsInit).length + (sh₁.itemCount - hInit.itemCount) ∧
    ∀ it ∈ forestItems roots, it ∈ forestItems roots₁ := by
  by_cases hcond : edgeState0 (s₀.mem (L.adjBase + 2 * (j₀ + t) + 1)) = 0 ∧
      s₀.mem (L.bufBase + n + s₀.mem (L.adjBase + 2 * (j₀ + t))) ≠ cid
  · obtain ⟨hic, hperm⟩ := htry_ins hcond.1 hcond.2
    have := W.hic_ge
    refine ⟨by omega, by omega, ?_,
      by rw [hperm.length_eq, List.length_cons, W.hlen, hic]; omega,
      fun it hit => hperm.symm.subset (.tail _ hit)⟩
    rw [(hperm.map SHItem.val).nodup_iff, List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, W.hnd⟩
    obtain ⟨it', hit', heid'⟩ := List.mem_map.mp hmem
    obtain ⟨c', hc'⟩ := mem_forestItems_iff.mp hit'
    rcases W.hprev (it', c') hc' with hmem₀ | ⟨t', ht'₁, ht'₂, ht'_eq⟩
    · obtain ⟨it₀, hit₀, heid₀⟩ := List.mem_map.mp hmem₀
      obtain ⟨c₀, hc₀⟩ := mem_forestItems_iff.mp hit₀
      obtain ⟨e₀, he₀_id, he₀_imp⟩ := hno_dup₀ (it₀, c₀) hc₀
      obtain rfl : e₀ = i := Fin.ext (he₀_id.symm.trans (heid₀.trans heid'))
      obtain ⟨nb', hnb', hcid⟩ := he₀_imp (hends.imp And.left And.left)
      have hnb_eq : s₀.mem (L.adjBase + 2 * (j₀ + t)) = nb'.val := by
        rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hnb' with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · rw [hx, ← h2, h4]
        · exact absurd (h1.trans h3.symm) (hsimp _)
        · exact absurd (h3.trans h1.symm) (hsimp _)
        · rw [hx, ← h2, h4]
      exact hcond.2 (hnb_eq ▸ hcid)
    · have := csr_slice_edgeId_inj hcsr₀ hsimp u ht'₁ (by omega) hj₁ hj₂
        (ht'_eq.trans (heid'.trans hi.symm))
      omega
  · obtain ⟨hsh_eq, rfl⟩ := htry_skip hcond
    rw [hsh_eq]
    exact ⟨le_rfl, Nat.le_succ _, W.hnd, W.hlen, fun _ h => h⟩

/-- Single-step specification for `partExpandStep`, advancing `ExpandIterInv` by one CSR half-edge
at amortized cost `≤ 2450`. -/
theorem partExpandStep_spec {w n : ℕ} (L : PartLayout w n)
    (cid ic₀ nc₀ : ℕ) (u : Fin n) (h₀ hInit : SHHandle) (roots₀ rootsInit : List SHTree)
    (s₀ : Memory.State) (edgeState0 : ℕ → ℕ)
    (hfr₀ : s₀.frontier = L.bufBase + (14 * n + 14 * L.es.length))
    (hib₀ : h₀.itemBase = L.itemBase) (hnb₀ : h₀.nodeBase = L.nodeBase)
    (hcsr₀ : HoldsUndirCSR L.offBase L.adjBase L.es s₀.mem)
    (hin₀ : HoldsIndexedEdges L.edgeBase L.es s₀.mem)
    (hedgeSt₀ : ∀ i < L.es.length, s₀.mem (L.bufBase + 14 * n + i) = edgeState0 i)
    (hsimp : ∀ e : Fin L.es.length, (L.es[e.val]'e.isLt).u ≠ (L.es[e.val]'e.isLt).v)
    (hno_dup₀ : ∀ p ∈ forestEntries roots₀,
      ∃ eIdx : Fin L.es.length, p.1.val = eIdx.val ∧
        ((L.es[eIdx.val]'eIdx.isLt).u = u ∨ (L.es[eIdx.val]'eIdx.isLt).v = u →
          ∃ nb : Fin n, (((L.es[eIdx.val]'eIdx.isLt).u = u ∧ (L.es[eIdx.val]'eIdx.isLt).v = nb) ∨
            ((L.es[eIdx.val]'eIdx.isLt).v = u ∧ (L.es[eIdx.val]'eIdx.isLt).u = nb)) ∧
            s₀.mem (L.bufBase + n + nb.val) = cid))
    {k j₀ t : ℕ} (ht : t < k)
    (hjk : j₀ + k ≤ s₀.mem (L.offBase + u.val + 1))
    (hj_ge : s₀.mem (L.offBase + u.val) ≤ j₀)
    (hcap_j : hInit.itemCount + (s₀.mem (L.offBase + u.val + 1) - j₀) ≤ 2 * L.es.length)
    {roots : List SHTree} {created : ℕ → ℕ} {st : PartExpandState} {s : Memory.State}
    (W : ExpandIterInv L cid ic₀ nc₀ u h₀ hInit roots₀ rootsInit s₀ edgeState0 j₀ t st s roots
      created) :
    let stepD : PartAdjEnv := ⟨L.adjBase, L.edgeBase, L.bufBase, n, L.es.length, cid⟩
    let prog := partExpandStep (stepD, st)
    partExpandStepSafe w (stepD, st) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    ∃ roots₁ created₁,
      ExpandIterInv L cid ic₀ nc₀ u h₀ hInit roots₀ rootsInit s₀ edgeState0 j₀ (t + 1)
        ((Memory.spec 0).clientResult s prog) ((Memory.spec 0).clientState s prog)
        roots₁ created₁ ∧
      (memoryCost prog s : ℚ) + totalPhi partRankThreshold roots₁ ≤
        totalPhi partRankThreshold roots + 2450 ∧
      Memory.Modifies {x | InSHPool ic₀ nc₀ (2 * L.es.length) (4 * L.es.length) h₀ x} s
        ((Memory.spec 0).clientState s prog) := by
  have hend_le := hcsr₀.offset_le_end (u.val + 1) u.isLt
  rw [← Nat.add_assoc] at hend_le
  let stepD : PartAdjEnv := ⟨L.adjBase, L.edgeBase, L.bufBase, n, L.es.length, cid⟩
  let S : Set ℕ := {x | InSHPool ic₀ nc₀ (2 * L.es.length) (4 * L.es.length) h₀ x}
  have hj₁ : s₀.mem (L.offBase + u.val) ≤ j₀ + t := by omega
  have hj₂ : j₀ + t < s₀.mem (L.offBase + u.val + 1) := by omega
  obtain ⟨i, x, hx, hi, hends⟩ := hcsr₀.slot u hj₁ hj₂
  set nb := s₀.mem (L.adjBase + 2 * (j₀ + t))
  set e := s₀.mem (L.adjBase + 2 * (j₀ + t) + 1)
  have he_lt : e < L.es.length := hi ▸ i.isLt
  have hnb_lt : nb < n := hx ▸ x.isLt
  have hagree := L.agree_outside_inSHPool hib₀ hnb₀ W.hmod
  have hadj0 : s.mem (L.adjBase + 2 * st.idx) = nb :=
    W.hidx.symm ▸ hagree.1 _ (by have := L.hadj_it; omega)
  have hadj1 : s.mem (L.adjBase + 2 * st.idx + 1) = e :=
    W.hidx.symm ▸ hagree.1 _ (by have := L.hadj_it; omega)
  have hadj_lt : L.adjBase + 2 * st.idx + 1 < s.frontier := by
    rw [W.hidx, W.hfr, hfr₀]
    have := L.csr_lt_bufBase
    omega
  have hst_agree : s.mem (L.bufBase + 14 * n + e) = edgeState0 e :=
    (hagree.2 _ (by omega)).trans (hedgeSt₀ _ he_lt)
  have hin_agree : s.mem (L.bufBase + n + nb) = s₀.mem (L.bufBase + n + nb) :=
    hagree.2 _ (by omega)
  obtain ⟨htry_safe, htry_vh, htry_fr, -, htry_mod, htry_ib, htry_nb, htry_rt, roots₁, created₁,
      hsh₁, htry_cost, htry_ent, htry_ins, htry_skip⟩ :=
    partTryInsertEdge_spec L cid nb e ic₀ nc₀ st.sh roots created s (W.hfr.trans hfr₀) W.hrt
      W.hsh ((L.congr_below_itemBase hagree.1).1 hin₀) he_lt hnb_lt
      (.inl (by have := W.hic_le; omega))
  simp only [hst_agree, hin_agree] at htry_ent htry_ins htry_skip
  set tryP := partTryInsertEdge ⟨L.edgeBase, L.bufBase, n, L.es.length, cid, nb, e, st.sh⟩
  set sh₁ := (Memory.spec 0).clientResult s tryP
  set s₁ := (Memory.spec 0).clientState s tryP
  have hpool : ∀ x, InSHPool ic₀ nc₀ (2 * L.es.length) (4 * L.es.length) st.sh x ↔
      InSHPool ic₀ nc₀ (2 * L.es.length) (4 * L.es.length) h₀ x := fun x => by
    simp only [InSHPool]
    rw [W.hib, W.hnb]
  have hft_try : FramedTriple w s (partTryInsertEdge ⟨L.edgeBase, L.bufBase, n, L.es.length,
      cid, s.mem (L.adjBase + 2 * st.idx), s.mem (L.adjBase + 2 * st.idx + 1), st.sh⟩)
      (memoryCost tryP s) S fun r t => r = sh₁ ∧ t = s₁ := by
    rw [hadj0, hadj1]
    exact FramedTriple.of_realization htry_vh htry_fr fun x hx => (hpool x).mp (htry_mod x hx)
  obtain ⟨hstep_vh, hcost, hmod_step, hres_eq, hs'_eq⟩ := (framedTriple_iff_realization (w := w)
    (s := s) (p := partExpandStep (stepD, st)) (S := S) (c := 2 + memoryCost tryP s)
    (Q := fun r t => r = ⟨st.idx + 1, sh₁⟩ ∧ t = s₁)).mp (by
    rw [partExpandStep_def]
    dsimp only [stepD]
    framed_triple)
  obtain ⟨hic₁, hic₂, hnd₁, hlen₁, hkeep_step⟩ :=
    W.step_forest_props hcsr₀ hsimp hno_dup₀ hj₁ hj₂ hx hi hends
      (fun h1 h2 => by simpa only [hi] using htry_ins h1 h2)
      (fun h => let ⟨h1, _, h3, _⟩ := htry_skip h; ⟨h1, h3⟩)
  refine ⟨?_, hstep_vh, roots₁, created₁, ?_, ?_, hmod_step⟩
  · rw [partExpandStepSafe_def]
    dsimp only [stepD]
    rw [hadj0, hadj1]
    exact ⟨L.h16, by fits [L.hfit_end, W.hidx], hadj_lt, htry_safe⟩
  · rw [hres_eq, hs'_eq]
    refine ⟨by have := W.hidx; dsimp only; omega, htry_fr.trans W.hfr, fun x hx => ?_,
      htry_ib.trans W.hib, htry_nb.trans W.hnb, htry_rt, W.hic_ge.trans hic₁,
      by have := W.hic_le; dsimp only; omega, hsh₁, hnd₁,
      hlen₁, fun it hit => hkeep_step it (W.hkeep it hit), fun p hp => ?_, fun p hp => ?_, ?_⟩
    · by_cases hx' : s₁.mem x = s.mem x
      · exact W.hmod x (hx' ▸ hx)
      · exact (hpool x).mp (htry_mod x hx')
    · rcases htry_ent p hp with ⟨c₀, hc₀, -⟩ | ⟨-, -, hp1, -⟩
      · exact (W.hprev _ hc₀).imp_right fun ⟨t', h1, h2, h3⟩ => ⟨t', h1, by omega, h3⟩
      · exact .inr ⟨j₀ + t, hj₁, by omega, by rw [hp1]⟩
    · rcases htry_ent p hp with ⟨c₀, hc₀, hle⟩ | ⟨hcond1, hcond2, hp1, -⟩
      · rcases W.hent _ hc₀ with ⟨c₁, hc₁, hle₁⟩ | ⟨t', h1, h2, eIdx, h3, h4, h5, h6, -, h7⟩
        · exact .inl ⟨c₁, hc₁, hle₁.trans hle⟩
        · exact .inr ⟨t', h1, by omega, eIdx, h3, h4, h5, h6, hsh₁.origKey_le_ckey _ hp, h7⟩
      · exact .inr ⟨j₀ + t, by omega, by omega, ⟨e, he_lt⟩, hnb_lt, rfl, by rw [hp1],
          by rw [hp1]; rfl, hsh₁.origKey_le_ckey _ hp, hcond1, hcond2⟩
    · intro t' ht'₁ ht'₂ nb' e' hst' hnb'
      by_cases ht' : t' = j₀ + t
      · subst ht'
        obtain ⟨c, hc⟩ := mem_forestItems_iff.mp
          ((htry_ins hst' hnb').2.symm.subset List.mem_cons_self)
        exact ⟨_, hc, rfl, he_lt, rfl, hsh₁.origKey_le_ckey _ hc⟩
      · obtain ⟨p, hp, hp1, hlt, hp2, -⟩ := W.hcov t' ht'₁ (by omega) hst' hnb'
        obtain ⟨c₁, hc₁⟩ :=
          mem_forestItems_iff.mp (hkeep_step _ (mem_forestItems_iff.mpr ⟨p.2, hp⟩))
        exact ⟨(p.1, c₁), hc₁, hp1, hlt, hp2, hsh₁.origKey_le_ckey _ hc₁⟩
  · cast_linarith

/-- Loop invariant and amortized `2450`-per-half-edge specification for iterating
`partExpandStep` across `k` adjacent half-edges of `u`. -/
theorem partExpandVertex_iter_spec {w n : ℕ} (L : PartLayout w n)
    (cid ic₀ nc₀ : ℕ) (u : Fin n) (h₀ : SHHandle) (roots₀ : List SHTree)
    (s₀ : Memory.State) (edgeState0 : ℕ → ℕ)
    (hfr₀ : s₀.frontier = L.bufBase + (14 * n + 14 * L.es.length))
    (hib₀ : h₀.itemBase = L.itemBase) (hnb₀ : h₀.nodeBase = L.nodeBase)
    (hcsr₀ : HoldsUndirCSR L.offBase L.adjBase L.es s₀.mem)
    (hin₀ : HoldsIndexedEdges L.edgeBase L.es s₀.mem)
    (hedgeSt₀ : ∀ i < L.es.length, s₀.mem (L.bufBase + 14 * n + i) = edgeState0 i)
    (hsimp : ∀ e : Fin L.es.length, (L.es[e.val]'e.isLt).u ≠ (L.es[e.val]'e.isLt).v)
    (hno_dup₀ : ∀ p ∈ forestEntries roots₀,
      ∃ eIdx : Fin L.es.length, p.1.val = eIdx.val ∧
        ((L.es[eIdx.val]'eIdx.isLt).u = u ∨ (L.es[eIdx.val]'eIdx.isLt).v = u →
          ∃ nb : Fin n, (((L.es[eIdx.val]'eIdx.isLt).u = u ∧ (L.es[eIdx.val]'eIdx.isLt).v = nb) ∨
            ((L.es[eIdx.val]'eIdx.isLt).v = u ∧ (L.es[eIdx.val]'eIdx.isLt).u = nb)) ∧
            s₀.mem (L.bufBase + n + nb.val) = cid))
    (k j₀ : ℕ) (hInit : SHHandle) (rootsInit : List SHTree) (createdInit : ℕ → ℕ)
    (sInit : Memory.State)
    (hjk : j₀ + k ≤ s₀.mem (L.offBase + u.val + 1))
    (hj_ge : s₀.mem (L.offBase + u.val) ≤ j₀)
    (hfr : sInit.frontier = s₀.frontier)
    (hmod : ∀ x, sInit.mem x ≠ s₀.mem x →
      InSHPool ic₀ nc₀ (2 * L.es.length) (4 * L.es.length) h₀ x)
    (hib : hInit.itemBase = h₀.itemBase) (hnb : hInit.nodeBase = h₀.nodeBase)
    (hrtInit : hInit.rankThreshold = partRankThreshold)
    (hsh : SHInv w ic₀ nc₀ (2 * L.es.length) (4 * L.es.length) hInit rootsInit createdInit sInit)
    (hnd : ((forestItems rootsInit).map SHItem.val).Nodup)
    (hprev : ∀ p ∈ forestEntries rootsInit,
      p.1.val ∈ (forestItems roots₀).map SHItem.val ∨
      ∃ t, s₀.mem (L.offBase + u.val) ≤ t ∧ t < j₀ ∧
        s₀.mem (L.adjBase + 2 * t + 1) = p.1.val)
    (hcap_j : hInit.itemCount + (s₀.mem (L.offBase + u.val + 1) - j₀) ≤ 2 * L.es.length) :
    let m := L.es.length
    let stepD : PartAdjEnv := ⟨L.adjBase, L.edgeBase, L.bufBase, n, m, cid⟩
    let prog := iterate partExpandStep stepD k ⟨j₀, hInit⟩
    let a' := (Memory.spec 0).clientResult sInit prog
    let s' := (Memory.spec 0).clientState sInit prog
    iterationSafe partExpandStep partExpandStepSafe w stepD k ⟨j₀, hInit⟩ sInit ∧
    (Memory.spec w).ValidHistory sInit ((Memory.spec w).clientHistory sInit prog) ∧
    a'.idx = j₀ + k ∧ s'.frontier = s₀.frontier ∧
    (∀ x, s'.mem x ≠ s₀.mem x → InSHPool ic₀ nc₀ (2 * m) (4 * m) h₀ x) ∧
    a'.sh.itemBase = h₀.itemBase ∧ a'.sh.nodeBase = h₀.nodeBase ∧
    a'.sh.rankThreshold = partRankThreshold ∧
    hInit.itemCount ≤ a'.sh.itemCount ∧ a'.sh.itemCount ≤ hInit.itemCount + k ∧
    ∃ roots' created',
      SHInv w ic₀ nc₀ (2 * m) (4 * m) a'.sh roots' created' s' ∧
      (memoryCost prog sInit : ℚ) + totalPhi partRankThreshold roots' ≤
        totalPhi partRankThreshold rootsInit + 2450 * k ∧
      (forestItems roots').length =
        (forestItems rootsInit).length + (a'.sh.itemCount - hInit.itemCount) ∧
      ((forestItems roots').map SHItem.val).Nodup ∧
      (∀ it ∈ forestItems rootsInit, it ∈ forestItems roots') ∧
      (∀ p ∈ forestEntries roots',
        (∃ c₀, (p.1, c₀) ∈ forestEntries rootsInit ∧ c₀ ≤ p.2) ∨
        ∃ t : ℕ, j₀ ≤ t ∧ t < j₀ + k ∧
          ∃ eIdx : Fin m, s₀.mem (L.adjBase + 2 * t) < n ∧
            s₀.mem (L.adjBase + 2 * t + 1) = eIdx.val ∧
            p.1.val = eIdx.val ∧ p.1.origKey = L.es[eIdx].weight ∧ p.1.origKey ≤ p.2 ∧
            edgeState0 eIdx.val = 0 ∧
            s₀.mem (L.bufBase + n + s₀.mem (L.adjBase + 2 * t)) ≠ cid) ∧
      (∀ t : ℕ, j₀ ≤ t → t < j₀ + k →
        let nb := s₀.mem (L.adjBase + 2 * t)
        let eIdx := s₀.mem (L.adjBase + 2 * t + 1)
        edgeState0 eIdx = 0 → s₀.mem (L.bufBase + n + nb) ≠ cid →
        ∃ p ∈ forestEntries roots',
          p.1.val = eIdx ∧ ∃ hlt : eIdx < m,
            p.1.origKey = (L.es[eIdx]'hlt).weight ∧ p.1.origKey ≤ p.2) := by
  let stepD : PartAdjEnv := ⟨L.adjBase, L.edgeBase, L.bufBase, n, L.es.length, cid⟩
  let S : Set ℕ := {x | InSHPool ic₀ nc₀ (2 * L.es.length) (4 * L.es.length) h₀ x}
  let inv (t : ℕ) (wt : List SHTree × (ℕ → ℕ)) (st : PartExpandState) (s : Memory.State) :=
    ExpandIterInv L cid ic₀ nc₀ u h₀ hInit roots₀ rootsInit s₀ edgeState0 j₀ t st s wt.1 wt.2
  have hit := iterate_rat_witness_spec partExpandStep partExpandStepSafe w stepD 2450 k inv
    (fun _ wt => totalPhi partRankThreshold wt.1) S
    (fun t ht ⟨roots, created⟩ st s W => by
      obtain ⟨hs, hv, roots₁, created₁, W₁, hpot, hmod₁⟩ :=
        partExpandStep_spec L cid ic₀ nc₀ u h₀ hInit roots₀ rootsInit s₀ edgeState0 hfr₀ hib₀ hnb₀
          hcsr₀ hin₀ hedgeSt₀ hsimp hno_dup₀ ht hjk hj_ge hcap_j W
      exact ⟨hs, hv, (roots₁, created₁), W₁, hpot, hmod₁⟩)
    (rootsInit, createdInit) ⟨j₀, hInit⟩ sInit
    ⟨rfl, hfr, hmod, hib, hnb, hrtInit, le_rfl, le_rfl, hsh, hnd, by simp, fun _ hi => hi, hprev,
      fun p hp => .inl ⟨p.2, hp, le_rfl⟩, fun _ h1 h2 => by omega⟩
  obtain ⟨hsafe, hv, -, ⟨roots', created'⟩, I, hpot⟩ := hit
  exact ⟨hsafe, hv, I.hidx, I.hfr, I.hmod, I.hib, I.hnb, I.hrt, I.hic_ge, I.hic_le, roots',
    created', I.hsh, hpot, I.hlen, I.hnd, I.hkeep, I.hent, I.hcov⟩

/-- Specification of `partExpandVertex`: expands all active incident cross edges of `u` into the
Soft Heap at amortized cost `≤ 2 + 2450 * deg(u)`. -/
theorem partExpandVertex_spec {w n : ℕ} (L : PartLayout w n)
    (cid ic₀ nc₀ : ℕ) (u : Fin n) (h₀ : SHHandle) (roots₀ : List SHTree)
    (created₀ : ℕ → ℕ) (s₀ : Memory.State) (edgeState0 : ℕ → ℕ)
    (hfr₀ : s₀.frontier = L.bufBase + (14 * n + 14 * L.es.length))
    (hib₀ : h₀.itemBase = L.itemBase) (hnb₀ : h₀.nodeBase = L.nodeBase)
    (hrt₀ : h₀.rankThreshold = partRankThreshold)
    (hsh₀ : SHInv w ic₀ nc₀ (2 * L.es.length) (4 * L.es.length) h₀ roots₀ created₀ s₀)
    (hcsr₀ : HoldsUndirCSR L.offBase L.adjBase L.es s₀.mem)
    (hin₀ : HoldsIndexedEdges L.edgeBase L.es s₀.mem)
    (hedgeSt₀ : ∀ i < L.es.length, s₀.mem (L.bufBase + 14 * n + i) = edgeState0 i)
    (hsimp : ∀ e : Fin L.es.length, (L.es[e.val]'e.isLt).u ≠ (L.es[e.val]'e.isLt).v)
    (hnd₀ : ((forestItems roots₀).map SHItem.val).Nodup)
    (hno_dup₀ : ∀ p ∈ forestEntries roots₀,
      ∃ eIdx : Fin L.es.length, p.1.val = eIdx.val ∧
        ((L.es[eIdx.val]'eIdx.isLt).u = u ∨ (L.es[eIdx.val]'eIdx.isLt).v = u →
          ∃ nb : Fin n, (((L.es[eIdx.val]'eIdx.isLt).u = u ∧ (L.es[eIdx.val]'eIdx.isLt).v = nb) ∨
            ((L.es[eIdx.val]'eIdx.isLt).v = u ∧ (L.es[eIdx.val]'eIdx.isLt).u = nb)) ∧
            s₀.mem (L.bufBase + n + nb.val) = cid))
    (hcap : h₀.itemCount +
      (s₀.mem (L.offBase + u.val + 1) - s₀.mem (L.offBase + u.val)) ≤ 2 * L.es.length) :
    let d : PartExpandVertexArgs := ⟨L.toEnv, cid, u.val, h₀⟩
    let prog := partExpandVertex d
    let h' := (Memory.spec 0).clientResult s₀ prog
    let s' := (Memory.spec 0).clientState s₀ prog
    let deg := s₀.mem (L.offBase + u.val + 1) - s₀.mem (L.offBase + u.val)
    partExpandVertexSafe w d s₀ ∧
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ prog) ∧
    s'.frontier = s₀.frontier ∧
    Memory.WellFormed w s' ∧
    (∀ a, s'.mem a ≠ s₀.mem a →
      InSHPool ic₀ nc₀ (2 * L.es.length) (4 * L.es.length) h₀ a) ∧
    h'.itemBase = h₀.itemBase ∧ h'.nodeBase = h₀.nodeBase ∧
    h'.rankThreshold = partRankThreshold ∧
    h₀.itemCount ≤ h'.itemCount ∧ h'.itemCount ≤ h₀.itemCount + deg ∧
    ∃ roots' created',
      SHInv w ic₀ nc₀ (2 * L.es.length) (4 * L.es.length) h' roots' created' s' ∧
      (memoryCost prog s₀ : ℚ) + totalPhi partRankThreshold roots' ≤
        totalPhi partRankThreshold roots₀ + 2 + 2450 * deg ∧
      (forestItems roots').length =
        (forestItems roots₀).length + (h'.itemCount - h₀.itemCount) ∧
      ((forestItems roots').map SHItem.val).Nodup ∧
      (∀ it ∈ forestItems roots₀, it ∈ forestItems roots') ∧
      (∀ p ∈ forestEntries roots',
        (∃ c₀, (p.1, c₀) ∈ forestEntries roots₀ ∧ c₀ ≤ p.2) ∨
        ∃ eIdx : Fin L.es.length,
          p.1.val = eIdx.val ∧ p.1.origKey = L.es[eIdx].weight ∧ p.1.origKey ≤ p.2 ∧
          edgeState0 eIdx.val = 0 ∧
          ((L.es[eIdx].u = u ∧ s₀.mem (L.bufBase + n + L.es[eIdx].v.val) ≠ cid) ∨
           (L.es[eIdx].v = u ∧ s₀.mem (L.bufBase + n + L.es[eIdx].u.val) ≠ cid))) ∧
      (∀ eIdx : Fin L.es.length, edgeState0 eIdx.val = 0 →
        ((L.es[eIdx].u = u ∧ s₀.mem (L.bufBase + n + L.es[eIdx].v.val) ≠ cid) ∨
         (L.es[eIdx].v = u ∧ s₀.mem (L.bufBase + n + L.es[eIdx].u.val) ≠ cid)) →
        ∃ p ∈ forestEntries roots',
          p.1.val = eIdx.val ∧ p.1.origKey = L.es[eIdx].weight ∧ p.1.origKey ≤ p.2) := by
  let startJ := s₀.mem (L.offBase + u.val)
  let endJ := s₀.mem (L.offBase + u.val + 1)
  let deg := endJ - startJ
  have hle_j : startJ ≤ endJ := hcsr₀.off_mono u
  have hoff_lt : L.offBase + u.val + 1 < s₀.frontier := by
    have := L.hoff_adj; have := L.hadj_it; have := L.hit_nd; have := L.hnd_buf
    rw [hfr₀]; omega
  have hind := partExpandVertex_iter_spec L cid ic₀ nc₀ u h₀ roots₀ s₀ edgeState0 hfr₀ hib₀ hnb₀
    hcsr₀ hin₀ hedgeSt₀ hsimp hno_dup₀ deg startJ h₀ roots₀ created₀ s₀ (by omega) le_rfl
    rfl (fun _ hx => absurd rfl hx) rfl rfl hrt₀ hsh₀ hnd₀
    (fun p hp => .inl (List.mem_map.mpr ⟨p.1, mem_forestItems_iff.mpr ⟨p.2, hp⟩, rfl⟩)) hcap
  rcases hind with ⟨hsafe_it, hv_it, _, hfr_it, hmod_it, hib_it, hnb_it, hrt_it, hic1, hic2,
    roots', created', hsh', hpot_it, hlen_it, hnd_it, hkeep_it, hent_it, hcov_it⟩
  have hsafe : partExpandVertexSafe w ⟨L.toEnv, cid, u.val, h₀⟩ s₀ := by
    rw [partExpandVertexSafe_def]
    exact ⟨L.h16, hoff_lt, hle_j, hsafe_it⟩
  set itP := iterate partExpandStep ⟨L.adjBase, L.edgeBase, L.bufBase, n, L.es.length, cid⟩ deg
    ⟨startJ, h₀⟩
  have hft_it := FramedTriple.of_realization (S := Set.univ) hv_it hfr_it fun _ _ => trivial
  obtain ⟨hvh, hcost, -, hres_eq, hs'_eq⟩ := (framedTriple_iff_realization (w := w) (s := s₀)
    (p := partExpandVertex ⟨L.toEnv, cid, u.val, h₀⟩) (S := Set.univ) (c := 2 + memoryCost itP s₀)
    (Q := fun r t => r = ((Memory.spec 0).clientResult s₀ itP).sh ∧
      t = (Memory.spec 0).clientState s₀ itP)).mp
    (by rw [partExpandVertex_def]; dsimp only [PartLayout.toEnv]; framed_triple)
  dsimp only
  rw [hres_eq, hs'_eq]
  refine ⟨hsafe, hvh, hfr_it, hsh'.wf, hmod_it, hib_it, hnb_it, hrt_it, hic1, hic2, roots',
    created', hsh', ?_, hlen_it, hnd_it, hkeep_it, ?_, ?_⟩
  · dsimp only [deg, startJ, endJ] at hpot_it ⊢; cast_linarith
  · intro p hp
    rcases hent_it p hp with hc₀ | ⟨t, ht1, ht2, eIdx, hnb_lt, h1, h2, h3, h4, h5, h6⟩
    · exact .inl hc₀
    · refine .inr ⟨eIdx, h2, h3, h4, h5, ?_⟩
      obtain ⟨i, x, hx, hi, hends⟩ := hcsr₀.slot u (p := t) (by omega) (by omega)
      obtain rfl : i = eIdx := Fin.ext (hi.symm.trans h1)
      rw [hx] at h6
      rcases hends with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
      exacts [.inl ⟨hu, h6⟩, .inr ⟨hv, h6⟩]
  · intro eIdx he_st hinc
    obtain ⟨nb, hends, hnb_ne⟩ : ∃ nb : Fin n,
        ((L.es[eIdx].u = u ∧ L.es[eIdx].v = nb) ∨ (L.es[eIdx].v = u ∧ L.es[eIdx].u = nb)) ∧
        s₀.mem (L.bufBase + n + nb.val) ≠ cid := by
      rcases hinc with ⟨hu, h⟩ | ⟨hv, h⟩
      exacts [⟨_, .inl ⟨hu, rfl⟩, h⟩, ⟨_, .inr ⟨hv, rfl⟩, h⟩]
    obtain ⟨q, hq₁, hq₂, hqnb, hqe⟩ := hcsr₀.exists_slot u nb eIdx hends
    obtain ⟨p, hp, hp1, hlt, hp2, hp3⟩ := hcov_it q hq₁ (by omega) (by rw [hqe]; exact he_st)
      (by rw [hqnb]; exact hnb_ne)
    exact ⟨p, hp, hp1.trans hqe, hp2.trans (congrArg IndexedEdge.weight
      (getElem_congr_idx hqe)), hp3⟩


end Cslib.Algorithms.WordRAM.MinimumSpanningForest
