/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Basic
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Rooted
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Basic

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Path Decompositions and Linear Cut-Matching Width

A *path decomposition* of a graph `G` is a linear sequence of finite vertex bags
`bag : Fin (m + 1) → Finset V` covering all vertices and edges of `G` such that the indices whose
bags contain any given vertex form a contiguous interval. Every path decomposition yields a
`SimpleGraph.RootedTreeDecomposition` (and hence a `SimpleGraph.TreeDecomposition`) of the same
width, so its width upper-bounds `SimpleGraph.treewidth G`.

Given any finite graph `H` and linear vertex ordering `π : Fin n ≃ V`, a *cut matching* across
prefix cut `t` is a vertex-disjoint collection of edges crossing from `{π i | i < t}` to
`{π j | t ≤ j}`. Maintaining a maximal cut matching incrementally across all prefix cuts yields
a path decomposition of width at most twice the maximum crossing matching size encountered.

## Main definitions

* `Cslib.PathDecomposition`: finite-bag path decomposition indexed by `Fin (m + 1)`.
* `Cslib.PathDecomposition.width`: largest bag cardinality minus one.
* `Cslib.PathDecomposition.toRootedTreeDecomposition`: canonical rooted tree decomposition
  associated to a path decomposition.
* `Cslib.IsCutMatching`: crossing matching of a graph across a prefix of a vertex ordering.

## Main results

* `Cslib.PathDecomposition.treewidth_le_width`: every path decomposition upper-bounds
  `SimpleGraph.treewidth`.
* `Cslib.exists_pathDecomposition_and_cutMatching`: for every finite graph `H` and linear
  vertex ordering `π : Fin n ≃ V`, there exist a prefix cut `t ≤ n`, a crossing matching `M`, and
  a path decomposition of `H` of width at most `2 * M.card`.
* `Cslib.exists_cutMatching_treewidth_le`: corollary bounding `SimpleGraph.treewidth H`
  by `2 * M.card` for some prefix cut matching `M`.
-/

public section

namespace Cslib

open SimpleGraph

section PathDecomposition

universe uV

variable {V : Type uV} {G : SimpleGraph V}

/-- A finite-bag path decomposition of `G` indexed by `Fin (m + 1)`: a linear sequence of finite
bags covering every vertex and edge of `G` with the interval property. -/
@[ext]
structure PathDecomposition (G : SimpleGraph V) (m : ℕ) where
  /-- The bag of vertices at each position along the path. -/
  bag : Fin (m + 1) → Finset V
  /-- Every vertex lies in at least one bag. -/
  exists_mem_bag (v : V) : ∃ i, v ∈ bag i
  /-- Both endpoints of every edge lie in a common bag. -/
  exists_adj_mem_bag ⦃u v : V⦄ : G.Adj u v → ∃ i, u ∈ bag i ∧ v ∈ bag i
  /-- Vertices occur on contiguous intervals of bag indices. -/
  mem_bag_of_le {v : V} {a b c : Fin (m + 1)} :
    a ≤ b → b ≤ c → v ∈ bag a → v ∈ bag c → v ∈ bag b

namespace PathDecomposition

variable {m : ℕ} (P : PathDecomposition G m)

/-- The width of a path decomposition: the largest bag size minus one. -/
def width : ℕ :=
  (Finset.univ.sup fun i : Fin (m + 1) ↦ (P.bag i).card) - 1

/-- Width characterization via per-bag cardinality. -/
theorem width_le_iff {k : ℕ} : P.width ≤ k ↔ ∀ i : Fin (m + 1), (P.bag i).card ≤ k + 1 := by
  rw [width, Nat.sub_le_iff_le_add, Finset.sup_le_iff]
  simp only [Finset.mem_univ, true_implies]

/-- Every bag of a path decomposition has size at most `P.width + 1`. -/
theorem card_bag_le (i : Fin (m + 1)) : (P.bag i).card ≤ P.width + 1 :=
  P.width_le_iff.mp le_rfl i

/-- The canonical rooted tree decomposition underlying a path decomposition, with parent `i ↦ i - 1`
for `i ≠ 0`. -/
def toRootedTreeDecomposition : G.RootedTreeDecomposition m where
  parent i := ⟨i.val - 1, by omega⟩
  parent_zero := Fin.ext (by simp)
  parent_lt i hi := by
    change i.val - 1 < i.val
    have hpos : 0 < i.val := Nat.pos_of_ne_zero fun h ↦ hi (Fin.ext h)
    omega
  bag := P.bag
  exists_mem_bag := P.exists_mem_bag
  exists_adj_mem_bag := P.exists_adj_mem_bag
  top_unique v i j hi hti hj htj := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hj0 : j ≠ 0 := fun h ↦ by rw [h] at hlt; exact Nat.not_lt_zero _ hlt
      have hnot : v ∉ P.bag ⟨j.val - 1, by omega⟩ := htj.resolve_left hj0
      have hij : i ≤ (⟨j.val - 1, by omega⟩ : Fin (m + 1)) := by
        change i.val ≤ j.val - 1
        have : i.val < j.val := hlt
        omega
      have hjp : (⟨j.val - 1, by omega⟩ : Fin (m + 1)) ≤ j := by
        change j.val - 1 ≤ j.val; omega
      exact hnot (P.mem_bag_of_le hij hjp hi hj)
    · have hi0 : i ≠ 0 := fun h ↦ by rw [h] at hgt; exact Nat.not_lt_zero _ hgt
      have hnot : v ∉ P.bag ⟨i.val - 1, by omega⟩ := hti.resolve_left hi0
      have hji : j ≤ (⟨i.val - 1, by omega⟩ : Fin (m + 1)) := by
        change j.val ≤ i.val - 1
        have : j.val < i.val := hgt
        omega
      have hip : (⟨i.val - 1, by omega⟩ : Fin (m + 1)) ≤ i := by
        change i.val - 1 ≤ i.val; omega
      exact hnot (P.mem_bag_of_le hji hip hj hi)

/-- The `SimpleGraph.TreeDecomposition` associated to a path decomposition. -/
def toTreeDecomposition : G.TreeDecomposition (Fin (m + 1)) :=
  P.toRootedTreeDecomposition.toTreeDecomposition

/-- Converting a path decomposition to a tree decomposition preserves bags. -/
@[simp]
theorem toTreeDecomposition_bag : P.toTreeDecomposition.bag = P.bag := by
  simp [toTreeDecomposition, toRootedTreeDecomposition]

/-- Converting a path decomposition to a tree decomposition preserves width. -/
@[simp]
theorem width_toTreeDecomposition : P.toTreeDecomposition.width = P.width := by
  refine le_antisymm ?_ ?_
  · rw [TreeDecomposition.width_le_iff]
    intro i
    rw [toTreeDecomposition_bag]
    exact P.card_bag_le i
  · rw [P.width_le_iff]
    intro i
    have h := P.toTreeDecomposition.card_bag_le i
    rwa [toTreeDecomposition_bag] at h

/-- Every path decomposition of a finite graph upper-bounds its treewidth. -/
theorem treewidth_le_width [Finite V] : G.treewidth ≤ P.width := by
  rw [← P.width_toTreeDecomposition]
  exact SimpleGraph.treewidth_le_width P.toTreeDecomposition

/-- A single-bag path decomposition containing all vertices of a finite graph. -/
def singleBag [Fintype V] (G : SimpleGraph V) : PathDecomposition G 0 where
  bag _ := Finset.univ
  exists_mem_bag _ := ⟨0, Finset.mem_univ _⟩
  exists_adj_mem_bag _ _ _ := ⟨0, Finset.mem_univ _, Finset.mem_univ _⟩
  mem_bag_of_le _ _ _ _ := Finset.mem_univ _

/-- The single-bag path decomposition has width `card V - 1`. -/
theorem width_singleBag [Fintype V] (G : SimpleGraph V) :
    (singleBag G).width = Fintype.card V - 1 := by
  simp [width, singleBag]

end PathDecomposition

end PathDecomposition

section LinearMatchingWidth

universe uV

variable {V : Type uV}

/-- A finset of directed vertex pairs `M : Finset (V × V)` is a *cut matching* of `H` across
prefix `t` of linear ordering `π : Fin n ≃ V` if every `(u, v) ∈ M` is an edge of `H` with
`(π.symm u).val < t ≤ (π.symm v).val`, and endpoints are pairwise distinct. -/
def IsCutMatching {n : ℕ} (H : SimpleGraph V) (π : Fin n ≃ V) (t : ℕ)
    (M : Finset (V × V)) : Prop :=
  (∀ e ∈ M, H.Adj e.1 e.2 ∧ (π.symm e.1).val < t ∧ t ≤ (π.symm e.2).val) ∧
  (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.1 = e₂.1 → e₁ = e₂) ∧
  (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.2 = e₂.2 → e₁ = e₂)

private def IsMaximalCutMatching {n : ℕ} [DecidableEq V] (H : SimpleGraph V) (π : Fin n ≃ V)
    (t : ℕ) (M : Finset (V × V)) : Prop :=
  IsCutMatching H π t M ∧
    ∀ u v : V, H.Adj u v → (π.symm u).val < t → t ≤ (π.symm v).val →
      u ∈ M.image Prod.fst ∨ v ∈ M.image Prod.snd

private lemma isCutMatching_card_verts {n : ℕ} [DecidableEq V] {H : SimpleGraph V}
    {π : Fin n ≃ V} {t : ℕ} {M : Finset (V × V)} (hM : IsCutMatching H π t M) :
    (M.image Prod.fst ∪ M.image Prod.snd).card = 2 * M.card := by
  have hdisj : Disjoint (M.image Prod.fst) (M.image Prod.snd) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨e₂, he₂, h2⟩ := Finset.mem_image.mp hx₂
    have hlt := (hM.1 e₁ he₁).2.1
    have hge := (hM.1 e₂ he₂).2.2
    rw [h2] at hge
    omega
  have h1 : (M.image Prod.fst).card = M.card :=
    Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq ↦ hM.2.1 e₁ he₁ e₂ he₂ heq
  have h2 : (M.image Prod.snd).card = M.card :=
    Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq ↦ hM.2.2 e₁ he₁ e₂ he₂ heq
  rw [Finset.card_union_of_disjoint hdisj, h1, h2, two_mul]

private noncomputable def cutStepMid {n : ℕ} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (π : Fin n ≃ V) (t : Fin n) (M : Finset (V × V)) : Finset (V × V) := by
  classical
  let v := π t
  let M₁ := M.filter fun e ↦ e.2 ≠ v
  exact if hu : ∃ u : V, (u, v) ∈ M then
    if hw : ∃ w : V, t.val + 1 ≤ (π.symm w).val ∧ H.Adj hu.choose w ∧ w ∉ M₁.image Prod.snd then
      insert (hu.choose, hw.choose) M₁
    else M₁
  else M₁

private noncomputable def cutStepNext {n : ℕ} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (π : Fin n ≃ V) (t : Fin n) (M : Finset (V × V)) : Finset (V × V) := by
  classical
  let v := π t
  let M₂ := cutStepMid H π t M
  exact if hw : ∃ w : V, t.val + 1 ≤ (π.symm w).val ∧ H.Adj v w ∧ w ∉ M₂.image Prod.snd then
    insert (v, hw.choose) M₂
  else M₂

private lemma cutStepMid_isCutMatching {n : ℕ} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    {π : Fin n ≃ V} {t : Fin n} {M : Finset (V × V)} (hM : IsCutMatching H π t.val M) :
    IsCutMatching H π (t.val + 1) (cutStepMid H π t M) := by
  classical
  let v := π t
  let M₁ := M.filter fun e ↦ e.2 ≠ v
  have hM₁ : IsCutMatching H π (t.val + 1) M₁ := by
    refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ ↦ hM.2.1 e₁ (Finset.mem_of_mem_filter _ he₁) e₂
        (Finset.mem_of_mem_filter _ he₂),
      fun e₁ he₁ e₂ he₂ ↦ hM.2.2 e₁ (Finset.mem_of_mem_filter _ he₁) e₂
        (Finset.mem_of_mem_filter _ he₂)⟩
    obtain ⟨heM, hne⟩ := Finset.mem_filter.mp he
    obtain ⟨hadj, hlt, hge⟩ := hM.1 e heM
    have hne_val : (π.symm e.2).val ≠ t.val := fun h ↦
      hne (by have : π.symm e.2 = t := Fin.ext h; exact π.symm_apply_eq.mp this)
    exact ⟨hadj, Nat.lt_succ_of_lt hlt, by omega⟩
  unfold cutStepMid
  dsimp only
  split_ifs with hu hw
  · have hu_in : (hu.choose, v) ∈ M := hu.choose_spec
    have hu_not_M₁ : hu.choose ∉ M₁.image Prod.fst := by
      intro hmem
      obtain ⟨e, heM₁, he1⟩ := Finset.mem_image.mp hmem
      obtain ⟨heM, hne⟩ := Finset.mem_filter.mp heM₁
      have heq : e = (hu.choose, v) := hM.2.1 e heM (hu.choose, v) hu_in he1
      exact hne (congrArg Prod.snd heq)
    obtain ⟨hw_ge, hw_adj, hw_not⟩ := hw.choose_spec
    have hu_lt : (π.symm hu.choose).val < t.val + 1 :=
      Nat.lt_succ_of_lt (hM.1 (hu.choose, v) hu_in).2.1
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | he₁
      · exact ⟨hw_adj, hu_lt, hw_ge⟩
      · exact hM₁.1 e he₁
    · intro e₁ he₁ e₂ he₂ heq
      rcases Finset.mem_insert.mp he₁ with rfl | h1 <;>
        rcases Finset.mem_insert.mp he₂ with rfl | h2
      · rfl
      · exact (hu_not_M₁ (Finset.mem_image.mpr ⟨e₂, h2, heq.symm⟩)).elim
      · exact (hu_not_M₁ (Finset.mem_image.mpr ⟨e₁, h1, heq⟩)).elim
      · exact hM₁.2.1 e₁ h1 e₂ h2 heq
    · intro e₁ he₁ e₂ he₂ heq
      rcases Finset.mem_insert.mp he₁ with rfl | h1 <;>
        rcases Finset.mem_insert.mp he₂ with rfl | h2
      · rfl
      · exact (hw_not (Finset.mem_image.mpr ⟨e₂, h2, heq.symm⟩)).elim
      · exact (hw_not (Finset.mem_image.mpr ⟨e₁, h1, heq⟩)).elim
      · exact hM₁.2.2 e₁ h1 e₂ h2 heq
  · exact hM₁
  · exact hM₁

private lemma cutStepMid_left_subset {n : ℕ} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    {π : Fin n ≃ V} {t : Fin n} {M : Finset (V × V)} :
    (cutStepMid H π t M).image Prod.fst ⊆ M.image Prod.fst := by
  classical
  intro x hx
  unfold cutStepMid at hx
  dsimp only at hx
  split_ifs at hx with hu hw
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    rcases Finset.mem_insert.mp he with rfl | h1
    · exact Finset.mem_image.mpr ⟨(hu.choose, π t), hu.choose_spec, rfl⟩
    · exact Finset.mem_image.mpr ⟨e, Finset.mem_of_mem_filter _ h1, rfl⟩
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨e, Finset.mem_of_mem_filter _ he, rfl⟩
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨e, Finset.mem_of_mem_filter _ he, rfl⟩

private lemma cutStepMid_right_mono {n : ℕ} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    {π : Fin n ≃ V} {t : Fin n} {M : Finset (V × V)} {y : V} (hy : y ≠ π t)
    (hmem : y ∈ M.image Prod.snd) : y ∈ (cutStepMid H π t M).image Prod.snd := by
  classical
  obtain ⟨e, heM, rfl⟩ := Finset.mem_image.mp hmem
  have heM₁ : e ∈ M.filter fun e' ↦ e'.2 ≠ π t := Finset.mem_filter.mpr ⟨heM, hy⟩
  unfold cutStepMid
  dsimp only
  split_ifs
  · exact Finset.mem_image.mpr ⟨e, Finset.mem_insert_of_mem heM₁, rfl⟩
  · exact Finset.mem_image.mpr ⟨e, heM₁, rfl⟩
  · exact Finset.mem_image.mpr ⟨e, heM₁, rfl⟩

private lemma cutStepNext_isMaximalCutMatching {n : ℕ} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {π : Fin n ≃ V} {t : Fin n} {M : Finset (V × V)}
    (hM : IsMaximalCutMatching H π t.val M) :
    IsMaximalCutMatching H π (t.val + 1) (cutStepNext H π t M) := by
  classical
  have hM₂ := cutStepMid_isCutMatching hM.1
  let v := π t
  let M₂ := cutStepMid H π t M
  have hv_not_M₂ : v ∉ M₂.image Prod.fst := by
    intro hmem
    have hvM : v ∈ M.image Prod.fst := cutStepMid_left_subset hmem
    obtain ⟨e, heM, he1⟩ := Finset.mem_image.mp hvM
    have hlt := (hM.1.1 e heM).2.1
    rw [he1, Equiv.symm_apply_apply] at hlt
    omega
  have hcut : IsCutMatching H π (t.val + 1) (cutStepNext H π t M) := by
    unfold cutStepNext
    dsimp only
    split_ifs with hw
    · obtain ⟨hw_ge, hw_adj, hw_not⟩ := hw.choose_spec
      refine ⟨?_, ?_, ?_⟩
      · intro e he
        rcases Finset.mem_insert.mp he with rfl | he₂
        · exact ⟨hw_adj, by simp, hw_ge⟩
        · exact hM₂.1 e he₂
      · intro e₁ he₁ e₂ he₂ heq
        rcases Finset.mem_insert.mp he₁ with rfl | h1 <;>
          rcases Finset.mem_insert.mp he₂ with rfl | h2
        · rfl
        · exact (hv_not_M₂ (Finset.mem_image.mpr ⟨e₂, h2, heq.symm⟩)).elim
        · exact (hv_not_M₂ (Finset.mem_image.mpr ⟨e₁, h1, heq⟩)).elim
        · exact hM₂.2.1 e₁ h1 e₂ h2 heq
      · intro e₁ he₁ e₂ he₂ heq
        rcases Finset.mem_insert.mp he₁ with rfl | h1 <;>
          rcases Finset.mem_insert.mp he₂ with rfl | h2
        · rfl
        · exact (hw_not (Finset.mem_image.mpr ⟨e₂, h2, heq.symm⟩)).elim
        · exact (hw_not (Finset.mem_image.mpr ⟨e₁, h1, heq⟩)).elim
        · exact hM₂.2.2 e₁ h1 e₂ h2 heq
    · exact hM₂
  have hsub_M₂ : M₂ ⊆ cutStepNext H π t M := by
    unfold cutStepNext; dsimp only
    split_ifs
    · exact Finset.subset_insert _ _
    · exact Finset.Subset.rfl
  refine ⟨hcut, fun x y hxy hx_lt hy_ge ↦ ?_⟩
  by_cases hxv : x = v
  · subst hxv
    by_cases hy2 : y ∈ M₂.image Prod.snd
    · right; exact Finset.image_subset_image hsub_M₂ hy2
    · left
      have hw : ∃ w : V, t.val + 1 ≤ (π.symm w).val ∧ H.Adj v w ∧ w ∉ M₂.image Prod.snd :=
        ⟨y, hy_ge, hxy, hy2⟩
      unfold cutStepNext
      dsimp only
      simp only [v, M₂] at hw ⊢
      simp only [hw, ↓reduceDIte]
      exact Finset.mem_image.mpr ⟨(π t, hw.choose), Finset.mem_insert_self _ _, rfl⟩
  · have hx_lt' : (π.symm x).val < t.val := by
      have hne : (π.symm x).val ≠ t.val := fun h ↦
        hxv (π.symm.injective (Fin.ext (by simpa [v] using h)))
      omega
    have hy_ne : y ≠ v := fun h ↦ by
      rw [h, Equiv.symm_apply_apply] at hy_ge; omega
    rcases hM.2 x y hxy hx_lt' (by omega) with hxM | hyM
    · obtain ⟨e, heM, he1⟩ := Finset.mem_image.mp hxM
      by_cases he2 : e.2 = v
      · let M₁ := M.filter fun e' ↦ e'.2 ≠ v
        have hxvM : (x, v) ∈ M := by
          have : e = (x, v) := Prod.ext he1 he2
          rwa [← this]
        have hu : ∃ u : V, (u, v) ∈ M := ⟨x, hxvM⟩
        have hux : hu.choose = x :=
          congrArg Prod.fst (hM.1.2.2 (hu.choose, v) hu.choose_spec (x, v) hxvM rfl)
        by_cases hy1 : y ∈ M₁.image Prod.snd
        · right
          have hy2 : y ∈ M₂.image Prod.snd := by
            obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hy1
            have : M₁ ⊆ M₂ := by
              dsimp only [M₂, M₁, v, cutStepMid]
              split_ifs <;> first | exact Finset.subset_insert _ _ | exact Finset.Subset.rfl
            exact Finset.mem_image.mpr ⟨e', this he', rfl⟩
          exact Finset.image_subset_image hsub_M₂ hy2
        · left
          have hw : ∃ w : V, t.val + 1 ≤ (π.symm w).val ∧ H.Adj hu.choose w ∧
              w ∉ M₁.image Prod.snd := ⟨y, hy_ge, hux.symm ▸ hxy, hy1⟩
          have hx2 : x ∈ M₂.image Prod.fst := by
            dsimp only [M₂, cutStepMid]
            simp only [v, M₁] at hu hw ⊢
            simp only [hu, hw, ↓reduceDIte]
            exact Finset.mem_image.mpr ⟨(hu.choose, hw.choose), Finset.mem_insert_self _ _, hux⟩
          exact Finset.image_subset_image hsub_M₂ hx2
      · left
        have heM₁ : e ∈ M.filter fun e' ↦ e'.2 ≠ v := Finset.mem_filter.mpr ⟨heM, he2⟩
        have heM₂ : e ∈ M₂ := by
          dsimp only [M₂, cutStepMid]
          split_ifs
          · exact Finset.mem_insert_of_mem heM₁
          · exact heM₁
          · exact heM₁
        exact Finset.mem_image.mpr ⟨e, hsub_M₂ heM₂, he1⟩
    · right
      exact Finset.image_subset_image hsub_M₂ (cutStepMid_right_mono hy_ne hyM)

private lemma cutStepNext_left_subset {n : ℕ} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    {π : Fin n ≃ V} {t : Fin n} {M : Finset (V × V)} {x : V} (hx : x ≠ π t)
    (hmem : x ∈ (cutStepNext H π t M).image Prod.fst) :
    x ∈ (cutStepMid H π t M).image Prod.fst := by
  classical
  unfold cutStepNext at hmem
  dsimp only at hmem
  split_ifs at hmem
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hmem
    rcases Finset.mem_insert.mp he with rfl | h2
    · exact (hx rfl).elim
    · exact Finset.mem_image.mpr ⟨e, h2, rfl⟩
  · exact hmem

private lemma cutStepNext_right_mono {n : ℕ} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    {π : Fin n ≃ V} {t : Fin n} {M : Finset (V × V)} :
    (cutStepMid H π t M).image Prod.snd ⊆ (cutStepNext H π t M).image Prod.snd := by
  classical
  apply Finset.image_subset_image
  unfold cutStepNext; dsimp only
  split_ifs
  · exact Finset.subset_insert _ _
  · exact Finset.Subset.rfl

private noncomputable def cutSeq {n : ℕ} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (π : Fin n ≃ V) : ℕ → Finset (V × V)
  | 0 => ∅
  | t + 1 =>
    if h : t < n then cutStepNext H π ⟨t, h⟩ (cutSeq H π t) else ∅

private lemma cutSeq_succ {n : ℕ} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (π : Fin n ≃ V) {t : ℕ} (ht : t < n) :
    cutSeq H π (t + 1) = cutStepNext H π ⟨t, ht⟩ (cutSeq H π t) := by
  simp only [cutSeq, ht, ↓reduceDIte]

private lemma cutSeq_isMaximal {n : ℕ} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (π : Fin n ≃ V) : ∀ t : ℕ, t ≤ n → IsMaximalCutMatching H π t (cutSeq H π t)
  | 0, _ => ⟨⟨fun _ h ↦ (Finset.notMem_empty _ h).elim,
      fun _ h ↦ (Finset.notMem_empty _ h).elim,
      fun _ h ↦ (Finset.notMem_empty _ h).elim⟩,
      fun _ _ _ hlt _ ↦ by omega⟩
  | t + 1, hle => by
    have ht : t < n := Nat.lt_of_succ_le hle
    rw [cutSeq_succ H π ht]
    exact cutStepNext_isMaximalCutMatching (cutSeq_isMaximal H π t (Nat.le_of_lt ht))

/-- For every finite graph `H` and linear vertex ordering `π : Fin n ≃ V`, there exist a prefix
cut `t ≤ n`, a crossing matching `M` across `(P_t, Q_t)`, and a finite-bag path decomposition of
`H` of width at most `2 * M.card`. -/
theorem exists_pathDecomposition_and_cutMatching [Finite V] {n : ℕ} (H : SimpleGraph V)
    (π : Fin n ≃ V) :
    ∃ (t : ℕ) (_ : t ≤ n) (M : Finset (V × V)),
      IsCutMatching H π t M ∧
      ∃ (m : ℕ) (P : PathDecomposition H m), P.width ≤ 2 * M.card := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  by_cases hn : n = 0
  · subst hn
    refine ⟨0, le_rfl, ∅, ⟨fun _ h ↦ (Finset.notMem_empty _ h).elim,
      fun _ h ↦ (Finset.notMem_empty _ h).elim,
      fun _ h ↦ (Finset.notMem_empty _ h).elim⟩, 0, PathDecomposition.singleBag H, ?_⟩
    rw [PathDecomposition.width_singleBag, Fintype.card_congr π.symm, Fintype.card_fin]
    simp
  · have hn_pos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    let k : ℕ := 2 * n - 1
    have hk1 : k + 1 = 2 * n := by omega
    let halfM : Fin (k + 1) → Finset (V × V) := fun idx ↦
      let t : Fin n := ⟨idx.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
      if idx.val % 2 = 0 then cutSeq H π t.val
      else cutStepMid H π t (cutSeq H π t.val)
    let halfCut : Fin (k + 1) → ℕ := fun idx ↦
      if idx.val % 2 = 0 then idx.val / 2 else idx.val / 2 + 1
    have hhalf_cut_le : ∀ idx : Fin (k + 1), halfCut idx ≤ n := fun idx ↦ by
      dsimp only [halfCut]; split_ifs <;> omega
    have hhalf_isCut : ∀ idx : Fin (k + 1), IsCutMatching H π (halfCut idx) (halfM idx) := by
      intro idx
      dsimp only [halfM, halfCut]
      split_ifs with hpar
      · exact (cutSeq_isMaximal H π (idx.val / 2) (by omega)).1
      · exact cutStepMid_isCutMatching (cutSeq_isMaximal H π (idx.val / 2) (by omega)).1
    have hne_idx : (Finset.univ : Finset (Fin (k + 1))).Nonempty :=
      ⟨0, Finset.mem_univ _⟩
    obtain ⟨idx_max, _, hidx_max⟩ :=
      Finset.univ.exists_max_image (fun idx : Fin (k + 1) ↦ (halfM idx).card) hne_idx
    set m := (halfM idx_max).card
    let bagFn : Fin (k + 1) → Finset V := fun idx ↦
      insert (π ⟨idx.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩)
        ((halfM idx).image Prod.fst ∪ (halfM idx).image Prod.snd)
    have hright_step : ∀ (a : Fin (k + 1)) (ha : a.val + 1 < k + 1) (z : V),
        halfCut ⟨a.val + 1, ha⟩ ≤ (π.symm z).val →
        z ∈ (halfM a).image Prod.snd → z ∈ (halfM ⟨a.val + 1, ha⟩).image Prod.snd := by
      intro a ha z hz_ge hmem
      by_cases hpar : a.val % 2 = 0
      · have hpar1 : (a.val + 1) % 2 ≠ 0 := by omega
        have hdiv : (a.val + 1) / 2 = a.val / 2 := by omega
        have hne : z ≠ π ⟨a.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩ := by
          intro heq
          dsimp only [halfCut] at hz_ge
          simp only [hpar1, ↓reduceIte, hdiv] at hz_ge
          rw [heq, Equiv.symm_apply_apply] at hz_ge
          dsimp only at hz_ge
          omega
        dsimp only [halfM] at hmem ⊢
        simp only [hpar, ↓reduceIte] at hmem
        simp only [hpar1, ↓reduceIte, hdiv]
        exact cutStepMid_right_mono hne hmem
      · have hpar1 : (a.val + 1) % 2 = 0 := by omega
        have hdiv : (a.val + 1) / 2 = a.val / 2 + 1 := by omega
        dsimp only [halfM] at hmem ⊢
        simp only [hpar, ↓reduceIte] at hmem
        simp only [hpar1, ↓reduceIte, hdiv]
        have hlt_n : a.val / 2 < n := Nat.div_lt_of_lt_mul (by omega)
        rw [cutSeq_succ H π hlt_n]
        exact cutStepNext_right_mono hmem
    have hleft_step : ∀ (a : Fin (k + 1)) (ha : a.val + 1 < k + 1) (z : V),
        (π.symm z).val < a.val / 2 →
        z ∈ (halfM ⟨a.val + 1, ha⟩).image Prod.fst → z ∈ (halfM a).image Prod.fst := by
      intro a ha z hz_lt hmem
      by_cases hpar : a.val % 2 = 0
      · have hpar1 : (a.val + 1) % 2 ≠ 0 := by omega
        have hdiv : (a.val + 1) / 2 = a.val / 2 := by omega
        dsimp only [halfM] at hmem ⊢
        simp only [hpar, ↓reduceIte]
        simp only [hpar1, ↓reduceIte, hdiv] at hmem
        exact cutStepMid_left_subset hmem
      · have hpar1 : (a.val + 1) % 2 = 0 := by omega
        have hdiv : (a.val + 1) / 2 = a.val / 2 + 1 := by omega
        have hne : z ≠ π ⟨a.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩ := by
          intro heq
          rw [heq, Equiv.symm_apply_apply] at hz_lt
          dsimp only at hz_lt
          omega
        dsimp only [halfM] at hmem ⊢
        simp only [hpar, ↓reduceIte]
        simp only [hpar1, ↓reduceIte, hdiv] at hmem
        have hlt_n : a.val / 2 < n := Nat.div_lt_of_lt_mul (by omega)
        rw [cutSeq_succ H π hlt_n] at hmem
        exact cutStepNext_left_subset hne hmem
    have hright_mono : ∀ (a b : Fin (k + 1)), a ≤ b → ∀ z : V,
        halfCut b ≤ (π.symm z).val →
        z ∈ (halfM a).image Prod.snd → z ∈ (halfM b).image Prod.snd := by
      intro a b hab z hz hmem
      have haux : ∀ (d : ℕ) (a₀ b₀ : Fin (k + 1)), b₀.val = a₀.val + d →
          halfCut b₀ ≤ (π.symm z).val →
          z ∈ (halfM a₀).image Prod.snd → z ∈ (halfM b₀).image Prod.snd := by
        intro d
        induction d with
        | zero =>
          intro a₀ b₀ heq _ hm
          have : a₀ = b₀ := Fin.ext (by omega)
          rwa [← this]
        | succ d ih =>
          intro a₀ b₀ heq hzb hm
          have ha1 : a₀.val + 1 < k + 1 := by omega
          have hcut_mono : halfCut ⟨a₀.val + 1, ha1⟩ ≤ halfCut b₀ := by
            dsimp only [halfCut]; split_ifs <;> omega
          have h1 := hright_step a₀ ha1 z (le_trans hcut_mono hzb) hm
          exact ih ⟨a₀.val + 1, ha1⟩ b₀ (by dsimp only; omega) hzb h1
      exact haux (b.val - a.val) a b (by have : a.val ≤ b.val := hab; omega) hz hmem
    have hleft_mono : ∀ (a b : Fin (k + 1)), a ≤ b → ∀ z : V,
        (π.symm z).val < a.val / 2 →
        z ∈ (halfM b).image Prod.fst → z ∈ (halfM a).image Prod.fst := by
      intro a b hab z hz hmem
      have haux : ∀ (d : ℕ) (a₀ b₀ : Fin (k + 1)), b₀.val = a₀.val + d →
          (π.symm z).val < a₀.val / 2 →
          z ∈ (halfM b₀).image Prod.fst → z ∈ (halfM a₀).image Prod.fst := by
        intro d
        induction d with
        | zero =>
          intro a₀ b₀ heq _ hm
          have : a₀ = b₀ := Fin.ext (by omega)
          rwa [this]
        | succ d ih =>
          intro a₀ b₀ heq hza hm
          have ha1 : a₀.val + 1 < k + 1 := by omega
          have h1 := ih ⟨a₀.val + 1, ha1⟩ b₀ (by dsimp only; omega) (by dsimp only; omega) hm
          exact hleft_step a₀ ha1 z hza h1
      exact haux (b.val - a.val) a b (by have : a.val ≤ b.val := hab; omega) hz hmem
    let P : PathDecomposition H k :=
      { bag := bagFn
        exists_mem_bag := fun v ↦ by
          let j := π.symm v
          refine ⟨⟨2 * j.val, by omega⟩, Finset.mem_insert.mpr (Or.inl ?_)⟩
          have hfin : (⟨(2 * j.val) / 2, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin n) = j :=
            Fin.ext (by change (2 * j.val) / 2 = j.val; omega)
          rw [hfin, Equiv.apply_symm_apply]
        exists_adj_mem_bag := fun u v huv ↦ by
          have hcover_ord : ∀ (i j : Fin n), i < j → H.Adj (π i) (π j) →
              ∃ idx : Fin (k + 1), π i ∈ bagFn idx ∧ π j ∈ bagFn idx := by
            intro i j hij hadj
            by_cases hji : π j ∈ (cutSeq H π i.val).image Prod.snd
            · refine ⟨⟨2 * i.val, by omega⟩, Finset.mem_insert.mpr (Or.inl ?_),
                Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inr ?_)))⟩
              · exact congrArg π (Fin.ext (by change i.val = (2 * i.val) / 2; omega))
              · dsimp only [halfM]
                have hp : (2 * i.val) % 2 = 0 := by omega
                have hd : (2 * i.val) / 2 = i.val := by omega
                simp only [hp, ↓reduceIte, hd]
                exact hji
            · by_cases hjj : π j ∈ (cutSeq H π j.val).image Prod.snd
              · let S := Finset.univ.filter fun s : Fin (n + 1) ↦
                  π j ∈ (cutSeq H π s.val).image Prod.snd
                have hjS : (⟨j.val, by omega⟩ : Fin (n + 1)) ∈ S :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjj⟩
                obtain ⟨s, hsS, hsmin⟩ := S.exists_min_image Fin.val ⟨_, hjS⟩
                have hs_mem : π j ∈ (cutSeq H π s.val).image Prod.snd :=
                  (Finset.mem_filter.mp hsS).2
                have hs_le_j : s.val ≤ j.val := hsmin ⟨j.val, by omega⟩ hjS
                have hs_gt_i : i.val < s.val := by
                  by_contra hle
                  push Not at hle
                  have h2s_le : (⟨2 * s.val, by omega⟩ : Fin (k + 1)) ≤
                      ⟨2 * i.val, by omega⟩ := by
                    change 2 * s.val ≤ 2 * i.val; omega
                  have hcut_i : halfCut ⟨2 * i.val, by omega⟩ ≤ (π.symm (π j)).val := by
                    dsimp only [halfCut]
                    have hp : (2 * i.val) % 2 = 0 := by omega
                    simp only [hp, ↓reduceIte, Equiv.symm_apply_apply]
                    have : i.val < j.val := hij
                    omega
                  have h2s_mem : π j ∈ (halfM ⟨2 * s.val, by omega⟩).image Prod.snd := by
                    dsimp only [halfM]
                    have hp : (2 * s.val) % 2 = 0 := by omega
                    have hd : (2 * s.val) / 2 = s.val := by omega
                    simp only [hp, ↓reduceIte, hd]
                    exact hs_mem
                  have h2i_mem := hright_mono ⟨2 * s.val, by omega⟩ ⟨2 * i.val, by omega⟩
                    h2s_le (π j) hcut_i h2s_mem
                  dsimp only [halfM] at h2i_mem
                  have hp : (2 * i.val) % 2 = 0 := by omega
                  have hd : (2 * i.val) / 2 = i.val := by omega
                  simp only [hp, ↓reduceIte, hd] at h2i_mem
                  exact hji h2i_mem
                let t : Fin n := ⟨s.val - 1, by omega⟩
                have hts : t.val + 1 = s.val := by dsimp only [t]; omega
                have ht_not : π j ∉ (cutSeq H π t.val).image Prod.snd := by
                  intro hmem
                  have htS : (⟨t.val, by omega⟩ : Fin (n + 1)) ∈ S :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
                  have := hsmin ⟨t.val, by omega⟩ htS
                  dsimp only [t] at this
                  omega
                have hcs_eq : cutSeq H π s.val = cutStepNext H π t (cutSeq H π t.val) := by
                  rw [← hts]
                  exact cutSeq_succ H π t.isLt
                by_cases hti : t = i
                · have hpi : π i = π t := congrArg π hti.symm
                  by_cases hjmid : π j ∈ (cutStepMid H π t (cutSeq H π t.val)).image Prod.snd
                  · refine ⟨⟨2 * t.val + 1, by omega⟩, Finset.mem_insert.mpr (Or.inl ?_),
                      Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inr ?_)))⟩
                    · rw [hpi]
                      exact congrArg π (Fin.ext (by change t.val = (2 * t.val + 1) / 2; omega))
                    · dsimp only [halfM]
                      have hp : (2 * t.val + 1) % 2 ≠ 0 := by omega
                      have hd : (2 * t.val + 1) / 2 = t.val := by omega
                      simp only [hp, ↓reduceIte, hd]
                      exact hjmid
                  · have hw : ∃ w : V, t.val + 1 ≤ (π.symm w).val ∧ H.Adj (π t) w ∧
                        w ∉ (cutStepMid H π t (cutSeq H π t.val)).image Prod.snd :=
                      ⟨π j, by rw [Equiv.symm_apply_apply]; omega, hti.symm ▸ hadj, hjmid⟩
                    have hti_in : π t ∈ (cutSeq H π s.val).image Prod.fst := by
                      rw [hcs_eq]
                      unfold cutStepNext; dsimp only
                      simp only [hw, ↓reduceDIte]
                      exact Finset.mem_image.mpr ⟨(π t, hw.choose), Finset.mem_insert_self _ _, rfl⟩
                    refine ⟨⟨2 * s.val, by omega⟩,
                      Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inl ?_))),
                      Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inr ?_)))⟩
                    · rw [hpi]
                      dsimp only [halfM]
                      have hp : (2 * s.val) % 2 = 0 := by omega
                      have hd : (2 * s.val) / 2 = s.val := by omega
                      simp only [hp, ↓reduceIte, hd]
                      exact hti_in
                    · dsimp only [halfM]
                      have hp : (2 * s.val) % 2 = 0 := by omega
                      have hd : (2 * s.val) / 2 = s.val := by omega
                      simp only [hp, ↓reduceIte, hd]
                      exact hs_mem
                · have hit : i.val < t.val := by
                    have hne : t.val ≠ i.val := fun h ↦ hti (Fin.ext h)
                    omega
                  have hmax_t := cutSeq_isMaximal H π t.val (le_of_lt t.isLt)
                  have hi_in_t : π i ∈ (cutSeq H π t.val).image Prod.fst :=
                    (hmax_t.2 (π i) (π j) hadj (by simpa using hit)
                      (by rw [Equiv.symm_apply_apply]; omega)).resolve_right ht_not
                  obtain ⟨e, he_t, he1⟩ := Finset.mem_image.mp hi_in_t
                  have hi_in_mid : π i ∈ (cutStepMid H π t (cutSeq H π t.val)).image Prod.fst := by
                    by_cases he2 : e.2 = π t
                    · have hpair : (π i, π t) ∈ cutSeq H π t.val := by
                        have : e = (π i, π t) := Prod.ext he1 he2
                        rwa [← this]
                      have hu : ∃ u : V, (u, π t) ∈ cutSeq H π t.val := ⟨π i, hpair⟩
                      have hux : hu.choose = π i := congrArg Prod.fst
                        (hmax_t.1.2.2 (hu.choose, π t) hu.choose_spec (π i, π t) hpair rfl)
                      have hj_not_M₁ :
                          π j ∉ ((cutSeq H π t.val).filter fun e' ↦ e'.2 ≠ π t).image Prod.snd :=
                        fun hm ↦ ht_not (Finset.image_subset_image (Finset.filter_subset _ _) hm)
                      have hw : ∃ w : V, t.val + 1 ≤ (π.symm w).val ∧ H.Adj hu.choose w ∧
                          w ∉ ((cutSeq H π t.val).filter fun e' ↦ e'.2 ≠ π t).image Prod.snd :=
                        ⟨π j, by rw [Equiv.symm_apply_apply]; omega, hux.symm ▸ hadj, hj_not_M₁⟩
                      unfold cutStepMid; dsimp only
                      simp only [hu, hw, ↓reduceDIte]
                      exact Finset.mem_image.mpr
                        ⟨(hu.choose, hw.choose), Finset.mem_insert_self _ _, hux⟩
                    · have heM₁ : e ∈ (cutSeq H π t.val).filter fun e' ↦ e'.2 ≠ π t :=
                        Finset.mem_filter.mpr ⟨he_t, he2⟩
                      unfold cutStepMid; dsimp only
                      split_ifs
                      · exact Finset.mem_image.mpr ⟨e, Finset.mem_insert_of_mem heM₁, he1⟩
                      · exact Finset.mem_image.mpr ⟨e, heM₁, he1⟩
                      · exact Finset.mem_image.mpr ⟨e, heM₁, he1⟩
                  have hi_in_s : π i ∈ (cutSeq H π s.val).image Prod.fst := by
                    rw [hcs_eq]
                    have hsub : cutStepMid H π t (cutSeq H π t.val) ⊆
                        cutStepNext H π t (cutSeq H π t.val) := by
                      unfold cutStepNext; dsimp only
                      split_ifs
                      · exact Finset.subset_insert _ _
                      · exact Finset.Subset.rfl
                    exact Finset.image_subset_image hsub hi_in_mid
                  refine ⟨⟨2 * s.val, by omega⟩,
                    Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inl ?_))),
                    Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inr ?_)))⟩
                  · dsimp only [halfM]
                    have hp : (2 * s.val) % 2 = 0 := by omega
                    have hd : (2 * s.val) / 2 = s.val := by omega
                    simp only [hp, ↓reduceIte, hd]
                    exact hi_in_s
                  · dsimp only [halfM]
                    have hp : (2 * s.val) % 2 = 0 := by omega
                    have hd : (2 * s.val) / 2 = s.val := by omega
                    simp only [hp, ↓reduceIte, hd]
                    exact hs_mem
              · have hmax_j := cutSeq_isMaximal H π j.val (le_of_lt j.isLt)
                have hi_in_j : π i ∈ (cutSeq H π j.val).image Prod.fst :=
                  (hmax_j.2 (π i) (π j) hadj (by simpa using hij) (by simp)).resolve_right hjj
                refine ⟨⟨2 * j.val, by omega⟩,
                  Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inl ?_))),
                  Finset.mem_insert.mpr (Or.inl ?_)⟩
                · dsimp only [halfM]
                  have hp : (2 * j.val) % 2 = 0 := by omega
                  have hd : (2 * j.val) / 2 = j.val := by omega
                  simp only [hp, ↓reduceIte, hd]
                  exact hi_in_j
                · exact congrArg π (Fin.ext (by change j.val = (2 * j.val) / 2; omega))
          have hne_uv : π.symm u ≠ π.symm v := fun h ↦ H.ne_of_adj huv (π.symm.injective h)
          rcases lt_or_gt_of_ne hne_uv with hlt | hgt
          · obtain ⟨idx, hu_in, hv_in⟩ :=
              hcover_ord (π.symm u) (π.symm v) hlt (by simpa using huv)
            exact ⟨idx, by simpa using hu_in, by simpa using hv_in⟩
          · obtain ⟨idx, hv_in, hu_in⟩ :=
              hcover_ord (π.symm v) (π.symm u) hgt (by simpa using huv.symm)
            exact ⟨idx, by simpa using hu_in, by simpa using hv_in⟩
        mem_bag_of_le := fun {z a b c} hab hbc hza hzc ↦ by
          set j := π.symm z
          by_cases hbj : b.val / 2 = j.val
          · refine Finset.mem_insert.mpr (Or.inl ?_)
            have hfin : (⟨b.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin n) = j := Fin.ext hbj
            rw [hfin, Equiv.apply_symm_apply]
          · by_cases hlt : b.val / 2 < j.val
            · have ha_lt : a.val / 2 < j.val := by have : a.val ≤ b.val := hab; omega
              have hza_snd : z ∈ (halfM a).image Prod.snd := by
                rcases Finset.mem_insert.mp hza with h1 | h2
                · exfalso
                  have := congrArg π.symm h1
                  rw [Equiv.symm_apply_apply] at this
                  have := congrArg Fin.val this
                  dsimp only [j] at ha_lt this
                  omega
                · rcases Finset.mem_union.mp h2 with hfst | hsnd
                  · exfalso
                    obtain ⟨e, he, he1⟩ := Finset.mem_image.mp hfst
                    have hlt_e := ((hhalf_isCut a).1 e he).2.1
                    rw [he1] at hlt_e
                    dsimp only [halfCut] at hlt_e
                    split_ifs at hlt_e <;> omega
                  · exact hsnd
              have hcut_b : halfCut b ≤ (π.symm z).val := by
                dsimp only [halfCut]; split_ifs <;> omega
              exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr
                (Or.inr (hright_mono a b hab z hcut_b hza_snd))))
            · have hjb : j.val < b.val / 2 := by omega
              have hjc : j.val < c.val / 2 := by have : b.val ≤ c.val := hbc; omega
              have hzc_fst : z ∈ (halfM c).image Prod.fst := by
                rcases Finset.mem_insert.mp hzc with h1 | h2
                · exfalso
                  have := congrArg π.symm h1
                  rw [Equiv.symm_apply_apply] at this
                  have := congrArg Fin.val this
                  dsimp only [j] at hjc this
                  omega
                · rcases Finset.mem_union.mp h2 with hfst | hsnd
                  · exact hfst
                  · exfalso
                    obtain ⟨e, he, he2⟩ := Finset.mem_image.mp hsnd
                    have hge_e := ((hhalf_isCut c).1 e he).2.2
                    rw [he2] at hge_e
                    dsimp only [halfCut] at hge_e
                    split_ifs at hge_e <;> omega
              exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr
                (Or.inl (hleft_mono b c hbc z hjb hzc_fst)))) }
    refine ⟨halfCut idx_max, hhalf_cut_le idx_max, halfM idx_max, hhalf_isCut idx_max, k, P, ?_⟩
    rw [PathDecomposition.width_le_iff]
    intro idx
    calc (bagFn idx).card
        ≤ ((halfM idx).image Prod.fst ∪ (halfM idx).image Prod.snd).card + 1 :=
          Finset.card_insert_le _ _
      _ = 2 * (halfM idx).card + 1 := by rw [isCutMatching_card_verts (hhalf_isCut idx)]
      _ ≤ 2 * m + 1 := by
          have hle := hidx_max idx (Finset.mem_univ idx)
          omega

/-- Corollary for `SimpleGraph.treewidth`: for every finite graph `H` and linear vertex ordering
`π : Fin n ≃ V`, there exist a prefix cut `t ≤ n` and a crossing matching `M` with
`H.treewidth ≤ 2 * M.card`. -/
theorem exists_cutMatching_treewidth_le [Finite V] {n : ℕ} (H : SimpleGraph V) (π : Fin n ≃ V) :
    ∃ (t : ℕ) (_ : t ≤ n) (M : Finset (V × V)),
      IsCutMatching H π t M ∧ H.treewidth ≤ 2 * M.card := by
  obtain ⟨t, ht, M, hM, m, P, hP⟩ := exists_pathDecomposition_and_cutMatching H π
  exact ⟨t, ht, M, hM, P.treewidth_le_width.trans hP⟩

end LinearMatchingWidth

end Cslib
