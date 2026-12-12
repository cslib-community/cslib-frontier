/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Berge
public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Mathlib.Data.Finset.Option
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.PEquiv
public import Mathlib.GroupTheory.Perm.Basic

import CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteMatching
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.AlonTarsiGalvinAndThomassenChoosability
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sets

/-!
# Gallai–Milgram Path Covers, Gallai–Roy Orientations, Robbins's Theorem, and Kőnig–Birkhoff

This module develops classical finite-digraph and simple-graph min-max theorems strictly over pure
combinatorics (without `Real` or `Complex`, and with all newly introduced public definitions
computable):

1. **Gallai–Milgram directed path-cover theorem (T. Gallai and A. N. Milgram, *Acta Sci. Math.
   (Szeged)* 21, 1960):** Proves the strong initial-subset path-cover reduction
   `gallai_milgram_exists_subinit_cover` and `minDirPathCover D ≤ digraphIndepNum D` on every
   finite digraph (permitting directed cycles, self-loops, and empty vertex sets), together with
   exact transitive equality (R. P. Dilworth, 1950) and tournament Hamiltonian-path recovery
   (L. Rédei, 1934).
2. **Gallai–Roy–Hasse–Vitaver chromatic–longest-path min-max theorem (L. M. Vitaver, 1962;
   M. Hasse, 1965; B. Roy, 1967; T. Gallai, 1968):** Proves `G.Colorable (maxDirPathVertices D)`
   for every orientation `D` (including cyclic orientations) and the full `iff` characterization
   `gallai_roy_colorable_iff_exists_orientation` across all `k : ℕ`.
3. **Robbins's strong orientation theorem (H. E. Robbins, *Amer. Math. Monthly* 46, 1939):**
   Establishes `robbins_strong_orientation_iff`, characterizing graphs admitting a strongly
   connected orientation as connected (or empty) bridgeless graphs via ear augmentation.
4. **Gallai's twin identities (T. Gallai, 1959), Kőnig–Egerváry bipartite duality (D. Kőnig and
   J. Egerváry, 1931), Kőnig's `Δ`-edge-coloring theorem (D. Kőnig, *Math. Ann.* 77, 1916), and
   Kőnig–Frobenius–Birkhoff regular `ℕ`-matrix decomposition (G. Frobenius, 1912; D. Kőnig, 1916;
   G. Birkhoff, 1946):** Proves `α(G) + τ(G) = |V|`, isolate-free `ν(G) + ρ(G) = |V|`,
   bipartite `ν(G) = τ(G)` and `α(G) = ρ(G)` (deriving the matching–cover duality directly from
   `Cslib.Algorithms.Lean.MaxFlow.exists_maxMatching_eq_minVertexCover`), exact bipartite
   edge-chromatic index `G.lineGraph.chromaticNumber = G.maxDegree`, and exact decomposition of
   `k`-regular `ℕ`-matrices into `k` permutation matrices.

Scope and design notes:
- This module is strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`,
  `assert_not_exists Complex`) with 100% computable newly introduced public definitions.
- Standard graph and matrix concepts are reused directly from Mathlib and `CslibFrontier`:
  `SimpleGraph.IsIndepSet` / `SimpleGraph.indepNum`, `SimpleGraph.IsVertexCover` /
  `SimpleGraph.vertexCoverNum`, `SimpleGraph.Subgraph.IsMatching` /
  `Cslib.ForMathlib.SimpleGraph.Subgraph.IsMaximumMatching`,
  `SimpleGraph.lineGraph` (`Colorable` / `chromaticNumber`), and `PEquiv.toMatrix`. Bipartite
  `Δ`-edge-coloring is derived directly from
  `Cslib.Combinatorics.Choosability.galvin_simpleGraph_edgeChoosable_maxDegree`
  (`AlonTarsiGalvinAndThomassenChoosability.lean`), and matching-vertex counting uses
  `SimpleGraph.Subgraph.IsMatching.ncard_verts_eq_two_mul` (`Berge.lean`).
- Sibling `Cslib.Combinatorics.Choosability.GraphOrientation`
  (`AlonTarsiGalvinAndThomassenChoosability.lean`) defines cyclic-permitting `SimpleGraph`
  orientations as a `Bool`-valued `structure` inside a module whose `public import` cone includes
  `MvPolynomial`. Here we keep `IsGraphOrientation` as a lightweight `Prop`-valued predicate on
  `D : V → V → Prop` (requiring no finiteness on `V`, pairing directly with `List.IsChain` and
  `Relation.ReflTransGen` over `[Finite V]` in Robbins's theorem without pulling `MvPolynomial`
  into the `public import` cone). Likewise, unlike
  `Cslib.Combinatorics.ZaslavskyArrangement.IsSimpleAcyclicOrient` (`Fin n` acyclic `Bool`
  orientations) and `Cslib.Combinatorics.ExtremalSetFamily.IsPosetChainPartition` (poset chain
  partitions), `IsVertexDisjointDirPathCover` handles arbitrary finite digraphs permitting cycles.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.GallaiMilgramRobbins

open scoped BigOperators
open Cslib.ForMathlib.SimpleGraph.Subgraph (IsMaximumMatching)

universe u

/-! ### 0. Private list-chain helpers -/

private theorem isChain_append_singleton_of_getLast? {V : Type u} {R : V → V → Prop}
    {l : List V} {b c : V} (hne : l ≠ []) (hch : l.IsChain R)
    (hlast : l.getLast? = some b) (hbc : R b c) :
    (l ++ [c]).IsChain R ∧ (l ++ [c]).head? = l.head? := by
  refine ⟨?_, ?_⟩
  · rw [List.isChain_append]
    refine ⟨hch, List.isChain_singleton c, fun z hz w hw => ?_⟩
    rw [hlast] at hz
    rw [List.head?_cons] at hw
    rw [Option.some.inj hz.symm, Option.some.inj hw.symm]
    exact hbc
  · cases l with
    | nil => exact absurd rfl hne
    | cons _ _ => simp only [List.cons_append, List.head?_cons]

private theorem reflTransGen_of_isChain_head_mem {V : Type u} {R : V → V → Prop}
    {l : List V} (hl : l.IsChain R) {a b : V} (hh : l.head? = some a) (hb : b ∈ l) :
    Relation.ReflTransGen R a b := by
  induction l generalizing a with
  | nil => exact absurd hh (by simp)
  | cons x t ih =>
    rw [List.head?_cons] at hh
    have hxa : x = a := Option.some.inj hh
    subst hxa
    rcases List.mem_cons.mp hb with rfl | hbt
    · exact Relation.ReflTransGen.refl
    · cases t with
      | nil => exact absurd hbt List.not_mem_nil
      | cons y r =>
        rcases List.isChain_cons_cons.mp hl with ⟨hxy, hyr⟩
        exact Relation.ReflTransGen.head hxy (ih hyr rfl hbt)

/-! ### 1. T. Gallai & A. N. Milgram's (1960) directed path-cover theorem (all finite digraphs) -/

/-- A finset `P` of nonempty simple directed paths in `D` partitioning the vertex set `V`. -/
@[expose] def IsVertexDisjointDirPathCover {V : Type u} (D : V → V → Prop)
    (P : Finset (List V)) : Prop :=
  (∀ p ∈ P, p ≠ [] ∧ p.Nodup ∧ p.IsChain D) ∧
    (∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → ∀ v : V, ¬ (v ∈ p₁ ∧ v ∈ p₂)) ∧
    ∀ v : V, ∃ p ∈ P, v ∈ p

instance instDecidableIsVertexDisjointDirPathCover {V : Type u} [Fintype V]
    [DecidableEq V] (D : V → V → Prop) [DecidableRel D] (P : Finset (List V)) :
    Decidable (IsVertexDisjointDirPathCover D P) := by
  unfold IsVertexDisjointDirPathCover; infer_instance

/-- The finset of initial (head) vertices of the paths in `P`. -/
@[expose] def pathCoverInitFinset {V : Type u} [DecidableEq V]
    (P : Finset (List V)) : Finset V :=
  P.biUnion fun p => p.head?.toFinset

/-- An independent set in digraph `D`: no directed arc in either direction between distinct
members. -/
@[expose] def IsDigraphIndepSet {V : Type u} (D : V → V → Prop) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ D u v ∧ ¬ D v u

instance instDecidableIsDigraphIndepSet {V : Type u} [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (S : Finset V) :
    Decidable (IsDigraphIndepSet D S) := by
  unfold IsDigraphIndepSet; infer_instance

/-- Digraph independence number `α(D)`: maximum cardinality of an independent vertex set. -/
def digraphIndepNum {V : Type u} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] : ℕ :=
  ((Finset.univ : Finset V).powerset.filter (IsDigraphIndepSet D)).sup Finset.card

private def extendDirPaths {V : Type u} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] : ℕ → Finset (List V)
  | 0 => ∅
  | k + 1 =>
    let prev := extendDirPaths D k
    prev ∪ (Finset.univ.image fun v : V => [v]) ∪
      prev.biUnion fun p =>
        match p with
        | [] => ∅
        | w :: _ => (Finset.univ.filter fun u : V => u ∉ p ∧ D u w).image fun u => u :: p

/-- The finset of all nonempty simple directed paths in `D`. -/
def allDirPaths {V : Type u} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] : Finset (List V) :=
  extendDirPaths D (Fintype.card V)

/-- Minimum cardinality of a vertex-disjoint directed path cover of `D`. -/
def minDirPathCover {V : Type u} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] : ℕ :=
  ((allDirPaths D).powerset.filter (IsVertexDisjointDirPathCover D)).fold min
    (Fintype.card V) Finset.card

private theorem mem_extendDirPaths_iff {V : Type u} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (k : ℕ) (p : List V) :
    p ∈ extendDirPaths D k ↔ p ≠ [] ∧ p.Nodup ∧ p.IsChain D ∧ p.length ≤ k := by
  induction k generalizing p with
  | zero =>
    simp only [extendDirPaths, Finset.notMem_empty, false_iff, not_and, not_le]
    intro hne _ _
    exact List.length_pos_of_ne_nil hne
  | succ k ih =>
    simp only [extendDirPaths, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_biUnion]
    constructor
    · rintro ((hprev | ⟨v, rfl⟩) | ⟨q, hq, hp⟩)
      · rcases (ih p).mp hprev with ⟨h1, h2, h3, h4⟩
        exact ⟨h1, h2, h3, by omega⟩
      · exact ⟨List.cons_ne_nil _ _, List.nodup_singleton v, List.isChain_singleton v, by simp⟩
      · cases q with
        | nil => exact absurd hp (Finset.notMem_empty _)
        | cons w r =>
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          rcases hp with ⟨u, ⟨hu_not, hDuw⟩, rfl⟩
          rcases (ih (w :: r)).mp hq with ⟨_, hnod, hch, hlen⟩
          refine ⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨hu_not, hnod⟩,
            List.isChain_cons_cons.mpr ⟨hDuw, hch⟩,
            by simp only [List.length_cons] at hlen ⊢; omega⟩
    · rintro ⟨hne, hnod, hch, hlen⟩
      by_cases hle : p.length ≤ k
      · exact Or.inl (Or.inl ((ih p).mpr ⟨hne, hnod, hch, hle⟩))
      · cases p with
        | nil => exact absurd rfl hne
        | cons u tail =>
          cases tail with
          | nil => exact Or.inl (Or.inr ⟨u, rfl⟩)
          | cons w r =>
            right
            refine ⟨w :: r, (ih (w :: r)).mpr ⟨List.cons_ne_nil _ _,
              (List.nodup_cons.mp hnod).right, (List.isChain_cons_cons.mp hch).right,
              by simp only [List.length_cons] at hlen ⊢; omega⟩, ?_⟩
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨u, ⟨(List.nodup_cons.mp hnod).left, (List.isChain_cons_cons.mp hch).left⟩, rfl⟩

/-- `allDirPaths D` contains exactly the nonempty `Nodup` `D`-chains. -/
theorem mem_allDirPaths_iff {V : Type u} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (p : List V) :
    p ∈ allDirPaths D ↔ p ≠ [] ∧ p.Nodup ∧ p.IsChain D := by
  rw [allDirPaths, mem_extendDirPaths_iff]
  constructor
  · rintro ⟨h1, h2, h3, _⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, h3, h2.length_le_card⟩

private theorem singleton_cover_valid {V : Type u} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) :
    IsVertexDisjointDirPathCover D (Finset.univ.image fun v : V => [v]) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨v, _, rfl⟩
    exact ⟨List.cons_ne_nil _ _, List.nodup_singleton v, List.isChain_singleton v⟩
  · intro p₁ hp₁ p₂ hp₂ hne v ⟨hv₁, hv₂⟩
    rcases Finset.mem_image.mp hp₁ with ⟨v₁, _, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨v₂, _, rfl⟩
    rw [List.mem_singleton] at hv₁ hv₂
    exact hne (by rw [← hv₁, ← hv₂])
  · intro v
    exact ⟨[v], Finset.mem_image_of_mem _ (Finset.mem_univ v), List.mem_singleton.mpr rfl⟩

/-- `minDirPathCover D` is attained and lower-bounds every vertex-disjoint directed path cover. -/
theorem minDirPathCover_spec {V : Type u} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] :
    (∃ P : Finset (List V), IsVertexDisjointDirPathCover D P ∧ P.card = minDirPathCover D) ∧
      ∀ P : Finset (List V), IsVertexDisjointDirPathCover D P → minDirPathCover D ≤ P.card := by
  let S := (allDirPaths D).powerset.filter (IsVertexDisjointDirPathCover D)
  let P₀ : Finset (List V) := Finset.univ.image fun v : V => [v]
  have hP₀_mem : P₀ ∈ S := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun p hp => ?_, singleton_cover_valid D⟩
    rcases Finset.mem_image.mp hp with ⟨v, _, rfl⟩
    exact (mem_allDirPaths_iff D [v]).mpr
      ⟨List.cons_ne_nil _ _, List.nodup_singleton v, List.isChain_singleton v⟩
  have hP₀_card : P₀.card ≤ Fintype.card V := by
    calc P₀.card ≤ (Finset.univ : Finset V).card := Finset.card_image_le
      _ = Fintype.card V := Finset.card_univ
  obtain ⟨P, hPS, hPmin⟩ := Finset.exists_min_image S Finset.card ⟨P₀, hP₀_mem⟩
  have hPeq : P.card = minDirPathCover D := le_antisymm
    ((Finset.le_fold_min _).mpr ⟨(hPmin P₀ hP₀_mem).trans hP₀_card, hPmin⟩)
    ((Finset.fold_min_le _).mpr (Or.inr ⟨P, hPS, le_rfl⟩))
  refine ⟨⟨P, (Finset.mem_filter.mp hPS).right, hPeq⟩, fun Q hQ => ?_⟩
  have hQS : Q ∈ S := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun p hp => (mem_allDirPaths_iff D p).mpr (hQ.left p hp), hQ⟩
  exact (Finset.fold_min_le _).mpr (Or.inr ⟨Q, hQS, le_rfl⟩)

/-- `digraphIndepNum D` is attained and upper-bounds every independent vertex set in `D`. -/
theorem digraphIndepNum_spec {V : Type u} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] :
    (∃ S : Finset V, IsDigraphIndepSet D S ∧ S.card = digraphIndepNum D) ∧
      ∀ S : Finset V, IsDigraphIndepSet D S → S.card ≤ digraphIndepNum D := by
  let T := (Finset.univ : Finset V).powerset.filter (IsDigraphIndepSet D)
  have hne : T.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _,
    fun _ hu => absurd hu (Finset.notMem_empty _)⟩⟩
  obtain ⟨S, hST, hSeq⟩ := Finset.exists_mem_eq_sup T hne Finset.card
  refine ⟨⟨S, (Finset.mem_filter.mp hST).right, hSeq.symm⟩, fun S' hS' => ?_⟩
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ S'), hS'⟩)

private theorem mem_pathCoverInitFinset_iff {V : Type u} [DecidableEq V]
    {P : Finset (List V)} {v : V} :
    v ∈ pathCoverInitFinset P ↔ ∃ p ∈ P, p.head? = some v := by
  simp only [pathCoverInitFinset, Finset.mem_biUnion, Option.mem_toFinset, Option.mem_def]

private theorem card_pathCoverInitFinset_eq {V : Type u} [DecidableEq V]
    {D : V → V → Prop} {P : Finset (List V)} (hP : IsVertexDisjointDirPathCover D P) :
    (pathCoverInitFinset P).card = P.card := by
  symm
  refine Finset.card_bij (fun p hp => p.head (hP.left p hp).left) ?_ ?_ ?_
  · intro p hp
    exact mem_pathCoverInitFinset_iff.mpr ⟨p, hp, List.head?_eq_some_head (hP.left p hp).left⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    by_contra hne
    have hm1 : p₁.head (hP.left p₁ hp₁).left ∈ p₁ := List.head_mem (hP.left p₁ hp₁).left
    have hm2 : p₂.head (hP.left p₂ hp₂).left ∈ p₂ := List.head_mem (hP.left p₂ hp₂).left
    rw [← heq] at hm2
    exact hP.right.left p₁ hp₁ p₂ hp₂ hne _ ⟨hm1, hm2⟩
  · intro v hv
    rcases mem_pathCoverInitFinset_iff.mp hv with ⟨p, hp, hhead⟩
    refine ⟨p, hp, ?_⟩
    have h1 := List.head?_eq_some_head (hP.left p hp).left
    rw [hhead] at h1
    exact Option.some.inj h1.symm

private theorem prepend_head_pathCover {V : Type u} [DecidableEq V]
    {D : V → V → Prop} {Q : Finset (List V)} {u y : V}
    (hQ_notu : ∀ q ∈ Q, u ∉ q)
    (hQ_valid : (∀ q ∈ Q, q ≠ [] ∧ q.Nodup ∧ q.IsChain D) ∧
      (∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → ∀ x : V, ¬ (x ∈ q₁ ∧ x ∈ q₂)) ∧
      (∀ x : V, x ≠ u → ∃ q ∈ Q, x ∈ q))
    (hy_init : y ∈ pathCoverInitFinset Q) (hDuy : D u y) :
    ∃ P' : Finset (List V), IsVertexDisjointDirPathCover D P' ∧
      P'.card = Q.card ∧
      ∀ x ∈ pathCoverInitFinset P', x = u ∨ (x ∈ pathCoverInitFinset Q ∧ x ≠ y) := by
  rcases mem_pathCoverInitFinset_iff.mp hy_init with ⟨qy, hqy_mem, hqy_head⟩
  let P' : Finset (List V) := insert (u :: qy) (Q.erase qy)
  have huqy_not : u :: qy ∉ Q.erase qy := fun h =>
    hQ_notu (u :: qy) (Finset.mem_of_mem_erase h) List.mem_cons_self
  refine ⟨P', ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · rcases hQ_valid.left qy hqy_mem with ⟨hqy_ne, hqy_nod, hqy_ch⟩
        refine ⟨List.cons_ne_nil _ _,
          List.nodup_cons.mpr ⟨hQ_notu qy hqy_mem, hqy_nod⟩, ?_⟩
        cases hqy_eq : qy with
        | nil => exact absurd hqy_eq hqy_ne
        | cons y' r' =>
          have hy' : y' = y := by
            rw [hqy_eq, List.head?_cons] at hqy_head
            exact Option.some.inj hqy_head
          subst hy'
          rw [hqy_eq] at hqy_ch
          exact List.isChain_cons_cons.mpr ⟨hDuy, hqy_ch⟩
      · exact hQ_valid.left p (Finset.mem_of_mem_erase hp')
    · intro p₁ hp₁ p₂ hp₂ hne x ⟨hx₁, hx₂⟩
      rcases Finset.mem_insert.mp hp₁ with rfl | hp₁' <;>
        rcases Finset.mem_insert.mp hp₂ with rfl | hp₂'
      · exact hne rfl
      · rcases List.mem_cons.mp hx₁ with rfl | hxqy
        · exact hQ_notu p₂ (Finset.mem_of_mem_erase hp₂') hx₂
        · exact hQ_valid.right.left qy hqy_mem p₂ (Finset.mem_of_mem_erase hp₂')
            (Finset.ne_of_mem_erase hp₂').symm x ⟨hxqy, hx₂⟩
      · rcases List.mem_cons.mp hx₂ with rfl | hxqy
        · exact hQ_notu p₁ (Finset.mem_of_mem_erase hp₁') hx₁
        · exact hQ_valid.right.left p₁ (Finset.mem_of_mem_erase hp₁') qy hqy_mem
            (Finset.ne_of_mem_erase hp₁') x ⟨hx₁, hxqy⟩
      · exact hQ_valid.right.left p₁ (Finset.mem_of_mem_erase hp₁')
          p₂ (Finset.mem_of_mem_erase hp₂') hne x ⟨hx₁, hx₂⟩
    · intro x
      by_cases hxu : x = u
      · rw [hxu]
        exact ⟨u :: qy, Finset.mem_insert_self _ _, List.mem_cons_self⟩
      · rcases hQ_valid.right.right x hxu with ⟨q, hqQ, hxq⟩
        by_cases hqqy : q = qy
        · rw [hqqy] at hxq
          exact ⟨u :: qy, Finset.mem_insert_self _ _, List.mem_cons_of_mem u hxq⟩
        · exact ⟨q, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hqqy, hqQ⟩), hxq⟩
  · rw [Finset.card_insert_of_notMem huqy_not, Finset.card_erase_of_mem hqy_mem,
      Nat.sub_add_cancel (Finset.card_pos.mpr ⟨qy, hqy_mem⟩)]
  · intro x hx
    rcases mem_pathCoverInitFinset_iff.mp hx with ⟨p, hp, hhead⟩
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · rw [List.head?_cons] at hhead
      exact Or.inl (Option.some.inj hhead).symm
    · refine Or.inr ⟨mem_pathCoverInitFinset_iff.mpr ⟨p, Finset.mem_of_mem_erase hp', hhead⟩, ?_⟩
      intro hxy
      subst hxy
      exact hQ_valid.right.left p (Finset.mem_of_mem_erase hp') qy hqy_mem
        (Finset.ne_of_mem_erase hp') x
        ⟨List.mem_of_head? hhead, List.mem_of_head? hqy_head⟩

private theorem gallai_milgram_strong_induct :
    ∀ n : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V], Fintype.card V = n →
      ∀ (D : V → V → Prop) [DecidableRel D] {P : Finset (List V)},
        IsVertexDisjointDirPathCover D P →
        ∃ P' : Finset (List V), IsVertexDisjointDirPathCover D P' ∧
          P'.card ≤ digraphIndepNum D ∧ pathCoverInitFinset P' ⊆ pathCoverInitFinset P := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ihV =>
    intro V _ _ hcardV D _ P hP
    suffices hinner : ∀ m : ℕ, ∀ {P : Finset (List V)}, P.card = m →
        IsVertexDisjointDirPathCover D P →
        ∃ P' : Finset (List V), IsVertexDisjointDirPathCover D P' ∧
          P'.card ≤ digraphIndepNum D ∧ pathCoverInitFinset P' ⊆ pathCoverInitFinset P from
      hinner P.card rfl hP
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ihP =>
      intro P hcardP hP
      by_cases hle : P.card ≤ digraphIndepNum D
      · exact ⟨P, hP, hle, Finset.Subset.rfl⟩
      · have hnot_indep : ¬ IsDigraphIndepSet D (pathCoverInitFinset P) := by
          intro hind
          have h1 := (digraphIndepNum_spec D).right _ hind
          rw [card_pathCoverInitFinset_eq hP] at h1
          omega
        unfold IsDigraphIndepSet at hnot_indep
        push Not at hnot_indep
        rcases hnot_indep with ⟨u₀, hu₀, v₀, hv₀, hne₀, harc⟩
        have hex_arc : ∃ u ∈ pathCoverInitFinset P, ∃ v ∈ pathCoverInitFinset P,
            u ≠ v ∧ D u v := by
          by_cases h1 : D u₀ v₀
          · exact ⟨u₀, hu₀, v₀, hv₀, hne₀, h1⟩
          · exact ⟨v₀, hv₀, u₀, hu₀, hne₀.symm, harc h1⟩
        rcases hex_arc with ⟨u, hu_init, v, hv_init, huv_ne, hDuv⟩
        rcases mem_pathCoverInitFinset_iff.mp hu_init with ⟨pu, hpu_mem, hpu_head⟩
        rcases mem_pathCoverInitFinset_iff.mp hv_init with ⟨pv, hpv_mem, hpv_head⟩
        have hpuv_ne : pu ≠ pv := by
          intro heq
          rw [heq, hpv_head] at hpu_head
          exact huv_ne (Option.some.inj hpu_head.symm)
        cases hpu_eq : pu with
        | nil => exact absurd hpu_eq (hP.left pu hpu_mem).left
        | cons u' tail =>
          have hu' : u' = u := by
            rw [hpu_eq, List.head?_cons] at hpu_head
            exact Option.some.inj hpu_head
          rw [hu'] at hpu_eq
          cases htail : tail with
          | nil =>
            rw [htail] at hpu_eq
            -- Case A: `pu = [u]`. Erase `pu` and prepend `u` onto `pv`.
            let Q₀ : Finset (List V) := P.erase pu
            have hQ₀_notu : ∀ q ∈ Q₀, u ∉ q := fun q hq huq =>
              hP.right.left q (Finset.mem_of_mem_erase hq) pu hpu_mem
                (Finset.ne_of_mem_erase hq) u ⟨huq, by rw [hpu_eq]; exact List.mem_cons_self⟩
            have hQ₀_valid : (∀ q ∈ Q₀, q ≠ [] ∧ q.Nodup ∧ q.IsChain D) ∧
                (∀ q₁ ∈ Q₀, ∀ q₂ ∈ Q₀, q₁ ≠ q₂ → ∀ x : V, ¬ (x ∈ q₁ ∧ x ∈ q₂)) ∧
                (∀ x : V, x ≠ u → ∃ q ∈ Q₀, x ∈ q) := by
              refine ⟨fun q hq => hP.left q (Finset.mem_of_mem_erase hq),
                fun q₁ h₁ q₂ h₂ => hP.right.left q₁ (Finset.mem_of_mem_erase h₁)
                  q₂ (Finset.mem_of_mem_erase h₂), fun x hxu => ?_⟩
              rcases hP.right.right x with ⟨q, hqP, hxq⟩
              have hqne : q ≠ pu := by
                intro heq; subst heq; rw [hpu_eq, List.mem_singleton] at hxq; exact hxu hxq
              exact ⟨q, Finset.mem_erase.mpr ⟨hqne, hqP⟩, hxq⟩
            have hv_Q₀ : v ∈ pathCoverInitFinset Q₀ :=
              mem_pathCoverInitFinset_iff.mpr
                ⟨pv, Finset.mem_erase.mpr ⟨hpuv_ne.symm, hpv_mem⟩, hpv_head⟩
            rcases prepend_head_pathCover hQ₀_notu hQ₀_valid hv_Q₀ hDuv with
              ⟨P₁, hP₁_valid, hP₁_card_eq, hP₁_init'⟩
            have hP₁_card : P₁.card < m := by
              rw [hP₁_card_eq, Finset.card_erase_of_mem hpu_mem, hcardP]
              have hpos : 0 < P.card := Finset.card_pos.mpr ⟨pu, hpu_mem⟩
              omega
            have hP₁_init : pathCoverInitFinset P₁ ⊆ pathCoverInitFinset P := by
              intro x hx
              rcases hP₁_init' x hx with rfl | ⟨hxQ₀, _⟩
              · exact hu_init
              · rcases mem_pathCoverInitFinset_iff.mp hxQ₀ with ⟨p, hp, hhead⟩
                exact mem_pathCoverInitFinset_iff.mpr ⟨p, Finset.mem_of_mem_erase hp, hhead⟩
            rcases ihP P₁.card hP₁_card rfl hP₁_valid with ⟨P', h1, h2, h3⟩
            exact ⟨P', h1, h2, Finset.Subset.trans h3 hP₁_init⟩
          | cons w r =>
            rw [htail] at hpu_eq
            -- Case B: `pu = u :: w :: r`. Restrict to `V' = {x : V // x ≠ u}`.
            let V' := {x : V // x ≠ u}
            let D' : V' → V' → Prop := fun a b => D a.val b.val
            have hcardV' : Fintype.card V' < n := by
              have hu1 : Fintype.card {x : V // x = u} = 1 := Fintype.card_unique
              have h1 : Fintype.card V' = Fintype.card V - 1 := by
                rw [Fintype.card_subtype_compl (fun x : V => x = u), hu1]
              rw [h1, ← hcardV]
              have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
              omega
            have hind_le : digraphIndepNum D' ≤ digraphIndepNum D := by
              rcases (digraphIndepNum_spec D').left with ⟨S', hS'ind, hS'card⟩
              rw [← hS'card]
              have hmap : IsDigraphIndepSet D (S'.image Subtype.val) := by
                intro a ha b hb hab
                rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
                rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
                exact hS'ind a' ha' b' hb' (fun h => hab (congrArg Subtype.val h))
              calc S'.card = (S'.image Subtype.val).card :=
                    (Finset.card_image_of_injective S' Subtype.val_injective).symm
                _ ≤ digraphIndepNum D := (digraphIndepNum_spec D).right _ hmap
            have hwr_notu : u ∉ w :: r := by
              have hnod := (hP.left pu hpu_mem).right.left
              rw [hpu_eq] at hnod
              exact (List.nodup_cons.mp hnod).left
            have hrest_notu : ∀ q ∈ P.erase pu, u ∉ q := by
              intro q hq huq
              exact hP.right.left q (Finset.mem_of_mem_erase hq) pu hpu_mem
                (Finset.ne_of_mem_erase hq) u ⟨huq, by rw [hpu_eq]; exact List.mem_cons_self⟩
            let toV' : ∀ (l : List V), u ∉ l → List V' := fun l hl =>
              l.attach.map fun x => ⟨x.val, fun h => hl (h ▸ x.property)⟩
            have htoV'_map : ∀ (l : List V) (hl : u ∉ l), (toV' l hl).map Subtype.val = l := by
              intro l hl
              simp only [toV', List.map_map, Function.comp_def]
              simpa only [id_eq, List.map_id] using (List.attach_map_val (l := l) (f := id))
            let P₀ : Finset (List V') :=
              insert (toV' (w :: r) hwr_notu)
                ((P.erase pu).attach.image fun q => toV' q.val (hrest_notu q.val q.property))
            have hP₀_valid : IsVertexDisjointDirPathCover D' P₀ := by
              refine ⟨?_, ?_, ?_⟩
              · intro p' hp'
                rcases Finset.mem_insert.mp hp' with rfl | hp'rest
                · have hpu_ok := hP.left pu hpu_mem
                  rw [hpu_eq] at hpu_ok
                  have hmap := htoV'_map (w :: r) hwr_notu
                  refine ⟨?_, ?_, ?_⟩
                  · intro hnil
                    rw [hnil, List.map_nil] at hmap
                    exact List.cons_ne_nil _ _ hmap.symm
                  · exact List.Nodup.of_map Subtype.val
                      (hmap.symm ▸ (List.nodup_cons.mp hpu_ok.right.left).right)
                  · exact List.isChain_of_isChain_map Subtype.val (fun _ _ h => h)
                      (hmap.symm ▸ (List.isChain_cons_cons.mp hpu_ok.right.right).right)
                · rcases Finset.mem_image.mp hp'rest with ⟨⟨q, hq⟩, _, rfl⟩
                  have hq_ok := hP.left q (Finset.mem_of_mem_erase hq)
                  have hmap := htoV'_map q (hrest_notu q hq)
                  refine ⟨?_, ?_, ?_⟩
                  · intro hnil; rw [hnil, List.map_nil] at hmap; exact hq_ok.left hmap.symm
                  · exact List.Nodup.of_map Subtype.val (hmap.symm ▸ hq_ok.right.left)
                  · exact List.isChain_of_isChain_map Subtype.val (fun _ _ h => h)
                      (hmap.symm ▸ hq_ok.right.right)
              · intro p₁ hp₁ p₂ hp₂ hne x ⟨hx₁, hx₂⟩
                have hmem_map : ∀ {l : List V} {hl : u ∉ l}, x ∈ toV' l hl → x.val ∈ l := by
                  intro l hl hx
                  rw [← htoV'_map l hl]
                  exact List.mem_map_of_mem hx
                rcases Finset.mem_insert.mp hp₁ with rfl | hp₁' <;>
                  rcases Finset.mem_insert.mp hp₂ with rfl | hp₂'
                · exact hne rfl
                · rcases Finset.mem_image.mp hp₂' with ⟨⟨q, hq⟩, _, rfl⟩
                  exact hP.right.left pu hpu_mem q (Finset.mem_of_mem_erase hq)
                    (Finset.ne_of_mem_erase hq).symm x.val
                    ⟨by rw [hpu_eq]; exact List.mem_cons_of_mem u (hmem_map hx₁), hmem_map hx₂⟩
                · rcases Finset.mem_image.mp hp₁' with ⟨⟨q, hq⟩, _, rfl⟩
                  exact hP.right.left q (Finset.mem_of_mem_erase hq) pu hpu_mem
                    (Finset.ne_of_mem_erase hq) x.val
                    ⟨hmem_map hx₁, by rw [hpu_eq]; exact List.mem_cons_of_mem u (hmem_map hx₂)⟩
                · rcases Finset.mem_image.mp hp₁' with ⟨⟨q₁, hq₁⟩, _, rfl⟩
                  rcases Finset.mem_image.mp hp₂' with ⟨⟨q₂, hq₂⟩, _, rfl⟩
                  have hqne : q₁ ≠ q₂ := by
                    intro heq
                    apply hne
                    apply List.map_injective_iff.mpr Subtype.val_injective
                    rw [htoV'_map, htoV'_map]
                    exact heq
                  exact hP.right.left q₁ (Finset.mem_of_mem_erase hq₁)
                    q₂ (Finset.mem_of_mem_erase hq₂) hqne x.val ⟨hmem_map hx₁, hmem_map hx₂⟩
              · intro x
                rcases hP.right.right x.val with ⟨q, hqP, hxq⟩
                by_cases hqu : q = pu
                · subst hqu
                  rw [hpu_eq] at hxq
                  rcases List.mem_cons.mp hxq with hxu | hxwr
                  · exact absurd hxu x.property
                  · refine ⟨toV' (w :: r) hwr_notu, Finset.mem_insert_self _ _, ?_⟩
                    have hm : x.val ∈ (toV' (w :: r) hwr_notu).map Subtype.val := by
                      rw [htoV'_map]; exact hxwr
                    rcases List.mem_map.mp hm with ⟨y, hy, hyx⟩
                    exact (Subtype.ext hyx) ▸ hy
                · have hqer : q ∈ P.erase pu := Finset.mem_erase.mpr ⟨hqu, hqP⟩
                  refine ⟨toV' q (hrest_notu q hqer),
                    Finset.mem_insert_of_mem (Finset.mem_image.mpr
                      ⟨⟨q, hqer⟩, Finset.mem_attach _ _, rfl⟩), ?_⟩
                  have hm : x.val ∈ (toV' q (hrest_notu q hqer)).map Subtype.val := by
                    rw [htoV'_map]; exact hxq
                  rcases List.mem_map.mp hm with ⟨y, hy, hyx⟩
                  exact (Subtype.ext hyx) ▸ hy
            rcases ihV (Fintype.card V') hcardV' rfl D' hP₀_valid with
              ⟨P₀', hP₀'_valid, hP₀'_card, hP₀'_init⟩
            let Q : Finset (List V) := P₀'.image (List.map Subtype.val)
            have hQ_card : Q.card = P₀'.card :=
              Finset.card_image_of_injective P₀' (List.map_injective_iff.mpr Subtype.val_injective)
            have hQ_notu : ∀ q ∈ Q, u ∉ q := by
              intro q hq huq
              rcases Finset.mem_image.mp hq with ⟨q', _, rfl⟩
              rcases List.mem_map.mp huq with ⟨x, _, hxu⟩
              exact x.property hxu
            have hQ_valid_rest : (∀ q ∈ Q, q ≠ [] ∧ q.Nodup ∧ q.IsChain D) ∧
                (∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → ∀ x : V, ¬ (x ∈ q₁ ∧ x ∈ q₂)) ∧
                (∀ x : V, x ≠ u → ∃ q ∈ Q, x ∈ q) := by
              refine ⟨?_, ?_, ?_⟩
              · intro q hq
                rcases Finset.mem_image.mp hq with ⟨q', hq', rfl⟩
                rcases hP₀'_valid.left q' hq' with ⟨h1, h2, h3⟩
                exact ⟨mt List.map_eq_nil_iff.mp h1,
                  h2.map Subtype.val_injective,
                  List.isChain_map_of_isChain Subtype.val (fun _ _ h => h) h3⟩
              · intro q₁ hq₁ q₂ hq₂ hne x ⟨hx₁, hx₂⟩
                rcases Finset.mem_image.mp hq₁ with ⟨q₁', hq₁', rfl⟩
                rcases Finset.mem_image.mp hq₂ with ⟨q₂', hq₂', rfl⟩
                rcases List.mem_map.mp hx₁ with ⟨x₁, hx₁', rfl⟩
                rcases List.mem_map.mp hx₂ with ⟨x₂, hx₂', hx21⟩
                have hxeq : x₂ = x₁ := Subtype.ext hx21
                rw [hxeq] at hx₂'
                exact hP₀'_valid.right.left q₁' hq₁' q₂' hq₂' (fun h => hne (congrArg _ h))
                  x₁ ⟨hx₁', hx₂'⟩
              · intro x hxu
                rcases hP₀'_valid.right.right ⟨x, hxu⟩ with ⟨q', hq', hxq'⟩
                exact ⟨q'.map Subtype.val, Finset.mem_image_of_mem _ hq',
                  List.mem_map_of_mem hxq'⟩
            have hQ_init : pathCoverInitFinset Q ⊆ insert w ((pathCoverInitFinset P).erase u) := by
              intro x hx
              rcases mem_pathCoverInitFinset_iff.mp hx with ⟨q, hq, hhead⟩
              rcases Finset.mem_image.mp hq with ⟨q', hq', rfl⟩
              rw [List.head?_map] at hhead
              cases hq'h : q'.head? with
              | none => rw [hq'h] at hhead; exact absurd hhead (by simp)
              | some x' =>
                rw [hq'h] at hhead
                have hxv : x'.val = x := Option.some.inj hhead
                subst hxv
                have hx'0 : x' ∈ pathCoverInitFinset P₀ :=
                  hP₀'_init (mem_pathCoverInitFinset_iff.mpr ⟨q', hq', hq'h⟩)
                rcases mem_pathCoverInitFinset_iff.mp hx'0 with ⟨p', hp', hp'h⟩
                rcases Finset.mem_insert.mp hp' with rfl | hp'rest
                · have hmap := congrArg List.head? (htoV'_map (w :: r) hwr_notu)
                  rw [List.head?_map, hp'h, List.head?_cons] at hmap
                  have hxw : x'.val = w := Option.some.inj hmap
                  rw [hxw]
                  exact Finset.mem_insert_self w _
                · rcases Finset.mem_image.mp hp'rest with ⟨⟨q₀, hq₀⟩, _, rfl⟩
                  have hmap := congrArg List.head? (htoV'_map q₀ (hrest_notu q₀ hq₀))
                  rw [List.head?_map, hp'h] at hmap
                  exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
                    ⟨x'.property, mem_pathCoverInitFinset_iff.mpr
                      ⟨q₀, Finset.mem_of_mem_erase hq₀, hmap.symm⟩⟩)
            have hfinish : ∀ y : V, y ∈ pathCoverInitFinset Q → D u y →
                (y = w ∨ w ∉ pathCoverInitFinset Q) →
                ∃ P' : Finset (List V), IsVertexDisjointDirPathCover D P' ∧
                  P'.card ≤ digraphIndepNum D ∧
                  pathCoverInitFinset P' ⊆ pathCoverInitFinset P := by
              intro y hyQ hDuy hdropw
              rcases prepend_head_pathCover hQ_notu hQ_valid_rest hyQ hDuy with
                ⟨P', hP'_valid, hP'_card, hP'_init⟩
              refine ⟨P', hP'_valid, ?_, fun x hx => ?_⟩
              · rw [hP'_card, hQ_card]
                exact le_trans hP₀'_card hind_le
              · rcases hP'_init x hx with rfl | ⟨hxQ, hx_ne_y⟩
                · exact hu_init
                · rcases Finset.mem_insert.mp (hQ_init hxQ) with rfl | hxer
                  · rcases hdropw with rfl | hnw
                    · exact absurd rfl hx_ne_y
                    · exact absurd hxQ hnw
                  · exact Finset.mem_of_mem_erase hxer
            by_cases hw_init : w ∈ pathCoverInitFinset Q
            · have hDuw : D u w := by
                have hch := (hP.left pu hpu_mem).right.right
                rw [hpu_eq] at hch
                exact (List.isChain_cons_cons.mp hch).left
              exact hfinish w hw_init hDuw (Or.inl rfl)
            · have hQ_init_er : pathCoverInitFinset Q ⊆ (pathCoverInitFinset P).erase u := by
                intro x hx
                rcases Finset.mem_insert.mp (hQ_init hx) with rfl | hxer
                · exact absurd hx hw_init
                · exact hxer
              by_cases hv_Q : v ∈ pathCoverInitFinset Q
              · exact hfinish v hv_Q hDuv (Or.inr hw_init)
              · -- Subcase B3: neither `w` nor `v` is in `init Q`, so insert `[u]`.
                let P₁ : Finset (List V) := insert [u] Q
                have hP₁_valid : IsVertexDisjointDirPathCover D P₁ := by
                  refine ⟨?_, ?_, ?_⟩
                  · intro p hp
                    rcases Finset.mem_insert.mp hp with rfl | hp'
                    · exact ⟨List.cons_ne_nil _ _, List.nodup_singleton u, List.isChain_singleton u⟩
                    · exact hQ_valid_rest.left p hp'
                  · intro p₁ hp₁ p₂ hp₂ hne x ⟨hx₁, hx₂⟩
                    rcases Finset.mem_insert.mp hp₁ with rfl | hp₁' <;>
                      rcases Finset.mem_insert.mp hp₂ with rfl | hp₂'
                    · exact hne rfl
                    · rw [List.mem_singleton.mp hx₁] at hx₂; exact hQ_notu p₂ hp₂' hx₂
                    · rw [List.mem_singleton.mp hx₂] at hx₁; exact hQ_notu p₁ hp₁' hx₁
                    · exact hQ_valid_rest.right.left p₁ hp₁' p₂ hp₂' hne x ⟨hx₁, hx₂⟩
                  · intro x
                    by_cases hxu : x = u
                    · rw [hxu]
                      exact ⟨[u], Finset.mem_insert_self _ _, List.mem_singleton.mpr rfl⟩
                    · rcases hQ_valid_rest.right.right x hxu with ⟨q, hqQ, hxq⟩
                      exact ⟨q, Finset.mem_insert_of_mem hqQ, hxq⟩
                have hP₁_init : pathCoverInitFinset P₁ ⊆ (pathCoverInitFinset P).erase v := by
                  intro x hx
                  rcases mem_pathCoverInitFinset_iff.mp hx with ⟨p, hp, hhead⟩
                  rcases Finset.mem_insert.mp hp with rfl | hp'
                  · rw [List.head?_cons] at hhead
                    rw [← Option.some.inj hhead]
                    exact Finset.mem_erase.mpr ⟨huv_ne, hu_init⟩
                  · have hxQ := mem_pathCoverInitFinset_iff.mpr ⟨p, hp', hhead⟩
                    exact Finset.mem_erase.mpr ⟨fun hxv => hv_Q (hxv ▸ hxQ),
                      Finset.mem_of_mem_erase (hQ_init_er hxQ)⟩
                have hP₁_card : P₁.card < m := by
                  have h1 := Finset.card_le_card hP₁_init
                  rw [card_pathCoverInitFinset_eq hP₁_valid,
                    Finset.card_erase_of_mem hv_init, card_pathCoverInitFinset_eq hP, hcardP] at h1
                  have hpos : 0 < m := by
                    rw [← hcardP]
                    exact Finset.card_pos.mpr ⟨pu, hpu_mem⟩
                  omega
                rcases ihP P₁.card hP₁_card rfl hP₁_valid with ⟨P', h1, h2, h3⟩
                exact ⟨P', h1, h2, Finset.Subset.trans h3
                  (Finset.Subset.trans hP₁_init (Finset.erase_subset _ _))⟩

/-- **Gallai–Milgram strong initial-subset reduction (1960):** any vertex-disjoint directed path
cover `P` can be refined to one of size at most `digraphIndepNum D` whose initial vertices form a
subset of `pathCoverInitFinset P`. -/
theorem gallai_milgram_exists_subinit_cover {V : Type u} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] {P : Finset (List V)}
    (hP : IsVertexDisjointDirPathCover D P) :
    ∃ P' : Finset (List V), IsVertexDisjointDirPathCover D P' ∧
      P'.card ≤ digraphIndepNum D ∧ pathCoverInitFinset P' ⊆ pathCoverInitFinset P :=
  gallai_milgram_strong_induct (Fintype.card V) rfl D hP

/-- **Gallai–Milgram theorem (1960):** on every finite digraph `D`, the minimum directed path-cover
size is at most the digraph independence number. -/
theorem gallai_milgram_minDirPathCover_le {V : Type u} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] :
    minDirPathCover D ≤ digraphIndepNum D := by
  rcases gallai_milgram_exists_subinit_cover D (singleton_cover_valid D) with ⟨P', hP', hle, _⟩
  exact le_trans ((minDirPathCover_spec D).right P' hP') hle

/-- **Dilworth's theorem (1950)** recovered as exact equality in Gallai–Milgram for transitive
digraphs (in particular strict partial orders). -/
theorem gallai_milgram_dilworth_eq {V : Type u} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D]
    (htrans : ∀ u v w : V, D u v → D v w → D u w) :
    minDirPathCover D = digraphIndepNum D := by
  refine le_antisymm (gallai_milgram_minDirPathCover_le D) ?_
  rcases (minDirPathCover_spec D).left with ⟨P, hP, hPcard⟩
  rcases (digraphIndepNum_spec D).left with ⟨S, hSind, hScard⟩
  rw [← hPcard, ← hScard]
  have hhead_rel : ∀ {t : List V} {x y : V}, (x :: t).IsChain D → y ∈ t → D x y := by
    intro t
    induction t with
    | nil => intro _ _ _ hy; exact absurd hy List.not_mem_nil
    | cons z r iht =>
      intro x y hl hy
      rcases List.isChain_cons_cons.mp hl with ⟨hDxz, hzr⟩
      rcases List.mem_cons.mp hy with rfl | hyr
      · exact hDxz
      · exact htrans x z y hDxz (iht hzr hyr)
  have hchain_rel : ∀ {l : List V}, l.IsChain D → ∀ {a b : V},
      a ∈ l → b ∈ l → a ≠ b → D a b ∨ D b a := by
    intro l hl
    induction l with
    | nil => intro _ _ ha; exact absurd ha List.not_mem_nil
    | cons x t ih =>
      intro a b ha hb hab
      rcases List.mem_cons.mp ha with rfl | hat <;> rcases List.mem_cons.mp hb with rfl | hbt
      · exact absurd rfl hab
      · exact Or.inl (hhead_rel hl hbt)
      · exact Or.inr (hhead_rel hl hat)
      · exact ih (List.IsChain.tail hl) hat hbt hab
  have hcard_le : S.card ≤ P.card := by
    let hit : Finset (List V) := P.filter fun p => ∃ x ∈ S, x ∈ p
    let pathOf : V → List V := fun x =>
      (P.filter fun p => x ∈ p).toList.head (by
        intro hnil
        rcases hP.right.right x with ⟨p, hp, hxp⟩
        have hm : p ∈ (P.filter fun p => x ∈ p).toList :=
          Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hp, hxp⟩)
        rw [hnil] at hm
        exact List.not_mem_nil hm)
    have hpathOf : ∀ x : V, pathOf x ∈ P ∧ x ∈ pathOf x := fun x =>
      (Finset.mem_filter (s := P) (p := fun p => x ∈ p)).mp
        (Finset.mem_toList.mp (List.head_mem _))
    have hbij : S.card = hit.card := by
      refine Finset.card_bij (fun x _ => pathOf x) ?_ ?_ ?_
      · intro x hx
        rcases hpathOf x with ⟨hp, hxp⟩
        exact Finset.mem_filter.mpr ⟨hp, x, hx, hxp⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        have hm1 := hpathOf x₁
        have hm2 := hpathOf x₂
        rw [← heq] at hm2
        by_contra hne
        rcases hchain_rel (hP.left _ hm1.left).right.right hm1.right hm2.right hne with h1 | h2
        · exact (hSind x₁ hx₁ x₂ hx₂ hne).left h1
        · exact (hSind x₁ hx₁ x₂ hx₂ hne).right h2
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpP, x, hxS, hxp⟩
        refine ⟨x, hxS, ?_⟩
        have hm := hpathOf x
        by_contra hne
        exact hP.right.left _ hm.left p hpP hne x ⟨hm.right, hxp⟩
    rw [hbij]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  exact hcard_le

/-- **Rédei's theorem (1934)** recovered from Gallai–Milgram: every nonempty tournament (or
semicomplete digraph) admits a directed Hamiltonian path. -/
theorem redei_hamiltonian_path_of_gallai_milgram {V : Type u} [Fintype V] [DecidableEq V]
    [Nonempty V] (D : V → V → Prop) [DecidableRel D]
    (htour : ∀ u v : V, u ≠ v → D u v ∨ D v u) :
    digraphIndepNum D = 1 ∧ minDirPathCover D = 1 ∧
      ∃ p : List V, p.Nodup ∧ p.IsChain D ∧ p.length = Fintype.card V := by
  have hind1 : digraphIndepNum D = 1 := by
    refine le_antisymm ?_ ?_
    · rcases (digraphIndepNum_spec D).left with ⟨S, hSind, hcard⟩
      rw [← hcard]
      by_contra hgt
      have h2 : 1 < S.card := by omega
      rcases Finset.one_lt_card.mp h2 with ⟨u, hu, v, hv, huv⟩
      rcases htour u v huv with h1 | h2
      · exact (hSind u hu v hv huv).left h1
      · exact (hSind u hu v hv huv).right h2
    · rcases ‹Nonempty V› with ⟨v₀⟩
      have hs : IsDigraphIndepSet D {v₀} := by
        intro u hu v hv huv
        rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv] at huv
        exact absurd rfl huv
      have hle := (digraphIndepNum_spec D).right {v₀} hs
      simpa only [Finset.card_singleton] using hle
  have hcov1 : minDirPathCover D = 1 := by
    refine le_antisymm ?_ ?_
    · have h := gallai_milgram_minDirPathCover_le D
      omega
    · rcases (minDirPathCover_spec D).left with ⟨P, hP, hcard⟩
      rcases ‹Nonempty V› with ⟨v₀⟩
      rcases hP.right.right v₀ with ⟨p, hp, _⟩
      rw [← hcard]
      exact Finset.card_pos.mpr ⟨p, hp⟩
  refine ⟨hind1, hcov1, ?_⟩
  rcases (minDirPathCover_spec D).left with ⟨P, hP, hcard⟩
  rw [hcov1] at hcard
  rcases Finset.card_eq_one.mp hcard with ⟨p, rfl⟩
  rcases hP.left p (Finset.mem_singleton_self p) with ⟨_, hnod, hch⟩
  refine ⟨p, hnod, hch, ?_⟩
  have htoFinset : p.toFinset = Finset.univ := by
    ext v
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    rcases hP.right.right v with ⟨q, hq, hvq⟩
    rwa [Finset.mem_singleton.mp hq] at hvq
  rw [← List.toFinset_card_of_nodup hnod, htoFinset, Finset.card_univ]

/-! ### 2. Gallai–Roy–Hasse–Vitaver (1962–1968) chromatic–longest-path min-max theorem -/

/-- An orientation of simple graph `G`: each undirected edge of `G` receives a unique direction. -/
@[expose] def IsGraphOrientation {V : Type u} (G : SimpleGraph V) (D : V → V → Prop) : Prop :=
  (∀ u v : V, G.Adj u v ↔ D u v ∨ D v u) ∧ ∀ u v : V, ¬ (D u v ∧ D v u)

/-- Maximum number of vertices in any simple directed path of `D` (`0` on an empty vertex set). -/
def maxDirPathVertices {V : Type u} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] : ℕ :=
  (allDirPaths D).sup List.length

/-- `maxDirPathVertices D` upper-bounds and is attained by the length of simple directed paths. -/
theorem maxDirPathVertices_spec {V : Type u} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] :
    (∀ l : List V, l.Nodup → l.IsChain D → l.length ≤ maxDirPathVertices D) ∧
      ∃ l : List V, l.Nodup ∧ l.IsChain D ∧ l.length = maxDirPathVertices D := by
  constructor
  · intro l hnod hch
    cases l with
    | nil => simp
    | cons a r =>
      exact Finset.le_sup (f := List.length)
        ((mem_allDirPaths_iff D (a :: r)).mpr ⟨List.cons_ne_nil _ _, hnod, hch⟩)
  · by_cases hne : (allDirPaths D).Nonempty
    · obtain ⟨l, hl, hlen⟩ := Finset.exists_mem_eq_sup (allDirPaths D) hne List.length
      rcases (mem_allDirPaths_iff D l).mp hl with ⟨_, hnod, hch⟩
      exact ⟨l, hnod, hch, hlen.symm⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨[], List.nodup_nil, List.isChain_nil, by simp [maxDirPathVertices, hne]⟩

/-- **Gallai–Roy–Hasse–Vitaver upper bound (1962–1968):** every orientation `D` of `G` (even with
directed cycles) certifies `G.Colorable (maxDirPathVertices D)`. -/
theorem gallai_roy_colorable_maxDirPathVertices {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D : V → V → Prop) [DecidableRel D] (hor : IsGraphOrientation G D) :
    G.Colorable (maxDirPathVertices D) := by
  by_cases hemp : IsEmpty V
  · exact ⟨SimpleGraph.Coloring.mk isEmptyElim fun {v} => isEmptyElim v⟩
  · rw [not_isEmpty_iff] at hemp
    classical
    let Arcs : Finset (V × V) := (Finset.univ ×ˢ Finset.univ).filter fun e => D e.fst e.snd
    let IsAcyc : Finset (V × V) → Prop := fun A =>
      ∀ v : V, ¬ Relation.TransGen (fun x y => (x, y) ∈ A) v v
    let Acycs : Finset (Finset (V × V)) := Arcs.powerset.filter IsAcyc
    have hAcycs_ne : Acycs.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _,
      fun v h => by
        cases h with
        | single h0 => exact Finset.notMem_empty _ h0
        | tail _ h0 => exact Finset.notMem_empty _ h0⟩⟩
    obtain ⟨A, hA_mem, hA_max⟩ := Finset.exists_max_image Acycs Finset.card hAcycs_ne
    have hA_sub : A ⊆ Arcs := Finset.mem_powerset.mp (Finset.mem_filter.mp hA_mem).left
    have hA_acyc : IsAcyc A := (Finset.mem_filter.mp hA_mem).right
    let D' : V → V → Prop := fun x y => (x, y) ∈ A
    have hD'_sub : ∀ x y : V, D' x y → D x y := fun x y h =>
      (Finset.mem_filter.mp (hA_sub h)).right
    have hD'_irrefl : ∀ v : V, ¬ D' v v := fun v h => hA_acyc v (Relation.TransGen.single h)
    let L : V → ℕ := fun v =>
      ((allDirPaths D').filter fun p => p.head? = some v).sup List.length
    have hL_pos : ∀ v : V, 1 ≤ L v := by
      intro v
      have hv_mem : [v] ∈ (allDirPaths D').filter fun p => p.head? = some v :=
        Finset.mem_filter.mpr ⟨(mem_allDirPaths_iff D' [v]).mpr
          ⟨List.cons_ne_nil _ _, List.nodup_singleton v, List.isChain_singleton v⟩, rfl⟩
      exact Finset.le_sup (f := List.length) hv_mem
    have hL_le : ∀ v : V, L v ≤ maxDirPathVertices D := by
      intro v
      refine Finset.sup_le fun p hp => ?_
      rcases (mem_allDirPaths_iff D' p).mp (Finset.mem_filter.mp hp).left with ⟨_, hnod, hch⟩
      exact (maxDirPathVertices_spec D).left p hnod (hch.imp hD'_sub)
    have hL_attained : ∀ v : V, ∃ p : List V, p ≠ [] ∧ p.Nodup ∧ p.IsChain D' ∧
        p.head? = some v ∧ p.length = L v := by
      intro v
      have hne : ((allDirPaths D').filter fun p => p.head? = some v).Nonempty :=
        ⟨[v], Finset.mem_filter.mpr ⟨(mem_allDirPaths_iff D' [v]).mpr
          ⟨List.cons_ne_nil _ _, List.nodup_singleton v, List.isChain_singleton v⟩, rfl⟩⟩
      obtain ⟨p, hp, hlen⟩ := Finset.exists_mem_eq_sup _ hne List.length
      rcases (mem_allDirPaths_iff D' p).mp (Finset.mem_filter.mp hp).left with ⟨h1, h2, h3⟩
      exact ⟨p, h1, h2, h3, (Finset.mem_filter.mp hp).right, hlen.symm⟩
    have hchain_transGen : ∀ {l : List V}, l.IsChain D' → ∀ {a b : V},
        l.head? = some a → b ∈ l → b ≠ a → Relation.TransGen D' a b := by
      intro l hl a b hh hb hba
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp
        (reflTransGen_of_isChain_head_mem hl hh hb) with rfl | htr
      · exact absurd rfl hba
      · exact htr
    have hL_ne : ∀ u v : V, D u v → L u ≠ L v := by
      intro u v hDuv
      have huv_ne : u ≠ v := by
        intro heq; subst heq
        exact G.loopless.irrefl u ((hor.left u u).mpr (Or.inl hDuv))
      by_cases hmemA : (u, v) ∈ A
      · -- `D' u v` holds: prepend `u` to a longest `D'`-path starting at `v`.
        rcases hL_attained v with ⟨p, hp_ne, hp_nod, hp_ch, hp_head, hp_len⟩
        have hu_not_p : u ∉ p := by
          intro hup
          have htr := hchain_transGen hp_ch hp_head hup huv_ne
          exact hA_acyc u (Relation.TransGen.head hmemA htr)
        have hup_mem : u :: p ∈ (allDirPaths D').filter fun q => q.head? = some u := by
          refine Finset.mem_filter.mpr ⟨(mem_allDirPaths_iff D' (u :: p)).mpr
            ⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨hu_not_p, hp_nod⟩, ?_⟩, rfl⟩
          cases p with
          | nil => exact absurd rfl hp_ne
          | cons w r =>
            rw [List.head?_cons] at hp_head
            have hwv : w = v := Option.some.inj hp_head
            subst hwv
            exact List.isChain_cons_cons.mpr ⟨hmemA, hp_ch⟩
        have hle : (u :: p).length ≤ L u := Finset.le_sup (f := List.length) hup_mem
        simp only [List.length_cons, hp_len] at hle
        omega
      · -- `¬ D' u v`: maximality of `A` yields a `D'`-path from `v` to `u`.
        have hnot_acyc : ¬ IsAcyc (insert (u, v) A) := by
          intro hacyc'
          have hins_mem : insert (u, v) A ∈ Acycs := by
            rw [Finset.mem_filter, Finset.mem_powerset]
            exact ⟨Finset.insert_subset
              (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
                hDuv⟩) hA_sub, hacyc'⟩
          have hle := hA_max _ hins_mem
          rw [Finset.card_insert_of_notMem hmemA] at hle
          omega
        have htr_vu : Relation.TransGen D' v u := by
          unfold IsAcyc at hnot_acyc
          push Not at hnot_acyc
          rcases hnot_acyc with ⟨w₀, hw₀⟩
          have hsplit : ∀ {a b : V}, Relation.TransGen (fun x y => (x, y) ∈ insert (u, v) A) a b →
              Relation.TransGen D' a b ∨
                ((a = u ∨ Relation.TransGen D' a u) ∧ (b = v ∨ Relation.TransGen D' v b)) := by
            intro a b hab
            induction hab with
            | single h =>
              rcases Finset.mem_insert.mp h with heq | hA
              · rcases Prod.mk.inj heq with ⟨h1, h2⟩
                exact Or.inr ⟨Or.inl h1, Or.inl h2⟩
              · exact Or.inl (Relation.TransGen.single hA)
            | tail _ hbc ih =>
              rcases Finset.mem_insert.mp hbc with heq | hA
              · rcases Prod.mk.inj heq with ⟨h1, h2⟩
                rcases ih with htr | ⟨ha, _⟩
                · exact Or.inr ⟨Or.inr (h1 ▸ htr), Or.inl h2⟩
                · exact Or.inr ⟨ha, Or.inl h2⟩
              · rcases ih with htr | ⟨ha, hb⟩
                · exact Or.inl (Relation.TransGen.tail htr hA)
                · rcases hb with rfl | hvb
                  · exact Or.inr ⟨ha, Or.inr (Relation.TransGen.single hA)⟩
                  · exact Or.inr ⟨ha, Or.inr (Relation.TransGen.tail hvb hA)⟩
          rcases hsplit hw₀ with hcyc | ⟨hwu, hvw⟩
          · exact absurd hcyc (hA_acyc w₀)
          · rcases hwu with rfl | hwu <;> rcases hvw with rfl | hvw
            · exact absurd rfl huv_ne
            · exact hvw
            · exact hwu
            · exact Relation.TransGen.trans hvw hwu
        have hnod_acyc : ∀ {l : List V}, l.IsChain D' → l.Nodup := by
          intro l hl
          induction l with
          | nil => exact List.nodup_nil
          | cons x r ihr =>
            refine List.nodup_cons.mpr ⟨?_, ihr (List.IsChain.tail hl)⟩
            intro hxr
            cases r with
            | nil => exact List.not_mem_nil hxr
            | cons y r' =>
              rcases List.isChain_cons_cons.mp hl with ⟨hDxy, hyr'⟩
              rcases List.mem_cons.mp hxr with rfl | hxr'
              · exact hD'_irrefl x hDxy
              · by_cases hxy : x = y
                · subst hxy; exact hD'_irrefl x hDxy
                · exact hA_acyc x (Relation.TransGen.head hDxy
                    (hchain_transGen hyr' rfl (List.mem_cons_of_mem y hxr') hxy))
        have hex_raw : ∀ {a b : V}, Relation.TransGen D' a b →
            ∃ q : List V, q ≠ [] ∧ q.IsChain D' ∧
              q.head? = some a ∧ q.getLast? = some b ∧ 2 ≤ q.length := by
          intro a b hab
          induction hab with
          | single h =>
            exact ⟨[a, _], List.cons_ne_nil _ _, List.isChain_pair.mpr h, rfl, rfl, le_rfl⟩
          | @tail b c _ hbc ih =>
            rcases ih with ⟨q, hne, hch, hhead, hlast, hlen⟩
            rcases isChain_append_singleton_of_getLast? hne hch hlast hbc with ⟨hch', hhead'⟩
            exact ⟨q ++ [c], List.append_ne_nil_of_left_ne_nil hne _, hch', hhead'.trans hhead,
              by simp, by simp only [List.length_append, List.length_singleton]; omega⟩
        rcases hex_raw htr_vu with ⟨q, hq_ne, hq_ch, hq_head, hq_last, hq_len⟩
        rcases hL_attained u with ⟨p, hp_ne, hp_nod, hp_ch, hp_head, hp_len⟩
        let qpre : List V := q.dropLast
        have hq_eq : qpre ++ [u] = q := by
          have h1 := List.dropLast_append_getLast hq_ne
          have h2 := List.getLast?_eq_some_getLast hq_ne
          rw [hq_last] at h2
          rwa [Option.some.inj h2.symm] at h1
        have hqpre_ne : qpre ≠ [] := by
          intro hnil
          have hlen1 := congrArg List.length hq_eq
          rw [hnil, List.nil_append, List.length_singleton] at hlen1
          omega
        have hqpre_head : qpre.head? = some v := by
          rw [← hq_eq] at hq_head
          cases hqp : qpre with
          | nil => exact absurd hqp hqpre_ne
          | cons _ _ =>
            rw [hqp] at hq_head
            simpa only [List.cons_append, List.head?_cons] using hq_head
        have hqp_ch : (qpre ++ p).IsChain D' := by
          cases hp_eq : p with
          | nil => exact absurd hp_eq hp_ne
          | cons u' r' =>
            have hu' : u' = u := by
              rw [hp_eq, List.head?_cons] at hp_head
              exact Option.some.inj hp_head
            rw [← hq_eq, List.isChain_append] at hq_ch
            rw [List.isChain_append]
            refine ⟨hq_ch.left, hp_eq ▸ hp_ch, fun z hz w hw => ?_⟩
            rw [List.head?_cons] at hw
            rw [Option.some.inj hw.symm, hu']
            exact hq_ch.right.right z hz u rfl
        have hqp_mem : qpre ++ p ∈ (allDirPaths D').filter fun l => l.head? = some v := by
          refine Finset.mem_filter.mpr ⟨(mem_allDirPaths_iff D' (qpre ++ p)).mpr
            ⟨List.append_ne_nil_of_left_ne_nil hqpre_ne p, hnod_acyc hqp_ch, hqp_ch⟩, ?_⟩
          cases hqp : qpre with
          | nil => exact absurd hqp hqpre_ne
          | cons _ _ =>
            rw [hqp] at hqpre_head
            simpa only [List.cons_append, List.head?_cons] using hqpre_head
        have hle : (qpre ++ p).length ≤ L v := Finset.le_sup (f := List.length) hqp_mem
        have hqpre_pos : 1 ≤ qpre.length := List.length_pos_of_ne_nil hqpre_ne
        rw [List.length_append, hp_len] at hle
        omega
    refine ⟨SimpleGraph.Coloring.mk
      (fun v => ⟨L v - 1, by have h1 := hL_pos v; have h2 := hL_le v; omega⟩) ?_⟩
    intro u v huv heq
    have hval := congrArg Fin.val heq
    dsimp only at hval
    have h1 := hL_pos u
    have h2 := hL_pos v
    have hLuLv : L u = L v := by omega
    rcases (hor.left u v).mp huv with hDuv | hDvu
    · exact hL_ne u v hDuv hLuLv
    · exact hL_ne v u hDvu hLuLv.symm

/-- **Gallai–Roy–Hasse–Vitaver min-max equivalence (1962–1968):** `G` is `k`-colorable iff it
admits an orientation whose longest simple directed path has at most `k` vertices. -/
theorem gallai_roy_colorable_iff_exists_orientation {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) :
    G.Colorable k ↔
      ∃ (D : V → V → Prop) (_ : DecidableRel D),
        IsGraphOrientation G D ∧ maxDirPathVertices D ≤ k := by
  constructor
  · rintro ⟨χ⟩
    classical
    let D : V → V → Prop := fun u v => G.Adj u v ∧ (χ u).val < (χ v).val
    refine ⟨D, inferInstance, ?_, ?_⟩
    · refine ⟨fun u v => ?_, fun u v ⟨h1, h2⟩ => by omega⟩
      constructor
      · intro huv
        have hne : (χ u).val ≠ (χ v).val := fun h => χ.valid huv (Fin.ext h)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨huv, hlt⟩
        · exact Or.inr ⟨huv.symm, hgt⟩
      · rintro (⟨huv, _⟩ | ⟨hvu, _⟩)
        · exact huv
        · exact hvu.symm
    · rcases (maxDirPathVertices_spec D).right with ⟨l, _, hch, hlen⟩
      rw [← hlen]
      have hinc : ∀ {m : List V}, m.IsChain D → ∀ b : ℕ, b ≤ k →
          (∀ x ∈ m, b ≤ (χ x).val) → m.length + b ≤ k := by
        intro m hm
        induction m with
        | nil =>
          intro b hbk _
          simpa only [List.length_nil, zero_add] using hbk
        | cons x r ihr =>
          intro b _ hb
          have hxb : b ≤ (χ x).val := hb x List.mem_cons_self
          have hxk : (χ x).val < k := (χ x).isLt
          cases r with
          | nil =>
            simp only [List.length_singleton]
            omega
          | cons y r' =>
            rcases List.isChain_cons_cons.mp hm with ⟨hDxy, hyr'⟩
            have hy_ge : ∀ z ∈ y :: r', (χ x).val + 1 ≤ (χ z).val := by
              intro z hz
              have hrt : Relation.ReflTransGen D y z :=
                reflTransGen_of_isChain_head_mem hyr' rfl hz
              have hle : (χ y).val ≤ (χ z).val := by
                clear hz
                induction hrt with
                | refl => exact le_rfl
                | tail _ hstep ihz => exact le_trans ihz (Nat.le_of_lt hstep.right)
              have hlt : (χ x).val < (χ y).val := hDxy.right
              omega
            have ih_bound := ihr hyr' ((χ x).val + 1) (by omega) hy_ge
            simp only [List.length_cons] at ih_bound ⊢
            omega
      have h0 := hinc hch 0 (Nat.zero_le k) (fun _ _ => Nat.zero_le _)
      omega
  · rintro ⟨D, _, hor, hle⟩
    exact (gallai_roy_colorable_maxDirPathVertices G D hor).mono hle

/-! ### 3. H. E. Robbins's (1939) strong orientation theorem (`iff`) -/

private theorem exists_nodup_chain_of_reflTransGen {V : Type u}
    {R : V → V → Prop} {a b : V} (h : Relation.ReflTransGen R a b) :
    ∃ l : List V, l ≠ [] ∧ l.Nodup ∧ l.IsChain R ∧ l.head? = some a ∧ l.getLast? = some b := by
  classical
  induction h with
  | refl =>
    exact ⟨[a], List.cons_ne_nil _ _, List.nodup_singleton a, List.isChain_singleton a, rfl, rfl⟩
  | @tail b c _ hbc ih =>
    rcases ih with ⟨l, hne, hnod, hch, hhead, hlast⟩
    by_cases hc : c ∈ l
    · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hc
      refine ⟨l₁ ++ [c], List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), ?_, ?_, ?_,
        by simp⟩
      · have hnod' : ((l₁ ++ [c]) ++ l₂).Nodup := by
          simpa only [List.append_assoc, List.singleton_append] using hnod
        exact hnod'.sublist (List.sublist_append_left _ _)
      · have hch' : ((l₁ ++ [c]) ++ l₂).IsChain R := by
          simpa only [List.append_assoc, List.singleton_append] using hch
        exact (List.isChain_append.mp hch').left
      · cases l₁ with
        | nil => simpa only [List.nil_append, List.head?_cons] using hhead
        | cons x r => simpa only [List.cons_append, List.head?_cons] using hhead
    · rcases isChain_append_singleton_of_getLast? hne hch hlast hbc with ⟨hch', hhead'⟩
      refine ⟨l ++ [c], List.append_ne_nil_of_left_ne_nil hne _, ?_, hch', hhead'.trans hhead,
        by simp⟩
      rw [List.nodup_append]
      exact ⟨hnod, List.nodup_singleton c, fun x hx y hy heq => by
        rw [List.mem_singleton.mp hy] at heq
        exact hc (heq ▸ hx)⟩

/-- **Robbins's strong orientation theorem (1939):** a finite simple graph admits a strongly
connected orientation iff it is connected (or empty) and bridgeless. -/
theorem robbins_strong_orientation_iff {V : Type u} [Finite V] (G : SimpleGraph V) :
    (∃ D : V → V → Prop, IsGraphOrientation G D ∧ ∀ u v : V, Relation.ReflTransGen D u v) ↔
      (G.Connected ∨ IsEmpty V) ∧ ∀ e : Sym2 V, ¬ G.IsBridge e := by
  have : Fintype V := Fintype.ofFinite V
  classical
  constructor
  · rintro ⟨D, hor, hstrong⟩
    have hreach : ∀ u v : V, G.Reachable u v := by
      intro u v
      induction hstrong u v with
      | refl => exact SimpleGraph.Reachable.refl u
      | tail _ hbc ih =>
        exact ih.trans ((hor.left _ _).mpr (Or.inl hbc)).reachable
    refine ⟨?_, ?_⟩
    · by_cases hemp : IsEmpty V
      · exact Or.inr hemp
      · rw [not_isEmpty_iff] at hemp
        exact Or.inl ⟨hreach⟩
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : G.Adj u v := he.reachable_iff_adj.mp (hreach u v)
        have hdir : ∀ a b : V, D a b → ¬ G.IsBridge s(a, b) := by
          intro a b hDab hbr
          have hnot_ba : ¬ D b a := fun hba => hor.right a b ⟨hDab, hba⟩
          rcases exists_nodup_chain_of_reflTransGen (hstrong b a) with
            ⟨l, hl_ne, hl_nod, hl_ch, hl_head, hl_last⟩
          have hdel_ch : l.IsChain (G.deleteEdges {s(a, b)}).Adj := by
            have haux : ∀ {m : List V}, m.Nodup → m.IsChain D → m.getLast? = some a →
                m.IsChain (G.deleteEdges {s(a, b)}).Adj := by
              intro m hmn hmch hmlast
              induction m with
              | nil => exact List.isChain_nil
              | cons x r ihr =>
                cases r with
                | nil => exact List.isChain_singleton x
                | cons y r' =>
                  rcases List.isChain_cons_cons.mp hmch with ⟨hDxy, hyr'⟩
                  have hmlast' : (y :: r').getLast? = some a := by
                    simpa only [List.getLast?_cons_cons] using hmlast
                  refine List.isChain_cons_cons.mpr ⟨?_, ihr (List.nodup_cons.mp hmn).right hyr'
                    hmlast'⟩
                  rw [SimpleGraph.deleteEdges_adj]
                  refine ⟨(hor.left x y).mpr (Or.inl hDxy), ?_⟩
                  intro hmem
                  rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
                  rcases hmem with ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
                  · have ha_mem : a ∈ y :: r' := List.mem_of_getLast? hmlast'
                    exact (List.nodup_cons.mp hmn).left (hxa ▸ ha_mem)
                  · rw [hxb, hya] at hDxy
                    exact hnot_ba hDxy
            exact haux hl_nod hl_ch hl_last
          have hreach_del : (G.deleteEdges {s(a, b)}).Reachable b a := by
            have hne : l ≠ [] := fun h => by simp [h] at hl_head
            have hhead : l.head hne = b :=
              Option.some.inj ((List.head?_eq_some_head hne).symm.trans hl_head)
            have hlast : l.getLast hne = a :=
              Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hl_last)
            have hw := SimpleGraph.Walk.ofSupport l hne hdel_ch
            rw [hhead, hlast] at hw
            exact ⟨hw⟩
          exact (G.isBridge_iff.mp hbr) hreach_del.symm
        rcases (hor.left u v).mp hadj with hDuv | hDvu
        · exact hdir u v hDuv he
        · rw [Sym2.eq_swap] at he
          exact hdir v u hDvu he
  · rintro ⟨hconn_or, hnobridge⟩
    rcases hconn_or with hconn | hemp
    · rcases hconn.nonempty with ⟨v₀⟩
      let Good : Finset V → Prop := fun S =>
        v₀ ∈ S ∧ ∃ D : V → V → Prop,
          (∀ x ∈ S, ∀ y ∈ S, (G.Adj x y ↔ D x y ∨ D y x) ∧ ¬ (D x y ∧ D y x)) ∧
          ∀ x ∈ S, ∀ y ∈ S, Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ D a b) x y
      let Goods : Finset (Finset V) := (Finset.univ : Finset V).powerset.filter Good
      have hGoods_ne : Goods.Nonempty := by
        refine ⟨{v₀}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
          Finset.mem_singleton_self v₀, fun _ _ => False, ?_, ?_⟩⟩
        · intro x hx y hy
          rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
          exact ⟨⟨fun h => absurd h (G.loopless.irrefl v₀), fun h => h.elim False.elim False.elim⟩,
            fun h => h.left⟩
        · intro x hx y hy
          rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
      obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image Goods Finset.card hGoods_ne
      rcases (Finset.mem_filter.mp hS_mem).right with ⟨hv₀S, DS, hDS_or, hDS_strong⟩
      by_cases hSuniv : S = Finset.univ
      · refine ⟨DS, ?_, ?_⟩
        · refine ⟨fun u v => (hDS_or u (hSuniv ▸ Finset.mem_univ u)
              v (hSuniv ▸ Finset.mem_univ v)).left,
            fun u v => (hDS_or u (hSuniv ▸ Finset.mem_univ u)
              v (hSuniv ▸ Finset.mem_univ v)).right⟩
        · intro u v
          exact Relation.ReflTransGen.mono (fun _ _ h => h.right.right) u v
            (hDS_strong u (hSuniv ▸ Finset.mem_univ u) v (hSuniv ▸ Finset.mem_univ v))
      · exfalso
        have hex_out : ∃ u : V, u ∉ S := by
          by_contra hall
          push Not at hall
          exact hSuniv (Finset.eq_univ_iff_forall.mpr hall)
        rcases hex_out with ⟨u_out, hu_out⟩
        -- Find a boundary edge `G.Adj x y` with `x ∈ S, y ∉ S`.
        have hex_edge : ∃ x ∈ S, ∃ y ∉ S, G.Adj x y := by
          obtain ⟨w⟩ := hconn v₀ u_out
          have hwalk_exit : ∀ {a b : V} (p : G.Walk a b), a ∈ S → b ∉ S →
              ∃ x ∈ S, ∃ y ∉ S, G.Adj x y := by
            intro a b p
            induction p with
            | nil => intro ha hb; exact absurd ha hb
            | @cons a c b hac p' ih =>
              intro ha hb
              by_cases hc : c ∈ S
              · exact ih hc hb
              · exact ⟨a, ha, c, hc, hac⟩
          exact hwalk_exit w hv₀S hu_out
        rcases hex_edge with ⟨x, hxS, y, hyS, hxy⟩
        have hnot_br : ¬ G.IsBridge s(x, y) := hnobridge s(x, y)
        have hreach_del : (G.deleteEdges {s(x, y)}).Reachable y x :=
          (SimpleGraph.isBridge_iff.not.mp hnot_br |> not_not.mp).symm
        obtain ⟨q_walk⟩ := hreach_del
        let q_path := q_walk.toPath
        have hq_ch : q_path.val.support.IsChain (G.deleteEdges {s(x, y)}).Adj :=
          q_path.val.isChain_adj_support
        have hq_head : q_path.val.support.head? = some y := by
          rw [List.head?_eq_some_head q_path.val.support_ne_nil, q_path.val.head_support]
        have hq_last : q_path.val.support.getLast? = some x := by
          rw [List.getLast?_eq_some_getLast q_path.val.support_ne_nil, q_path.val.getLast_support]
        have hq_nod : q_path.val.support.Nodup := q_path.property.support_nodup
        -- Truncate `q_path.val.support` at the FIRST vertex in `S`.
        have hex_ear : ∃ (ear : List V) (z : V),
            ear ≠ [] ∧ ear.Nodup ∧ (∀ w ∈ ear, w ∉ S) ∧ z ∈ S ∧
            ear.head? = some y ∧ (ear ++ [z]).IsChain (G.deleteEdges {s(x, y)}).Adj := by
          have htrunc : ∀ {l : List V} {start : V},
              l.Nodup → l.IsChain (G.deleteEdges {s(x, y)}).Adj →
              l.head? = some start → start ∉ S → (∃ s ∈ l, s ∈ S) →
              ∃ (ear : List V) (z : V),
                ear ≠ [] ∧ ear.Nodup ∧ (∀ w ∈ ear, w ∈ l) ∧ (∀ w ∈ ear, w ∉ S) ∧ z ∈ S ∧
                ear.head? = some start ∧ (ear ++ [z]).IsChain (G.deleteEdges {s(x, y)}).Adj := by
            intro l
            induction l with
            | nil => intro _ _ _ hh; exact absurd hh (by simp)
            | cons a r ihr =>
              intro start hnod hch hh haS ⟨s, hs_mem, hsS⟩
              rw [List.head?_cons] at hh
              have has : a = start := Option.some.inj hh
              subst has
              cases r with
              | nil =>
                rw [List.mem_singleton.mp hs_mem] at hsS
                exact absurd hsS haS
              | cons b r' =>
                rcases List.isChain_cons_cons.mp hch with ⟨hab, hbr'⟩
                by_cases hbS : b ∈ S
                · exact ⟨[a], b, List.cons_ne_nil _ _, List.nodup_singleton a,
                    fun w hw => by rw [List.mem_singleton.mp hw]; exact List.mem_cons_self,
                    fun w hw => by rw [List.mem_singleton.mp hw]; exact haS, hbS, rfl,
                    List.isChain_pair.mpr hab⟩
                · have hs_in : ∃ s' ∈ b :: r', s' ∈ S := by
                    rcases List.mem_cons.mp hs_mem with rfl | hsr
                    · exact absurd hsS haS
                    · exact ⟨s, hsr, hsS⟩
                  rcases ihr (List.nodup_cons.mp hnod).right hbr' rfl hbS hs_in with
                    ⟨ear, z, hear_ne, hear_nod, hear_sub, hear_out, hzS, hear_head, hear_ch⟩
                  have ha_not_ear : a ∉ ear := fun hae =>
                    (List.nodup_cons.mp hnod).left (hear_sub a hae)
                  refine ⟨a :: ear, z, List.cons_ne_nil _ _,
                    List.nodup_cons.mpr ⟨ha_not_ear, hear_nod⟩,
                    fun w hw => (List.mem_cons.mp hw).elim (fun h => h ▸ List.mem_cons_self)
                      (fun h => List.mem_cons_of_mem a (hear_sub w h)),
                    fun w hw => (List.mem_cons.mp hw).elim (fun h => h ▸ haS) (hear_out w),
                    hzS, rfl, ?_⟩
                  cases hear_eq : ear with
                  | nil => exact absurd hear_eq hear_ne
                  | cons b' r'' =>
                    rw [hear_eq, List.head?_cons] at hear_head
                    have hbb' : b' = b := Option.some.inj hear_head
                    subst hbb'
                    rw [hear_eq] at hear_ch
                    exact List.isChain_cons_cons.mpr ⟨hab, hear_ch⟩
          rcases htrunc hq_nod hq_ch hq_head hyS ⟨x, List.mem_of_getLast? hq_last, hxS⟩ with
            ⟨ear, z, h1, h2, _, h4, h5, h6, h7⟩
          exact ⟨ear, z, h1, h2, h4, h5, h6, h7⟩
        rcases hex_ear with ⟨ear, z, hear_ne, hear_nod, hear_out, hzS, hear_head, hear_ch⟩
        -- Define `S' := S ∪ ear.toFinset` and extend `DS` along the directed ear `x → ear → z`.
        let S' : Finset V := S ∪ ear.toFinset
        have hear_adj : ∀ a b : V, [a, b] <:+: ear ++ [z] → G.Adj a b ∧ s(a, b) ≠ s(x, y) := by
          intro a b hinf
          rcases hinf with ⟨l₁, l₂, heq⟩
          have hch' : (l₁ ++ a :: b :: l₂).IsChain (G.deleteEdges {s(x, y)}).Adj := by
            have h1 := hear_ch
            rw [← heq] at h1
            simpa only [List.append_assoc, List.cons_append, List.nil_append] using h1
          have hsub := (List.isChain_append.mp hch').right.left
          have hdel := (List.isChain_cons_cons.mp hsub).left
          rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hdel
          exact hdel
        have hEarStep_asym : ∀ a b : V,
            ((a = x ∧ b = y) ∨ [a, b] <:+: ear ++ [z]) →
            ¬ ((b = x ∧ a = y) ∨ [b, a] <:+: ear ++ [z]) := by
          intro a b h1 h2
          rcases h1 with ⟨rfl, rfl⟩ | hinf1 <;> rcases h2 with ⟨hbx, hay⟩ | hinf2
          · exact hyS (hbx ▸ hxS)
          · exact (hear_adj b a hinf2).right Sym2.eq_swap
          · subst hbx; subst hay
            exact (hear_adj a b hinf1).right Sym2.eq_swap
          · have hnod_ez : (ear ++ [z]).Nodup := by
              rw [List.nodup_append]
              exact ⟨hear_nod, List.nodup_singleton z, fun w hw t ht heq => by
                rw [List.mem_singleton.mp ht] at heq
                exact hear_out w hw (heq ▸ hzS)⟩
            rcases hinf1 with ⟨l₁, r₁, heq1⟩
            rcases hinf2 with ⟨l₂, r₂, heq2⟩
            have hget_infix : ∀ {p q : V} {l r : List V}, l ++ [p, q] ++ r = ear ++ [z] →
                (ear ++ [z])[l.length]? = some p ∧ (ear ++ [z])[l.length + 1]? = some q := by
              intro p q l r heq
              refine ⟨?_, ?_⟩
              · rw [← heq, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]; simp
              · rw [← heq, List.append_assoc, List.getElem?_append_right (Nat.le_succ _),
                  show l.length + 1 - l.length = 1 by omega]; simp
            obtain ⟨hget1a, hget1b⟩ := hget_infix heq1
            obtain ⟨hget2b, hget2a⟩ := hget_infix heq2
            have hidx_eq : ∀ {i j : ℕ} {w : V},
                (ear ++ [z])[i]? = some w → (ear ++ [z])[j]? = some w → i = j := by
              intro i j w hi hj
              have hi_lt : i < (ear ++ [z]).length := by
                by_contra hge
                rw [List.getElem?_eq_none (not_lt.mp hge)] at hi
                exact Option.some_ne_none w hi.symm
              have hj_lt : j < (ear ++ [z]).length := by
                by_contra hge
                rw [List.getElem?_eq_none (not_lt.mp hge)] at hj
                exact Option.some_ne_none w hj.symm
              rw [List.getElem?_eq_getElem hi_lt] at hi
              rw [List.getElem?_eq_getElem hj_lt] at hj
              have hval : (ear ++ [z])[i] = (ear ++ [z])[j] :=
                Option.some.inj (hi.trans hj.symm)
              exact congrArg Fin.val
                ((List.nodup_iff_injective_getElem.mp hnod_ez) (a₁ := ⟨i, hi_lt⟩) (a₂ := ⟨j, hj_lt⟩)
                  hval)
            have h1 := hidx_eq hget1a hget2a
            have h2 := hidx_eq hget1b hget2b
            omega
        let earStep : V → V → Prop := fun a b => (a = x ∧ b = y) ∨ [a, b] <:+: ear ++ [z]
        have hEarStep_not_both_S : ∀ a b : V, earStep a b → ¬ (a ∈ S ∧ b ∈ S) := by
          intro a b hab ⟨haS, hbS⟩
          rcases hab with ⟨rfl, rfl⟩ | ⟨l₁, l₂, heq⟩
          · exact hyS hbS
          · have ha_mem : a ∈ ear ++ [z] := by rw [← heq]; simp
            have hb_mem : b ∈ ear ++ [z] := by rw [← heq]; simp
            have haz : a = z := by
              rcases List.mem_append.mp ha_mem with h | h
              · exact absurd haS (hear_out a h)
              · exact List.mem_singleton.mp h
            have hbz : b = z := by
              rcases List.mem_append.mp hb_mem with h | h
              · exact absurd hbS (hear_out b h)
              · exact List.mem_singleton.mp h
            have hadj := (hear_adj a b ⟨l₁, l₂, heq⟩).left
            rw [haz, hbz] at hadj
            exact G.loopless.irrefl z hadj
        obtain ⟨enum⟩ := Fintype.truncEquivFin V
        let DS' : V → V → Prop := fun a b =>
          (a ∈ S ∧ b ∈ S ∧ DS a b) ∨
          earStep a b ∨
          (G.Adj a b ∧ ¬ (a ∈ S ∧ b ∈ S) ∧ ¬ earStep a b ∧ ¬ earStep b a ∧ enum a < enum b)
        have hS'_good : Good S' := by
          refine ⟨Finset.mem_union_left _ hv₀S, DS', ?_, ?_⟩
          · intro a ha b hb
            constructor
            · constructor
              · intro hab
                by_cases habS : a ∈ S ∧ b ∈ S
                · rcases (hDS_or a habS.left b habS.right).left.mp hab with h1 | h2
                  · exact Or.inl (Or.inl ⟨habS.left, habS.right, h1⟩)
                  · exact Or.inr (Or.inl ⟨habS.right, habS.left, h2⟩)
                · by_cases he1 : earStep a b
                  · exact Or.inl (Or.inr (Or.inl he1))
                  · by_cases he2 : earStep b a
                    · exact Or.inr (Or.inr (Or.inl he2))
                    · have hne : enum a ≠ enum b := fun h =>
                        G.ne_of_adj hab (enum.injective h)
                      rcases lt_or_gt_of_ne hne with hlt | hgt
                      · exact Or.inl (Or.inr (Or.inr ⟨hab, habS, he1, he2, hlt⟩))
                      · exact Or.inr (Or.inr (Or.inr
                          ⟨hab.symm, fun h => habS ⟨h.right, h.left⟩, he2, he1, hgt⟩))
              · rintro ((⟨haS, hbS, hD⟩ | he | ⟨hab, _⟩) | (⟨hbS, haS, hD⟩ | he | ⟨hba, _⟩))
                · exact (hDS_or a haS b hbS).left.mpr (Or.inl hD)
                · rcases he with ⟨rfl, rfl⟩ | hinf
                  · exact hxy
                  · exact (hear_adj a b hinf).left
                · exact hab
                · exact (hDS_or a haS b hbS).left.mpr (Or.inr hD)
                · rcases he with ⟨rfl, rfl⟩ | hinf
                  · exact hxy.symm
                  · exact (hear_adj b a hinf).left.symm
                · exact hba.symm
            · rintro ⟨(⟨haS, hbS, h1⟩ | h1 | ⟨_, hnotS1, hne1, hne2, hlt1⟩),
                (⟨hbS', haS', h2⟩ | h2 | ⟨_, hnotS2, hne3, hne4, hlt2⟩)⟩
              · exact (hDS_or a haS b hbS).right ⟨h1, h2⟩
              · exact hEarStep_not_both_S b a h2 ⟨hbS, haS⟩
              · exact hnotS2 ⟨hbS, haS⟩
              · exact hEarStep_not_both_S a b h1 ⟨haS', hbS'⟩
              · exact hEarStep_asym a b h1 h2
              · exact hne4 h1
              · exact hnotS1 ⟨haS', hbS'⟩
              · exact hne2 h2
              · exact lt_asymm hlt1 hlt2
          · let step' : V → V → Prop := fun a b => a ∈ S' ∧ b ∈ S' ∧ DS' a b
            have hS_to_S : ∀ a ∈ S, ∀ b ∈ S, Relation.ReflTransGen step' a b := by
              intro a ha b hb
              exact Relation.ReflTransGen.mono (fun _ _ h =>
                ⟨Finset.mem_union_left _ h.left, Finset.mem_union_left _ h.right.left,
                  Or.inl h⟩) a b (hDS_strong a ha b hb)
            have hear_step_in : (ear ++ [z]).IsChain step' := by
              have haux : ∀ {l₁ l₂ : List V}, l₁ ++ l₂ = ear ++ [z] → l₂.IsChain step' := by
                intro l₁ l₂
                induction l₂ generalizing l₁ with
                | nil => intro _; exact List.isChain_nil
                | cons a r ihr =>
                  intro heq
                  cases r with
                  | nil => exact List.isChain_singleton a
                  | cons b r' =>
                    have hinf : [a, b] <:+: ear ++ [z] := ⟨l₁, r', by
                      simpa only [List.append_assoc, List.cons_append, List.nil_append] using heq⟩
                    have haS' : a ∈ S' := by
                      have ha_m : a ∈ ear ++ [z] := by rw [← heq]; simp
                      rcases List.mem_append.mp ha_m with h | h
                      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr h)
                      · rw [List.mem_singleton.mp h]; exact Finset.mem_union_left _ hzS
                    have hbS' : b ∈ S' := by
                      have hb_m : b ∈ ear ++ [z] := by rw [← heq]; simp
                      rcases List.mem_append.mp hb_m with h | h
                      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr h)
                      · rw [List.mem_singleton.mp h]; exact Finset.mem_union_left _ hzS
                    refine List.isChain_cons_cons.mpr ⟨⟨haS', hbS', Or.inr (Or.inl (Or.inr hinf))⟩,
                      ihr (l₁ := l₁ ++ [a]) (by
                        simpa only [List.append_assoc, List.singleton_append] using heq)⟩
              exact haux (List.nil_append _)
            have hx_to_y : step' x y :=
              ⟨Finset.mem_union_left _ hxS,
                Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_of_head? hear_head)),
                Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))⟩
            have hreach_from_x : ∀ w ∈ S', Relation.ReflTransGen step' x w := by
              intro w hw
              rcases Finset.mem_union.mp hw with hwS | hwear
              · exact hS_to_S x hxS w hwS
              · have hwm : w ∈ ear ++ [z] :=
                  List.mem_append_left [z] (List.mem_toFinset.mp hwear)
                obtain ⟨l₁, l₂, heq⟩ := List.append_of_mem hwm
                have hpref_ch : (l₁ ++ [w]).IsChain step' := by
                  have h1 : ((l₁ ++ [w]) ++ l₂).IsChain step' := by
                    simpa only [List.append_assoc, List.singleton_append] using heq ▸ hear_step_in
                  exact (List.isChain_append.mp h1).left
                have hpref_head : (l₁ ++ [w]).head? = some y := by
                  have hh : (ear ++ [z]).head? = some y := by
                    cases hear_eq : ear with
                    | nil => exact absurd hear_eq hear_ne
                    | cons _ _ =>
                      rw [hear_eq] at hear_head
                      simpa only [List.cons_append, List.head?_cons] using hear_head
                  rw [heq] at hh
                  cases l₁ with
                  | nil => simpa only [List.nil_append, List.head?_cons] using hh
                  | cons p q => simpa only [List.cons_append, List.head?_cons] using hh
                have hpref_ne : l₁ ++ [w] ≠ [] := by simp
                have hpref_h : (l₁ ++ [w]).head hpref_ne = y :=
                  Option.some.inj ((List.head?_eq_some_head hpref_ne).symm.trans hpref_head)
                have hpref_l : (l₁ ++ [w]).getLast hpref_ne = w := List.getLast_concat
                have hrt := List.relationReflTransGen_of_exists_isChain
                  (l₁ ++ [w]) hpref_ch hpref_ne
                rw [hpref_h, hpref_l] at hrt
                exact Relation.ReflTransGen.head hx_to_y hrt
            have hreach_to_z : ∀ w ∈ S', Relation.ReflTransGen step' w z := by
              intro w hw
              rcases Finset.mem_union.mp hw with hwS | hwear
              · exact hS_to_S w hwS z hzS
              · have hwm : w ∈ ear ++ [z] :=
                  List.mem_append_left [z] (List.mem_toFinset.mp hwear)
                obtain ⟨l₁, l₂, heq⟩ := List.append_of_mem hwm
                have hsuf_ch : (w :: l₂).IsChain step' :=
                  (List.isChain_append.mp (heq ▸ hear_step_in)).right.left
                have hsuf_last : (w :: l₂).getLast? = some z := by
                  have hl : (ear ++ [z]).getLast? = some z := by simp
                  rw [heq, List.getLast?_append_of_ne_nil l₁ (List.cons_ne_nil _ _)] at hl
                  exact hl
                exact List.relationReflTransGen_of_exists_isChain_cons l₂ hsuf_ch
                  (Option.some.inj
                    ((List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)).symm.trans hsuf_last))
            intro a ha b hb
            exact (hreach_to_z a ha).trans ((hS_to_S z hzS x hxS).trans (hreach_from_x b hb))
        have hS'_mem : S' ∈ Goods :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ S'), hS'_good⟩
        have hle := hS_max S' hS'_mem
        have hlt : S.card < S'.card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.subset_union_left, fun heq => hyS ?_⟩)
          rw [heq]
          exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_of_head? hear_head))
        omega
    · refine ⟨fun _ _ => False, ?_, fun u => hemp.elim u⟩
      exact ⟨fun u => hemp.elim u, fun u => hemp.elim u⟩

/-! ### 4. Gallai (1959) twin identities, Kőnig–Egerváry, Kőnig `Δ`-edge-coloring, & Birkhoff -/

/-- An edge cover finset of edges of `G` incident to every vertex of `V`. -/
@[expose] def IsFinsetEdgeCover {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset (Sym2 V)) : Prop :=
  F ⊆ G.edgeFinset ∧ ∀ v : V, ∃ e ∈ F, v ∈ e

instance instDecidableIsFinsetEdgeCover {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset (Sym2 V)) :
    Decidable (IsFinsetEdgeCover G F) := by
  unfold IsFinsetEdgeCover; infer_instance

/-- Minimum edge-cover number `ρ(G)` of a finite simple graph (returns the fallback
`G.edgeFinset.card` when `G` has isolated vertices; all public theorems guard
`∀ v, 1 ≤ G.degree v`). -/
def minEdgeCoverCard {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (G.edgeFinset.powerset.filter (IsFinsetEdgeCover G)).fold min
    G.edgeFinset.card Finset.card

/-- Attainment and extremality of `minEdgeCoverCard G` when `G` is isolate-free. -/
theorem minEdgeCoverCard_spec {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, 1 ≤ G.degree v) :
    (∃ F : Finset (Sym2 V), IsFinsetEdgeCover G F ∧ F.card = minEdgeCoverCard G) ∧
      ∀ F : Finset (Sym2 V), IsFinsetEdgeCover G F → minEdgeCoverCard G ≤ F.card := by
  have hcov_all : IsFinsetEdgeCover G G.edgeFinset := by
    refine ⟨Finset.Subset.rfl, fun v => ?_⟩
    have hpos : 0 < (G.neighborFinset v).card := by
      have hv := hdeg v
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at hv
      exact hv
    rcases Finset.card_pos.mp hpos with ⟨w, hw⟩
    have hvw : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp hw
    exact ⟨s(v, w), SimpleGraph.mem_edgeFinset.mpr hvw, Sym2.mem_mk_left v w⟩
  let Fs := G.edgeFinset.powerset.filter (IsFinsetEdgeCover G)
  have hFall : G.edgeFinset ∈ Fs :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hcov_all⟩
  obtain ⟨F, hFF, hFmin⟩ := Finset.exists_min_image Fs Finset.card ⟨G.edgeFinset, hFall⟩
  have hFeq : F.card = minEdgeCoverCard G := le_antisymm
    ((Finset.le_fold_min _).mpr ⟨hFmin G.edgeFinset hFall, hFmin⟩)
    ((Finset.fold_min_le _).mpr (Or.inr ⟨F, hFF, le_rfl⟩))
  refine ⟨⟨F, (Finset.mem_filter.mp hFF).right, hFeq⟩, fun F' hF' => ?_⟩
  exact (Finset.fold_min_le _).mpr (Or.inr ⟨F',
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hF'.left, hF'⟩, le_rfl⟩)

private def IsFinsetMatching {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset (Sym2 V)) : Prop :=
  M ⊆ G.edgeFinset ∧ ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : V, ¬ (v ∈ e₁ ∧ v ∈ e₂)

private theorem isFinsetMatching_to_subgraph {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {M : Finset (Sym2 V)}
    (hM : IsFinsetMatching G M) :
    ∃ H : G.Subgraph, H.IsMatching ∧ H.edgeSet.ncard = M.card := by
  let H : G.Subgraph :=
    { verts := {v : V | ∃ e ∈ M, v ∈ e}
      Adj := fun u v => s(u, v) ∈ M
      adj_sub := fun h => SimpleGraph.mem_edgeFinset.mp (hM.left h)
      edge_vert := fun h => ⟨_, h, Sym2.mem_mk_left _ _⟩
      symm := ⟨fun _ _ h => Sym2.eq_swap ▸ h⟩ }
  have hH_edges : H.edgeSet = (M : Set (Sym2 V)) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.Subgraph.mem_edgeSet, Finset.mem_coe, H]
  have hH_mat : H.IsMatching := by
    rintro v ⟨e, heM, hve⟩
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
    refine ⟨w, heM, fun w' hvw' => ?_⟩
    by_contra hne
    have he_ne : s(v, w') ≠ s(v, w) := by
      intro heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, hww'⟩ | ⟨hvw1, _⟩
      · exact hne hww'
      · exact G.loopless.irrefl v (hvw1 ▸ SimpleGraph.mem_edgeFinset.mp (hM.left heM))
    exact hM.right s(v, w') hvw' s(v, w) heM he_ne v
      ⟨Sym2.mem_mk_left v w', Sym2.mem_mk_left v w⟩
  exact ⟨H, hH_mat, by rw [hH_edges, Set.ncard_coe_finset]⟩

private theorem subgraph_to_isFinsetMatching {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : G.Subgraph} (hH : H.IsMatching) :
    ∃ M : Finset (Sym2 V), IsFinsetMatching G M ∧ M.card = H.edgeSet.ncard := by
  classical
  let M : Finset (Sym2 V) := (Set.toFinite H.edgeSet).toFinset
  have hM_mem : ∀ e : Sym2 V, e ∈ M ↔ e ∈ H.edgeSet := fun e => Set.Finite.mem_toFinset _
  refine ⟨M, ⟨fun e he => ?_, fun e₁ h₁ e₂ h₂ hne v ⟨hv₁, hv₂⟩ => ?_⟩, ?_⟩
  · exact SimpleGraph.mem_edgeFinset.mpr (H.edgeSet_subset ((hM_mem e).mp he))
  · obtain ⟨w₁, rfl⟩ := Sym2.mem_iff_exists.mp hv₁
    obtain ⟨w₂, rfl⟩ := Sym2.mem_iff_exists.mp hv₂
    have hadj₁ : H.Adj v w₁ := (hM_mem _).mp h₁
    have hadj₂ : H.Adj v w₂ := (hM_mem _).mp h₂
    rcases hH (H.edge_vert hadj₁) with ⟨w, _, huniq⟩
    have hw12 : w₁ = w₂ := (huniq w₁ hadj₁).trans (huniq w₂ hadj₂).symm
    exact hne (hw12 ▸ rfl)
  · rw [← Set.ncard_coe_finset]
    congr 1
    ext e
    exact hM_mem e

/-- **Gallai's first identity (1959):** on every finite simple graph `G`,
`α(G) + τ(G) = |V|`. -/
theorem gallai_indepNum_add_vertexCoverNum {V : Type u} [Fintype V] (G : SimpleGraph V) :
    (G.indepNum : ℕ∞) + G.vertexCoverNum = (Fintype.card V : ℕ∞) := by
  classical
  rcases G.exists_isNIndepSet_indepNum with ⟨S, hS⟩
  rcases G.vertexCoverNum_exists with ⟨C, hCcard, hC⟩
  have hScard : S.card = G.indepNum := hS.card_eq
  have hS_vc : G.IsVertexCover (S : Set V)ᶜ :=
    G.isIndepSet_compl_iff_isVertexCover.mp (by rw [compl_compl]; exact hS.isIndepSet)
  have hle1 : (G.indepNum : ℕ∞) + G.vertexCoverNum ≤ (Fintype.card V : ℕ∞) := by
    have h1 : G.vertexCoverNum ≤ ((S : Set V)ᶜ).encard := hS_vc.vertexCoverNum_le
    have h2 : ((S : Set V)ᶜ).encard = ((Finset.univ \ S).card : ℕ∞) := by
      rw [← Set.encard_coe_eq_coe_finsetCard]
      congr 1
      ext v
      simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and]
    have h3 : S.card + (Finset.univ \ S).card = Fintype.card V := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
      have hle : S.card ≤ Fintype.card V := Finset.card_le_univ S
      omega
    calc (G.indepNum : ℕ∞) + G.vertexCoverNum
        ≤ (G.indepNum : ℕ∞) + ((Finset.univ \ S).card : ℕ∞) := by
          gcongr
          exact h2 ▸ h1
      _ = ((S.card + (Finset.univ \ S).card : ℕ) : ℕ∞) := by rw [Nat.cast_add, hScard]
      _ = (Fintype.card V : ℕ∞) := by rw [h3]
  have hle2 : (Fintype.card V : ℕ∞) ≤ (G.indepNum : ℕ∞) + G.vertexCoverNum := by
    let Cf : Finset V := (Set.toFinite C).toFinset
    have hCf_coe : (Cf : Set V) = C := Set.Finite.coe_toFinset _
    have hI_ind : G.IsIndepSet ((Finset.univ \ Cf : Finset V) : Set V) := by
      have heq : ((Finset.univ \ Cf : Finset V) : Set V) = Cᶜ := by
        ext v
        simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Set.mem_compl_iff, Cf, Set.Finite.mem_toFinset]
      rw [heq]
      exact G.isIndepSet_compl_iff_isVertexCover.mpr hC
    have hI_le : (Finset.univ \ Cf).card ≤ G.indepNum := hI_ind.card_le_indepNum
    have hsum : (Finset.univ \ Cf).card + Cf.card = Fintype.card V := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ Cf), Finset.card_univ]
      have hle : Cf.card ≤ Fintype.card V := Finset.card_le_univ Cf
      omega
    have hCf_enc : (Cf.card : ℕ∞) = G.vertexCoverNum := by
      rw [← Set.encard_coe_eq_coe_finsetCard, hCf_coe, hCcard]
    calc (Fintype.card V : ℕ∞)
        = (((Finset.univ \ Cf).card + Cf.card : ℕ) : ℕ∞) := by rw [hsum]
      _ = ((Finset.univ \ Cf).card : ℕ∞) + (Cf.card : ℕ∞) := Nat.cast_add _ _
      _ ≤ (G.indepNum : ℕ∞) + G.vertexCoverNum := by
          rw [hCf_enc]
          gcongr
  exact le_antisymm hle1 hle2

/-- **Gallai's second identity (1959):** on every isolate-free finite simple graph `G`,
`ν(G) + ρ(G) = |V|` for any maximum matching `M` of `G`. -/
theorem gallai_maxMatch_add_minEdgeCoverCard {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, 1 ≤ G.degree v)
    {Msub : G.Subgraph} (hMsub : IsMaximumMatching Msub) :
    Msub.edgeSet.ncard + minEdgeCoverCard G = Fintype.card V := by
  classical
  have hspec := minEdgeCoverCard_spec G hdeg
  rcases hspec.left with ⟨F, hF, hFcard⟩
  -- Upper bound: `minEdgeCoverCard G ≤ |V| - ν(G)` by adding 1 edge per unmatched vertex.
  have hle1 : Msub.edgeSet.ncard + minEdgeCoverCard G ≤ Fintype.card V := by
    let M : Finset (Sym2 V) := (Set.toFinite Msub.edgeSet).toFinset
    let covM : Finset V := (Set.toFinite Msub.verts).toFinset
    let unM : Finset V := Finset.univ \ covM
    have hM_card : M.card = Msub.edgeSet.ncard := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    have hcovM_card : covM.card = 2 * Msub.edgeSet.ncard := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, hMsub.isMatching.ncard_verts_eq_two_mul]
    have hM_sub : M ⊆ G.edgeFinset := fun e he =>
      SimpleGraph.mem_edgeFinset.mpr (Msub.edgeSet_subset ((Set.Finite.mem_toFinset _).mp he))
    have hpick : ∀ v : V, ∃ e ∈ G.edgeFinset, v ∈ e := by
      intro v
      have hpos : 0 < (G.neighborFinset v).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg v
      rcases Finset.card_pos.mp hpos with ⟨w, hw⟩
      exact ⟨s(v, w), SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_neighborFinset G v w).mp hw),
        Sym2.mem_mk_left v w⟩
    let edgeOf : V → Sym2 V := fun v => (hpick v).choose
    let F' : Finset (Sym2 V) := M ∪ unM.image edgeOf
    have hF'_cov : IsFinsetEdgeCover G F' := by
      refine ⟨Finset.union_subset hM_sub ?_, fun v => ?_⟩
      · intro e he
        rcases Finset.mem_image.mp he with ⟨w, _, rfl⟩
        exact (hpick w).choose_spec.left
      · by_cases hv : v ∈ covM
        · have hv' : v ∈ Msub.verts := (Set.Finite.mem_toFinset _).mp hv
          rcases hMsub.isMatching hv' with ⟨w, hvw, _⟩
          have heM : s(v, w) ∈ M := (Set.Finite.mem_toFinset _).mpr hvw
          exact ⟨s(v, w), Finset.mem_union_left _ heM, Sym2.mem_mk_left v w⟩
        · exact ⟨edgeOf v, Finset.mem_union_right _
            (Finset.mem_image_of_mem edgeOf (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)),
            (hpick v).choose_spec.right⟩
    have hF'_le := hspec.right F' hF'_cov
    have hcard_F' : F'.card ≤ M.card + unM.card :=
      le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_image_le _)
    have hunM_card : unM.card = Fintype.card V - 2 * Msub.edgeSet.ncard := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ covM), Finset.card_univ, hcovM_card]
    have h2M : 2 * Msub.edgeSet.ncard ≤ Fintype.card V := by
      rw [← hcovM_card]; exact Finset.card_le_univ covM
    omega
  -- Lower bound: a minimum edge cover `F` is a vertex-disjoint union of stars, giving a matching
  -- of size `≥ |V| - |F|`.
  have hle2 : Fintype.card V ≤ Msub.edgeSet.ncard + minEdgeCoverCard G := by
    have hstar_prop : ∀ e ∈ F, ∃ v ∈ e, ∀ e' ∈ F, v ∈ e' → e' = e := by
      intro e heF
      induction e using Sym2.ind with
      | _ u v =>
        by_contra hnone
        push Not at hnone
        rcases hnone u (Sym2.mem_mk_left u v) with ⟨e₁, he₁F, hue₁, he₁ne⟩
        rcases hnone v (Sym2.mem_mk_right u v) with ⟨e₂, he₂F, hve₂, he₂ne⟩
        have herase_cov : IsFinsetEdgeCover G (F.erase s(u, v)) := by
          refine ⟨Finset.Subset.trans (Finset.erase_subset _ _) hF.left, fun w => ?_⟩
          rcases hF.right w with ⟨f, hfF, hwf⟩
          by_cases hfe : f = s(u, v)
          · subst hfe
            rcases Sym2.mem_iff.mp hwf with rfl | rfl
            · exact ⟨e₁, Finset.mem_erase.mpr ⟨he₁ne, he₁F⟩, hue₁⟩
            · exact ⟨e₂, Finset.mem_erase.mpr ⟨he₂ne, he₂F⟩, hve₂⟩
          · exact ⟨f, Finset.mem_erase.mpr ⟨hfe, hfF⟩, hwf⟩
        have hle := hspec.right _ herase_cov
        rw [Finset.card_erase_of_mem heF, hFcard] at hle
        have hpos : 0 < F.card := Finset.card_pos.mpr ⟨s(u, v), heF⟩
        omega
    have hstar_induct : ∀ n : ℕ, ∀ H : Finset (Sym2 V), H.card = n →
        H ⊆ G.edgeFinset → (∀ e ∈ H, ∃ v ∈ e, ∀ e' ∈ H, v ∈ e' → e' = e) →
        ∃ M' ⊆ H, IsFinsetMatching G M' ∧
          (Finset.univ.filter fun w : V => ∃ e ∈ H, w ∈ e).card ≤ H.card + M'.card := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro H hHcard hHG hHstar
        by_cases hHemp : H = ∅
        · subst hHemp; exact ⟨∅, Finset.Subset.rfl, ⟨Finset.empty_subset _, fun _ h =>
            absurd h (Finset.notMem_empty _)⟩, by simp⟩
        · obtain ⟨e₀, he₀H⟩ := Finset.ne_empty_iff_nonempty.mp hHemp
          rcases hHstar e₀ he₀H with ⟨u, hue₀, hu_uniq⟩
          obtain ⟨v, he₀_eq⟩ := Sym2.mem_iff_exists.mp hue₀
          subst he₀_eq
          set star : Finset (Sym2 V) := H.filter fun e => v ∈ e
          have he₀_star : s(u, v) ∈ star :=
            Finset.mem_filter.mpr ⟨he₀H, Sym2.mem_mk_right u v⟩
          set H' : Finset (Sym2 V) := H \ star
          have hH'_lt : H'.card < n := by
            have hstar_sub : star ⊆ H := Finset.filter_subset _ _
            rw [← hHcard, Finset.card_sdiff_of_subset hstar_sub]
            have hpos : 0 < star.card := Finset.card_pos.mpr ⟨s(u, v), he₀_star⟩
            have hle : star.card ≤ H.card := Finset.card_le_card hstar_sub
            omega
          have hH'_star : ∀ e ∈ H', ∃ w ∈ e, ∀ e' ∈ H', w ∈ e' → e' = e := by
            intro e he
            rcases hHstar e (Finset.mem_sdiff.mp he).left with ⟨w, hwe, hw_uniq⟩
            exact ⟨w, hwe, fun e' he' hwe' => hw_uniq e' (Finset.mem_sdiff.mp he').left hwe'⟩
          rcases ih H'.card hH'_lt H' rfl (Finset.Subset.trans Finset.sdiff_subset hHG) hH'_star
            with ⟨M', hM'H', hM'mat, hM'bound⟩
          have he₀_notM' : s(u, v) ∉ M' := fun h =>
            (Finset.mem_sdiff.mp (hM'H' h)).right he₀_star
          have hM_valid : IsFinsetMatching G (insert s(u, v) M') := by
            refine ⟨Finset.insert_subset (hHG he₀H) hM'mat.left, ?_⟩
            intro e₁ h₁ e₂ h₂ hne w ⟨hw₁, hw₂⟩
            rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
              rcases Finset.mem_insert.mp h₂ with rfl | h₂'
            · exact hne rfl
            · have he₂H' := hM'H' h₂'
              rcases Sym2.mem_iff.mp hw₁ with rfl | rfl
              · exact hne (hu_uniq e₂ (Finset.mem_sdiff.mp he₂H').left hw₂).symm
              · exact (Finset.mem_sdiff.mp he₂H').right
                  (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp he₂H').left, hw₂⟩)
            · have he₁H' := hM'H' h₁'
              rcases Sym2.mem_iff.mp hw₂ with rfl | rfl
              · exact hne (hu_uniq e₁ (Finset.mem_sdiff.mp he₁H').left hw₁)
              · exact (Finset.mem_sdiff.mp he₁H').right
                  (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp he₁H').left, hw₁⟩)
            · exact hM'mat.right e₁ h₁' e₂ h₂' hne w ⟨hw₁, hw₂⟩
          -- Every vertex covered by `star` is either `v` or the other endpoint of some `e ∈ star`.
          let covStar : Finset V := Finset.univ.filter fun w : V => ∃ e ∈ star, w ∈ e
          have hcovStar_card : covStar.card ≤ star.card + 1 := by
            have hother : ∀ e ∈ star, ∃ w : V, e = s(v, w) := fun e he =>
              Sym2.mem_iff_exists.mp (Finset.mem_filter.mp he).right
            let otherOf : Sym2 V → V := fun e =>
              if he : e ∈ star then (hother e he).choose else v
            have hsub : covStar ⊆ insert v (star.image otherOf) := by
              intro w hw
              rcases (Finset.mem_filter.mp hw).right with ⟨e, he_star, hwe⟩
              by_cases hwv : w = v
              · rw [hwv]; exact Finset.mem_insert_self v _
              · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨e, he_star, ?_⟩)
                simp only [otherOf, he_star, ↓reduceDIte]
                have heq := (hother e he_star).choose_spec
                rw [heq, Sym2.mem_iff] at hwe
                rcases hwe with rfl | rfl
                · exact absurd rfl hwv
                · rfl
            calc covStar.card ≤ (insert v (star.image otherOf)).card := Finset.card_le_card hsub
              _ ≤ (star.image otherOf).card + 1 := Finset.card_insert_le _ _
              _ ≤ star.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
          have hcov_sub : (Finset.univ.filter fun w : V => ∃ e ∈ H, w ∈ e) ⊆
              (Finset.univ.filter fun w : V => ∃ e ∈ H', w ∈ e) ∪ covStar := by
            intro w hw
            rcases (Finset.mem_filter.mp hw).right with ⟨e, heH, hwe⟩
            by_cases hes : e ∈ star
            · exact Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_univ w, e, hes, hwe⟩)
            · exact Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨Finset.mem_univ w, e, Finset.mem_sdiff.mpr ⟨heH, hes⟩, hwe⟩)
          have hcard_H : H.card = H'.card + star.card := by
            have hstar_sub : star ⊆ H := Finset.filter_subset _ _
            rw [Finset.card_sdiff_of_subset hstar_sub]
            have hle : star.card ≤ H.card := Finset.card_le_card hstar_sub
            omega
          refine ⟨insert s(u, v) M', Finset.insert_subset he₀H
            (Finset.Subset.trans hM'H' Finset.sdiff_subset), hM_valid, ?_⟩
          have h1 := Finset.card_le_card hcov_sub
          have h2 := Finset.card_union_le (Finset.univ.filter fun w : V => ∃ e ∈ H', w ∈ e) covStar
          rw [Finset.card_insert_of_notMem he₀_notM', hcard_H]
          omega
    rcases hstar_induct F.card F rfl hF.left hstar_prop with ⟨M', _, hM'mat, hM'bound⟩
    have hcovF : (Finset.univ.filter fun w : V => ∃ e ∈ F, w ∈ e) = Finset.univ := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hF.right w
    rw [hcovF, Finset.card_univ, hFcard] at hM'bound
    rcases isFinsetMatching_to_subgraph hM'mat with ⟨H', hH', hH'card⟩
    have hM'le : M'.card ≤ Msub.edgeSet.ncard := by
      rw [← hH'card]
      exact (SimpleGraph.Subgraph.isMaximumMatching_iff_ncard.mp hMsub).right H' hH'
    omega
  omega

/-- **Kőnig–Egerváry bipartite duality (1931):** on every finite bipartite simple graph `G`,
every maximum matching `M` satisfies `ν(G) = τ(G)` (derived via
`Cslib.Algorithms.Lean.MaxFlow.exists_maxMatching_eq_minVertexCover`), and when isolate-free
`α(G) = ρ(G)`. -/
theorem konig_egervary_bipartite_duality {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hbip : G.IsBipartite)
    {M : G.Subgraph} (hM : IsMaximumMatching M) :
    (M.edgeSet.ncard : ℕ∞) = G.vertexCoverNum ∧
      ((∀ v : V, 1 ≤ G.degree v) → G.indepNum = minEdgeCoverCard G) := by
  have hmain : (M.edgeSet.ncard : ℕ∞) = G.vertexCoverNum := by
    refine le_antisymm ?_ ?_
    · -- `ν ≤ τ`: every vertex cover `C` hits every edge of `M` at distinct vertices.
      rcases subgraph_to_isFinsetMatching hM.isMatching with ⟨Mf, hMf, hMfcard⟩
      rcases G.vertexCoverNum_exists with ⟨C, hCcard, hC⟩
      classical
      let Cf : Finset V := (Set.toFinite C).toFinset
      have hCf_mem : ∀ v : V, v ∈ Cf ↔ v ∈ C := fun v => Set.Finite.mem_toFinset _
      have hhit : ∀ e ∈ Mf, ∃ v ∈ Cf, v ∈ e := by
        intro e heM
        have heG := SimpleGraph.mem_edgeFinset.mp (hMf.left heM)
        induction e using Sym2.ind with
        | _ u v =>
          rcases hC heG with hu | hv
          · exact ⟨u, (hCf_mem u).mpr hu, Sym2.mem_mk_left u v⟩
          · exact ⟨v, (hCf_mem v).mpr hv, Sym2.mem_mk_right u v⟩
      let f : {e : Sym2 V // e ∈ Mf} → {v : V // v ∈ Cf} := fun e =>
        ⟨(hhit e.val e.property).choose, (hhit e.val e.property).choose_spec.left⟩
      have hf_inj : Function.Injective f := by
        intro e₁ e₂ heq
        by_contra hne
        have hval : (hhit e₁.val e₁.property).choose = (hhit e₂.val e₂.property).choose :=
          congrArg Subtype.val heq
        exact hMf.right e₁.val e₁.property e₂.val e₂.property (fun h => hne (Subtype.ext h))
          (hhit e₁.val e₁.property).choose ⟨(hhit e₁.val e₁.property).choose_spec.right,
            hval ▸ (hhit e₂.val e₂.property).choose_spec.right⟩
      have hcard_le : Mf.card ≤ Cf.card := by
        rw [← Fintype.card_coe Mf, ← Fintype.card_coe Cf]
        exact Fintype.card_le_of_injective f hf_inj
      have hCf_enc : (Cf.card : ℕ∞) = G.vertexCoverNum := by
        rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset, hCcard]
      rw [← hMfcard, ← hCf_enc]
      exact Nat.cast_le.mpr hcard_le
    · -- `τ ≤ ν`: reduce bipartite `G` to `MaxFlow.exists_maxMatching_eq_minVertexCover`.
      rcases hbip with ⟨col⟩
      classical
      let L := {v : V // col v = 0}
      let R := {v : V // col v = 1}
      let B : L × R → Bool := fun p => decide (G.Adj p.fst.val p.snd.val)
      obtain ⟨Mb, Cb, hMb, hCb, hMbCb⟩ :=
        Cslib.Algorithms.Lean.MaxFlow.exists_maxMatching_eq_minVertexCover B
      have h0ne1 : ∀ (u : L) (v : R), u.val ≠ v.val := fun u v heq => by
        have h0 := u.property
        have h1 := v.property
        rw [heq] at h0
        rw [h0] at h1
        exact absurd h1 (by decide)
      -- Transport `Mb` to a matching finset `Mf` of `G`.
      let toEdge : L × R → Sym2 V := fun p => s(p.fst.val, p.snd.val)
      have htoEdge_inj : Function.Injective toEdge := by
        rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨hu, hv⟩ | ⟨huv, _⟩
        · exact Prod.ext (Subtype.ext hu) (Subtype.ext hv)
        · exact absurd huv (h0ne1 u₁ v₂)
      let Mf : Finset (Sym2 V) := Mb.image toEdge
      have hMf_mat : IsFinsetMatching G Mf := by
        refine ⟨fun e he => ?_, fun e₁ h₁ e₂ h₂ hne w ⟨hw₁, hw₂⟩ => ?_⟩
        · rcases Finset.mem_image.mp he with ⟨⟨u, v⟩, hp, rfl⟩
          exact SimpleGraph.mem_edgeFinset.mpr (of_decide_eq_true (hMb.left.left (u, v) hp))
        · rcases Finset.mem_image.mp h₁ with ⟨⟨u₁, v₁⟩, hp₁, rfl⟩
          rcases Finset.mem_image.mp h₂ with ⟨⟨u₂, v₂⟩, hp₂, rfl⟩
          rcases Sym2.mem_iff.mp hw₁ with rfl | rfl <;>
            rcases Sym2.mem_iff.mp hw₂ with h | h
          · have hu : u₁ = u₂ := Subtype.ext h
            subst hu
            have hv : v₁ = v₂ := hMb.left.right.left u₁ v₁ v₂ hp₁ hp₂
            exact hne (hv ▸ rfl)
          · exact h0ne1 u₁ v₂ h
          · exact h0ne1 u₂ v₁ h.symm
          · have hv : v₁ = v₂ := Subtype.ext h
            subst hv
            have hu : u₁ = u₂ := hMb.left.right.right u₁ u₂ v₁ hp₁ hp₂
            exact hne (hu ▸ rfl)
      have hMb_le : Mb.card ≤ M.edgeSet.ncard := by
        rcases isFinsetMatching_to_subgraph hMf_mat with ⟨H', hH', hH'card⟩
        have hle := (SimpleGraph.Subgraph.isMaximumMatching_iff_ncard.mp hM).right H' hH'
        rw [hH'card, Finset.card_image_of_injective Mb htoEdge_inj] at hle
        exact hle
      -- Transport `Cb` to a vertex cover `C` of `G` with `C.card = Cb.size`.
      let C : Finset V := Cb.left.image Subtype.val ∪ Cb.right.image Subtype.val
      have hC_disj : Disjoint (Cb.left.image Subtype.val) (Cb.right.image Subtype.val) := by
        rw [Finset.disjoint_left]
        intro x hxL hxR
        rcases Finset.mem_image.mp hxL with ⟨u, _, rfl⟩
        rcases Finset.mem_image.mp hxR with ⟨v, _, huv⟩
        exact h0ne1 u v huv.symm
      have hC_card : C.card = Cb.size := by
        rw [Finset.card_union_of_disjoint hC_disj,
          Finset.card_image_of_injective _ Subtype.val_injective,
          Finset.card_image_of_injective _ Subtype.val_injective]
        rfl
      have hC_vc : G.IsVertexCover (C : Set V) := by
        have hcol01 : ∀ z : V, col z = 0 ∨ col z = 1 := fun z => by
          have := (col z).isLt
          rcases (by omega : (col z).val = 0 ∨ (col z).val = 1) with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext h)
        have hcov_lr : ∀ a b : V, col a = 0 → col b = 1 → G.Adj a b →
            a ∈ (C : Set V) ∨ b ∈ (C : Set V) := fun a b ha0 hb1 hab => by
          rcases hCb.left ⟨a, ha0⟩ ⟨b, hb1⟩ (decide_eq_true hab) with haC | hbC
          · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨⟨a, ha0⟩, haC, rfl⟩)))
          · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨⟨b, hb1⟩, hbC, rfl⟩)))
        intro x y hxy
        have hcol_ne : col x ≠ col y := col.valid hxy
        rcases hcol01 x with hx0 | hx1 <;> rcases hcol01 y with hy0 | hy1
        · exact absurd (hx0.trans hy0.symm) hcol_ne
        · exact hcov_lr x y hx0 hy1 hxy
        · exact (hcov_lr y x hy0 hx1 hxy.symm).symm
        · exact absurd (hx1.trans hy1.symm) hcol_ne
      calc G.vertexCoverNum
          ≤ (C : Set V).encard := hC_vc.vertexCoverNum_le
        _ = (C.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard C
        _ = (Mb.card : ℕ∞) := by rw [hC_card, hMbCb]
        _ ≤ (M.edgeSet.ncard : ℕ∞) := Nat.cast_le.mpr hMb_le
  refine ⟨hmain, fun hdeg => ?_⟩
  have hg1 := gallai_indepNum_add_vertexCoverNum G
  have hg2 := gallai_maxMatch_add_minEdgeCoverCard G hdeg hM
  rw [← hmain, ← Nat.cast_add, ← hg2] at hg1
  have hnat : G.indepNum + M.edgeSet.ncard = M.edgeSet.ncard + minEdgeCoverCard G :=
    Nat.cast_injective hg1
  omega

/-- **Kőnig's exact bipartite edge-coloring theorem (1916):** every finite bipartite simple graph
`G` has `G.lineGraph.Colorable G.maxDegree` and edge-chromatic index
`G.lineGraph.chromaticNumber = G.maxDegree`. -/
theorem konig_bipartite_edgeColorable_and_index {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hbip : G.IsBipartite) :
    G.lineGraph.Colorable G.maxDegree ∧
      G.lineGraph.chromaticNumber = (G.maxDegree : ℕ∞) ∧
      ∀ k : ℕ, G.lineGraph.Colorable k ↔ G.maxDegree ≤ k := by
  classical
  let IsFinEdgeCol : ∀ (H : SimpleGraph V) [DecidableRel H.Adj] (k : ℕ), Prop :=
    fun H _ k => ∃ c : {e : Sym2 V // e ∈ H.edgeFinset} → Fin k,
      ∀ e₁ e₂ : {e : Sym2 V // e ∈ H.edgeFinset}, e₁ ≠ e₂ →
        (∃ v : V, v ∈ e₁.val ∧ v ∈ e₂.val) → c e₁ ≠ c e₂
  have hline_iff : ∀ (H : SimpleGraph V) [DecidableRel H.Adj] (k : ℕ),
      H.lineGraph.Colorable k ↔ IsFinEdgeCol H k := by
    intro H _ k
    constructor
    · rintro ⟨col⟩
      refine ⟨fun e => col ⟨e.val, SimpleGraph.mem_edgeFinset.mp e.property⟩,
        fun e₁ e₂ hne hsh => col.valid ?_⟩
      rw [SimpleGraph.lineGraph_adj_iff_exists]
      exact ⟨fun h => hne (Subtype.ext (Subtype.mk.inj h)), hsh⟩
    · rintro ⟨c, hc⟩
      refine ⟨SimpleGraph.Coloring.mk
        (fun e => c ⟨e.val, SimpleGraph.mem_edgeFinset.mpr e.property⟩) fun {e₁ e₂} hadj => ?_⟩
      rcases (SimpleGraph.lineGraph_adj_iff_exists).mp hadj with ⟨hne, hsh⟩
      exact hc _ _ (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hsh
  have hcol_ge : ∀ k : ℕ, IsFinEdgeCol G k → G.maxDegree ≤ k := by
    rintro k ⟨c, hc⟩
    refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun v => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    let f : {w : V // w ∈ G.neighborFinset v} → Fin k := fun w =>
      c ⟨s(v, w.val), SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_neighborFinset G v w.val).mp
        w.property)⟩
    have hf_inj : Function.Injective f := by
      intro w₁ w₂ heq
      by_contra hne
      have he_ne : (⟨s(v, w₁.val), SimpleGraph.mem_edgeFinset.mpr
          ((SimpleGraph.mem_neighborFinset G v w₁.val).mp w₁.property)⟩ :
            {e : Sym2 V // e ∈ G.edgeFinset}) ≠
          ⟨s(v, w₂.val), SimpleGraph.mem_edgeFinset.mpr
            ((SimpleGraph.mem_neighborFinset G v w₂.val).mp w₂.property)⟩ := by
        intro h
        have hsym := congrArg Subtype.val h
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨_, h12⟩ | ⟨_, h2⟩
        · exact hne (Subtype.ext h12)
        · have hadj := (SimpleGraph.mem_neighborFinset G v w₁.val).mp w₁.property
          rw [h2] at hadj
          exact G.loopless.irrefl v hadj
      exact hc _ _ he_ne ⟨v, Sym2.mem_mk_left v w₁.val, Sym2.mem_mk_left v w₂.val⟩ heq
    have hcard := Fintype.card_le_of_injective f hf_inj
    simpa only [Fintype.card_coe, Fintype.card_fin] using hcard
  have hmono : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → IsFinEdgeCol G k₁ → IsFinEdgeCol G k₂ := by
    rintro k₁ k₂ hle ⟨c, hc⟩
    refine ⟨fun e => Fin.castLE hle (c e), fun e₁ e₂ hne hsh heq => ?_⟩
    exact hc e₁ e₂ hne hsh (Fin.castLE_injective hle heq)
  -- Reuse `Choosability.galvin_simpleGraph_edgeChoosable_maxDegree`
  -- (`AlonTarsiGalvinAndThomassenChoosability.lean`).
  obtain ⟨c, hc_mem, hc_prop⟩ :=
    Cslib.Combinatorics.Choosability.galvin_simpleGraph_edgeChoosable_maxDegree G hbip
      (fun _ => Finset.range G.maxDegree) (fun _ _ => by rw [Finset.card_range])
  have hcol_Δ_fin : IsFinEdgeCol G G.maxDegree :=
    ⟨fun e => ⟨c e.val, Finset.mem_range.mp (hc_mem e.val e.property)⟩,
      fun e₁ e₂ hne hsh heq =>
        hc_prop e₁.val e₁.property e₂.val e₂.property
          (fun h => hne (Subtype.ext h)) hsh (congrArg Fin.val heq)⟩
  have hcol_Δ : G.lineGraph.Colorable G.maxDegree := (hline_iff G G.maxDegree).mpr hcol_Δ_fin
  have hiff : ∀ k : ℕ, G.lineGraph.Colorable k ↔ G.maxDegree ≤ k := fun k => by
    rw [hline_iff G k]
    exact ⟨hcol_ge k, fun hle => hmono hle hcol_Δ_fin⟩
  have hidx : G.lineGraph.chromaticNumber = (G.maxDegree : ℕ∞) :=
    le_antisymm hcol_Δ.chromaticNumber_le
      (SimpleGraph.le_chromaticNumber_iff_colorable.mpr fun k hk => (hiff k).mp hk)
  exact ⟨hcol_Δ, hidx, hiff⟩

/-- **Kőnig–Frobenius–Birkhoff exact `k`-regular `ℕ`-matrix decomposition (`iff`):** a square
`ℕ`-matrix is a sum of `k` permutation matrices `(σ r).toPEquiv.toMatrix` iff every row and column
sum equals `k`. -/
theorem konig_birkhoff_permNatMatrix_sum_iff {n k : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) :
    (∃ σ : Fin k → Equiv.Perm (Fin n),
        M = ∑ r : Fin k, ((σ r).toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℕ)) ↔
      (∀ i : Fin n, ∑ j : Fin n, M i j = k) ∧ ∀ j : Fin n, ∑ i : Fin n, M i j = k := by
  have hpeq_apply : ∀ (τ : Equiv.Perm (Fin n)) (i j : Fin n),
      (τ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℕ) i j = if τ i = j then 1 else 0 := by
    intro τ i j
    simp only [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq,
      eq_comm]
  constructor
  · rintro ⟨σ, rfl⟩
    constructor
    · intro i
      simp only [Matrix.sum_apply, hpeq_apply]
      rw [Finset.sum_comm]
      have hterm : ∀ r : Fin k, ∑ j : Fin n, (if σ r i = j then (1 : ℕ) else 0) = 1 := by
        intro r
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      simp_rw [hterm, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
    · intro j
      simp only [Matrix.sum_apply, hpeq_apply]
      rw [Finset.sum_comm]
      have hterm : ∀ r : Fin k, ∑ i : Fin n, (if σ r i = j then (1 : ℕ) else 0) = 1 := by
        intro r
        have hiff : ∀ i : Fin n, σ r i = j ↔ i = (σ r)⁻¹ j :=
          fun i => (Equiv.eq_symm_apply (σ r)).symm
        simp_rw [hiff]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp_rw [hterm, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
  · induction k generalizing M with
    | zero =>
      rintro ⟨hrow, _⟩
      refine ⟨Fin.elim0, ?_⟩
      ext i j
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Matrix.zero_apply]
      have hle : M i j ≤ ∑ j' : Fin n, M i j' :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have h0 := hrow i
      omega
    | succ k ih =>
      rintro ⟨hrow, hcol⟩
      let R : Fin n → Finset (Fin n) := fun i => Finset.univ.filter fun j => 1 ≤ M i j
      have hhall : ∀ s : Finset (Fin n), s.card ≤ (s.biUnion R).card := by
        intro s
        have hsum_s : (k + 1) * s.card = ∑ i ∈ s, ∑ j ∈ s.biUnion R, M i j := by
          have h1 : (k + 1) * s.card = ∑ i ∈ s, ∑ j : Fin n, M i j := by
            simp_rw [hrow, Finset.sum_const, smul_eq_mul, mul_comm]
          rw [h1]
          refine Finset.sum_congr rfl fun i hi => ?_
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
          by_contra hne
          exact hj (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, by omega⟩⟩)
        have hsum_le : ∑ i ∈ s, ∑ j ∈ s.biUnion R, M i j ≤ (k + 1) * (s.biUnion R).card := by
          rw [Finset.sum_comm (f := fun i j => M i j)]
          have hcol_le : ∀ j ∈ s.biUnion R, ∑ i ∈ s, M i j ≤ k + 1 := fun j _ => by
            calc ∑ i ∈ s, M i j ≤ ∑ i : Fin n, M i j :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
              _ = k + 1 := hcol j
          calc ∑ j ∈ s.biUnion R, ∑ i ∈ s, M i j
              ≤ ∑ _j ∈ s.biUnion R, (k + 1) := Finset.sum_le_sum hcol_le
            _ = (k + 1) * (s.biUnion R).card := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
        have hmul_le : (k + 1) * s.card ≤ (k + 1) * (s.biUnion R).card :=
          hsum_s ▸ hsum_le
        exact Nat.le_of_mul_le_mul_left hmul_le (Nat.succ_pos k)
      obtain ⟨f, hfinj, hfmem⟩ :=
        (Finset.all_card_le_biUnion_card_iff_exists_injective R).mp hhall
      let σ₀ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
      have hpos_σ₀ : ∀ i : Fin n, 1 ≤ M i (σ₀ i) :=
        fun i => (Finset.mem_filter.mp (hfmem i)).right
      let M' : Matrix (Fin n) (Fin n) ℕ :=
        Matrix.of fun i j => M i j - (σ₀.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℕ) i j
      have hM_eq : M = (σ₀.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℕ) + M' := by
        ext i j
        simp only [M', Matrix.add_apply, Matrix.of_apply, hpeq_apply]
        by_cases h : σ₀ i = j
        · subst h
          have hp := hpos_σ₀ i
          simp only [↓reduceIte]
          omega
        · simp only [h, ↓reduceIte, Nat.sub_zero, zero_add]
      have hrow' : ∀ i : Fin n, ∑ j : Fin n, M' i j = k := by
        intro i
        have h1 := hrow i
        rw [hM_eq] at h1
        simp only [Matrix.add_apply, Finset.sum_add_distrib, hpeq_apply,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h1
        omega
      have hcol' : ∀ j : Fin n, ∑ i : Fin n, M' i j = k := by
        intro j
        have h1 := hcol j
        rw [hM_eq] at h1
        simp only [Matrix.add_apply, Finset.sum_add_distrib, hpeq_apply] at h1
        have hsum_p : ∑ i : Fin n, (if σ₀ i = j then (1 : ℕ) else 0) = 1 := by
          have hiff : ∀ i : Fin n, σ₀ i = j ↔ i = σ₀⁻¹ j :=
            fun i => (Equiv.eq_symm_apply σ₀).symm
          simp_rw [hiff]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hsum_p] at h1
        omega
      rcases ih M' ⟨hrow', hcol'⟩ with ⟨σ', hM'sum⟩
      refine ⟨Fin.cons σ₀ σ', ?_⟩
      rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      rw [← hM'sum, ← hM_eq]

end Cslib.Combinatorics.GallaiMilgramRobbins
