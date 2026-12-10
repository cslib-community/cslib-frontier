/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Algorithms.Lean.Matroid.Intersection.Konig
import CslibFrontier.Algorithms.Lean.Query.Matroid.Intersection
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Data.Fintype.Fin

/-! # Matroid intersection and query solver tests -/

namespace CslibFrontierTests.MatroidIntersection

open Cslib.Algorithms.Lean.Matroid Cslib.Algorithms.Lean.MaxFlow
open scoped symmDiff

private abbrev V := Fin 2 × Fin 2

private abbrev M₁ : Matroid V := unitPartitionMatroid Prod.fst
private abbrev M₂ : Matroid V := unitPartitionMatroid Prod.snd

/-- Independence of a `Finset` in a unit-capacity partition matroid, as a decidable statement. -/
private theorem indep_coe_iff {β : Type*} (f : V → β) (S : Finset V) :
    (unitPartitionMatroid f).Indep (S : Set V) ↔ ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y := by
  rw [unitPartitionMatroid_indep_iff]
  exact ⟨fun h x hx y hy hxy => h hx hy hxy, fun h x hx y hy hxy => h x hx y hy hxy⟩

/-! ## 1. Common independent sets of the two partition matroids -/

example : IsCommonIndep M₁ M₂ {(0, 0), (1, 1)} := by
  refine ⟨?_, ?_⟩ <;> rw [indep_coe_iff] <;> decide

example : ¬ IsCommonIndep M₁ M₂ {(0, 0), (0, 1)} := by
  rintro ⟨h₁, -⟩
  rw [indep_coe_iff] at h₁
  exact absurd (h₁ (0, 0) (by decide) (0, 1) (by decide) rfl) (by decide)

private def gPath : V → Bool
  | (0, 0) => true
  | (1, 0) => true
  | (0, 1) => true
  | _ => false

example : IsMatching gPath {(1, 0), (0, 1)} ↔
    {(1, 0), (0, 1)} ⊆ bipartiteEdges gPath ∧ IsCommonIndep M₁ M₂ {(1, 0), (0, 1)} :=
  isMatching_iff_isCommonIndep

example : IsMatching gPath {(1, 0), (0, 1)} := by decide

/-! ## 2. Augmenting along a non-shortest walk can fail -/

private abbrev E : Finset V := {(0, 0), (1, 0), (0, 1)}
private abbrev I₀ : Finset V := {(1, 0)}

/-- `[a, b, c]` with `a = (0,0)`, `b = (1,0)`, `c = (0,1)` is an augmenting walk for `I₀ = {b}`. -/
private theorem longWalk_isExchAugWalk : IsExchAugWalk M₁ M₂ E I₀ [(0, 0), (1, 0), (0, 1)] := by
  refine ⟨List.cons_ne_nil _ _, ?_, ?_, ?_, ?_⟩
  · refine ⟨by decide, ?_⟩
    rw [indep_coe_iff]
    decide
  · refine ⟨by decide, ?_⟩
    rw [indep_coe_iff]
    decide
  · decide
  · refine List.IsChain.cons_cons ?_ (List.IsChain.cons_cons ?_ (List.isChain_singleton _))
    · refine .inr ⟨by decide, by decide, ?_⟩
      rw [indep_coe_iff]
      decide
    · refine .inl ⟨by decide, by decide, ?_⟩
      rw [indep_coe_iff]
      decide

/-- The walk `[a, b, c]` is not shortest, and augmenting along it breaks `M₁`-independence. -/
example : ¬ M₁.Indep ((I₀ ∆ [(0, 0), (1, 0), (0, 1)].toFinset : Finset V) : Set V) := by
  rw [indep_coe_iff]
  decide

/-- The one-vertex walk `[c]` is a shortest augmenting walk. -/
private theorem shortWalk_isShortest : IsShortestExchAugWalk M₁ M₂ E I₀ [(0, 1)] := by
  refine ⟨⟨List.cons_ne_nil _ _, ?_, ?_, by decide, List.isChain_singleton _⟩, ?_⟩
  · refine ⟨by decide, ?_⟩
    rw [indep_coe_iff]
    decide
  · refine ⟨by decide, ?_⟩
    rw [indep_coe_iff]
    decide
  · rintro q ⟨hne, -⟩
    exact List.length_pos_of_ne_nil hne

example : ¬ IsShortestExchAugWalk M₁ M₂ E I₀ [(0, 0), (1, 0), (0, 1)] := fun h => by
  have := h.2 [(0, 1)] shortWalk_isShortest.1
  simp at this

/-- Augmenting along the shortest walk `[c]` gives the matching `{b, c}` of size two. -/
example : IsCommonIndep M₁ M₂ (I₀ ∆ [(0, 1)].toFinset) ∧ (I₀ ∆ [(0, 1)].toFinset).card = 2 :=
  let h := shortWalk_isShortest.augment (by decide)
  ⟨h.2.1, h.2.2⟩

/-! ## 3. A shortest walk with three vertices -/

/-- The path `(0,1) — (0,0) — (1,0)`, seen from the edges: `e₁ = (0,1)`, `e₂ = (0,0)`,
`e₃ = (1,0)`, with `I = {e₂}`. -/
private abbrev F : Finset V := {(0, 1), (0, 0), (1, 0)}
private abbrev J₀ : Finset V := {(0, 0)}

private theorem pathWalk_isExchAugWalk : IsExchAugWalk M₁ M₂ F J₀ [(1, 0), (0, 0), (0, 1)] := by
  refine ⟨List.cons_ne_nil _ _, ?_, ?_, ?_, ?_⟩
  · refine ⟨by decide, ?_⟩
    rw [indep_coe_iff]
    decide
  · refine ⟨by decide, ?_⟩
    rw [indep_coe_iff]
    decide
  · decide
  · refine List.IsChain.cons_cons ?_ (List.IsChain.cons_cons ?_ (List.isChain_singleton _))
    · refine .inr ⟨by decide, by decide, ?_⟩
      rw [indep_coe_iff]
      decide
    · refine .inl ⟨by decide, by decide, ?_⟩
      rw [indep_coe_iff]
      decide

/-- No augmenting walk for `J₀ = {(0,0)}` has fewer than three vertices. `X₁(J₀) = {(1,0)}` and
`X₂(J₀) = {(0,1)}` are disjoint, so there is no one-vertex walk. Arcs alternate between `F \ J₀`
and `J₀`, so a two-vertex walk would end in `J₀`, which contains no sink. -/
private theorem pathWalk_isShortest :
    IsShortestExchAugWalk M₁ M₂ F J₀ [(1, 0), (0, 0), (0, 1)] := by
  refine ⟨pathWalk_isExchAugWalk, fun q hq => ?_⟩
  obtain ⟨hne, ⟨hsrcE, hsrc⟩, ⟨hsnkE, hsnk⟩, hmem, hchain⟩ := hq
  match q, hne, hsrcE, hsrc, hsnkE, hsnk, hmem, hchain with
  | [u], _, hsrcE, hsrc, _, hsnk, hmem, _ =>
    exfalso
    simp only [List.head_cons, List.getLast_singleton] at hsrcE hsrc hsnk
    rw [indep_coe_iff] at hsrc hsnk
    have hu : u ∈ F := hmem u (List.mem_singleton_self u)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact absurd hsrc (by decide)
    · exact absurd hsrcE (by decide)
    · exact absurd hsnk (by decide)
  | [u, v], _, hsrcE, _, hsnkE, _, _, hchain =>
    exfalso
    simp only [List.head_cons, List.getLast_cons_cons, List.getLast_singleton] at hsrcE hsnkE
    rcases (List.IsChain.rel hchain : IsExchArc M₁ M₂ F J₀ u v) with ⟨hu, -⟩ | ⟨-, hv, -⟩
    · exact (Finset.mem_sdiff.mp hsrcE).2 hu
    · exact (Finset.mem_sdiff.mp hsnkE).2 hv
  | _ :: _ :: _ :: _, _, _, _, _, _, _, _ => simp

example : IsCommonIndep M₁ M₂ (J₀ ∆ [(1, 0), (0, 0), (0, 1)].toFinset) ∧
    (J₀ ∆ [(1, 0), (0, 0), (0, 1)].toFinset).card = 2 :=
  let h := pathWalk_isShortest.augment (by decide)
  ⟨h.2.1, h.2.2⟩

/-! ## 4. König's theorem from Edmonds' theorem -/

/-- König's theorem for every finite bipartite graph, obtained from the matroid-intersection
bridge (compare `Cslib.Algorithms.Lean.MaxFlow.exists_maxMatching_eq_minVertexCover`). -/
example {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (G : L × R → Bool) :
    ∃ (M : Finset (L × R)) (C : VertexCover L R),
      IsMaxMatching G M ∧ IsMinVertexCover G C ∧ M.card = C.size := by
  obtain ⟨M, U, -, hM, hC, heq⟩ := exists_maxMatching_separatorCover G
  exact ⟨M, _, hM, hC, heq⟩

/-- On `gPath`, the separator `U = {(0,0), (0,1)}` gives the cover with left vertex `0` and right
vertex `0`, of size two. -/
example : IsVertexCover gPath (separatorCover (bipartiteEdges gPath) {(0, 0), (0, 1)}) ∧
    (separatorCover (bipartiteEdges gPath) {(0, 0), (0, 1)}).size = 2 :=
  ⟨isVertexCover_separatorCover gPath _, by decide⟩

end CslibFrontierTests.MatroidIntersection

namespace CslibFrontierTests.MatroidIntersectionSolver

open Cslib.Algorithms.Lean.Matroid Cslib.Reachability Cslib.Query

/-! ## 1. Breadth-first search -/

/-- The path `0 → 1 → 2 → 3` with the extra arc `0 → 2`. -/
private def pathArc : Fin 4 → Fin 4 → Bool
  | 0, 1 => true
  | 1, 2 => true
  | 2, 3 => true
  | 0, 2 => true
  | _, _ => false

/-- From `0` to `3`, the search takes the shortcut `0 → 2`. -/
example : findWalk [0, 1, 2, 3] pathArc (· == 0) (· == 3) = .inl [0, 2, 3] := by decide

/-- The walk `[0, 1, 2, 3]` exists, but it is not shortest. -/
example : IsSrcTgtWalk [0, 1, 2, 3] pathArc (· == 0) (· == 3) [0, 1, 2, 3] ∧
    ¬ IsShortestSrcTgtWalk [0, 1, 2, 3] pathArc (· == 0) (· == 3) [0, 1, 2, 3] := by
  refine ⟨⟨List.cons_ne_nil _ _, rfl, rfl, by decide, by decide⟩, fun h => ?_⟩
  have := h.2 [0, 2, 3]
    (isShortestSrcTgtWalk_of_findWalk_eq_inl (V := [0, 1, 2, 3]) (by decide)).1
  simp at this

/-- From `2`, the target `0` is unreachable; the search returns the separator `{2, 3}`. -/
example : findWalk [0, 1, 2, 3] pathArc (· == 2) (· == 0) = .inr [2, 3] := by decide

example : IsSrcTgtSeparator [0, 1, 2, 3] pathArc (· == 2) (· == 0) [2, 3] :=
  isSrcTgtSeparator_of_findWalk_eq_inr (by decide)

/-! ## 2. Bipartite matching on a path -/

/-- The independence test of a unit-capacity partition matroid: `f` is injective on `S`. -/
private def injTest {α β : Type*} [DecidableEq β] (f : α → β) (S : Finset α) : Bool :=
  decide ((S.image f).card = S.card)

private theorem injTest_iff {α β : Type*} [DecidableEq β] (f : α → β)
    (S : Finset α) : injTest f S = true ↔ (unitPartitionMatroid f).Indep (S : Set α) := by
  rw [unitPartitionMatroid_indep_iff, injTest, decide_eq_true_eq, Finset.card_image_iff]

private abbrev E := Fin 2 × Fin 2

private abbrev path : List E := [(0, 0), (1, 0), (0, 1)]

/-- Phase 1 matches the first candidate `(0,0)`. Phase 2 finds the walk `(1,0) → (0,0) → (0,1)`
in the exchange digraph of `{(0,0)}` and augments to `{(1,0), (0,1)}`. Phase 3 finds no source,
so nothing is reachable and the separator is the whole edge set. -/
theorem path_run :
    maxCommonIndep (injTest Prod.fst) (injTest Prod.snd) path =
      ({(1, 0), (0, 1)}, {(0, 0), (1, 0), (0, 1)}) := by
  decide

/-- The solver's output is a maximum matching. -/
example : IsMaxCommonIndep (unitPartitionMatroid (Prod.fst : E → Fin 2))
    (unitPartitionMatroid Prod.snd) path.toFinset {(1, 0), (0, 1)} := by
  have h := (maxCommonIndep_spec (injTest_iff Prod.fst) (injTest_iff Prod.snd) path).1
  rwa [path_run] at h

/-- The two partition-matroid oracles. -/
private abbrev pathOracle : {ι : Type} → IndepPairQuery E ι → ι :=
  IndepPairQuery.pair (IndepQuery.oracleOf (injTest Prod.fst))
    (IndepQuery.oracleOf (injTest Prod.snd))

example : (matroidIntersection path).eval pathOracle =
    ({(1, 0), (0, 1)}, {(0, 0), (1, 0), (0, 1)}) := by
  rw [eval_matroidIntersection]
  exact path_run

/-- Three phases, from `|I| = 0, 1, 2`: `2·3·1 + 2·2·2 + 2·1·3 = 20` queries. -/
example : (matroidIntersection path).countQueries pathOracle = 20 := by decide

/-- The same count from `countQueries_matroidIntersection`. -/
example : (matroidIntersection path).countQueries pathOracle = 20 := by
  rw [countQueries_matroidIntersection (oracle := pathOracle) (M₁ := unitPartitionMatroid Prod.fst)
    (M₂ := unitPartitionMatroid Prod.snd) (injTest_iff Prod.fst) (injTest_iff Prod.snd),
    eval_matroidIntersection]
  decide

/-! ## 3. Colourful forests -/

/-- The forests of the graph on `{0, 1, 2, 3}` with edges `0:{0,1}`, `1:{1,2}`, `2:{0,2}` and
`3:{2,3}`: its only cycle is the triangle `{0, 1, 2}`. -/
private def forestTest (S : Finset (Fin 4)) : Bool :=
  !(decide ((0 : Fin 4) ∈ S) && decide ((1 : Fin 4) ∈ S) && decide ((2 : Fin 4) ∈ S))

private theorem forest_empty : forestTest ∅ = true := by decide

private theorem forest_hered :
    ∀ ⦃A B : Finset (Fin 4)⦄, forestTest B = true → A ⊆ B → forestTest A = true := by
  decide

private theorem forest_aug :
    ∀ ⦃I J : Finset (Fin 4)⦄, forestTest I = true → forestTest J = true → I.card < J.card →
      ∃ e ∈ J, e ∉ I ∧ forestTest (insert e I) = true := by
  decide

/-- The graphic matroid of the triangle with a pendant edge. -/
private noncomputable def forestMatroid : Matroid (Fin 4) :=
  (IndepMatroid.ofFinset Set.univ (fun S => forestTest S = true) forest_empty forest_hered
    forest_aug (fun _ _ => Set.subset_univ _)).matroid

private theorem forestTest_iff (S : Finset (Fin 4)) :
    forestTest S = true ↔ forestMatroid.Indep (S : Set (Fin 4)) := by
  simp [forestMatroid]

/-- Edge colours: edges `0` and `3` are red (`0`), edge `1` is green (`1`), edge `2` is blue
(`2`). -/
private def colour : Fin 4 → Fin 3
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 0

/-- `{1, 2, 3}` is a maximum colourful forest. Starting from `∅`, the solver adds edges `0`, `1`,
then trades the red edge `0` for the red edge `3` while adding `2`, along the walk `3 → 0 → 2`. -/
theorem forest_run :
    maxCommonIndep forestTest (injTest colour) [0, 1, 2, 3] = ({1, 2, 3}, Finset.univ) := by
  decide

example : IsMaxCommonIndep forestMatroid (unitPartitionMatroid colour)
    ([0, 1, 2, 3] : List (Fin 4)).toFinset {1, 2, 3} := by
  have h := (maxCommonIndep_spec forestTest_iff (injTest_iff colour) [0, 1, 2, 3]).1
  rwa [forest_run] at h

/-- Four phases, from `|I| = 0, 1, 2, 3`: `8 + 12 + 12 + 8 = 40` queries. -/
example : (matroidIntersection ([0, 1, 2, 3] : List (Fin 4))).countQueries
    (IndepPairQuery.pair (IndepQuery.oracleOf forestTest)
      (IndepQuery.oracleOf (injTest colour))) = 40 := by
  decide

/-! ## 4. Universe polymorphism -/

example {α : Type 1} [DecidableEq α] {M₁ M₂ : Matroid α} {indep₁ indep₂ : Finset α → Bool}
    (h₁ : ∀ S, indep₁ S = true ↔ M₁.Indep (S : Set α))
    (h₂ : ∀ S, indep₂ S = true ↔ M₂.Indep (S : Set α)) (es : List α) :
    IsMaxCommonIndep M₁ M₂ es.toFinset (maxCommonIndep indep₁ indep₂ es).1 :=
  (maxCommonIndep_spec h₁ h₂ es).1

end CslibFrontierTests.MatroidIntersectionSolver
