/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.PerfectMatching
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Languages.Probabilistic.Iteration
public import CslibFrontier.Probability.MarkovChain.Matching.MonomerDimer
import CslibFrontier.Computability.Complexity.Problems.Graph.PerfectMatchingPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Probabilistic.BoundedUniform
import CslibFrontier.Computability.Probabilistic.MarkovChain
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Executable monomer-dimer Markov chain and unary-weighted graph model

Executable `ProbComp` realization of the Jerrum-Sinclair monomer-dimer Markov chain
([JerrumSinclair1989], Section 4, pp. 1162--1166) on framed graphs (`Cslib.Complexity.Graph`)
with optional positive unary rational edge weights. This module provides intermediate
executable-algorithm infrastructure (graph filtration, unary-weight representation, matching
codec, strict PPT lazy transition, and dyadic total-variation accuracy bounds) supporting the
subsequent Jerrum-Sinclair almost-Gibbs matching sampler and FPRAS theorems; it does not itself
claim a published theorem endpoint:

1. **Prefix-graph edge filtration (`edgeAt`, `edgeEquiv`, `prefixGraph`):** bijectively indexes
   `G.induced.edgeFinset` by `G.edgeList` positions and forms `G_0 ⊂ G_1 ⊂ ... ⊂ G_m = G.induced`
   with `G_k = G_{k+1}.deleteEdges {e_k}`.
2. **Unary-weighted graph model (`UnaryWeightedGraph`, `encUnaryWeightedGraph`, `edgeWeightRat`,
   `edgeWeightReal`):** pairs a framed graph with unary numerator/denominator edge-weight lists
   aligned with `G.edgeList` (unspecified trailing entries default to `1`), certifies polytime
   `maxNum`/`maxDen`, and bounds positive edge weights in `[1 / maxDen, maxNum]`.
3. **Bit-vector codec (`ValidMatchingBits`, `emptyMatchingBits`, `decodeMatching`,
   `encodeMatching`):** represents matchings of `prefixGraph G k` as `k`-bit vectors.
4. **Strict PPT lazy transition (`monomerDimerStepPPT`, `monomerDimerStepFn`):** uses
   `ProbComp.sampleUniformInterval`, `Cslib.Probability.sampleRationalCoin`, and
   `Cslib.Probability.lazyStepPPT`, preserves `ValidMatchingBits`, is certified strict PPT, and
   stays within total-variation distance `(1 / 2) ^ B` of `monomerDimerChain`.

## Main definitions

* `Cslib.Complexity.edgeAt`, `Cslib.Complexity.edgeEquiv`, `Cslib.Complexity.prefixGraph`
* `Cslib.Complexity.UnaryWeightedGraph`, `Cslib.Complexity.encUnaryWeightedGraph`,
  `Cslib.Complexity.UnaryWeightedGraph.IsPositive`,
  `Cslib.Complexity.UnaryWeightedGraph.edgeWeightRat`,
  `Cslib.Complexity.UnaryWeightedGraph.edgeWeightReal`
* `Cslib.Complexity.ValidMatchingBits`, `Cslib.Complexity.emptyMatchingBits`,
  `Cslib.Complexity.decodeMatching`, `Cslib.Complexity.encodeMatching`
* `Cslib.Complexity.monomerDimerStepPPT`, `Cslib.Complexity.monomerDimerStepFn`

## Main results

* `Cslib.Complexity.card_edgeFinset_induced`, `Cslib.Complexity.prefixGraph_deleteEdges`,
  `Cslib.Complexity.card_edgeFinset_prefixGraph`
* `Cslib.Complexity.isPPTOn_monomerDimerStepPPT`,
  `Cslib.Complexity.isPPTOn_simulate_monomerDimerStepPPT`
* `Cslib.Complexity.dist_eval_monomerDimerStepFn_le`,
  `Cslib.Complexity.dist_eval_simulate_monomerDimerStepFn_le`

## References

* [M. Jerrum and A. Sinclair, *Approximating the Permanent*][JerrumSinclair1989], Section 4
  (pp. 1162--1166, Eq. (9); monomer-dimer Markov chain transition rules and edge-deletion
  filtration supporting the subsequent sampler and FPRAS formalization).
* Builds on `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max`
  authored by Anton Kovsharov and Samuel Schlesinger, `CslibFrontier.Probability.PMF.Uniform`
  authored by Josha Dekker, Devon Tuma, Kexing Ying, Samuel Schlesinger, Karn Seth, and Renfei
  Zhou, and underlying `PolyTime` and `StatisticalDistance` modules authored by Erik Demaine,
  Christian Reitwiessner, Karn Seth, and Samuel Schlesinger.
-/

public section

open scoped BigOperators ENNReal Cslib.Probability.PMF

namespace Cslib.Complexity

open Cslib.Probability Cslib.Probability.MarkovChain Cslib.Combinatorics.HamiltonianAndGallai
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Edge-list bijection and prefix subgraph filtration -/

section PrefixGraph

/-- Congruence of `monomerDimerPartitionFn` across equal simple graphs with arbitrary
`DecidableRel` instances. -/
theorem monomerDimerPartitionFn_congr {V : Type*} [Fintype V] [DecidableEq V]
    {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (h : G₁ = G₂) (c : Sym2 V → ℝ) :
    monomerDimerPartitionFn G₁ c = monomerDimerPartitionFn G₂ c := by
  subst h
  congr

/-- The undirected edge of `G.induced` at position `i` of `G.edgeList`. -/
def edgeAt (G : Graph) (i : Fin G.edgeList.length) : Sym2 {v // v ∈ G.vertices} :=
  let h := Graph.of_mem_edgeList (List.getElem_mem i.isLt)
  s(⟨G.edgeList[i].1, h.2.2.1⟩, ⟨G.edgeList[i].2, h.2.2.2⟩)

/-- Defining equation of `edgeAt G i`: the undirected edge of `G.induced` formed by the
endpoints of `G.edgeList[i]`. -/
@[scoped grind =]
theorem edgeAt_eq (G : Graph) (i : Fin G.edgeList.length) :
    edgeAt G i =
      s(⟨G.edgeList[i].1, (Graph.of_mem_edgeList (List.getElem_mem i.isLt)).2.2.1⟩,
        ⟨G.edgeList[i].2, (Graph.of_mem_edgeList (List.getElem_mem i.isLt)).2.2.2⟩) := by
  rfl

/-- Every `edgeAt G i` belongs to `G.induced.edgeFinset`. -/
theorem edgeAt_mem_edgeFinset (G : Graph) (i : Fin G.edgeList.length) :
    edgeAt G i ∈ G.induced.edgeFinset := by
  have h := Graph.of_mem_edgeList (List.getElem_mem i.isLt)
  rw [SimpleGraph.mem_edgeFinset, edgeAt, SimpleGraph.mem_edgeSet, Graph.induced_adj,
    Graph.toSimpleGraph_adj]
  exact ⟨h.2.1, Or.inl h.1⟩

/-- Distinct positions of `G.edgeList` map to distinct undirected edges of `G.induced`. -/
theorem edgeAt_injective (G : Graph) : Function.Injective (edgeAt G) := by
  intro i j hij
  rw [edgeAt, edgeAt, Sym2.eq_iff] at hij
  apply Fin.ext
  apply Graph.eq_of_getD_edgeList i.isLt j.isLt
  rw [List.getD_eq_getElem _ _ i.isLt, List.getD_eq_getElem _ _ j.isLt]
  rcases hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl (Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2))
  · exact Or.inr (Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2))

/-- Every edge of `G.induced` appears as `edgeAt G i` for some position `i`. -/
theorem edgeAt_surj (G : Graph) {e : Sym2 {v // v ∈ G.vertices}}
    (he : e ∈ G.induced.edgeFinset) : ∃ i : Fin G.edgeList.length, edgeAt G i = e := by
  induction e using Sym2.ind with | _ u w =>
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
  obtain ⟨i, hi, hdir⟩ := Graph.exists_getD_edgeList_of_adj he
  rw [List.getD_eq_getElem _ _ hi] at hdir
  refine ⟨⟨i, hi⟩, ?_⟩
  rcases hdir with hdir | hdir
  · rw [edgeAt, Sym2.eq_iff]
    exact Or.inl ⟨Subtype.ext (congrArg Prod.fst hdir), Subtype.ext (congrArg Prod.snd hdir)⟩
  · rw [edgeAt, Sym2.eq_iff]
    exact Or.inr ⟨Subtype.ext (congrArg Prod.fst hdir), Subtype.ext (congrArg Prod.snd hdir)⟩

/-- Explicit bijection between positions of `G.edgeList` and edges of `G.induced`. -/
noncomputable def edgeEquiv (G : Graph) : Fin G.edgeList.length ≃ G.induced.edgeFinset :=
  Equiv.ofBijective (fun i => ⟨edgeAt G i, edgeAt_mem_edgeFinset G i⟩)
    ⟨fun _ _ h => edgeAt_injective G (congrArg Subtype.val h),
     fun ⟨e, he⟩ => by
       obtain ⟨i, hi⟩ := edgeAt_surj G he
       exact ⟨i, Subtype.ext hi⟩⟩

/-- Forward action of `edgeEquiv G`. -/
@[simp, scoped grind =]
theorem edgeEquiv_apply_val (G : Graph) (i : Fin G.edgeList.length) :
    (edgeEquiv G i).val = edgeAt G i := by rfl

/-- `G.induced` has exactly `G.edgeList.length` edges. -/
@[simp, scoped grind =]
theorem card_edgeFinset_induced (G : Graph) : G.induced.edgeFinset.card = G.edgeList.length := by
  simpa only [Fintype.card_coe, Fintype.card_fin] using
    (Fintype.card_of_bijective (edgeEquiv G).bijective).symm

/-- The spanning subgraph of `G.induced` retaining only the first `k` edges of `G.edgeList`. -/
def prefixGraph (G : Graph) (k : ℕ) : SimpleGraph {v // v ∈ G.vertices} where
  Adj u w := ∃ i : Fin G.edgeList.length, i.val < k ∧ edgeAt G i = s(u, w)
  symm := ⟨fun _ _ ⟨i, hi, h⟩ => ⟨i, hi, h.trans Sym2.eq_swap⟩⟩
  loopless := ⟨fun _ ⟨i, _, h⟩ => by
    have hne := (Graph.of_mem_edgeList (List.getElem_mem i.isLt)).2.1
    rw [edgeAt, Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact hne (congrArg Subtype.val (h1.trans h2.symm))⟩

/-- Adjacency characterization of `prefixGraph G k`. -/
theorem prefixGraph_adj (G : Graph) (k : ℕ) (u w : {v // v ∈ G.vertices}) :
    (prefixGraph G k).Adj u w ↔ ∃ i : Fin G.edgeList.length, i.val < k ∧ edgeAt G i = s(u, w) := by
  rfl

instance instDecidableRelPrefixGraphAdj (G : Graph) (k : ℕ) :
    DecidableRel (prefixGraph G k).Adj := fun u w =>
  decidable_of_iff
    (((G.edgeList.take k).any fun e => decide (e = (u.val, w.val)) || decide (e = (w.val, u.val))) =
      true)
    (by
      simp only [List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.mem_iff_getElem,
        List.length_take, List.getElem_take, prefixGraph_adj]
      constructor
      · rintro ⟨_, ⟨i, hi, rfl⟩, hdir⟩
        refine ⟨⟨i, (Nat.lt_min.mp hi).2⟩, (Nat.lt_min.mp hi).1, ?_⟩
        rw [edgeAt, Sym2.eq_iff]
        rcases hdir with hdir | hdir
        · exact Or.inl ⟨Subtype.ext (congrArg Prod.fst hdir), Subtype.ext (congrArg Prod.snd hdir)⟩
        · exact Or.inr ⟨Subtype.ext (congrArg Prod.fst hdir), Subtype.ext (congrArg Prod.snd hdir)⟩
      · rintro ⟨i, hik, heq⟩
        refine ⟨G.edgeList[i], ⟨i.val, Nat.lt_min.mpr ⟨hik, i.isLt⟩, rfl⟩, ?_⟩
        rw [edgeAt, Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2))
        · exact Or.inr (Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2)))

/-- Membership characterization of `(prefixGraph G k).edgeFinset`. -/
theorem mem_edgeFinset_prefixGraph (G : Graph) (k : ℕ) {e : Sym2 {v // v ∈ G.vertices}} :
    e ∈ (prefixGraph G k).edgeFinset ↔
      ∃ i : Fin G.edgeList.length, i.val < k ∧ edgeAt G i = e := by
  induction e using Sym2.ind with | _ u w =>
  simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, prefixGraph_adj]

/-- Every edge of `prefixGraph G k` is an edge of `G.induced`. -/
theorem edgeFinset_prefixGraph_subset (G : Graph) (k : ℕ) :
    (prefixGraph G k).edgeFinset ⊆ G.induced.edgeFinset := by
  intro e he
  obtain ⟨i, -, rfl⟩ := (mem_edgeFinset_prefixGraph G k).mp he
  exact edgeAt_mem_edgeFinset G i

/-- At `k = 0`, `prefixGraph G 0` has no edges. -/
@[simp, scoped grind =]
theorem edgeFinset_prefixGraph_zero (G : Graph) : (prefixGraph G 0).edgeFinset = ∅ := by
  ext e
  rw [mem_edgeFinset_prefixGraph]
  simp

/-- At `k = G.edgeList.length`, `prefixGraph G G.edgeList.length = G.induced`. -/
@[simp, scoped grind =]
theorem prefixGraph_length (G : Graph) : prefixGraph G G.edgeList.length = G.induced := by
  ext u w
  rw [prefixGraph_adj]
  constructor
  · rintro ⟨i, -, hi⟩
    have hmem := edgeAt_mem_edgeFinset G i
    rw [hi, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hmem
    exact hmem
  · intro hadj
    obtain ⟨i, hi⟩ := edgeAt_surj G (e := s(u, w)) (SimpleGraph.mem_edgeFinset.mpr hadj)
    exact ⟨i, i.isLt, hi⟩

/-- Deleting edge `k` from `prefixGraph G (k + 1)` recovers `prefixGraph G k`. -/
theorem prefixGraph_deleteEdges (G : Graph) {k : ℕ} (hk : k < G.edgeList.length) :
    (prefixGraph G (k + 1)).deleteEdges {edgeAt G ⟨k, hk⟩} = prefixGraph G k := by
  ext u w
  simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, prefixGraph_adj]
  constructor
  · rintro ⟨⟨i, hi, heq⟩, hne⟩
    refine ⟨i, ?_, heq⟩
    have hik : i.val ≠ k := fun h => hne (heq.symm.trans (congrArg (edgeAt G) (Fin.ext h)))
    omega
  · rintro ⟨i, hi, heq⟩
    refine ⟨⟨i, Nat.lt_succ_of_lt hi, heq⟩, fun h => ?_⟩
    have hik : i.val = k := congrArg Fin.val (edgeAt_injective G (heq.trans h))
    omega

/-- `prefixGraph G k` has exactly `k` edges whenever `k ≤ G.edgeList.length`. -/
@[simp, scoped grind =]
theorem card_edgeFinset_prefixGraph (G : Graph) {k : ℕ} (hk : k ≤ G.edgeList.length) :
    (prefixGraph G k).edgeFinset.card = k := by
  have heq : (prefixGraph G k).edgeFinset =
      (Finset.univ.filter fun i : Fin G.edgeList.length => i.val < k).image (edgeAt G) := by
    ext e
    simp only [mem_edgeFinset_prefixGraph, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
  rw [heq, Finset.card_image_of_injective _ (edgeAt_injective G), Fin.card_filter_val_lt,
    Nat.min_eq_right hk]

/-- Partition function of `prefixGraph G 0` is `1` for any edge weights `c`. -/
@[simp, scoped grind =]
theorem monomerDimerPartitionFn_prefixGraph_zero (G : Graph) (c : Sym2 {v // v ∈ G.vertices} → ℝ) :
    monomerDimerPartitionFn (prefixGraph G 0) c = 1 := by
  rw [monomerDimerPartitionFn_eq_sum, Finset.sum_eq_single_of_mem (emptyMatching (prefixGraph G 0))
    (Finset.mem_univ _)]
  · simp
  · intro M _ hne
    exact absurd (Subtype.ext (by
      rw [emptyMatching_val]
      exact Finset.subset_empty.mp (edgeFinset_prefixGraph_zero G ▸ M.property.1))) hne

end PrefixGraph

/-! ### Unary-weighted graphs -/

section UnaryWeights

/-- A framed graph with rational edge weights supplied as unary numerator and denominator lists
aligned with `graph.edgeList` (unspecified trailing entries default to `1`). -/
@[ext]
structure UnaryWeightedGraph where
  /-- Underlying framed graph. -/
  graph : Graph
  /-- Edge-weight numerators in unary, aligned with `graph.edgeList`. -/
  edgeWeightNum : List ℕ
  /-- Edge-weight denominators in unary, aligned with `graph.edgeList`. -/
  edgeWeightDen : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `UnaryWeightedGraph` with framed binary graph and unary weight lists. -/
enc_structure encUnaryWeightedGraph : UnaryWeightedGraph where
  graph : encGraph,
  edgeWeightNum : (encList encUnary),
  edgeWeightDen : (encList encUnary)

attribute [fun_prop] encUnaryWeightedGraph_graph_polyTime
  encUnaryWeightedGraph_edgeWeightNum_polyTime encUnaryWeightedGraph_edgeWeightDen_polyTime
  encUnaryWeightedGraph_mk_polyTime

/-- Positivity predicate on `UnaryWeightedGraph`: every supplied numerator and denominator is
strictly positive. -/
def UnaryWeightedGraph.IsPositive (x : UnaryWeightedGraph) : Prop :=
  (∀ a ∈ x.edgeWeightNum, 0 < a) ∧ (∀ b ∈ x.edgeWeightDen, 0 < b)

/-- Unfolding characterization of `UnaryWeightedGraph.IsPositive`. -/
theorem UnaryWeightedGraph.isPositive_iff (x : UnaryWeightedGraph) :
    x.IsPositive ↔ (∀ a ∈ x.edgeWeightNum, 0 < a) ∧ (∀ b ∈ x.edgeWeightDen, 0 < b) := by rfl

private def edgeNumAt (x : UnaryWeightedGraph) (i : ℕ) : ℕ :=
  max 1 (x.edgeWeightNum.getD i 1)

private def edgeDenAt (x : UnaryWeightedGraph) (i : ℕ) : ℕ :=
  max 1 (x.edgeWeightDen.getD i 1)

/-- Unary upper bound on edge-weight numerators (`≥ 1`). -/
def UnaryWeightedGraph.maxNum (x : UnaryWeightedGraph) : ℕ :=
  x.edgeWeightNum.foldl max 1

/-- Unary upper bound on edge-weight denominators (`≥ 1`). -/
def UnaryWeightedGraph.maxDen (x : UnaryWeightedGraph) : ℕ :=
  x.edgeWeightDen.foldl max 1

/-- Unfolding of `UnaryWeightedGraph.maxNum`. -/
theorem UnaryWeightedGraph.maxNum_eq (x : UnaryWeightedGraph) :
    x.maxNum = x.edgeWeightNum.foldl max 1 := by rfl

/-- Unfolding of `UnaryWeightedGraph.maxDen`. -/
theorem UnaryWeightedGraph.maxDen_eq (x : UnaryWeightedGraph) :
    x.maxDen = x.edgeWeightDen.foldl max 1 := by rfl

private theorem le_foldl_max_init (l : List ℕ) (init : ℕ) : init ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons a rest ih => exact (le_max_left init a).trans (ih (max init a))

private theorem posAt_bounds (l : List ℕ) (i : ℕ) :
    1 ≤ max 1 (l.getD i 1) ∧ max 1 (l.getD i 1) ≤ l.foldl max 1 := by
  have hmem : ∀ init, ∀ a ∈ l, a ≤ l.foldl max init := by
    induction l with
    | nil =>
      intro _ _ ha
      exact absurd ha List.not_mem_nil
    | cons b rest ih =>
      intro init a ha
      rcases List.mem_cons.mp ha with rfl | hrest
      · exact (le_max_right init a).trans (le_foldl_max_init rest _)
      · exact ih (max init b) a hrest
  refine ⟨le_max_left _ _, max_le (le_foldl_max_init l 1) ?_⟩
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact hmem 1 _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
    exact le_foldl_max_init l 1

private theorem posAt_eq_of_pos {l : List ℕ} (hl : ∀ a ∈ l, 0 < a) (i : ℕ) :
    max 1 (l.getD i 1) = l.getD i 1 := by
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact max_eq_right (hl _ (List.getElem_mem hi))
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
    simp

/-- `1 ≤ x.maxNum` unconditionally. -/
theorem UnaryWeightedGraph.one_le_maxNum (x : UnaryWeightedGraph) : 1 ≤ x.maxNum :=
  le_foldl_max_init x.edgeWeightNum 1

/-- `1 ≤ x.maxDen` unconditionally. -/
theorem UnaryWeightedGraph.one_le_maxDen (x : UnaryWeightedGraph) : 1 ≤ x.maxDen :=
  le_foldl_max_init x.edgeWeightDen 1

scoped grind_pattern UnaryWeightedGraph.one_le_maxNum => x.maxNum
scoped grind_pattern UnaryWeightedGraph.one_le_maxDen => x.maxDen

/-- Exact rational weight of an edge of `x.graph.induced` read from `x.edgeWeightNum` and
`x.edgeWeightDen` (defaulting to `1` outside `x.graph.induced.edgeFinset`). -/
noncomputable def UnaryWeightedGraph.edgeWeightRat (x : UnaryWeightedGraph)
    (e : Sym2 {v // v ∈ x.graph.vertices}) : ℚ :=
  if h : e ∈ x.graph.induced.edgeFinset then
    let i := (edgeEquiv x.graph).symm ⟨e, h⟩
    (x.edgeWeightNum.getD i.val 1 : ℚ) / (x.edgeWeightDen.getD i.val 1 : ℚ)
  else 1

/-- Real-valued edge weight function `(x.edgeWeightRat · : ℝ)` for `monomerDimerChain`. -/
noncomputable def UnaryWeightedGraph.edgeWeightReal (x : UnaryWeightedGraph)
    (e : Sym2 {v // v ∈ x.graph.vertices}) : ℝ :=
  (x.edgeWeightRat e : ℝ)

/-- Unfolding of `UnaryWeightedGraph.edgeWeightReal`. -/
theorem UnaryWeightedGraph.edgeWeightReal_eq (x : UnaryWeightedGraph)
    (e : Sym2 {v // v ∈ x.graph.vertices}) :
    x.edgeWeightReal e = (x.edgeWeightRat e : ℝ) := by rfl

/-- Value of `x.edgeWeightRat` on the `i`-th edge of `x.graph.edgeList`. -/
@[simp, scoped grind =]
theorem UnaryWeightedGraph.edgeWeightRat_edgeAt (x : UnaryWeightedGraph)
    (i : Fin x.graph.edgeList.length) :
    x.edgeWeightRat (edgeAt x.graph i) =
      (x.edgeWeightNum.getD i.val 1 : ℚ) / (x.edgeWeightDen.getD i.val 1 : ℚ) := by
  have hmem : edgeAt x.graph i ∈ x.graph.induced.edgeFinset := edgeAt_mem_edgeFinset x.graph i
  have hidx : (edgeEquiv x.graph).symm ⟨edgeAt x.graph i, hmem⟩ = i :=
    (edgeEquiv x.graph).symm_apply_apply i
  rw [edgeWeightRat, dite_eq_left hmem]
  dsimp only
  rw [hidx]

/-- Outside `x.graph.induced.edgeFinset`, `x.edgeWeightRat e = 1`. -/
@[simp]
theorem UnaryWeightedGraph.edgeWeightRat_of_notMem {x : UnaryWeightedGraph}
    {e : Sym2 {v // v ∈ x.graph.vertices}} (he : e ∉ x.graph.induced.edgeFinset) :
    x.edgeWeightRat e = 1 := by
  rw [edgeWeightRat, dite_eq_right he]

private theorem edgeWeightReal_edgeAt_of_isPositive {x : UnaryWeightedGraph} (hx : x.IsPositive)
    (i : Fin x.graph.edgeList.length) :
    x.edgeWeightReal (edgeAt x.graph i) = (edgeNumAt x i.val : ℝ) / (edgeDenAt x i.val : ℝ) := by
  rw [UnaryWeightedGraph.edgeWeightReal_eq, UnaryWeightedGraph.edgeWeightRat_edgeAt,
    edgeNumAt, edgeDenAt, posAt_eq_of_pos hx.1, posAt_eq_of_pos hx.2]
  push_cast
  rfl

/-- Real weight bounds for any vertex pair of a positive unary-weighted graph:
`1 / x.maxDen ≤ x.edgeWeightReal e ≤ x.maxNum` and `0 < x.edgeWeightReal e`. -/
theorem UnaryWeightedGraph.edgeWeightReal_bounds {x : UnaryWeightedGraph} (hx : x.IsPositive)
    (e : Sym2 {v // v ∈ x.graph.vertices}) :
    0 < x.edgeWeightReal e ∧
      (1 : ℝ) / (x.maxDen : ℝ) ≤ x.edgeWeightReal e ∧
      x.edgeWeightReal e ≤ (x.maxNum : ℝ) := by
  by_cases he : e ∈ x.graph.induced.edgeFinset
  · obtain ⟨i, rfl⟩ := edgeAt_surj x.graph he
    rw [edgeWeightReal_edgeAt_of_isPositive hx i]
    obtain ⟨ha1, haM⟩ := posAt_bounds x.edgeWeightNum i.val
    obtain ⟨hb1, hbM⟩ := posAt_bounds x.edgeWeightDen i.val
    have haR : (1 : ℝ) ≤ (edgeNumAt x i.val : ℝ) := by exact_mod_cast ha1
    have hbR : (1 : ℝ) ≤ (edgeDenAt x i.val : ℝ) := by exact_mod_cast hb1
    have haMR : (edgeNumAt x i.val : ℝ) ≤ x.maxNum := by exact_mod_cast haM
    have hbMR : (edgeDenAt x i.val : ℝ) ≤ x.maxDen := by exact_mod_cast hbM
    refine ⟨div_pos (by linarith) (by linarith), ?_, ?_⟩
    · rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    · rw [div_le_iff₀ (by linarith)]
      nlinarith
  · rw [UnaryWeightedGraph.edgeWeightReal_eq, UnaryWeightedGraph.edgeWeightRat_of_notMem he,
      Rat.cast_one]
    have hW : (1 : ℝ) ≤ (x.maxNum : ℝ) := by exact_mod_cast x.one_le_maxNum
    have hD : (1 : ℝ) ≤ (x.maxDen : ℝ) := by exact_mod_cast x.one_le_maxDen
    exact ⟨zero_lt_one, div_le_one_of_le₀ hD (by positivity), hW⟩

/-- Positivity of `x.edgeWeightReal` on every edge of `prefixGraph x.graph k`. -/
theorem UnaryWeightedGraph.edgeWeightReal_pos_prefix {x : UnaryWeightedGraph} (hx : x.IsPositive)
    (k : ℕ) : ∀ e ∈ (prefixGraph x.graph k).edgeFinset, 0 < x.edgeWeightReal e := fun e _ =>
  (x.edgeWeightReal_bounds hx e).1

/-- `UnaryWeightedGraph.maxNum` is computable in unary polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_maxNum :
    ComputableInPolyTime UnaryWeightedGraph.maxNum encUnaryWeightedGraph encUnary :=
  (ComputableInPolyTime.unary_foldl_max 1).comp (encUnaryWeightedGraph_edgeWeightNum_polyTime id')

/-- `UnaryWeightedGraph.maxDen` is computable in unary polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_maxDen :
    ComputableInPolyTime UnaryWeightedGraph.maxDen encUnaryWeightedGraph encUnary :=
  (ComputableInPolyTime.unary_foldl_max 1).comp (encUnaryWeightedGraph_edgeWeightDen_polyTime id')

end UnaryWeights

/-! ### Bit-vector matching representation and codec -/

section MatchingBits

/-- The edge set in `prefixGraph G k` selected by bit-vector `bs`. -/
def decodeMatchingSet (G : Graph) (k : ℕ) (bs : List Bool) :
    Finset (Sym2 {v // v ∈ G.vertices}) :=
  (Finset.univ.filter fun i : Fin G.edgeList.length => i.val < k ∧ bs.getD i.val false = true).image
    (edgeAt G)

/-- Membership in `decodeMatchingSet G k bs`. -/
theorem mem_decodeMatchingSet_iff (G : Graph) (k : ℕ) (bs : List Bool)
    {e : Sym2 {v // v ∈ G.vertices}} :
    e ∈ decodeMatchingSet G k bs ↔
      ∃ i : Fin G.edgeList.length, i.val < k ∧ bs.getD i.val false = true ∧ edgeAt G i = e := by
  simp only [decodeMatchingSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    and_assoc]

/-- `decodeMatchingSet G k bs` is always a subset of `(prefixGraph G k).edgeFinset`. -/
theorem decodeMatchingSet_subset (G : Graph) (k : ℕ) (bs : List Bool) :
    decodeMatchingSet G k bs ⊆ (prefixGraph G k).edgeFinset := by
  intro e he
  obtain ⟨i, hi, -, rfl⟩ := (mem_decodeMatchingSet_iff G k bs).mp he
  exact (mem_edgeFinset_prefixGraph G k).mpr ⟨i, hi, rfl⟩

/-- `edgeAt G i ∈ decodeMatchingSet G k bs` iff `i < k` and bit `i` of `bs` is `true`. -/
@[simp, scoped grind =]
theorem edgeAt_mem_decodeMatchingSet_iff (G : Graph) (k : ℕ) (bs : List Bool)
    (i : Fin G.edgeList.length) :
    edgeAt G i ∈ decodeMatchingSet G k bs ↔ i.val < k ∧ bs.getD i.val false = true := by
  rw [mem_decodeMatchingSet_iff]
  refine ⟨fun ⟨j, hj, hb, heq⟩ => ?_, fun ⟨hi, hb⟩ => ⟨i, hi, hb, rfl⟩⟩
  have := edgeAt_injective G heq
  subst this
  exact ⟨hj, hb⟩

/-- Validity invariant for a bit-vector representing a matching of `prefixGraph G k`. -/
def ValidMatchingBits (G : Graph) (k : ℕ) (bs : List Bool) : Prop :=
  bs.length = k ∧ IsEdgeMatching (prefixGraph G k) (decodeMatchingSet G k bs)

/-- Unfolding characterization of `ValidMatchingBits`. -/
theorem validMatchingBits_iff (G : Graph) (k : ℕ) (bs : List Bool) :
    ValidMatchingBits G k bs ↔
      bs.length = k ∧ IsEdgeMatching (prefixGraph G k) (decodeMatchingSet G k bs) := by rfl

/-- The all-false `k`-bit vector representing the empty matching of `prefixGraph G k`. -/
def emptyMatchingBits (k : ℕ) : List Bool :=
  List.replicate k false

/-- Unfolding of `emptyMatchingBits`. -/
theorem emptyMatchingBits_eq (k : ℕ) : emptyMatchingBits k = List.replicate k false := by rfl

/-- Length of `emptyMatchingBits k`. -/
@[simp, scoped grind =]
theorem length_emptyMatchingBits (k : ℕ) : (emptyMatchingBits k).length = k :=
  List.length_replicate

/-- `emptyMatchingBits k` decodes to the empty edge set. -/
@[simp, scoped grind =]
theorem decodeMatchingSet_emptyMatchingBits (G : Graph) (k : ℕ) :
    decodeMatchingSet G k (emptyMatchingBits k) = ∅ := by
  ext e
  simp only [mem_decodeMatchingSet_iff, Finset.notMem_empty, iff_false, not_exists, not_and]
  intro i _ hb _
  rw [emptyMatchingBits_eq, List.getD_eq_getElem?_getD, List.getElem?_replicate] at hb
  by_cases h : i.val < k <;> simp [h] at hb

/-- `emptyMatchingBits k` is always a valid matching bit-vector. -/
theorem validMatchingBits_emptyMatchingBits (G : Graph) (k : ℕ) :
    ValidMatchingBits G k (emptyMatchingBits k) :=
  ⟨length_emptyMatchingBits k, by
    rw [decodeMatchingSet_emptyMatchingBits]
    simpa only [emptyMatching_val] using (emptyMatching (prefixGraph G k)).property⟩

/-- Total decoder from bit-vectors to `GraphMatching (prefixGraph G k)`. -/
noncomputable def decodeMatching (G : Graph) (k : ℕ) (bs : List Bool) :
    GraphMatching (prefixGraph G k) :=
  if h : IsEdgeMatching (prefixGraph G k) (decodeMatchingSet G k bs) then
    ⟨decodeMatchingSet G k bs, h⟩
  else
    emptyMatching (prefixGraph G k)

/-- On valid bit-vectors, `(decodeMatching G k bs).val = decodeMatchingSet G k bs`. -/
theorem decodeMatching_val_of_valid {G : Graph} {k : ℕ} {bs : List Bool}
    (h : ValidMatchingBits G k bs) :
    (decodeMatching G k bs).val = decodeMatchingSet G k bs := by
  rw [decodeMatching, dite_eq_left h.2]

/-- On valid bit-vectors, `edgeAt G i ∈ (decodeMatching G k bs).val` iff `i < k` and bit `i` is
`true`. -/
theorem edgeAt_mem_decodeMatching_val_iff {G : Graph} {k : ℕ} {bs : List Bool}
    (h : ValidMatchingBits G k bs) (i : Fin G.edgeList.length) :
    edgeAt G i ∈ (decodeMatching G k bs).val ↔ i.val < k ∧ bs.getD i.val false = true := by
  rw [decodeMatching_val_of_valid h, edgeAt_mem_decodeMatchingSet_iff]

/-- `decodeMatching` sends `emptyMatchingBits k` to `emptyMatching (prefixGraph G k)`. -/
@[simp, scoped grind =]
theorem decodeMatching_emptyMatchingBits (G : Graph) (k : ℕ) :
    decodeMatching G k (emptyMatchingBits k) = emptyMatching (prefixGraph G k) := by
  apply Subtype.ext
  rw [decodeMatching_val_of_valid (validMatchingBits_emptyMatchingBits G k),
    decodeMatchingSet_emptyMatchingBits, emptyMatching_val]

/-- Encoder from `GraphMatching (prefixGraph G k)` to `k`-bit vectors. -/
noncomputable def encodeMatching (G : Graph) (k : ℕ) (M : GraphMatching (prefixGraph G k)) :
    List Bool :=
  (List.range k).map fun i =>
    if hi : i < G.edgeList.length then decide (edgeAt G ⟨i, hi⟩ ∈ M.val) else false

/-- `encodeMatching G k M` decodes back to `M.val`. -/
theorem decodeMatchingSet_encodeMatching {G : Graph} {k : ℕ}
    (M : GraphMatching (prefixGraph G k)) :
    decodeMatchingSet G k (encodeMatching G k M) = M.val := by
  ext e
  rw [mem_decodeMatchingSet_iff]
  constructor
  · rintro ⟨i, hik, hb, rfl⟩
    rw [encodeMatching, List.getD_eq_getElem _ _ (by simp [hik]), List.getElem_map,
      List.getElem_range, dite_eq_left i.isLt, decide_eq_true_eq] at hb
    exact hb
  · intro he
    obtain ⟨i, hik, rfl⟩ := (mem_edgeFinset_prefixGraph G k).mp (M.property.1 he)
    refine ⟨i, hik, ?_, rfl⟩
    rw [encodeMatching, List.getD_eq_getElem _ _ (by simp [hik]), List.getElem_map,
      List.getElem_range, dite_eq_left i.isLt, decide_eq_true_eq]
    exact he

/-- `encodeMatching G k M` is a valid matching bit-vector. -/
theorem validMatchingBits_encodeMatching {G : Graph} {k : ℕ}
    (M : GraphMatching (prefixGraph G k)) :
    ValidMatchingBits G k (encodeMatching G k M) :=
  ⟨by simp [encodeMatching], decodeMatchingSet_encodeMatching M ▸ M.property⟩

/-- Left inverse: `decodeMatching G k (encodeMatching G k M) = M`. -/
@[simp, scoped grind =]
theorem decodeMatching_encodeMatching {G : Graph} {k : ℕ}
    (M : GraphMatching (prefixGraph G k)) :
    decodeMatching G k (encodeMatching G k M) = M := by
  apply Subtype.ext
  rw [decodeMatching_val_of_valid (validMatchingBits_encodeMatching M),
    decodeMatchingSet_encodeMatching M]

/-- Right inverse: `encodeMatching G k (decodeMatching G k bs) = bs` on valid bit-vectors. -/
theorem encodeMatching_decodeMatching {G : Graph} {k : ℕ} (hk : k ≤ G.edgeList.length)
    {bs : List Bool} (h : ValidMatchingBits G k bs) :
    encodeMatching G k (decodeMatching G k bs) = bs := by
  refine List.ext_getElem (by simp [encodeMatching, h.1]) fun i hi hi' => ?_
  have hik : i < k := by simpa [encodeMatching] using hi
  have hiG : i < G.edgeList.length := hik.trans_le hk
  simp only [encodeMatching, List.getElem_map, List.getElem_range, dite_eq_left hiG,
    decodeMatching_val_of_valid h, edgeAt_mem_decodeMatchingSet_iff, hik, true_and,
    List.getD_eq_getElem _ _ hi']
  cases bs[i] <;> simp

end MatchingBits

/-! ### Executable monomer-dimer Markov-chain transition step -/

section StepPPT

private def setBit (bs : List Bool) (idx : ℕ) (b : Bool) : List Bool :=
  (List.range bs.length).map fun j => if j = idx then b else bs.getD j false

private theorem length_setBit (bs : List Bool) (idx : ℕ) (b : Bool) :
    (setBit bs idx b).length = bs.length := by
  simp [setBit]

private theorem getD_setBit (bs : List Bool) (idx j : ℕ) (b : Bool) :
    (setBit bs idx b).getD j false =
      if j < bs.length then (if j = idx then b else bs.getD j false) else false := by
  by_cases hj : j < bs.length
  · rw [List.getD_eq_getElem _ _ (by simp [setBit, hj])]
    simp [setBit, hj]
  · rw [List.getD_eq_default _ _ (by
        rw [length_setBit]
        omega)]
    simp [hj]

private def edgesShareVertex (e₁ e₂ : ℕ × ℕ) : Bool :=
  Graph.incident e₁ e₂.1 || Graph.incident e₁ e₂.2

private theorem edgesShareVertex_edgeAt_iff (G : Graph) (i j : Fin G.edgeList.length) :
    edgesShareVertex (G.edgeList.getD i.val (0, 0)) (G.edgeList.getD j.val (0, 0)) = true ↔
      ∃ v ∈ edgeAt G i, v ∈ edgeAt G j := by
  have hi := (Graph.of_mem_edgeList (List.getElem_mem i.isLt)).2.2
  rw [List.getD_eq_getElem _ _ i.isLt, List.getD_eq_getElem _ _ j.isLt]
  simp only [edgesShareVertex, Graph.incident, Bool.or_eq_true, decide_eq_true_eq, edgeAt,
    Sym2.mem_iff]
  constructor
  · rintro ((h | h) | (h | h))
    · exact ⟨⟨G.edgeList[i].1, hi.1⟩, Or.inl rfl, Or.inl (Subtype.ext h)⟩
    · exact ⟨⟨G.edgeList[i].2, hi.2⟩, Or.inr rfl, Or.inl (Subtype.ext h)⟩
    · exact ⟨⟨G.edgeList[i].1, hi.1⟩, Or.inl rfl, Or.inr (Subtype.ext h)⟩
    · exact ⟨⟨G.edgeList[i].2, hi.2⟩, Or.inr rfl, Or.inr (Subtype.ext h)⟩
  · rintro ⟨v, hv1 | hv1, hv2 | hv2⟩
    · exact Or.inl (Or.inl (congrArg Subtype.val (hv1.symm.trans hv2)))
    · exact Or.inr (Or.inl (congrArg Subtype.val (hv1.symm.trans hv2)))
    · exact Or.inl (Or.inr (congrArg Subtype.val (hv1.symm.trans hv2)))
    · exact Or.inr (Or.inr (congrArg Subtype.val (hv1.symm.trans hv2)))

private def incidentIndices (G : Graph) (k : ℕ) (bs : List Bool) (i : ℕ) : List ℕ :=
  let ei := G.edgeList.getD i (0, 0)
  (List.range k).filter fun j =>
    bs.getD j false && edgesShareVertex ei (G.edgeList.getD j (0, 0))

private theorem mem_incidentIndices_iff {G : Graph} {k : ℕ} (hk : k ≤ G.edgeList.length)
    (bs : List Bool) {i : Fin G.edgeList.length} {j : ℕ} :
    j ∈ incidentIndices G k bs i.val ↔
      ∃ hj : j < G.edgeList.length, j < k ∧
        edgeAt G ⟨j, hj⟩ ∈ incidentMatchingEdges (decodeMatchingSet G k bs) (edgeAt G i) := by
  simp only [incidentIndices, List.mem_filter, List.mem_range, Bool.and_eq_true,
    mem_incidentMatchingEdges, edgeAt_mem_decodeMatchingSet_iff]
  constructor
  · rintro ⟨hjk, hb, hsh⟩
    exact ⟨hjk.trans_le hk, hjk, ⟨hjk, hb⟩, (edgesShareVertex_edgeAt_iff G i ⟨j, _⟩).mp hsh⟩
  · rintro ⟨hjG, hjk, ⟨_, hb⟩, hsh⟩
    exact ⟨hjk, hb, (edgesShareVertex_edgeAt_iff G i ⟨j, hjG⟩).mpr hsh⟩

private theorem card_incidentMatchingEdges_eq {G : Graph} {k : ℕ} (hk : k ≤ G.edgeList.length)
    (bs : List Bool) (i : Fin G.edgeList.length) :
    (incidentMatchingEdges (decodeMatchingSet G k bs) (edgeAt G i)).card =
      (incidentIndices G k bs i.val).length := by
  have hnodup : (incidentIndices G k bs i.val).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  let idxOf : ∀ e ∈ incidentMatchingEdges (decodeMatchingSet G k bs) (edgeAt G i),
      Fin G.edgeList.length := fun e he =>
    (edgeEquiv G).symm ⟨e, edgeFinset_prefixGraph_subset G k
      (decodeMatchingSet_subset G k bs (mem_incidentMatchingEdges.mp he).1)⟩
  have hidxOf : ∀ e he, edgeAt G (idxOf e he) = e := fun e he =>
    congrArg Subtype.val ((edgeEquiv G).apply_symm_apply _)
  refine Finset.card_bij (fun e he => (idxOf e he).val) (fun e he => ?_)
    (fun e₁ he₁ e₂ he₂ heq => ?_) (fun j hj => ?_)
  · set idx := idxOf e he
    have hidx : edgeAt G idx = e := hidxOf e he
    have hmem := (mem_incidentMatchingEdges.mp he).1
    have hidxk := ((edgeAt_mem_decodeMatchingSet_iff G k bs idx).mp (hidx ▸ hmem)).1
    exact List.mem_toFinset.mpr
      ((mem_incidentIndices_iff hk bs).mpr ⟨idx.isLt, hidxk, hidx ▸ he⟩)
  · rw [← hidxOf e₁ he₁, ← hidxOf e₂ he₂]
    exact congrArg (edgeAt G) (Fin.ext heq)
  · obtain ⟨hjG, hjk, hmem⟩ := (mem_incidentIndices_iff hk bs).mp (List.mem_toFinset.mp hj)
    exact ⟨edgeAt G ⟨j, hjG⟩, hmem, congrArg Fin.val ((edgeEquiv G).symm_apply_apply ⟨j, hjG⟩)⟩

private theorem unique_incident_of_length_one {G : Graph} {k : ℕ} (hk : k ≤ G.edgeList.length)
    {bs : List Bool} {i : Fin G.edgeList.length}
    (h1 : (incidentIndices G k bs i.val).length = 1) :
    let j := (incidentIndices G k bs i.val).getD 0 0
    ∃ hjG : j < G.edgeList.length, j < k ∧
      incidentMatchingEdges (decodeMatchingSet G k bs) (edgeAt G i) = {edgeAt G ⟨j, hjG⟩} := by
  intro j
  have hjmem : j ∈ incidentIndices G k bs i.val := by
    rw [show j = (incidentIndices G k bs i.val)[0]'(by omega) from
      List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  obtain ⟨hjG, hjk, hjinc⟩ := (mem_incidentIndices_iff hk bs).mp hjmem
  obtain ⟨e', he'⟩ := Finset.card_eq_one.mp
    (show (incidentMatchingEdges (decodeMatchingSet G k bs) (edgeAt G i)).card = 1 by
      rw [card_incidentMatchingEdges_eq hk bs i, h1])
  have heq : edgeAt G ⟨j, hjG⟩ = e' := Finset.mem_singleton.mp (he' ▸ hjinc)
  exact ⟨hjG, hjk, he'.trans (by rw [heq])⟩

private theorem decodeMatchingSet_setBit_false {G : Graph} {k : ℕ} {bs : List Bool}
    (hlen : bs.length = k) {i : Fin G.edgeList.length} :
    decodeMatchingSet G k (setBit bs i.val false) =
      (decodeMatchingSet G k bs).erase (edgeAt G i) := by
  ext e
  simp only [mem_decodeMatchingSet_iff, Finset.mem_erase, getD_setBit, hlen]
  constructor
  · rintro ⟨j, hj, hb, rfl⟩
    rw [ite_eq_left hj] at hb
    by_cases hji : j.val = i.val
    · rw [ite_eq_left hji] at hb
      exact absurd hb Bool.false_ne_true
    · rw [ite_eq_right hji] at hb
      exact ⟨fun h => hji (Fin.ext_iff.mp (edgeAt_injective G h)), ⟨j, hj, hb, rfl⟩⟩
  · rintro ⟨hne, j, hj, hb, rfl⟩
    have hji : j.val ≠ i.val := fun h => hne (congrArg (edgeAt G) (Fin.ext h))
    exact ⟨j, hj, (ite_eq_left hj).trans ((ite_eq_right hji).trans hb), rfl⟩

private theorem decodeMatchingSet_setBit_true {G : Graph} {k : ℕ} {bs : List Bool}
    (hlen : bs.length = k) {i : Fin G.edgeList.length} (hi : i.val < k) :
    decodeMatchingSet G k (setBit bs i.val true) =
      insert (edgeAt G i) (decodeMatchingSet G k bs) := by
  ext e
  simp only [mem_decodeMatchingSet_iff, Finset.mem_insert, getD_setBit, hlen]
  constructor
  · rintro ⟨j, hj, hb, rfl⟩
    rw [ite_eq_left hj] at hb
    split_ifs at hb with hji
    · exact Or.inl (congrArg (edgeAt G) (Fin.ext hji))
    · exact Or.inr ⟨j, hj, hb, rfl⟩
  · rintro (rfl | ⟨j, hj, hb, rfl⟩)
    · exact ⟨i, hi, by rw [ite_eq_left hi, ite_eq_left rfl], rfl⟩
    · by_cases hji : j.val = i.val
      · exact ⟨i, hi, by rw [ite_eq_left hi, ite_eq_left rfl],
          congrArg (edgeAt G) (Fin.ext hji.symm)⟩
      · exact ⟨j, hj, (ite_eq_left hj).trans ((ite_eq_right hji).trans hb), rfl⟩

private noncomputable def monomerDimerEdgeStepPPT (x : UnaryWeightedGraph) (k B i : ℕ)
    (bs : List Bool) : ProbComp (List Bool) :=
  let a := edgeNumAt x i
  let b := edgeDenAt x i
  if bs.getD i false then
    (fun acc => if acc then setBit bs i false else bs) <$>
      sampleRationalCoin B b (b + a)
  else
    let inc := incidentIndices x.graph k bs i
    if inc.length = 0 then
      (fun acc => if acc then setBit bs i true else bs) <$>
        sampleRationalCoin B a (b + a)
    else if inc.length = 1 then
      let j := inc.getD 0 0
      let aj := edgeNumAt x j
      let bj := edgeDenAt x j
      (fun acc => if acc then setBit (setBit bs j false) i true else bs) <$>
        sampleRationalCoin B (a * bj) (a * bj + aj * b)
    else
      pure bs

private noncomputable def monomerDimerBaseStepPPT (x : UnaryWeightedGraph) (k B : ℕ)
    (bs : List Bool) : ProbComp (List Bool) :=
  if k = 0 then pure bs
  else do
    let idxOpt ← ProbComp.sampleUniformInterval k B
    if idxOpt.isSome then
      monomerDimerEdgeStepPPT x k B (idxOpt.getD 0) bs
    else
      pure bs

/-- Lazy strict PPT monomer-dimer Markov-chain transition step on the first `k` edges of
`x.graph.edgeList` with `B`-bit dyadic precision ([JerrumSinclair1989], Section 4,
pp. 1163--1164). -/
noncomputable def monomerDimerStepPPT (x : UnaryWeightedGraph) (k B : ℕ)
    (bs : List Bool) : ProbComp (List Bool) :=
  if k = 0 then pure bs else lazyStepPPT (monomerDimerBaseStepPPT x k B) bs

/-- At `k = 0`, `monomerDimerStepPPT` returns `pure bs`. -/
@[simp, scoped grind =]
theorem monomerDimerStepPPT_zero (x : UnaryWeightedGraph) (B : ℕ) (bs : List Bool) :
    monomerDimerStepPPT x 0 B bs = pure bs := by
  simp [monomerDimerStepPPT]

private theorem mem_support_coin_branch {B a b : ℕ} {bs bs₁ bs' : List Bool}
    (h : bs' ∈ (ProbComp.eval ((fun acc => if acc then bs₁ else bs) <$>
      sampleRationalCoin B a b)).support) : bs' = bs₁ ∨ bs' = bs := by
  rw [ProbComp.eval_map, PMF.mem_support_map_iff] at h
  obtain ⟨acc, -, rfl⟩ := h
  cases acc
  · exact Or.inr rfl
  · exact Or.inl rfl

private theorem validMatchingBits_of_mem_support_edgeStep {x : UnaryWeightedGraph} {k B : ℕ}
    (hk : k ≤ x.graph.edgeList.length) {i : ℕ} (hi : i < k) {bs bs' : List Bool}
    (hbs : ValidMatchingBits x.graph k bs)
    (hnext : bs' ∈ (ProbComp.eval (monomerDimerEdgeStepPPT x k B i bs)).support) :
    ValidMatchingBits x.graph k bs' := by
  have hiG : i < x.graph.edgeList.length := hi.trans_le hk
  set M := decodeMatching x.graph k bs
  have hM := decodeMatching_val_of_valid hbs
  have heG : edgeAt x.graph ⟨i, hiG⟩ ∈ (prefixGraph x.graph k).edgeFinset :=
    (mem_edgeFinset_prefixGraph x.graph k).mpr ⟨⟨i, hiG⟩, hi, rfl⟩
  unfold monomerDimerEdgeStepPPT at hnext
  by_cases hbit : bs.getD i false = true
  · rw [ite_eq_left hbit] at hnext
    rcases mem_support_coin_branch hnext with rfl | rfl
    · refine ⟨by rw [length_setBit, hbs.1], ?_⟩
      rw [decodeMatchingSet_setBit_false (i := ⟨i, hiG⟩) hbs.1, ← hM, ← eraseMatching_val]
      exact (eraseMatching M (edgeAt x.graph ⟨i, hiG⟩)).property
    · exact hbs
  · rw [ite_eq_right hbit] at hnext
    by_cases h0 : (incidentIndices x.graph k bs i).length = 0
    · rw [ite_eq_left h0] at hnext
      rcases mem_support_coin_branch hnext with rfl | rfl
      · have hinc0 : incidentMatchingEdges M.val (edgeAt x.graph ⟨i, hiG⟩) = ∅ :=
          Finset.card_eq_zero.mp (by rw [hM, card_incidentMatchingEdges_eq hk bs ⟨i, hiG⟩, h0])
        refine ⟨by rw [length_setBit, hbs.1], ?_⟩
        rw [decodeMatchingSet_setBit_true (i := ⟨i, hiG⟩) hbs.1 hi, ← hM, ← insertMatching_val]
        exact (insertMatching M heG hinc0).property
      · exact hbs
    · rw [ite_eq_right h0] at hnext
      by_cases h1 : (incidentIndices x.graph k bs i).length = 1
      · rw [ite_eq_left h1] at hnext
        rcases mem_support_coin_branch hnext with rfl | rfl
        · obtain ⟨hjG, -, hinc1⟩ := unique_incident_of_length_one hk (i := ⟨i, hiG⟩) h1
          have hinc1' : incidentMatchingEdges M.val (edgeAt x.graph ⟨i, hiG⟩) =
              {edgeAt x.graph ⟨(incidentIndices x.graph k bs i).getD 0 0, hjG⟩} := hM ▸ hinc1
          refine ⟨by rw [length_setBit, length_setBit, hbs.1], ?_⟩
          rw [decodeMatchingSet_setBit_true (i := ⟨i, hiG⟩) (by rw [length_setBit, hbs.1]) hi,
            decodeMatchingSet_setBit_false (i := ⟨_, hjG⟩) hbs.1, ← hM,
            ← shiftMatching_val M heG hinc1']
          exact (shiftMatching M heG hinc1').property
        · exact hbs
      · rw [ite_eq_right h1, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hnext
        exact hnext ▸ hbs

/-- `monomerDimerStepPPT` preserves `ValidMatchingBits x.graph k`. -/
theorem validMatchingBits_of_mem_support_monomerDimerStepPPT {x : UnaryWeightedGraph} {k B : ℕ}
    (hk : k ≤ x.graph.edgeList.length) {bs bs' : List Bool}
    (hbs : ValidMatchingBits x.graph k bs)
    (hnext : bs' ∈ (ProbComp.eval (monomerDimerStepPPT x k B bs)).support) :
    ValidMatchingBits x.graph k bs' := by
  by_cases hk0 : k = 0
  · subst hk0
    simp only [monomerDimerStepPPT_zero, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hnext
    exact hnext ▸ hbs
  · rw [monomerDimerStepPPT, ite_eq_right hk0, mem_support_lazyStepPPT_iff] at hnext
    rcases hnext with rfl | hbase
    · exact hbs
    · rw [monomerDimerBaseStepPPT, ite_eq_right hk0, ProbComp.eval_bind,
        PMF.mem_support_bind_iff] at hbase
      obtain ⟨idxOpt, hopt, hstep⟩ := hbase
      cases idxOpt with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
          PMF.mem_support_pure_iff] at hstep
        exact hstep ▸ hbs
      | some i =>
        simp only [Option.isSome_some, ↓reduceIte, Option.getD_some] at hstep
        exact validMatchingBits_of_mem_support_edgeStep hk
          (ProbComp.lt_of_mem_support_sampleUniformInterval hopt) hbs hstep

/-! ### Strict PPT certification of `monomerDimerStepPPT` -/

private theorem computableInPolyTime_setBit {α : Type} {enc : α ↪ List Bool}
    {bs : α → List Bool} {idx : α → ℕ} {b : α → Bool}
    (hbs : ComputableInPolyTime bs enc encBits)
    (hidx : ComputableInPolyTime idx enc encUnary)
    (hb : ComputableInPolyTime b enc encBool) :
    ComputableInPolyTime (fun a => setBit (bs a) (idx a) (b a)) enc encBits := by
  unfold setBit
  refine mapToBitsWithInput (range.comp (length_bits_comp hbs)) ?_
  have hcond : ComputableInPolyTime (fun p : α × ℕ => decide (p.2 = idx p.1))
      (encProd enc encUnary) encBool :=
    (snd enc encUnary).decide_eq' (hidx.comp (fst enc encUnary))
  exact hcond.ite_decide (hb.comp (fst enc encUnary))
    (bitsGetDWithInput (hbs.comp (fst enc encUnary)) (snd enc encUnary) false)

private theorem computableInPolyTime_incidentIndices {α : Type} {enc : α ↪ List Bool}
    {G : α → Graph} {k : α → ℕ} {bs : α → List Bool} {i : α → ℕ}
    (hG : ComputableInPolyTime G enc encGraph)
    (hk : ComputableInPolyTime k enc encUnary)
    (hbs : ComputableInPolyTime bs enc encBits)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a => incidentIndices (G a) (k a) (bs a) (i a))
      enc (encList encUnary) := by
  have hsh : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => edgesShareVertex p.1 p.2)
      (encProd (encProd encNat encNat) (encProd encNat encNat)) encBool := by
    unfold edgesShareVertex Graph.incident
    fun_prop
  unfold incidentIndices
  have hEL : ComputableInPolyTime (fun a => (G a).edgeList) enc (encList (encProd encNat encNat)) :=
    Graph.computableInPolyTime_edgeList.comp hG
  refine filterWithInput (range.comp hk) ?_
  have hbit := bitsGetDWithInput (hbs.comp (fst enc encUnary)) (snd enc encUnary) false
  have hei := listGetDWithInput (hEL.comp (fst enc encUnary)) (hi.comp (fst enc encUnary)) (0, 0)
  have hej := listGetDWithInput (hEL.comp (fst enc encUnary)) (snd enc encUnary) (0, 0)
  exact bool_and' hbit (hsh.comp (hei.prod hej))

private theorem isPPTOn_monomerDimerEdgeStepPPT {α : Type} {enc : α ↪ List Bool}
    {x : α → UnaryWeightedGraph} {k B i : α → ℕ} {bs : α → List Bool}
    (hx : ComputableInPolyTime x enc encUnaryWeightedGraph)
    (hk : ComputableInPolyTime k enc encUnary)
    (hB : ComputableInPolyTime B enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary)
    (hbs : ComputableInPolyTime bs enc encBits) :
    IsPPTOn enc encBits (fun a => monomerDimerEdgeStepPPT (x a) (k a) (B a) (i a) (bs a)) := by
  have hNum (idx : α → ℕ) (hidx : ComputableInPolyTime idx enc encUnary) :
      ComputableInPolyTime (fun a => edgeNumAt (x a) (idx a)) enc encUnary :=
    unary_max' (const 1)
      (listGetDWithInput (encUnaryWeightedGraph_edgeWeightNum_polyTime hx) hidx 1)
  have hDen (idx : α → ℕ) (hidx : ComputableInPolyTime idx enc encUnary) :
      ComputableInPolyTime (fun a => edgeDenAt (x a) (idx a)) enc encUnary :=
    unary_max' (const 1)
      (listGetDWithInput (encUnaryWeightedGraph_edgeWeightDen_polyTime hx) hidx 1)
  have mkBranch {num den : α → ℕ} {upd : α → List Bool}
      (hnum : ComputableInPolyTime num enc encUnary)
      (hden : ComputableInPolyTime den enc encUnary)
      (hupd : ComputableInPolyTime upd enc encBits) :
      IsPPTOn enc encBits (fun a =>
        (fun acc => if acc then upd a else bs a) <$>
          sampleRationalCoin (B a) (num a) (den a)) :=
    (isPPTOn_sampleRationalCoin hB (unary_to_binary.comp hnum) (unary_to_binary.comp hden)).map_with
      (f := fun a acc => if acc then upd a else bs a)
      (by
        simpa only [Function.comp_def] using
          (snd enc encBool).ite (hupd.comp (fst enc encBool)) (hbs.comp (fst enc encBool)))
  have ha := hNum i hi
  have hb := hDen i hi
  have hinc := computableInPolyTime_incidentIndices (encUnaryWeightedGraph_graph_polyTime hx)
    hk hbs hi
  have hlen := (length_list encUnary).comp hinc
  have hj := listGetDWithInput hinc (const 0) 0
  unfold monomerDimerEdgeStepPPT
  exact IsPPTOn.cond (bitsGetDWithInput hbs hi false)
    (mkBranch hb (unary_add' hb ha) (computableInPolyTime_setBit hbs hi (const false)))
    (IsPPTOn.ite (hlen.decide_eq' (const 0))
      (mkBranch ha (unary_add' hb ha) (computableInPolyTime_setBit hbs hi (const true)))
      (IsPPTOn.ite (hlen.decide_eq' (const 1))
        (mkBranch (unary_mul' ha (hDen _ hj))
          (unary_add' (unary_mul' ha (hDen _ hj)) (unary_mul' (hNum _ hj) hb))
          (computableInPolyTime_setBit (computableInPolyTime_setBit hbs hj (const false))
            hi (const true)))
        hbs.isPPTOn))

/-- `monomerDimerStepPPT` is uniformly strict PPT in `((x, (k, B)), bs)` with unary `k, B` and
raw bit-vector state `encBits`. -/
@[program_certificate]
theorem isPPTOn_monomerDimerStepPPT :
    IsPPTOn
      (encProd (encProd encUnaryWeightedGraph (encProd encUnary encUnary)) encBits) encBits
      (fun p => monomerDimerStepPPT p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  let encP := encProd encUnaryWeightedGraph (encProd encUnary encUnary)
  let encIn := encProd encP encBits
  have hx : ComputableInPolyTime (fun p : (UnaryWeightedGraph × ℕ × ℕ) × List Bool => p.1.1)
      encIn encUnaryWeightedGraph := (fst encP encBits).fst'
  have hk : ComputableInPolyTime (fun p : (UnaryWeightedGraph × ℕ × ℕ) × List Bool => p.1.2.1)
      encIn encUnary := (fst encP encBits).snd'.fst'
  have hB : ComputableInPolyTime (fun p : (UnaryWeightedGraph × ℕ × ℕ) × List Bool => p.1.2.2)
      encIn encUnary := (fst encP encBits).snd'.snd'
  have hbs : ComputableInPolyTime (fun p : (UnaryWeightedGraph × ℕ × ℕ) × List Bool => p.2)
      encIn encBits := snd encP encBits
  have hbase : IsPPTOn encIn encBits
      (fun p => monomerDimerBaseStepPPT p.1.1 p.1.2.1 p.1.2.2 p.2) := by
    unfold monomerDimerBaseStepPPT
    refine IsPPTOn.ite (hk.decide_eq' (const 0)) hbs.isPPTOn ?_
    refine (isPPTOn_sampleUniformInterval hk hB).bind_with ?_
    refine IsPPTOn.cond (optionIsSome (snd encIn (encSilentOption encUnary))) ?_
      (hbs.comp (fst encIn (encSilentOption encUnary))).isPPTOn
    exact isPPTOn_monomerDimerEdgeStepPPT
      (hx.comp (fst encIn _)) (hk.comp (fst encIn _)) (hB.comp (fst encIn _))
      ((optionGetD encUnary).comp ((snd encIn _).prod (const 0)))
      (hbs.comp (fst encIn _))
  unfold monomerDimerStepPPT
  exact IsPPTOn.ite (hk.decide_eq' (const 0)) hbs.isPPTOn
    (isPPTOn_lazyStepPPT (input := encP) (stateEncoding := encBits)
      (step := fun a bs => monomerDimerBaseStepPPT a.1 a.2.1 a.2.2 bs) hbase)

private theorem length_of_mem_support_stepPPT {x : UnaryWeightedGraph} {k B : ℕ}
    {bs bs' : List Bool} (hlen : bs.length = k)
    (hnext : bs' ∈ (ProbComp.eval (monomerDimerStepPPT x k B bs)).support) :
    bs'.length = k := by
  by_cases hk0 : k = 0
  · subst hk0
    simp only [monomerDimerStepPPT_zero, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hnext
    exact hnext ▸ hlen
  · rw [monomerDimerStepPPT, ite_eq_right hk0, mem_support_lazyStepPPT_iff] at hnext
    rcases hnext with rfl | hbase
    · exact hlen
    · rw [monomerDimerBaseStepPPT, ite_eq_right hk0, ProbComp.eval_bind,
        PMF.mem_support_bind_iff] at hbase
      obtain ⟨idxOpt, -, hstep⟩ := hbase
      cases idxOpt with
      | none =>
        have heq : bs' = bs := by
          simpa [ProbComp.eval_pure, PMF.mem_support_pure_iff] using hstep
        exact heq ▸ hlen
      | some i =>
        simp only [Option.isSome_some, ↓reduceIte, Option.getD_some,
          monomerDimerEdgeStepPPT] at hstep
        split_ifs at hstep
        · rcases mem_support_coin_branch hstep with rfl | rfl <;> simp [length_setBit, hlen]
        · rcases mem_support_coin_branch hstep with rfl | rfl <;> simp [length_setBit, hlen]
        · rcases mem_support_coin_branch hstep with rfl | rfl <;> simp [length_setBit, hlen]
        · have heq : bs' = bs := by
            simpa [ProbComp.eval_pure, PMF.mem_support_pure_iff] using hstep
          exact heq ▸ hlen

/-- Iterating `monomerDimerStepPPT` from `emptyMatchingBits k` for `steps` steps is uniformly
strict PPT in `(x, (k, (steps, B)))` with unary `k, steps, B`. -/
@[program_certificate]
theorem isPPTOn_simulate_monomerDimerStepPPT :
    IsPPTOn
      (encProd encUnaryWeightedGraph (encProd encUnary (encProd encUnary encUnary))) encBits
      (fun q => OracleComp.iterate q.2.2.1
        (monomerDimerStepPPT q.1 q.2.1 q.2.2.2) (emptyMatchingBits q.2.1)) := by
  let encIn := encProd encUnaryWeightedGraph (encProd encUnary (encProd encUnary encUnary))
  have hstep : IsPPTOn (encProd encIn encBits) encBits
      (fun p => monomerDimerStepPPT p.1.1 p.1.2.1 p.1.2.2.2 p.2) :=
    isPPTOn_monomerDimerStepPPT.preprocess
      (prepare := fun p : (UnaryWeightedGraph × ℕ × ℕ × ℕ) × List Bool =>
        ((p.1.1, (p.1.2.1, p.1.2.2.2)), p.2))
      (by polytime)
  have hsteps : ComputableInPolyTime
      (fun q : UnaryWeightedGraph × ℕ × ℕ × ℕ => q.2.2.1) encIn encUnary := by polytime
  have hinit : ComputableInPolyTime
      (fun q : UnaryWeightedGraph × ℕ × ℕ × ℕ => emptyMatchingBits q.2.1) encIn encBits :=
    (bitsReplicate false).comp (by polytime)
  have hsize : PolyBounded (fun q : UnaryWeightedGraph × ℕ × ℕ × ℕ => (encIn q).length)
      (fun q => q.2.1) := by
    have hcomp : ComputableInPolyTime (fun q : UnaryWeightedGraph × ℕ × ℕ × ℕ => q.2.1)
        encIn encUnary := by polytime
    simpa only [encUnary_apply, List.length_replicate] using hcomp.polyBounded_length
  exact (isPPTOn_simulateChain_of_length_le (input := encIn) (stateEncoding := encBits)
    (steps := fun q => q.2.2.1) (initial := fun q => emptyMatchingBits q.2.1)
    (step := fun q bs => monomerDimerStepPPT q.1 q.2.1 q.2.2.2 bs)
    hsteps hinit hstep (fun q bs => bs.length = q.2.1)
    (fun q => length_emptyMatchingBits q.2.1)
    (fun _ _ hlen _ hnext => length_of_mem_support_stepPPT hlen hnext)
    hsize (fun _ _ h => by simpa [encBits_apply] using h.le)).1

end StepPPT

/-! ### Total-variation accuracy against `monomerDimerChain` -/

section StepAccuracy

/-- Decoded `GraphMatching (prefixGraph x.graph k)` realization of `monomerDimerStepPPT`. -/
noncomputable def monomerDimerStepFn (x : UnaryWeightedGraph) (k B : ℕ)
    (M : GraphMatching (prefixGraph x.graph k)) :
    ProbComp (GraphMatching (prefixGraph x.graph k)) :=
  decodeMatching x.graph k <$> monomerDimerStepPPT x k B (encodeMatching x.graph k M)

/-- Unfolding of `monomerDimerStepFn`. -/
theorem monomerDimerStepFn_eq (x : UnaryWeightedGraph) (k B : ℕ)
    (M : GraphMatching (prefixGraph x.graph k)) :
    monomerDimerStepFn x k B M =
      decodeMatching x.graph k <$> monomerDimerStepPPT x k B (encodeMatching x.graph k M) := by rfl

/-- Iterating `monomerDimerStepPPT` on valid bit-vectors and decoding equals iterating
`monomerDimerStepFn` on the decoded matching. -/
theorem eval_map_decodeMatching_iterate_monomerDimerStepPPT {x : UnaryWeightedGraph} {k : ℕ}
    (hk : k ≤ x.graph.edgeList.length) (B steps : ℕ) {bs : List Bool}
    (hbs : ValidMatchingBits x.graph k bs) :
    (ProbComp.eval (OracleComp.iterate steps (monomerDimerStepPPT x k B) bs)).map
        (decodeMatching x.graph k) =
      ProbComp.eval (OracleComp.iterate steps (monomerDimerStepFn x k B)
        (decodeMatching x.graph k bs)) := by
  induction steps generalizing bs with
  | zero => simp
  | succ steps ih =>
    rw [OracleComp.iterate_succ_bind, OracleComp.iterate_succ_bind, ProbComp.eval_bind,
      ProbComp.eval_bind, PMF.map_bind, monomerDimerStepFn_eq, ProbComp.eval_map, PMF.bind_map,
      encodeMatching_decodeMatching hk hbs]
    ext M
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun bs' => ?_
    by_cases hmem : bs' ∈ (ProbComp.eval (monomerDimerStepPPT x k B bs)).support
    · exact congrArg _
        (DFunLike.congr_fun
          (ih (validMatchingBits_of_mem_support_monomerDimerStepPPT hk hbs hmem)) M)
    · rw [PMF.mem_support_iff, not_not] at hmem
      simp [hmem]

private theorem closeTo_ratCoin_update {G : Graph} {k B a b c d num den : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hnum : num = a * d) (hden : den = a * d + c * b)
    {M M' : GraphMatching (prefixGraph G k)} {bs' : List Bool}
    (hlen : bs'.length = k) (hset : decodeMatchingSet G k bs' = M'.val) :
    CloseTo
      ((ProbComp.eval ((fun acc : Bool => if acc then bs' else encodeMatching G k M) <$>
          sampleRationalCoin B num den)).map (decodeMatching G k))
      ((acceptCoin (ENNReal.ofReal (((a : ℝ) / b) / ((a : ℝ) / b + (c : ℝ) / d)))).map
        fun acc : Bool => if acc then M' else M)
      (ENNReal.ofReal ((1 / 2 : ℝ) ^ B)) := by
  subst hnum hden
  have hratio : ((a : ℝ) / b) / ((a : ℝ) / b + (c : ℝ) / d) =
      ((a * d : ℕ) : ℝ) / ((a * d + c * b : ℕ) : ℝ) := by
    push_cast
    field_simp [show (a : ℝ) * d + c * b ≠ 0 by positivity]
  rw [ProbComp.eval_map, PMF.map_comp, hratio, ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
    show (decodeMatching G k ∘ fun acc : Bool => if acc then bs' else encodeMatching G k M) =
        fun acc : Bool => if acc then M' else M from funext fun acc => by
      cases acc <;> simp [Subtype.ext_iff, decodeMatching_val_of_valid ⟨hlen, hset ▸ M'.property⟩,
        hset]]
  exact (closeTo_of_dist_le_ofReal (dist_eval_sampleRationalCoin_acceptCoin B _ _)).map _

private theorem closeTo_decode_edgeStep {x : UnaryWeightedGraph} (hx : x.IsPositive)
    {k : ℕ} (hk : k ≤ x.graph.edgeList.length) (B : ℕ) {i : ℕ} (hi : i < k)
    (M : GraphMatching (prefixGraph x.graph k)) :
    CloseTo
      ((ProbComp.eval (monomerDimerEdgeStepPPT x k B i (encodeMatching x.graph k M))).map
        (decodeMatching x.graph k))
      (monomerDimerEdgeStep (prefixGraph x.graph k) x.edgeWeightReal
        (edgeAt x.graph ⟨i, hi.trans_le hk⟩) M)
      (ENNReal.ofReal ((1 / 2 : ℝ) ^ B)) := by
  have hiG := hi.trans_le hk
  set e := edgeAt x.graph ⟨i, hiG⟩
  set bs := encodeMatching x.graph k M
  have hbs := (validMatchingBits_encodeMatching M).1
  have hM := decodeMatchingSet_encodeMatching M
  have heG := (mem_edgeFinset_prefixGraph x.graph k).mpr ⟨⟨i, hiG⟩, hi, rfl⟩
  have hbit_iff : bs.getD i false = true ↔ e ∈ M.val := by simp [e, bs, hi, ← hM]
  have pN (j : ℕ) : 0 < edgeNumAt x j := (posAt_bounds x.edgeWeightNum j).1
  have pD (j : ℕ) : 0 < edgeDenAt x j := (posAt_bounds x.edgeWeightDen j).1
  have hW := edgeWeightReal_edgeAt_of_isPositive hx
  have hlen (j : ℕ) (b : Bool) : (setBit bs j b).length = k := by rw [length_setBit, hbs]
  dsimp only [monomerDimerEdgeStepPPT]
  split_ifs with hbit h0 h1
  · rw [monomerDimerEdgeStep_of_mem _ _ M (hbit_iff.mp hbit), hW ⟨i, hiG⟩]
    simpa only [Nat.cast_one, div_one] using closeTo_ratCoin_update Nat.one_pos Nat.one_pos
      (pN i) (pD i) (by omega) (by omega) (hlen i false)
      (by rw [decodeMatchingSet_setBit_false (i := ⟨i, hiG⟩) hbs, hM, eraseMatching_val])
  · rw [monomerDimerEdgeStep_of_disjoint _ _ M heG (Finset.card_eq_zero.mp
        ((hM ▸ card_incidentMatchingEdges_eq hk bs ⟨i, hiG⟩).trans h0)),
      hW ⟨i, hiG⟩, add_comm (1 : ℝ)]
    simpa only [Nat.cast_one, div_one] using closeTo_ratCoin_update (pN i) (pD i) Nat.one_pos
      Nat.one_pos (by omega) (by omega) (hlen i true)
      (by rw [insertMatching_val, decodeMatchingSet_setBit_true (i := ⟨i, hiG⟩) hbs hi, hM])
  · obtain ⟨hjG, _, hinc1⟩ := unique_incident_of_length_one hk (i := ⟨i, hiG⟩) h1
    set j := (incidentIndices x.graph k bs i).getD 0 0
    rw [monomerDimerEdgeStep_of_unique_incident _ _ M heG (fun h => hbit (hbit_iff.mpr h))
        (hM ▸ hinc1), hW ⟨i, hiG⟩, hW ⟨j, hjG⟩]
    exact closeTo_ratCoin_update (pN i) (pD i) (pN j) (pD j) rfl rfl
      (by rw [length_setBit, hlen j false])
      (by rw [shiftMatching_val, decodeMatchingSet_setBit_true (i := ⟨i, hiG⟩) (hlen j false) hi,
        decodeMatchingSet_setBit_false (i := ⟨j, hjG⟩) hbs, hM])
  · have hcard : (incidentMatchingEdges M.val e).card = (incidentIndices x.graph k bs i).length :=
      hM ▸ card_incidentMatchingEdges_eq hk bs ⟨i, hiG⟩
    rw [ProbComp.eval_pure, PMF.pure_map, decodeMatching_encodeMatching M,
      monomerDimerEdgeStep_of_two_incident _ _ M (by omega)]
    exact (CloseTo.refl _).mono zero_le

private theorem closeTo_sampleUniformInterval_option {k : ℕ} (hk : 0 < k) (B : ℕ) :
    CloseTo (ProbComp.eval (ProbComp.sampleUniformInterval k B))
      ((@PMF.uniformOfFintype (Fin k) _ ⟨⟨0, hk⟩⟩).map fun i => some i.val)
      (ENNReal.ofReal ((1 / 2 : ℝ) ^ B)) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  refine CloseTo.of_le_apply (by positivity) fun
    | none => by simp [PMF.map_apply]
    | some i => by
      by_cases hi : i < k
      · simpa [PMF.map_apply_eq_of_unique _ (a₀ := ⟨i, hi⟩) rfl (fun _ _ h => Fin.ext
          (Option.some.inj h)), ← div_eq_mul_inv, ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hk)]
          using ProbComp.le_eval_sampleUniformInterval_some hk B hi
      · rw [PMF.map_apply_eq_zero_of_forall_ne _ (f := fun j : Fin k => some j.val) (b := some i)
          fun j _ h => hi (Option.some.inj h ▸ j.isLt)]
        simp

private theorem dist_eval_baseStep_le {x : UnaryWeightedGraph} (hx : x.IsPositive)
    {k : ℕ} (hkpos : 0 < k) (hk : k ≤ x.graph.edgeList.length) (B : ℕ)
    (M : GraphMatching (prefixGraph x.graph k)) :
    dist
      ((ProbComp.eval (monomerDimerBaseStepPPT x k B (encodeMatching x.graph k M))).map
        (decodeMatching x.graph k))
      (monomerDimerBaseChain (prefixGraph x.graph k) x.edgeWeightReal M) ≤
      2 * (1 / 2 : ℝ) ^ B := by
  have : Nonempty (Fin k) := ⟨⟨0, hkpos⟩⟩
  have hE := Finset.card_pos.mp ((card_edgeFinset_prefixGraph x.graph hk).symm ▸ hkpos)
  have : Nonempty (prefixGraph x.graph k).edgeFinset := Finset.nonempty_coe_sort.mpr hE
  refine (closeTo_ofReal_iff_dist_le (by positivity)).mp ?_
  rw [two_mul, ENNReal.ofReal_add (by positivity) (by positivity), monomerDimerBaseStepPPT,
    ite_eq_right hkpos.ne', ProbComp.eval_bind, PMF.map_bind,
    show monomerDimerBaseChain (prefixGraph x.graph k) x.edgeWeightReal M =
        ((PMF.uniformOfFintype (Fin k)).map fun i => some i.val).bind fun o =>
          if h : o.getD 0 < x.graph.edgeList.length then
            monomerDimerEdgeStep _ x.edgeWeightReal (edgeAt x.graph ⟨o.getD 0, h⟩) M
          else PMF.pure M by
      rw [monomerDimerBaseChain_apply_of_nonempty _ _ hE, ← PMF.uniformOfFintype_finset_map_val,
        PMF.bind_map, PMF.bind_map]
      refine (PMF.uniformOfFintype_bind_bijective (f := fun i : Fin k => (⟨edgeAt x.graph
          ⟨i.val, i.isLt.trans_le hk⟩, (mem_edgeFinset_prefixGraph _ k).mpr ⟨_, i.isLt, rfl⟩⟩ :
            (prefixGraph x.graph k).edgeFinset))
        ⟨fun _ _ h => Fin.ext (Fin.mk.inj (edgeAt_injective _ (congrArg Subtype.val h))),
          fun ⟨_, he⟩ => let ⟨j, hjk, hje⟩ := (mem_edgeFinset_prefixGraph x.graph k).mp he
            ⟨⟨j.val, hjk⟩, Subtype.ext hje⟩⟩ fun i => by simp [i.isLt.trans_le hk]).symm]
  refine (closeTo_sampleUniformInterval_option hkpos B).bind fun o ho => ?_
  obtain ⟨i, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
  simpa [i.isLt.trans_le hk] using closeTo_decode_edgeStep hx hk B i.isLt M

/-- **One-step total-variation accuracy**: `monomerDimerStepFn x k B M` lies within total-variation
distance `(1 / 2) ^ B` of `monomerDimerChain (prefixGraph x.graph k) x.edgeWeightReal M` for every
positive `UnaryWeightedGraph` and `k ≤ x.graph.edgeList.length`. -/
theorem dist_eval_monomerDimerStepFn_le {x : UnaryWeightedGraph} (hx : x.IsPositive)
    {k : ℕ} (hk : k ≤ x.graph.edgeList.length) (B : ℕ)
    (M : GraphMatching (prefixGraph x.graph k)) :
    dist (ProbComp.eval (monomerDimerStepFn x k B M))
      (monomerDimerChain (prefixGraph x.graph k) x.edgeWeightReal M) ≤
      (1 / 2 : ℝ) ^ B := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · rw [monomerDimerStepFn_eq, monomerDimerStepPPT_zero, ProbComp.eval_map, ProbComp.eval_pure,
      PMF.pure_map, decodeMatching_encodeMatching M, monomerDimerChain_eq_lazy,
      show (monomerDimerBaseChain (prefixGraph x.graph 0) x.edgeWeightReal).lazy M = PMF.pure M from
        PMF.ext fun N => by rw [MarkovChain.lazy_apply_eq, monomerDimerBaseChain_apply_of_empty _ _
          (edgeFinset_prefixGraph_zero x.graph) M, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul],
      dist_self]
    positivity
  · let baseFn := fun N =>
      decodeMatching x.graph k <$> monomerDimerBaseStepPPT x k B (encodeMatching x.graph k N)
    rw [show ProbComp.eval (monomerDimerStepFn x k B M) = ProbComp.eval (lazyStepPPT baseFn M) by
      simp only [monomerDimerStepFn_eq, monomerDimerStepPPT, ite_eq_right hkpos.ne', lazyStepPPT_eq,
        ProbComp.eval_map, ProbComp.eval_bind, PMF.map_bind]
      exact congrArg (PMF.bind _) (funext fun b => by cases b <;> simp [baseFn]),
      monomerDimerChain_eq_lazy]
    exact (dist_eval_lazyStepPPT_le baseFn _ M
      (by simpa [baseFn, ProbComp.eval_map] using dist_eval_baseStep_le hx hkpos hk B M)).trans_eq
      (by simp)

/-- **`t`-step simulation accuracy**: iterating `monomerDimerStepFn` stays within the chain's
`distToStationary` plus `steps * (1 / 2) ^ B` of `monomerDimerGibbs`. -/
theorem dist_eval_simulate_monomerDimerStepFn_le {x : UnaryWeightedGraph} (hx : x.IsPositive)
    {k : ℕ} (hk : k ≤ x.graph.edgeList.length) (B steps : ℕ)
    (M₀ : GraphMatching (prefixGraph x.graph k)) :
    dist (ProbComp.eval (OracleComp.iterate steps (monomerDimerStepFn x k B) M₀))
        (monomerDimerGibbs (prefixGraph x.graph k) x.edgeWeightReal
          (x.edgeWeightReal_pos_prefix hx k)) ≤
      (monomerDimerChain (prefixGraph x.graph k) x.edgeWeightReal).distToStationary
        (monomerDimerGibbs (prefixGraph x.graph k) x.edgeWeightReal
          (x.edgeWeightReal_pos_prefix hx k)) steps +
        (steps : ℝ) * (1 / 2 : ℝ) ^ B :=
  dist_eval_simulateChain_le (monomerDimerStepFn x k B)
    (monomerDimerChain (prefixGraph x.graph k) x.edgeWeightReal)
    (monomerDimerGibbs (prefixGraph x.graph k) x.edgeWeightReal (x.edgeWeightReal_pos_prefix hx k))
    (fun M => (dist_comm _ _).trans_le (dist_eval_monomerDimerStepFn_le hx hk B M)) steps M₀

end StepAccuracy

/-! ### Concrete non-vacuity and boundary witnesses -/

/-- Boundary witness: on the empty graph, `prefixGraph G 0` has partition function `1` and
`monomerDimerStepPPT` at `k = 0` holds at the empty bit-vector. -/
private example :
    let G : Graph := ⟨[], []⟩
    let x : UnaryWeightedGraph := ⟨G, [], []⟩
    monomerDimerPartitionFn (prefixGraph G 0) x.edgeWeightReal = 1 ∧
    monomerDimerStepPPT x 0 2 [] = pure [] :=
  ⟨monomerDimerPartitionFn_prefixGraph_zero _ _, monomerDimerStepPPT_zero _ 2 []⟩

/-- Non-vacuity witness on `K₂` with unary weight `3 / 2`: `monomerDimerStepFn` stays within
`(1 / 2) ^ 2 = 1 / 4 < 1` of `monomerDimerChain`. -/
private example :
    let G : Graph := ⟨[0, 1], [(0, 1)]⟩
    let x : UnaryWeightedGraph := ⟨G, [3], [2]⟩
    x.IsPositive ∧ G.edgeList.length = 1 ∧
    dist (ProbComp.eval (monomerDimerStepFn x 1 2 (emptyMatching (prefixGraph G 1))))
      (monomerDimerChain (prefixGraph G 1) x.edgeWeightReal
        (emptyMatching (prefixGraph G 1))) ≤ (1 / 2 : ℝ) ^ 2 ∧
    ((1 / 2 : ℝ) ^ 2) < 1 := by
  intro G x
  have hx : x.IsPositive :=
    ⟨fun _ ha => (List.mem_singleton.mp ha).symm ▸ Nat.zero_lt_succ 2,
     fun _ hb => (List.mem_singleton.mp hb).symm ▸ Nat.zero_lt_succ 1⟩
  have hlen : G.edgeList.length = 1 := by decide
  exact ⟨hx, hlen, dist_eval_monomerDimerStepFn_le hx (hlen ▸ le_rfl) 2 _, by norm_num⟩

end Cslib.Complexity
