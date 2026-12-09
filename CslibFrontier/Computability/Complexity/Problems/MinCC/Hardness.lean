/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.MinCC.NP
public import CslibFrontier.Computability.Complexity.Problems.VertexCover
import CslibFrontier.Computability.Complexity.Problems.MinCC.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Deterministic communication complexity is `NP`-complete

`Cslib.Complexity.MinCC` asks whether a Boolean matrix has deterministic communication complexity
at most a given number of bits. `VertexCover` reduces to it in polynomial time
(`Cslib.Complexity.polyTimeReducible_VertexCover_MinCC`), by writing out the block-diagonal matrix
`Cslib.Complexity.MinCC.reducedMatrix` of the graph on the positions of its distinct vertices, with
the bound `Cslib.Complexity.MinCC.reducedDepth`. A target larger than the number of vertices is
sent to a fixed instance outside `MinCC`. With membership in `NP` this gives
`NP`-completeness.

The result is that of [HiraharaIlangoLoff2025] (stated in Sections 1 and 7; the paper numbers
sections, not theorems). The matrix differs from the paper's: Section 5 there pads the graph block
with one identity block, whereas `reducedMatrix` pads it with the two blocks described in
`CslibFrontier.Computability.Complexity.Problems.MinCC.Reduction`.

## Main results

* `Cslib.Complexity.polyTimeReducible_VertexCover_MinCC`: the polynomial-time reduction.
* `Cslib.Complexity.MinCC_npHard`: `MinCC` is `NP`-hard.
* `Cslib.Complexity.MinCC_npComplete`: `MinCC` is `NP`-complete.

## References

* [S. Hirahara, R. Ilango, B. Loff, *Communication Complexity is NP-hard*][HiraharaIlangoLoff2025]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInPolyTime
  Cslib.Communication

namespace MinCC

/-! ### The graph on vertex positions -/

/-- The edges between positions in the list of distinct vertices: the pairs `i < j` whose vertices
are joined by a declared edge, in either direction. Each edge occurs once with the smaller position
first, as `ValidEdgeList` requires; `IndependentSet.edgeIndices` keeps the listed orientation and
repetitions. -/
private def positionEdges (G : Graph) : List (ℕ × ℕ) :=
  (List.range G.distinctVertices.length).flatMap fun i =>
    ((List.range G.distinctVertices.length).filter fun j =>
        decide (i < j) &&
          (decide ((G.distinctVertices.getD i 0, G.distinctVertices.getD j 0) ∈ G.edges) ||
            decide ((G.distinctVertices.getD j 0, G.distinctVertices.getD i 0) ∈ G.edges))).map
      fun j => (i, j)

private theorem mem_positionEdges {G : Graph} {i j : ℕ} :
    (i, j) ∈ positionEdges G ↔ i < j ∧ j < G.distinctVertices.length ∧
      ((G.distinctVertices.getD i 0, G.distinctVertices.getD j 0) ∈ G.edges ∨
        (G.distinctVertices.getD j 0, G.distinctVertices.getD i 0) ∈ G.edges) := by
  simp only [positionEdges, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨a, -, b, ⟨hb, hab, he⟩, rfl, rfl⟩
    exact ⟨hab, hb, he⟩
  · rintro ⟨hij, hj, he⟩
    exact ⟨i, hij.trans hj, j, ⟨hj, hij, he⟩, rfl, rfl⟩

private theorem validEdgeList_positionEdges (G : Graph) :
    ValidEdgeList G.distinctVertices.length (positionEdges G) := by
  refine ⟨List.nodup_flatMap.2 ⟨fun i _ => ?_, ?_⟩, fun e he => ?_⟩
  · exact (List.nodup_range.filter _).map fun _ _ h => (Prod.mk.inj h).2
  · refine List.nodup_range.imp fun hne => ?_
    simp only [Function.onFun, List.disjoint_left, List.mem_map]
    rintro e ⟨_, _, rfl⟩ ⟨_, _, h⟩
    exact hne (Prod.mk.inj h).1.symm
  · obtain ⟨hij, hj, -⟩ := mem_positionEdges.1 (show (e.1, e.2) ∈ positionEdges G from he)
    exact ⟨hij, hj⟩

private theorem getD_distinctVertices_mem {G : Graph} {i : ℕ} (hi : i < G.distinctVertices.length) :
    G.distinctVertices.getD i 0 ∈ G.vertices := by
  rw [List.getD_eq_getElem _ _ hi]
  exact Graph.mem_distinctVertices.1 (List.getElem_mem hi)

private theorem getD_distinctVertices_inj {G : Graph} {i j : ℕ}
    (hi : i < G.distinctVertices.length) (hj : j < G.distinctVertices.length)
    (h : G.distinctVertices.getD i 0 = G.distinctVertices.getD j 0) : i = j := by
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h
  exact (Graph.nodup_distinctVertices G).getElem_inj_iff.1 h

/-- A vertex cover of exactly `k` declared vertices gives at most `k` positions meeting every
position edge. -/
private theorem exists_positions_of_mem (x : VertexCoverInstance) (hx : x ∈ VertexCover) :
    ∃ C : Finset ℕ, (∀ v ∈ C, v < x.graph.distinctVertices.length) ∧ C.card ≤ x.k ∧
      ∀ e ∈ positionEdges x.graph, e.1 ∈ C ∨ e.2 ∈ C := by
  obtain ⟨S, hS, hcov, hcard⟩ := mem_VertexCover_iff.1 hx
  set V := x.graph.distinctVertices with hV
  refine ⟨(Finset.range V.length).filter fun i => V.getD i 0 ∈ S,
    fun v hv => Finset.mem_range.1 (Finset.mem_filter.1 hv).1, hcard ▸ ?_, fun e he => ?_⟩
  · refine Finset.card_le_card_of_injOn (fun i => V.getD i 0)
      (fun i hi => (Finset.mem_filter.1 hi).2) fun i hi j hj h => ?_
    exact getD_distinctVertices_inj (Finset.mem_range.1 (Finset.mem_filter.1 hi).1)
      (Finset.mem_range.1 (Finset.mem_filter.1 hj).1) h
  · obtain ⟨hij, hj, hadj⟩ := mem_positionEdges.1 (show (e.1, e.2) ∈ positionEdges x.graph from he)
    have hi := hij.trans hj
    have hne : V.getD e.1 0 ≠ V.getD e.2 0 := fun h =>
      hij.ne (getD_distinctVertices_inj hi hj h)
    refine (hcov _ (getD_distinctVertices_mem hi) _ (getD_distinctVertices_mem hj)
      (Graph.toSimpleGraph_adj.2 ⟨hne, hadj⟩)).imp (fun h => ?_) fun h => ?_
    · exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, h⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, h⟩

/-- At most `k` positions meeting every position edge extend to a vertex cover of exactly `k`
declared vertices, when there are at least `k` of them. -/
private theorem mem_of_exists_positions (x : VertexCoverInstance)
    (hk : x.k ≤ x.graph.distinctVertices.length) {C : Finset ℕ}
    (hC : ∀ v ∈ C, v < x.graph.distinctVertices.length) (hCcard : C.card ≤ x.k)
    (hcov : ∀ e ∈ positionEdges x.graph, e.1 ∈ C ∨ e.2 ∈ C) : x ∈ VertexCover := by
  set V := x.graph.distinctVertices with hV
  have hsub : C.image (fun i => V.getD i 0) ⊆ x.graph.vertices.toFinset := fun v hv => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
    exact List.mem_toFinset.2 (getD_distinctVertices_mem (hC i hi))
  obtain ⟨S, hCS, hSV, hScard⟩ := Finset.exists_subsuperset_card_eq hsub
    (Finset.card_image_le.trans hCcard) (x.graph.length_distinctVertices ▸ hk)
  refine mem_VertexCover_iff.2 ⟨S, fun v hv => List.mem_toFinset.1 (hSV hv),
    fun u hu v hv huv => ?_, hScard⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (Graph.mem_distinctVertices.2 hu)
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 (Graph.mem_distinctVertices.2 hv)
  obtain ⟨hne, hadj⟩ := Graph.toSimpleGraph_adj.1 huv
  rw [← List.getD_eq_getElem V 0 hi, ← List.getD_eq_getElem V 0 hj] at hadj ⊢
  have hmem : ∀ {a}, a ∈ C → V.getD a 0 ∈ S := fun ha => hCS (Finset.mem_image_of_mem _ ha)
  rcases lt_trichotomy i j with h | rfl | h
  · exact (hcov _ (mem_positionEdges.2 ⟨h, hj, hadj⟩)).imp hmem hmem
  · exact absurd rfl hne
  · exact ((hcov _ (mem_positionEdges.2 ⟨h, hi, hadj.symm⟩)).imp hmem hmem).symm

/-! ### Writing out the matrix -/

/-- The reduced matrix of the block construction, listed row by row. -/
private def listed (n : ℕ) (E : List (ℕ × ℕ)) (k : ℕ) : MinCCInstance where
  rows := (List.range (reducedRows n E.length k)).map fun a =>
    (List.range (reducedCols n E.length k)).map fun b => reducedEntry n E k a b
  k := reducedDepth n E.length

private theorem listed_eq_ofMatrix (n : ℕ) (E : List (ℕ × ℕ)) (k : ℕ) :
    listed n E k = .ofMatrix (reducedMatrix n E k) (reducedDepth n E.length) := by
  simp only [listed, MinCCInstance.ofMatrix, MinCCInstance.mk.injEq, and_true]
  exact List.ext_getElem (by simp) fun i _ _ => List.ext_getElem (by simp) fun j _ _ => by
    simp [reducedMatrix]

/-- The `1 × 2` matrix `[1 0]` needs a bit, so it is not in `MinCC` with bound `0`. -/
private theorem notMem_one_zero : (⟨[[true, false]], 0⟩ : MinCCInstance) ∉ MinCC := by
  have h : (⟨[[true, false]], 0⟩ : MinCCInstance) =
      .ofMatrix (fun (_ : Fin 1) (j : Fin 2) => decide (j = 0)) 0 := rfl
  rw [h, ofMatrix_mem_MinCC_iff]
  intro hle
  obtain ⟨p, hp, hd⟩ := Protocol.ecomplexityFun_le_iff.1 hle
  cases p with
  | output z => exact Bool.noConfusion ((congrFun₂ hp 0 0).symm.trans (congrFun₂ hp 0 1))
  | alice => simp [Protocol.depth] at hd
  | bob => simp [Protocol.depth] at hd

/-! ### The reduction -/

/-- The listed matrix of the graph on vertex positions, or a fixed instance outside `MinCC` when
the target exceeds the number of distinct vertices. -/
private def ofVertexCover (x : VertexCoverInstance) : MinCCInstance :=
  if x.k ≤ x.graph.distinctVertices.length then
    listed x.graph.distinctVertices.length (positionEdges x.graph) x.k
  else ⟨[[true, false]], 0⟩

private theorem ofVertexCover_mem_iff (x : VertexCoverInstance) :
    ofVertexCover x ∈ MinCC ↔ x ∈ VertexCover := by
  unfold ofVertexCover
  split_ifs with hk
  · rw [listed_eq_ofMatrix, ofMatrix_mem_MinCC_iff,
      ecomplexityFun_reducedMatrix_le_iff hk (validEdgeList_positionEdges _)]
    exact ⟨fun ⟨_, hC, hcard, hcov⟩ => mem_of_exists_positions x hk hC hcard hcov,
      exists_positions_of_mem x⟩
  · refine iff_of_false notMem_one_zero fun hx => hk ?_
    obtain ⟨S, hS, -, hcard⟩ := mem_VertexCover_iff.1 hx
    rw [← hcard, x.graph.length_distinctVertices]
    exact Finset.card_le_card fun v hv => List.mem_toFinset.2 (hS v hv)

/-! ### Polynomial time -/

/-- The entry of a row of the vertex block, on row `x` and column `y`. -/
private def vertexEntry (n : ℕ) (E : List (ℕ × ℕ)) (x y : ℕ) : Bool :=
  if y < n then decide (y = x / 2)
  else if x % 2 = 1 then false
  else if x / 2 = (E.getD ((y - n) / 5) (0, 0)).1 then decide ((y - n) % 5 < 3)
  else if x / 2 = (E.getD ((y - n) / 5) (0, 0)).2 then
    decide ((y - n) % 5 = 0 ∨ (y - n) % 5 = 1 ∨ (y - n) % 5 = 3)
  else false

/-- The entry of a row of the edge cores, where `i` numbers the core rows from `0`. -/
private def coreEntry (n i y : ℕ) : Bool :=
  if y < n then false
  else if i / 4 = (y - n) / 5 then
    decide (i % 4 = 0 ∨ i % 4 = 1 ∧ ((y - n) % 5 = 3 ∨ (y - n) % 5 = 4) ∨
      i % 4 = 2 ∧ ((y - n) % 5 = 2 ∨ (y - n) % 5 = 4) ∨ i % 4 = 3 ∧ (y - n) % 5 = 1)
  else false

/-- The entry outside the graph block, which starts at row `a` and column `b`. -/
private def paddingEntry (a b r s x y : ℕ) : Bool :=
  if a ≤ x ∧ x < a + r + 1 ∧ b ≤ y ∧ y < b + r + 1 then decide (x - a = r ∨ x - a = y - b)
  else if a + r + 1 ≤ x ∧ x < a + r + 1 + s ∧ b + r + 1 ≤ y ∧ y < b + r + 1 + s then
    decide (x - (a + r + 1) = y - (b + r + 1))
  else false

private theorem edgeCoreEntry_eq (r : Fin 4) (c : Fin 5) :
    edgeCoreEntry r c = decide (r.val = 0 ∨ r.val = 1 ∧ (c.val = 3 ∨ c.val = 4) ∨
      r.val = 2 ∧ (c.val = 2 ∨ c.val = 4) ∨ r.val = 3 ∧ c.val = 1) := by
  revert r c
  decide

private theorem reducedEntry_eq_blocks (n : ℕ) (E : List (ℕ × ℕ)) (k x y : ℕ) :
    reducedEntry n E k x y =
      if x < 2 * n + 4 * E.length ∧ y < n + 5 * E.length then
        if x < 2 * n then vertexEntry n E x y else coreEntry n (x - 2 * n) y
      else paddingEntry (2 * n + 4 * E.length) (n + 5 * E.length) (reducedR n E.length k)
        (reducedS n E.length) x y := by
  simp only [reducedEntry, vertexEntry, coreEntry, paddingEntry, edgeCoreEntry_eq, edgeUEntry,
    edgeVEntry]

private theorem computableInPolyTime_vertexEntry {α : Type} {enc : α ↪ List Bool}
    {n x y : α → ℕ} {E : α → List (ℕ × ℕ)} (hn : ComputableInPolyTime n enc encUnary)
    (hE : ComputableInPolyTime E enc (encList (encProd encUnary encUnary)))
    (hx : ComputableInPolyTime x enc encUnary) (hy : ComputableInPolyTime y enc encUnary) :
    ComputableInPolyTime (fun a => vertexEntry (n a) (E a) (x a) (y a)) enc encBool := by
  have hi : ComputableInPolyTime (fun a => (y a - n a) / 5) enc encUnary := by polytime
  have he : ComputableInPolyTime (fun a => (E a).getD ((y a - n a) / 5) (0, 0)) enc
      (encProd encUnary encUnary) := listGetDWithInput hE hi (0, 0)
  have hv : ComputableInPolyTime (fun a => x a / 2) enc encUnary := by polytime
  have hc : ComputableInPolyTime (fun a => (y a - n a) % 5) enc encUnary := by polytime
  have hleft : ComputableInPolyTime (fun a => decide (y a < n a)) enc encBool := by polytime
  have hodd : ComputableInPolyTime (fun a => decide (x a % 2 = 1)) enc encBool := by polytime
  have hfst : ComputableInPolyTime (fun a => decide ((y a - n a) % 5 < 3)) enc encBool := by
    polytime
  have hsnd : ComputableInPolyTime (fun a => decide ((y a - n a) % 5 = 0 ∨
      (y a - n a) % 5 = 1 ∨ (y a - n a) % 5 = 3)) enc encBool := by polytime
  unfold vertexEntry
  exact ite_decide hleft (unary_decide_eq hy hv) (ite_decide hodd (const false)
    (ite_decide (unary_decide_eq hv he.fst') hfst
      (ite_decide (unary_decide_eq hv he.snd') hsnd (const false))))

private theorem computableInPolyTime_coreEntry {α : Type} {enc : α ↪ List Bool}
    {n i y : α → ℕ} (hn : ComputableInPolyTime n enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) (hy : ComputableInPolyTime y enc encUnary) :
    ComputableInPolyTime (fun a => coreEntry (n a) (i a) (y a)) enc encBool := by
  unfold coreEntry
  polytime

private theorem computableInPolyTime_paddingEntry {α : Type} {enc : α ↪ List Bool}
    {a b r s x y : α → ℕ} (ha : ComputableInPolyTime a enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) (hr : ComputableInPolyTime r enc encUnary)
    (hs : ComputableInPolyTime s enc encUnary) (hx : ComputableInPolyTime x enc encUnary)
    (hy : ComputableInPolyTime y enc encUnary) :
    ComputableInPolyTime (fun z => paddingEntry (a z) (b z) (r z) (s z) (x z) (y z)) enc
      encBool := by
  have hT : ComputableInPolyTime (fun z => decide (a z ≤ x z ∧ x z < a z + r z + 1 ∧
      b z ≤ y z ∧ y z < b z + r z + 1)) enc encBool := by polytime
  have hTrow : ComputableInPolyTime
      (fun z => decide (x z - a z = r z ∨ x z - a z = y z - b z)) enc encBool := by polytime
  have hI : ComputableInPolyTime (fun z => decide (a z + r z + 1 ≤ x z ∧
      x z < a z + r z + 1 + s z ∧ b z + r z + 1 ≤ y z ∧ y z < b z + r z + 1 + s z)) enc
      encBool := by polytime
  have hIrow : ComputableInPolyTime
      (fun z => decide (x z - (a z + r z + 1) = y z - (b z + r z + 1))) enc encBool := by
    polytime
  unfold paddingEntry
  exact ite_decide hT hTrow (ite_decide hI hIrow (const false))

private theorem computableInPolyTime_reducedEntry {α : Type} {enc : α ↪ List Bool}
    {n k x y : α → ℕ} {E : α → List (ℕ × ℕ)} (hn : ComputableInPolyTime n enc encUnary)
    (hE : ComputableInPolyTime E enc (encList (encProd encUnary encUnary)))
    (hk : ComputableInPolyTime k enc encUnary) (hx : ComputableInPolyTime x enc encUnary)
    (hy : ComputableInPolyTime y enc encUnary) :
    ComputableInPolyTime (fun a => reducedEntry (n a) (E a) (k a) (x a) (y a)) enc encBool := by
  have hm : ComputableInPolyTime (fun a => (E a).length) enc encUnary := by fun_prop
  have hrows : ComputableInPolyTime (fun a => 2 * n a + 4 * (E a).length) enc encUnary := by
    polytime
  have hcols : ComputableInPolyTime (fun a => n a + 5 * (E a).length) enc encUnary := by polytime
  have hr : ComputableInPolyTime (fun a => reducedR (n a) (E a).length (k a)) enc encUnary := by
    simp only [reducedR, reducedHalf]
    polytime
  have hs : ComputableInPolyTime (fun a => reducedS (n a) (E a).length) enc encUnary := by
    simp only [reducedS, reducedHalf]
    polytime
  have hcore : ComputableInPolyTime (fun a => x a - 2 * n a) enc encUnary := by polytime
  have htop : ComputableInPolyTime (fun a => decide (x a < 2 * n a)) enc encBool := by polytime
  have hgraph : ComputableInPolyTime
      (fun a => decide (x a < 2 * n a + 4 * (E a).length ∧ y a < n a + 5 * (E a).length))
      enc encBool := by polytime
  simp only [reducedEntry_eq_blocks]
  exact ite_decide hgraph
    (ite_decide htop (computableInPolyTime_vertexEntry hn hE hx hy)
      (computableInPolyTime_coreEntry hn hcore hy))
    (computableInPolyTime_paddingEntry hrows hcols hr hs hx hy)

private theorem computableInPolyTime_positionEdges :
    ComputableInPolyTime (fun x : VertexCoverInstance => positionEdges x.graph)
      encVertexCoverInstance (encList (encProd encUnary encUnary)) := by
  unfold positionEdges
  polytime

private theorem computableInPolyTime_listed {α : Type} {enc : α ↪ List Bool} {n k : α → ℕ}
    {E : α → List (ℕ × ℕ)} (hn : ComputableInPolyTime n enc encUnary)
    (hE : ComputableInPolyTime E enc (encList (encProd encUnary encUnary)))
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => listed (n x) (E x) (k x)) enc encMinCCInstance := by
  have hm : ComputableInPolyTime (fun x => (E x).length) enc encUnary := by fun_prop
  have hrows : ComputableInPolyTime (fun x => reducedRows (n x) (E x).length (k x)) enc
      encUnary := by
    simp only [reducedRows, reducedR, reducedS, reducedHalf]
    polytime
  have hcols : ComputableInPolyTime (fun x => reducedCols (n x) (E x).length (k x)) enc
      encUnary := by
    simp only [reducedCols, reducedR, reducedS, reducedHalf]
    polytime
  have hbound : ComputableInPolyTime (fun x => reducedDepth (n x) (E x).length) enc encNat := by
    simp only [reducedDepth]
    polytime
  have hx : ComputableInPolyTime (fun p : (α × ℕ) × ℕ => p.1.1)
      (encProd (encProd enc encUnary) encUnary) enc :=
    (fst enc encUnary).comp (fst (encProd enc encUnary) encUnary)
  have hentry : ComputableInPolyTime
      (fun p : (α × ℕ) × ℕ => reducedEntry (n p.1.1) (E p.1.1) (k p.1.1) p.1.2 p.2)
      (encProd (encProd enc encUnary) encUnary) encBool :=
    computableInPolyTime_reducedEntry (hn.comp hx) (hE.comp hx) (hk.comp hx)
      ((snd enc encUnary).comp (fst (encProd enc encUnary) encUnary))
      (snd (encProd enc encUnary) encUnary)
  exact encMinCCInstance_mk_polyTime
    (mapWithInput (range.comp hrows)
      (mapToBitsWithInput (range.comp (hcols.comp (fst enc encUnary))) hentry)) hbound

private theorem computableInPolyTime_ofVertexCover :
    ComputableInPolyTime ofVertexCover encVertexCoverInstance encMinCCInstance := by
  have hn : ComputableInPolyTime
      (fun x : VertexCoverInstance => x.graph.distinctVertices.length)
      encVertexCoverInstance encUnary := by fun_prop
  -- `min n k`, decoded from the binary target under the unary cap `n`.
  have hmin : ComputableInPolyTime
      (fun x : VertexCoverInstance => Cslib.BitString.boundedBinaryValue
        x.graph.distinctVertices.length (encNat x.k).reverse) encVertexCoverInstance encUnary :=
    bitsBoundedBinaryValueWithInput hn (bitsReverse.comp (encoding_comp (by fun_prop)))
  have hfn : ofVertexCover = fun x : VertexCoverInstance =>
      if decide (Cslib.BitString.boundedBinaryValue x.graph.distinctVertices.length
          (encNat x.k).reverse = x.k)
      then listed x.graph.distinctVertices.length (positionEdges x.graph)
        (Cslib.BitString.boundedBinaryValue x.graph.distinctVertices.length (encNat x.k).reverse)
      else ⟨[[true, false]], 0⟩ := funext fun x => by
    simp only [ofVertexCover, encNat_apply, Cslib.BitString.boundedBinaryValue_eq,
      Cslib.BitString.binaryValue_reverse_bits, decide_eq_true_eq, min_eq_right_iff]
    split_ifs with h
    · rw [min_eq_right h]
    · rfl
  have htest : ComputableInPolyTime
      (fun x : VertexCoverInstance => decide (Cslib.BitString.boundedBinaryValue
        x.graph.distinctVertices.length (encNat x.k).reverse = x.k))
      encVertexCoverInstance encBool :=
    (unary_to_binary.comp hmin).decide_eq' (by fun_prop)
  have hyes := computableInPolyTime_listed hn computableInPolyTime_positionEdges hmin
  rw [hfn]
  polytime

end MinCC

/-! ### Hardness -/

/-- `VertexCover` reduces to `MinCC` in polynomial time [HiraharaIlangoLoff2025]. -/
theorem polyTimeReducible_VertexCover_MinCC :
    PolyTimeReducible encVertexCoverInstance encMinCCInstance VertexCover MinCC :=
  ⟨MinCC.ofVertexCover, MinCC.computableInPolyTime_ofVertexCover,
    fun x => (MinCC.ofVertexCover_mem_iff x).symm⟩

/-- **Deterministic communication complexity is `NP`-hard** [HiraharaIlangoLoff2025]: deciding
whether a listed Boolean matrix can be computed with at most a given number of bits is `NP`-hard.
-/
theorem MinCC_npHard : NPHard encMinCCInstance MinCC :=
  VertexCover_npHard.trans polyTimeReducible_VertexCover_MinCC

/-- `MinCC` is `NP`-complete [HiraharaIlangoLoff2025]. -/
theorem MinCC_npComplete : NPComplete encMinCCInstance MinCC :=
  ⟨MinCC.mem_NP, MinCC_npHard⟩

end Cslib.Complexity
