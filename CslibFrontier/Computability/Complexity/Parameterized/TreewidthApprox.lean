/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.TreeDecomposition.Approx
public import CslibFrontier.Algorithms.Lean.TreeDecomposition.BoundedSeparator
public import CslibFrontier.Computability.Complexity.Parameterized
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OptionBind
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeTermination
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Native Multi-Tape TM FPT Certification of the Treewidth 4-Approximation

Certifies the Robertson-Seymour / Cygan et al. Section 7.6.2 treewidth 4-approximation algorithm
(`CslibFrontier.Algorithms.Lean.TreeDecomposition.Approx`) in the native multi-tape Turing machine
parameterized complexity framework (`Cslib.Complexity.ComputableInFPTTime`) on general encoded
graphs (`Cslib.Complexity.Graph`, `Cslib.Complexity.encGraph`), without requiring a pre-supplied
tree decomposition or treewidth bound on the input.

## Overview

1. **Encodings (`encTreeBagNode`, `encRootedTreeList`):** framed structure encodings for flat
   rooted tree decompositions with documented wire layouts and inline encoded-word witnesses;
   internal polytime subroutine input wrappers live under `Cslib.Complexity.TreewidthApprox`.
2. **Graph bridge (`Graph.finGraph`, `Graph.finGraphIso`, `Graph.adjBits`,
   `findApproxTreeDecomp`):** connects `Cslib.Complexity.Graph` to
   `SimpleGraph (Fin G.distinctVertices.length)` via `G.vertexEquiv` (preserving treewidth) and
   runs `twApproxWithBudget` for `k = 0, 1, ...` with budget `16 * 8 ^ k = 2 ^ (3 * k + 4)`.
3. **Polynomial-time subroutines (`TreewidthApprox`):** certifies `boundedMinSeparator` and
   `twApproxWithBudget` in `Turing.MultiTapeTM.ComputableInPolyTime` for unary `k` and `maskLimit`.
4. **Native FPT certification (`computableInFPTTime_findApproxTreeDecomp`):** wraps the outer
   loop `k = 0, 1, ..., r₀ ≤ G.induced.treewidth` in `exists_computableInTimeAndSpace_iterateWhile`.

## Main definitions and results

* `Cslib.Complexity.encTreeBagNode`, `Cslib.Complexity.encRootedTreeList`: framed binary encodings
  of `TreeBagNode` and `RootedTreeList`.
* `Cslib.Complexity.Graph.finGraph`, `Cslib.Complexity.Graph.finGraphIso`,
  `Cslib.Complexity.Graph.adjBits`, `Cslib.Complexity.findApproxTreeDecomp`: finite-index graph
  bridge and computable treewidth 4-approximation on encoded graphs.
* `Cslib.Complexity.findApproxTreeDecomp_spec`, `Cslib.Complexity.findApproxTreeDecompRooted`,
  `Cslib.Complexity.findApproxTreeDecompRooted_bag`,
  `Cslib.Complexity.findApproxTreeDecompRooted_parent`,
  `Cslib.Complexity.width_findApproxTreeDecompRooted_eq`,
  `Cslib.Complexity.width_findApproxTreeDecompRooted_le`: validity, sealed-body `.bag`/`.parent`
  equations, width `≤ 4 * tw(G) + 4`, and node bound `≤ 2 * |V| + 1`.
* `Cslib.Complexity.TreewidthApprox.computableInPolyTime_boundedMinSeparator`,
  `Cslib.Complexity.TreewidthApprox.computableInPolyTime_twApproxWithBudget`: unary
  polynomial-time certificates.
* `Cslib.Complexity.computableInFPTTime_findApproxTreeDecomp`: `findApproxTreeDecomp` is in
  `ComputableInFPTTime` on multi-tape Turing machines parameterized by `G.induced.treewidth`.

## References

* [N. Robertson and P. D. Seymour, *Graph Minors. II. Algorithmic Aspects of
  Tree-Width*][RobertsonSeymour1986]
* [J. Flum and M. Grohe, *Parameterized Complexity Theory*, Section 11.2][FlumGrohe2006]
  (*Computing Tree Decompositions*; full Chapter 11 is publisher-paywalled, with TOC and preview
  inspected only, so internal theorem numbers are omitted)
* [M. Cygan, F. V. Fomin, Ł. Kowalik, D. Lokshtanov, D. Marx, M. Pilipczuk, M. Pilipczuk,
  S. Saurabh, *Parameterized Algorithms*, Section 7.6.2][CyganEtAl2015]
  (*An FPT approximation algorithm for treewidth*; full Chapter 7 is publisher-paywalled, with TOC
  and preview inspected only, so internal theorem and lemma numbers are omitted)
* Direct in-repo imports with collaborator authorship:
  Christian Reitwiessner (`Encodings.Structure`, `CslibFrontier.Foundations.Data.List.Lookup`,
  `CslibFrontier.Foundations.Data.List.RowMajor`, `CslibFrontier.Tactic.EncLen`), Erik Demaine
  (`CslibFrontier.Foundations.Data.List.RowMajor`, `ResourceBounds.Polynomial.Automation`), and
  Chris Wood (`PolyTime.OptionBind`), alongside Samuel Schlesinger across these and all remaining
  direct imports (and transitive `PolyTime` foundations with Karn Seth).
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Algorithms.Lean.TreeDecomposition

/-! ### Section 1: Structure encodings for flat rooted tree decompositions -/

/-- Encoding of a `TreeBagNode` as the framed pair `(parent, bag)`, where `parent` is a
little-endian binary natural (`encNat`) and `bag` is a framed list of little-endian binary vertex
indices (`encList encNat`). -/
enc_structure encTreeBagNode : TreeBagNode where
  parent : encNat,
  bag : (encList encNat)

attribute [fun_prop] encTreeBagNode_parent_polyTime encTreeBagNode_bag_polyTime
  encTreeBagNode_mk_polyTime

/-- Encoding of a `RootedTreeList` as the framed 1-tuple of its pre-order node list under
`encList encTreeBagNode`, where each node encodes `(parent : encNat, bag : encList encNat)`. -/
enc_structure encRootedTreeList : RootedTreeList where
  nodes : (encList encTreeBagNode)

attribute [fun_prop] encRootedTreeList_nodes_polyTime encRootedTreeList_mk_polyTime

/-- Encoded-word witness for `encTreeBagNode` on the empty root `(0, [])`. -/
private example : encTreeBagNode { parent := 0, bag := [] } = [false] := rfl

/-- Encoded-word witness for `encRootedTreeList` on a single empty root node. -/
private example :
    encRootedTreeList { nodes := [{ parent := 0, bag := [] }] } = [true, false, false] := rfl

namespace TreewidthApprox

/-- Framed list of unary naturals, used for flow tables and vertex-index paths. -/
abbrev encUnaryList : List ℕ ↪ List Bool := encList encUnary

/-- Framed list of optional unary parent pointers, used for BFS parent tables. -/
abbrev encParentTable : List (Option ℕ) ↪ List Bool := encList (encSilentOption encUnary)

/-- Encoding of `BoundedSepResult` as framed raw bitstrings `(sep, side)`. -/
enc_structure encBoundedSepResult : BoundedSepResult where
  sep : encBits,
  side : encBits

/-- Encoding of `SepLoopState` with unary flow entries and optional cut result. -/
enc_structure encSepLoopState : SepLoopState where
  flow : encUnaryList,
  found : (encSilentOption encBoundedSepResult)

/-- Bundled arguments to `boundedMinSeparator`, with `n` and `bound` encoded in unary. -/
structure SepInput where
  /-- Number of graph vertices. -/
  n : ℕ
  /-- Flat `n * n` row-major adjacency bitvector. -/
  adj : List Bool
  /-- Bitmask of forbidden vertices `Z`. -/
  Z : List Bool
  /-- Bitmask of source side `A`. -/
  A : List Bool
  /-- Bitmask of target side `B`. -/
  B : List Bool
  /-- Maximum separator cardinality sought. -/
  bound : ℕ

/-- Encoding of `SepInput` with unary dimensions `n`, `bound` and raw bitmasks `adj`, `Z`, `A`,
`B`. -/
enc_structure encSepInput : SepInput where
  n : encUnary,
  adj : encBits,
  Z : encBits,
  A : encBits,
  B : encBits,
  bound : encUnary

/-- Bundled arguments to `augmentMat` (`m`, flat flow matrix, and augmenting vertex path). -/
structure AugmentInput where
  /-- Network vertex count `m`. -/
  m : ℕ
  /-- Flat `m * m` flow table. -/
  flow : List ℕ
  /-- Augmenting path as a list of vertex indices. -/
  path : List ℕ

/-- Encoding of `AugmentInput` with unary dimension `m`, flow entries, and path vertices. -/
enc_structure encAugmentInput : AugmentInput where
  m : encUnary,
  flow : encUnaryList,
  path : encUnaryList

/-- Encoding of `WorkItem` with unary `parentIdx` and raw bitmasks `comp`, `boundary`. -/
enc_structure encWorkItem : WorkItem where
  parentIdx : encUnary,
  comp : encBits,
  boundary : encBits

/-- Encoding of `BalancedSepChoice` as framed bitmasks `(left, right)` and `BoundedSepResult`. -/
enc_structure encBalancedSepChoice : BalancedSepChoice where
  left : encBits,
  right : encBits,
  result : encBoundedSepResult

/-- Encoding of `ApproxState` as emitted `TreeBagNode`s, pending `WorkItem`s, and `ok` flag. -/
enc_structure encApproxState : ApproxState where
  nodes : (encList encTreeBagNode),
  worklist : (encList encWorkItem),
  ok : encBool

/-- Bundled arguments to `twApproxWithBudget`, with unary `n`, `k`, and `maskLimit`. -/
structure ApproxInput where
  /-- Number of graph vertices. -/
  n : ℕ
  /-- Flat `n * n` row-major adjacency bitvector. -/
  adj : List Bool
  /-- Target width parameter `k`. -/
  k : ℕ
  /-- Bipartition search limit `maskLimit`. -/
  maskLimit : ℕ

/-- Encoding of `ApproxInput` with unary `n`, `k`, `maskLimit` and raw bitvector `adj`. -/
enc_structure encApproxInput : ApproxInput where
  n : encUnary,
  adj : encBits,
  k : encUnary,
  maskLimit : encUnary

/-- Bundled arguments to `findBalancedSep`. -/
structure BalancedSepInput where
  /-- Outer approximation parameters `(n, adj, k, maskLimit)`. -/
  args : ApproxInput
  /-- Current worklist subproblem `(parentIdx, comp, boundary)`. -/
  item : WorkItem
  /-- Active boundary vertex indices `indicesOfBits n item.boundary`. -/
  wVerts : List ℕ

/-- Encoding of `BalancedSepInput` from `encApproxInput`, `encWorkItem`, and `encUnaryList`. -/
enc_structure encBalancedSepInput : BalancedSepInput where
  args : encApproxInput,
  item : encWorkItem,
  wVerts : encUnaryList

/-- Bundled arguments to `tryMaskSep`, extending `BalancedSepInput` with unary mask `m`. -/
structure TryMaskInput where
  /-- Balanced-separator subproblem inputs. -/
  sub : BalancedSepInput
  /-- Bipartition bitmask `m`. -/
  m : ℕ

/-- Encoding of `TryMaskInput` from `encBalancedSepInput` and unary mask `m`. -/
enc_structure encTryMaskInput : TryMaskInput where
  sub : encBalancedSepInput,
  m : encUnary

end TreewidthApprox

/-! ### Section 2: Graph bridge and computable treewidth 4-approximation -/

namespace Graph

/-- The simple graph induced by `G` reindexed onto `Fin G.distinctVertices.length` via
`G.vertexEquiv`. -/
@[expose] def finGraph (G : Graph) : SimpleGraph (Fin G.distinctVertices.length) :=
  G.induced.comap G.vertexEquiv

@[simp, scoped grind =]
theorem finGraph_adj (G : Graph) (i j : Fin G.distinctVertices.length) :
    G.finGraph.Adj i j ↔ G.induced.Adj (G.vertexEquiv i) (G.vertexEquiv j) :=
  Iff.rfl

/-- Decidable adjacency on `G.finGraph` via executable `G.adjBool`. -/
instance instDecidableRelFinGraphAdj (G : Graph) : DecidableRel G.finGraph.Adj := fun i j =>
  decidable_of_iff (G.adjBool (G.distinctVertices.getD i 0) (G.distinctVertices.getD j 0) = true)
    (by rw [adjBool_eq_true_iff, finGraph_adj, induced_adj, vertexEquiv_apply, vertexEquiv_apply])

/-- Graph isomorphism between `G.finGraph` and `G.induced`. -/
@[expose] def finGraphIso (G : Graph) : G.finGraph ≃g G.induced where
  toEquiv := G.vertexEquiv
  map_rel_iff' := Iff.rfl

@[simp, scoped grind =]
theorem treewidth_finGraph (G : Graph) : G.finGraph.treewidth = G.induced.treewidth :=
  G.finGraphIso.treewidth_eq

/-- Flat row-major `n * n` Boolean adjacency list of `G` indexed by positions in
`G.distinctVertices`. -/
@[expose] def adjBits (G : Graph) : List Bool :=
  G.distinctVertices.flatMap fun u => G.distinctVertices.map fun v => G.adjBool u v

@[simp, scoped grind =]
theorem length_adjBits (G : Graph) :
    G.adjBits.length = G.distinctVertices.length * G.distinctVertices.length := by
  simp [adjBits, List.length_flatMap, List.sum_replicate]

/-- `G.adjBits` faithfully encodes the adjacency relation of `G.finGraph`. -/
theorem adjEncodes_adjBits (G : Graph) : AdjEncodes G.finGraph G.adjBits := by
  intro i j
  have hpos := List.getElem?_flatMap_mul_add G.distinctVertices
    (fun u => G.distinctVertices.map fun v => G.adjBool u v) G.distinctVertices.length
    (fun _ _ => List.length_map _) i.isLt j.isLt
  simp only [adjAt, adjBits, List.getD_eq_getElem?_getD, hpos, List.getElem?_map,
    List.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem j.isLt, Option.map_some,
    Option.getD_some, adjBool_eq_true_iff, finGraph_adj, induced_adj, vertexEquiv_apply]

/-- Computing the flat adjacency bitvector `G.adjBits` from `encGraph G` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_adjBits :
    ComputableInPolyTime Graph.adjBits encGraph encBits := by
  unfold Graph.adjBits
  exact flatMapToBitsWithInput computableInPolyTime_distinctVertices
    (mapToBitsWithInput (computableInPolyTime_distinctVertices.comp (fst _ _))
      (Graph.computableInPolyTime_adjBool_comp (by polytime) (by polytime) (snd _ _)))

end Graph

/-- Fuel-bounded search over target width `k = 0, 1, ...` scaling bipartition budget by `8` each
round (`maskLimit = 16 * 8 ^ k = 2 ^ (3 * k + 4)`). -/
@[expose] def findApproxTreeDecompAux (n : ℕ) (adj : List Bool) :
    ℕ → ℕ → ℕ → RootedTreeList
  | 0, _, _ => { nodes := [{ parent := 0, bag := [] }] }
  | fuel + 1, k, maskLimit =>
    match twApproxWithBudget n adj k maskLimit with
    | some R => R
    | none => findApproxTreeDecompAux n adj fuel (k + 1) (8 * maskLimit)

/-- Computable treewidth 4-approximation on an arbitrary `Cslib.Complexity.Graph`: tries
`k = 0, 1, ..., G.distinctVertices.length` with bipartition budget `2 ^ (3 * k + 4)` and returns
the first certified flat rooted tree decomposition. -/
@[expose] def findApproxTreeDecomp (G : Graph) : RootedTreeList :=
  findApproxTreeDecompAux G.distinctVertices.length G.adjBits (G.distinctVertices.length + 1) 0 16

private theorem two_pow_three_mul_add_four (k : ℕ) : 16 * 8 ^ k = 2 ^ (3 * k + 4) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, mul_comm (16 * 8 ^ k) 8, ih]
    have : 3 * (k + 1) + 4 = (3 * k + 4) + 3 := by omega
    rw [this, pow_add]
    ring

private theorem findApproxTreeDecompAux_spec {n : ℕ} {G : SimpleGraph (Fin n)} {adj : List Bool}
    (hadj : AdjEncodes G adj) (fuel k : ℕ) (hk_le : k ≤ G.treewidth) (hk : G.treewidth < k + fuel) :
    ∃ r, k ≤ r ∧ r ≤ G.treewidth ∧
      (∀ j, k ≤ j → j < r → twApproxWithBudget n adj j (16 * 8 ^ j) = none) ∧
      twApproxWithBudget n adj r (16 * 8 ^ r) =
        some (findApproxTreeDecompAux n adj fuel k (16 * 8 ^ k)) := by
  induction fuel generalizing k with
  | zero => omega
  | succ fuel ih =>
    unfold findApproxTreeDecompAux
    cases h : twApproxWithBudget n adj k (16 * 8 ^ k) with
    | some R => exact ⟨k, le_rfl, hk_le, fun _ h1 h2 => by omega, h⟩
    | none =>
      have hne : k ≠ G.treewidth := by
        intro heq
        have hsome := twApproxWithBudget_complete hadj (k := k) (le_of_eq heq.symm)
          (le_of_eq (two_pow_three_mul_add_four k).symm)
        rw [h] at hsome
        simp at hsome
      have hmul : 8 * (16 * 8 ^ k) = 16 * 8 ^ (k + 1) := by
        rw [pow_succ]
        ring
      rw [hmul]
      obtain ⟨r, hkr, hrg, hnone, hsome⟩ := ih (k + 1) (by omega) (by omega)
      refine ⟨r, by omega, hrg, fun j hj1 hj2 => ?_, hsome⟩
      rcases eq_or_lt_of_le hj1 with rfl | hlt
      · exact h
      · exact hnone j hlt hj2

/-- Existence of the first successful target width `r ≤ G.induced.treewidth` matched by
`findApproxTreeDecomp G`. -/
private theorem findApproxTreeDecomp_first_hit (G : Graph) :
    ∃ r ≤ G.induced.treewidth,
      (∀ j < r, twApproxWithBudget G.distinctVertices.length G.adjBits j (16 * 8 ^ j) = none) ∧
      twApproxWithBudget G.distinctVertices.length G.adjBits r (16 * 8 ^ r) =
        some (findApproxTreeDecomp G) := by
  have hlt : G.finGraph.treewidth < 0 + (G.distinctVertices.length + 1) := by
    have hcard := SimpleGraph.treewidth_le_card (G := G.finGraph)
    rw [Fintype.card_fin] at hcard
    omega
  obtain ⟨r, _, hrg, hnone, hsome⟩ := findApproxTreeDecompAux_spec (Graph.adjEncodes_adjBits G)
    (G.distinctVertices.length + 1) 0 (Nat.zero_le _) hlt
  exact ⟨r, G.treewidth_finGraph ▸ hrg, fun j hj => hnone j (Nat.zero_le j) hj, hsome⟩

/-- Soundness, width (`≤ 4 * tw + 4`), and node count (`≤ 2 * |V| + 1`) of
`findApproxTreeDecomp`. -/
theorem findApproxTreeDecomp_spec (G : Graph) :
    (findApproxTreeDecomp G).Valid G.finGraph ∧
      (findApproxTreeDecomp G).width ≤ 4 * G.induced.treewidth + 4 ∧
      (findApproxTreeDecomp G).nodes.length ≤ 2 * G.distinctVertices.length + 1 := by
  obtain ⟨r, hr, -, hsome⟩ := findApproxTreeDecomp_first_hit G
  obtain ⟨hv, hw, hl⟩ := twApproxWithBudget_sound (Graph.adjEncodes_adjBits G) hsome
  exact ⟨hv, hw.trans (by omega), hl⟩

/-- Transport `findApproxTreeDecomp G` along `G.finGraphIso` to `G.induced`. -/
def findApproxTreeDecompRooted (G : Graph) :
    G.induced.RootedTreeDecomposition ((findApproxTreeDecomp G).nodes.length - 1) :=
  let h := (findApproxTreeDecomp_spec G).1
  let R := (findApproxTreeDecomp G).toRootedTreeDecomposition G.finGraph h
  { parent := R.parent
    parent_zero := R.parent_zero
    parent_lt := R.parent_lt
    bag := fun i => (R.bag i).map G.vertexEquiv.toEmbedding
    exists_mem_bag := fun v =>
      let ⟨i, hi⟩ := R.exists_mem_bag (G.vertexEquiv.symm v)
      ⟨i, Finset.mem_map.mpr ⟨G.vertexEquiv.symm v, hi, Equiv.apply_symm_apply _ v⟩⟩
    exists_adj_mem_bag := fun u v huv =>
      let ⟨i, hu, hv⟩ := R.exists_adj_mem_bag (u := G.vertexEquiv.symm u)
        (v := G.vertexEquiv.symm v) (by simpa [Graph.finGraph_adj] using huv)
      ⟨i, Finset.mem_map.mpr ⟨_, hu, Equiv.apply_symm_apply _ u⟩,
        Finset.mem_map.mpr ⟨_, hv, Equiv.apply_symm_apply _ v⟩⟩
    top_unique := fun v i j hi hit hj hjt =>
      R.top_unique (G.vertexEquiv.symm v) i j
        (by simpa [Finset.mem_map] using hi)
        (hit.imp id fun hn hm => hn (Finset.mem_map.mpr ⟨_, hm, Equiv.apply_symm_apply _ v⟩))
        (by simpa [Finset.mem_map] using hj)
        (hjt.imp id fun hn hm => hn (Finset.mem_map.mpr ⟨_, hm, Equiv.apply_symm_apply _ v⟩)) }

/-- The bag of node `i` in `findApproxTreeDecompRooted G` is the image of the flat bag
`(findApproxTreeDecomp G).bagFinset G.distinctVertices.length i.val` under `G.vertexEquiv`. -/
@[simp, scoped grind =]
theorem findApproxTreeDecompRooted_bag (G : Graph)
    (i : Fin ((findApproxTreeDecomp G).nodes.length - 1 + 1)) :
    (findApproxTreeDecompRooted G).bag i =
      ((findApproxTreeDecomp G).bagFinset G.distinctVertices.length i.val).map
        G.vertexEquiv.toEmbedding := by
  simp [findApproxTreeDecompRooted]

/-- The parent of node `i` in `findApproxTreeDecompRooted G` has index
`((findApproxTreeDecomp G).nodes.getD i.val default).parent`. -/
@[simp, scoped grind =]
theorem findApproxTreeDecompRooted_parent (G : Graph)
    (i : Fin ((findApproxTreeDecomp G).nodes.length - 1 + 1)) :
    ((findApproxTreeDecompRooted G).parent i).val =
      ((findApproxTreeDecomp G).nodes.getD i.val default).parent := by
  simp [findApproxTreeDecompRooted]

/-- `findApproxTreeDecompRooted G` has the same width as `findApproxTreeDecomp G`. -/
@[simp, scoped grind =]
theorem width_findApproxTreeDecompRooted_eq (G : Graph) :
    (findApproxTreeDecompRooted G).width = (findApproxTreeDecomp G).width := by
  have hspec := findApproxTreeDecomp_spec G
  rw [← RootedTreeList.width_toRootedTreeDecomposition G.finGraph hspec.1]
  refine le_antisymm ?_ ?_
  · rw [SimpleGraph.RootedTreeDecomposition.width_le_iff]
    intro i
    rw [findApproxTreeDecompRooted_bag, Finset.card_map,
      ← RootedTreeList.toRootedTreeDecomposition_bag G.finGraph hspec.1 i]
    exact SimpleGraph.RootedTreeDecomposition.card_bag_le _ i
  · rw [SimpleGraph.RootedTreeDecomposition.width_le_iff]
    intro i
    have hcard := SimpleGraph.RootedTreeDecomposition.card_bag_le
      (findApproxTreeDecompRooted G) i
    rwa [findApproxTreeDecompRooted_bag, Finset.card_map,
      ← RootedTreeList.toRootedTreeDecomposition_bag G.finGraph hspec.1 i] at hcard

/-- `findApproxTreeDecompRooted G` has width at most `4 * G.induced.treewidth + 4`. -/
theorem width_findApproxTreeDecompRooted_le (G : Graph) :
    (findApproxTreeDecompRooted G).width ≤ 4 * G.induced.treewidth + 4 := by
  rw [width_findApproxTreeDecompRooted_eq]
  exact (findApproxTreeDecomp_spec G).2.1

/-- Boundary witness on the empty graph. -/
private example :
    findApproxTreeDecomp { vertices := [], edges := [] } =
      { nodes := [{ parent := 0, bag := [] }] } :=
  rfl

/-- Boundary witness on the 3-vertex path `0 - 1 - 2`. -/
private example :
    let G : Graph := { vertices := [0, 1, 2], edges := [(0, 1), (1, 2)] }
    (findApproxTreeDecomp G).width ≤ 4 ∧ (findApproxTreeDecomp G).nodes.length ≤ 7 := by
  decide

/-- Boundary witness on `K_4`. -/
private example :
    let G : Graph :=
      { vertices := [0, 1, 2, 3], edges := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] }
    (findApproxTreeDecomp G).Valid G.finGraph ∧
      (findApproxTreeDecomp G).width ≤ 4 * G.induced.treewidth + 4 ∧
      (findApproxTreeDecomp G).nodes.length ≤ 9 := by
  intro G
  have h := findApproxTreeDecomp_spec G
  exact ⟨h.1, h.2.1, h.2.2.trans (by decide)⟩

/-! ### Section 3: Polynomial-time certificates for `BoundedSeparator` subroutines -/

namespace TreewidthApprox

section PolyTimeSubroutines

private theorem length_encTreeBagNode_le (nd : TreeBagNode) {p b : ℕ}
    (hp : nd.parent ≤ p) (hlen : nd.bag.length ≤ b) (hmem : ∀ v ∈ nd.bag, v ≤ b) :
    (encTreeBagNode nd).length ≤ 2 * p + b * (2 * b + 1) + 1 := by
  have hp' : (encNat nd.parent).length ≤ p := (length_encNat_le_self nd.parent).trans hp
  have hbag : (encList encNat nd.bag).length ≤ b * (2 * b + 1) :=
    length_encList_le_mul encNat hlen fun v hv => (length_encNat_le_self v).trans (hmem v hv)
  enc_len [encTreeBagNode_apply]

private theorem length_encRootedTreeList_le (R : RootedTreeList) {m p b : ℕ}
    (hlen : R.nodes.length ≤ m)
    (hnd : ∀ nd ∈ R.nodes, nd.parent ≤ p ∧ nd.bag.length ≤ b ∧ ∀ v ∈ nd.bag, v ≤ b) :
    (encRootedTreeList R).length ≤ m * (2 * (2 * p + b * (2 * b + 1) + 1) + 1) := by
  have hlist : (encList encTreeBagNode R.nodes).length ≤
      m * (2 * (2 * p + b * (2 * b + 1) + 1) + 1) :=
    length_encList_le_mul encTreeBagNode hlen fun nd h =>
      length_encTreeBagNode_le nd (hnd nd h).1 (hnd nd h).2.1 (hnd nd h).2.2
  enc_len [encRootedTreeList_apply]

private theorem computableInPolyTime_boolNot {γ : Type} {encIn : γ ↪ List Bool} {f : γ → Bool}
    (hf : ComputableInPolyTime f encIn encBool) :
    ComputableInPolyTime (fun x => !(f x)) encIn encBool :=
  bool_not.comp hf

private theorem computableInPolyTime_optionSome {γ α : Type} {encIn : γ ↪ List Bool}
    (enc : α ↪ List Bool) {f : γ → α} (hf : ComputableInPolyTime f encIn enc) :
    ComputableInPolyTime (fun x => some (f x)) encIn (encSilentOption enc) :=
  (optionSome enc).comp hf

private theorem computableInPolyTime_indicesOfBits_unary {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {bs : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hbs : ComputableInPolyTime bs encIn encBits) :
    ComputableInPolyTime (fun x => indicesOfBits (n x) (bs x)) encIn encUnaryList := by
  unfold indicesOfBits
  exact filterWithInput (range.comp hn)
    (bitsGetDWithInput (hbs.comp (fst encIn encUnary)) (snd encIn encUnary) false)

private theorem computableInPolyTime_indicesOfBits_nat {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {bs : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hbs : ComputableInPolyTime bs encIn encBits) :
    ComputableInPolyTime (fun x => indicesOfBits (n x) (bs x)) encIn (encList encNat) :=
  reencodeList (computableInPolyTime_indicesOfBits_unary hn hbs) unary_to_binary

private theorem computableInPolyTime_splitCap :
    ComputableInPolyTime
      (fun p : (SepInput × ℕ) × ℕ =>
        splitCap p.1.1.n p.1.1.adj p.1.1.Z p.1.1.A p.1.1.B p.1.2 p.2)
      (encProd (encProd encSepInput encUnary) encUnary) encUnary := by
  let encIn := encProd (encProd encSepInput encUnary) encUnary
  have ha : ComputableInPolyTime (fun p : (SepInput × ℕ) × ℕ => p.1.1) encIn encSepInput :=
    (fst encSepInput encUnary).comp (fst _ _)
  have hn := encSepInput_n_polyTime ha
  have hadj := encSepInput_adj_polyTime ha
  have hZ := encSepInput_Z_polyTime ha
  have hA := encSepInput_A_polyTime ha
  have hB := encSepInput_B_polyTime ha
  have hx : ComputableInPolyTime (fun p : (SepInput × ℕ) × ℕ => p.1.2) encIn encUnary :=
    (snd encSepInput encUnary).comp (fst _ _)
  have hy : ComputableInPolyTime (fun p : (SepInput × ℕ) × ℕ => p.2) encIn encUnary := snd _ _
  have hn1 := unary_add' hn (const 1)
  have hn2 := unary_add' hn (const 2)
  have h2n2 := unary_add' (unary_add' hn hn) (const 2)
  have hxm2 := unary_sub' hx (const 2)
  have hym2 := unary_sub' hy (const 2)
  have hxmn := unary_sub' (unary_sub' hx hn) (const 2)
  unfold splitCap adjAt
  exact ite' (bool_and' (bool_and' (unary_beq hx (const 0)) (unary_le' (const 2) hy))
        (unary_lt' hy hn2))
      (ite' (bitsGetDWithInput hA hym2 false) hn1 (const 0))
    (ite' (bool_and' (bool_and' (unary_le' hn2 hx) (unary_lt' hx h2n2)) (unary_beq hy (const 1)))
      (ite' (bitsGetDWithInput hB hxmn false) hn1 (const 0))
    (ite' (bool_and' (bool_and' (unary_le' (const 2) hx) (unary_lt' hx hn2))
        (unary_beq hy (unary_add' hx hn)))
      (ite' (bool_not.comp (bitsGetDWithInput hZ hxm2 false)) (const 1) (const 0))
    (ite' (bool_and' (bool_and' (bool_and' (unary_le' hn2 hx) (unary_lt' hx h2n2))
        (unary_le' (const 2) hy)) (unary_lt' hy hn2))
      (ite' (bitsGetDWithInput hadj (unary_add' (unary_mul' hxmn hn) hym2) false) hn1 (const 0))
      (const 0))))

private theorem computableInPolyTime_splitResPos :
    ComputableInPolyTime
      (fun p : ((SepInput × List ℕ) × ℕ) × ℕ =>
        splitResPos p.1.1.1.n p.1.1.1.adj p.1.1.1.Z p.1.1.1.A p.1.1.1.B p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encSepInput encUnaryList) encUnary) encUnary) encBool := by
  let encP := encProd encSepInput encUnaryList
  let encIn := encProd (encProd encP encUnary) encUnary
  have ha : ComputableInPolyTime (fun p : ((SepInput × List ℕ) × ℕ) × ℕ => p.1.1.1)
      encIn encSepInput := (fst encSepInput encUnaryList).comp ((fst encP encUnary).comp (fst _ _))
  have hfl : ComputableInPolyTime (fun p : ((SepInput × List ℕ) × ℕ) × ℕ => p.1.1.2)
      encIn encUnaryList := (snd encSepInput encUnaryList).comp ((fst encP encUnary).comp (fst _ _))
  have hx : ComputableInPolyTime (fun p : ((SepInput × List ℕ) × ℕ) × ℕ => p.1.2)
      encIn encUnary := (snd encP encUnary).comp (fst _ _)
  have hy : ComputableInPolyTime (fun p : ((SepInput × List ℕ) × ℕ) × ℕ => p.2)
      encIn encUnary := snd _ _
  have hm := unary_add' (unary_add' (encSepInput_n_polyTime ha) (encSepInput_n_polyTime ha))
    (const 2)
  have hcap := computableInPolyTime_splitCap.comp ((ha.prod hx).prod hy)
  have hfxy := listGetDWithInput hfl (unary_add' (unary_mul' hx hm) hy) 0
  have hfyx := listGetDWithInput hfl (unary_add' (unary_mul' hy hm) hx) 0
  unfold splitResPos
  exact unary_lt' (const 0) (unary_add' (unary_sub' hcap hfxy) hfyx)

/-- One residual-BFS relaxation round `bfsRound` on the vertex-split network is polynomial-time. -/
theorem computableInPolyTime_bfsRound :
    ComputableInPolyTime
      (fun p : (SepInput × List ℕ) × List (Option ℕ) =>
        bfsRound (p.1.1.n + p.1.1.n + 2)
          (splitResPos p.1.1.n p.1.1.adj p.1.1.Z p.1.1.A p.1.1.B p.1.2) p.2)
      (encProd (encProd encSepInput encUnaryList) encParentTable) encParentTable := by
  let encS := encProd encSepInput encUnaryList
  let encP := encProd encS encParentTable
  let encQ := encProd encP encUnary
  have hm : ComputableInPolyTime
      (fun p : (SepInput × List ℕ) × List (Option ℕ) => p.1.1.n + p.1.1.n + 2) encP encUnary :=
    unary_add' (unary_add' (encSepInput_n_polyTime ((fst _ _).comp (fst _ _)))
      (encSepInput_n_polyTime ((fst _ _).comp (fst _ _)))) (const 2)
  have hget : ComputableInPolyTime
      (fun q : ((SepInput × List ℕ) × List (Option ℕ)) × ℕ => q.1.2.getD q.2 none)
      encQ (encSilentOption encUnary) :=
    listGetDWithInput ((snd encS encParentTable).comp (fst _ _)) (snd _ _) none
  have hfind : ComputableInPolyTime
      (fun q : ((SepInput × List ℕ) × List (Option ℕ)) × ℕ =>
        (List.range (q.1.1.1.n + q.1.1.1.n + 2)).find? fun u =>
          (q.1.2.getD u none).isSome &&
            splitResPos q.1.1.1.n q.1.1.1.adj q.1.1.1.Z q.1.1.1.A q.1.1.1.B q.1.1.2 u q.2)
      encQ (encSilentOption encUnary) :=
    findWithInput (range.comp (hm.comp (fst _ _)))
      (bool_and'
        (optionIsSome (listGetDWithInput
          ((snd encS encParentTable).comp ((fst encP encUnary).comp (fst _ _))) (snd _ _) none))
        (computableInPolyTime_splitResPos.comp
          ((((fst encS encParentTable).comp ((fst encP encUnary).comp (fst _ _))).prod
            (snd encQ encUnary)).prod ((snd encP encUnary).comp (fst _ _)))))
  unfold bfsRound
  refine mapWithInput (range.comp hm) ?_
  refine (hget.optionElimWithInput (body := fun _ p => some p) hfind
    ((optionSome encUnary).comp (snd _ _))).of_enc_eq fun q => congrArg _ ?_
  cases q.1.2.getD q.2 none <;> rfl

private theorem mem_bfsRound_le (m : ℕ) (resPos : ℕ → ℕ → Bool) {par : List (Option ℕ)}
    (hpar : ∀ x ∈ par, ∀ u, x = some u → u ≤ m) :
    ∀ x ∈ bfsRound m resPos par, ∀ u, x = some u → u ≤ m := by
  intro x hx u hu
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
  cases hg : par.getD v none with
  | some p =>
    rw [hg] at hu
    obtain rfl := Option.some.inj hu
    exact (List.getD_mem_or par v none).elim (fun hm => hpar _ (hg ▸ hm) p rfl)
      fun heq => absurd (hg.symm.trans heq) (by simp)
  | none =>
    rw [hg] at hu
    exact Nat.le_of_lt (List.mem_range.mp (List.mem_of_find?_eq_some hu))

/-- Full residual-BFS reachability on the vertex-split network is computable in polynomial time. -/
theorem computableInPolyTime_bfsReach :
    ComputableInPolyTime
      (fun p : SepInput × List ℕ =>
        bfsReach (p.1.n + p.1.n + 2) (splitResPos p.1.n p.1.adj p.1.Z p.1.A p.1.B p.2))
      (encProd encSepInput encUnaryList) encParentTable := by
  let encIn := encProd encSepInput encUnaryList
  have hm : ComputableInPolyTime (fun p : SepInput × List ℕ => p.1.n + p.1.n + 2) encIn encUnary :=
    unary_add' (unary_add' (encSepInput_n_polyTime (fst _ _)) (encSepInput_n_polyTime (fst _ _)))
      (const 2)
  have hn : ∀ p : SepInput × List ℕ, p.1.n ≤ (encIn p).length := fun p => by
    have h1 := encSepInput_n_length_le p.1
    have h2 : (encSepInput p.1).length ≤ (encIn p).length := by
      dsimp only [encIn]
      enc_len
    simpa only [encUnary_apply, List.length_replicate] using h1.trans h2
  unfold bfsReach
  refine foldlWith_inv (encIn := encIn) (encP := encIn) (encA := encUnary)
    (encB := encParentTable) (encL := encUnaryList)
    (par := id) (list := fun p => List.range (p.1.n + p.1.n + 2))
    (init := fun p => bfsInit (p.1.n + p.1.n + 2))
    (step := fun p par _ => bfsRound (p.1.n + p.1.n + 2)
      (splitResPos p.1.n p.1.adj p.1.Z p.1.A p.1.B p.2) par)
    id' (range.comp hm)
    (listSetWithInput (encSilentOption encUnary) (replicate hm (const none)) (const 0)
      (const (some 0)))
    (computableInPolyTime_bfsRound.comp (fst _ _))
    (fun p par => par.length = p.1.n + p.1.n + 2 ∧
      ∀ x ∈ par, ∀ u, x = some u → u ≤ p.1.n + p.1.n + 2)
    (fun p => ⟨by simp [bfsInit], fun x hx u hu =>
      (List.mem_or_eq_of_mem_set hx).elim
        (fun h => absurd ((List.eq_of_mem_replicate h).symm.trans hu) (by simp))
        fun h => (Option.some.inj (h.symm.trans hu)) ▸ Nat.zero_le _⟩)
    (fun p par _ _ h => ⟨length_bfsRound .., mem_bfsRound_le _ _ h.2⟩)
    (size := fun p => (p.1.n + p.1.n + 2) * (2 * (p.1.n + p.1.n + 3) + 1))
    (by growth_poly [hn])
    (fun p par h => length_encList_le_mul (encSilentOption encUnary) h.1.le fun x hx =>
      length_encOption_le encUnary fun u hu => by
        simpa only [encUnary_apply, List.length_replicate] using h.2 x hx u hu)

private theorem val_le_encParentTable {par : List (Option ℕ)} {i u : ℕ}
    (h : par.getD i none = some u) : u ≤ (encParentTable par).length :=
  (List.getD_mem_or par i none).elim
    (fun hm => by
      have hle := length_le_encList_of_mem (encSilentOption encUnary) (h ▸ hm)
      simp only [encSilentOption_some, List.length_cons, encUnary_apply,
        List.length_replicate] at hle
      exact Nat.le_of_lt hle)
    fun heq => absurd (h.symm.trans heq) (by simp)

private theorem computableInPolyTime_traceStep :
    ComputableInPolyTime
      (fun p : List (Option ℕ) × (ℕ × List ℕ) => traceStep p.1 p.2)
      (encProd encParentTable (encProd encUnary encUnaryList)) (encProd encUnary encUnaryList) := by
  let encSt := encProd encUnary encUnaryList
  let encIn := encProd encParentTable encSt
  have hget := listGetDWithInput (fst encParentTable encSt)
    ((fst encUnary encUnaryList).comp (snd encParentTable encSt)) none
  have hcont := hget.optionElimWithInput (body := fun p prev => (prev, prev :: p.2.2))
    (snd encParentTable encSt)
    ((snd encIn encUnary).prod (cons' (snd encIn encUnary)
      ((snd encUnary encUnaryList).comp ((snd encParentTable encSt).comp (fst encIn encUnary)))))
  have hres := ite' (unary_beq ((fst encUnary encUnaryList).comp (snd encParentTable encSt))
    (const 0)) (snd encParentTable encSt) hcont
  refine hres.of_enc_eq fun p => congrArg _ ?_
  dsimp only [Function.comp_apply, traceStep]
  split_ifs
  · rfl
  · cases p.1.getD p.2.1 none <;> rfl

/-- Backward path reconstruction `tracePath` from a BFS parent table is polynomial-time. -/
theorem computableInPolyTime_tracePath :
    ComputableInPolyTime (fun p : ℕ × List (Option ℕ) => tracePath p.1 p.2)
      (encProd encUnary encParentTable) encUnaryList := by
  let encIn := encProd encUnary encParentTable
  let encSt := encProd encUnary encUnaryList
  unfold tracePath
  refine (snd encUnary encUnaryList).comp (foldlWith_spec (encIn := encIn)
    (encP := encParentTable) (encA := encUnary) (encB := encSt) (encL := encUnaryList)
    (par := Prod.snd) (list := fun p => List.range p.1) (init := fun _ => (1, [1]))
    (step := fun par st _ => traceStep par st)
    (snd _ _) (range.comp (fst _ _)) (const (1, [1]))
    (computableInPolyTime_traceStep.comp (fst _ _))
    (fun p pre st =>
      let B := (encParentTable p.2).length + 1
      st.1 ≤ B ∧ st.2.length ≤ pre.length + 1 ∧ ∀ x ∈ st.2, x ≤ B)
    (fun p => ⟨by omega, by simp, fun x hx => by
      obtain rfl := List.mem_singleton.mp hx
      omega⟩)
    (fun p pre st _ _ h => by
      dsimp only [traceStep] at h ⊢
      split_ifs
      · exact ⟨h.1, h.2.1.trans (by simp), h.2.2⟩
      · cases hg : p.2.getD st.1 none with
        | none => exact ⟨h.1, h.2.1.trans (by simp), h.2.2⟩
        | some prev =>
          have hprev := (val_le_encParentTable hg).trans (Nat.le_succ _)
          exact ⟨hprev, by simpa [List.length_append] using Nat.add_le_add_right h.2.1 1,
            fun x hx => (List.mem_cons.mp hx).elim (· ▸ hprev) (h.2.2 x)⟩)
    (size := fun p =>
      2 * ((encParentTable p.2).length + 1) +
      (p.1 + 1) * (2 * ((encParentTable p.2).length + 1) + 1) + 1)
    (by growth_poly)
    (fun p pre st hpre h => by
      have hplen : pre.length ≤ p.1 := by simpa using hpre.length_le
      have h1 : (encUnary st.1).length ≤ (encParentTable p.2).length + 1 := by
        simpa only [encUnary_apply, List.length_replicate] using h.1
      have h2 : (encList encUnary st.2).length ≤
          (p.1 + 1) * (2 * ((encParentTable p.2).length + 1) + 1) :=
        length_encList_unary_le (h.2.1.trans (Nat.add_le_add_right hplen 1)) h.2.2
      dsimp only [encSt]
      enc_len [encUnaryList])).1

private theorem computableInPolyTime_augmentMatStep :
    ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × (ℕ × ℕ) => augmentMatStep p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnaryList) (encProd encUnary encUnary)) encUnaryList := by
  let encL := encProd encUnary encUnaryList
  let encE := encProd encUnary encUnary
  have hm := (fst encUnary encUnaryList).comp (fst encL encE)
  have hfl := (snd encUnary encUnaryList).comp (fst encL encE)
  have ha := (fst encUnary encUnary).comp (snd encL encE)
  have hb := (snd encUnary encUnary).comp (snd encL encE)
  have hba := unary_add' (unary_mul' hb hm) ha
  have hab := unary_add' (unary_mul' ha hm) hb
  have hfba := listGetDWithInput hfl hba 0
  have hfab := listGetDWithInput hfl hab 0
  unfold augmentMatStep
  exact ite_decide (unary_lt' (const 0) hfba)
    (listSetWithInput encUnary hfl hba (unary_sub' hfba (const 1)))
    (listSetWithInput encUnary hfl hab (unary_add' hfab (const 1)))

private theorem computableInPolyTime_consecutivePairs :
    ComputableInPolyTime (fun p : List ℕ => p.consecutivePairs)
      encUnaryList (encList (encProd encUnary encUnary)) :=
  (zip encUnary encUnary).comp (id'.prod (listTail encUnary))

/-- Unit-flow augmentation `augmentMat` along a vertex path is computable in polynomial time. -/
theorem computableInPolyTime_augmentMat :
    ComputableInPolyTime (fun a : AugmentInput => augmentMat a.m a.flow a.path)
      encAugmentInput encUnaryList := by
  have hfl_len : ∀ a : AugmentInput, a.flow.length ≤ (encAugmentInput a).length := fun a =>
    (length_le_length_encList encUnary a.flow).trans (encAugmentInput_flow_length_le a)
  have hfl_enc : ∀ a : AugmentInput, (encUnaryList a.flow).length ≤ (encAugmentInput a).length :=
    encAugmentInput_flow_length_le
  have hp_len : ∀ a : AugmentInput, a.path.length ≤ (encAugmentInput a).length := fun a =>
    (length_le_length_encList encUnary a.path).trans (encAugmentInput_path_length_le a)
  unfold augmentMat
  refine (foldlWith_spec (encIn := encAugmentInput) (encP := encUnary)
    (encA := encProd encUnary encUnary) (encB := encUnaryList)
    (encL := encList (encProd encUnary encUnary))
    (par := AugmentInput.m) (list := fun a => a.path.consecutivePairs) (init := AugmentInput.flow)
    (step := augmentMatStep)
    (encAugmentInput_m_polyTime id')
    (computableInPolyTime_consecutivePairs.comp (encAugmentInput_path_polyTime id'))
    (encAugmentInput_flow_polyTime id')
    computableInPolyTime_augmentMatStep
    (fun a pre acc => acc.length = a.flow.length ∧
      ∀ x ∈ acc, x ≤ (encUnaryList a.flow).length + pre.length)
    (fun a => ⟨rfl, fun x hx => by
      have := length_le_encList_of_mem encUnary hx
      simpa only [encUnary_apply, List.length_replicate, List.length_nil, add_zero] using this⟩)
    (fun a pre acc e _ h => by
      refine ⟨(length_augmentMatStep _ _ _).trans h.1, fun x hx => ?_⟩
      have hget (idx : ℕ) : acc.getD idx 0 ≤ (encUnaryList a.flow).length + pre.length :=
        List.getD_le_of_forall_le h.2 idx
      dsimp only [augmentMatStep] at hx
      split_ifs at hx <;>
        exact (List.mem_or_eq_of_mem_set hx).elim
          (fun hm => (h.2 x hm).trans (by simp)) fun heq => by
          have := hget (e.2 * a.m + e.1)
          have := hget (e.1 * a.m + e.2)
          simp only [List.length_append, List.length_singleton]
          omega)
    (size := fun a => a.flow.length * (2 * ((encUnaryList a.flow).length + a.path.length) + 1))
    (by growth_poly [hfl_len, hfl_enc, hp_len])
    (fun a pre acc hpre h => by
      have hplen : pre.length ≤ a.path.length :=
        hpre.length_le.trans (by simp [List.consecutivePairs])
      exact length_encList_unary_le h.1.le fun x hx =>
        (h.2 x hx).trans (Nat.add_le_add_left hplen _))).1

private theorem computableInPolyTime_extractSepResult :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List (Option ℕ) => extractSepResult p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encBits) encParentTable) encBoundedSepResult := by
  let encL := encProd encUnary encBits
  let encIn := encProd encL encParentTable
  have hn := (fst encUnary encBits).comp (fst encL encParentTable)
  have hZ := (snd encUnary encBits).comp (fst encL encParentTable)
  have hpar := snd encL encParentTable
  have hv := snd encIn encUnary
  have hsep : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List (Option ℕ) => (extractSepResult p.1.1 p.1.2 p.2).sep)
      encIn encBits := by
    unfold extractSepResult
    exact mapToBitsWithInput (range.comp hn)
      (bool_and' (bool_and' (bool_not.comp (bitsGetDWithInput (hZ.comp (fst _ _)) hv false))
          (optionIsSome (listGetDWithInput (hpar.comp (fst _ _)) (unary_add' hv (const 2)) none)))
        (bool_not.comp (optionIsSome (listGetDWithInput (hpar.comp (fst _ _))
          (unary_add' (unary_add' hv (hn.comp (fst _ _))) (const 2)) none))))
  have hside : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List (Option ℕ) => (extractSepResult p.1.1 p.1.2 p.2).side)
      encIn encBits := by
    unfold extractSepResult
    exact mapToBitsWithInput (range.comp hn)
      (optionIsSome (listGetDWithInput (hpar.comp (fst _ _))
        (unary_add' (unary_add' hv (hn.comp (fst _ _))) (const 2)) none))
  exact encBoundedSepResult_mk_polyTime hsep hside

/-- One augmenting-path / cut-extraction round `sepLoopStep` is computable in polynomial time. -/
theorem computableInPolyTime_sepLoopStep :
    ComputableInPolyTime
      (fun p : SepInput × SepLoopState => sepLoopStep p.1.n p.1.adj p.1.Z p.1.A p.1.B p.2)
      (encProd encSepInput encSepLoopState) encSepLoopState := by
  have ha := fst encSepInput encSepLoopState
  have hst := snd encSepInput encSepLoopState
  have hn := encSepInput_n_polyTime ha
  have hm := unary_add' (unary_add' hn hn) (const 2)
  have hfl := encSepLoopState_flow_polyTime hst
  have hpar := computableInPolyTime_bfsReach.comp (ha.prod hfl)
  have hcut := encSepLoopState_mk_polyTime hfl
    (computableInPolyTime_optionSome encBoundedSepResult (computableInPolyTime_extractSepResult.comp
      ((hn.prod (encSepInput_Z_polyTime ha)).prod hpar)))
  have haug := encSepLoopState_mk_polyTime
    (computableInPolyTime_augmentMat.comp (encAugmentInput_mk_polyTime hm hfl
      (computableInPolyTime_tracePath.comp (hm.prod hpar))))
    (encSepLoopState_found_polyTime hst)
  have hcond := optionIsNone (listGetDWithInput hpar (const 1) none)
  have hnone := ite' hcond hcut haug
  have hfull := (encSepLoopState_found_polyTime hst).optionElimWithInput
    (body := fun p _ => p.2) hnone (hst.comp (fst _ _))
  refine hfull.of_enc_eq fun p => congrArg _ ?_
  dsimp only [Function.comp_apply, sepLoopStep]
  cases p.2.found with
  | some _ => rfl
  | none =>
    dsimp only
    split_ifs <;> rfl

/-- **Polynomial-time bounded minimum vertex separator:** `boundedMinSeparator` is computable in
polynomial time when `n` and `bound` are encoded in unary. -/
theorem computableInPolyTime_boundedMinSeparator :
    ComputableInPolyTime
      (fun a : SepInput => boundedMinSeparator a.n a.adj a.Z a.A a.B a.bound)
      encSepInput (encSilentOption encBoundedSepResult) := by
  have hn : ∀ a : SepInput, a.n ≤ (encSepInput a).length := fun a => by
    simpa only [encUnary_apply, List.length_replicate] using encSepInput_n_length_le a
  have hb : ∀ a : SepInput, a.bound ≤ (encSepInput a).length := fun a => by
    simpa only [encUnary_apply, List.length_replicate] using encSepInput_bound_length_le a
  have hm := unary_add' (unary_add' (encSepInput_n_polyTime id') (encSepInput_n_polyTime id'))
    (const 2)
  unfold boundedMinSeparator
  refine encSepLoopState_found_polyTime (foldlWith_spec (encIn := encSepInput) (encP := encSepInput)
    (encA := encUnary) (encB := encSepLoopState) (encL := encUnaryList)
    (par := id) (list := fun a => List.range (a.bound + 1)) (init := fun a => sepLoopInit a.n)
    (step := fun a st _ => sepLoopStep a.n a.adj a.Z a.A a.B st)
    id' (range.comp (unary_add' (encSepInput_bound_polyTime id') (const 1)))
    (encSepLoopState_mk_polyTime (replicate (unary_mul' hm hm) (const 0)) (const none))
    (computableInPolyTime_sepLoopStep.comp (fst _ _))
    (fun a pre st =>
      st.flow.length = (a.n + a.n + 2) * (a.n + a.n + 2) ∧
      (∀ x ∈ st.flow, x ≤ pre.length * (a.n + a.n + 3)) ∧
      (∀ res, st.found = some res → res.sep.length = a.n ∧ res.side.length = a.n))
    (fun a => ⟨by simp [sepLoopInit], fun x hx => by
      simp [sepLoopInit] at hx
      omega, fun _ h => absurd h (by simp [sepLoopInit])⟩)
    (fun a pre st _ _ h => ⟨(length_sepLoopStep_flow ..).trans h.1,
      fun x hx => by
        have h1 := mem_sepLoopStep_flow_le h.2.1 x hx
        simpa [List.length_append, Nat.add_mul] using h1,
      fun res hres => length_sepLoopStep_found h.2.2 res hres⟩)
    (size := fun a =>
      2 * ((a.n + a.n + 2) * (a.n + a.n + 2) * (2 * ((a.bound + 1) * (a.n + a.n + 3)) + 1)) +
      (2 * a.n + a.n + 2) + 1)
    (by growth_poly [hn, hb])
    (fun a pre st hpre h => by
      have hplen : pre.length ≤ a.bound + 1 := by simpa using hpre.length_le
      have hflow : (encList encUnary st.flow).length ≤
          (a.n + a.n + 2) * (a.n + a.n + 2) * (2 * ((a.bound + 1) * (a.n + a.n + 3)) + 1) :=
        length_encList_unary_le h.1.le fun x hx =>
          (h.2.1 x hx).trans (Nat.mul_le_mul_right _ hplen)
      have hfound : (encSilentOption encBoundedSepResult st.found).length ≤
          2 * a.n + a.n + 2 :=
        length_encOption_le encBoundedSepResult fun res hres => by
          obtain ⟨hs1, hs2⟩ := h.2.2 res hres
          have h1 : (encBits res.sep).length = a.n := by simpa only [encBits_apply] using hs1
          have h2 : (encBits res.side).length = a.n := by simpa only [encBits_apply] using hs2
          enc_len [encBoundedSepResult_apply]
      enc_len [encSepLoopState_apply, encUnaryList])).1

/-! ### Section 4: Polynomial-time certificates for `Approx` subroutines -/

/-- Testing one bipartition mask `tryMaskSep` is computable in polynomial time. -/
theorem computableInPolyTime_tryMaskSep :
    ComputableInPolyTime
      (fun a : TryMaskInput => tryMaskSep a.sub.args.n a.sub.args.adj a.sub.item.comp
        a.sub.item.boundary a.sub.wVerts a.sub.args.k a.m)
      encTryMaskInput (encSilentOption encBalancedSepChoice) := by
  have hsub := encTryMaskInput_sub_polyTime (id' (encIn := encTryMaskInput))
  have hargs := encBalancedSepInput_args_polyTime hsub
  have hitem := encBalancedSepInput_item_polyTime hsub
  have hn := encApproxInput_n_polyTime hargs
  have hC := encWorkItem_comp_polyTime hitem
  have hW := encWorkItem_boundary_polyTime hitem
  have hk := encApproxInput_k_polyTime hargs
  have hbit := binary_testBit
    (unary_to_binary.comp ((encTryMaskInput_m_polyTime id').comp (fst _ _)))
    (idxOfWithInput ((encBalancedSepInput_wVerts_polyTime hsub).comp (fst _ _)) (snd _ _))
  have hWv := bitsGetDWithInput (hW.comp (fst encTryMaskInput encUnary)) (snd _ _) false
  have hCv := bitsGetDWithInput (hC.comp (fst encTryMaskInput encUnary)) (snd _ _) false
  have hW₁ := mapToBitsWithInput
    (f := fun a v => a.sub.item.boundary.getD v false && a.m.testBit (a.sub.wVerts.idxOf v))
    (range.comp hn) (bool_and' hWv hbit)
  have hW₂ := mapToBitsWithInput
    (f := fun a v => a.sub.item.boundary.getD v false && !(a.m.testBit (a.sub.wVerts.idxOf v)))
    (range.comp hn) (bool_and' hWv (computableInPolyTime_boolNot hbit))
  have hZ := mapToBitsWithInput
    (f := fun a v => !(a.sub.item.comp.getD v false || a.sub.item.boundary.getD v false))
    (range.comp hn) (computableInPolyTime_boolNot (bool_or' hCv hWv))
  have hcap := unary_add' (unary_mul' (const 2) hk) (const 2)
  have hcond := bool_and'
    (unary_le' (bitsCountWithInput hW₁ (const true)) hcap)
    (unary_le' (bitsCountWithInput hW₂ (const true)) hcap)
  have hsep := computableInPolyTime_boundedMinSeparator.comp
    (encSepInput_mk_polyTime hn (encApproxInput_adj_polyTime hargs) hZ hW₁ hW₂
      (unary_add' hk (const 1)))
  have hmap := hsep.optionMapWithInput
    (f := fun a res => BalancedSepChoice.mk
      ((List.range a.sub.args.n).map fun v =>
        a.sub.item.boundary.getD v false && a.m.testBit (a.sub.wVerts.idxOf v))
      ((List.range a.sub.args.n).map fun v =>
        a.sub.item.boundary.getD v false && !(a.m.testBit (a.sub.wVerts.idxOf v))) res)
    (encBalancedSepChoice_mk_polyTime (hW₁.comp (fst _ _)) (hW₂.comp (fst _ _)) (snd _ _))
  unfold tryMaskSep
  exact ite' hcond hmap (const none)

/-- Searching bipartitions up to unary `maskLimit` (`findBalancedSep`) is polynomial-time. -/
theorem computableInPolyTime_findBalancedSep :
    ComputableInPolyTime
      (fun a : BalancedSepInput => findBalancedSep a.args.n a.args.adj a.item.comp a.item.boundary
        a.wVerts a.args.k a.args.maskLimit)
      encBalancedSepInput (encSilentOption encBalancedSepChoice) := by
  have hml := encApproxInput_maskLimit_polyTime
    (encBalancedSepInput_args_polyTime (id' (encIn := encBalancedSepInput)))
  have htry := computableInPolyTime_tryMaskSep.comp
    (encTryMaskInput_mk_polyTime (fst encBalancedSepInput encUnary) (snd _ _))
  unfold findBalancedSep
  exact optionBindWithInput (findWithInput (range.comp hml) (optionIsSome htry)) htry

private def approxBranch1Some (a : ApproxInput) (st : ApproxState) (item : WorkItem)
    (rest : List WorkItem) (v : ℕ) : ApproxState :=
  let W' := (List.range a.n).map fun x => item.boundary.getD x false || decide (x = v)
  let C' := (List.range a.n).map fun x => item.comp.getD x false && decide (x ≠ v)
  ApproxState.mk (st.nodes ++ [TreeBagNode.mk item.parentIdx (indicesOfBits a.n W')])
    (if C'.any id then WorkItem.mk st.nodes.length C' W' :: rest else rest) true

private def approxBranch1 (a : ApproxInput) (st : ApproxState) (item : WorkItem)
    (rest : List WorkItem) : ApproxState :=
  match (List.range a.n).find? fun v => item.comp.getD v false with
  | none => ApproxState.mk (st.nodes ++ [TreeBagNode.mk item.parentIdx
      (indicesOfBits a.n item.boundary)]) rest true
  | some v => approxBranch1Some a st item rest v

private def approxBranch2Some (a : ApproxInput) (st : ApproxState) (item : WorkItem)
    (rest : List WorkItem) (ch : BalancedSepChoice) : ApproxState :=
  let B := (List.range a.n).map fun x => item.boundary.getD x false || ch.result.sep.getD x false
  let C₁ := (List.range a.n).map fun x =>
    item.comp.getD x false && !(ch.result.sep.getD x false) && ch.result.side.getD x false
  let C₂ := (List.range a.n).map fun x =>
    item.comp.getD x false && !(ch.result.sep.getD x false) && !(ch.result.side.getD x false)
  let W₁' := (List.range a.n).map fun x => ch.left.getD x false || ch.result.sep.getD x false
  let W₂' := (List.range a.n).map fun x => ch.right.getD x false || ch.result.sep.getD x false
  let wl₁ := if C₂.any id then WorkItem.mk st.nodes.length C₂ W₂' :: rest else rest
  ApproxState.mk (st.nodes ++ [TreeBagNode.mk item.parentIdx (indicesOfBits a.n B)])
    (if C₁.any id then WorkItem.mk st.nodes.length C₁ W₁' :: wl₁ else wl₁) true

private def approxBranch2 (a : ApproxInput) (st : ApproxState) (item : WorkItem)
    (rest : List WorkItem) : ApproxState :=
  match findBalancedSep a.n a.adj item.comp item.boundary
      (indicesOfBits a.n item.boundary) a.k a.maskLimit with
  | none => { st with ok := false }
  | some ch => approxBranch2Some a st item rest ch

private theorem computableInPolyTime_bitsOrMask {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {a b : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (ha : ComputableInPolyTime a encIn encBits)
    (hb : ComputableInPolyTime b encIn encBits) :
    ComputableInPolyTime
      (fun x => (List.range (n x)).map fun i => (a x).getD i false || (b x).getD i false)
      encIn encBits :=
  mapToBitsWithInput (range.comp hn)
    (bool_or' (bitsGetDWithInput (ha.comp (fst _ _)) (snd _ _) false)
      (bitsGetDWithInput (hb.comp (fst _ _)) (snd _ _) false))

private theorem computableInPolyTime_bitsAnyId {γ : Type} {encIn : γ ↪ List Bool}
    {bs : γ → List Bool} (hbs : ComputableInPolyTime bs encIn encBits) :
    ComputableInPolyTime (fun x => (bs x).any id) encIn encBool :=
  bitsAnyWithInput (test := fun _ b => b) hbs (snd encIn encBool)

private theorem computableInPolyTime_appendBagNode {γ : Type} {encIn : γ ↪ List Bool}
    {n parentIdx : γ → ℕ} {nodes : γ → List TreeBagNode} {bagBits : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hnds : ComputableInPolyTime nodes encIn (encList encTreeBagNode))
    (hp : ComputableInPolyTime parentIdx encIn encUnary)
    (hb : ComputableInPolyTime bagBits encIn encBits) :
    ComputableInPolyTime
      (fun x => nodes x ++ [TreeBagNode.mk (parentIdx x) (indicesOfBits (n x) (bagBits x))])
      encIn (encList encTreeBagNode) :=
  listAppend' hnds (cons' (encTreeBagNode_mk_polyTime (unary_to_binary.comp hp)
    (computableInPolyTime_indicesOfBits_nat hn hb)) (const []))

private theorem computableInPolyTime_pushWorkItem {γ : Type} {encIn : γ ↪ List Bool}
    {nodes : γ → List TreeBagNode} {comp boundary : γ → List Bool} {rest : γ → List WorkItem}
    (hnds : ComputableInPolyTime nodes encIn (encList encTreeBagNode))
    (hc : ComputableInPolyTime comp encIn encBits)
    (hb : ComputableInPolyTime boundary encIn encBits)
    (hr : ComputableInPolyTime rest encIn (encList encWorkItem)) :
    ComputableInPolyTime
      (fun x => if (comp x).any id then
        WorkItem.mk (nodes x).length (comp x) (boundary x) :: rest x else rest x)
      encIn (encList encWorkItem) :=
  ite' (computableInPolyTime_bitsAnyId hc)
    (cons' (encWorkItem_mk_polyTime ((length_list encTreeBagNode).comp hnds) hc hb) hr) hr

private theorem computableInPolyTime_approxBranch1 :
    ComputableInPolyTime
      (fun p : (ApproxInput × ApproxState) × (WorkItem × List WorkItem) =>
        approxBranch1 p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encApproxInput encApproxState) (encProd encWorkItem (encList encWorkItem)))
      encApproxState := by
  let encL := encProd encApproxInput encApproxState
  let encR := encProd encWorkItem (encList encWorkItem)
  let encIn := encProd encL encR
  have hn := encApproxInput_n_polyTime ((fst encApproxInput encApproxState).comp (fst encL encR))
  have hnds := encApproxState_nodes_polyTime
    ((snd encApproxInput encApproxState).comp (fst encL encR))
  have hit := (fst encWorkItem (encList encWorkItem)).comp (snd encL encR)
  have hrst := (snd encWorkItem (encList encWorkItem)).comp (snd encL encR)
  have hfind := findWithInput (test := fun p v => p.2.1.comp.getD v false) (range.comp hn)
    (bitsGetDWithInput ((encWorkItem_comp_polyTime hit).comp (fst _ _)) (snd _ _) false)
  have hW' := mapToBitsWithInput
    (f := fun q x => q.1.2.1.boundary.getD x false || decide (x = q.2))
    (range.comp (hn.comp (fst encIn encUnary)))
    (bool_or' (bitsGetDWithInput ((encWorkItem_boundary_polyTime hit).comp ((fst _ _).comp
      (fst _ _))) (snd _ _) false) (decide_eq' (snd _ _) ((snd encIn encUnary).comp (fst _ _))))
  have hC' := mapToBitsWithInput
    (f := fun q x => q.1.2.1.comp.getD x false && decide (x ≠ q.2))
    (range.comp (hn.comp (fst encIn encUnary)))
    (bool_and' (bitsGetDWithInput ((encWorkItem_comp_polyTime hit).comp ((fst _ _).comp
      (fst _ _))) (snd _ _) false) (decide_ne (snd _ _) ((snd encIn encUnary).comp (fst _ _))))
  refine (hfind.optionElimWithInput (body := fun p v => approxBranch1Some p.1.1 p.1.2 p.2.1 p.2.2 v)
    (encApproxState_mk_polyTime (computableInPolyTime_appendBagNode hn hnds
      (encWorkItem_parentIdx_polyTime hit) (encWorkItem_boundary_polyTime hit)) hrst (const true))
    (encApproxState_mk_polyTime
      (computableInPolyTime_appendBagNode (hn.comp (fst _ _)) (hnds.comp (fst _ _))
        ((encWorkItem_parentIdx_polyTime hit).comp (fst _ _)) hW')
      (computableInPolyTime_pushWorkItem (hnds.comp (fst _ _)) hC' hW' (hrst.comp (fst _ _)))
      (const true))).of_enc_eq fun p => congrArg _ (by
      dsimp only [approxBranch1, Function.comp_apply]
      cases (List.range p.1.1.n).find? fun v => p.2.1.comp.getD v false <;> rfl)

private theorem computableInPolyTime_approxBranch2 :
    ComputableInPolyTime
      (fun p : (ApproxInput × ApproxState) × (WorkItem × List WorkItem) =>
        approxBranch2 p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encApproxInput encApproxState) (encProd encWorkItem (encList encWorkItem)))
      encApproxState := by
  let encL := encProd encApproxInput encApproxState
  let encR := encProd encWorkItem (encList encWorkItem)
  let encIn := encProd encL encR
  let encQ := encProd encIn encBalancedSepChoice
  have ha := (fst encApproxInput encApproxState).comp (fst encL encR)
  have hst := (snd encApproxInput encApproxState).comp (fst encL encR)
  have hn := encApproxInput_n_polyTime ha
  have hnds := encApproxState_nodes_polyTime hst
  have hit := (fst encWorkItem (encList encWorkItem)).comp (snd encL encR)
  have hrst := (snd encWorkItem (encList encWorkItem)).comp (snd encL encR)
  have hch := snd encIn encBalancedSepChoice
  have hsepQ := encBoundedSepResult_sep_polyTime (encBalancedSepChoice_result_polyTime hch)
  have hsideQ := encBoundedSepResult_side_polyTime (encBalancedSepChoice_result_polyTime hch)
  have hnQ := hn.comp (fst encIn encBalancedSepChoice)
  have hndsQ := hnds.comp (fst encIn encBalancedSepChoice)
  have hB := computableInPolyTime_bitsOrMask hnQ
    ((encWorkItem_boundary_polyTime hit).comp (fst _ _)) hsepQ
  have hW₁ := computableInPolyTime_bitsOrMask hnQ (encBalancedSepChoice_left_polyTime hch) hsepQ
  have hW₂ := computableInPolyTime_bitsOrMask hnQ (encBalancedSepChoice_right_polyTime hch) hsepQ
  have hCs := bool_and' (bitsGetDWithInput ((encWorkItem_comp_polyTime hit).comp ((fst _ _).comp
    (fst _ _))) (snd _ _) false) (computableInPolyTime_boolNot (bitsGetDWithInput
      (hsepQ.comp (fst _ _)) (snd _ _) false))
  have hsd := bitsGetDWithInput (hsideQ.comp (fst encQ encUnary)) (snd _ _) false
  have hC₁ := mapToBitsWithInput
    (f := fun q x => q.1.2.1.comp.getD x false && !(q.2.result.sep.getD x false) &&
      q.2.result.side.getD x false) (range.comp hnQ) (bool_and' hCs hsd)
  have hC₂ := mapToBitsWithInput
    (f := fun q x => q.1.2.1.comp.getD x false && !(q.2.result.sep.getD x false) &&
      !(q.2.result.side.getD x false)) (range.comp hnQ)
    (bool_and' hCs (computableInPolyTime_boolNot hsd))
  have hwl₁ := computableInPolyTime_pushWorkItem hndsQ hC₂ hW₂ (hrst.comp (fst _ _))
  refine ((computableInPolyTime_findBalancedSep.comp (encBalancedSepInput_mk_polyTime ha hit
      (computableInPolyTime_indicesOfBits_unary hn (encWorkItem_boundary_polyTime hit))))
    |>.optionElimWithInput (body := fun p ch => approxBranch2Some p.1.1 p.1.2 p.2.1 p.2.2 ch)
      (encApproxState_mk_polyTime hnds (encApproxState_worklist_polyTime hst) (const false))
      (encApproxState_mk_polyTime (computableInPolyTime_appendBagNode hnQ hndsQ
        ((encWorkItem_parentIdx_polyTime hit).comp (fst _ _)) hB)
        (computableInPolyTime_pushWorkItem hndsQ hC₁ hW₁ hwl₁) (const true)))
    |>.of_enc_eq fun p => congrArg _ (by
      dsimp only [approxBranch2, Function.comp_apply]
      cases findBalancedSep p.1.1.n p.1.1.adj p.2.1.comp p.2.1.boundary
          (indicesOfBits p.1.1.n p.2.1.boundary) p.1.1.k p.1.1.maskLimit <;> rfl)

/-- One worklist step `approxStep` is computable in polynomial time in unary `n`, `k`,
`maskLimit`. -/
theorem computableInPolyTime_approxStep :
    ComputableInPolyTime
      (fun p : ApproxInput × ApproxState => approxStep p.1.n p.1.adj p.1.k p.1.maskLimit p.2)
      (encProd encApproxInput encApproxState) encApproxState := by
  let encIn := encProd encApproxInput encApproxState
  have hwl := encApproxState_worklist_polyTime (snd encApproxInput encApproxState)
  have ha := (fst encApproxInput encApproxState).comp (fst encIn encWorkItem)
  have hpair := (fst encIn encWorkItem).prod
    ((snd encIn encWorkItem).prod (((listTail encWorkItem).comp hwl).comp (fst _ _)))
  have hlt := unary_lt' ((length_list encUnary).comp (computableInPolyTime_indicesOfBits_unary
    (encApproxInput_n_polyTime ha) (encWorkItem_boundary_polyTime (snd encIn encWorkItem))))
    (unary_add' (unary_mul' (const 3) (encApproxInput_k_polyTime ha)) (const 4))
  have hcons := ite_decide hlt (computableInPolyTime_approxBranch1.comp hpair)
    (computableInPolyTime_approxBranch2.comp hpair)
  refine (ite' (computableInPolyTime_boolNot (encApproxState_ok_polyTime (snd _ _))) (snd _ _)
    ((listHead?WithInput hwl).optionElimWithInput (body := fun p item =>
      if (indicesOfBits p.1.n item.boundary).length < 3 * p.1.k + 4 then
        approxBranch1 p.1 p.2 item p.2.worklist.tail
      else approxBranch2 p.1 p.2 item p.2.worklist.tail) (snd _ _) hcons)).of_enc_eq fun p =>
    congrArg _ ?_
  dsimp only [Function.comp_apply, approxStep, approxBranch1, approxBranch1Some,
    approxBranch2, approxBranch2Some]
  split_ifs
  · rfl
  · cases p.2.worklist with
    | nil => rfl
    | cons item rest =>
      dsimp only [List.head?_cons, Option.elim_some, List.tail_cons]
      split_ifs <;> rfl

private theorem length_encApproxState_of_bound {n t : ℕ} {st : ApproxState}
    (hb : ApproxStructuralBound n t st) :
    (encApproxState st).length ≤
      2 * ((t + 1) * (2 * (2 * (t + 1) + n * (2 * n + 1) + 1) + 1)) +
      2 * ((t + 1) * (2 * (2 * (t + 1) + 2 * n + n + 2) + 1)) + 3 := by
  have hnodes : (encList encTreeBagNode st.nodes).length ≤
      (t + 1) * (2 * (2 * (t + 1) + n * (2 * n + 1) + 1) + 1) :=
    length_encList_le_mul encTreeBagNode hb.nodes_len fun nd hnd =>
      length_encTreeBagNode_le nd ((hb.nodes_ok nd hnd).1.trans (Nat.le_succ _))
        (hb.nodes_ok nd hnd).2.1 fun v hv => Nat.le_of_lt ((hb.nodes_ok nd hnd).2.2 v hv)
  have hwl : (encList encWorkItem st.worklist).length ≤
      (t + 1) * (2 * (2 * (t + 1) + 2 * n + n + 2) + 1) :=
    length_encList_le_mul encWorkItem hb.wl_len fun it hit => by
      obtain ⟨hp, hc, hw⟩ := hb.wl_ok it hit
      have h1 : (encUnary it.parentIdx).length ≤ t + 1 := by
        simpa only [encUnary_apply, List.length_replicate] using hp
      have h2 : (encBits it.comp).length = n := by simpa only [encBits_apply] using hc
      have h3 : (encBits it.boundary).length = n := by simpa only [encBits_apply] using hw
      enc_len [encWorkItem_apply]
  have hok : (encBool st.ok).length = 1 := by simp [encBool]
  enc_len [encApproxState_apply]

/-- **Polynomial-time budgeted treewidth 4-approximation:** `twApproxWithBudget` is computable in
polynomial time when `n`, `k`, and `maskLimit` are given in unary. -/
theorem computableInPolyTime_twApproxWithBudget :
    ComputableInPolyTime
      (fun a : ApproxInput => twApproxWithBudget a.n a.adj a.k a.maskLimit)
      encApproxInput (encSilentOption encRootedTreeList) := by
  have hn := encApproxInput_n_polyTime (id' (encIn := encApproxInput))
  have hn_le : ∀ a : ApproxInput, a.n ≤ (encApproxInput a).length := fun a => by
    simpa only [encUnary_apply, List.length_replicate] using encApproxInput_n_length_le a
  have hinit : ComputableInPolyTime (fun a : ApproxInput => approxInit a.n)
      encApproxInput encApproxState := by
    unfold approxInit
    exact ite' (unary_beq hn (const 0))
      (const ({ nodes := [{ parent := 0, bag := [] }], worklist := [], ok := true } : ApproxState))
      (encApproxState_mk_polyTime (const [])
        (cons' (encWorkItem_mk_polyTime (const 0) ((bitsReplicate true).comp hn)
          ((bitsReplicate false).comp hn)) (const [])) (const true))
  have hfold : ComputableInPolyTime
      (fun a : ApproxInput => (List.range (2 * a.n)).foldl
        (fun st _ => approxStep a.n a.adj a.k a.maskLimit st) (approxInit a.n))
      encApproxInput encApproxState :=
    (foldlWith_spec (encIn := encApproxInput) (encP := encApproxInput)
      (encA := encUnary) (encB := encApproxState) (encL := encUnaryList)
      (par := id) (list := fun a => List.range (2 * a.n)) (init := fun a => approxInit a.n)
      (step := fun a st _ => approxStep a.n a.adj a.k a.maskLimit st)
      id' (range.comp (unary_mul' (const 2) hn)) hinit
      (computableInPolyTime_approxStep.comp (fst _ _))
      (fun a pre st => ApproxStructuralBound a.n pre.length st)
      (fun a => approxStructuralBound_init a.n)
      (fun a pre st _ _ h => by
        simpa only [id_eq, List.length_append, List.length_singleton] using
          approxStructuralBound_step a.n a.adj a.k a.maskLimit pre.length h)
      (size := fun a =>
        2 * ((2 * a.n + 1) * (2 * (2 * (2 * a.n + 1) + a.n * (2 * a.n + 1) + 1) + 1)) +
        2 * ((2 * a.n + 1) * (2 * (2 * (2 * a.n + 1) + 2 * a.n + a.n + 2) + 1)) + 3)
      (by growth_poly [hn_le])
      (fun a pre st hpre h => by
        have hplen : pre.length ≤ 2 * a.n := by simpa using hpre.length_le
        refine (length_encApproxState_of_bound h).trans ?_
        gcongr)).1
  unfold twApproxWithBudget
  exact ite' (bool_and' (encApproxState_ok_polyTime hfold)
      ((listIsEmpty' encWorkItem).comp (encApproxState_worklist_polyTime hfold)))
    (computableInPolyTime_optionSome encRootedTreeList
      (encRootedTreeList_mk_polyTime (encApproxState_nodes_polyTime hfold))) (const none)

/-! ### Section 5: Native Multi-Tape TM FPT certification via `iterateWhile` -/

/-- State of the outer `iterateWhile` search loop over `k = 0, 1, ...` with unary bipartition
budget `maskLimit = 16 * 8 ^ k`. -/
private structure SearchState where
  n : ℕ
  adj : List Bool
  k : ℕ
  maskLimit : ℕ
  result : Option RootedTreeList

private enc_structure encSearchState : SearchState where
  n : encUnary,
  adj : encBits,
  k : encUnary,
  maskLimit : encUnary,
  result : (encSilentOption encRootedTreeList)

private def searchInit (G : Graph) : Option SearchState :=
  some { n := G.distinctVertices.length, adj := G.adjBits, k := 0, maskLimit := 16, result := none }

private def searchStepSome (st : SearchState) : Option SearchState :=
  match st.result with
  | some _ => none
  | none =>
    match twApproxWithBudget st.n st.adj st.k st.maskLimit with
    | some R => some { st with result := some R }
    | none => some { st with k := st.k + 1, maskLimit := 8 * st.maskLimit, result := none }

private def searchStep : Option SearchState → Option SearchState
  | none => none
  | some st => searchStepSome st

private def searchFin : Option SearchState → RootedTreeList
  | some st => st.result.getD { nodes := [{ parent := 0, bag := [] }] }
  | none => { nodes := [{ parent := 0, bag := [] }] }

private theorem computableInPolyTime_searchInit :
    ComputableInPolyTime searchInit encGraph (encSilentOption encSearchState) :=
  computableInPolyTime_optionSome encSearchState (encSearchState_mk_polyTime
    ((length_list encNat).comp Graph.computableInPolyTime_distinctVertices)
    Graph.computableInPolyTime_adjBits (const 0) (const 16) (const none))

private theorem computableInPolyTime_searchStep :
    ComputableInPolyTime searchStep
      (encSilentOption encSearchState) (encSilentOption encSearchState) := by
  have hn := encSearchState_n_polyTime (id' (encIn := encSearchState))
  have hadj := encSearchState_adj_polyTime (id' (encIn := encSearchState))
  have hk := encSearchState_k_polyTime (id' (encIn := encSearchState))
  have hml := encSearchState_maskLimit_polyTime (id' (encIn := encSearchState))
  have hnores := (computableInPolyTime_twApproxWithBudget.comp
    (encApproxInput_mk_polyTime hn hadj hk hml)).optionElimWithInput
      (body := fun st R => some { st with result := some R })
      (computableInPolyTime_optionSome encSearchState (encSearchState_mk_polyTime hn hadj
        (unary_add' hk (const 1)) (unary_mul' (const 8) hml) (const none)))
      (computableInPolyTime_optionSome encSearchState (encSearchState_mk_polyTime
        (hn.comp (fst _ _)) (hadj.comp (fst _ _)) (hk.comp (fst _ _)) (hml.comp (fst _ _))
        (computableInPolyTime_optionSome encRootedTreeList (snd _ _))))
  have hbody : ComputableInPolyTime searchStepSome encSearchState
      (encSilentOption encSearchState) :=
    ((encSearchState_result_polyTime id').optionElimWithInput
      (body := fun _ _ => none) hnores (const none)).of_enc_eq fun st => congrArg _ (by
        cases st with
        | mk n adj k ml res =>
          dsimp only [searchStepSome, Function.comp_apply]
          cases res with
          | some _ => rfl
          | none => cases twApproxWithBudget n adj k ml <;> rfl)
  refine ((id' (encIn := encSilentOption encSearchState)).optionElimWithInput
    (body := fun _ st => searchStepSome st) (const none) (hbody.comp (snd _ _))).of_enc_eq
      fun o => congrArg _ (by cases o <;> rfl)

private theorem computableInPolyTime_searchFin :
    ComputableInPolyTime searchFin (encSilentOption encSearchState) encRootedTreeList := by
  let dflt : RootedTreeList := { nodes := [{ parent := 0, bag := [] }] }
  refine ((id' (encIn := encSilentOption encSearchState)).optionElimWithInput
    (body := fun _ st => st.result.getD dflt) (const dflt)
    (optionGetDWithInput (encSearchState_result_polyTime (snd _ _)) (const dflt))).of_enc_eq
      fun o => congrArg _ ?_
  cases o <;> rfl

private theorem search_trajectory (G : Graph) :
    ∃ r ≤ G.induced.treewidth,
      (∀ t ≤ r, searchStep^[t] (searchInit G) =
        some { n := G.distinctVertices.length, adj := G.adjBits,
               k := t, maskLimit := 16 * 8 ^ t, result := none }) ∧
      searchStep^[r + 1] (searchInit G) =
        some { n := G.distinctVertices.length, adj := G.adjBits,
               k := r, maskLimit := 16 * 8 ^ r, result := some (findApproxTreeDecomp G) } ∧
      searchStep^[r + 2] (searchInit G) = none := by
  obtain ⟨r, hr, hnone, hsome⟩ := findApproxTreeDecomp_first_hit G
  have hpre : ∀ t ≤ r, searchStep^[t] (searchInit G) =
      some { n := G.distinctVertices.length, adj := G.adjBits,
             k := t, maskLimit := 16 * 8 ^ t, result := none } := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le ht)]
      simp only [searchStep, searchStepSome, hnone t ht]
      congr 2
      rw [pow_succ]
      ring
  refine ⟨r, hr, hpre, ?_, ?_⟩
  · rw [Function.iterate_succ_apply', hpre r le_rfl]
    simp only [searchStep, searchStepSome, hsome]
  · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hpre r le_rfl]
    simp only [searchStep, searchStepSome, hsome]

private theorem length_encRootedTreeList_findApprox (G : Graph) :
    let n := G.distinctVertices.length
    (encRootedTreeList (findApproxTreeDecomp G)).length ≤
      (2 * n + 1) * (2 * (2 * (2 * n + 1) + n * (2 * n + 1) + 1) + 1) := by
  intro n
  obtain ⟨r, -, -, hsome⟩ := findApproxTreeDecomp_first_hit G
  unfold twApproxWithBudget at hsome
  dsimp only at hsome
  split_ifs at hsome with hok
  have hR := Option.some.inj hsome
  rw [← hR]
  have hbound : ∀ t, ApproxStructuralBound n t
      ((List.range t).foldl (fun st _ => approxStep n G.adjBits r (16 * 8 ^ r) st)
        (approxInit n)) := by
    intro t
    induction t with
    | zero => exact approxStructuralBound_init n
    | succ t ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact approxStructuralBound_step n G.adjBits r (16 * 8 ^ r) t ih
  have hb := hbound (2 * n)
  exact length_encRootedTreeList_le _ hb.nodes_len fun nd hnd =>
    ⟨(hb.nodes_ok nd hnd).1.trans (Nat.le_succ _), (hb.nodes_ok nd hnd).2.1,
      fun v hv => Nat.le_of_lt ((hb.nodes_ok nd hnd).2.2 v hv)⟩

private theorem length_encSearchState_le (G : Graph) {k m : ℕ} {res : Option RootedTreeList}
    (hk : k ≤ G.induced.treewidth) (hm : m ≤ 16 * 8 ^ G.induced.treewidth)
    (hres : ∀ R, res = some R → R = findApproxTreeDecomp G) :
    let N := (encGraph G).length + 1
    (encSilentOption encSearchState
      (some { n := G.distinctVertices.length, adj := G.adjBits,
              k := k, maskLimit := m, result := res })).length ≤
      (2 * G.induced.treewidth + 32 * 8 ^ G.induced.treewidth + 50) * N ^ 4 := by
  intro N
  have hn : G.distinctVertices.length ≤ (encGraph G).length := G.length_distinctVertices_le
  have hadj : (encBits G.adjBits).length = G.distinctVertices.length * G.distinctVertices.length :=
    by simp only [encBits_apply, Graph.length_adjBits]
  have h1 : (encUnary G.distinctVertices.length).length ≤ N := by
    simpa only [encUnary_apply, List.length_replicate] using Nat.le_succ_of_le hn
  have h2 : (encBits G.adjBits).length ≤ N * N := hadj ▸ Nat.mul_le_mul (by omega) (by omega)
  have h3 : (encUnary k).length ≤ G.induced.treewidth := by
    simpa only [encUnary_apply, List.length_replicate] using hk
  have h4 : (encUnary m).length ≤ 16 * 8 ^ G.induced.treewidth := by
    simpa only [encUnary_apply, List.length_replicate] using hm
  have hN1 : 1 ≤ N := Nat.succ_pos _
  have hN4 : 1 ≤ N ^ 4 := Nat.one_le_pow 4 N hN1
  have h5 : (encSilentOption encRootedTreeList res).length ≤ 9 * N ^ 4 :=
    (length_encOption_le encRootedTreeList (b := 8 * N ^ 4) fun R hR => by
      have hReq := hres R hR
      subst hReq
      have hRlen := length_encRootedTreeList_findApprox G
      dsimp only at hRlen
      set n := G.distinctVertices.length
      have h3 : (n + 1) ^ 3 ≤ N ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have h34 : N ^ 3 ≤ N ^ 4 := Nat.pow_le_pow_right hN1 (by omega)
      nlinarith [sq_nonneg n]).trans (by omega)
  have hstep : (encSilentOption encSearchState
      (some { n := G.distinctVertices.length, adj := G.adjBits,
              k := k, maskLimit := m, result := res })).length ≤
      2 * (encUnary G.distinctVertices.length).length + 2 * (encBits G.adjBits).length +
      2 * (encUnary k).length + 2 * (encUnary m).length +
      (encSilentOption encRootedTreeList res).length + 5 := by
    enc_len [encSearchState_apply]
  have hN2 : N ≤ N ^ 4 := Nat.le_self_pow (by omega) N
  have hN3 : N * N ≤ N ^ 4 := (sq N).symm ▸ Nat.pow_le_pow_right hN1 (by omega)
  nlinarith

end PolyTimeSubroutines

end TreewidthApprox

open TreewidthApprox in
/-- **Native multi-tape Turing machine FPT certification of treewidth 4-approximation:**
`findApproxTreeDecomp` is computable in time `F (G.induced.treewidth) * (|encGraph G| + 1) ^ c`
on a deterministic multi-tape Turing machine, taking only `encGraph G` as input. -/
theorem computableInFPTTime_findApproxTreeDecomp :
    ComputableInFPTTime findApproxTreeDecomp encGraph encRootedTreeList
      (fun G => G.induced.treewidth) := by
  choose r₀ hr₀ hpre hhit hstop using search_trajectory
  let r : Graph → ℕ := fun G => r₀ G + 1
  let F₀ : ℕ → ℕ := fun tw => 2 * tw + 32 * 8 ^ tw + 50
  let l : Graph → ℕ := fun G => F₀ G.induced.treewidth * ((encGraph G).length + 1) ^ 4
  have hl : ∀ G, ∀ t ≤ r G,
      (encSilentOption encSearchState (searchStep^[t] (searchInit G))).length ≤ l G := fun G t ht =>
    (Nat.lt_or_eq_of_le ht).elim
      (fun hlt => (hpre G t (Nat.le_of_lt_succ hlt)).symm ▸ length_encSearchState_le G
        ((Nat.le_of_lt_succ hlt).trans (hr₀ G))
        (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by omega)
          ((Nat.le_of_lt_succ hlt).trans (hr₀ G)))) fun _ h => absurd h (by simp))
      fun heq => heq ▸ (hhit G).symm ▸ length_encSearchState_le G (hr₀ G)
        (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by omega) (hr₀ G)))
        fun _ h => (Option.some.inj h).symm
  have hne : ∀ G, ∀ t < r G,
      encSilentOption encSearchState (searchStep^[t + 1] (searchInit G)) ≠ [] := fun G t ht =>
    (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht)).elim
      (fun hlt => (hpre G (t + 1) hlt).symm ▸ by simp [encSilentOption])
      fun heq => heq ▸ (hhit G).symm ▸ by simp [encSilentOption]
  have hnil : ∀ G, encSilentOption encSearchState (searchStep^[r G + 1] (searchInit G)) = [] :=
    fun G => congrArg (encSilentOption encSearchState) (hstop G)
  obtain ⟨c, d, hcomp⟩ := exists_computableInTimeAndSpace_iterateWhile
    computableInPolyTime_searchInit computableInPolyTime_searchStep
    computableInPolyTime_searchFin hl hne hnil
  have hfun : (fun G => searchFin (searchStep^[r G] (searchInit G))) = findApproxTreeDecomp :=
    funext fun G => congrArg searchFin (hhit G)
  rw [hfun] at hcomp
  refine (hcomp.mono (fun G => ?_) fun _ => le_rfl).computableInFPTTime
    (F := fun tw => c * (tw + 2) * (F₀ tw + 1) ^ d) (c := 4 * d)
  set N := (encGraph G).length + 1
  have hNle : N ≤ N ^ 4 := Nat.le_self_pow (by omega) N
  have hbase : l G + (encGraph G).length + 1 ≤ (F₀ G.induced.treewidth + 1) * N ^ 4 := by
    change F₀ G.induced.treewidth * N ^ 4 + N ≤ (F₀ G.induced.treewidth + 1) * N ^ 4
    nlinarith
  have hpow : (l G + (encGraph G).length + 1) ^ d ≤
      (F₀ G.induced.treewidth + 1) ^ d * N ^ (4 * d) :=
    (Nat.pow_le_pow_left hbase d).trans_eq (by rw [mul_pow, ← pow_mul])
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left c (Nat.add_le_add_right (hr₀ G) 2)) hpow).trans_eq
    (by ring)

end Cslib.Complexity
