/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Order.Partition.Finpartition

import CslibFrontier.Algorithms.Lean.Matroid.Union
import CslibFrontier.Foundations.Combinatorics.Matroid.Graphic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nash-Williams Spanning-Tree Packing and Exact Graph Arboricity Theorems

Finite simple-graph min–max duality theorems derived from Edmonds–Fulkerson matroid base packing
and matroid partitioning on `SimpleGraph.cycleMatroid` ([NashWilliams1961]; [Tutte1961];
[Edmonds1965Lehman]; [NashWilliams1964]).

## Main definitions

* `Cslib.Combinatorics.MatroidDuality.partitionCrossEdges`: cross-partition edges of `G`.
* `Cslib.Combinatorics.MatroidDuality.inducedEdgeFinset`: edges of `G` with both endpoints in `S`.
* `Cslib.Combinatorics.MatroidDuality.graphArboricity`: computable exact arboricity of `G`.

## Main results

* `Cslib.Combinatorics.MatroidDuality.nash_williams_spanning_tree_packing_iff`,
  `Cslib.Combinatorics.MatroidDuality.tutte_nash_williams_of_two_mul_edgeCut_le`,
  `Cslib.Combinatorics.MatroidDuality.spanning_tree_packing_completeGraph_iff`:
  simple-graph Nash-Williams–Tutte tree-packing `iff`, `2k`-edge-connected corollary, and `K_n`
  threshold `k ≤ n / 2`.
* `Cslib.Combinatorics.MatroidDuality.nash_williams_arboricity_iff`,
  `Cslib.Combinatorics.MatroidDuality.graphArboricity_le_iff`,
  `Cslib.Combinatorics.MatroidDuality.graphArboricity_completeGraph`,
  `Cslib.Combinatorics.MatroidDuality.graphArboricity_completeBipartiteGraph`,
  `Cslib.Combinatorics.MatroidDuality.graphArboricity_le_three_of_planar_density`:
  Nash-Williams exact arboricity `iff` and closed-form evaluations for `K_n`, `K_{m,n}`, and
  planar-density graphs.

## References

* [J. Edmonds, *Lehman's Switching Game and a Theorem of Tutte and
  Nash-Williams*][Edmonds1965Lehman] (*J. Res. Nat. Bur. Standards Sect. B* 69B(1–2), 1965,
  pp. 73–77)
* [C. St. J. A. Nash-Williams, *Edge-Disjoint Spanning Trees of Finite Graphs*][NashWilliams1961]
  (*J. London Math. Soc.* s1-36(1), 1961, pp. 445–450)
* [C. St. J. A. Nash-Williams, *Decomposition of Finite Graphs into Forests*][NashWilliams1964]
  (*J. London Math. Soc.* s1-39(1), 1964, p. 12)
* [W. T. Tutte, *On the Problem of Decomposing a Graph into n Connected Factors*][Tutte1961]
  (*J. London Math. Soc.* s1-36(1), 1961, pp. 221–230)
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Combinatorics.MatroidDuality

open scoped BigOperators
open Cslib.Algorithms.Lean.Matroid (exists_disjoint_isBase_iff exists_partition_indep_const_iff)

universe u

/-! ### Shared finite-graph partition and cycle-matroid helpers -/

section GraphHelpers

variable {V : Type u} [Fintype V] [DecidableEq V]

private instance instDecidableRelReachableSetoid (H : SimpleGraph V) [DecidableRel H.Adj] :
    DecidableRel H.reachableSetoid.r :=
  inferInstanceAs (DecidableRel H.Reachable)

private instance instDecidableEqConnectedComponent (H : SimpleGraph V) [DecidableRel H.Adj] :
    DecidableEq H.ConnectedComponent :=
  @Quotient.decidableEq V H.reachableSetoid (instDecidableRelReachableSetoid H)

private theorem card_connectedComponent_le_card (H : SimpleGraph V) [DecidableRel H.Adj] :
    Fintype.card H.ConnectedComponent ≤ Fintype.card V :=
  Fintype.card_le_of_surjective H.connectedComponentMk Quot.exists_rep

private theorem card_parts_ofSetoid_reachable (H : SimpleGraph V) [DecidableRel H.Adj] :
    (Finpartition.ofSetoid H.reachableSetoid).parts.card = Fintype.card H.ConnectedComponent := by
  let P := Finpartition.ofSetoid H.reachableSetoid
  have hpart_eq (u w : V) : P.part u = P.part w ↔ H.Reachable u w :=
    (P.mem_part_iff_part_eq_part (Finset.mem_univ u) (Finset.mem_univ w)).symm.trans
      ((Finpartition.mem_part_ofSetoid_iff_rel (s := H.reachableSetoid)).trans
        ⟨SimpleGraph.Reachable.symm, SimpleGraph.Reachable.symm⟩)
  refine (Finset.card_bij
    (fun c _ =>
      SimpleGraph.ConnectedComponent.lift P.part (fun u w p _ => (hpart_eq u w).mpr ⟨p⟩) c)
    (fun c _ => SimpleGraph.ConnectedComponent.ind (fun v => P.part_mem.mpr (Finset.mem_univ v)) c)
    (fun c₁ _ c₂ _ heq => by
      revert heq
      exact SimpleGraph.ConnectedComponent.ind₂
        (fun u w h => SimpleGraph.ConnectedComponent.sound ((hpart_eq u w).mp h)) c₁ c₂)
    (fun C hC =>
      let ⟨v, hvC⟩ := P.nonempty_of_mem_parts hC
      ⟨H.connectedComponentMk v, Finset.mem_univ _, P.part_eq_of_mem hC hvC⟩)).symm

private theorem cycleMatroid_eRk_finset (G : SimpleGraph V) {F : Finset (Sym2 V)}
    (hF : (F : Set (Sym2 V)) ⊆ G.edgeSet) :
    G.cycleMatroid.eRk (F : Set (Sym2 V)) =
      ((Fintype.card V -
        Fintype.card (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).ConnectedComponent : ℕ) :
          ℕ∞) := by
  rw [G.cycleMatroid_eRk, inf_of_le_left (SimpleGraph.fromEdgeSet_le_of_subset hF),
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

private theorem exists_part_ofSetoid_of_adj (H : SimpleGraph V) [DecidableRel H.Adj] {u w : V}
    (hadj : H.Adj u w) :
    ∃ C ∈ (Finpartition.ofSetoid H.reachableSetoid).parts,
      u ∈ C ∧ w ∈ C ∧ ∀ v ∈ s(u, w), v ∈ C := by
  let P := Finpartition.ofSetoid H.reachableSetoid
  have hu : u ∈ P.part u := P.mem_part (Finset.mem_univ u)
  have hw : w ∈ P.part u :=
    (Finpartition.mem_part_ofSetoid_iff_rel (s := H.reachableSetoid)).mpr hadj.reachable
  refine ⟨P.part u, P.part_mem.mpr (Finset.mem_univ u), hu, hw, fun v hv => ?_⟩
  rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption

private theorem sum_card_parts_sub_one (P : Finpartition (Finset.univ : Finset V)) :
    ∑ C ∈ P.parts, (C.card - 1) = Fintype.card V - P.parts.card := by
  have hV : ∑ C ∈ P.parts, C.card = Fintype.card V := by
    simpa only [Finset.card_univ] using P.sum_card_parts
  rw [Finset.sum_tsub_distrib P.parts fun C hC => Finset.card_pos.mpr (P.nonempty_of_mem_parts hC),
    hV, Finset.sum_const, smul_eq_mul, mul_one]

end GraphHelpers

/-! ### Spanning-tree packing and `2k`-edge-connectivity -/

/-- Edges of `G.edgeFinset` crossing between distinct blocks of a vertex partition
`P : Finpartition (Finset.univ : Finset V)` (not contained in any single block `C ∈ P.parts`). -/
@[expose] def partitionCrossEdges {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finpartition (Finset.univ : Finset V)) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => ¬ ∃ C ∈ P.parts, ∀ v ∈ e, v ∈ C

private theorem mem_partitionCrossEdges {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Finpartition (Finset.univ : Finset V)} {e : Sym2 V} :
    e ∈ partitionCrossEdges G P ↔ e ∈ G.edgeFinset ∧ ¬ ∃ C ∈ P.parts, ∀ v ∈ e, v ∈ C :=
  Finset.mem_filter

private theorem notMem_edgeSet_of_mem_partitionCrossEdges_ofSetoid {V : Type u} [Fintype V]
    [DecidableEq V] (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] {e : Sym2 V}
    (he : e ∈ partitionCrossEdges G (Finpartition.ofSetoid H.reachableSetoid)) :
    e ∉ H.edgeSet := by
  induction e using Sym2.ind with
  | _ u w =>
    intro heH
    obtain ⟨C, hCP, _, _, hall⟩ := exists_part_ofSetoid_of_adj H heH
    exact (mem_partitionCrossEdges.mp he).2 ⟨C, hCP, hall⟩

private theorem exists_disjoint_spanningTree_iff_isBase {V : Type u} [Finite V]
    {G : SimpleGraph V} (hGconn : G.Connected) (k : ℕ) :
    (∃ T : Fin k → SimpleGraph V,
        (∀ i : Fin k, T i ≤ G ∧ (T i).IsTree) ∧
        Pairwise fun i j => Disjoint (T i).edgeSet (T j).edgeSet) ↔
      ∃ B : Fin k → Set (Sym2 V),
        (∀ i : Fin k, G.cycleMatroid.IsBase (B i)) ∧
        Pairwise (Function.onFun Disjoint B) := by
  constructor
  · rintro ⟨T, hT, hDisjT⟩
    exact ⟨fun i => (T i).edgeSet, fun i => (SimpleGraph.cycleMatroid_isBase_iff hGconn).mpr
      ⟨SimpleGraph.edgeSet_mono (hT i).1,
        by simpa only [SimpleGraph.fromEdgeSet_edgeSet] using (hT i).2⟩, hDisjT⟩
  · rintro ⟨B, hBase, hDisjB⟩
    have hB i := (SimpleGraph.cycleMatroid_isBase_iff hGconn).mp (hBase i)
    refine ⟨fun i => SimpleGraph.fromEdgeSet (B i),
      fun i => ⟨SimpleGraph.fromEdgeSet_le_of_subset (hB i).1, (hB i).2⟩, fun i j hij => ?_⟩
    dsimp only
    rw [Cslib.ForMathlib.SimpleGraph.edgeSet_fromEdgeSet_of_subset (hB i).1,
      Cslib.ForMathlib.SimpleGraph.edgeSet_fromEdgeSet_of_subset (hB j).1]
    exact hDisjB hij

private theorem card_parts_le_card_connectedComponent_intra {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finpartition (Finset.univ : Finset V)) :
    P.parts.card ≤
      Fintype.card (SimpleGraph.fromEdgeSet
        ((G.edgeFinset.filter fun e => ∃ C ∈ P.parts, ∀ v ∈ e, v ∈ C : Finset (Sym2 V)) :
          Set (Sym2 V))).ConnectedComponent := by
  let H := SimpleGraph.fromEdgeSet
    ((G.edgeFinset.filter fun e => ∃ C ∈ P.parts, ∀ v ∈ e, v ∈ C : Finset (Sym2 V)) : Set (Sym2 V))
  have hreach_mem {C : Finset V} (hCP : C ∈ P.parts) {v w : V} (hvC : v ∈ C)
      (hvw : H.Reachable v w) : w ∈ C := by
    rcases hvw with ⟨p⟩
    induction p with
    | nil => exact hvC
    | @cons x z _ hadj _ ih =>
      obtain ⟨C', hC'P, hC'e⟩ :=
        (Finset.mem_filter.mp ((SimpleGraph.fromEdgeSet_adj _).mp hadj).1).2
      exact ih ((P.eq_of_mem_parts hC'P hCP (hC'e x (Sym2.mem_mk_left x z)) hvC) ▸
        hC'e z (Sym2.mem_mk_right x z))
  let toComp (C : {X // X ∈ P.parts}) : H.ConnectedComponent :=
    H.connectedComponentMk (P.nonempty_of_mem_parts C.property).choose
  have hto_inj : Function.Injective toComp := fun C₁ C₂ heq =>
    Subtype.ext (P.eq_of_mem_parts C₁.property C₂.property
      (hreach_mem C₁.property (P.nonempty_of_mem_parts C₁.property).choose_spec
        (SimpleGraph.ConnectedComponent.exact heq))
      (P.nonempty_of_mem_parts C₂.property).choose_spec)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective toComp hto_inj

private theorem mul_sub_one_split {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (k : ℕ) :
    k * (Fintype.card V - 1) =
      k * (Fintype.card V - Fintype.card H.ConnectedComponent) +
        k * (Fintype.card H.ConnectedComponent - 1) := by
  have hc_le_V := card_connectedComponent_le_card H
  have hc_pos : 1 ≤ Fintype.card H.ConnectedComponent := Fintype.card_pos
  rw [← Nat.mul_add]
  congr 1
  omega

private theorem connected_of_partitionCrossEdges_ge {V : Type u} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {k' : ℕ}
    (hpart : ∀ P : Finpartition (Finset.univ : Finset V),
      (k' + 1) * (P.parts.card - 1) ≤ (partitionCrossEdges G P).card) : G.Connected := by
  by_contra hGconn
  have hc_ne1 : Fintype.card G.ConnectedComponent ≠ 1 := fun h =>
    hGconn (SimpleGraph.card_connectedComponent_eq_one_iff.mp (Nat.card_eq_fintype_card.trans h))
  have hc_pos : 1 ≤ Fintype.card G.ConnectedComponent := Fintype.card_pos
  have hcross_emp : partitionCrossEdges G (Finpartition.ofSetoid G.reachableSetoid) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun _ he =>
      notMem_edgeSet_of_mem_partitionCrossEdges_ofSetoid G G he
        (SimpleGraph.mem_edgeFinset.mp (mem_partitionCrossEdges.mp he).1)
  have hle := hpart (Finpartition.ofSetoid G.reachableSetoid)
  rw [card_parts_ofSetoid_reachable G, hcross_emp, Finset.card_empty] at hle
  have hge1 : 1 ≤ (k' + 1) * (Fintype.card G.ConnectedComponent - 1) :=
    Nat.mul_pos (Nat.succ_pos k') (by omega)
  omega

/-- **Simple-graph case of the Nash-Williams–Tutte Edge-Disjoint Spanning-Tree Packing Theorem**
([NashWilliams1961]; [Tutte1961]; [Edmonds1965Lehman]); the source theorem allows multigraphs,
whose statement is open (#12271): a finite nonempty simple graph `G` contains `k` pairwise
edge-disjoint spanning trees if and only if every vertex partition
`P : Finpartition (Finset.univ : Finset V)` has at least `k * (P.parts.card - 1)` crossing edges
in `G`. -/
theorem nash_williams_spanning_tree_packing_iff {V : Type u} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (∃ T : Fin k → SimpleGraph V,
        (∀ i : Fin k, T i ≤ G ∧ (T i).IsTree) ∧
        Pairwise fun i j => Disjoint (T i).edgeSet (T j).edgeSet) ↔
      ∀ P : Finpartition (Finset.univ : Finset V),
        k * (P.parts.card - 1) ≤ (partitionCrossEdges G P).card := by
  cases k with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_le, implies_true, iff_true]
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ k' =>
    by_cases hGconn : G.Connected
    · have heRank : G.cycleMatroid.eRank = ((Fintype.card V - 1 : ℕ) : ℕ∞) := by
        rw [Matroid.eRank_def, G.cycleMatroid_ground, G.cycleMatroid_eRk,
          SimpleGraph.fromEdgeSet_edgeSet, inf_idem, Nat.card_eq_fintype_card,
          SimpleGraph.card_connectedComponent_eq_one_iff.mpr hGconn]
      rw [exists_disjoint_spanningTree_iff_isBase hGconn,
        exists_disjoint_isBase_iff G.cycleMatroid (Set.toFinite _), G.cycleMatroid_ground, heRank]
      constructor
      · intro hmat P
        let T := G.edgeFinset.filter fun e => ∃ C ∈ P.parts, ∀ v ∈ e, v ∈ C
        let H := SimpleGraph.fromEdgeSet (T : Set (Sym2 V))
        have hT_sub : (T : Set (Sym2 V)) ⊆ G.edgeSet := fun _ he =>
          SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he).1
        have hsdiff_eq : G.edgeSet \ (T : Set (Sym2 V)) =
            (partitionCrossEdges G P : Set (Sym2 V)) := by
          ext e
          simp only [Set.mem_sdiff, Finset.mem_coe, T, mem_partitionCrossEdges, Finset.mem_filter,
            SimpleGraph.mem_edgeFinset]
          exact ⟨fun ⟨hG, h⟩ => ⟨hG, fun hC => h ⟨hG, hC⟩⟩, fun ⟨hG, hC⟩ => ⟨hG, fun h => hC h.2⟩⟩
        have hm := hmat (T : Set (Sym2 V)) hT_sub
        rw [hsdiff_eq, Set.encard_coe_eq_coe_finsetCard, cycleMatroid_eRk_finset G hT_sub] at hm
        have hm_nat : (k' + 1) * (Fintype.card V - 1) ≤ (partitionCrossEdges G P).card +
            (k' + 1) * (Fintype.card V - Fintype.card H.ConnectedComponent) := by
          exact_mod_cast hm
        have hmul : (k' + 1) * (P.parts.card - 1) ≤
            (k' + 1) * (Fintype.card H.ConnectedComponent - 1) :=
          Nat.mul_le_mul_left (k' + 1)
            (Nat.sub_le_sub_right (card_parts_le_card_connectedComponent_intra G P) 1)
        have hlin := mul_sub_one_split H (k' + 1)
        omega
      · intro hpart T hTG
        let Tf : Finset (Sym2 V) := (Set.toFinite T).toFinset
        have hTf : (Tf : Set (Sym2 V)) = T := (Set.toFinite T).coe_toFinset
        let H := SimpleGraph.fromEdgeSet (Tf : Set (Sym2 V))
        have hcross_le : (partitionCrossEdges G (Finpartition.ofSetoid H.reachableSetoid)).card ≤
            (G.edgeFinset \ Tf).card :=
          Finset.card_le_card fun _ he => Finset.mem_sdiff.mpr
            ⟨(mem_partitionCrossEdges.mp he).1, fun heT =>
              notMem_edgeSet_of_mem_partitionCrossEdges_ofSetoid G H he
                (by rwa [Cslib.ForMathlib.SimpleGraph.edgeSet_fromEdgeSet_of_subset
                  (hTf.symm ▸ hTG)])⟩
        have hp_le := hpart (Finpartition.ofSetoid H.reachableSetoid)
        rw [card_parts_ofSetoid_reachable H] at hp_le
        have hlin := mul_sub_one_split H (k' + 1)
        rw [← hTf, ← G.coe_edgeFinset, ← Finset.coe_sdiff, Set.encard_coe_eq_coe_finsetCard,
          cycleMatroid_eRk_finset G (hTf.symm ▸ hTG)]
        exact_mod_cast (show (k' + 1) * (Fintype.card V - 1) ≤ (G.edgeFinset \ Tf).card +
            (k' + 1) * (Fintype.card V - Fintype.card H.ConnectedComponent) by omega)
    · exact ⟨fun ⟨T, hT, _⟩ => absurd ((hT 0).2.connected.mono (hT 0).1) hGconn,
        fun hpart => absurd (connected_of_partitionCrossEdges_ge hpart) hGconn⟩

/-- **Simple-graph case of the Tutte–Nash-Williams `2k`-Edge-Connected Theorem**
([NashWilliams1961]; [Tutte1961]; the multigraph statement is open in #12271): if every proper
nonempty vertex subset `S ⊂ V` has at least `2 * k` boundary edges
`{e ∈ G.edgeFinset | ∃ u ∈ S, ∃ w ∈ Sᶜ, e = s(u, w)}`, then `G` contains `k` pairwise
edge-disjoint spanning trees. -/
theorem tutte_nash_williams_of_two_mul_edgeCut_le {V : Type u} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (hcut : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      2 * k ≤ (G.edgeFinset.filter fun e => ∃ u ∈ S, ∃ w ∈ Sᶜ, e = s(u, w)).card) :
    ∃ T : Fin k → SimpleGraph V,
      (∀ i : Fin k, T i ≤ G ∧ (T i).IsTree) ∧
      Pairwise fun i j => Disjoint (T i).edgeSet (T j).edgeSet := by
  rw [nash_williams_spanning_tree_packing_iff]
  intro P
  by_cases hP_le1 : P.parts.card ≤ 1
  · rw [show P.parts.card - 1 = 0 by omega, Nat.mul_zero]
    exact Nat.zero_le _
  · let r (C : Finset V) (e : Sym2 V) : Prop := ∃ u ∈ C, ∃ w ∈ Cᶜ, e = s(u, w)
    have hdbl : P.parts.card • (2 * k) ≤ (partitionCrossEdges G P).card • 2 := by
      refine Finset.card_nsmul_le_card_nsmul (r := r) (fun C hCP => ?_) (fun e _ => ?_)
      · have hproper : C ≠ Finset.univ := fun hC_univ => by
          obtain ⟨C₁, hC₁, C₂, hC₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < P.parts.card)
          obtain ⟨C', hC'P, hC'ne⟩ : ∃ C' ∈ P.parts, C' ≠ C :=
            if h1 : C₁ = C then ⟨C₂, hC₂, fun h2 => hne12 (h1.trans h2.symm)⟩ else ⟨C₁, hC₁, h1⟩
          obtain ⟨x, hxC'⟩ := P.nonempty_of_mem_parts hC'P
          exact Finset.disjoint_left.mp (P.disjoint hC'P hCP hC'ne) hxC'
            (hC_univ ▸ Finset.mem_univ x)
        refine (hcut C (P.nonempty_of_mem_parts hCP) hproper).trans (Finset.card_le_card fun _ he =>
          ?_)
        rcases Finset.mem_filter.mp he with ⟨heG, u, huC, w, hwCc, rfl⟩
        refine Finset.mem_filter.mpr ⟨mem_partitionCrossEdges.mpr ⟨heG, ?_⟩,
          u, huC, w, hwCc, rfl⟩
        rintro ⟨C', hC'P, hall⟩
        exact (Finset.mem_compl.mp hwCc)
          ((P.eq_of_mem_parts hC'P hCP (hall u (Sym2.mem_mk_left u w)) huC) ▸
            hall w (Sym2.mem_mk_right u w))
      · induction e using Sym2.ind with
        | _ u w =>
          refine (Finset.card_le_card (t := {P.part u, P.part w}) fun C hC => ?_).trans
            Finset.card_le_two
          rcases Finset.mem_filter.mp hC with ⟨hCP, x, hxC, _, _, heq⟩
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Finset.mem_insert.mpr (.inl (P.part_eq_of_mem hCP hxC).symm)
          · exact Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr
              (P.part_eq_of_mem hCP hxC).symm))
    simp only [smul_eq_mul] at hdbl
    have hmul_le : 2 * (k * (P.parts.card - 1)) ≤ P.parts.card * (2 * k) :=
      (by ring : 2 * (k * (P.parts.card - 1)) = (P.parts.card - 1) * (2 * k)).trans_le
        (Nat.mul_le_mul_right _ (Nat.sub_le _ 1))
    omega

/-! ### Induced edges, `K_n` packing threshold, and Nash-Williams exact arboricity -/

/-- Edges of `G.edgeFinset` with both endpoints in `S : Finset V`. -/
@[expose] def inducedEdgeFinset {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset ∩ S.sym2

private theorem mem_inducedEdgeFinset {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {e : Sym2 V} :
    e ∈ inducedEdgeFinset G S ↔ e ∈ G.edgeFinset ∧ ∀ v ∈ e, v ∈ S := by
  rw [inducedEdgeFinset, Finset.mem_inter, Finset.mem_sym2_iff]

private theorem two_mul_card_inducedEdgeFinset_top {V : Type u} [Fintype V] [DecidableEq V]
    (S : Finset V) :
    2 * (inducedEdgeFinset (⊤ : SimpleGraph V) S).card = S.card * (S.card - 1) := by
  have hcard : (inducedEdgeFinset (⊤ : SimpleGraph V) S).card = S.card.choose 2 := by
    rw [inducedEdgeFinset, ← SimpleGraph.filter_edgeFinset_toFinset_subset,
      SimpleGraph.card_filter_edgeFinset_toFinset_subset]
    have htop := SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := (S : Set V))
    rw [← Set.toFinset_card (S : Set V), Finset.toFinset_coe] at htop
    rw [← htop]
    congr 1
    ext e
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.induce_top]
  rw [hcard, Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self S.card).two_dvd

private theorem two_mul_card_partitionCrossEdges_top {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    2 * (partitionCrossEdges (⊤ : SimpleGraph (Fin n)) P).card +
      (∑ C ∈ P.parts, C.card * (C.card - 1)) = n * (n - 1) := by
  let inside := inducedEdgeFinset (⊤ : SimpleGraph (Fin n))
  have h2top : 2 * (⊤ : SimpleGraph (Fin n)).edgeFinset.card = n * (n - 1) := by
    simpa only [inducedEdgeFinset, Finset.inter_eq_left.mpr fun _ _ =>
        Finset.mem_sym2_iff.mpr fun _ _ => Finset.mem_univ _,
      Finset.card_univ, Fintype.card_fin] using
      two_mul_card_inducedEdgeFinset_top (Finset.univ : Finset (Fin n))
  have hcross_eq : partitionCrossEdges (⊤ : SimpleGraph (Fin n)) P =
      (⊤ : SimpleGraph (Fin n)).edgeFinset \ P.parts.biUnion inside := by
    ext e
    simp only [inside, Finset.mem_sdiff, Finset.mem_biUnion, mem_partitionCrossEdges,
      mem_inducedEdgeFinset]
    exact ⟨fun ⟨hG, h⟩ => ⟨hG, fun ⟨C, hC, _, hall⟩ => h ⟨C, hC, hall⟩⟩,
      fun ⟨hG, h⟩ => ⟨hG, fun ⟨C, hC, hall⟩ => h ⟨C, hC, hG, hall⟩⟩⟩
  have hdisj_in : (P.parts : Set (Finset (Fin n))).PairwiseDisjoint inside :=
    fun _ h₁ _ h₂ hne => Finset.disjoint_left.mpr fun e => by
      induction e using Sym2.ind with
      | _ u w =>
        exact fun he₁ he₂ => Finset.disjoint_left.mp (P.disjoint h₁ h₂ hne)
          ((mem_inducedEdgeFinset.mp he₁).2 u (Sym2.mem_mk_left u w))
          ((mem_inducedEdgeFinset.mp he₂).2 u (Sym2.mem_mk_left u w))
  have hcard : (partitionCrossEdges (⊤ : SimpleGraph (Fin n)) P).card +
      ∑ C ∈ P.parts, (inside C).card = (⊤ : SimpleGraph (Fin n)).edgeFinset.card := by
    rw [hcross_eq, ← Finset.card_biUnion hdisj_in]
    exact Finset.card_sdiff_add_card_eq_card
      (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_left)
  have h2in : 2 * (∑ C ∈ P.parts, (inside C).card) = ∑ C ∈ P.parts, C.card * (C.card - 1) :=
    (Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun C _ =>
      two_mul_card_inducedEdgeFinset_top C)
  omega

private theorem sum_card_mul_pred_le {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    (∑ C ∈ P.parts, C.card * (C.card - 1)) ≤ (n - P.parts.card + 1) * (n - P.parts.card) := by
  have hsum_sub : ∑ C ∈ P.parts, (C.card - 1) = n - P.parts.card := by
    simpa only [Fintype.card_fin] using sum_card_parts_sub_one P
  have hsq : ∑ C ∈ P.parts, (C.card - 1) * (C.card - 1) ≤
      (n - P.parts.card) * (n - P.parts.card) := by
    rw [← hsum_sub, Finset.sum_mul]
    exact Finset.sum_le_sum fun C hC => Nat.mul_le_mul_left _
      (Finset.single_le_sum (f := fun D : Finset (Fin n) => D.card - 1)
        (fun _ _ => Nat.zero_le _) hC)
  have hsplit : ∑ C ∈ P.parts, C.card * (C.card - 1) =
      (∑ C ∈ P.parts, (C.card - 1) * (C.card - 1)) + ∑ C ∈ P.parts, (C.card - 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun C hC => ?_
    rw [← Nat.add_one_mul, Nat.sub_add_cancel (Finset.card_pos.mpr (P.nonempty_of_mem_parts hC))]
  rw [hsplit, hsum_sub, Nat.add_one_mul]
  omega

/-- Exact spanning-tree packing threshold of `K_n` (`2 ≤ n`): `K_n` has `k` pairwise edge-disjoint
spanning trees if and only if `k ≤ n / 2`. -/
theorem spanning_tree_packing_completeGraph_iff {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (∃ T : Fin k → SimpleGraph (Fin n),
        (∀ i : Fin k, (T i).IsTree) ∧
        Pairwise fun i j => Disjoint (T i).edgeSet (T j).edgeSet) ↔
      k ≤ n / 2 := by
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hnw := nash_williams_spanning_tree_packing_iff (⊤ : SimpleGraph (Fin n)) k
  simp only [le_top, true_and] at hnw
  rw [hnw]
  constructor
  · intro hpart
    have hbot := two_mul_card_partitionCrossEdges_top (n := n) ⊥
    have hsum0 : ∑ C ∈ (⊥ : Finpartition (Finset.univ : Finset (Fin n))).parts,
        C.card * (C.card - 1) = 0 :=
      Finset.sum_eq_zero fun C hC => by
        obtain ⟨_, _, rfl⟩ := Finpartition.mem_bot_iff.mp hC
        simp
    have hle := hpart ⊥
    rw [Finpartition.card_bot, Finset.card_univ, Fintype.card_fin] at hle
    have hmul : 2 * k * (n - 1) ≤ n * (n - 1) := by
      have := Nat.mul_le_mul_left 2 hle
      linarith
    have h2k : 2 * k ≤ n := Nat.le_of_mul_le_mul_right hmul (by omega)
    omega
  · intro hk P
    by_cases hP_le1 : P.parts.card ≤ 1
    · rw [show P.parts.card - 1 = 0 by omega, Nat.mul_zero]
      exact Nat.zero_le _
    · have hP_le_n : P.parts.card ≤ n := by
        simpa only [Finset.card_univ, Fintype.card_fin] using P.card_parts_le_card
      have hedge_split := two_mul_card_partitionCrossEdges_top P
      have hconv := sum_card_mul_pred_le P
      set p := P.parts.card
      have hid_nat : (n - p + 1) * (n - p) + (p - 1) * (2 * n - p) = n * (n - 1) := by
        zify [hP_le_n, show 1 ≤ p by omega, show p ≤ 2 * n by omega, show 1 ≤ n by omega]
        ring
      have hprod_ge : 2 * (k * (p - 1)) ≤ (p - 1) * (2 * n - p) :=
        (by ring : 2 * (k * (p - 1)) = (p - 1) * (2 * k)).trans_le
          (Nat.mul_le_mul_left (p - 1) (by omega))
      omega

private theorem exists_forest_partition_iff_cycleMatroid {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (∃ F : Fin k → SimpleGraph V,
        (∀ i : Fin k, F i ≤ G ∧ (F i).IsAcyclic) ∧
        (Pairwise fun i j => Disjoint (F i).edgeSet (F j).edgeSet) ∧
        (⋃ i : Fin k, (F i).edgeSet) = G.edgeSet) ↔
      ∃ I : Fin k → Finset (Sym2 V),
        (∀ i : Fin k, G.cycleMatroid.Indep (I i : Set (Sym2 V))) ∧
        Pairwise (Function.onFun Disjoint I) ∧
        Finset.univ.biUnion I = G.edgeFinset := by
  constructor
  · rintro ⟨F, hF, hDisjF, hUnionF⟩
    refine ⟨fun i => (Set.toFinite (F i).edgeSet).toFinset, fun i => ?_, fun i j hij => ?_, ?_⟩
    · rw [Set.Finite.coe_toFinset, G.cycleMatroid_indep_iff, SimpleGraph.fromEdgeSet_edgeSet]
      exact ⟨SimpleGraph.edgeSet_mono (hF i).1, (hF i).2⟩
    · rw [Function.onFun, ← Finset.disjoint_coe, Set.Finite.coe_toFinset, Set.Finite.coe_toFinset]
      exact hDisjF hij
    · ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Set.Finite.mem_toFinset,
        SimpleGraph.mem_edgeFinset, ← hUnionF, Set.mem_iUnion]
  · rintro ⟨I, hInd, hDisjI, hUnionI⟩
    have hI i := G.cycleMatroid_indep_iff.mp (hInd i)
    refine ⟨fun i => SimpleGraph.fromEdgeSet (I i : Set (Sym2 V)),
      fun i => ⟨SimpleGraph.fromEdgeSet_le_of_subset (hI i).1, (hI i).2⟩, fun i j hij => ?_, ?_⟩
    · dsimp only
      rw [Cslib.ForMathlib.SimpleGraph.edgeSet_fromEdgeSet_of_subset (hI i).1,
        Cslib.ForMathlib.SimpleGraph.edgeSet_fromEdgeSet_of_subset (hI j).1]
      exact Finset.disjoint_coe.mpr (hDisjI hij)
    · ext z
      simp only [Set.mem_iUnion,
        Cslib.ForMathlib.SimpleGraph.edgeSet_fromEdgeSet_of_subset (hI _).1,
        Finset.mem_coe, ← SimpleGraph.mem_edgeFinset, ← hUnionI, Finset.mem_biUnion,
        Finset.mem_univ, true_and]

private theorem card_connectedComponent_inducedEdgeFinset_ge {V : Type u} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (hSne : S.Nonempty) :
    (Fintype.card V - S.card) + 1 ≤
      Fintype.card (SimpleGraph.fromEdgeSet
        (inducedEdgeFinset G S : Set (Sym2 V))).ConnectedComponent := by
  let H := SimpleGraph.fromEdgeSet (inducedEdgeFinset G S : Set (Sym2 V))
  have houtside_iso : ∀ v ∈ Sᶜ, ∀ w : V, H.Reachable v w → w = v := by
    rintro v hvSc w ⟨p⟩
    cases p with
    | nil => rfl
    | @cons _ z _ hadj _ =>
      exact absurd
        ((mem_inducedEdgeFinset.mp ((SimpleGraph.fromEdgeSet_adj _).mp hadj).1).2
          v (Sym2.mem_mk_left v z))
        (Finset.mem_compl.mp hvSc)
  obtain ⟨s₀, hs₀S⟩ := hSne
  have hinj : Set.InjOn H.connectedComponentMk ((insert s₀ Sᶜ : Finset V) : Set V) := by
    intro x hx y hy heq
    have hr := SimpleGraph.ConnectedComponent.exact heq
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxSc
    · exact (Finset.mem_insert.mp (Finset.mem_coe.mp hy)).elim Eq.symm fun hySc =>
        houtside_iso y hySc x hr.symm
    · exact (houtside_iso x hxSc y hr).symm
  calc (Fintype.card V - S.card) + 1 = Sᶜ.card + 1 := by rw [Finset.card_compl]
    _ = (insert s₀ Sᶜ).card :=
        (Finset.card_insert_of_notMem fun h => (Finset.mem_compl.mp h) hs₀S).symm
    _ = ((insert s₀ Sᶜ).image H.connectedComponentMk).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card H.ConnectedComponent := Finset.card_le_univ _

/-- **Nash-Williams Exact Graph Arboricity Theorem** ([NashWilliams1964]): the edges of a finite
simple graph `G` can be partitioned into `k` acyclic subgraphs (forests) if and only if
`(inducedEdgeFinset G S).card ≤ k * (S.card - 1)` for every `S : Finset V` with `2 ≤ S.card`. -/
theorem nash_williams_arboricity_iff {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (∃ F : Fin k → SimpleGraph V,
        (∀ i : Fin k, F i ≤ G ∧ (F i).IsAcyclic) ∧
        (Pairwise fun i j => Disjoint (F i).edgeSet (F j).edgeSet) ∧
        (⋃ i : Fin k, (F i).edgeSet) = G.edgeSet) ↔
      ∀ S : Finset V, 2 ≤ S.card → (inducedEdgeFinset G S).card ≤ k * (S.card - 1) := by
  rw [exists_forest_partition_iff_cycleMatroid,
    exists_partition_indep_const_iff G.cycleMatroid k G.edgeFinset]
  constructor
  · intro hmat S hS2
    have hT_set : (inducedEdgeFinset G S : Set (Sym2 V)) ⊆ G.edgeSet :=
      G.coe_edgeFinset ▸ Finset.coe_subset.mpr Finset.inter_subset_left
    have hc_ge :=
      card_connectedComponent_inducedEdgeFinset_ge G (Finset.card_pos.mp (by omega : 0 < S.card))
    have hS_le_V : S.card ≤ Fintype.card V := Finset.card_le_univ S
    have hm := hmat (inducedEdgeFinset G S) Finset.inter_subset_left
    rw [cycleMatroid_eRk_finset G hT_set] at hm
    have hm_nat : (inducedEdgeFinset G S).card ≤ k * (Fintype.card V -
        Fintype.card (SimpleGraph.fromEdgeSet
          (inducedEdgeFinset G S : Set (Sym2 V))).ConnectedComponent) := by
      exact_mod_cast hm
    exact hm_nat.trans (Nat.mul_le_mul_left k (by omega))
  · intro hall T hTG
    let H := SimpleGraph.fromEdgeSet (T : Set (Sym2 V))
    let P := Finpartition.ofSetoid H.reachableSetoid
    let P₂ := P.parts.filter fun C => 2 ≤ C.card
    have hT_sub : T ⊆ P₂.biUnion (inducedEdgeFinset G) := by
      intro e
      induction e using Sym2.ind with
      | _ u w =>
        intro heT
        have heG : s(u, w) ∈ G.edgeFinset := hTG heT
        have hne : u ≠ w := (SimpleGraph.mem_edgeFinset.mp heG).ne
        obtain ⟨C, hCP, huC, hwC, hallC⟩ := exists_part_ofSetoid_of_adj H
          ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨heT, hne⟩)
        exact Finset.mem_biUnion.mpr
          ⟨C, Finset.mem_filter.mpr ⟨hCP, Finset.one_lt_card.mpr ⟨u, huC, w, hwC, hne⟩⟩,
            mem_inducedEdgeFinset.mpr ⟨heG, hallC⟩⟩
    have hrk_sum : Fintype.card V - Fintype.card H.ConnectedComponent = ∑ C ∈ P₂, (C.card - 1) := by
      rw [← card_parts_ofSetoid_reachable H, ← sum_card_parts_sub_one P]
      exact (Finset.sum_subset (Finset.filter_subset _ P.parts) fun C hCP hnot => by
        have : ¬ 2 ≤ C.card := fun h2 => hnot (Finset.mem_filter.mpr ⟨hCP, h2⟩)
        omega).symm
    rw [cycleMatroid_eRk_finset G fun _ he => SimpleGraph.mem_edgeFinset.mp (hTG he)]
    exact_mod_cast
      calc T.card ≤ ∑ C ∈ P₂, (inducedEdgeFinset G C).card :=
            (Finset.card_le_card hT_sub).trans Finset.card_biUnion_le
        _ ≤ ∑ C ∈ P₂, k * (C.card - 1) :=
            Finset.sum_le_sum fun C hC => hall C (Finset.mem_filter.mp hC).2
        _ = k * ∑ C ∈ P₂, (C.card - 1) := (Finset.mul_sum _ _ _).symm
        _ = k * (Fintype.card V - Fintype.card H.ConnectedComponent) := by rw [hrk_sum]

/-- Exact **arboricity** of a finite simple graph `G`: the minimum `k : ℕ` for which `G.edgeSet`
can be partitioned into `k` forests, given explicitly by Nash-Williams's computable ceiling
supremum `sup_{S ⊆ V, #S ≥ 2} ⌈#E(G[S]) / (#S - 1)⌉`. -/
@[expose] def graphArboricity {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ((Finset.univ : Finset (Finset V)).filter fun S => 2 ≤ S.card).sup fun S =>
    ((inducedEdgeFinset G S).card + S.card - 2) / (S.card - 1)

private theorem ceilDiv_le_iff {m d k : ℕ} (hd : 1 ≤ d) :
    (m + d - 1) / d ≤ k ↔ m ≤ k * d := by
  have := Nat.mul_comm k d
  rw [Nat.div_le_iff_le_mul_add_pred hd]
  omega

/-- `G` decomposes into `k` forests if and only if `graphArboricity G ≤ k`. -/
theorem graphArboricity_le_iff {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    graphArboricity G ≤ k ↔
      ∃ F : Fin k → SimpleGraph V,
        (∀ i : Fin k, F i ≤ G ∧ (F i).IsAcyclic) ∧
        (Pairwise fun i j => Disjoint (F i).edgeSet (F j).edgeSet) ∧
        (⋃ i : Fin k, (F i).edgeSet) = G.edgeSet := by
  rw [nash_williams_arboricity_iff, graphArboricity, Finset.sup_le_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine forall_congr' fun S => imp_congr_right fun hS2 => ?_
  rw [show (inducedEdgeFinset G S).card + S.card - 2 =
      (inducedEdgeFinset G S).card + (S.card - 1) - 1 by omega]
  exact ceilDiv_le_iff (by omega)

/-- Exact arboricity of complete graphs: `K_n` has arboricity `⌈n / 2⌉ = (n + 1) / 2` for
`2 ≤ n`. -/
theorem graphArboricity_completeGraph (n : ℕ) (hn : 2 ≤ n) :
    graphArboricity (⊤ : SimpleGraph (Fin n)) = (n + 1) / 2 := by
  refine le_antisymm ?_ ?_
  · rw [graphArboricity_le_iff, nash_williams_arboricity_iff]
    intro S hS2
    have hS_le : S.card ≤ n := by simpa only [Fintype.card_fin] using Finset.card_le_univ S
    have hmul : 2 * (inducedEdgeFinset (⊤ : SimpleGraph (Fin n)) S).card ≤
        2 * (((n + 1) / 2) * (S.card - 1)) :=
      (two_mul_card_inducedEdgeFinset_top S).trans_le
        ((Nat.mul_le_mul_right _ (by omega : S.card ≤ 2 * ((n + 1) / 2))).trans_eq (by ring))
    omega
  · have hle := ((nash_williams_arboricity_iff (⊤ : SimpleGraph (Fin n)) _).mp
        ((graphArboricity_le_iff (⊤ : SimpleGraph (Fin n)) _).mp le_rfl))
      Finset.univ ((Finset.card_univ.trans (Fintype.card_fin n)).symm ▸ hn)
    have h2e := two_mul_card_inducedEdgeFinset_top (Finset.univ : Finset (Fin n))
    rw [Finset.card_univ, Fintype.card_fin] at hle h2e
    have h2k : n ≤ 2 * graphArboricity (⊤ : SimpleGraph (Fin n)) :=
      Nat.le_of_mul_le_mul_right
        (h2e.symm.trans_le ((Nat.mul_le_mul_left 2 hle).trans_eq (by ring))) (by omega)
    omega

private theorem card_inducedEdgeFinset_completeBipartiteGraph {m n : ℕ}
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] (S : Finset (Fin m ⊕ Fin n)) :
    (inducedEdgeFinset (completeBipartiteGraph (Fin m) (Fin n)) S).card =
      S.toLeft.card * S.toRight.card := by
  let f : Fin m × Fin n → Sym2 (Fin m ⊕ Fin n) := fun p => s(Sum.inl p.1, Sum.inr p.2)
  have hf_inj : Function.Injective f := fun _ _ h => by
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
    · cases h1
  have himg : (S.toLeft ×ˢ S.toRight).image f =
      inducedEdgeFinset (completeBipartiteGraph (Fin m) (Fin n)) S := by
    ext e
    induction e using Sym2.ind with
    | _ u w =>
      simp only [f, Finset.mem_image, Finset.mem_product, Finset.mem_toLeft, Finset.mem_toRight,
        mem_inducedEdgeFinset, SimpleGraph.mem_edgeFinset, Sym2.mem_iff, forall_eq_or_imp,
        forall_eq, Prod.exists, Sym2.eq_iff]
      rcases u with i | j <;> rcases w with i' | j' <;> simp [and_comm]
  rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_product]

/-- Exact arboricity of complete bipartite graphs: `completeBipartiteGraph (Fin m) (Fin n)` has
arboricity `⌈m n / (m + n - 1)⌉ = (m * n + m + n - 2) / (m + n - 1)` for `1 ≤ m, 1 ≤ n`. -/
theorem graphArboricity_completeBipartiteGraph (m n : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj]
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    graphArboricity (completeBipartiteGraph (Fin m) (Fin n)) =
      (m * n + m + n - 2) / (m + n - 1) := by
  let kOpt := (m * n + m + n - 2) / (m + n - 1)
  refine le_antisymm ?_ ?_
  · rw [graphArboricity_le_iff, nash_williams_arboricity_iff]
    intro S hS2
    rw [card_inducedEdgeFinset_completeBipartiteGraph S, ← Finset.card_toLeft_add_card_toRight]
    set a := S.toLeft.card
    set b := S.toRight.card
    have ha_le : a ≤ m := by simpa only [Fintype.card_fin] using Finset.card_le_univ S.toLeft
    have hb_le : b ≤ n := by simpa only [Fintype.card_fin] using Finset.card_le_univ S.toRight
    by_cases hab0 : a = 0 ∨ b = 0
    · rcases hab0 with h | h <;> simp [h]
    · have hdom : a * b * (m + n - 1) ≤ m * n * (a + b - 1) := by
        zify [show 1 ≤ m + n by omega, show 1 ≤ a + b by omega]
        nlinarith [mul_nonneg (show (0 : ℤ) ≤ a by omega)
            (mul_nonneg (show (0 : ℤ) ≤ n - b by omega) (show (0 : ℤ) ≤ a - 1 by omega)),
          mul_nonneg (show (0 : ℤ) ≤ b by omega)
            (mul_nonneg (show (0 : ℤ) ≤ m - a by omega) (show (0 : ℤ) ≤ b - 1 by omega)),
          mul_nonneg (mul_nonneg (show (0 : ℤ) ≤ m - a by omega) (show (0 : ℤ) ≤ n - b by omega))
            (show (0 : ℤ) ≤ a + b - 1 by omega)]
      have hmn_le : m * n ≤ kOpt * (m + n - 1) :=
        (ceilDiv_le_iff (by omega)).mp
          (by simpa only [show m * n + (m + n - 1) - 1 = m * n + m + n - 2 by omega] using le_rfl)
      exact Nat.le_of_mul_le_mul_right
        (hdom.trans ((Nat.mul_le_mul_right _ hmn_le).trans_eq (by ring))) (by omega)
  · have hle := ((nash_williams_arboricity_iff (completeBipartiteGraph (Fin m) (Fin n)) _).mp
        ((graphArboricity_le_iff (completeBipartiteGraph (Fin m) (Fin n)) _).mp le_rfl))
      Finset.univ (by
        rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
        omega)
    rw [card_inducedEdgeFinset_completeBipartiteGraph,
      show (Finset.univ : Finset (Fin m ⊕ Fin n)).toLeft = Finset.univ from
        Finset.ext fun _ => by simp,
      show (Finset.univ : Finset (Fin m ⊕ Fin n)).toRight = Finset.univ from
        Finset.ext fun _ => by simp,
      Finset.card_univ, Finset.card_univ, Finset.card_univ, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin] at hle
    rw [show m * n + m + n - 2 = m * n + (m + n - 1) - 1 by omega]
    exact (ceilDiv_le_iff (by omega)).mpr hle

/-- Planar-density arboricity bound: any finite simple graph `G` satisfying
`(inducedEdgeFinset G S).card ≤ 3 * S.card - 6` for every `S : Finset V` with `3 ≤ S.card` has
`graphArboricity G ≤ 3`. -/
theorem graphArboricity_le_three_of_planar_density {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hplanar : ∀ S : Finset V, 3 ≤ S.card → (inducedEdgeFinset G S).card ≤ 3 * S.card - 6) :
    graphArboricity G ≤ 3 := by
  rw [graphArboricity_le_iff, nash_williams_arboricity_iff]
  intro S hS2
  by_cases hS3 : 3 ≤ S.card
  · have := hplanar S hS3
    omega
  · have hle : (inducedEdgeFinset G S).card ≤ (inducedEdgeFinset (⊤ : SimpleGraph V) S).card :=
      Finset.card_le_card
        (Finset.inter_subset_inter_right (SimpleGraph.edgeFinset_mono (le_top : G ≤ ⊤)))
    have h2e := two_mul_card_inducedEdgeFinset_top S
    have hS2' : S.card = 2 := by omega
    rw [hS2'] at h2e
    omega

end Cslib.Combinatorics.MatroidDuality
