/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Multigraph
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Basic
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Inseparable
public import CslibFrontier.Foundations.Data.BitString.Parity
import CslibFrontier.Foundations.Combinatorics.Multigraph.CutSpace
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.WalkTransport
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

/-!
# Multigraph edge-deletion components, cycle-space rank, and bridge cuts

General finite-multigraph infrastructure for edge-deletion components, `𝔽₂` cycle-space rank,
sub-multigraph restriction, 2-edge-connectivity (bridgelessness), and bridge-cut treewidth bounds,
following [ItsyksonSmirnov2026], [RobertsonSeymour1986], and [CyganEtAl2015]:

1. **Edge-deletion components and cycle-space rank:**
   For `F : Finset E`, `Cslib.Multigraph.graphWithout ends F` removes `F` from `ends : E → Sym2 V`,
   partitioning `V` into connected components (`compOf`, `components`, `numComponents`). Its
   cycle-space rank `cycleRank ends F := #F + numComponents ends ∅ - numComponents ends F`
   satisfies the exact coset-counting identity
   `2 ^ (cycleRank ends F) * #(cycleSpace ends F) = #(cycleSpace ends ∅)` on every multigraph
   (`two_pow_cycleRank_mul_card_cycleSpace`).
2. **Induced sub-multigraphs:**
   `subgraphEnds hES` restricts `ends` to a vertex subset `S` and internal edge subset `ES`,
   preserving endpoints (`subgraphEnds_map`), incidence (`mem_incidence_subgraphEnds`), and
   connectivity on edge-deletion components (`connected_subgraphEnds_compOf`).
3. **Bridgeless cycle-rank separator lemma (`lt_three_mul_cycleRank_of_bridgeless`):**
   On a bridgeless (`IsBridgeless`) multigraph, any edge set `F` shattering a
   `(k, 3k + 1)`-inseparable vertex subset `W` satisfies `k < 3 * cycleRank ends F`, proved via
   a spanning-tree weighted centroid (`SimpleGraph.exists_weighted_tree_centroid`) on the component
   quotient graph.
4. **Bridge-cut treewidth bound (`treewidth_le_max_of_bridgeCut`):**
   If `edgeCut ends S = {e}` is a single-edge cut, then
   `(toSimpleGraph ends).treewidth ≤ max (max tw(G[S]) tw(G[Sᶜ])) 1`.

## Main definitions

* `Cslib.Multigraph.graphWithout`, `Cslib.Multigraph.compOf`, `Cslib.Multigraph.components`,
  `Cslib.Multigraph.numComponents`: edge-deletion simple graph and its connected components.
* `Cslib.Multigraph.cycleRank`, `Cslib.Multigraph.cycleSpace`: co-rank in the graphic matroid
  (rank in the cographic matroid) and `𝔽₂` cycle space of `graphWithout ends F`.
* `Cslib.Multigraph.subgraphEnds`: induced sub-multigraph endpoint map on `(S, ES)`.
* `Cslib.Multigraph.IsBridgeless`: 2-edge-connectivity (every nonempty proper cut has size `≥ 2`).

## Main results

* `Cslib.Multigraph.two_pow_cycleRank_mul_card_cycleSpace`: exact cycle-space cardinality identity.
* `Cslib.Multigraph.exists_giant_compOf`: deleting fewer than `minBalancedCut ends` edges from a
  multigraph with `2 ≤ |V|` leaves a unique giant connected component of size `> 2 |V| / 3`.
* `Cslib.Multigraph.lt_card_edgeCut_of_isInseparable`: edge-cut lower bound from inseparability.
* `Cslib.Multigraph.lt_three_mul_cycleRank_of_bridgeless`: bridgeless cycle-rank separator bound.
* `Cslib.Multigraph.treewidth_le_max_of_bridgeCut`: bridge-cut treewidth preservation.

## References

* [D. Itsykson, P. Smirnov, *Resolution Is Automatable on Tseitin Formulas*,
  ECCC TR26-332][ItsyksonSmirnov2026]
* [N. Robertson, P. D. Seymour, *Graph Minors. II. Algorithmic Aspects of
  Tree-Width*][RobertsonSeymour1986]
* [M. Cygan et al., *Parameterized Algorithms*][CyganEtAl2015]
-/

public section

open Finset

namespace Cslib.Multigraph

section EdgeDeletion

variable {V E : Type*}

/-- The simple graph obtained from multigraph `ends` by deleting all edges in `F`. -/
@[expose] def graphWithout (ends : E → Sym2 V) (F : Finset E) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e ∉ F, ends e = s(u, v)
  symm := ⟨fun _ _ ⟨hne, e, he, hab⟩ => ⟨hne.symm, e, he, hab.trans Sym2.eq_swap⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

theorem graphWithout_empty (ends : E → Sym2 V) :
    graphWithout ends ∅ = toSimpleGraph ends := by
  ext u v
  simp only [graphWithout, toSimpleGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_range,
    notMem_empty, not_false_eq_true, true_and]
  exact ⟨fun ⟨hne, e, he⟩ => ⟨⟨e, he⟩, hne⟩, fun ⟨⟨e, he⟩, hne⟩ => ⟨hne, e, he⟩⟩

theorem graphWithout_mono {ends : E → Sym2 V} {F₁ F₂ : Finset E} (h : F₁ ⊆ F₂) :
    graphWithout ends F₂ ≤ graphWithout ends F₁ :=
  fun _ _ ⟨hne, e, he, hab⟩ => ⟨hne, e, fun h1 => he (h h1), hab⟩

open scoped Classical in
/-- Connected component of vertex `v` in `graphWithout ends F`. -/
@[expose] noncomputable def compOf [Fintype V] (ends : E → Sym2 V) (F : Finset E) (v : V) :
    Finset V :=
  Finset.univ.filter fun w => (graphWithout ends F).Reachable v w

theorem mem_compOf [Fintype V] {ends : E → Sym2 V} {F : Finset E} {v w : V} :
    w ∈ compOf ends F v ↔ (graphWithout ends F).Reachable v w := by
  classical
  simp [compOf]

theorem self_mem_compOf [Fintype V] (ends : E → Sym2 V) (F : Finset E) (v : V) :
    v ∈ compOf ends F v :=
  mem_compOf.2 (SimpleGraph.Reachable.refl v)

theorem compOf_nonempty [Fintype V] (ends : E → Sym2 V) (F : Finset E) (v : V) :
    (compOf ends F v).Nonempty :=
  ⟨v, self_mem_compOf ends F v⟩

theorem compOf_eq_of_mem [Fintype V] {ends : E → Sym2 V} {F : Finset E} {v w : V}
    (h : w ∈ compOf ends F v) : compOf ends F w = compOf ends F v := by
  ext x
  rw [mem_compOf, mem_compOf]
  have hr := mem_compOf.1 h
  exact ⟨fun hx => hr.trans hx, fun hx => hr.symm.trans hx⟩

theorem compOf_eq_or_disjoint [Fintype V] (ends : E → Sym2 V) (F : Finset E) (u v : V) :
    compOf ends F u = compOf ends F v ∨ Disjoint (compOf ends F u) (compOf ends F v) := by
  by_cases h : (graphWithout ends F).Reachable u v
  · exact Or.inl (compOf_eq_of_mem (mem_compOf.2 h)).symm
  · right
    rw [Finset.disjoint_left]
    intro w hwu hwv
    exact h ((mem_compOf.1 hwu).trans (mem_compOf.1 hwv).symm)

theorem compOf_subset_of_subset [Fintype V] {ends : E → Sym2 V} {F₁ F₂ : Finset E}
    (h : F₁ ⊆ F₂) (v : V) :
    compOf ends F₂ v ⊆ compOf ends F₁ v := fun _ hw =>
  mem_compOf.2 ((mem_compOf.1 hw).mono (graphWithout_mono h))

theorem edgeCut_compOf_subset [Fintype V] [DecidableEq V] [Fintype E]
    (ends : E → Sym2 V) (F : Finset E) (v : V) :
    edgeCut ends (compOf ends F v) ⊆ F := by
  intro e he
  obtain ⟨a, ha, b, hb, hab⟩ := mem_edgeCut.1 he
  by_contra heF
  have hne : a ≠ b := fun h => mem_compl.1 hb (h ▸ ha)
  have hadj : (graphWithout ends F).Adj a b := ⟨hne, e, heF, hab⟩
  exact mem_compl.1 hb (mem_compOf.2 ((mem_compOf.1 ha).trans hadj.reachable))

/-- The finite set of connected components of `graphWithout ends F`. -/
@[expose] noncomputable def components [Fintype V] [DecidableEq V]
    (ends : E → Sym2 V) (F : Finset E) : Finset (Finset V) :=
  Finset.univ.image (compOf ends F)

/-- Number of connected components of `graphWithout ends F`. -/
@[expose] noncomputable def numComponents [Fintype V] [DecidableEq V]
    (ends : E → Sym2 V) (F : Finset E) : ℕ :=
  (components ends F).card

theorem numComponents_empty [Fintype V] [DecidableEq V] {ends : E → Sym2 V}
    (hG : (toSimpleGraph ends).Connected) :
    numComponents ends ∅ = 1 := by
  have huniv : ∀ v : V, compOf ends ∅ v = Finset.univ := fun v => by
    ext w
    simp only [mem_compOf, graphWithout_empty, Finset.mem_univ, iff_true]
    exact hG.preconnected v w
  obtain ⟨v₀⟩ := hG.nonempty
  have heq : components ends ∅ = {Finset.univ} := by
    ext U
    simp only [components, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨v, hv⟩ => hv ▸ huniv v, fun h => ⟨v₀, (huniv v₀).trans h.symm⟩⟩
  rw [numComponents, heq, Finset.card_singleton]

/-- **Cycle-space rank (co-rank in the graphic matroid, i.e., rank in the cographic matroid)**:
`#F + numComponents ends ∅ - numComponents ends F`. -/
@[expose] noncomputable def cycleRank [Fintype V] [DecidableEq V]
    (ends : E → Sym2 V) (F : Finset E) : ℕ :=
  F.card + numComponents ends ∅ - numComponents ends F

/-- The `𝔽₂` cycle space of `graphWithout ends F`: assignments vanishing on `F` with even parity
at every vertex. -/
@[expose] def cycleSpace [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (F : Finset E) : Finset (E → Bool) :=
  Finset.univ.filter fun τ =>
    (∀ e ∈ F, τ e = false) ∧ (∀ v : V, Cslib.parityOn (incidence ends v) τ = false)

section EdgeDeletionLemmas

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

theorem mem_cycleSpace {ends : E → Sym2 V} {F : Finset E} {τ : E → Bool} :
    τ ∈ cycleSpace ends F ↔
      (∀ e ∈ F, τ e = false) ∧
        (∀ v : V, Cslib.parityOn (incidence ends v) τ = false) := by
  simp [cycleSpace]

theorem zero_mem_cycleSpace (ends : E → Sym2 V) (F : Finset E) :
    (fun _ => false) ∈ cycleSpace ends F := by
  rw [mem_cycleSpace]
  exact ⟨fun _ _ => rfl, fun v => by simp [Cslib.parityOn]⟩

theorem card_cycleSpace_pos (ends : E → Sym2 V) (F : Finset E) :
    0 < (cycleSpace ends F).card :=
  Finset.card_pos.2 ⟨fun _ => false, zero_mem_cycleSpace ends F⟩

omit [DecidableEq E] in
/-- Parity of an edge cut equals the XOR of vertex parities inside `S`. -/
theorem parityOn_edgeCut_eq_parityOn_incidence (ends : E → Sym2 V) (S : Finset V) (σ : E → Bool) :
    Cslib.parityOn (edgeCut ends S) σ =
      Cslib.parityOn S (fun v => Cslib.parityOn (incidence ends v) σ) := by
  classical
  induction S using Finset.induction with
  | empty => simp [Cslib.parityOn]
  | @insert v S hv ih =>
    have hsd : insert v S = symmDiff {v} S := by
      ext x; by_cases hxv : x = v <;> simp [Finset.mem_symmDiff, hxv, hv]
    rw [hsd, edgeCut_symmDiff, edgeCut_singleton, ← hsd]
    rw [Cslib.parityOn_symmDiff, ih, Cslib.parityOn_insert hv]

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- Removing an edge `e ∉ F` from `graphWithout ends F` either leaves all components unchanged
(when `e`'s ends remain connected without `e`), or splits their component into two. -/
private theorem walk_without_edge_of_path {ends : E → Sym2 V} {F : Finset E}
    {e : E} {a b : V} (hab : ends e = s(a, b)) :
    ∀ {x y : V}, (graphWithout ends F).Walk x y →
      (graphWithout ends (insert e F)).Reachable x y ∨
      ((graphWithout ends (insert e F)).Reachable x a ∧
        (graphWithout ends (insert e F)).Reachable b y) ∨
      ((graphWithout ends (insert e F)).Reachable x b ∧
        (graphWithout ends (insert e F)).Reachable a y) := by
  intro x y p
  induction p with
  | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
  | @cons u v w huv q ih =>
    obtain ⟨hne, e', he'F, he'ends⟩ := huv
    by_cases heq : e' = e
    · subst e'
      have hcross : ∀ {c d : V},
          (graphWithout ends (insert e F)).Reachable d w ∨
          ((graphWithout ends (insert e F)).Reachable d c ∧
            (graphWithout ends (insert e F)).Reachable d w) ∨
          ((graphWithout ends (insert e F)).Reachable d d ∧
            (graphWithout ends (insert e F)).Reachable c w) →
          (graphWithout ends (insert e F)).Reachable c w ∨
          ((graphWithout ends (insert e F)).Reachable c c ∧
            (graphWithout ends (insert e F)).Reachable d w) := by
        rintro c d (h | ⟨_, h2⟩ | ⟨_, h2⟩)
        · exact Or.inr ⟨SimpleGraph.Reachable.refl c, h⟩
        · exact Or.inr ⟨SimpleGraph.Reachable.refl c, h2⟩
        · exact Or.inl h2
      rcases Sym2.eq_iff.1 (he'ends.symm.trans hab) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hcross ih).elim Or.inl (fun h => Or.inr (Or.inl h))
      · rcases hcross (ih.imp_right Or.symm) with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
    · have hadj : (graphWithout ends (insert e F)).Adj u v :=
        ⟨hne, e', by simp [heq, he'F], he'ends⟩
      exact ih.elim (fun h => Or.inl (hadj.reachable.trans h)) fun h =>
        h.elim (fun ⟨h1, h2⟩ => Or.inr (Or.inl ⟨hadj.reachable.trans h1, h2⟩))
          (fun ⟨h1, h2⟩ => Or.inr (Or.inr ⟨hadj.reachable.trans h1, h2⟩))

omit [Fintype V] [DecidableEq E] in
/-- A simple path in `graphWithout ends F` yields an edge-indicator vector whose parity is `true`
exactly at the two endpoints (when distinct) and `false` elsewhere. -/
private theorem exists_path_xor_indicator {ends : E → Sym2 V} {F : Finset E} {a b : V}
    (hr : (graphWithout ends F).Reachable a b) :
    ∃ τ : E → Bool, (∀ e ∈ F, τ e = false) ∧
      ∀ v : V, Cslib.parityOn (incidence ends v) τ =
        (decide (v = a) ^^ decide (v = b)) := by
  classical
  obtain ⟨p⟩ := hr
  induction p with
  | nil =>
    exact ⟨fun _ => false, fun _ _ => rfl, fun v => by simp [Cslib.parityOn]⟩
  | @cons u v w huv q ih =>
    obtain ⟨hne, e, heF, heends⟩ := huv
    obtain ⟨τ, hτF, hτp⟩ := ih
    refine ⟨Function.update τ e (!τ e), fun e' he' => ?_, fun x => ?_⟩
    · have hne' : e' ≠ e := fun h => heF (h ▸ he')
      rw [Function.update_of_ne hne']
      exact hτF e' he'
    · have hpar : Cslib.parityOn (incidence ends x) (Function.update τ e (!τ e)) =
          (decide (e ∈ incidence ends x) ^^ Cslib.parityOn (incidence ends x) τ) := by
        by_cases hx : e ∈ incidence ends x
        · simp [Cslib.parityOn_update_not hx, hx]
        · simp [Cslib.parityOn_update_of_notMem hx, hx]
      rw [hpar, hτp x]
      simp only [mem_incidence_of_ends_eq heends]
      rcases eq_or_ne x u with rfl | hxu <;> rcases eq_or_ne x v with rfl | hxv <;>
        rcases eq_or_ne x w with rfl | hxw <;> simp_all

omit [DecidableEq V] [Fintype E] in
/-- Non-bridge edge insertion preserves every connected component of `graphWithout ends F`. -/
theorem compOf_insert_of_reachable {ends : E → Sym2 V} {F : Finset E} {e : E} {a b : V}
    (hab : ends e = s(a, b)) (hreach : (graphWithout ends (insert e F)).Reachable a b) (v : V) :
    compOf ends (insert e F) v = compOf ends F v := by
  ext w
  rw [mem_compOf, mem_compOf]
  refine ⟨fun h => h.mono (graphWithout_mono (Finset.subset_insert e F)), fun ⟨p⟩ => ?_⟩
  rcases walk_without_edge_of_path hab p with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h
  · exact (h1.trans hreach).trans h2
  · exact (h1.trans hreach.symm).trans h2

private theorem cycleSpace_update_of_path_xor {ends : E → Sym2 V} {F : Finset E} {e : E} {a b : V}
    (he : e ∉ F) (hab : ends e = s(a, b)) {τp : E → Bool}
    (hτpF : ∀ f ∈ insert e F, τp f = false)
    (hτpp : ∀ v : V, Cslib.parityOn (incidence ends v) τp = (decide (v = a) ^^ decide (v = b))) :
    Function.update τp e true ∈ cycleSpace ends F := by
  have hτp_e : τp e = false := hτpF e (Finset.mem_insert_self e F)
  rw [mem_cycleSpace]
  refine ⟨fun e' he' => ?_, fun v => ?_⟩
  · have hne : e' ≠ e := fun h => he (h ▸ he')
    rw [Function.update_of_ne hne]
    exact hτpF e' (Finset.mem_insert_of_mem he')
  · have hupd : Function.update τp e true = Function.update τp e (!τp e) := by simp [hτp_e]
    rw [hupd]
    by_cases hv : e ∈ incidence ends v
    · rw [Cslib.parityOn_update_not hv, hτpp v]
      rw [mem_incidence_of_ends_eq hab] at hv
      rcases eq_or_ne v a with rfl | hva <;> rcases eq_or_ne v b with rfl | hvb <;> simp_all
    · rw [Cslib.parityOn_update_of_notMem hv, hτpp v]
      rw [mem_incidence_of_ends_eq hab] at hv
      by_cases hne : a = b
      · subst hne
        simp
      · rcases eq_or_ne v a with rfl | hva <;> rcases eq_or_ne v b with rfl | hvb <;> simp_all

omit [Fintype E] in
private theorem numComponents_insert_of_reachable {ends : E → Sym2 V} {F : Finset E} {e : E}
    {a b : V} (hab : ends e = s(a, b)) (hreach : (graphWithout ends (insert e F)).Reachable a b) :
    numComponents ends (insert e F) = numComponents ends F := by
  have hcomp_eq := compOf_insert_of_reachable hab hreach
  simp only [numComponents, components]
  congr 1
  ext U
  simp [hcomp_eq]

/-- Non-bridge edge insertion leaves `numComponents` unchanged and halves `#(cycleSpace)`. -/
theorem insert_edge_of_reachable {ends : E → Sym2 V} {F : Finset E} {e : E} {a b : V}
    (he : e ∉ F) (hab : ends e = s(a, b))
    (hreach : (graphWithout ends (insert e F)).Reachable a b) :
    numComponents ends (insert e F) = numComponents ends F ∧
      (cycleSpace ends F).card = 2 * (cycleSpace ends (insert e F)).card := by
  classical
  refine ⟨numComponents_insert_of_reachable hab hreach, ?_⟩
  obtain ⟨τp, hτpF, hτpp⟩ := exists_path_xor_indicator hreach
  let τ₀ : E → Bool := Function.update τp e true
  have hτ₀_mem : τ₀ ∈ cycleSpace ends F := cycleSpace_update_of_path_xor he hab hτpF hτpp
  let S0 := (cycleSpace ends F).filter fun τ => τ e = false
  let S1 := (cycleSpace ends F).filter fun τ => τ e = true
  have hS0 : S0 = cycleSpace ends (insert e F) := by
    ext τ
    simp only [S0, Finset.mem_filter, mem_cycleSpace, Finset.mem_insert]
    exact ⟨fun ⟨⟨hF, hp⟩, he0⟩ => ⟨fun e' he' => he'.elim (· ▸ he0) (hF e'), hp⟩,
      fun ⟨hF, hp⟩ => ⟨⟨fun e' he' => hF e' (Or.inr he'), hp⟩, hF e (Or.inl rfl)⟩⟩
  have hxor_mem : ∀ τ ∈ cycleSpace ends F, (τ + τ₀) ∈ cycleSpace ends F := by
    intro τ hτ
    rw [mem_cycleSpace] at hτ ⊢
    refine ⟨fun e' he' => ?_, fun v => ?_⟩
    · rw [Pi.add_apply, Bool.add_eq_xor, hτ.1 e' he', (mem_cycleSpace.1 hτ₀_mem).1 e' he']
      rfl
    · rw [Cslib.parityOn_add, hτ.2 v, (mem_cycleSpace.1 hτ₀_mem).2 v]
      rfl
  have hcard_eq : S0.card = S1.card := by
    refine Finset.card_bij (fun τ _ => τ + τ₀)
      (fun τ hτ => Finset.mem_filter.2 ⟨hxor_mem τ (Finset.mem_filter.1 hτ).1,
        by simp [Pi.add_apply, Bool.add_eq_xor, (Finset.mem_filter.1 hτ).2, τ₀]⟩)
      (fun τ₁ _ τ₂ _ h => funext fun e' => by
        have he' := congrFun h e'
        simp only [Pi.add_apply, Bool.add_eq_xor] at he'
        cases h1 : τ₁ e' <;> cases h2 : τ₂ e' <;> cases h0 : τ₀ e' <;> simp_all)
      (fun τ hτ => ⟨τ + τ₀,
        Finset.mem_filter.2 ⟨hxor_mem τ (Finset.mem_filter.1 hτ).1,
          by simp [Pi.add_apply, Bool.add_eq_xor, (Finset.mem_filter.1 hτ).2, τ₀]⟩,
        funext fun e' => by
          simp only [Pi.add_apply, Bool.add_eq_xor]
          cases τ e' <;> cases τ₀ e' <;> rfl⟩)
  have hsplit : (cycleSpace ends F).card = S0.card + S1.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun τ _ h0 h1 => by
      rw [h0] at h1
      exact Bool.false_ne_true h1)]
    congr 1
    ext τ
    simp only [Finset.mem_union, Finset.mem_filter]
    cases τ e <;> simp
  rw [← hS0]
  omega

omit [DecidableEq V] [Fintype E] in
/-- Deleting an edge `e` with endpoints `s(a, b)` does not alter the component of any vertex
outside `compOf ends F a`. -/
theorem compOf_insert_eq_of_not_mem_compOf {ends : E → Sym2 V} {F : Finset E} {e : E}
    {a b v : V} (hab : ends e = s(a, b)) (hvNot : v ∉ compOf ends F a) :
    compOf ends (insert e F) v = compOf ends F v := by
  by_cases heF : e ∈ F
  · rw [Finset.insert_eq_of_mem heF]
  · have hreach_ab : (graphWithout ends F).Reachable a b := by
      by_cases hab_eq : a = b
      · exact hab_eq ▸ SimpleGraph.Reachable.refl a
      · exact SimpleGraph.Adj.reachable ⟨hab_eq, e, heF, hab⟩
    ext w
    rw [mem_compOf, mem_compOf]
    refine ⟨fun h => h.mono (graphWithout_mono (Finset.subset_insert e F)), fun ⟨p⟩ => ?_⟩
    rcases walk_without_edge_of_path hab p with h | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h
    · exact absurd
        (mem_compOf.2 (h1.mono (graphWithout_mono (Finset.subset_insert e F))).symm) hvNot
    · exact absurd (mem_compOf.2 (hreach_ab.trans
        (h1.mono (graphWithout_mono (Finset.subset_insert e F))).symm)) hvNot

omit [Fintype E] in
/-- Deleting a bridge `e` with endpoints `s(a, b)` partitions `compOf ends F a` into the two
disjoint components `compOf ends (insert e F) a` and `compOf ends (insert e F) b`. -/
theorem compOf_insert_union_of_not_reachable {ends : E → Sym2 V} {F : Finset E} {e : E}
    {a b : V} (hab : ends e = s(a, b)) (heF : e ∉ F)
    (hreach : ¬ (graphWithout ends (insert e F)).Reachable a b) :
    compOf ends (insert e F) a ∪ compOf ends (insert e F) b = compOf ends F a ∧
      Disjoint (compOf ends (insert e F) a) (compOf ends (insert e F) b) := by
  have hab_ne : a ≠ b := fun h => hreach (h ▸ SimpleGraph.Reachable.refl a)
  have hadj_ab : (graphWithout ends F).Adj a b := ⟨hab_ne, e, heF, hab⟩
  have hdisj : Disjoint (compOf ends (insert e F) a) (compOf ends (insert e F) b) :=
    (compOf_eq_or_disjoint ends (insert e F) a b).resolve_left fun heq =>
      hreach (mem_compOf.1 (heq ▸ self_mem_compOf ends (insert e F) b))
  refine ⟨?_, hdisj⟩
  ext v
  simp only [Finset.mem_union]
  constructor
  · rintro (hva | hvb)
    · exact compOf_subset_of_subset (Finset.subset_insert e F) a hva
    · exact compOf_eq_of_mem (mem_compOf.2 hadj_ab.reachable) ▸
        compOf_subset_of_subset (Finset.subset_insert e F) b hvb
  · intro hv
    obtain ⟨p⟩ := mem_compOf.1 hv
    rcases walk_without_edge_of_path hab p with h | ⟨_, h2⟩ | ⟨_, h2⟩
    · exact Or.inl (mem_compOf.2 h)
    · exact Or.inr (mem_compOf.2 h2)
    · exact Or.inl (mem_compOf.2 h2)

omit [Fintype E] in
private theorem numComponents_insert_of_not_reachable {ends : E → Sym2 V} {F : Finset E} {e : E}
    {a b : V} (he : e ∉ F) (hab : ends e = s(a, b))
    (hreach : ¬ (graphWithout ends (insert e F)).Reachable a b) :
    numComponents ends (insert e F) = numComponents ends F + 1 := by
  have hab_ne : a ≠ b := fun h => hreach (h ▸ SimpleGraph.Reachable.refl a)
  have hadj_ab : (graphWithout ends F).Adj a b := ⟨hab_ne, e, he, hab⟩
  let Ca := compOf ends (insert e F) a
  let Cb := compOf ends (insert e F) b
  let Cab := compOf ends F a
  obtain ⟨hunion, hdisj⟩ := compOf_insert_union_of_not_reachable hab he hreach
  have hCa_ne_Cb : Ca ≠ Cb := fun heq => by
    have hb : b ∈ Ca := heq ▸ self_mem_compOf ends (insert e F) b
    exact hreach (mem_compOf.1 hb)
  have hnot_erase : ∀ {c : V}, c ∈ Cab → (c = a ∨ c = b) →
      compOf ends (insert e F) c ∉ (components ends F).erase Cab := by
    intro c hc hcab hmem
    obtain ⟨-, hmem'⟩ := Finset.mem_erase.1 hmem
    obtain ⟨v, -, hv⟩ := Finset.mem_image.1 hmem'
    have hcv : c ∈ compOf ends F v := hv ▸ self_mem_compOf ends (insert e F) c
    have hveq : compOf ends F v = Cab := (compOf_eq_of_mem hcv).symm.trans (compOf_eq_of_mem hc)
    have hceq : compOf ends (insert e F) c = Cab := hv.symm.trans hveq
    rcases hcab with rfl | rfl
    · exact hreach (mem_compOf.1 (hceq ▸ mem_compOf.2 hadj_ab.reachable))
    · exact hreach (mem_compOf.1 (hceq ▸ self_mem_compOf ends F a)).symm
  have hcomps_eq :
      components ends (insert e F) = insert Ca (insert Cb ((components ends F).erase Cab)) := by
    ext U
    simp only [components, Finset.mem_insert, Finset.mem_erase, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, rfl⟩
      by_cases hv : v ∈ Cab
      · have hv' : v ∈ Ca ∪ Cb := hunion.symm ▸ hv
        rcases Finset.mem_union.1 hv' with hva | hvb
        · exact Or.inl (compOf_eq_of_mem hva)
        · exact Or.inr (Or.inl (compOf_eq_of_mem hvb))
      · refine Or.inr (Or.inr ⟨fun heq => hv (heq ▸ self_mem_compOf ends (insert e F) v),
          v, (compOf_insert_eq_of_not_mem_compOf hab hv).symm⟩)
    · rintro (rfl | rfl | ⟨hU, v, rfl⟩)
      · exact ⟨a, rfl⟩
      · exact ⟨b, rfl⟩
      · exact ⟨v, compOf_insert_eq_of_not_mem_compOf hab fun hv => hU (compOf_eq_of_mem hv)⟩
  have hCa_not : Ca ∉ (components ends F).erase Cab :=
    hnot_erase (self_mem_compOf ends F a) (Or.inl rfl)
  have hCb_not : Cb ∉ (components ends F).erase Cab :=
    hnot_erase (mem_compOf.2 hadj_ab.reachable) (Or.inr rfl)
  have hCab_mem : Cab ∈ components ends F := Finset.mem_image_of_mem _ (Finset.mem_univ a)
  have hCa_not' : Ca ∉ insert Cb ((components ends F).erase Cab) := by
    simp [hCa_ne_Cb, hCa_not]
  finset_card [numComponents, hcomps_eq]

/-- Bridge edge insertion increments `numComponents` by `1` and leaves `#(cycleSpace)` unchanged. -/
theorem insert_edge_of_not_reachable {ends : E → Sym2 V} {F : Finset E} {e : E} {a b : V}
    (he : e ∉ F) (hab : ends e = s(a, b))
    (hreach : ¬ (graphWithout ends (insert e F)).Reachable a b) :
    numComponents ends (insert e F) = numComponents ends F + 1 ∧
      (cycleSpace ends F).card = (cycleSpace ends (insert e F)).card := by
  classical
  have hab_ne : a ≠ b := fun h => hreach (h ▸ SimpleGraph.Reachable.refl a)
  have hadj_ab : (graphWithout ends F).Adj a b := ⟨hab_ne, e, he, hab⟩
  let Ca := compOf ends (insert e F) a
  refine ⟨numComponents_insert_of_not_reachable he hab hreach, congrArg Finset.card ?_⟩
  ext τ
  rw [mem_cycleSpace, mem_cycleSpace]
  refine ⟨fun ⟨hF, hp⟩ => ⟨fun e' he' => ?_, hp⟩,
    fun ⟨hF, hp⟩ => ⟨fun e' he' => hF e' (Finset.mem_insert_of_mem he'), hp⟩⟩
  rcases Finset.mem_insert.1 he' with he'eq | he'F
  · rw [he'eq]
    have hcut0 : Cslib.parityOn (edgeCut ends Ca) τ = false := by
      rw [parityOn_edgeCut_eq_parityOn_incidence, Cslib.parityOn_eq_sum]
      exact Finset.sum_eq_zero fun v _ => hp v
    have he_in : e ∈ edgeCut ends Ca :=
      (mem_edgeCut_of_ends_eq hab).2 ⟨fun _ hb => hreach (mem_compOf.1 hb),
        fun _ => self_mem_compOf ends (insert e F) a⟩
    have hsub : edgeCut ends Ca ⊆ insert e F := edgeCut_compOf_subset ends (insert e F) a
    rw [← Finset.insert_erase he_in, Cslib.parityOn_insert (Finset.notMem_erase e _)] at hcut0
    have herase : Cslib.parityOn ((edgeCut ends Ca).erase e) τ = false := by
      rw [Cslib.parityOn_eq_sum]
      refine Finset.sum_eq_zero fun e'' he'' => ?_
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 he''
      exact hF e'' ((Finset.mem_insert.1 (hsub hmem)).resolve_left hne)
    simpa [herase] using hcut0
  · exact hF e' he'F

/-- Step law for `numComponents` and `cycleSpace` when inserting one edge `e ∉ F`:
either `e` is a non-bridge (`numComponents` unchanged, `#(cycleSpace)` halves),
or `e` is a bridge (`numComponents` increases by `1`, `#(cycleSpace)` unchanged). -/
theorem insert_edge_numComponents_and_cycleSpace {ends : E → Sym2 V}
    {F : Finset E} {e : E} (he : e ∉ F) :
    (numComponents ends (insert e F) = numComponents ends F ∧
      (cycleSpace ends F).card = 2 * (cycleSpace ends (insert e F)).card) ∨
    (numComponents ends (insert e F) = numComponents ends F + 1 ∧
      (cycleSpace ends F).card = (cycleSpace ends (insert e F)).card) := by
  obtain ⟨a, b, hab⟩ : ∃ a b, ends e = s(a, b) :=
    Sym2.ind (motive := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) (ends e)
  by_cases hreach : (graphWithout ends (insert e F)).Reachable a b
  · exact Or.inl (insert_edge_of_reachable he hab hreach)
  · exact Or.inr (insert_edge_of_not_reachable he hab hreach)

omit [Fintype E] [DecidableEq E] in
/-- Deleting `F` increases the number of connected components by at most `F.card`. -/
theorem numComponents_le_card_add_numComponents_empty {ends : E → Sym2 V} (F : Finset E) :
    numComponents ends F ≤ F.card + numComponents ends ∅ := by
  classical
  induction F using Finset.induction with
  | empty => simp
  | @insert e F he ih =>
    rw [Finset.card_insert_of_notMem he]
    obtain ⟨a, b, hab⟩ : ∃ a b, ends e = s(a, b) :=
      Sym2.ind (motive := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) (ends e)
    by_cases hreach : (graphWithout ends (insert e F)).Reachable a b
    · rw [numComponents_insert_of_reachable hab hreach]; omega
    · rw [numComponents_insert_of_not_reachable he hab hreach]; omega

omit [Fintype E] [DecidableEq E] in
/-- On any connected multigraph, `numComponents ends F ≤ F.card + 1`. -/
theorem numComponents_le_card_add_one {ends : E → Sym2 V}
    (hG : (toSimpleGraph ends).Connected) (F : Finset E) :
    numComponents ends F ≤ F.card + 1 :=
  numComponents_empty hG ▸ numComponents_le_card_add_numComponents_empty F

/-- **Exact cycle-space cardinality identity**: on any multigraph,
`2 ^ (cycleRank ends F) * #(cycleSpace ends F) = #(cycleSpace ends ∅)`. -/
theorem two_pow_cycleRank_mul_card_cycleSpace {ends : E → Sym2 V} (F : Finset E) :
    2 ^ (cycleRank ends F) * (cycleSpace ends F).card = (cycleSpace ends ∅).card := by
  classical
  induction F using Finset.induction with
  | empty => simp [cycleRank]
  | @insert e F he ih =>
    have hle := numComponents_le_card_add_numComponents_empty (ends := ends) F
    rcases insert_edge_numComponents_and_cycleSpace (ends := ends) he with ⟨hnc, hcs⟩ | ⟨hnc, hcs⟩
    · have hrk : cycleRank ends (insert e F) = cycleRank ends F + 1 := by
        simp only [cycleRank, Finset.card_insert_of_notMem he, hnc]; omega
      rw [hrk, pow_succ, mul_assoc, ← hcs, ih]
    · have hrk : cycleRank ends (insert e F) = cycleRank ends F := by
        simp only [cycleRank, Finset.card_insert_of_notMem he, hnc]; omega
      rw [hrk, ← hcs, ih]

omit [DecidableEq E] in
/-- **Unique giant component lemma:** if `F.card < minBalancedCut ends` on a nonempty finite
multigraph, then `graphWithout ends F` has a connected component containing strictly more than
`2 |V| / 3` vertices (so every other component has strictly fewer than `|V| / 3` vertices). -/
theorem exists_giant_compOf (ends : E → Sym2 V) {F : Finset E} [Nonempty V]
    (hF : (F.card : ℕ∞) < minBalancedCut ends) :
    ∃ v₀ : V, 2 * Fintype.card V < 3 * (compOf ends F v₀).card := by
  classical
  have hV : 0 < Fintype.card V := Fintype.card_pos
  let comps := components ends F
  have hcomps_disj : (comps : Set (Finset V)).PairwiseDisjoint id := fun _ h₁ _ h₂ hne => by
    obtain ⟨u, _, rfl⟩ := mem_image.1 h₁
    obtain ⟨v, _, rfl⟩ := mem_image.1 h₂
    exact (compOf_eq_or_disjoint ends F u v).resolve_left hne
  have hcomps_cover : comps.biUnion id = univ := eq_univ_iff_forall.2 fun u =>
    mem_biUnion.2 ⟨compOf ends F u, mem_image_of_mem _ (mem_univ u), self_mem_compOf ends F u⟩
  have hbig : ∃ v₀ : V, Fintype.card V < 2 * (compOf ends F v₀).card := by
    by_contra hall
    push Not at hall
    by_cases hmid : ∃ v : V, Fintype.card V ≤ 3 * (compOf ends F v).card
    · obtain ⟨v, hv⟩ := hmid
      have hcut := minBalancedCut_le_card_edgeCut ends ⟨v, self_mem_compOf ends F v⟩ hv
        (by have := hall v; omega)
      have hsub := card_le_card (edgeCut_compOf_subset ends F v)
      exact absurd (hcut.trans (ENat.natCast_le_natCast.mpr hsub)) hF.not_ge
    · push Not at hmid
      let P := comps.powerset.filter fun T => Fintype.card V ≤ 3 * (T.biUnion id).card
      obtain ⟨T, hTP, hTmin⟩ := P.exists_min_image card
        ⟨comps, mem_filter.2 ⟨mem_powerset.2 Subset.rfl, by rw [hcomps_cover, card_univ]; omega⟩⟩
      have hTsub : T ⊆ comps := mem_powerset.1 (mem_filter.1 hTP).1
      have hTge : Fintype.card V ≤ 3 * (T.biUnion id).card := (mem_filter.1 hTP).2
      obtain ⟨C, hCT⟩ : T.Nonempty := T.eq_empty_or_nonempty.resolve_left fun h => by
        simp only [h, biUnion_empty, card_empty, mul_zero] at hTge
        omega
      obtain ⟨v, _, rfl⟩ := mem_image.1 (hTsub hCT)
      let T' := T.erase (compOf ends F v)
      have hT'lt : 3 * (T'.biUnion id).card < Fintype.card V := by_contra fun hge =>
        not_lt.2 (hTmin T' (mem_filter.2
          ⟨mem_powerset.2 ((erase_subset _ _).trans hTsub), not_lt.1 hge⟩))
          (card_erase_lt_of_mem hCT)
      have hdisj : Disjoint (compOf ends F v) (T'.biUnion id) :=
        (disjoint_biUnion_right _ _ _).2 fun C' hC' =>
          hcomps_disj (hTsub hCT) (hTsub (mem_of_mem_erase hC')) (mem_erase.1 hC').1.symm
      have hcard_split : (T.biUnion id).card = (T'.biUnion id).card + (compOf ends F v).card := by
        rw [← insert_erase hCT, biUnion_insert, id, card_union_of_disjoint hdisj, add_comm]
      have hcut := minBalancedCut_le_card_edgeCut ends (card_pos.mp (by omega)) hTge
        (by have := hmid v; omega)
      have hsub := card_le_card (s := edgeCut ends (T.biUnion id)) (t := F) fun e he => by
        obtain ⟨a, ha, b, hb, hab⟩ := mem_edgeCut.1 he
        obtain ⟨C', hC'T, haC'⟩ := mem_biUnion.1 ha
        obtain ⟨u, _, rfl⟩ := mem_image.1 (hTsub hC'T)
        exact edgeCut_compOf_subset ends F u (mem_edgeCut.2 ⟨a, haC', b,
          mem_compl.2 fun hbC' => mem_compl.1 hb (mem_biUnion.2 ⟨_, hC'T, hbC'⟩), hab⟩)
      exact absurd (hcut.trans (ENat.natCast_le_natCast.mpr hsub)) hF.not_ge
  obtain ⟨v₀, hv₀⟩ := hbig
  refine ⟨v₀, ?_⟩
  have hScard := card_compl_add_card (compOf ends F v₀)
  have hScut : ((edgeCut ends (compOf ends F v₀)ᶜ).card : ℕ∞) < minBalancedCut ends :=
    (edgeCut_compl ends _).symm ▸
      lt_of_le_of_lt (ENat.natCast_le_natCast.mpr (card_le_card (edgeCut_compOf_subset ends F v₀)))
        hF
  have hSlt := three_mul_card_lt_of_card_edgeCut_lt hScut (by omega)
  omega

open scoped Classical in
/-- Induced sub-multigraph endpoints on a vertex subset `S` and internal edge subset `ES`. -/
@[expose] noncomputable def subgraphEnds {ends : E → Sym2 V} {S : Finset V} {ES : Finset E}
    (hES : ∀ e ∈ ES, ∀ v : V, v ∈ ends e → v ∈ S) :
    {e // e ∈ ES} → Sym2 {v // v ∈ S} := fun ⟨e, he⟩ =>
  let hex : ∃ a b, ends e = s(a, b) :=
    Sym2.ind (motive := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) (ends e)
  let a := Classical.choose hex
  let b := Classical.choose (Classical.choose_spec hex)
  let hab : ends e = s(a, b) := Classical.choose_spec (Classical.choose_spec hex)
  s(⟨a, hES e he a (hab ▸ Sym2.mem_mk_left a b)⟩,
    ⟨b, hES e he b (hab ▸ Sym2.mem_mk_right a b)⟩)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem subgraphEnds_map {ends : E → Sym2 V} {S : Finset V} {ES : Finset E}
    (hES : ∀ e ∈ ES, ∀ v : V, v ∈ ends e → v ∈ S) (e : {e // e ∈ ES}) :
    (subgraphEnds hES e).map Subtype.val = ends e.val := by
  classical
  rcases e with ⟨e, he⟩
  dsimp only [subgraphEnds]
  exact (Classical.choose_spec (Classical.choose_spec
    (Sym2.ind (motive := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) (ends e)))).symm

omit [Fintype V] [DecidableEq E] in
theorem mem_incidence_subgraphEnds {ends : E → Sym2 V} {S : Finset V} {ES : Finset E}
    (hES : ∀ e ∈ ES, ∀ v : V, v ∈ ends e → v ∈ S) (v : {v // v ∈ S}) (e : {e // e ∈ ES}) :
    e ∈ incidence (subgraphEnds hES) v ↔ e.val ∈ incidence ends v.val := by
  rw [mem_incidence, mem_incidence]
  have hm := subgraphEnds_map hES e
  constructor
  · rintro ⟨hmem, hnd⟩
    refine ⟨by rw [← hm]; exact Sym2.mem_map.2 ⟨v, hmem, rfl⟩, fun hdiag => hnd ?_⟩
    obtain ⟨x, y, hxy⟩ : ∃ x y, subgraphEnds hES e = s(x, y) :=
      Sym2.ind (motive := fun z => ∃ x y, z = s(x, y)) (fun x y => ⟨x, y, rfl⟩) _
    rw [← hm, hxy] at hdiag
    rw [hxy, Sym2.mk_isDiag_iff]
    exact Subtype.val_injective (Sym2.mk_isDiag_iff.1 hdiag)
  · rintro ⟨hmem, hnd⟩
    refine ⟨?_, fun hdiag => hnd (by rw [← hm]; exact hdiag.map)⟩
    rw [← hm, Sym2.mem_map] at hmem
    obtain ⟨w, hw, hweq⟩ := hmem
    exact (Subtype.ext hweq) ▸ hw

open scoped Classical in
/-- The restricted multigraph on a connected component `compOf ends F u₀` with all internal
non-`F` edges is connected. -/
theorem connected_subgraphEnds_compOf {ends : E → Sym2 V} (F : Finset E) (u₀ : V) :
    let U := compOf ends F u₀
    let EU : Finset E := Finset.univ.filter fun e => e ∉ F ∧ ∀ w : V, w ∈ ends e → w ∈ U
    let hEU : ∀ e ∈ EU, ∀ w : V, w ∈ ends e → w ∈ U := fun _ he =>
      match Finset.mem_filter.1 he with | ⟨_, _, hw⟩ => hw
    (toSimpleGraph (subgraphEnds hEU)).Connected := by
  intro U EU hEU
  let endsU := subgraphEnds hEU
  have : Nonempty {v // v ∈ U} := ⟨⟨u₀, self_mem_compOf ends F u₀⟩⟩
  refine SimpleGraph.Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_
  have hclosed : ∀ ⦃a b : V⦄, (graphWithout ends F).Adj a b → a ∈ (U : Set V) → b ∈ (U : Set V) :=
    fun _ _ hab ha => mem_compOf.2 ((mem_compOf.1 ha).trans hab.reachable)
  exact (((mem_compOf.1 hx).symm.trans (mem_compOf.1 hy)).induce_of_closed hclosed hx hy)
    |>.map_of_adj_reachable id fun r s hrs => by
      have ⟨hne, e, heF, heends⟩ := hrs
      have heEU : e ∈ EU := Finset.mem_filter.2 ⟨Finset.mem_univ e, heF, fun w hw => by
        rw [heends, Sym2.mem_iff] at hw
        exact hw.elim (· ▸ r.property) (· ▸ s.property)⟩
      exact SimpleGraph.Adj.reachable <| by
        rw [toSimpleGraph, SimpleGraph.fromEdgeSet_adj]
        refine ⟨⟨⟨e, heEU⟩, Sym2.map.injective Subtype.val_injective
          ((subgraphEnds_map hEU ⟨e, heEU⟩).trans heends)⟩, fun h => hne (congrArg Subtype.val h)⟩

end EdgeDeletionLemmas

end EdgeDeletion

/-! ### Bridgeless cycle-rank separator theorem and bridge-cut treewidth bound -/

section BridgelessCycleRank

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- A multigraph is **bridgeless** (2-edge-connected) if every nonempty proper vertex cut contains
at least two edges. -/
@[expose] def IsBridgeless (ends : E → Sym2 V) : Prop :=
  ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 2 ≤ (edgeCut ends S).card

/-- Every nonempty bridgeless multigraph is connected. -/
theorem IsBridgeless.connected [Nonempty V] {ends : E → Sym2 V} (hbr : IsBridgeless ends) :
    (toSimpleGraph ends).Connected :=
  (connected_toSimpleGraph_iff ends).2
    ⟨inferInstance, fun S hne hneU => Finset.card_pos.1 (by have := hbr S hne hneU; omega)⟩

/-- **Inseparable edge-cut lower bound**: if `W` is `(k, 3k + 1)`-inseparable in
`toSimpleGraph ends` and a vertex subset `U` satisfies `k < #(U ∩ W) ≤ 2 * k`, then
`k < #(edgeCut ends U)`. -/
theorem lt_card_edgeCut_of_isInseparable {ends : E → Sym2 V} {k : ℕ} {W U : Finset V}
    (hW : (toSimpleGraph ends).IsInseparable k W)
    (hlo : k < (U ∩ W).card) (hhi : (U ∩ W).card ≤ 2 * k) :
    k < (edgeCut ends U).card := by
  classical
  let pickEnd (e : E) : V :=
    Classical.choose
      (Sym2.ind (motive := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) (ends e))
  let S : Finset V := (edgeCut ends U).image pickEnd
  by_contra hnot
  push Not at hnot
  obtain ⟨v, hvS, hvbig⟩ := hW.2 S (Finset.card_image_le.trans hnot)
  have hstay : ∀ x ∈ SimpleGraph.induceComp (toSimpleGraph ends) (Finset.univ \ S) v,
      x ∈ U ↔ v ∈ U := by
    intro x hx
    obtain ⟨_, hreach⟩ := (SimpleGraph.mem_induceComp hvS).1 hx
    refine (hreach.iff_of_adj (P := fun y => y.val ∈ U) fun r s hrs => ?_).symm
    obtain ⟨⟨e, heends⟩, -⟩ := (SimpleGraph.fromEdgeSet_adj _).1 hrs
    have hnotCut : e ∉ edgeCut ends U := fun hcut => by
      have hex : ∃ a b, ends e = s(a, b) :=
        Sym2.ind (motive := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) (ends e)
      have hpick_mem : pickEnd e ∈ S := Finset.mem_image_of_mem pickEnd hcut
      have hpick_end : pickEnd e ∈ ends e := by
        obtain ⟨_, hb⟩ := Classical.choose_spec hex
        rw [hb]
        exact Sym2.mem_mk_left _ _
      rw [heends, Sym2.mem_iff] at hpick_end
      rcases hpick_end with h1 | h2
      · exact (Finset.mem_sdiff.1 r.property).2 (Eq.mp (congrArg (· ∈ S) h1) hpick_mem)
      · exact (Finset.mem_sdiff.1 s.property).2 (Eq.mp (congrArg (· ∈ S) h2) hpick_mem)
    rw [mem_edgeCut_of_ends_eq heends] at hnotCut
    tauto
  by_cases hvU : v ∈ U
  · have hsub : SimpleGraph.induceComp (toSimpleGraph ends) (Finset.univ \ S) v ∩ W ⊆ U ∩ W :=
      fun x hx => Finset.mem_inter.2
        ⟨(hstay x (Finset.mem_inter.1 hx).1).2 hvU, (Finset.mem_inter.1 hx).2⟩
    have := Finset.card_le_card hsub
    omega
  · have hsub : SimpleGraph.induceComp (toSimpleGraph ends) (Finset.univ \ S) v ∩ W ⊆
        W \ (U ∩ W) := fun x hx => Finset.mem_sdiff.2
      ⟨(Finset.mem_inter.1 hx).2, fun h =>
        hvU ((hstay x (Finset.mem_inter.1 hx).1).1 (Finset.mem_inter.1 h).1)⟩
    have := hW.1
    finset_card

/-- Component quotient simple graph on `{U // U ∈ components ends F}` induced by `F`. -/
private noncomputable def compQuotient (ends : E → Sym2 V) (F : Finset E) :
    SimpleGraph {U : Finset V // U ∈ components ends F} where
  Adj U₁ U₂ := U₁ ≠ U₂ ∧ ∃ e ∈ F, e ∈ edgeCut ends U₁.val ∧ e ∈ edgeCut ends U₂.val
  symm := ⟨fun _ _ ⟨hne, e, heF, h1, h2⟩ => ⟨hne.symm, e, heF, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- The component quotient graph of a connected multigraph is connected. -/
private theorem compQuotient_connected {ends : E → Sym2 V} (hG : (toSimpleGraph ends).Connected)
    (F : Finset E) : (compQuotient ends F).Connected := by
  classical
  obtain ⟨v₀⟩ := hG.nonempty
  have : Nonempty {U : Finset V // U ∈ components ends F} :=
    ⟨⟨compOf ends F v₀, Finset.mem_image_of_mem _ (Finset.mem_univ v₀)⟩⟩
  refine SimpleGraph.Connected.mk fun ⟨U₁, hU₁⟩ ⟨U₂, hU₂⟩ => ?_
  obtain ⟨v₁, -, rfl⟩ := Finset.mem_image.1 hU₁
  obtain ⟨v₂, -, rfl⟩ := Finset.mem_image.1 hU₂
  let f : V → {U : Finset V // U ∈ components ends F} :=
    fun x => ⟨compOf ends F x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
  refine (hG.preconnected v₁ v₂).map_of_adj_reachable (H := compQuotient ends F) f
    fun a b hab => ?_
  obtain ⟨⟨e, heends⟩, hne⟩ := (SimpleGraph.fromEdgeSet_adj _).1 hab
  by_cases hsame : compOf ends F a = compOf ends F b
  · exact (Subtype.ext hsame : f a = f b) ▸ .rfl
  · have heF : e ∈ F := by
      by_contra heF'
      exact hsame (compOf_eq_of_mem (mem_compOf.2
        (SimpleGraph.Adj.reachable (G := graphWithout ends F) ⟨hne, e, heF', heends⟩))).symm
    have hdisj := (compOf_eq_or_disjoint ends F a b).resolve_left hsame
    exact SimpleGraph.Adj.reachable (G := compQuotient ends F)
      ⟨fun h => hsame (congrArg Subtype.val h), e, heF,
        (mem_edgeCut_of_ends_eq heends).2
          ⟨fun _ => Finset.disjoint_right.1 hdisj (self_mem_compOf ends F b),
            fun _ => self_mem_compOf ends F a⟩,
        (mem_edgeCut_of_ends_eq heends).2
          ⟨fun ha => absurd ha (Finset.disjoint_left.1 hdisj (self_mem_compOf ends F a)),
            fun hb => absurd (self_mem_compOf ends F b) hb⟩⟩

/-- Handshaking degree bound on components of a bridgeless multigraph: when every component in
`components ends F` is proper, each component has cut degree at most `2 * cycleRank ends F`. -/
private theorem card_edgeCut_le_two_mul_cycleRank {ends : E → Sym2 V} (hbr : IsBridgeless ends)
    {F : Finset E} (hproper : ∀ v : V, compOf ends F v ≠ Finset.univ)
    {U : Finset V} (hU : U ∈ components ends F) :
    (edgeCut ends U).card ≤ 2 * cycleRank ends F := by
  classical
  let 𝒞 := components ends F
  have hdeg_ge2 : ∀ U' ∈ 𝒞, 2 ≤ (edgeCut ends U').card := by
    intro U' hU'
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hU'
    exact hbr _ (compOf_nonempty ends F v) (hproper v)
  have hhandshake : ∑ U' ∈ 𝒞, (edgeCut ends U').card ≤ 2 * F.card := by
    have hsub : ∀ U' ∈ 𝒞, edgeCut ends U' ⊆ F := fun U' hU' => by
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hU'
      exact edgeCut_compOf_subset ends F v
    calc ∑ U' ∈ 𝒞, (edgeCut ends U').card
        = ∑ U' ∈ 𝒞, ∑ e ∈ F, if e ∈ edgeCut ends U' then 1 else 0 := by
          refine Finset.sum_congr rfl fun U' hU' => ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          congr 1
          ext e
          simp only [Finset.mem_filter]
          exact ⟨fun he => ⟨hsub U' hU' he, he⟩, fun h => h.2⟩
      _ = ∑ e ∈ F, ∑ U' ∈ 𝒞, if e ∈ edgeCut ends U' then 1 else 0 := Finset.sum_comm
      _ ≤ ∑ _e ∈ F, 2 := by
          refine Finset.sum_le_sum fun e _ => ?_
          obtain ⟨a, b, hab⟩ : ∃ a b, ends e = s(a, b) :=
            Sym2.ind (motive := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) (ends e)
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          have hsub2 : 𝒞.filter (fun U' => e ∈ edgeCut ends U') ⊆
              {compOf ends F a, compOf ends F b} := by
            intro U' hU'
            obtain ⟨hU'𝒞, heU'⟩ := Finset.mem_filter.1 hU'
            obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hU'𝒞
            rw [mem_edgeCut_of_ends_eq hab] at heU'
            by_cases ha : a ∈ compOf ends F v
            · exact Finset.mem_insert.2 (Or.inl (compOf_eq_of_mem ha).symm)
            · exact Finset.mem_insert_of_mem
                (Finset.mem_singleton.2 (compOf_eq_of_mem (by tauto)).symm)
          exact (Finset.card_le_card hsub2).trans Finset.card_le_two
      _ = 2 * F.card := by simp [mul_comm]
  have hnc_le : 𝒞.card ≤ F.card := by
    have h2c : 2 * 𝒞.card ≤ ∑ U' ∈ 𝒞, (edgeCut ends U').card := by
      simpa [mul_comm] using Finset.sum_le_sum hdeg_ge2
    omega
  have hrest : 2 * (𝒞.erase U).card ≤ ∑ U' ∈ 𝒞.erase U, (edgeCut ends U').card := by
    simpa [mul_comm] using Finset.sum_le_sum fun U' hU' => hdeg_ge2 U' (Finset.mem_of_mem_erase hU')
  have hsplit := Finset.add_sum_erase 𝒞 (fun U' => (edgeCut ends U').card) hU
  have hpos : 0 < 𝒞.card := Finset.card_pos.2 ⟨U, hU⟩
  have hV : Nonempty V := by
    obtain ⟨v, -, _⟩ := Finset.mem_image.1 hU
    exact ⟨v⟩
  have h0 : numComponents ends ∅ = 1 := numComponents_empty hbr.connected
  have hcerase : (𝒞.erase U).card = 𝒞.card - 1 := Finset.card_erase_of_mem hU
  rw [hcerase] at hrest
  change (edgeCut ends U).card ≤ 2 * (F.card + numComponents ends ∅ - 𝒞.card)
  rw [h0]
  omega

/-- Every edge in `edgeCut ends U.1` belongs to at most the two components of its endpoints. -/
private theorem eq_compOf_endpoints_of_mem_edgeCut {ends : E → Sym2 V} {F : Finset E}
    {e : E} {a b : V} (hab : ends e = s(a, b))
    {U : Finset V} (hU : U ∈ components ends F) (heU : e ∈ edgeCut ends U) :
    U = compOf ends F a ∨ U = compOf ends F b := by
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hU
  rw [mem_edgeCut_of_ends_eq hab] at heU
  by_cases ha : a ∈ compOf ends F x
  · exact Or.inl (compOf_eq_of_mem ha).symm
  · exact Or.inr (compOf_eq_of_mem (by tauto)).symm

open scoped Classical in
/-- Given a spanning tree `T ≤ compQuotient ends F`, there is a witness edge set `FT ⊆ F` whose
elements correspond injectively to `T.edgeFinset` (leaving at most `cycleRank ends F` edges in
`F \ FT`), with every `e ∈ FT` bridging the two components of some edge of `T`. -/
private theorem exists_spanning_tree_edgeSet {ends : E → Sym2 V} {F : Finset E}
    {T : SimpleGraph {U : Finset V // U ∈ components ends F}}
    (hTQ : T ≤ compQuotient ends F) (hT : T.IsTree) :
    ∃ FT : Finset E, FT ⊆ F ∧ (F \ FT).card ≤ cycleRank ends F ∧
      ∀ e ∈ FT, ∃ u₁ u₂, T.Adj u₁ u₂ ∧ e ∈ edgeCut ends u₁.val ∧ e ∈ edgeCut ends u₂.val := by
  let ι := {U : Finset V // U ∈ components ends F}
  have htree_edge : ∀ p ∈ T.edgeFinset,
      ∃ e ∈ F, ∀ u v : ι, p = s(u, v) → e ∈ edgeCut ends u.val ∧ e ∈ edgeCut ends v.val := by
    intro p hp
    refine Sym2.ind (motive := fun z => z ∈ T.edgeFinset →
        ∃ e ∈ F, ∀ u v : ι, z = s(u, v) → e ∈ edgeCut ends u.val ∧ e ∈ edgeCut ends v.val)
      (fun u v huv => ?_) p hp
    obtain ⟨-, e, heF, hu, hv⟩ := hTQ (SimpleGraph.mem_edgeFinset.1 huv)
    exact ⟨e, heF, fun _ _ heq =>
      (Sym2.eq_iff.1 heq).elim (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ ⟨hu, hv⟩)
        (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ ⟨hv, hu⟩)⟩
  choose treeEdgeOf htreeEdgeOf_mem htreeEdgeOf_cut using htree_edge
  let FT : Finset E := T.edgeFinset.attach.image fun p => treeEdgeOf p.val p.property
  have hFT_sub : FT ⊆ F := fun e he => by
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 he
    exact htreeEdgeOf_mem p.val p.property
  have hpair_eq : ∀ {e : E} {a b : V} (hab : ends e = s(a, b)) {u v : ι},
      u ≠ v → e ∈ edgeCut ends u.val → e ∈ edgeCut ends v.val →
      ({u.val, v.val} : Finset (Finset V)) = {compOf ends F a, compOf ends F b} := by
    intro e a b hab u v hne hu hv
    rcases eq_compOf_endpoints_of_mem_edgeCut hab u.property hu with hu' | hu' <;>
      rcases eq_compOf_endpoints_of_mem_edgeCut hab v.property hv with hv' | hv'
    · exact absurd (Subtype.ext (hu'.trans hv'.symm)) hne
    · rw [hu', hv']
    · rw [hu', hv', Finset.pair_comm]
    · exact absurd (Subtype.ext (hu'.trans hv'.symm)) hne
  have htreeEdge_inj :
      Function.Injective (fun p : {p // p ∈ T.edgeFinset} => treeEdgeOf p.val p.property) := by
    rintro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ heq
    dsimp only at heq
    obtain ⟨u₁, v₁, rfl⟩ : ∃ u₁ v₁, p₁ = s(u₁, v₁) :=
      Sym2.ind (motive := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) p₁
    obtain ⟨u₂, v₂, rfl⟩ : ∃ u₂ v₂, p₂ = s(u₂, v₂) :=
      Sym2.ind (motive := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) p₂
    have h1 := htreeEdgeOf_cut _ hp₁ u₁ v₁ rfl
    have h2 := htreeEdgeOf_cut _ hp₂ u₂ v₂ rfl
    rw [heq] at h1
    obtain ⟨a, b, hab⟩ : ∃ a b, ends (treeEdgeOf s(u₂, v₂) hp₂) = s(a, b) :=
      Sym2.ind (motive := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) _
    have hne1 : u₁ ≠ v₁ := (hTQ (SimpleGraph.mem_edgeFinset.1 hp₁)).1
    have hne2 : u₂ ≠ v₂ := (hTQ (SimpleGraph.mem_edgeFinset.1 hp₂)).1
    have hpair : ({u₁.val, v₁.val} : Finset (Finset V)) = {u₂.val, v₂.val} :=
      (hpair_eq hab hne1 h1.1 h1.2).trans (hpair_eq hab hne2 h2.1 h2.2).symm
    have hu1 : u₁.val = u₂.val ∨ u₁.val = v₂.val := by
      have : u₁.val ∈ ({u₂.val, v₂.val} : Finset (Finset V)) := hpair ▸ Finset.mem_insert_self _ _
      simpa using this
    have hv1 : v₁.val = u₂.val ∨ v₁.val = v₂.val := by
      have : v₁.val ∈ ({u₂.val, v₂.val} : Finset (Finset V)) :=
        hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simpa using this
    apply Subtype.ext
    dsimp only
    rcases hu1 with h1' | h1' <;> rcases hv1 with h2' | h2'
    · exact absurd (Subtype.ext (h1'.trans h2'.symm)) hne1
    · rw [Subtype.ext h1', Subtype.ext h2']
    · rw [Subtype.ext h1', Subtype.ext h2', Sym2.eq_swap]
    · exact absurd (Subtype.ext (h1'.trans h2'.symm)) hne1
  have hFT_card : FT.card = (components ends F).card - 1 := by
    rw [Finset.card_image_of_injective _ htreeEdge_inj, Finset.card_attach]
    have htree_card := hT.card_edgeFinset
    have hι_card : Fintype.card ι = (components ends F).card := Fintype.card_coe _
    rw [hι_card] at htree_card
    omega
  refine ⟨FT, hFT_sub, ?_, fun e he => ?_⟩
  · have hι_ne : Nonempty ι := hT.nonempty
    obtain ⟨U, hU⟩ := hι_ne
    obtain ⟨v₀, -, _⟩ := Finset.mem_image.1 hU
    have h0_pos : 1 ≤ (components ends ∅).card :=
      Finset.card_pos.2 ⟨compOf ends ∅ v₀, Finset.mem_image_of_mem _ (Finset.mem_univ v₀)⟩
    rw [Finset.card_sdiff_of_subset hFT_sub, hFT_card]
    simp only [cycleRank, numComponents]
    omega
  · obtain ⟨⟨p, hp⟩, -, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨u₁, u₂, rfl⟩ : ∃ u₁ u₂, p = s(u₁, u₂) :=
      Sym2.ind (motive := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) p
    exact ⟨u₁, u₂, SimpleGraph.mem_edgeFinset.1 hp, htreeEdgeOf_cut _ hp u₁ u₂ rfl⟩

open scoped Classical in
/-- Any cut edge of a union of tree branches `B.biUnion (treeSide · cStar)` around `cStar` lies
either in `edgeCut ends cStar.1` or outside the spanning-tree witness set `FT`. -/
private theorem edgeCut_branch_union_subset {ends : E → Sym2 V} {F FT : Finset E}
    {T : SimpleGraph {U : Finset V // U ∈ components ends F}} (hT : T.IsTree)
    (hFT_adj : ∀ e ∈ FT, ∃ u₁ u₂, T.Adj u₁ u₂ ∧ e ∈ edgeCut ends u₁.val ∧ e ∈ edgeCut ends u₂.val)
    (cStar : {U : Finset V // U ∈ components ends F})
    {B : Finset {U : Finset V // U ∈ components ends F}}
    (hB : ∀ u ∈ B, T.Adj cStar u) :
    let side (u : {U : Finset V // U ∈ components ends F}) :=
      Finset.univ.filter fun x => x ∈ hT.treeSide u cStar
    edgeCut ends ((B.biUnion side).biUnion Subtype.val) ⊆ edgeCut ends cStar.val ∪ (F \ FT) := by
  intro side e he
  obtain ⟨a, ha, b, hb, hab⟩ := mem_edgeCut.1 he
  obtain ⟨Ua, hUa, haUa⟩ := Finset.mem_biUnion.1 ha
  have heF : e ∈ F := by
    obtain ⟨v, -, hv⟩ := Finset.mem_image.1 Ua.property
    have hUeq : Ua.val = compOf ends F a := hv ▸ (compOf_eq_of_mem (hv ▸ haUa)).symm
    have hbnotU : b ∉ Ua.val := fun hbU =>
      Finset.mem_compl.1 hb (Finset.mem_biUnion.2 ⟨Ua, hUa, hbU⟩)
    exact edgeCut_compOf_subset ends F a
      (hUeq ▸ (mem_edgeCut_of_ends_eq hab).2 ⟨fun _ => hbnotU, fun _ => haUa⟩)
  by_cases heFT : e ∈ FT
  · refine Finset.mem_union.2 (Or.inl ?_)
    obtain ⟨u₁, u₂, hadjT, hcut1, hcut2⟩ := hFT_adj e heFT
    by_contra hnotC
    have hu1_ne : u₁ ≠ cStar := fun h => hnotC (h ▸ hcut1)
    have hu2_ne : u₂ ≠ cStar := fun h => hnotC (h ▸ hcut2)
    have hUa_eq : Ua = ⟨compOf ends F a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩ := by
      obtain ⟨x, -, hx⟩ := Finset.mem_image.1 Ua.property
      exact Subtype.ext (hx ▸ (compOf_eq_of_mem (hx ▸ haUa)).symm)
    have ha_in : (⟨compOf ends F a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩ :
        {U // U ∈ components ends F}) ∈ B.biUnion side := hUa_eq ▸ hUa
    have hb_not : (⟨compOf ends F b, Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩ :
        {U // U ∈ components ends F}) ∉ B.biUnion side := fun hmem =>
      Finset.mem_compl.1 hb (Finset.mem_biUnion.2 ⟨_, hmem, self_mem_compOf ends F b⟩)
    have he_cross : u₁ ∈ B.biUnion side ↔ u₂ ∉ B.biUnion side := by
      rcases eq_compOf_endpoints_of_mem_edgeCut hab u₁.property hcut1 with hu1 | hu1 <;>
        rcases eq_compOf_endpoints_of_mem_edgeCut hab u₂.property hcut2 with hu2 | hu2
      · exact absurd (Subtype.ext (hu1.trans hu2.symm)) hadjT.ne
      · have h1 : u₁ = ⟨compOf ends F a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩ :=
          Subtype.ext hu1
        have h2 : u₂ = ⟨compOf ends F b, Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩ :=
          Subtype.ext hu2
        rw [h1, h2]
        exact ⟨fun _ => hb_not, fun _ => ha_in⟩
      · have h1 : u₁ = ⟨compOf ends F b, Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩ :=
          Subtype.ext hu1
        have h2 : u₂ = ⟨compOf ends F a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩ :=
          Subtype.ext hu2
        rw [h1, h2]
        exact ⟨fun h => absurd h hb_not, fun h => absurd ha_in h⟩
      · exact absurd (Subtype.ext (hu1.trans hu2.symm)) hadjT.ne
    have hsame_side : ∀ u ∈ B, u₁ ∈ side u ↔ u₂ ∈ side u := fun u hu => by
      simp only [side, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h1 => by_contra fun h2 =>
          hu2_ne (hT.eq_of_mem_treeSide_of_adj_notMem (hB u hu).symm h1 h2 hadjT).2,
        fun h2 => by_contra fun h1 =>
          hu1_ne (hT.eq_of_mem_treeSide_of_adj_notMem (hB u hu).symm h2 h1 hadjT.symm).2⟩
    have hsame_biUnion : u₁ ∈ B.biUnion side ↔ u₂ ∈ B.biUnion side := by
      simp only [Finset.mem_biUnion]
      exact exists_congr fun u => and_congr_right (hsame_side u)
    tauto
  · exact Finset.mem_union.2 (Or.inr (Finset.mem_sdiff.2 ⟨heF, heFT⟩))

open scoped Classical in
/-- Around a weighted centroid `cStar` with `w cStar ≤ k` and total weight `3 * k + 1`, some subset
`B` of neighbors of `cStar` has branch union weight strictly between `k` and `2 * k`. -/
private theorem exists_balanced_branch_union {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : SimpleGraph ι} (hT : T.IsTree) {w : ι → ℕ} {k : ℕ} {cStar : ι}
    (htot : ∑ x : ι, w x = 3 * k + 1) (hc_le : w cStar ≤ k)
    (hcent : ∀ u : ι, T.Adj cStar u →
      2 * (∑ x ∈ Finset.univ.filter (fun x => x ∈ hT.treeSide u cStar), w x) ≤ ∑ x : ι, w x) :
    let side (u : ι) := Finset.univ.filter fun x => x ∈ hT.treeSide u cStar
    ∃ B : Finset ι, (∀ u ∈ B, T.Adj cStar u) ∧
      k < ∑ x ∈ B.biUnion side, w x ∧ ∑ x ∈ B.biUnion side, w x ≤ 2 * k := by
  intro side
  let nbrs : Finset ι := Finset.univ.filter fun u => T.Adj cStar u
  by_cases hex1 : ∃ u ∈ nbrs, k < ∑ x ∈ side u, w x
  · obtain ⟨u, hu, hgt⟩ := hex1
    have hle := hcent u (Finset.mem_filter.1 hu).2
    rw [htot] at hle
    refine ⟨{u}, fun v hv => (Finset.mem_singleton.1 hv) ▸ (Finset.mem_filter.1 hu).2,
      by simpa using hgt, ?_⟩
    have hsum : ∑ x ∈ ({u} : Finset ι).biUnion side, w x = ∑ x ∈ side u, w x := by simp
    dsimp only [side] at hsum
    rw [hsum]
    omega
  · push Not at hex1
    have hpart : nbrs.biUnion side = Finset.univ.erase cStar := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true, nbrs, side,
        Finset.mem_filter, true_and]
      refine ⟨fun ⟨u, hcu, hxu⟩ hxc =>
          (hT.treeSide_compl_of_adj hcu ▸ hxc ▸ hxu) (hT.self_mem_treeSide_of_adj hcu),
        fun hxne => ?_⟩
      have hlen := hT.length_pathTo_parent x hxne.symm
      exact ⟨hT.parent x cStar, hT.adj_parent x hxne.symm,
        by rw [SimpleGraph.IsTree.mem_treeSide]; omega⟩
    have hdisj : (nbrs : Set ι).PairwiseDisjoint side := fun u₁ hu₁ u₂ hu₂ hne => by
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      exact Set.disjoint_left.1
        (hT.disjoint_treeSide_of_adj (Finset.mem_filter.1 hu₁).2 (Finset.mem_filter.1 hu₂).2 hne)
        (Finset.mem_filter.1 hx1).2 (Finset.mem_filter.1 hx2).2
    have htot_nbrs : ∑ x ∈ nbrs.biUnion side, w x = 3 * k + 1 - w cStar := by
      rw [hpart]
      have := Finset.add_sum_erase Finset.univ w (Finset.mem_univ cStar)
      omega
    have hprefix : ∀ S : Finset ι, S ⊆ nbrs → k < ∑ x ∈ S.biUnion side, w x →
        ∃ B ⊆ S, k < ∑ x ∈ B.biUnion side, w x ∧ ∑ x ∈ B.biUnion side, w x ≤ 2 * k := by
      intro S
      induction S using Finset.induction with
      | empty => intro _ h; simp at h
      | @insert u S hu ihS =>
        intro hSub hgt
        have hu_nbr : u ∈ nbrs := hSub (Finset.mem_insert_self u S)
        have hS_nbr : S ⊆ nbrs := (Finset.subset_insert u S).trans hSub
        by_cases hSbig : k < ∑ x ∈ S.biUnion side, w x
        · obtain ⟨B, hBS, h1, h2⟩ := ihS hS_nbr hSbig
          exact ⟨B, hBS.trans (Finset.subset_insert u S), h1, h2⟩
        · push Not at hSbig
          have hdisj_u : Disjoint (side u) (S.biUnion side) := by
            rw [Finset.disjoint_biUnion_right]
            exact fun v hv => hdisj hu_nbr (hS_nbr hv) (fun heq => hu (heq ▸ hv))
          have hsum_ins : ∑ x ∈ (insert u S).biUnion side, w x =
              (∑ x ∈ side u, w x) + (∑ x ∈ S.biUnion side, w x) := by
            rw [Finset.biUnion_insert, Finset.sum_union hdisj_u]
          have hu_le := hex1 u hu_nbr
          exact ⟨insert u S, Finset.Subset.rfl, hgt, by omega⟩
    obtain ⟨B, hB, h1, h2⟩ := hprefix nbrs Finset.Subset.rfl (by omega)
    exact ⟨B, fun u hu => (Finset.mem_filter.1 (hB hu)).2, h1, h2⟩

/-- **Bridgeless cycle-rank separator lemma**: on a bridgeless multigraph `ends`, if `W`
is `(k, 3k + 1)`-inseparable in `toSimpleGraph ends` and every connected component `U` of
`graphWithout ends F` satisfies `#(U ∩ W) ≤ 2 * k`, then `k < 3 * cycleRank ends F`. -/
theorem lt_three_mul_cycleRank_of_bridgeless {ends : E → Sym2 V}
    (hbr : IsBridgeless ends) {k : ℕ} {W : Finset V}
    (hW : (toSimpleGraph ends).IsInseparable k W) {F : Finset E}
    (hshat : ∀ v : V, (compOf ends F v ∩ W).card ≤ 2 * k) :
    k < 3 * cycleRank ends F := by
  classical
  have : Nonempty V := by
    have hWcard := hW.1
    obtain ⟨v, _⟩ := Finset.card_pos.1 (by omega : 0 < W.card)
    exact ⟨v⟩
  have hG : (toSimpleGraph ends).Connected := hbr.connected
  have hproper : ∀ v : V, compOf ends F v ≠ Finset.univ := fun v huniv => by
    have hbig := hshat v
    rw [huniv, Finset.univ_inter, hW.1] at hbig
    omega
  obtain ⟨T, -, hTQ, hT⟩ :=
    (compQuotient_connected hG F).exists_isTree_le_of_le_of_isAcyclic (H := ⊥) bot_le
      SimpleGraph.isAcyclic_bot
  obtain ⟨FT, _, hnonTree_card, hFT_adj⟩ := exists_spanning_tree_edgeSet hTQ hT
  let ι := {U : Finset V // U ∈ components ends F}
  let w : ι → ℕ := fun U => (U.val ∩ W).card
  have hbiUnion_weight : ∀ A : Finset ι, ((A.biUnion Subtype.val) ∩ W).card = ∑ U ∈ A, w U := by
    intro A
    have hdist : (A.biUnion Subtype.val) ∩ W = A.biUnion (fun U => U.val ∩ W) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_biUnion]
      exact ⟨fun ⟨⟨U, hUA, hxU⟩, hxW⟩ => ⟨U, hUA, hxU, hxW⟩,
        fun ⟨U, hUA, hxU, hxW⟩ => ⟨⟨U, hUA, hxU⟩, hxW⟩⟩
    rw [hdist, Finset.card_biUnion]
    intro U₁ _ U₂ _ hne
    obtain ⟨v₁, -, hv₁⟩ := Finset.mem_image.1 U₁.property
    obtain ⟨v₂, -, hv₂⟩ := Finset.mem_image.1 U₂.property
    exact ((compOf_eq_or_disjoint ends F v₁ v₂).resolve_left fun h =>
      hne (Subtype.ext (hv₁.symm.trans (h.trans hv₂)))).mono
      (hv₁ ▸ Finset.inter_subset_left) (hv₂ ▸ Finset.inter_subset_left)
  have htot_w : ∑ U : ι, w U = 3 * k + 1 := by
    rw [← hbiUnion_weight Finset.univ]
    have huniv : Finset.univ.biUnion (Subtype.val : ι → Finset V) = Finset.univ := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      exact ⟨⟨compOf ends F v, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩,
        self_mem_compOf ends F v⟩
    rw [huniv, Finset.univ_inter, hW.1]
  obtain ⟨cStar, hcStar⟩ := SimpleGraph.exists_weighted_tree_centroid hT w
  have hdeg_c := card_edgeCut_le_two_mul_cycleRank hbr hproper cStar.property
  by_cases hcbig : k < w cStar
  · obtain ⟨v, -, hv⟩ := Finset.mem_image.1 cStar.property
    have hgt := lt_card_edgeCut_of_isInseparable hW (U := cStar.val) hcbig (hv ▸ hshat v)
    omega
  · obtain ⟨B, hB, hlo, hhi⟩ := exists_balanced_branch_union hT htot_w (by omega) hcStar
    let A := B.biUnion fun u => Finset.univ.filter fun x => x ∈ hT.treeSide u cStar
    have hgt := lt_card_edgeCut_of_isInseparable hW (U := A.biUnion Subtype.val)
      (by rwa [hbiUnion_weight]) (by rwa [hbiUnion_weight])
    have hsub : edgeCut ends (A.biUnion Subtype.val) ⊆ edgeCut ends cStar.val ∪ F \ FT :=
      edgeCut_branch_union_subset hT hFT_adj cStar hB
    finset_card

omit [Fintype V] [DecidableEq V] in
/-- If every edge of `G` crossing between `S` and `Sᶜ` has endpoints `a₀ ∈ S` and `b₀ ∉ S`, then
`G.treewidth ≤ max (max (G.induce S).treewidth (G.induce Sᶜ).treewidth) 1`. -/
private theorem treewidth_le_max_of_single_bridge [Finite V] (G : SimpleGraph V) (S : Finset V)
    {a₀ b₀ : V} (ha₀ : a₀ ∈ S) (hb₀ : b₀ ∉ S)
    (hcross : ∀ u ∈ S, ∀ v ∉ S, G.Adj u v → u = a₀ ∧ v = b₀) :
    G.treewidth ≤
      max (max (G.induce (S : Set V)).treewidth (G.induce (Sᶜ : Set V)).treewidth) 1 := by
  classical
  have := Fintype.ofFinite V
  let sideSet : Bool → Set V := fun s => if s then (S : Set V) else (Sᶜ : Set V)
  let endPt : (s : Bool) → sideSet s := fun s =>
    if hs : s then ⟨a₀, by simpa [sideSet, hs] using ha₀⟩
    else ⟨b₀, by simpa [sideSet, hs] using hb₀⟩
  choose n D hDw using fun s => SimpleGraph.exists_width_eq_treewidth (G := G.induce (sideSet s))
  choose root hroot using fun s => (D s).exists_mem_bag (endPt s)
  let Idx := Option (Σ s : Bool, Fin (n s))
  let rk : Idx → ℕ := Option.elim' 0 fun ⟨s, t⟩ => ((D s).isTree.pathTo (root s) t).length + 1
  let p : Idx → Idx := Option.elim' none fun ⟨s, t⟩ =>
    if t = root s then none else some ⟨s, (D s).isTree.parent (root s) t⟩
  have hrk : ∀ x, x ≠ none → rk (p x) < rk x
    | none, hx => absurd rfl hx
    | some ⟨s, t⟩, _ => by
        by_cases ht : t = root s
        · simp [p, rk, ht]
        · have := (D s).isTree.length_pathTo_parent (root s) ht
          simp only [p, rk, Option.elim'_some, ht, ↓reduceIte]
          omega
  let bag : Idx → Finset V
    | none => {a₀, b₀}
    | some ⟨s, t⟩ => ((D s).bag t).map ⟨Subtype.val, Subtype.val_injective⟩
  have hside_mem (v : V) : v ∈ sideSet (decide (v ∈ S)) := by
    by_cases hv : v ∈ S <;> simp [sideSet, hv]
  let TD : G.TreeDecomposition Idx :=
    { tree := SimpleGraph.parentGraph p
      isTree := SimpleGraph.parentGraph_isTree_of_rank rfl hrk
      bag := bag
      exists_mem_bag := fun v =>
        let ⟨t, ht⟩ := (D _).exists_mem_bag ⟨v, hside_mem v⟩
        ⟨some ⟨_, t⟩, Finset.mem_map.2 ⟨⟨v, hside_mem v⟩, ht, rfl⟩⟩
      exists_adj_mem_bag := fun u v huv => by
        by_cases hsame : decide (u ∈ S) = decide (v ∈ S)
        · obtain ⟨t, htu, htv⟩ := (D (decide (u ∈ S))).exists_adj_mem_bag
            (u := ⟨u, hside_mem u⟩) (v := ⟨v, hsame ▸ hside_mem v⟩) huv
          exact ⟨some ⟨_, t⟩, Finset.mem_map.2 ⟨_, htu, rfl⟩, Finset.mem_map.2 ⟨_, htv, rfl⟩⟩
        · by_cases hu : u ∈ S
          · obtain ⟨rfl, rfl⟩ := hcross u hu v (fun hv => hsame (by simp [hu, hv])) huv
            exact ⟨none, by simp [bag], by simp [bag]⟩
          · obtain ⟨rfl, rfl⟩ :=
              hcross v (by_contra fun hv => hsame (by simp [hu, hv])) u hu huv.symm
            exact ⟨none, by simp [bag], by simp [bag]⟩
      preconnected_bag := fun v => by
        let sv := decide (v ∈ S)
        let w : sideSet sv := ⟨v, hside_mem v⟩
        have hto : ∀ (x : Idx) (hx : v ∈ bag x), ∃ (t : Fin (n sv)) (ht : w ∈ (D sv).bag t),
            ((SimpleGraph.parentGraph p).induce {y | v ∈ bag y}).Reachable
              ⟨x, hx⟩ ⟨some ⟨sv, t⟩, Finset.mem_map.2 ⟨w, ht, rfl⟩⟩ := by
          rintro (_ | ⟨s, t⟩) hx
          · have hrv : w ∈ (D sv).bag (root sv) :=
              (Subtype.ext (by rcases Finset.mem_insert.1 hx with rfl | hvb
                               · simp [w, sv, ha₀, endPt]
                               · simp [w, Finset.mem_singleton.1 hvb, sv, hb₀, endPt]) :
                w = endPt sv) ▸ hroot sv
            exact ⟨root sv, hrv, SimpleGraph.Adj.reachable <|
              (SimpleGraph.parentGraph_adj_of_rank rfl hrk).2
                (.inr ⟨Option.some_ne_none _, by simp [p]⟩)⟩
          · obtain ⟨⟨u, hu⟩, hut, hueq⟩ := Finset.mem_map.1 hx
            dsimp only [Function.Embedding.coeFn_mk] at hueq
            subst hueq
            have hseq : s = sv := by
              cases s
              · exact (decide_eq_false (by simpa [sideSet] using hu)).symm
              · exact (decide_eq_true (by simpa [sideSet] using hu)).symm
            subst s
            exact ⟨t, hut, SimpleGraph.Reachable.refl _⟩
        rintro ⟨x, hx⟩ ⟨y, hy⟩
        obtain ⟨tx, htx, hrx⟩ := hto x hx
        obtain ⟨ty, hty, hry⟩ := hto y hy
        let hom : (D sv).tree.induce {u | w ∈ (D sv).bag u} →g
            (SimpleGraph.parentGraph p).induce {y | v ∈ bag y} :=
          ⟨fun u => ⟨some ⟨sv, u.val⟩, Finset.mem_map.2 ⟨w, u.property, rfl⟩⟩, fun {u₁ u₂} h =>
            (SimpleGraph.parentGraph_adj_of_rank rfl hrk).2 (by
              rcases ((D sv).isTree.adj_iff_parent (root sv)).1
                  (show (D sv).tree.Adj u₁.val u₂.val from h) with ⟨h1', h1eq⟩ | ⟨h2', h2eq⟩
              · exact .inl ⟨Option.some_ne_none _, by simp [p, h1', h1eq]⟩
              · exact .inr ⟨Option.some_ne_none _, by simp [p, h2', h2eq]⟩)⟩
        exact (hrx.trans (((D sv).preconnected_bag w ⟨tx, htx⟩ ⟨ty, hty⟩).map hom)).trans hry.symm }
  refine (SimpleGraph.treewidth_le_width TD).trans (TD.width_le_iff.2 fun x => ?_)
  rcases x with _ | ⟨s, t⟩
  · exact Finset.card_le_two.trans (by omega)
  · have hcard : ((D s).bag t).card ≤ (G.induce (sideSet s)).treewidth + 1 :=
      hDw s ▸ (D s).card_bag_le t
    cases s
    · change ((D false).bag t).card ≤ (G.induce (Sᶜ : Set V)).treewidth + 1 at hcard
      simpa [TD, bag] using hcard.trans (by omega)
    · change ((D true).bag t).card ≤ (G.induce (S : Set V)).treewidth + 1 at hcard
      simpa [TD, bag] using hcard.trans (by omega)

/-- **Bridge-cut treewidth bound**: if a multigraph has a single-edge cut `edgeCut ends S = {e}`
splitting `V` into nonempty `S` and `Sᶜ`, then `treewidth (toSimpleGraph ends)` is bounded by
`max (max tw(G[S]) tw(G[Sᶜ])) 1`. -/
theorem treewidth_le_max_of_bridgeCut {ends : E → Sym2 V} {S : Finset V} {e : E}
    (hcut : edgeCut ends S = {e}) :
    (toSimpleGraph ends).treewidth ≤
      max (max ((toSimpleGraph ends).induce (S : Set V)).treewidth
               ((toSimpleGraph ends).induce (Sᶜ : Set V)).treewidth) 1 := by
  obtain ⟨a, b, hab⟩ : ∃ a b, ends e = s(a, b) :=
    Sym2.ind (motive := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) (ends e)
  have he_cut := (mem_edgeCut_of_ends_eq hab).1 (hcut ▸ Finset.mem_singleton_self e)
  have hbridge : ∀ {a₀ b₀ : V}, ends e = s(a₀, b₀) → a₀ ∈ S → b₀ ∉ S →
      ∀ u ∈ S, ∀ v ∉ S, (toSimpleGraph ends).Adj u v → u = a₀ ∧ v = b₀ := by
    intro a₀ b₀ hab₀ ha₀ hb₀ u hu v hv huv
    obtain ⟨⟨e', he'⟩, -⟩ := (SimpleGraph.fromEdgeSet_adj _).1 huv
    have he'cut : e' ∈ edgeCut ends S := (mem_edgeCut_of_ends_eq he').2 ⟨fun _ => hv, fun _ => hu⟩
    have heq : e' = e := Finset.mem_singleton.1 (hcut ▸ he'cut)
    subst heq
    rcases Sym2.eq_iff.1 (he'.symm.trans hab₀) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact absurd hu hb₀
  by_cases ha : a ∈ S
  · exact treewidth_le_max_of_single_bridge (toSimpleGraph ends) S ha (he_cut.1 ha)
      (hbridge hab ha (he_cut.1 ha))
  · have hb : b ∈ S := by_contra fun hb => ha (he_cut.2 hb)
    exact treewidth_le_max_of_single_bridge (toSimpleGraph ends) S hb ha
      (hbridge (hab.trans Sym2.eq_swap) hb ha)

end BridgelessCycleRank

end Cslib.Multigraph
