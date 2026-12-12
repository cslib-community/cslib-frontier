/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.Lean.Query.Sort.LEQuery.KeyOracle
import CslibFrontier.Foundations.Combinatorics.Multigraph.BridgeCycleRank
import CslibFrontier.Foundations.Combinatorics.Multigraph.CutSpace
import CslibFrontier.Foundations.Combinatorics.Multigraph.MinimumSpanningForest
import CslibFrontier.Foundations.Data.Finset.SymmDiff
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

set_option linter.privateModule false

/-!
# Tests: the cut space of a multigraph

Edge cuts of single vertices on a multigraph with a self-loop and parallel edges, the symmetric
difference identity on a triangle together with the cardinality bound `#(s ∆ t) ≤ #s + #t`,
connectivity in the empty-cut lemma, and the expansion dichotomy on `K₄`, including the case where
its two-thirds hypothesis fails.
-/

namespace CslibFrontierTests.Foundations.Multigraph.CutSpace

open Cslib Finset

/-! ### Single vertices, self-loops and parallel edges -/

/-- Edge `0` is a self-loop at `0`; edges `1` and `2` are parallel edges joining `0` and `1`. -/
private def multi : Fin 3 → Sym2 (Fin 2) := fun e => if e = 0 then s(0, 0) else s(0, 1)

/-- The self-loop does not leave `{0}`; both parallel edges do. -/
example : Multigraph.edgeCut multi {0} = {1, 2} := by
  rw [Multigraph.edgeCut_singleton]
  decide

/-! ### Symmetric differences on a triangle -/

/-- The triangle on `Fin 3`: edge `i` joins `i` and `i + 1`. -/
private def triangle : Fin 3 → Sym2 (Fin 3) := fun i => s(i, i + 1)

example : Multigraph.edgeCut triangle {0} = {0, 2} := by
  rw [Multigraph.edgeCut_singleton]
  decide

/-- The cuts of `{0}` and `{1}` share edge `0`, which joins them, so the cut of `{0, 1}` is
`{1, 2}`. -/
example : Multigraph.edgeCut triangle {0, 1} =
    symmDiff (Multigraph.edgeCut triangle {0}) (Multigraph.edgeCut triangle {1}) := by
  rw [← Multigraph.edgeCut_symmDiff]
  decide

/-- By `Finset.card_symmDiff_le`, at most `2 + 2` edges leave `{0, 1}`. The bound is not
attained: only two edges leave, since the shared edge `0` cancels. -/
example : #(Multigraph.edgeCut triangle {0, 1}) ≤ 4 := by
  rw [show ({0, 1} : Finset (Fin 3)) = symmDiff {0} {1} by decide, Multigraph.edgeCut_symmDiff]
  exact (card_symmDiff_le _ _).trans (by decide)

/-! ### Connectivity is needed for empty cuts -/

private theorem connected_triangle : (Multigraph.toSimpleGraph triangle).Connected :=
  (Multigraph.connected_toSimpleGraph_iff triangle).2 ⟨⟨0⟩, by decide⟩

/-- On the connected triangle, a set with empty cut is `∅` or everything. -/
example {S : Finset (Fin 3)} (hS : Multigraph.edgeCut triangle S = ∅) : S = ∅ ∨ S = univ :=
  Multigraph.eq_empty_or_eq_univ_of_edgeCut_eq_empty connected_triangle hS

/-- Two vertices whose only edge is a self-loop at `0`. -/
private def loopAndPoint : Fin 1 → Sym2 (Fin 2) := fun _ => s(0, 0)

/-- This multigraph is not connected, and `{0}` has empty cut but is neither `∅` nor everything,
so connectivity cannot be dropped. -/
example : ¬ (Multigraph.toSimpleGraph loopAndPoint).Connected ∧
    Multigraph.edgeCut loopAndPoint {0} = ∅ ∧ ({0} : Finset (Fin 2)) ≠ ∅ ∧
    ({0} : Finset (Fin 2)) ≠ univ := by
  refine ⟨fun h => ?_, by decide⟩
  obtain ⟨e, he⟩ := ((Multigraph.connected_toSimpleGraph_iff loopAndPoint).1 h).2 {0}
    (by decide) (by decide)
  revert e
  decide

/-! ### The expansion dichotomy on `K₄` -/

/-- The complete graph on four vertices, with one edge for each pair `i < j`. -/
private def k4 : {p : Fin 4 × Fin 4 // p.1 < p.2} → Sym2 (Fin 4) := fun p => s(p.val.1, p.val.2)

/-- The balanced sets of `K₄` are its pairs, and four edges leave each pair, so `e(K₄) ≥ 4`. -/
private theorem four_le_minBalancedCut_k4 : 4 ≤ Multigraph.minBalancedCut k4 :=
  (Multigraph.le_minBalancedCut_iff k4).2 fun S hne h1 h2 =>
    Nat.cast_le.2 (by
      revert S hne h1 h2
      decide)

/-- Three edges leave a single vertex, fewer than `e(K₄)`, so the dichotomy applies. -/
example : 3 * #({0} : Finset (Fin 4)) < Fintype.card (Fin 4) :=
  Multigraph.three_mul_card_lt_of_card_edgeCut_lt
    (lt_of_lt_of_le (Nat.cast_lt.2 (by decide)) four_le_minBalancedCut_k4) (by decide)

/-- The two-thirds hypothesis is needed: three edges leave a set of three vertices, fewer than
`e(K₄)`, yet that set has more than a third of the vertices. -/
example : (#(Multigraph.edgeCut k4 {0, 1, 2}) : ℕ∞) < Multigraph.minBalancedCut k4 ∧
    ¬ 3 * #({0, 1, 2} : Finset (Fin 4)) < Fintype.card (Fin 4) :=
  ⟨lt_of_lt_of_le (Nat.cast_lt.2 (by decide)) four_le_minBalancedCut_k4, by decide⟩

/-! ### Degenerate `minBalancedCut` boundaries (`|V| ≤ 1` vs. disconnected `|V| = 2`) -/

/-- On `Fin 0` and `Fin 1`, no nonempty balanced vertex subset exists, so `minBalancedCut = ⊤`,
distinct from the edgeless 2-vertex multigraph where `minBalancedCut = 0`. -/
example :
    Multigraph.minBalancedCut (fun e : Empty => (e.elim : Sym2 (Fin 0))) = ⊤ ∧
    Multigraph.minBalancedCut (fun _ : Unit => s((0 : Fin 1), 0)) = ⊤ ∧
    Multigraph.minBalancedCut (fun e : Empty => (e.elim : Sym2 (Fin 2))) = 0 ∧
    (42 : ℕ∞) ≤ Multigraph.minBalancedCut (fun _ : Unit => s((0 : Fin 1), 0)) := by
  refine ⟨(Multigraph.minBalancedCut_eq_top_iff _).2 (by decide),
    (Multigraph.minBalancedCut_eq_top_iff _).2 (by decide), ?_, ?_⟩
  · refine le_antisymm ?_ bot_le
    exact (Multigraph.minBalancedCut_le_card_edgeCut _ (S := {0}) (by decide) (by decide)
      (by decide)).trans_eq (by simp [Finset.eq_empty_of_isEmpty])
  · refine (Multigraph.le_minBalancedCut_iff _).2 fun S hSne h1 h2 => ?_
    have hcard : #S ≤ 1 := (Finset.card_le_univ S).trans_eq (Fintype.card_fin 1)
    have hpos : 0 < #S := hSne.card_pos
    rw [Fintype.card_fin] at h2
    omega

end CslibFrontierTests.Foundations.Multigraph.CutSpace

/-! ## Consolidated tests from `Combinatorics/Multigraph/BridgeCycleRank.lean` -/

/-!
# Tests for multigraph edge-deletion components, cycle-space rank, and bridge cuts

Concrete finite-multigraph witnesses exercising `Cslib.Multigraph.treewidth_le_max_of_bridgeCut`,
`Cslib.Multigraph.IsBridgeless`, `Cslib.Multigraph.cycleRank`,
`Cslib.Multigraph.two_pow_cycleRank_mul_card_cycleSpace`,
`Cslib.Multigraph.lt_three_mul_cycleRank_of_bridgeless`, and
`Cslib.Multigraph.compOf_insert_eq_of_not_mem_compOf` (including self-loop and already-deleted edge
boundaries).
-/

namespace CslibFrontierTests.Foundations.Combinatorics.Multigraph.BridgeCycleRank

open Cslib.Multigraph

/-- On the single-edge bridge graph `K₂`, `treewidth_le_max_of_bridgeCut` applies to `{0}`. -/
example :
    let ends : Unit → Sym2 (Fin 2) := fun _ => s(0, 1)
    (toSimpleGraph ends).treewidth ≤
      max (max ((toSimpleGraph ends).induce (({0} : Finset (Fin 2)) : Set (Fin 2))).treewidth
               ((toSimpleGraph ends).induce (({0} : Finset (Fin 2))ᶜ : Set (Fin 2))).treewidth) 1 :=
  treewidth_le_max_of_bridgeCut (ends := fun _ : Unit => s((0 : Fin 2), 1)) (S := {0}) (e := ())
    (by decide)

/-- Non-simple multigraph boundary witness: on `Fin 2` with two parallel edges `s(0, 1)` and one
self-loop `s(0, 0)`, the multigraph is bridgeless (the self-loop is excluded from `edgeCut`, while
the two parallel edges give cut size `2`) and `cycleRank` counts `2` independent cycles. -/
example :
    let ends : Fin 3 → Sym2 (Fin 2) := ![s(0, 1), s(0, 1), s(0, 0)]
    IsBridgeless ends ∧
    cycleRank ends Finset.univ = 2 ∧
    2 ^ cycleRank ends Finset.univ * (cycleSpace ends Finset.univ).card =
      (cycleSpace ends ∅).card := by
  intro ends
  have hbr : IsBridgeless ends := by
    intro S hne hne_univ
    revert S hne hne_univ
    decide
  refine ⟨hbr, ?_, two_pow_cycleRank_mul_card_cycleSpace Finset.univ⟩
  have hcomp : ∀ v : Fin 2, compOf ends Finset.univ v = {v} := fun v => by
    ext w
    simp only [mem_compOf, Finset.mem_singleton]
    refine ⟨fun ⟨p⟩ => ?_, fun h => h ▸ SimpleGraph.Reachable.refl w⟩
    cases p with
    | nil => rfl
    | cons hadj _ =>
      obtain ⟨-, e, he, -⟩ := hadj
      exact False.elim (he (Finset.mem_univ e))
  have h1 : numComponents ends Finset.univ = 2 := by
    rw [numComponents, components, show compOf ends Finset.univ = fun v => {v} from funext hcomp]
    decide
  simp [cycleRank, numComponents_empty hbr.connected, h1]

/-- Boundary witness for `compOf_insert_eq_of_not_mem_compOf`: works without `e ∉ F` or `a ≠ b`,
including inserting a self-loop `s(0, 0)` or an edge already in `F`. -/
example :
    let ends : Fin 2 → Sym2 (Fin 2) := ![s(0, 0), s(0, 1)]
    compOf ends {1} 1 = compOf ends (insert 0 {1}) 1 ∧
    compOf ends {1} 1 = compOf ends (insert 1 {1}) 1 := by
  intro ends
  have hnot : (1 : Fin 2) ∉ compOf ends {1} 0 := by
    rw [mem_compOf]
    rintro ⟨p⟩
    cases p with
    | cons hadj _ =>
      obtain ⟨hne, e, heF, heends⟩ := hadj
      fin_cases e
      · rcases Sym2.eq_iff.1 heends with ⟨_, h⟩ | ⟨h, _⟩
        · exact hne h
        · exact hne h
      · exact heF (Finset.mem_singleton_self 1)
  exact ⟨(compOf_insert_eq_of_not_mem_compOf (ends := ends) (F := {1}) (e := (0 : Fin 2))
      (a := 0) (b := 0) rfl hnot).symm,
    (compOf_insert_eq_of_not_mem_compOf (ends := ends) (F := {1}) (e := (1 : Fin 2))
      (a := 0) (b := 1) rfl hnot).symm⟩

/-- On the bridgeless multigraph `K₄` (`4` vertices, `6` edges), `Finset.univ` is `1`-inseparable;
deleting all `6` edges shatters it, exercising `lt_three_mul_cycleRank_of_bridgeless` and
`two_pow_cycleRank_mul_card_cycleSpace`. -/
example :
    let ends : Fin 6 → Sym2 (Fin 4) := ![s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3)]
    (toSimpleGraph ends).IsInseparable 1 Finset.univ ∧
      1 < 3 * cycleRank ends Finset.univ ∧
      2 ^ cycleRank ends Finset.univ * (cycleSpace ends Finset.univ).card =
        (cycleSpace ends ∅).card := by
  intro ends
  have htop : toSimpleGraph ends = ⊤ := by
    ext u v
    simp only [toSimpleGraph, SimpleGraph.fromEdgeSet_adj, SimpleGraph.top_adj, Set.mem_range]
    fin_cases u <;> fin_cases v <;> decide
  have hbr : IsBridgeless ends := by
    intro S hne hne_univ
    revert S hne hne_univ
    decide
  have hW : (toSimpleGraph ends).IsInseparable 1 Finset.univ := by
    rw [htop]
    refine ⟨by decide, fun S hS => ?_⟩
    have hcard : 3 ≤ (Finset.univ \ S).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S)]
      have h4 : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
      omega
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (by omega : 0 < (Finset.univ \ S).card)
    refine ⟨v, hv, ?_⟩
    have hsub : Finset.univ \ S ⊆
        SimpleGraph.induceComp (⊤ : SimpleGraph (Fin 4)) (Finset.univ \ S) v := by
      intro w hw
      rw [SimpleGraph.mem_induceComp hv]
      refine ⟨hw, ?_⟩
      by_cases hvw : v = w
      · subst hvw; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable hvw
    rw [Finset.inter_univ]
    exact lt_of_lt_of_le (by omega) (Finset.card_le_card hsub)
  have hshat : ∀ v : Fin 4, (compOf ends Finset.univ v ∩ Finset.univ).card ≤ 2 * 1 := by
    intro v
    have hsub : compOf ends Finset.univ v ⊆ {v} := by
      intro w hw
      obtain ⟨p⟩ := mem_compOf.1 hw
      cases p with
      | nil => exact Finset.mem_singleton_self v
      | cons hadj _ =>
        obtain ⟨-, e, he, -⟩ := hadj
        exact False.elim (he (Finset.mem_univ e))
    rw [Finset.inter_univ]
    exact (Finset.card_le_card hsub).trans (by simp)
  exact ⟨hW, lt_three_mul_cycleRank_of_bridgeless hbr hW hshat,
    two_pow_cycleRank_mul_card_cycleSpace Finset.univ⟩

/-- Disconnected and empty-vertex `cycleRank` boundary witnesses: `V = Empty` has `cycleRank = 0`,
and `Fin 3` with two parallel edges `s(0, 1)` (`numComponents ends ∅ = 2`) has
`cycleRank ends {0} = 1` and `2 ^ 1 * #(cycleSpace ends {0}) = #(cycleSpace ends ∅)`. -/
example :
    let ends0 : Empty → Sym2 Empty := Empty.elim
    let ends : Fin 2 → Sym2 (Fin 3) := fun _ => s(0, 1)
    cycleRank ends0 ∅ = 0 ∧
    cycleRank ends {0} = 1 ∧
    2 ^ cycleRank ends {0} * (cycleSpace ends {0}).card = (cycleSpace ends ∅).card := by
  intro ends0 ends
  have hcomp_eq : ∀ F : Finset (Fin 2), (1 : Fin 2) ∉ F →
      numComponents ends F = 2 := fun F hF => by
    have hno2 : ∀ w : Fin 3, ¬ (graphWithout ends F).Adj 2 w := by
      rintro w ⟨_, _, -, h⟩
      fin_cases w <;> exact absurd h (by decide)
    have h2 : compOf ends F 2 = {2} := by
      ext w
      simp only [mem_compOf, Finset.mem_singleton]
      exact ⟨fun ⟨p⟩ => by cases p with | nil => rfl | cons hadj _ => exact absurd hadj (hno2 _),
        fun h => h ▸ SimpleGraph.Reachable.refl _⟩
    have hadj01 : (graphWithout ends F).Adj 0 1 := ⟨by decide, 1, hF, rfl⟩
    have h01 : compOf ends F 0 = {0, 1} := by
      ext w
      simp only [mem_compOf, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · by_contra hw
        have hw2 : w = 2 := by fin_cases w <;> simp_all
        obtain ⟨p⟩ := (hw2 ▸ h).symm
        cases p with | cons hadj _ => exact hno2 _ hadj
      · rcases h with rfl | rfl
        exacts [SimpleGraph.Reachable.refl _, hadj01.reachable]
    have h1 : compOf ends F 1 = {0, 1} :=
      (compOf_eq_of_mem (mem_compOf.2 hadj01.reachable)).trans h01
    have hcomp : compOf ends F = fun v : Fin 3 => if v = 2 then {2} else {0, 1} := by
      funext v; fin_cases v <;> simp [h01, h1, h2]
    rw [numComponents, components, hcomp]
    decide
  refine ⟨by simp [cycleRank, numComponents, components], ?_,
    two_pow_cycleRank_mul_card_cycleSpace {0}⟩
  simp [cycleRank, hcomp_eq ∅ (by decide), hcomp_eq {0} (by decide)]

/-- Infinite edge set witness: `numComponents_le_card_add_one` holds on `E = ℕ` without
`[Finite E]`. -/
example :
    let ends : ℕ → Sym2 Bool := fun _ => s(false, true)
    numComponents ends ({0, 1} : Finset ℕ) ≤ ({0, 1} : Finset ℕ).card + 1 := by
  refine numComponents_le_card_add_one (V := Bool) (E := ℕ) ?_ {0, 1}
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨false, fun v => ?_⟩
  cases v
  · exact SimpleGraph.Reachable.refl false
  · exact SimpleGraph.Adj.reachable (toSimpleGraph_adj.2 ⟨Bool.false_ne_true, 0, rfl⟩)

end CslibFrontierTests.Foundations.Combinatorics.Multigraph.BridgeCycleRank

/-! ## Consolidated tests from `Combinatorics/Multigraph/MinimumSpanningForest.lean` -/

/-!
# Tests: minimum spanning forests of multigraphs

A worked instance on three vertices with a self-loop and a pair of parallel edges, computed from
the cut and cycle properties; the empty edge set; and the comparison oracle of a weight function.
-/

namespace CslibFrontierTests.Foundations.Multigraph.MinimumSpanningForest

open Cslib Multigraph Finset

/-- Edge `0` is a self-loop at `0`; edges `1` and `2` are parallel edges joining `0` and `1`;
edge `3` joins `1` and `2`, and edge `4` joins `0` and `2`. The weight of edge `i` is `i`, so the
self-loop is the lightest edge. -/
private def multi : Fin 5 → Sym2 (Fin 3)
  | 0 => s(0, 0)
  | 1 => s(0, 1)
  | 2 => s(0, 1)
  | 3 => s(1, 2)
  | 4 => s(0, 2)

private def weight : Fin 5 → ℕ := Fin.val

private theorem weight_injective : Function.Injective weight := Fin.val_injective

/-- The lightest edge leaving `{0}` is edge `1`: the self-loop at `0` does not leave it. -/
private theorem one_mem : (1 : Fin 5) ∈ msf multi weight univ := by
  refine mem_msf_of_mem_edgeCut (P := ((({0} : Finset (Fin 3))) : Set (Fin 3))) weight
    (mem_univ _) ?_ ?_ <;> rw [← coe_edgeCut_eq_toGraph_edgeCut]
  · decide
  · intro f _ hf
    revert f
    decide

/-- The lightest edge leaving `{2}` is edge `3`. -/
private theorem three_mem : (3 : Fin 5) ∈ msf multi weight univ := by
  refine mem_msf_of_mem_edgeCut (P := ((({2} : Finset (Fin 3))) : Set (Fin 3))) weight
    (mem_univ _) ?_ ?_ <;> rw [← coe_edgeCut_eq_toGraph_edgeCut]
  · decide
  · intro f _ hf
    revert f
    decide

/-- The minimum spanning forest drops the self-loop, the heavier parallel edge, and the heaviest
edge of the triangle. -/
example : msf multi weight univ = {1, 3} := by
  have h01 : Joins multi {f | f ∈ (univ : Finset (Fin 5)) ∧ weight f < weight 2} 0 1 := by
    refine Joins.of_mem (e := 1) ?_ rfl
    simp [weight]
  have h02 : Joins multi {f | f ∈ (univ : Finset (Fin 5)) ∧ weight f < weight 4} 0 2 := by
    refine (Joins.of_mem (ends := multi) (e := 1) ?_ rfl).trans
      (Joins.of_mem (e := 3) ?_ rfl) <;> simp [weight]
  ext e
  fin_cases e
  · simpa using notMem_msf_of_isDiag (S := univ) weight (e := (0 : Fin 5)) (by decide)
  · simpa using one_mem
  · simpa using notMem_msf_of_joins (ends := multi) (S := univ) (e := 2) weight
      (by rintro f ⟨hf, -⟩; exact hf) (by rintro f ⟨-, hf⟩; exact hf) rfl h01
  · simpa using three_mem
  · simpa using notMem_msf_of_joins (ends := multi) (S := univ) (e := 4) weight
      (by rintro f ⟨hf, -⟩; exact hf) (by rintro f ⟨-, hf⟩; exact hf) rfl h02

/-- `msf` of the instance is a spanning forest, with at most `3 - 1` edges. -/
example : IsSpanningForest multi univ (msf multi weight univ) :=
  isSpanningForest_msf weight weight_injective

example : #(msf multi weight univ) ≤ 2 :=
  (card_msf_le (X := univ) weight weight_injective fun _ _ _ _ => mem_univ _).trans (by simp)

/-- The parallel edges `1` and `2` join `0` and `1`, and so does either one alone; the self-loop
joins nothing new. -/
example : Joins multi {2} 0 1 := Joins.of_mem rfl rfl

example : ¬Joins multi {0} 0 1 := by
  rw [joins_iff_reachable]
  rintro ⟨p⟩
  cases p with
  | cons hadj _ =>
    obtain ⟨hne, ⟨e, he⟩, hends⟩ := toSimpleGraph_adj.1 hadj
    obtain rfl := Set.mem_singleton_iff.1 he
    exact hne (Sym2.congr_right.1 (show s(0, 0) = s((0 : Fin 3), _) from hends))

/-- The empty set of edges has an empty minimum spanning forest. -/
example : msf multi weight ∅ = ∅ :=
  subset_empty.1 (msf_subset weight)

/-- The comparison oracle of the weights answers `1 ≤ 3` with `true`. -/
example : Query.LEQuery.keyOracle weight (.le 1 3) = true := by
  simp [weight]

end CslibFrontierTests.Foundations.Multigraph.MinimumSpanningForest
