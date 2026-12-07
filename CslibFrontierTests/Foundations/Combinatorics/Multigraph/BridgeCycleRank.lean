/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.Multigraph.BridgeCycleRank
import Mathlib.Data.Fin.VecNotation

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
  refine ⟨hbr, ?_, two_pow_cycleRank_mul_card_cycleSpace hbr.connected Finset.univ⟩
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
  simp [cycleRank, h1]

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
    two_pow_cycleRank_mul_card_cycleSpace hbr.connected Finset.univ⟩

end CslibFrontierTests.Foundations.Combinatorics.Multigraph.BridgeCycleRank
