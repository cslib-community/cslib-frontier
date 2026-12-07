/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Bounds
import CslibFrontier.Logics.Propositional.Resolution.TseitinAutomatability.Inseparable
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for treewidth inseparability, bridge cuts, and multigraph cycle-space rank

Concrete finite-graph witnesses exercising `SimpleGraph.IsInseparable`,
`SimpleGraph.exists_isInseparable_of_lt_treewidth`,
`Cslib.Multigraph.treewidth_le_max_of_bridgeCut`,
`Cslib.Multigraph.lt_three_mul_cycleRank_of_bridgeless`, and
`Cslib.Multigraph.two_pow_cycleRank_mul_card_cycleSpace`, including a non-simple multigraph
witness with parallel edges and a self-loop.
-/

namespace CslibFrontierTests.Logics.Propositional.Resolution.TseitinAutomatability.Inseparable

open Cslib.Multigraph

/-- On the empty graph on `Fin 4`, `Finset.univ` is not `1`-inseparable. -/
example : ¬ (⊥ : SimpleGraph (Fin 4)).IsInseparable 1 Finset.univ := by
  rintro ⟨-, h⟩
  obtain ⟨v, hv, hvbig⟩ := h ∅ (by simp)
  have hsub : SimpleGraph.induceComp (⊥ : SimpleGraph (Fin 4)) (Finset.univ \ ∅) v ⊆ {v} := by
    intro w hw
    obtain ⟨_, ⟨p⟩⟩ := (SimpleGraph.mem_induceComp hv).1 hw
    cases p with
    | nil => exact Finset.mem_singleton_self v
    | cons hadj _ => exact False.elim hadj
  have hle : (SimpleGraph.induceComp (⊥ : SimpleGraph (Fin 4)) (Finset.univ \ ∅) v ∩
      Finset.univ).card ≤ 1 := by
    rw [Finset.inter_univ]
    exact (Finset.card_le_card hsub).trans (by simp)
  omega

/-- Concrete `K₆` witness (`tw = 5 > 4`): `exists_isInseparable_of_lt_treewidth` yields a
`1`-inseparable set of size `4` in `⊤ : SimpleGraph (Fin 6)`. -/
example : ∃ W : Finset (Fin 6), (⊤ : SimpleGraph (Fin 6)).IsInseparable 1 W := by
  have htw : 4 < (⊤ : SimpleGraph (Fin 6)).treewidth := by
    rw [SimpleGraph.treewidth_top]
    decide
  exact SimpleGraph.exists_isInseparable_of_lt_treewidth (k := 1) htw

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

end CslibFrontierTests.Logics.Propositional.Resolution.TseitinAutomatability.Inseparable
