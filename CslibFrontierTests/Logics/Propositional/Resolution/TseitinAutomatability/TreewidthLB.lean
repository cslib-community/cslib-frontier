/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Bounds
import CslibFrontier.Logics.Propositional.Resolution.TseitinAutomatability.TreewidthLB
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for treewidth lower bounds for Resolution on Tseitin formulas

Concrete finite-multigraph witnesses exercising `Cslib.Multigraph.subgraphEnds`,
`Cslib.Multigraph.subgraphEnds_map`, `treewidth_le_four_mul_of_refutableInWidth`,
`treewidth_le_of_refutableInSpace`, `refutableInSize_of_subgraph`,
`regularRefutableInSize_of_subgraph`, and `two_pow_treewidth_le_of_regularRefutableInSize`
on complete graphs (`K₄`, `K₁₄` with parallel edge and self-loop, and `K₂₆`) where every claimed
lower bound is strictly non-trivial.
-/

namespace CslibFrontierTests.Logics.Propositional.Resolution.TseitinAutomatability.TreewidthLB

open Cslib.Logic.PL Cslib.Logic.PL.Tseitin Cslib.Multigraph

/-- On `K₄` (`tw = 3`, `Δ = 3`), both width-`0` and clause-space-`0` Resolution refutations are
ruled out by `treewidth_le_four_mul_of_refutableInWidth` and `treewidth_le_of_refutableInSpace`. -/
example (χ : Fin 4 → Bool) :
    let ends : Fin 6 → Sym2 (Fin 4) := ![s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3)]
    ¬ (CNF.tseitinFormula ends χ).RefutableInWidth 0 ∧
    ¬ (CNF.tseitinFormula ends χ).RefutableInSpace 0 := by
  intro ends
  have htop : toSimpleGraph ends = ⊤ := by
    ext u v
    simp only [toSimpleGraph, SimpleGraph.fromEdgeSet_adj, SimpleGraph.top_adj, Set.mem_range]
    fin_cases u <;> fin_cases v <;> decide
  have hconn : (toSimpleGraph ends).Connected := htop ▸ SimpleGraph.connected_top
  have htw : (toSimpleGraph ends).treewidth = 3 := by
    rw [htop, SimpleGraph.treewidth_top]
    decide
  have hΔ : ∀ v : Fin 4, (incidence ends v).card ≤ 3 := by decide
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hle := treewidth_le_four_mul_of_refutableInWidth hconn h
    rw [htw] at hle
    omega
  · have hle := treewidth_le_of_refutableInSpace hconn hΔ h
    rw [htw] at hle
    omega

/-- Concrete `K₃` subgraph of `K₄`: `subgraphEnds_map` recovers original endpoints, and both
general and regular subgraph monotonicity restrict refutations onto the triangle without requiring
an external `parityOn` hypothesis. -/
example (s : ℕ)
    (hgen : (CNF.tseitinFormula
      (![s((0 : Fin 4), 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3)] : Fin 6 → Sym2 (Fin 4))
      (fun v => v == 0)).RefutableInSize s)
    (hreg : (CNF.tseitinFormula
      (![s((0 : Fin 4), 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3)] : Fin 6 → Sym2 (Fin 4))
      (fun v => v == 0)).RegularRefutableInSize s) :
    let ends : Fin 6 → Sym2 (Fin 4) := ![s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3)]
    let S : Finset (Fin 4) := {0, 1, 2}
    let ES : Finset (Fin 6) := {0, 1, 3}
    let hES : ∀ e ∈ ES, ∀ v : Fin 4, v ∈ ends e → v ∈ S := by decide
    (subgraphEnds hES ⟨0, by decide⟩).map Subtype.val = s(0, 1) ∧
    (∃ χS, Cslib.parityOn Finset.univ χS = true ∧
      (CNF.tseitinFormula (subgraphEnds hES) χS).RefutableInSize s) ∧
    (∃ χS, Cslib.parityOn Finset.univ χS = true ∧
      (CNF.tseitinFormula (subgraphEnds hES) χS).RegularRefutableInSize s) := by
  intro ends S ES hES
  have htop : toSimpleGraph ends = ⊤ := by
    ext u v
    simp only [toSimpleGraph, SimpleGraph.fromEdgeSet_adj, SimpleGraph.top_adj, Set.mem_range]
    fin_cases u <;> fin_cases v <;> decide
  have hconn : (toSimpleGraph ends).Connected := htop ▸ SimpleGraph.connected_top
  exact ⟨by simpa [ends] using subgraphEnds_map hES ⟨0, by decide⟩,
    refutableInSize_of_subgraph hconn (by decide) hES hgen,
    regularRefutableInSize_of_subgraph hconn (by decide) hES hreg⟩

/-- Non-trivial regular Resolution lower bound on `K₂₆` (`tw = 25`): width `≤ 6` is impossible and
every regular Resolution refutation has size at least `2 ^ ((25 - 1) / 12) = 4`. -/
example (χ : Fin 26 → Bool) :
    let ends : {p : Fin 26 × Fin 26 // p.1 < p.2} → Sym2 (Fin 26) := fun e => s(e.val.1, e.val.2)
    ¬ (CNF.tseitinFormula ends χ).RefutableInWidth 6 ∧
    ∀ s, (CNF.tseitinFormula ends χ).RegularRefutableInSize s → 4 ≤ s := by
  intro ends
  have htop : toSimpleGraph ends = ⊤ := by
    ext u v
    simp only [toSimpleGraph, SimpleGraph.fromEdgeSet_adj, SimpleGraph.top_adj, Set.mem_range]
    refine ⟨fun h => h.2, fun hne => ⟨?_, hne⟩⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨⟨(u, v), h⟩, rfl⟩
    · exact ⟨⟨(v, u), h⟩, Sym2.eq_swap⟩
  have hconn : (toSimpleGraph ends).Connected := htop ▸ SimpleGraph.connected_top
  have htw : (toSimpleGraph ends).treewidth = 25 := by
    rw [htop, SimpleGraph.treewidth_top]
    decide
  refine ⟨fun h => ?_, fun s hs => ?_⟩
  · have hle := treewidth_le_four_mul_of_refutableInWidth hconn h
    rw [htw] at hle
    omega
  · have hle := two_pow_treewidth_le_of_regularRefutableInSize hconn hs
    rw [htw] at hle
    exact le_trans (by decide) hle

/-- Non-simple multigraph boundary witness: `K₁₄` augmented with an extra parallel edge `s(0, 1)`
and a self-loop `s(0, 0)` still has `tw = 13`, forcing width `≥ 4` and regular Resolution size
`≥ 2 ^ ((13 - 1) / 12) = 2`. -/
example (χ : Fin 14 → Bool) :
    let ends : Option (Option {p : Fin 14 × Fin 14 // p.1 < p.2}) → Sym2 (Fin 14) := fun
      | none => s(0, 0)
      | some none => s(0, 1)
      | some (some e) => s(e.val.1, e.val.2)
    ¬ (CNF.tseitinFormula ends χ).RefutableInWidth 3 ∧
    ∀ s, (CNF.tseitinFormula ends χ).RegularRefutableInSize s → 2 ≤ s := by
  intro ends
  have htop : toSimpleGraph ends = ⊤ := by
    ext u v
    simp only [toSimpleGraph, SimpleGraph.fromEdgeSet_adj, SimpleGraph.top_adj, Set.mem_range]
    refine ⟨fun h => h.2, fun hne => ⟨?_, hne⟩⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨some (some ⟨(u, v), h⟩), rfl⟩
    · exact ⟨some (some ⟨(v, u), h⟩), Sym2.eq_swap⟩
  have hconn : (toSimpleGraph ends).Connected := htop ▸ SimpleGraph.connected_top
  have htw : (toSimpleGraph ends).treewidth = 13 := by
    rw [htop, SimpleGraph.treewidth_top]
    decide
  refine ⟨fun h => ?_, fun s hs => ?_⟩
  · have hle := treewidth_le_four_mul_of_refutableInWidth hconn h
    rw [htw] at hle
    omega
  · have hle := two_pow_treewidth_le_of_regularRefutableInSize hconn hs
    rw [htw] at hle
    exact le_trans (by decide) hle

end CslibFrontierTests.Logics.Propositional.Resolution.TseitinAutomatability.TreewidthLB
