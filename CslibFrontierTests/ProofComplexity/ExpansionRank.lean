/-
Copyright (c) 2026 Josh Liebow-Feeser, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser, Olivia Daniels
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.ConnectedSetCount
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.ExpansionRank

/-!
# Tests: the rank of the expansion pseudo-reduction operator

In the empty graph no two vertices induce a connected subgraph, as the count of connected sets in
a graph of maximum degree `0` shows. For the clause `¬x₀ ∨ ¬x₁`, with each variable its own right
cluster, the left graph has degree `0` by the degree bound, the cluster of `x₀` is
boundary-avoiding, and Theorem 5.4 with `k = 1` gives rank at least `3 / 2`, so at least `2`, on
the functions of degree at most `1`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.ProofComplexity.ExpansionRank

open Finset Cslib.BitString Cslib.Logic.PL.PC Module

/-! ### Connected sets -/

/-- In the empty graph on three vertices, `{0, 1}` does not induce a connected subgraph. -/
example : ¬((⊥ : SimpleGraph (Fin 3)).induce ((({0, 1} : Finset (Fin 3))) : Set (Fin 3))).Connected
    := by
  intro h
  have := (⊥ : SimpleGraph (Fin 3)).card_le_of_forall_connected_induce_mem (κ := 0) (by simp)
    (r := 0) (j := 2) (𝒮 := {{0, 1}}) fun S hS => by
      rw [mem_singleton.1 hS]
      exact ⟨by decide, by simp, h⟩
  simp at this

/-! ### One clause -/

/-- The clause `¬x₀ ∨ ¬x₁` as the monomial `x₀ x₁`, with each variable its own right cluster and
the one left vertex adjacent to both. -/
private def clause : ClusteredAxioms ℚ (Fin 2) (Fin 1) (Fin 2) where
  axioms _ := {monomial ℚ univ}
  background := ∅
  cluster := id
  nbrs _ := univ

private theorem boundary_zero : clause.boundary {0} = univ := by
  ext v
  simp only [ClusteredAxioms.boundary, Cslib.Bipartite.mem_uniqueNeighbors_iff,
    ClusteredAxioms.adj_iff, mem_singleton, mem_univ, iff_true]
  exact ⟨0, rfl, mem_univ v, fun w' hw' _ => hw'⟩

private theorem subsets_fin_one (J : Finset (Fin 1)) : J = ∅ ∨ J = {0} := by
  revert J
  decide

private theorem expander : clause.IsBoundaryExpander 3 2 := by
  intro J _
  rcases subsets_fin_one J with rfl | rfl
  · simp
  · rw [boundary_zero]
    norm_num

/-- The left graph of one clause has maximum degree at most `2 (1 - 1) = 0`. -/
private theorem degree_le (u : Fin 1) : clause.leftGraph.degree u ≤ 0 :=
  (clause.degree_leftGraph_le (ΔL := 2) (ΔR := 1) (fun _ => by simp [clause])
    (fun _ => (card_le_univ _).trans (by simp)) u).trans (by norm_num)

/-- The cluster of `x₀` is `3`-boundary-avoiding: the clause has both clusters on its boundary. -/
example : clause.IsBoundaryAvoiding 3 {0} := by
  intro J hJ _ hsub
  rcases subsets_fin_one J with rfl | rfl
  · exact not_nonempty_empty hJ
  · rw [boundary_zero] at hsub
    exact absurd (hsub (mem_univ 1)) (by decide)

/-- Modulo the zero ideal every monomial is standard. -/
private theorem isStandard_bot (S : Finset (Fin 2)) :
    IsStandard (AdmissibleOrder.graded (Fin 2)) (⊥ : Ideal ((Fin 2 → Bool) → ℚ)) S := by
  intro g hg hlead
  rw [Ideal.mem_bot] at hg
  subst hg
  exact hlead.1 (by simp)

/-- **Theorem 5.4** with `k = 1`, `D = 1`, `κ = 0`, `m = 1`, `n = 2`, `c = 2`: the rank on the
functions of degree at most `1` is at least `(1 - (1 / 2) ^ 2) C(2, 1) = 3 / 2`, so at least `2`. -/
example : 1 < finrank ℚ (LinearMap.range
    (clause.expansionOperator (AdmissibleOrder.graded (Fin 2)) 3 2 ∘ₗ
      Submodule.inclusion (lowDegree_mono (show 1 ≤ 2 by norm_num)))) := by
  have h := clause.le_finrank_range_expansionOperator (AdmissibleOrder.graded (Fin 2)) expander
    (K := 2) (k := 1) (D := 1) (κ := 0)
    (fun v => card_pos.2 ⟨v, ClusteredAxioms.mem_vars.2 rfl⟩)
    (fun S _ => by simpa [clause, Ideal.span_empty] using isStandard_bot S)
    degree_le le_rfl (by norm_num) (by simp) (by simp)
  have h' : (1 : ℝ) < finrank ℚ (LinearMap.range
      (clause.expansionOperator (AdmissibleOrder.graded (Fin 2)) 3 2 ∘ₗ
        Submodule.inclusion (lowDegree_mono (show 1 ≤ 2 by norm_num)))) := by
    refine lt_of_lt_of_le ?_ h
    norm_num [Real.rpow_two]
  exact_mod_cast h'

end CslibFrontierTests.ProofComplexity.ExpansionRank
