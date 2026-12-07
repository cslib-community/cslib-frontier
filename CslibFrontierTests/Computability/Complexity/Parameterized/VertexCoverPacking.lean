/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Parameterized.VertexCoverPacking

/-! # Tests for `CslibFrontier.Computability.Complexity.Parameterized.VertexCoverPacking` -/

public section

namespace CslibFrontierTests.Computability.Complexity.Parameterized.VertexCoverPacking

open Cslib.Complexity Turing.MultiTapeTM

/-- Complete graph `K₃` with independent-set target `2`: a concrete NO-instance on `3` vertices. -/
def k3No : IndependentSetInstance :=
  ⟨⟨[0, 1, 2], [(0, 1), (1, 2), (0, 2)]⟩, 2⟩

/-- Path graph `P₃` (`0 - 1 - 2`) with independent-set target `2`: a concrete YES-instance on `3`
vertices (`{0, 2}` is independent), `indepSetEquiv`-equivalent to `k3No`. -/
def p3Yes : IndependentSetInstance :=
  ⟨⟨[0, 1, 2], [(0, 1), (1, 2)]⟩, 2⟩

/-- Concrete nontrivial 4-instance (`2 × 2` grid) positive and negative packing tests into both
`IndependentSet` and `VertexCover`: `[k3No, k3No, p3Yes, k3No]` packs into a YES instance, whereas
`[k3No, k3No, k3No, k3No]` packs into a NO instance. -/
example :
    indepSetEquiv (k3No, p3Yes) = true ∧
    packIndependentSet [k3No, k3No, p3Yes, k3No] ∈ IndependentSet ∧
    packVertexCover [k3No, k3No, p3Yes, k3No] ∈ VertexCover ∧
    packVertexCover [k3No, k3No, k3No, k3No] ∉ VertexCover := by
  have hk3 : k3No ∉ IndependentSet := by
    rw [mem_IndependentSet_iff]
    rintro ⟨S, hSV, hInd, hcard⟩
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1 (show 1 < S.card from hcard.symm ▸ by decide)
    have hu' : u = 0 ∨ u = 1 ∨ u = 2 := by simpa [k3No] using hSV u hu
    have hv' : v = 0 ∨ v = 1 ∨ v = 2 := by simpa [k3No] using hSV v hv
    have hadj : k3No.graph.toSimpleGraph.Adj u v := by
      rw [Graph.toSimpleGraph_adj]
      rcases hu' with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl <;> simp_all [k3No]
    exact hInd hu hv huv hadj
  have hp3 : p3Yes ∈ IndependentSet := by
    rw [mem_IndependentSet_iff]
    refine ⟨{0, 2}, fun v hv => by simp [p3Yes] at hv ⊢; omega, fun u hu v hv huv => ?_, by decide⟩
    dsimp only; rw [Graph.toSimpleGraph_adj]
    have hu' : u = 0 ∨ u = 2 := by simpa using hu
    have hv' : v = 0 ∨ v = 2 := by simpa using hv
    rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl <;> simp_all [p3Yes]
  have heq : indepSetEquiv (k3No, p3Yes) = true := indepSetEquiv_eq_true_iff.2 (by decide)
  have heq_kk : indepSetEquiv (k3No, k3No) = true := indepSetEquiv_eq_true_iff.2 (by decide)
  have heq_pp : indepSetEquiv (p3Yes, p3Yes) = true := indepSetEquiv_eq_true_iff.2 (by decide)
  have heq_pk : indepSetEquiv (p3Yes, k3No) = true := indepSetEquiv_eq_true_iff.2 (by decide)
  have hrelYes : ∀ x ∈ [k3No, k3No, p3Yes, k3No], ∀ y ∈ [k3No, k3No, p3Yes, k3No],
      indepSetEquiv (x, y) = true := by
    intro x hx y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      assumption
  have hrelNo : ∀ x ∈ [k3No, k3No, k3No, k3No], ∀ y ∈ [k3No, k3No, k3No, k3No],
      indepSetEquiv (x, y) = true := by
    intro x hx y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      exact heq_kk
  refine ⟨heq, ?_, ?_, ?_⟩
  · exact (packIndependentSet_mem_iff (by simp) hrelYes).2 ⟨p3Yes, by simp, hp3⟩
  · exact (packVertexCover_mem_iff (by simp) hrelYes).2 ⟨p3Yes, by simp, hp3⟩
  · rw [packVertexCover_mem_iff (by simp) hrelNo]
    rintro ⟨x, hx, hxI⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact hk3 hxI

/-- Concrete instantiation of the matching `O(|V| ^ 2)` compression/oracle-protocol upper bounds,
the `O(k ^ 6)` Buss kernel witness, and the contrapositive `O(|V| ^ (3/2))` and `O(k ^ (3/2))`
sparsification/kernelization impossibility under `¬ coNP ⊆ NP/poly`. -/
example (hsep : ¬ coNP encBits ⊆ NPPoly encBits) :
    HasExpCompression encVertexCoverInstance (fun x => x.graph.distinctVertices.length)
      VertexCover 2 ∧
    HasExpOracleProtocol encVertexCoverInstance (fun x => x.graph.distinctVertices.length)
      VertexCover 2 ∧
    HasExpKernel encVertexCoverInstance (fun x => x.k) VertexCover 6 ∧
    ¬ HasExpCompression encVertexCoverInstance (fun x => x.graph.distinctVertices.length)
      VertexCover (3 / 2) ∧
    ¬ HasExpOracleProtocol encVertexCoverInstance (fun x => x.k) VertexCover (3 / 2) ∧
    ¬ HasExpKernel encVertexCoverInstance (fun x => x.k) VertexCover (3 / 2) :=
  ⟨VertexCover_hasExpCompression_two, VertexCover_hasExpOracleProtocol_two,
    VertexCover_hasExpKernel_six,
    fun h => hsep (coNP_subset_NPPoly_of_expCompression_VertexCover_vertices (by norm_num) h _),
    fun h => hsep (coNP_subset_NPPoly_of_expOracleProtocol_VertexCover_param (by norm_num) h _),
    fun h => hsep (coNP_subset_NPPoly_of_expKernel_VertexCover_param (by norm_num) h _)⟩

end CslibFrontierTests.Computability.Complexity.Parameterized.VertexCoverPacking
