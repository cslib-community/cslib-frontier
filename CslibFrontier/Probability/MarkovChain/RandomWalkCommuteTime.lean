/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.MarkovChain.RandomWalk
public import CslibFrontier.Probability.MarkovChain.WeightedCommuteTime

/-!
# Commute time for a simple random walk

The weighted commute-time identity specializes to the simple random walk by taking the adjacency
matrix as the weight matrix. Its positive entries are exactly the graph edges, and its total
entry weight is twice the number of edges.

## Main results

* `hittingTime_add_hittingTime_randomWalk_eq_weightedEffectiveResistance`:
  the sum of opposite hitting times is twice the edge count times the adjacency-matrix resistance.
-/

public section

open Finset SimpleGraph Cslib.ForMathlib.Matrix
open scoped ENNReal

namespace Cslib.Probability.MarkovChain

/-- For the simple random walk on a connected graph, the sum of the two opposite expected hitting
times is twice the number of edges times the effective resistance of the adjacency matrix. -/
theorem hittingTime_add_hittingTime_randomWalk_eq_weightedEffectiveResistance
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (u v : V) :
    let h_nonneg (x y : V) : 0 ≤ G.adjMatrix ℝ x y := by
      rw [adjMatrix_apply]
      exact ite_nonneg zero_le_one le_rfl
    let h_conn (x y : V) : Relation.ReflTransGen (fun s t ↦ 0 < G.adjMatrix ℝ s t) x y :=
      Relation.ReflTransGen.mono (fun s t hst ↦ by simp [hst]) x y
        ((reachable_iff_reflTransGen x y).mp (hG x y))
    hittingTime (randomWalk G) v u + hittingTime (randomWalk G) u v =
      ENNReal.ofReal (2 * (#G.edgeFinset : ℝ) *
        weightedEffectiveResistance (G.isSymm_adjMatrix) h_nonneg h_conn u v) := by
  intro h_nonneg h_conn
  have htotal : (∑ x, ∑ y, G.adjMatrix ℝ x y) = 2 * (#G.edgeFinset : ℝ) := by
    have hrow (x : V) : (∑ y, G.adjMatrix ℝ x y) = G.degree x := by
      simpa only [Matrix.mulVec, dotProduct, Function.const_apply, mul_one] using
        (G.adjMatrix_mulVec_const_apply (α := ℝ) (a := 1) (v := x))
    simp only [hrow]
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  simpa only [ofSymmetricWeights_adjMatrix_eq_randomWalk, htotal] using
    hittingTime_add_hittingTime_ofSymmetricWeights (G.isSymm_adjMatrix) h_nonneg h_conn u v

end Cslib.Probability.MarkovChain
