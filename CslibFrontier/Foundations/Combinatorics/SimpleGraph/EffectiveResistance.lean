/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate (Mathlib, electrical networks on simple graphs)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.WeightedEffectiveResistance
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Effective resistance of a unit-resistor network

Replace each edge of a finite connected simple graph by a one-ohm resistor. The graph Laplacian
maps voltages to net currents: `(L *ᵥ φ) x` is the sum of the currents `φ x - φ y` over the
neighbors `y` of `x`. Effective resistance is the voltage drop from the source to the sink when
one ampere enters the source and leaves the sink. If the terminals coincide, the currents cancel.

## Main definitions

* `Cslib.ForMathlib.SimpleGraph.effectiveResistance`: the voltage drop for unit current.

## Main results

* `Cslib.ForMathlib.SimpleGraph.effectiveResistance_eq_voltage`: any unit-current solution gives
  the same voltage drop.
* `Cslib.ForMathlib.SimpleGraph.effectiveResistance_le_one_of_adj`: the resistance across an edge
  is at most one ohm.

## References

* [A. K. Chandra, P. Raghavan, W. L. Ruzzo, R. Smolensky, P. Tiwari,
  *The Electrical Resistance of a Graph Captures its Commute and Cover Times*][ChandraEtAl1996],
  §2.
-/

public section

open Matrix Cslib.ForMathlib.Matrix

namespace Cslib.ForMathlib.SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] in
/-- The real adjacency matrix of a simple graph has nonnegative entries. -/
theorem adjMatrix_nonneg (x y : V) : 0 ≤ G.adjMatrix ℝ x y := by
  rw [_root_.SimpleGraph.adjMatrix_apply]
  exact ite_nonneg zero_le_one le_rfl

omit [Fintype V] [DecidableEq V] in
/-- In a connected simple graph, positive entries of the adjacency matrix connect every pair. -/
theorem adjMatrix_pos_reachable (hG : G.Connected) (x y : V) :
    Relation.ReflTransGen (fun s t ↦ 0 < G.adjMatrix ℝ s t) x y :=
  Relation.ReflTransGen.mono (fun s t hst ↦ by simp [hst]) x y
    ((_root_.SimpleGraph.reachable_iff_reflTransGen x y).mp (hG x y))

private theorem adjMatrix_laplacian_eq_lapMatrix : (G.adjMatrix ℝ).laplacian = G.lapMatrix ℝ := by
  ext x y
  simp only [Matrix.laplacian_apply, _root_.SimpleGraph.lapMatrix, _root_.SimpleGraph.degMatrix,
    Matrix.sub_apply, diagonal_apply, G.degree_eq_sum_if_adj (R := ℝ) x,
    _root_.SimpleGraph.adjMatrix_apply]

/-- Effective resistance (in ohms) of a finite connected simple graph with unit resistors.
It is the voltage at `u` minus the voltage at `v` for a solution with net current `+1` at `u`
and `-1` at `v`. The choice of solution does not affect the difference. -/
noncomputable def effectiveResistance (hG : G.Connected) (u v : V) : ℝ :=
  weightedEffectiveResistance G.isSymm_adjMatrix adjMatrix_nonneg (adjMatrix_pos_reachable hG) u v

/-- Unit-resistor effective resistance is weighted effective resistance for the adjacency matrix. -/
theorem effectiveResistance_eq_weightedEffectiveResistance (hG : G.Connected) (u v : V)
    {h_nonneg : ∀ x y, 0 ≤ G.adjMatrix ℝ x y}
    {h_conn : ∀ x y, Relation.ReflTransGen (fun s t ↦ 0 < G.adjMatrix ℝ s t) x y} :
    effectiveResistance hG u v =
      weightedEffectiveResistance G.isSymm_adjMatrix h_nonneg h_conn u v := by
  rw [effectiveResistance]

/-- Any solution of the unit-current Laplacian equation computes the effective resistance. -/
theorem effectiveResistance_eq_voltage (hG : G.Connected) {u v : V} {φ : V → ℝ}
    (hφ : G.lapMatrix ℝ *ᵥ φ = Pi.single u 1 - Pi.single v 1) :
    effectiveResistance hG u v = φ u - φ v := by
  rw [← adjMatrix_laplacian_eq_lapMatrix] at hφ
  exact weightedEffectiveResistance_eq_voltage G.isSymm_adjMatrix adjMatrix_nonneg
    (adjMatrix_pos_reachable hG) hφ

/-- The resistance between a vertex and itself vanishes. -/
@[simp] theorem effectiveResistance_self (hG : G.Connected) (u : V) :
    effectiveResistance hG u u = 0 :=
  weightedEffectiveResistance_self G.isSymm_adjMatrix adjMatrix_nonneg
    (adjMatrix_pos_reachable hG) u

/-- Effective resistance is nonnegative, since it is the dissipated power at unit current. -/
theorem effectiveResistance_nonneg (hG : G.Connected) (u v : V) :
    0 ≤ effectiveResistance hG u v :=
  weightedEffectiveResistance_nonneg G.isSymm_adjMatrix adjMatrix_nonneg
    (adjMatrix_pos_reachable hG) u v

/-- The direct unit resistor bounds the effective resistance between adjacent vertices. -/
theorem effectiveResistance_le_one_of_adj (hG : G.Connected) {u v : V} (huv : G.Adj u v) :
    effectiveResistance hG u v ≤ 1 := by
  have hp : 0 < G.adjMatrix ℝ u v := by simp [huv]
  simpa only [effectiveResistance, _root_.SimpleGraph.adjMatrix_apply, ite_eq_left huv, inv_one]
    using weightedEffectiveResistance_le_inv_of_pos G.isSymm_adjMatrix adjMatrix_nonneg
      (adjMatrix_pos_reachable hG) hp

end Cslib.ForMathlib.SimpleGraph
