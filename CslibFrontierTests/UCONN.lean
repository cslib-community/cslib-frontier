/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Problems.Bipartite.LogSpace
import CslibFrontier.Computability.Complexity.Problems.UCONN
import CslibFrontier.Computability.Complexity.Problems.UDistance.Completeness

/-! Undirected connectivity (`UCONN`) and bounded undirected distance (`UDistance`) boundary,
reduction, and encoding-layout tests. -/

set_option linter.privateModule false

namespace CslibFrontierTests.UCONN

open Cslib Cslib.Complexity Cslib.Complexity.UCONN Turing.MultiTapeTM

private def edge : UGraphInstance where
  n := 2
  adj a b := decide (a ≠ b)
  symm a b := by simp [ne_comm]
  loopless a := by simp

private def isolated : UGraphInstance where
  n := 2
  adj _ _ := false
  symm _ _ := rfl
  loopless _ := rfl

private theorem edge_mem : edge ∈ UCONN := by
  have h : edge.graph.Adj ⟨0, by decide⟩ ⟨1, by decide⟩ := by
    change decide ((0 : Fin 2) ≠ 1) = true; decide
  intro a b
  have hr : ∀ v : Fin edge.n, edge.graph.Reachable ⟨0, by decide⟩ v
    | ⟨0, _⟩ => .rfl
    | ⟨1, _⟩ => h.reachable
  exact (hr a).symm.trans (hr b)

private theorem isolated_notMem : isolated ∉ UCONN := by
  intro h
  obtain ⟨p⟩ := h (0 : Fin 2) (1 : Fin 2)
  cases p with
  | cons hadj _ => exact Bool.false_ne_true ((UGraphInstance.graph_adj isolated).1 hadj)

example : edge ∈ UCONN ∧ isolated ∉ UCONN ∧ Bipartite.empty ∈ UCONN ∧
    (chainInstance edge).n = 6 ∧
    chainInstance edge ∈ USTCON ∧ chainInstance isolated ∉ USTCON ∧
    chainInstance Bipartite.empty ∈ USTCON :=
  ⟨edge_mem, isolated_notMem, fun a => a.elim0, rfl,
    (chainInstance_mem_iff edge).2 edge_mem,
    fun h => isolated_notMem ((chainInstance_mem_iff isolated).1 h),
    (chainInstance_mem_iff _).2 fun a => a.elim0⟩

example : copyVertex 3 1 2 = 7 ∧ copy 3 7 = 1 ∧ vert 3 7 = 2 := by decide

-- `encUDistance` layout matches `encBoundedSTCON`.
example (I : UDistanceInstance) (J : STCONInstance) :
    encUDistance I = delimit (encUSTCON I.graph) ++ encNat I.bound ∧
    encBoundedSTCON I.toBoundedSTCON = encUDistance I ∧
    J.distanceInstance.bound = J.n :=
  ⟨rfl, rfl, rfl⟩

example (K : ℕ) :
    (⟨USTCONInstance.edgeTwo, 1⟩ : UDistanceInstance) ∈ UDistanceEq ∧
    (⟨USTCONInstance.edgeTwo, 2⟩ : UDistanceInstance) ∈ UDistanceAtMost ∧
    (⟨USTCONInstance.edgeTwo, 2⟩ : UDistanceInstance) ∉ UDistanceEq ∧
    (⟨USTCONInstance.edgeTwo, 0⟩ : UDistanceInstance) ∉ UDistanceAtMost ∧
    (⟨USTCONInstance.emptyTwo, K⟩ : UDistanceInstance) ∉ UDistanceAtMost := by
  refine ⟨SimpleGraph.edist_eq_one_iff_adj.mpr (by decide), ?_, ?_, ?_, ?_⟩
  · change (_ : ℕ∞) ≤ _; rw [SimpleGraph.edist_eq_one_iff_adj.mpr (by decide)]; decide
  · change ¬_ = _; rw [SimpleGraph.edist_eq_one_iff_adj.mpr (by decide)]; decide
  · change ¬(_ : ℕ∞) ≤ _
    rw [Nat.cast_zero, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff]; decide
  · change ¬(_ : ℕ∞) ≤ _
    rw [SimpleGraph.edist_eq_top_of_not_reachable USTCONInstance.emptyTwo_notMem_USTCON]; simp

example (I : UDistanceInstance) (h : I.graph.s = I.graph.t) :
    I ∈ UDistanceEq ↔ I.bound = 0 := by
  change _ = _ ↔ _
  rw [h, SimpleGraph.edist_self]
  exact ⟨fun h => by exact_mod_cast h.symm, fun h => by simp [h]⟩

end CslibFrontierTests.UCONN
