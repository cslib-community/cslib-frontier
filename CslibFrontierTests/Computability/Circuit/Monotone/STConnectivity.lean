/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Monotone.STConnectivity.Search
import CslibFrontier.Computability.Circuit.Monotone.STConnectivityUpperBound
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Tests for monotone st-connectivity circuits and `FindChange` search

Boundary witnesses for `stConnectivityLanguage` (present/absent edge on 2 vertices, length-0
rejection), empty conjunction/disjunction in the unbounded fan-in basis, `paddedBit`/`FindChange`
(including `l = 0`), optimal binary-search decision tree tightness, and discrepancy-lifted
communication lower bound instantiation.
-/

namespace CslibFrontierTests.Computability.Circuit.Monotone.STConnectivity

open Cslib Cslib.BitString.Graph Cslib.Circuits Cslib.Circuits.Monotone

/-! ### `stConnectivityLanguage` and empty-fan-in boundaries -/

example : stConnectivityLanguage.slice (edgeCount 2) (fun _ => true) = true ∧
    stConnectivityLanguage.slice (edgeCount 2) (fun _ => false) = false ∧
    stConnectivityLanguage.slice 0 = (fun _ => false) ∧
    Unbounded.interpretation (.and 0) Fin.elim0 = true ∧
    Unbounded.interpretation (.or 0) Fin.elim0 = false := by
  refine ⟨?_, ?_, ?_, by decide, by decide⟩
  · rw [slice_stConnectivityLanguage 0, stConnectivity_eq_true]
    exact ((graph_adj (by decide)).2 rfl).reachable
  · rw [slice_stConnectivityLanguage 0, Bool.eq_false_iff, Ne, stConnectivity_eq_true, graph_false,
      SimpleGraph.reachable_bot]
    decide
  · exact slice_stConnectivityLanguage_of_forall_ne fun M hM => by
      rw [edgeCount_eq_choose] at hM
      exact (Nat.choose_pos (Nat.le_add_left 2 M)).ne' hM

/-! ### `FindChange` search and binary-search tightness -/

example :
    let z : Fin 3 → Bool := fun i => decide (i.val ≠ 1)
    let w : Fin 3 → Bool := fun i => decide (i.val = 2)
    paddedBit z 0 = false ∧ paddedBit z 1 = true ∧ paddedBit z 2 = false ∧
      paddedBit z 3 = true ∧ paddedBit z 4 = true ∧
      FindChange 3 w 2 ∧ ¬ FindChange 3 w 0 ∧ ¬ FindChange 3 w 1 ∧ ¬ FindChange 3 w 3 ∧
      FindChange 0 Fin.elim0 0 := by
  simp [FindChange, paddedBit]

example :
    ∃ t : DecisionTree (Fin 3) (Fin 4),
      (∀ z : Fin 3 → Bool, FindChange 3 z (t.eval z)) ∧
      Nat.clog 2 (3 + 1) ≤ t.depth ∧ t.depth = 2 := by
  let t : DecisionTree (Fin 3) (Fin 4) :=
    .node 1 (.node 2 (.leaf 3) (.leaf 2)) (.node 0 (.leaf 1) (.leaf 0))
  have ht : ∀ z : Fin 3 → Bool, FindChange 3 z (t.eval z) := fun z => by
    cases h1 : z 1 <;> [cases h2 : z 2; cases h0 : z 0] <;>
      simp [t, DecisionTree.eval, FindChange, paddedBit, *]
  exact ⟨t, ht, clog_le_depth_of_solves_findChange 3 t ht, rfl⟩

example
    (p : Communication.Protocol
      (Fin 2 → BitString 2048) (Fin 2 → BitString 2048) (Fin 3))
    (hp : ∀ x y, FindChange 2 (fun i => x i ⬝ᵥ y i) (p.run x y)) : 6 ≤ p.depth := by
  have h := clog_mul_bits_le_depth_of_solves_findChange_dotProduct
    (l := 2) (b := 2048) (by decide) le_rfl p hp
  rw [show Nat.clog 2 (2 + 1) = 2 by decide] at h
  omega

end CslibFrontierTests.Computability.Circuit.Monotone.STConnectivity
