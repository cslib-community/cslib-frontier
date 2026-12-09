/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Monotone.STConnectivityUpperBound
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Verification tests for monotone st-connectivity circuits

The boundary behaviour of `stConnectivityLanguage` (the one edge on two vertices, and a length that
is no number of pairs) and the empty conjunction and disjunction of the unbounded fan-in basis.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.STConnectivityUpperBound

open Cslib Cslib.BitString.Graph Cslib.Circuits Cslib.Circuits.Monotone

/-- On two vertices with their edge present, the second is reachable from the first. -/
example : stConnectivityLanguage.slice (edgeCount 2) (fun _ => true) = true := by
  rw [slice_stConnectivityLanguage 0, stConnectivity_eq_true]
  exact ((graph_adj (by decide)).2 rfl).reachable

/-- On two vertices without their edge it is not. -/
example : stConnectivityLanguage.slice (edgeCount 2) (fun _ => false) = false := by
  have h : graph (fun _ : Fin (edgeCount 2) => false) = ⊥ := by
    ext u v
    by_cases huv : u = v
    · simp [huv]
    · simp
  rw [slice_stConnectivityLanguage 0, Bool.eq_false_iff, Ne, stConnectivity_eq_true, h,
    SimpleGraph.reachable_bot]
  decide

/-- Length `0` is not the number of pairs of two or more vertices, so the empty word is
rejected. -/
example : stConnectivityLanguage.slice 0 = fun _ => false :=
  slice_stConnectivityLanguage_of_forall_ne fun M hM => by
    rw [edgeCount_eq_choose] at hM
    exact (Nat.choose_pos (Nat.le_add_left 2 M)).ne' hM

/-- The conjunction of nothing is true and the disjunction of nothing is false. -/
example : Unbounded.interpretation (.and 0) Fin.elim0 = true ∧
    Unbounded.interpretation (.or 0) Fin.elim0 = false := by
  decide

end CslibFrontierTests.STConnectivityUpperBound
