/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.ElementDistinctness.BatchVolume
import CslibFrontier.Computability.Circuit.Boolean.ElementDistinctness.Sorting

/-! A repeated word can occur at opposite ends of the input. Empty words are all equal,
and distinctness of the empty batch costs zero even over a semiring with no subtraction. -/

set_option linter.privateModule false

open Cslib Cslib.Circuits.Boolean Cslib.Circuits.Boolean.ElementDistinctness

private def words (last : BitString 2) : BitString (BitonicSort.arity 2 * 2) :=
  BitString.blocksEquiv.symm ![![true, false], ![false, true], ![false, false], last]

example :
    (sortingCircuit 2 2).eval interpretation (words ![true, false]) 0 = false ∧
    (sortingCircuit 2 2).eval interpretation (words ![true, true]) 0 = true := by
  simp only [eval_sortingCircuit, elementDistinctness]
  decide

example :
    (sortingCircuit 0 0).eval interpretation Fin.elim0 0 = true ∧
    (sortingCircuit 1 0).eval interpretation Fin.elim0 0 = false := by
  simp only [eval_sortingCircuit, elementDistinctness]
  decide

example : batchVolume ℕ 3 0 = 0 :=
  Nat.eq_zero_of_le_zero (batchVolume_le_sorting ℕ (by decide) 0)
