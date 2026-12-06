/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Sort.Bitonic.Flat
public import CslibFrontier.Computability.Circuit.Boolean.Equality
public import CslibFrontier.Computability.Circuit.Boolean.Sorting

/-!
# Checking the output of a Boolean sorting circuit

The checker sorts the first array of equal-width records and compares the result with the
second array. Each array occupies a contiguous block of input wires.
-/

public section

namespace Cslib.Circuits.Boolean

open BitonicSort

/-- Lay out a table with `2 ^ d` rows in the wire order of the sorting circuit. -/
abbrev packRows {d r : ℕ} (rows : Fin (2 ^ d) → BitString r) : BitString (arity d * r) :=
  bitonicSortTraceCircuit.flatten (rows ∘ finArityEquiv d)

/-- Sort the first input array in ascending key order and check whether it equals the second. -/
@[expose] def sortCheck {k r : ℕ} (key : Fin k → Fin r) (d : ℕ) :
    Circuit signature (arity d * r + arity d * r) 1 :=
  let t := arity d * r
  (Formula.equalBits (Fin.castAdd t) (Fin.natAdd t)).toCircuit.comp
    ((bitonicSortCircuit key d true).parallel (Circuit.id signature t))

/-- Any fixed candidate output vector passes exactly when evaluation sorts to it. -/
theorem eval_sortCheck {k r : ℕ} (key : Fin k → Fin r) (d : ℕ)
    (x y : BitString (arity d * r)) :
    (sortCheck key d).eval interpretation (Fin.append x y) 0 = true ↔
      (bitonicSortCircuit key d true).eval interpretation x = y := by
  simp only [sortCheck, Circuit.eval_comp, Formula.eval_toCircuit, Formula.eval_equalBits_iff,
    Circuit.eval_parallel, Circuit.id, Circuit.eval_wiring, Fin.append_comp_castAdd,
    Fin.append_comp_natAdd, Function.comp_id]

/-- The checker adds six gates per claimed output bit and one constant to the sorter. -/
theorem size_sortCheck {k r : ℕ} (key : Fin k → Fin r) (d : ℕ) :
    (sortCheck key d).size = (bitonicSortCircuit key d true).size + 6 * (arity d * r) + 1 := by
  simp [sortCheck, Circuit.id]
  omega

end Cslib.Circuits.Boolean
