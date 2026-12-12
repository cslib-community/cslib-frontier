/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Computability.Complexity.Problems.SubsetSum.Unary

/-! # Tests for pseudo-polynomial tractability of `SubsetSum` and `Partition` -/

namespace CslibFrontierTests.Computability.Complexity.Problems.SubsetSum.Unary

open Cslib.Complexity Turing.MultiTapeTM

-- Reachable and unreachable sums on concrete instances, including weights exceeding the target.
example : SubsetSum.targetUnaryDecider ⟨[3, 100, 5, 7], 10⟩ = true := by decide

example : SubsetSum.targetUnaryDecider ⟨[3, 100, 5, 7], 11⟩ = false := by decide

example : (⟨[3, 100, 5, 7], 10⟩ : SubsetSumInstance) ∈ SubsetSum :=
  (SubsetSum.targetUnaryDecider_eq_true_iff _).mp (by decide)

example : (⟨[3, 100, 5, 7], 11⟩ : SubsetSumInstance) ∉ SubsetSum := by
  rw [← SubsetSum.targetUnaryDecider_eq_true_iff]
  decide

-- Exact Boolean reachability table for `[2, 3]` up to target `5`: reachable sums `{0, 2, 3, 5}`.
example : SubsetSum.boolTable [2, 3] 5 = [true, false, true, true, false, true] := by decide

/--
info: 'Cslib.Complexity.SubsetSum.boolTable_getD_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SubsetSum.boolTable_getD_iff

/--
info: 'Cslib.Complexity.SubsetSum.targetUnary_mem_P' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SubsetSum.targetUnary_mem_P

/--
info: 'Cslib.Complexity.SubsetSum.numbersUnary_mem_P' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SubsetSum.numbersUnary_mem_P

/--
info: 'Cslib.Complexity.SubsetSum.unary_mem_P' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SubsetSum.unary_mem_P

/--
info: 'Cslib.Complexity.Partition.unary_mem_P' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Partition.unary_mem_P

end CslibFrontierTests.Computability.Complexity.Problems.SubsetSum.Unary
