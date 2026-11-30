/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (regression tests)

import CslibFrontier.Computability.Complexity.Problems.ThreeExactCoverRegular.Basic

/-!
# Regression tests for `ThreeExactCoverRegular`

Exercises the ordered-list occurrence model boundary case: three distinct permutations of
`{0, 1, 2}`
form a `3`-regular instance with a one-triple exact cover, while having only one underlying set.
Also verifies the fixed YES and NO instances through ordinary imports.
-/

-- This regression module intentionally exports no declarations.
set_option linter.privateModule false

namespace CslibFrontierTests.ThreeExactCoverRegular

open Cslib.Complexity

/-- Permuted triples of `{0, 1, 2}` are distinct as lists, satisfy exact `3`-regularity, and admit
a single-triple exact cover in the ordered-list occurrence model. -/
private example : [[0, 1, 2], [1, 2, 0], [2, 0, 1]] ∈ ThreeExactCoverRegular := by
  refine ⟨by decide, by decide, by decide, {[0, 1, 2]}, ?_, ?_⟩
  · intro S hS
    simp at hS
    simp [hS]
  · intro u hu
    have hu' : u = 0 ∨ u = 1 ∨ u = 2 := by simp at hu; omega
    rcases hu' with rfl | rfl | rfl <;> decide

private example : ThreeExactCoverRegular.yesInstance ∈ ThreeExactCoverRegular :=
  ThreeExactCoverRegular.yesInstance_mem

private example : ThreeExactCoverRegular.noInstance ∉ ThreeExactCoverRegular :=
  ThreeExactCoverRegular.noInstance_notMem

end CslibFrontierTests.ThreeExactCoverRegular
