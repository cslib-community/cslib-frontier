/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (regression tests)

import CslibFrontier.Logics.Propositional.Resolution.ExactWidth

/-!
# Regression Tests for Exact Resolution Refutation Widths

Strict-`module` client boundary witnesses for the exact Resolution width characterizations of
`pigeonhole`, `pigeonholeExt`, `ordering`, and `countTwo (2 * k + 1)`.
-/

assert_not_exists Real
assert_not_exists Complex

namespace CslibFrontierTests.Logics.Propositional.Resolution.ExactWidth

open Cslib.Logic.PL CNF

/-- Boundary witness for `countTwo 1` (`[] ∈ countTwo 1`, width `0`, demonstrating why the `1 ≤ k`
guard on `nonempty_duplicatorStrategy_countTwo` is sharp) and `countTwo 3` (`k = 1`: `2`-pebble
strategy exists, exact width is `2`, and no `3`-pebble strategy exists via
`DuplicatorStrategy.not_refutableInWidth`). -/
example :
    ([] : Clause (CountEdge 1)) ∈ countTwo 1 ∧
    (countTwo 1).RefutableInWidth 0 ∧
    Nonempty (DuplicatorStrategy (countTwo 3) 2) ∧
    (countTwo 3).RefutableInWidth 2 ∧ ¬ (countTwo 3).RefutableInWidth 1 ∧
    ¬ Nonempty (DuplicatorStrategy (countTwo 3) 3) :=
  ⟨mem_countTwo.2 (Or.inl ⟨0, rfl⟩),
   (refutableInWidth_countTwo_iff (k := 0) (w := 0)).2 le_rfl,
   nonempty_duplicatorStrategy_countTwo 1 le_rfl,
   (refutableInWidth_countTwo_iff (k := 1) (w := 2)).2 le_rfl,
   fun h => absurd ((refutableInWidth_countTwo_iff (k := 1) (w := 1)).1 h) (by decide),
   fun ⟨S⟩ => S.not_refutableInWidth ((refutableInWidth_countTwo_iff (k := 1) (w := 2)).2 le_rfl)⟩

/-- Regime-transition boundary witnesses for `pigeonhole` (`n = 0` vs `n = 1`), `pigeonholeExt`
(`n = 0` vs `n = 2`), and `ordering` (`n = 1, 2, 3, 5`). -/
example :
    (pigeonhole 1 0).RefutableInWidth 0 ∧
    (pigeonhole 2 1).RefutableInWidth 2 ∧ ¬ (pigeonhole 2 1).RefutableInWidth 1 ∧
    (pigeonholeExt 1 0).RefutableInWidth 1 ∧ ¬ (pigeonholeExt 1 0).RefutableInWidth 0 ∧
    (pigeonholeExt 3 2).RefutableInWidth 3 ∧ ¬ (pigeonholeExt 3 2).RefutableInWidth 2 ∧
    (ordering 1).RefutableInWidth 0 ∧
    (ordering 2).RefutableInWidth 2 ∧ ¬ (ordering 2).RefutableInWidth 1 ∧
    (ordering 3).RefutableInWidth 3 ∧ ¬ (ordering 3).RefutableInWidth 2 ∧
    (ordering 5).RefutableInWidth 4 ∧ ¬ (ordering 5).RefutableInWidth 3 := by
  simp only [refutableInWidth_pigeonhole_iff (show 0 < 1 by decide),
    refutableInWidth_pigeonhole_iff (show 1 < 2 by decide),
    refutableInWidth_pigeonholeExt_iff (show 0 < 1 by decide),
    refutableInWidth_pigeonholeExt_iff (show 2 < 3 by decide),
    refutableInWidth_ordering_iff (show 1 ≤ 1 by decide),
    refutableInWidth_ordering_iff (show 1 ≤ 2 by decide),
    refutableInWidth_ordering_iff (show 1 ≤ 3 by decide),
    refutableInWidth_ordering_iff (show 1 ≤ 5 by decide)]
  decide

end CslibFrontierTests.Logics.Propositional.Resolution.ExactWidth
