/-
Copyright (c) 2026 Jesse Alama. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Data.List.SortedAssoc.Scan
import CslibFrontier.Foundations.Data.List.SortedAssoc.Update
import CslibFrontier.Foundations.Data.TreeMap.SortedAssoc
import Cslib.Algorithms.Lean.Query.Sort.LEQuery

/-!
# Sorted association list examples: model, scans, updates, and query counts

Checked `decide` tests, unsorted-list counterexamples (`predM`, `eraseM`), `Std.TreeMap`
agreement, and comparison counts in `LEQuery`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.SortedAssoc

open Cslib Cslib.SortedAssoc
open Cslib.Query (LEQuery)

private def sample : List (ℕ × String) := [(1, "a"), (3, "c"), (5, "e")]

-- Model operations, sortedness, scans, updates, and unsorted-list counterexamples
-- (`predM`, `eraseM`).
example :
    SortedAssoc.insert 2 20 [(1, 10), (3, 30)] = [(1, 10), (2, 20), (3, 30)] ∧
    SortedAssoc.insert 3 31 [(1, 10), (3, 30)] = [(1, 10), (3, 31)] ∧
    SortedAssoc.erase 3 [(1, 10), (3, 30)] = [(1, 10)] ∧
    List.lookup 3 [(1, 10), (3, 30)] = some 30 ∧
    List.lookup 2 [(1, 10), (3, 30)] = none ∧
    SortedAssoc.range 2 2 [(1, 10), (2, 20), (3, 30)] = [(2, 20)] ∧
    SortedAssoc.range 3 2 [(1, 10), (2, 20), (3, 30)] = [] ∧
    SortedAssoc.pred? 3 [(1, 10), (2, 20), (3, 30)] = some (2, 20) ∧
    SortedAssoc.succ? 3 [(1, 10), (2, 20), (3, 30)] = none ∧
    SortedAssoc.rank 3 [(1, 10), (2, 20), (3, 30)] = 2 ∧
    [(1, 10), (2, 20)].IsSortedAssoc ∧
    ¬ [(2, 20), (2, 21)].IsSortedAssoc ∧
    Id.run (lookupM leI 3 sample) = some "c" ∧
    Id.run (lookupM leI 4 sample) = none ∧
    Id.run (rankM leI 4 sample) = 2 ∧
    Id.run (predM leI 3 sample) = some (1, "a") ∧
    Id.run (predM leI 1 sample) = none ∧
    Id.run (succM leI 3 sample) = some (5, "e") ∧
    Id.run (succM leI 5 sample) = none ∧
    Id.run (rangeM leI 2 5 sample) = [(3, "c"), (5, "e")] ∧
    Id.run (rangeM leI 6 9 sample) = [] ∧
    (Id.run (predM leI 4 [(5, "e"), (1, "a")]) = none ∧
      pred? 4 [(5, "e"), (1, "a")] = some (1, "a")) ∧
    Id.run (insertM leI 3 "c" [(1, "a"), (5, "e")]) = [(1, "a"), (3, "c"), (5, "e")] ∧
    Id.run (insertM leI 5 "z" [(1, "a"), (5, "e")]) = [(1, "a"), (5, "z")] ∧
    Id.run (insertM leI 1 "a" ([] : List (ℕ × String))) = [(1, "a")] ∧
    Id.run (eraseM leI 5 [(1, "a"), (5, "e")]) = [(1, "a")] ∧
    Id.run (eraseM leI 1 ([] : List (ℕ × String))) = [] ∧
    (Id.run (eraseM leI 3 [(3, "x"), (1, "a"), (3, "y")]) = [(1, "a"), (3, "y")] ∧
      SortedAssoc.erase 3 [(3, "x"), (1, "a"), (3, "y")] = [(1, "a")]) := by
  decide

example :
    (Std.TreeMap.ofList [(1, 'a'), (2, 'b'), (3, 'c')] compare).toList =
      [(1, 'a'), (2, 'b'), (3, 'c')] :=
  Std.TreeMap.toList_ofList_of_isSortedAssoc (by decide)

private def natOracle : {ι : Type} → LEQuery ℕ ι → ι :=
  LEQuery.oracleOf fun a b => decide (a ≤ b)

example :
    (lookupM LEQuery.ask 3 sample).countQueries natOracle = 3 ∧
    (rankM LEQuery.ask 4 sample).countQueries natOracle = 3 ∧
    (rangeM LEQuery.ask 2 4 sample).countQueries natOracle = 4 := by
  simp [sample, natOracle, lookupM, rankM, rangeM, takeUpToM]

end CslibFrontierTests.SortedAssoc
