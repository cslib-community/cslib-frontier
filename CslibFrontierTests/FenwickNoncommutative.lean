/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

import all CslibFrontier.DataStructure.FenwickTree.Noncommutative
import Mathlib.GroupTheory.Perm.Basic

/-!
Noncommuting permutations exercise operand order, cached conjugators at repeated and skipped
query-chain indices, and the totality conventions at empty and out-of-range boundaries.

`import all` loads the unexposed executable bodies of `prefixProduct`, `replaceProduct`, and their
private cache and traversal helpers for kernel reduction in these tests.
-/

namespace Cslib.DataStructure.FenwickTree

private abbrev P := Equiv.Perm (Fin 3)
private def a : P := Equiv.swap 0 1
private def b : P := Equiv.swap 1 2

-- The fixture is genuinely noncommutative.
example : (a * b) (0 : Fin 3) ≠ (b * a) (0 : Fin 3) := by decide +kernel

private def fixture : FenwickTree P :=
  replaceProduct (replaceProduct (replaceProduct (ones 8) 0 a) 3 b) 5 a

-- Index 4 updates nodes 5, 6, and 8: the first two share cached prefix 4.
-- Querying prefix 6 observes the second update using that shared prefix.
example : prefixProduct (replaceProduct fixture 4 (a * b)) 6 =
    ([a, 1, 1, b, a * b, a] : List P).prod := by
  decide +kernel

-- Index 6 uses cached prefixes 6 and 0; prefix 4 is present but unused.
example : prefixProduct (replaceProduct fixture 6 b) 7 =
    ([a, 1, 1, b, 1, a, b] : List P).prod := by
  decide +kernel

example : (replaceProduct (ones 0 : FenwickTree P) 0 a).tree = #[] := by decide +kernel

example : (replaceProduct fixture 8 a).tree = fixture.tree := by decide +kernel

example : prefixProduct fixture 100 = prefixProduct fixture 8 := by decide +kernel

-- A symbolic client gets the same assignment theorem over every group.
example {G : Type*} [Group G] (x y : G) :
    prefixProduct (replaceProduct (replaceProduct (ones 2) 0 x) 1 y) 2 = x * y := by
  simpa [List.replicate_succ] using prefixProduct_eq
    (((productValid_ones (G := G) 2).replaceProduct 0 x).replaceProduct 1 y) 2

end Cslib.DataStructure.FenwickTree
