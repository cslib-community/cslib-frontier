/-
Copyright (c) 2026 Aviv Bar Natan, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan, Christian Reitwiessner
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Foundations.Combinatorics.Packing.DyadicSeats
public import CslibFrontier.Foundations.Combinatorics.Packing.PrefixSum

/-! Checked instances of the packing kit through ordinary `module` imports: a key-ordered layout
in which an empty block shares a key, and the dyadic buckets and seat counts of a small
instance. -/

set_option linter.privateModule false

public section

namespace CslibFrontierTests.Packing

open Cslib.Packing Finset

/-! ### Key-ordered layout

Blocks of sizes `2, 0, 1` with keys `1, 1, 0`: the empty block `1` shares its key with block `0`,
which the layout allows. Block `2` has the smallest key and comes first. -/

private def v : Fin 3 → ℕ := ![2, 0, 1]
private def key : Fin 3 → ℕ := ![1, 1, 0]

private theorem hkey : Set.InjOn key {j | v j ≠ 0} := by
  have h : ∀ i j : Fin 3, v i ≠ 0 → v j ≠ 0 → key i = key j → i = j := by decide
  exact fun i hi j hj => h i j hi hj

/-- The unit `a` of block `j`. -/
private def u (j : Fin 3) (a : ℕ) (h : a < v j := by decide) : Σ j, Fin (v j) := ⟨j, a, h⟩

example : (pack hkey (u 2 0) : ℕ) = 0 ∧ (pack hkey (u 0 0) : ℕ) = 1 ∧
    (pack hkey (u 0 1) : ℕ) = 2 := by
  simp only [val_pack_apply, offset, u]
  decide

/-! ### Dyadic seats

Charges `1, 2, 3, 4` total `10`. Buckets: `⌈log₂ 1⌉ = 0`, `⌈log₂ 2⌉ = 1`, and charges `3`, `4`
share bucket `2`, which has `min 4 (20 / 4) = 4` seats. -/

example : #(bucket ![1, 2, 3, 4] 2) = 2 ∧ seats 4 10 2 = 4 := by
  decide

end CslibFrontierTests.Packing
