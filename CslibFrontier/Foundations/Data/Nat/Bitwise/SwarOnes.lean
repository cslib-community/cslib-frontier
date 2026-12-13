/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Jiahao Zhang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.GeomSum

/-!
# The word with a one in every field

Split a natural number into `n` fields of `W` bits each. The word `swarOnes W n` has a one in the
lowest bit of every field, so it is `∑_{j < n} 2 ^ (j * W)`. It is defined by the closed form
`(2 ^ (n * W) - 1) / (2 ^ W - 1)`, which kernel reduction evaluates with a few big-integer
operations.

Packed ("SIMD within a register", SWAR) algorithms multiply by this word to add up or copy fields.
Read as a power series in `2 ^ W`, it is `1 / (1 - q)` truncated to `n` terms.

## Main definitions

* `Cslib.BitString.swarOnes`: the word with a one in each of `n` fields of width `W`.

## Main results

* `Cslib.BitString.swarOnes_eq_sum`: `swarOnes W n = ∑_{j < n} 2 ^ (j * W)` for `1 ≤ W`.
* `Cslib.BitString.swarOnes_lt`: the word fits in `n * W` bits.
-/

public section

namespace Cslib.BitString

open Finset

/-- The word with a one in the lowest bit of each of `n` fields of width `W`, in closed form:
`∑_{j < n} 2 ^ (j * W) = (2 ^ (n * W) - 1) / (2 ^ W - 1)` (`swarOnes_eq_sum`). -/
@[expose] def swarOnes (W n : ℕ) : ℕ :=
  (2 ^ (n * W) - 1) / (2 ^ W - 1)

/-- The closed form of `swarOnes` is the sum of its fields. -/
theorem swarOnes_eq_sum {W : ℕ} (hW : 1 ≤ W) (n : ℕ) :
    swarOnes W n = ∑ j ∈ range n, 2 ^ (j * W) := by
  unfold swarOnes
  simp_rw [pow_mul']
  exact (Nat.geomSum_eq (Nat.one_lt_two_pow (by omega : W ≠ 0)) n).symm

/-- `swarOnes W n` fits in `n * W` bits. -/
theorem swarOnes_lt (W n : ℕ) : swarOnes W n < 2 ^ (n * W) :=
  (Nat.div_le_self _ _).trans_lt (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)

end Cslib.BitString
