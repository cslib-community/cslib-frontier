/-
Copyright (c) 2026 Nissan Hajaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.List.Binary
import Mathlib.Data.Nat.Size

/-!
# Decoding reversed `Nat.bits` under power-of-two bounds

When a natural number `n` has `n.bits.length ≤ k`, decoding `n.bits.reverse` with
`Cslib.BitString.boundedBinaryValue` capped at `2 ^ k` recovers `n` exactly.

## Main results

* `Cslib.BitString.boundedBinaryValue_two_pow_bits_reverse`:
  `boundedBinaryValue (2 ^ k) n.bits.reverse = n` whenever `n.bits.length ≤ k`.
-/

public section

namespace Cslib.BitString

/-- Decoding `n.bits.reverse` with a power-of-two cap `2 ^ k` recovers `n` whenever
`n.bits.length ≤ k`. -/
theorem boundedBinaryValue_two_pow_bits_reverse {n k : ℕ} (hk : n.bits.length ≤ k) :
    boundedBinaryValue (2 ^ k) n.bits.reverse = n := by
  have hlt : n < 2 ^ k := by
    refine (Nat.lt_size_self n).trans_le ?_
    rw [← Nat.size_eq_bits_len]
    exact Nat.pow_le_pow_right Nat.two_pos hk
  rw [boundedBinaryValue_eq, binaryValue_reverse_bits, Nat.min_eq_right hlt.le]

end Cslib.BitString
