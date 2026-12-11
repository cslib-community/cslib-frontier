/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import CslibFrontier.Foundations.Data.BitString.List.PrefixFree

/-!
# Length-optimal bijection between natural numbers and binary words

The canonical bijection `Cslib.BitString.rankEquiv : ℕ ≃ List Bool` maps `r : ℕ` to the
`⌊log₂ (r + 1)⌋`-bit binary word of `(r + 1) - 2 ^ ⌊log₂ (r + 1)⌋`, so `r < 2 ^ K` guarantees
code length at most `K` (`length_rankEncode_le`). Combined with `eliasGamma` from
`CslibFrontier.Foundations.Data.BitString.List.PrefixFree`, this yields injective (though not
prefix-free) encodings of `(k, z, r)` triples when `z.length = k` (for example,
`rankEncode 0 = []` is a strict prefix of `rankEncode 1 = [false]`, so `(0, [], 0)` encodes to
a strict prefix of `(0, [], 1)`).

## Main definitions

* `Cslib.BitString.rankEncode`, `Cslib.BitString.rankDecode`, `Cslib.BitString.rankEquiv`:
  the length-optimal bijection `ℕ ≃ List Bool`.

## Main results

* `Cslib.BitString.length_rankEncode`, `Cslib.BitString.length_rankEncode_le`:
  `(rankEncode r).length = Nat.log 2 (r + 1)` and `r < 2 ^ K → (rankEncode r).length ≤ K`.
* `Cslib.BitString.length_eliasGamma_succ_le`:
  `(eliasGamma (k + 1)).length ≤ 2 * Nat.clog 2 (k + 2)`.
* `Cslib.BitString.eliasGamma_succ_append_inj`:
  uniqueness of `(k, z, r)` from `eliasGamma (k + 1) ++ z ++ rankEncode r` when `z.length = k`.

## References

* [P. Elias, *Universal Codeword Sets and Representations of the Integers*][Elias1975]
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Cslib.BitString

/-- Length-optimal encoding of `r : ℕ` into `⌊log₂ (r + 1)⌋` bits: write `r + 1 = 2^m + v` with
`m = ⌊log₂ (r + 1)⌋` and `v < 2^m`, and emit `binaryWord m v`. -/
@[expose] def rankEncode (r : ℕ) : List Bool :=
  let m := Nat.log 2 (r + 1)
  binaryWord m ((r + 1) - 2 ^ m)

/-- Inverse of `rankEncode`. -/
@[expose] def rankDecode (w : List Bool) : ℕ :=
  2 ^ w.length + binaryValue w - 1

private theorem sub_two_pow_log_lt (n : ℕ) (hn : 0 < n) :
    n - 2 ^ Nat.log 2 n < 2 ^ Nat.log 2 n := by
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two n
  rw [Nat.pow_succ'] at hlt
  omega

/-- The length of `rankEncode r` is `⌊log₂ (r + 1)⌋`. -/
@[simp] theorem length_rankEncode (r : ℕ) :
    (rankEncode r).length = Nat.log 2 (r + 1) :=
  length_binaryWord (sub_two_pow_log_lt (r + 1) (Nat.succ_pos r))

theorem rankDecode_rankEncode (r : ℕ) : rankDecode (rankEncode r) = r := by
  have hge : 2 ^ Nat.log 2 (r + 1) ≤ r + 1 :=
    Nat.pow_log_le_self 2 (Nat.succ_ne_zero r)
  rw [rankDecode, length_rankEncode]
  simp only [rankEncode, binaryValue_binaryWord]
  omega

theorem rankEncode_rankDecode (w : List Bool) : rankEncode (rankDecode w) = w := by
  have hpos : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow
  have hsum : rankDecode w + 1 = 2 ^ w.length + binaryValue w := by
    simp only [rankDecode]; omega
  have hlt : binaryValue w < 2 ^ w.length := binaryValue_lt_two_pow w
  have hlog : Nat.log 2 (rankDecode w + 1) = w.length := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · rw [hsum]; omega
    · rw [hsum, Nat.pow_succ']; omega
  have hlog' : Nat.log 2 (2 ^ w.length + binaryValue w) = w.length := by
    rw [← hsum]; exact hlog
  dsimp only [rankEncode]
  rw [hsum, hlog', Nat.add_sub_cancel_left]
  exact binaryValue_injective_of_length_eq (length_binaryWord hlt)
    (binaryValue_binaryWord w.length _)

/-- The bijection `ℕ ≃ List Bool` given by `rankEncode` and `rankDecode`. -/
@[expose] def rankEquiv : ℕ ≃ List Bool where
  toFun := rankEncode
  invFun := rankDecode
  left_inv := rankDecode_rankEncode
  right_inv := rankEncode_rankDecode

/-- If `r < 2 ^ K`, then `rankEncode r` uses at most `K` bits. -/
theorem length_rankEncode_le {r K : ℕ} (hr : r < 2 ^ K) : (rankEncode r).length ≤ K := by
  rw [length_rankEncode]
  have hlt : r + 1 < 2 ^ (K + 1) := by rw [Nat.pow_succ']; omega
  have hlog : Nat.log 2 (r + 1) < K + 1 := Nat.log_lt_of_lt_pow (Nat.succ_ne_zero r) hlt
  omega

/-- `eliasGamma (k + 1)` has length at most `2 * Nat.clog 2 (k + 2)`. -/
theorem length_eliasGamma_succ_le (k : ℕ) :
    (eliasGamma (k + 1)).length ≤ 2 * Nat.clog 2 (k + 2) := by
  rw [length_eliasGamma]
  have hlt : Nat.log 2 (k + 1) < Nat.clog 2 (k + 2) := by
    rw [Nat.lt_clog_iff_pow_lt Nat.one_lt_two]
    exact (Nat.pow_log_le_self 2 (Nat.succ_ne_zero k)).trans_lt (by omega)
  omega

/-- Unique decoding of `(k, z, r)` from `eliasGamma (k + 1) ++ (z ++ rankEncode r)` when
`z.length = k`. Note that this triple encoding is injective rather than prefix-free because
`rankEncode` maps `ℕ` onto all binary lists (including `[]`). -/
theorem eliasGamma_succ_append_inj {k₁ k₂ r₁ r₂ : ℕ} {z₁ z₂ : List Bool}
    (hz₁ : z₁.length = k₁) (hz₂ : z₂.length = k₂)
    (heq : eliasGamma (k₁ + 1) ++ (z₁ ++ rankEncode r₁) =
      eliasGamma (k₂ + 1) ++ (z₂ ++ rankEncode r₂)) :
    k₁ = k₂ ∧ z₁ = z₂ ∧ r₁ = r₂ := by
  obtain ⟨hγ, htail⟩ := append_inj_of_isPrefixFree isPrefixFree_eliasGamma
    ⟨k₁ + 1, by simp, rfl⟩ ⟨k₂ + 1, by simp, rfl⟩ heq
  have hk : k₁ = k₂ := Nat.succ.inj (injOn_eliasGamma (by simp) (by simp) hγ)
  subst hk
  obtain ⟨hz, hr⟩ := List.append_inj htail (hz₁.trans hz₂.symm)
  exact ⟨rfl, hz, rankEquiv.injective hr⟩

end Cslib.BitString
