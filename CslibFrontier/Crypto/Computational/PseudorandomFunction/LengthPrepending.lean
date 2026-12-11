/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.BlockDomain
public import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Foundations.Data.BitString.List.LowBits

/-!
# Length prepending on bounded block words

`prependLengthWord` writes the number of payload blocks as a single little-endian block.
This is Method 1 in [BonehShoup2023], Section 6.6.1 (printed p. 235).

## Main results

* `eq_of_prependLengthWord_prefix`: at representable caps, an encoded prefix of an
  encoded bounded aligned word has the same payload.
* `nonemptyBlockWordValid_prependLengthWord_eq`: a positive-width header takes one
  extra block in the target domain.
-/

public section

namespace Cslib.Crypto

open PRF

/-- Prepend the `n`-bit little-endian binary block count `BitString.lowBits n (msg.length / n)` to
`msg` ([BonehShoup2023], Section 6.6.1, Method 1, printed p. 235). -/
@[expose]
def prependLengthWord (n : ℕ) (msg : List Bool) : List Bool :=
  BitString.lowBits n (msg.length / n) ++ msg

/-- If the length-prepended word for `x` is a prefix of the one for a bounded aligned word
`y` and the cap fits the header, then `x = y`. -/
theorem eq_of_prependLengthWord_prefix {width cap : ℕ → ℕ} {n : ℕ}
    (hcap : cap n < 2 ^ width n) {x y : List Bool}
    (hy : boundedBlockWordValid width cap n y = true)
    (hprefix : prependLengthWord (width n) x <+: prependLengthWord (width n) y) :
    x = y := by
  let w := width n
  have hya := (boundedBlockWordValid_spec.mp hy).1
  have hxy : x.length ≤ y.length := by
    have hlen := hprefix.length_le
    simp only [prependLengthWord, List.length_append, BitString.length_lowBits] at hlen
    omega
  have hyc := boundedBlockWordValid_blockCount_le hy
  have hxc : x.length / w ≤ cap n := (Nat.div_le_div_right hxy).trans hyc
  have header (word : List Bool) :
      (prependLengthWord w word).take w =
        BitString.lowBits w (word.length / w) := by
    rw [prependLengthWord, List.take_append_of_le_length (by simp),
      List.take_of_length_le (by simp)]
  have hheaders := hprefix.take w
  rw [header, header] at hheaders
  have hcount := BitString.lowBits_injective_of_lt (hxc.trans_lt hcap) (hyc.trans_lt hcap)
    (hheaders.eq_of_length (by simp))
  have hyx : y.length ≤ x.length := calc
    y.length = y.length / w * w := (Nat.div_mul_cancel hya).symm
    _ = x.length / w * w := by rw [hcount]
    _ ≤ x.length := Nat.div_mul_le_self _ _
  have hlen := le_antisymm hxy hyx
  have hword := hprefix.eq_of_length
    (by simp only [prependLengthWord, List.length_append, BitString.length_lowBits, hlen])
  change x.length / width n = y.length / width n at hcount
  simpa only [prependLengthWord, hcount, List.append_cancel_left_eq] using hword

/-- At positive width, allowing one further block in the target recognizer accounts
exactly for the length header. -/
theorem nonemptyBlockWordValid_prependLengthWord_eq {width cap : ℕ → ℕ} {n : ℕ}
    (hn : 0 < width n) (word : List Bool) :
    nonemptyBlockWordValid width (fun k => cap k + 1) n (prependLengthWord (width n) word) =
      boundedBlockWordValid width cap n word := by
  have hlen : (prependLengthWord (width n) word).length = width n + word.length := by
    simp [prependLengthWord]
  rw [Bool.eq_iff_iff, nonemptyBlockWordValid_spec, boundedBlockWordValid_spec, hlen,
    Nat.add_mul, Nat.one_mul, ← Nat.dvd_add_iff_right (dvd_refl (width n))]
  exact ⟨fun h => ⟨h.2.1, by omega⟩, fun h => ⟨by omega, h.1, by omega⟩⟩

end Cslib.Crypto
