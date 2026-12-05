/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryNormalization
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
public import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Foundations.Data.Nat.Bits

/-! # Total binary-number decoding

Binary digits are read least significant first. Trailing false symbols are ignored, including on
malformed words, and empty input returns zero. The decoder satisfies the encoding round-trip law
and has degree-`(1, 1)` certificates for both little-endian (`ofBits`) and most-significant-first
(`Cslib.BitString.binaryValue`) binary decoding.
-/

@[expose] public section
namespace Turing.MultiTapeTM

/-- Reversing a most-significant-first word gives its little-endian binary decoding. -/
theorem ofBits_reverse (w : List Bool) : ofBits w.reverse = Cslib.BitString.binaryValue w := by
  rw [ofBits, List.foldr_reverse, Cslib.BitString.binaryValue]
  congr 1 with v b : 2
  rw [Nat.bit_val]

namespace ComputableInDegree

/-- Decode arbitrary little-endian bit words to binary naturals with time and output degree `1`. -/
theorem bitsToNat : ComputableInDegree ofBits encBits encNat 1 1 :=
  ComputableInO.bitsToNat.computableInDegree
    ⟨1, fun _ => by simp⟩ ⟨1, fun _ => by simp⟩ le_rfl

/-- Decode arbitrary most-significant-first bit words to binary naturals with degree `(1, 1)`. -/
theorem binaryValue : ComputableInDegree Cslib.BitString.binaryValue encBits encNat 1 1 :=
  (bitsToNat.comp bitsReverse).of_enc_eq fun w => by
    simp only [Function.comp_apply, ofBits_reverse]

end ComputableInDegree

namespace Decoder

/-- Binary numbers are decoded from their digits up to the last `true`. -/
def nat : Decoder encNat where
  decode := ofBits
  -- A tactic proof keeps the foundational binary-digit lemma a proof-only dependency.
  decode_enc n := by exact Nat.foldr_bit_bits n
  computable := ⟨1, 1, ComputableInDegree.bitsToNat⟩

end Decoder

/-- Decode every little-endian bit word, including noncanonical trailing false symbols. -/
@[fun_prop]
theorem ComputableInPolyTime.bitsToNat : ComputableInPolyTime ofBits encBits encNat :=
  Decoder.nat.computableInPolyTime

end Turing.MultiTapeTM
