/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/
module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.BitOrder
public import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.ErrorCorrection
public import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.Pitch

import CslibFrontier.Foundations.Data.List.IdxOf

/-!
# The transmitted frame of the IMBE vocoder

The encoder of the Project 25 vocoder sends the quantizer values of a frame as 144 bits: it puts
the 88 bits of the values in the order of their importance, protects them with the Golay and
Hamming codes, adds the bit modulation and interleaves the result. The decoder reverses these steps.
It does not know the number of harmonics `L` of the frame, which determines the order of the bits.
It finds `L` from the first six bits, the most significant bits of the pitch code, after the
correction of the errors.

This file proves that the decoder finds all the values of a frame without errors. If the wrong bits
are in three consecutive symbols, the decoder still finds `L` and all the bits of the values except
those in the last vector `u 7`, which has no protection. The standard says that the decoder reverses
the steps of the encoder, without a proof. It does not state the result on bursts.

The results are for the 208 pitch codes of the standard. The estimate of the number of errors, the
repetition of frames and the encryption are not included.

## Main definitions

* `Cslib.IMBE.encodeFrame`, `Cslib.IMBE.decodeFrame`: the encoder and the decoder of a frame.
* `Cslib.IMBE.receivedCount`: the number of harmonics that the decoder finds.

## Main results

* `Cslib.IMBE.decodeFrame_encodeFrame`: without errors, the decoder finds the values.
* `Cslib.IMBE.receivedCount_of_burst`: the decoder finds the number of harmonics after a burst of
  three symbols.
* `Cslib.IMBE.testBit_decodeFrame_of_burst`: after such a burst, the decoder finds each bit of the
  values that is not in `u 7`.

## References

* [TIA, *Project 25 Vocoder Description*, ANSI/TIA-102.BABA][TIA102BABA], Section 6.1 (p. 24, the
  number of harmonics) and Section 7 (pp. 37-45, the steps of the encoder and the decoder).
-/

@[expose] public section

namespace Cslib.IMBE

/-- The order of the 88 uncoded bits in the vectors `u 0, …, u 7`: one vector after the other, each
from its most significant bit. -/
abbrev payloadOrder : List (ℕ × ℕ) := FrameVectors.bitList 12 11

/-- The encoder of a frame with `L` harmonics and the values `b 0, …, b (L + 2)`. -/
def encodeFrame (L : ℕ) (b : ℕ → ℕ) : List Bool :=
  interleave (encodeVectors (.ofList payloadOrder (packBits L b)))

/-- The number of harmonics that the decoder finds from the six most significant bits of the pitch
code, which are the first six bits of `u 0`. This is `harmonicCount` of the decoded frequency, by
`harmonicCount_decodePitch`. -/
def receivedCount (r : List Bool) : ℕ :=
  9254 * (((decodeVectors (deinterleave r)).golay 0).toNat / 64 + 10) / 10000

/-- The decoder of a received frame. It corrects the errors, finds the number of harmonics and then
reads the values. -/
def decodeFrame (r : List Bool) : ℕ → ℕ :=
  unpackBits (receivedCount r) ((decodeVectors (deinterleave r)).toList payloadOrder)

/-- The transmitted frame has 144 bits. -/
theorem length_encodeFrame (L : ℕ) (b : ℕ → ℕ) : (encodeFrame L b).length = 144 := by
  simp [encodeFrame, interleave, FrameVectors.toList, length_channelOrder]

private theorem toList_ofList_packBits {L : ℕ} (h9 : 9 ≤ L) (h56 : L ≤ 56) (b : ℕ → ℕ) :
    (FrameVectors.ofList payloadOrder (packBits L b) : Payload).toList payloadOrder =
      packBits L b :=
  FrameVectors.toList_ofList .rfl (by decide +kernel) (by
    rw [packBits, List.length_map, length_bitOrder h9 h56]
    decide +kernel)

private theorem toNat_ofList_packBits {L : ℕ} {b : ℕ → ℕ} (hb : b 0 < 256) :
    ((.ofList payloadOrder (packBits L b) : Payload).golay 0).toNat / 64 = b 0 / 4 := by
  have hi : ∀ j < 6, payloadOrder.idxOf (0, 6 + j) = 5 - j := by decide +kernel
  refine Nat.eq_of_testBit_eq fun j => ?_
  change (_ / 2 ^ 6).testBit j = (b 0 / 2 ^ 2).testBit j
  rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
  rcases lt_or_ge j 6 with hj | hj
  · have hm : (0, 6 + j) ∈ payloadOrder := FrameVectors.mem_bitList.2 (by omega)
    have h := FrameVectors.bit_ofList (r := packBits L b) .rfl hm
    rw [hi j hj] at h
    have h' : (packBits L b).getD (5 - j) false = (b 0).testBit (2 + j) := by
      interval_cases j <;> simp [packBits, bitOrder]
    rw [h'] at h
    simpa [FrameVectors.bit, BitVec.getLsbD, add_comm] using h
  · rw [Nat.testBit_lt_two_pow, Nat.testBit_lt_two_pow]
    · exact hb.trans_le (Nat.pow_le_pow_right (i := 8) Nat.two_pos (by omega))
    · exact (BitVec.isLt _).trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega))

/-- **The decoder finds the number of harmonics after a burst.** If the pitch code `b 0` has eight
bits and all the wrong bits among the 144 places are in three consecutive symbols, from the symbol
`s`, the decoder finds the number of harmonics of this code. -/
theorem receivedCount_of_burst {L : ℕ} {b : ℕ → ℕ} (hb : b 0 < 256)
    {r : List Bool} {s : ℕ}
    (hr : ∀ p < 144, r.getD p false ≠ (encodeFrame L b).getD p false →
      s ≤ p / 2 ∧ p / 2 < s + 3) :
    receivedCount r = harmonicCount (decodePitch (b 0)) := by
  rw [receivedCount, (decode_of_burst _ r s hr).1, toNat_ofList_packBits hb,
    harmonicCount_decodePitch]

/-- **Without errors, the decoder finds the values.** The pitch code `b 0` is one of the 208 codes
of the standard, `L` is its number of harmonics, and `b i` fits in its number of bits. -/
theorem decodeFrame_encodeFrame {L : ℕ} {b : ℕ → ℕ} (hb0 : b 0 ≤ 207)
    (hL : L = harmonicCount (decodePitch (b 0))) {i : ℕ} (hb : b i < 2 ^ valueBits L i) :
    decodeFrame (encodeFrame L b) i = b i := by
  obtain ⟨h9, h56⟩ := hL ▸ harmonicCount_decodePitch_mem_Icc hb0
  rw [decodeFrame, receivedCount_of_burst (s := 0) (by omega) (fun p _ h => absurd rfl h), ← hL,
    encodeFrame, decodeVectors_deinterleave_interleave, toList_ofList_packBits h9 h56,
    unpackBits_packBits h9 h56 hb]

/-- **A burst of three symbols changes only bits of `u 7`.** The pitch code `b 0` is one of the 208
codes of the standard and `L` is its number of harmonics. If all the wrong bits among the 144 places
are in three consecutive symbols, from the symbol `s`, the decoder finds bit `j` of `b i` if its
place in the order of the 88 bits is before `u 7`, which starts at the place 81. -/
theorem testBit_decodeFrame_of_burst {L : ℕ} {b : ℕ → ℕ} (hb0 : b 0 ≤ 207)
    (hL : L = harmonicCount (decodePitch (b 0))) {r : List Bool} {s : ℕ}
    (hr : ∀ p < 144, r.getD p false ≠ (encodeFrame L b).getD p false → s ≤ p / 2 ∧ p / 2 < s + 3)
    {i j : ℕ} (hj : j < valueBits L i) (hp : (bitOrder L).idxOf (i, j) < 81) :
    (decodeFrame r i).testBit j = (b i).testBit j := by
  obtain ⟨h9, h56⟩ := hL ▸ harmonicCount_decodePitch_mem_Icc hb0
  set u : Payload := .ofList payloadOrder (packBits L b) with hu
  have hd := decode_of_burst u r s hr
  have hlen : payloadOrder.length = 88 := by decide +kernel
  have key : ((decodeVectors (deinterleave r)).toList payloadOrder).getD
      ((bitOrder L).idxOf (i, j)) false =
        (packBits L b).getD ((bitOrder L).idxOf (i, j)) false := by
    rw [← toList_ofList_packBits h9 h56 b, ← hu]
    generalize (bitOrder L).idxOf (i, j) = p at hp
    have hj7 : ∀ p < 81, (payloadOrder.getD p (0, 0)).1 < 7 := by decide +kernel
    have h7 := hj7 p hp
    have hp' : p < payloadOrder.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp', Option.getD_some] at h7
    simp only [FrameVectors.toList, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hp', Option.map_some, Option.getD_some, FrameVectors.bit, hd.1, hd.2]
    have h3 : payloadOrder[p].1 - 4 < 3 := by omega
    simp [h3]
  rw [decodeFrame, receivedCount_of_burst (by omega) hr, ← hL, unpackBits,
    Nat.testBit_ofBits_lt _ _ hj, key]
  exact ForMathlib.List.getD_map_idxOf _ ((mem_bitOrder h9 h56).2 hj) _

end Cslib.IMBE
