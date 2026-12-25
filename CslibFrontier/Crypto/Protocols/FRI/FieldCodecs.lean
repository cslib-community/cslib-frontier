/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.FRI.Soundness.Composition
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import CslibFrontier.Foundations.FieldTheory.Finite.BinomialExt
public import Mathlib.Algebra.QuadraticAlgebra.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits

/-!
# Fixed-Width Little-Endian `List Bool` Field Codecs for BCS-FRI

Minimal-import fixed-width little-endian `List Bool` encoders and permissive left-inverse decoders
for prime fields `ZMod p`, quadratic extensions `QuadraticAlgebra (ZMod p) a b`, and quartic
binomial extensions `BinomialExt4 (ZMod p) W`, supplying symbol codecs with `Function.LeftInverse`
witnesses for BCS Merkle leaves.

## Codec contract

* **Fixed-width encoding (`encodeZModLE`, `encodeQuadraticAlgebraLE`, `encodeBinomialExt4LE`):**
  encodes each base-field limb with `Cslib.BitString.lowBits w x.val` (unlike the variable-width
  `FRI.encZMod` in `CslibFrontier/Crypto/Protocols/FRI/Soundness/Composition.lean`), so multi-limb
  extension elements concatenate without delimiters into fixed widths `2 * w` and `4 * w`.
* **Permissive decoding (`FRI.decZMod`, `decodeQuadraticAlgebraLE`, `decodeBinomialExt4LE`):**
  reuses `Cslib.Crypto.Protocols.FRI.decZMod` directly for every limb. These decoders are
  deliberately **permissive**: they accept arbitrary-length `List Bool` inputs (without length
  rejection), reduce decoded limb values modulo `p`, and pass the remaining suffix after fixed
  `w`-bit slices to the final limb. Their formal contract is `Function.LeftInverse` on the image of
  the fixed-width encoder whenever `p ≤ 2 ^ w` (`[NeZero p]`), matching the premise of
  `bcsROMSoundness_within` and `friBatchBCS_romSoundness_succWithin_of_*`.

## Main definitions

* `Cslib.Crypto.Protocols.FRI.encodeZModLE`: fixed-width `w`-bit little-endian `ZMod p` encoder.
* `Cslib.Crypto.Protocols.FRI.encodeQuadraticAlgebraLE`, `decodeQuadraticAlgebraLE`: `2 * w`-bit
  little-endian encoder and permissive left-inverse decoder for `QuadraticAlgebra (ZMod p) a b`.
* `Cslib.Crypto.Protocols.FRI.encodeBinomialExt4LE`, `decodeBinomialExt4LE`: `4 * w`-bit
  little-endian encoder and permissive left-inverse decoder for `BinomialExt4 (ZMod p) W`.

## Main results

* `Cslib.Crypto.Protocols.FRI.decZMod_encodeZModLE`: `FRI.decZMod p` is a left inverse to
  `encodeZModLE w p` whenever `p ≤ 2 ^ w`.
* `Cslib.Crypto.Protocols.FRI.decodeQuadraticAlgebraLE_leftInverse`,
  `Cslib.Crypto.Protocols.FRI.decodeBinomialExt4LE_leftInverse`: left-inverse soundness of the
  quadratic and quartic extension codecs whenever `p ≤ 2 ^ w`.
-/

public section

namespace Cslib.Crypto.Protocols.FRI

/-- Fixed-width `w`-bit little-endian encoding of `x : ZMod p` via `Cslib.BitString.lowBits`.
Unlike variable-width `FRI.encZMod` in
`CslibFrontier/Crypto/Protocols/FRI/Soundness/Composition.lean`, fixed width lets multi-limb
extension codecs concatenate limbs without delimiters and slice at offset `w`. -/
@[expose] def encodeZModLE (w p : ℕ) (x : ZMod p) : List Bool :=
  Cslib.BitString.lowBits w x.val

/-- `encodeZModLE w p x` always has length `w`. -/
@[simp] theorem encodeZModLE_length (w p : ℕ) (x : ZMod p) :
    (encodeZModLE w p x).length = w :=
  Cslib.BitString.length_lowBits w x.val

/-- Permissive decoder `FRI.decZMod p` is a left inverse of fixed-width `encodeZModLE w p`
whenever `p ≤ 2 ^ w` (`[NeZero p]`). -/
theorem decZMod_encodeZModLE {w p : ℕ} [NeZero p] (hp : p ≤ 2 ^ w) :
    Function.LeftInverse (decZMod p) (encodeZModLE w p) := fun x => by
  simp only [decZMod, encodeZModLE,
    Turing.MultiTapeTM.ofBits_lowBits (lt_of_lt_of_le (ZMod.val_lt x) hp), ZMod.natCast_zmod_val]

private theorem take_drop_append_chunk {α : Type*} (a b : List α) {k : ℕ} (ha : a.length = k) :
    (a ++ b).take k = a ∧ (a ++ b).drop k = b :=
  ⟨List.take_left' ha, List.drop_left' ha⟩

/-- Fixed-width `2 * w`-bit little-endian encoding of `QuadraticAlgebra (ZMod p) a b` (two `w`-bit
limbs `[re, im]`). -/
@[expose] def encodeQuadraticAlgebraLE (w p : ℕ) {a b : ZMod p}
    (x : QuadraticAlgebra (ZMod p) a b) : List Bool :=
  encodeZModLE w p x.re ++ encodeZModLE w p x.im

/-- Permissive little-endian decoder for `QuadraticAlgebra (ZMod p) a b` using `FRI.decZMod p`:
reads the first `w` bits for `re` and passes the remaining suffix to `im`, reducing both modulo
`p` without rejecting non-canonical lengths. -/
@[expose] def decodeQuadraticAlgebraLE (w p : ℕ) {a b : ZMod p} (bs : List Bool) :
    QuadraticAlgebra (ZMod p) a b :=
  ⟨decZMod p (bs.take w), decZMod p (bs.drop w)⟩

/-- `encodeQuadraticAlgebraLE w p x` always has length `2 * w`. -/
@[simp] theorem encodeQuadraticAlgebraLE_length (w p : ℕ) {a b : ZMod p}
    (x : QuadraticAlgebra (ZMod p) a b) :
    (encodeQuadraticAlgebraLE w p x).length = 2 * w := by
  simp only [encodeQuadraticAlgebraLE, List.length_append, encodeZModLE_length]
  omega

/-- `decodeQuadraticAlgebraLE w p` is a left inverse of `encodeQuadraticAlgebraLE w p` whenever
`p ≤ 2 ^ w` (`[NeZero p]`). -/
theorem decodeQuadraticAlgebraLE_leftInverse {w p : ℕ} [NeZero p] {a b : ZMod p}
    (hp : p ≤ 2 ^ w) :
    Function.LeftInverse (decodeQuadraticAlgebraLE w p (a := a) (b := b))
      (encodeQuadraticAlgebraLE w p (a := a) (b := b)) := fun x => by
  obtain ⟨ht, hd⟩ := take_drop_append_chunk (encodeZModLE w p x.re) (encodeZModLE w p x.im)
    (encodeZModLE_length w p x.re)
  exact QuadraticAlgebra.ext
    (by simpa only [decodeQuadraticAlgebraLE, encodeQuadraticAlgebraLE, ht] using
      decZMod_encodeZModLE hp x.re)
    (by simpa only [decodeQuadraticAlgebraLE, encodeQuadraticAlgebraLE, hd] using
      decZMod_encodeZModLE hp x.im)

/-- Fixed-width `4 * w`-bit little-endian encoding of `BinomialExt4 (ZMod p) W` (four `w`-bit
limbs `[c0, c1, c2, c3]`). -/
@[expose] def encodeBinomialExt4LE (w p : ℕ) {W : ZMod p}
    (x : BinomialExt4 (ZMod p) W) : List Bool :=
  encodeZModLE w p x.c0 ++ (encodeZModLE w p x.c1 ++
    (encodeZModLE w p x.c2 ++ encodeZModLE w p x.c3))

/-- Permissive little-endian decoder for `BinomialExt4 (ZMod p) W` using `FRI.decZMod p`:
slices three `w`-bit prefixes for `c0, c1, c2` and passes the remaining suffix to `c3`, reducing
every limb modulo `p` without rejecting non-canonical lengths. -/
@[expose] def decodeBinomialExt4LE (w p : ℕ) {W : ZMod p} (bs : List Bool) :
    BinomialExt4 (ZMod p) W :=
  let bs1 := bs.drop w
  let bs2 := bs1.drop w
  let bs3 := bs2.drop w
  ⟨decZMod p (bs.take w), decZMod p (bs1.take w), decZMod p (bs2.take w), decZMod p bs3⟩

/-- `encodeBinomialExt4LE w p x` always has length `4 * w`. -/
@[simp] theorem encodeBinomialExt4LE_length (w p : ℕ) {W : ZMod p}
    (x : BinomialExt4 (ZMod p) W) :
    (encodeBinomialExt4LE w p x).length = 4 * w := by
  simp only [encodeBinomialExt4LE, List.length_append, encodeZModLE_length]
  omega

/-- `decodeBinomialExt4LE w p` is a left inverse of `encodeBinomialExt4LE w p` whenever
`p ≤ 2 ^ w` (`[NeZero p]`). -/
theorem decodeBinomialExt4LE_leftInverse {w p : ℕ} [NeZero p] {W : ZMod p} (hp : p ≤ 2 ^ w) :
    Function.LeftInverse (decodeBinomialExt4LE w p (W := W))
      (encodeBinomialExt4LE w p (W := W)) := fun x => by
  obtain ⟨ht0, hd0⟩ := take_drop_append_chunk (encodeZModLE w p x.c0)
    (encodeZModLE w p x.c1 ++ (encodeZModLE w p x.c2 ++ encodeZModLE w p x.c3))
    (encodeZModLE_length w p x.c0)
  obtain ⟨ht1, hd1⟩ := take_drop_append_chunk (encodeZModLE w p x.c1)
    (encodeZModLE w p x.c2 ++ encodeZModLE w p x.c3) (encodeZModLE_length w p x.c1)
  obtain ⟨ht2, hd2⟩ := take_drop_append_chunk (encodeZModLE w p x.c2)
    (encodeZModLE w p x.c3) (encodeZModLE_length w p x.c2)
  exact BinomialExt4.ext
    (by simpa only [decodeBinomialExt4LE, encodeBinomialExt4LE, ht0] using
      decZMod_encodeZModLE hp x.c0)
    (by simpa only [decodeBinomialExt4LE, encodeBinomialExt4LE, hd0, ht1] using
      decZMod_encodeZModLE hp x.c1)
    (by simpa only [decodeBinomialExt4LE, encodeBinomialExt4LE, hd0, hd1, ht2] using
      decZMod_encodeZModLE hp x.c2)
    (by simpa only [decodeBinomialExt4LE, encodeBinomialExt4LE, hd0, hd1, hd2] using
      decZMod_encodeZModLE hp x.c3)

-- Permissive-decoder boundary witnesses: non-canonical lengths decode without error, while
-- canonical `encode*` words round-trip when `p ≤ 2 ^ w`.
private example : decodeQuadraticAlgebraLE 2 3 (a := (2 : ZMod 3)) (b := 0) [] = 0 := by decide

private example :
    decodeBinomialExt4LE 2 3 (W := (2 : ZMod 3))
      (encodeBinomialExt4LE 2 3 (⟨1, 2, 0, 1⟩ : BinomialExt4 (ZMod 3) 2)) = ⟨1, 2, 0, 1⟩ := by
  decide

end Cslib.Crypto.Protocols.FRI
