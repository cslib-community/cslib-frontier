/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Primitives.PRF.PMAC0
public import CslibFrontier.Crypto.Primitives.UHF.XorHash.Word
public import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Tactic.PolyTime

/-!
# Word evaluation of the PMAC0 affine mask

The affine mask of [BonehShoup2023], v0.6, §7.3.3, printed p. 266, is evaluated
on the existing XOR-hash query format. It reads the unary position before the
most-significant-first residue, adds the one-based multiple of the mask key modulo
the public modulus, and returns the residue in binary.

## Main definitions

* `Cslib.Crypto.PRF.PMAC0MaskInput`: parameters, mask key, and position-tagged query.
* `Cslib.Crypto.PRF.pmac0MaskedWord`: the executable mask step on words.

## Main results

* `Cslib.Crypto.PRF.computableInPolyTime_pmac0MaskedWord`: a uniform polynomial-time
  certificate for the encoded evaluator.
* `Cslib.Crypto.PRF.pmac0MaskedWord_tagged`: the evaluator agrees with the residue
  construction on a tagged binary block.
-/

public section

namespace Cslib.Crypto.PRF

open Turing.MultiTapeTM

/-- Input to the PMAC0 mask evaluator on an XOR-hash tagged word. -/
structure PMAC0MaskInput where
  /-- Modulus for block arithmetic. -/
  modulus : ℕ
  /-- Width of the padded unary position prefix. -/
  cap : ℕ
  /-- Minimum width of the binary result. -/
  width : ℕ
  /-- Mask key as a binary natural. -/
  mask : ℕ
  /-- Padded unary position followed by the binary residue. -/
  request : List Bool

/-- The delimited fields are the binary modulus, unary block cap, unary residue width and
binary mask key, in that order. The trailing request is the raw query word. -/
enc_structure encPMAC0MaskInput : PMAC0MaskInput where
  modulus : encNat,
  cap : encUnary,
  width : encUnary,
  mask : encNat,
  request : encBits

/-- Apply the PMAC0 affine mask to a block value at a zero-based position.
Return the most-significant-first residue word, padded to the requested width. -/
@[expose] def pmac0MaskedBlockWord (modulus width mask block position : ℕ) : List Bool :=
  BitString.binaryWord width ((block + (position + 1) * mask) % modulus)

/-- The mask can be composed with binary modulus, key, block and position computations
and a unary output-width computation. -/
theorem computableInPolyTime_pmac0MaskedBlockWord {α : Type} {enc : α ↪ List Bool}
    {modulus width mask block position : α → ℕ}
    (hp : ComputableInPolyTime modulus enc encNat)
    (hw : ComputableInPolyTime width enc encUnary)
    (hk : ComputableInPolyTime mask enc encNat)
    (hb : ComputableInPolyTime block enc encNat)
    (hi : ComputableInPolyTime position enc encNat) :
    ComputableInPolyTime (fun x => pmac0MaskedBlockWord
      (modulus x) (width x) (mask x) (block x) (position x)) enc encBits := by
  unfold pmac0MaskedBlockWord
  exact Complexity.binaryWord_polyTime hw
    (.binary_mod' (.binary_add' hb (.binary_mul' (.binary_add' hi (.const 1)) hk)) hp)

/-- The binary affine mask represents the typed masked residue. -/
theorem pmac0MaskedBlockWord_eq {p ℓ : ℕ} [NeZero p] (width mask : ℕ)
    (block : ZMod p) (i : Fin ℓ) :
    pmac0MaskedBlockWord p width mask block.val i.val =
      BitString.binaryWord width (pmac0MaskedBlock (mask : ZMod p) (block, i)).val := by
  simp [pmac0MaskedBlockWord, ← ZMod.val_natCast, pmac0MaskedBlock, Nat.cast_add, Nat.cast_mul]

/-- Evaluate the PMAC0 affine mask on a position-tagged query. Decode the position by counting
true bits in the position prefix. Encode the resulting residue most significant bit first,
padded with leading zeros up to the supplied width. This total evaluator also processes
malformed requests. Prefixes with the same true-bit count and the same suffix give the
same result. The caller is responsible for validating requests. -/
@[expose] def pmac0MaskedWord (input : PMAC0MaskInput) : List Bool :=
  pmac0MaskedBlockWord input.modulus input.width input.mask
    (BitString.binaryValue (input.request.drop input.cap))
    ((input.request.take input.cap).count true)

/-- PMAC0 masking is uniform polynomial time for the framed input encoding. -/
@[fun_prop]
theorem computableInPolyTime_pmac0MaskedWord :
    ComputableInPolyTime pmac0MaskedWord encPMAC0MaskInput encBits := by
  unfold pmac0MaskedWord
  have hpos : ComputableInPolyTime
      (fun input : PMAC0MaskInput => (input.request.take input.cap).count true)
      encPMAC0MaskInput encUnary := .bitsCountWithInput (by polytime) (.const true)
  have hblock := ComputableInPolyTime.bitsBinaryValue.comp
    (show ComputableInPolyTime (fun input : PMAC0MaskInput => input.request.drop input.cap)
      encPMAC0MaskInput encBits by polytime)
  exact computableInPolyTime_pmac0MaskedBlockWord (encPMAC0MaskInput_modulus_polyTime .id')
    (encPMAC0MaskInput_width_polyTime .id') (encPMAC0MaskInput_mask_polyTime .id')
    hblock (ComputableInPolyTime.unary_to_binary.comp hpos)

/-- With a positive modulus that fits the declared bit width, the output occupies exactly
that width, for every query word and mask key. -/
theorem length_pmac0MaskedWord (input : PMAC0MaskInput) (hpos : 0 < input.modulus)
    (hfit : input.modulus ≤ 2 ^ input.width) :
    (pmac0MaskedWord input).length = input.width :=
  BitString.length_binaryWord ((Nat.mod_lt _ hpos).trans_le hfit)

/-- On the tagged encoding of a residue, word evaluation represents the masked residue of
[BonehShoup2023], v0.6, §7.3.3, with the same one-based mask as the typed construction. -/
theorem pmac0MaskedWord_tagged {p ℓ : ℕ} [NeZero p] (width : ℕ)
    (mask block : ZMod p) (i : Fin ℓ) :
    pmac0MaskedWord ⟨p, ℓ, width, mask.val,
      UHF.xorHashTaggedWord ℓ (BitString.binaryWord width block.val) i.val⟩ =
      BitString.binaryWord width (pmac0MaskedBlock mask (block, i)).val := by
  simp only [pmac0MaskedWord, UHF.drop_xorHashTaggedWord i.isLt.le,
    UHF.count_take_xorHashTaggedWord i.isLt.le, BitString.binaryValue_binaryWord]
  simpa only [ZMod.natCast_zmod_val] using pmac0MaskedBlockWord_eq width mask.val block i

end Cslib.Crypto.PRF
