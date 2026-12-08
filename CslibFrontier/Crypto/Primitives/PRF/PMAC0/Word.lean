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

/-- Framed modulus, block cap, residue width, mask key, and query word, in that order.
The modulus and key are binary naturals. The cap and width are unary naturals. -/
enc_structure encPMAC0MaskInput : PMAC0MaskInput where
  modulus : encNat,
  cap : encUnary,
  width : encUnary,
  mask : encNat,
  request : encBits

attribute [fun_prop] encPMAC0MaskInput_modulus_polyTime encPMAC0MaskInput_cap_polyTime
  encPMAC0MaskInput_width_polyTime encPMAC0MaskInput_mask_polyTime
  encPMAC0MaskInput_request_polyTime

/-- Evaluate the PMAC0 affine mask on a position-tagged query. Decode the position by counting
true bits in the position prefix. Encode the resulting residue most significant bit first,
padded with leading zeros up to the supplied width. -/
@[expose] def pmac0MaskedWord (input : PMAC0MaskInput) : List Bool :=
  BitString.binaryWord input.width
    ((BitString.binaryValue (input.request.drop input.cap) +
      ((input.request.take input.cap).count true + 1) * input.mask) % input.modulus)

/-- PMAC0 masking is uniform polynomial time for the framed input encoding. -/
@[fun_prop]
theorem computableInPolyTime_pmac0MaskedWord :
    ComputableInPolyTime pmac0MaskedWord encPMAC0MaskInput encBits := by
  unfold pmac0MaskedWord
  apply Complexity.binaryWord_polyTime (encPMAC0MaskInput_width_polyTime .id')
  have hpos : ComputableInPolyTime
      (fun input : PMAC0MaskInput => (input.request.take input.cap).count true)
      encPMAC0MaskInput encUnary := .bitsCountWithInput (by polytime) (.const true)
  have hblock := ComputableInPolyTime.bitsBinaryValue.comp
    (show ComputableInPolyTime (fun input : PMAC0MaskInput => input.request.drop input.cap)
      encPMAC0MaskInput encBits by polytime)
  exact .binary_mod' (.binary_add' hblock (.binary_mul'
    (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_succ.comp hpos))
    (encPMAC0MaskInput_mask_polyTime .id'))) (encPMAC0MaskInput_modulus_polyTime .id')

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
  have hprefix :
      (List.replicate i.val true ++ List.replicate (ℓ - i.val) false).length = ℓ := by
    simp only [List.length_append, List.length_replicate]
    exact Nat.add_sub_of_le i.isLt.le
  simp only [pmac0MaskedWord, UHF.xorHashTaggedWord, List.drop_left' hprefix,
    List.take_left' hprefix, List.count_append, List.count_replicate,
    BitString.binaryValue_binaryWord]
  congr 1
  rw [← ZMod.val_natCast]
  congr 1
  simp [pmac0MaskedBlock, Nat.cast_add, Nat.cast_mul]

end Cslib.Crypto.PRF
