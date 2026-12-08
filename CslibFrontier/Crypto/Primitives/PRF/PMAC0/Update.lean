/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.PRF.PMAC0.Evaluation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# Single-block PMAC0 tag updates on words

The updater from [BonehShoup2023], v0.6, §6.11, printed p. 245, undoes the outer function
on the old tag, replaces the contribution of one masked block, and reapplies the outer function.
The computation receives a binary edit position and the two block words.

## Main definitions

* `Cslib.Crypto.PRF.pmac0WordUpdate`: the deterministic tag update.

## Main results

* `Cslib.Crypto.PRF.computableInPolyTime_pmac0WordUpdate`: a uniform polynomial-time certificate.
* `Cslib.Crypto.PRF.pmac0WordUpdate_eq_pmac0WordEval`: updating gives the tag of the edited word.
-/

public section

namespace Cslib.Crypto.PRF

open Turing.MultiTapeTM

/-- The keys and local edit data for a word-level PMAC0 tag update. -/
structure PMAC0WordUpdateInput where
  /-- Public security level. -/
  level : ℕ
  /-- Most-significant-bit-first mask key. -/
  maskKey : List Bool
  /-- Key of the masked-block function. -/
  innerKey : List Bool
  /-- Key of the digest function and its inverse. -/
  outerKey : List Bool
  /-- Zero-based position of the edited block. -/
  position : ℕ
  /-- Canonical fixed-width word for the block being replaced. -/
  oldBlock : List Bool
  /-- Canonical fixed-width word for the replacement block. -/
  newBlock : List Bool
  /-- Tag of the original message. -/
  tag : List Bool

/-- The level is unary and the zero-based edit position is binary. The raw bit fields are the mask,
inner and outer keys, the old and new blocks, and the old tag, in the displayed field order.
All fields except the trailing tag are delimited. -/
enc_structure encPMAC0WordUpdateInput : PMAC0WordUpdateInput where
  level : encUnary,
  maskKey : encBits,
  innerKey : encBits,
  outerKey : encBits,
  position : encNat,
  oldBlock : encBits,
  newBlock : encBits,
  tag : encBits

/-- Update the old PMAC0 tag using the inverse outer evaluator and two masked block evaluations.
Each digest reply is interpreted at the scheduled digest width, and the outer reply is capped at
the scheduled output width. The caller supplies the edit data in its canonical encoding. -/
@[expose] def pmac0WordUpdate (p width digestWidth outWidth : ℕ → ℕ)
    (inner outer inverse : List Bool → List Bool → List Bool)
    (input : PMAC0WordUpdateInput) : List Bool :=
  let n := input.level
  let contribution := fun block => inner input.innerKey (pmac0MaskedBlockWord (p n) (width n)
    (BitString.binaryValue input.maskKey) (BitString.binaryValue block) input.position)
  let removed := BitString.listXor (digestWidth n)
    [inverse input.outerKey input.tag, contribution input.oldBlock]
  let digest := BitString.listXor (digestWidth n) [removed, contribution input.newBlock]
  (outer input.outerKey digest).take (outWidth n)

/-- The single-block update composes polynomial-time masking, evaluation, inversion and XOR. -/
theorem computableInPolyTime_pmac0WordUpdate {p width digestWidth outWidth : ℕ → ℕ}
    {inner outer inverse : List Bool → List Bool → List Bool}
    (hp : ComputableInPolyTime p encUnary encNat)
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hdigest : ComputableInPolyTime digestWidth encUnary encUnary)
    (hout : ComputableInPolyTime outWidth encUnary encUnary)
    (hinner : ComputableInPolyTime (fun pair => inner pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (houter : ComputableInPolyTime (fun pair => outer pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hinverse : ComputableInPolyTime (fun pair => inverse pair.1 pair.2)
      (encProd encBits encBits) encBits) :
    ComputableInPolyTime (pmac0WordUpdate p width digestWidth outWidth inner outer inverse)
      encPMAC0WordUpdateInput encBits := by
  have hn := encPMAC0WordUpdateInput_level_polyTime ComputableInPolyTime.id'
  have houterKey := encPMAC0WordUpdateInput_outerKey_polyTime ComputableInPolyTime.id'
  have htag := encPMAC0WordUpdateInput_tag_polyTime ComputableInPolyTime.id'
  have hinverted := hinverse.comp (houterKey.prod htag)
  have hcontribution (block : PMAC0WordUpdateInput → List Bool)
      (hblock : ComputableInPolyTime block encPMAC0WordUpdateInput encBits) :
      ComputableInPolyTime (fun input => inner input.innerKey
        (pmac0MaskedBlockWord (p input.level) (width input.level)
          (BitString.binaryValue input.maskKey) (BitString.binaryValue (block input))
          input.position))
        encPMAC0WordUpdateInput encBits := by
    have hmask := computableInPolyTime_pmac0MaskedBlockWord (hp.comp hn) (hwidth.comp hn)
      (ComputableInPolyTime.bitsBinaryValue.comp
        (encPMAC0WordUpdateInput_maskKey_polyTime .id'))
      (ComputableInPolyTime.bitsBinaryValue.comp hblock)
      (encPMAC0WordUpdateInput_position_polyTime .id')
    exact hinner.comp ((encPMAC0WordUpdateInput_innerKey_polyTime .id').prod hmask)
  have hold := hcontribution _ (encPMAC0WordUpdateInput_oldBlock_polyTime .id')
  have hnew := hcontribution _ (encPMAC0WordUpdateInput_newBlock_polyTime .id')
  have hxor {a b : PMAC0WordUpdateInput → List Bool}
      (ha : ComputableInPolyTime a encPMAC0WordUpdateInput encBits)
      (hb : ComputableInPolyTime b encPMAC0WordUpdateInput encBits) :
      ComputableInPolyTime (fun input => BitString.listXor (digestWidth input.level)
        [a input, b input]) encPMAC0WordUpdateInput encBits := by
    apply ComputableInPolyTime.bitsXorWithInput (hdigest.comp hn)
    exact (ComputableInPolyTime.cons encBits).comp
      (ha.prod ((ComputableInPolyTime.cons encBits).comp (hb.prod (.const []))))
  exact (houter.comp (houterKey.prod (hxor (hxor hinverted hold) hnew))).bitsTakeWithInput
    (hout.comp hn)

/-- For the old tag of an encoded message, the update at a valid position gives the
word tag of the edited message. The inverse recovers the full digest from the
capped outer reply for the supplied outer key. At width zero the modulus is one,
and both the original and edited messages encode as the empty word. -/
theorem pmac0WordUpdate_eq_pmac0WordEval (p ℓ width digestWidth outWidth : ℕ → ℕ)
    (inner outer inverse : List Bool → List Bool → List Bool) (n : ℕ) [NeZero (p n)]
    (hfit : p n ≤ 2 ^ width n)
    (maskKey innerKey outerKey : List Bool)
    (hinverse : Function.LeftInverse
      (fun tag => BitString.ofList (digestWidth n) (inverse outerKey tag))
      (fun digest => (outer outerKey (List.ofFn digest)).take (outWidth n)))
    (msg : {xs : List (ZMod (p n)) // xs.length ≤ ℓ n}) (i : Fin msg.val.length)
    (replacement : ZMod (p n)) :
    pmac0WordUpdate p width digestWidth outWidth inner outer inverse
      ⟨n, maskKey, innerKey, outerKey, i.val,
        BitString.binaryWord (width n) (msg.val[i]).val,
        BitString.binaryWord (width n) replacement.val,
        pmac0WordEval p ℓ width digestWidth outWidth inner outer
          ⟨n, maskKey, innerKey, outerKey, pmac0MessageWord (width n) msg.val⟩⟩ =
      pmac0WordEval p ℓ width digestWidth outWidth inner outer
        ⟨n, maskKey, innerKey, outerKey, pmac0MessageWord (width n)
          (msg.val.set i replacement)⟩ := by
  obtain hw | hwidth := Nat.eq_zero_or_pos (width n)
  · have hmod : p n = 1 := by
      have hp := NeZero.ne (p n)
      rw [hw, pow_zero] at hfit
      omega
    let : Subsingleton (ZMod (p n)) := ZMod.subsingleton_iff.mpr hmod
    have hval (block : ZMod (p n)) : block.val = 0 := by
      rw [Subsingleton.elim block 0, ZMod.val_zero]
    have hword (blocks : List (ZMod (p n))) : pmac0MessageWord (width n) blocks = [] := by
      simp [pmac0MessageWord, hw, hval, BitString.binaryWord]
    have hv : pmac0MessageWordValid (p n) (ℓ n) (width n) [] = true :=
      (pmac0MessageWordValid_iff hfit).mpr ⟨[], by simp, rfl⟩
    have heval : pmac0WordEval p ℓ width digestWidth outWidth inner outer
        ⟨n, maskKey, innerKey, outerKey, []⟩ =
          (outer outerKey (List.ofFn (0 : BitString (digestWidth n)))).take (outWidth n) := by
      simp only [pmac0WordEval, hv, ite_true, List.length_nil, Nat.zero_div,
        BitString.listRows, List.range_zero, List.map_nil, List.take_nil, List.zipIdx_nil]
      congr 2
      change BitString.listXor (digestWidth n) [] = List.ofFn (fun _ => false)
      simp [BitString.listXor, List.ofFn_const]
    rw [hword, hword, heval]
    simp only [pmac0WordUpdate, hval, BitString.listXor_pair, BitString.ofList_ofFn]
    have hzero := hinverse (0 : BitString (digestWidth n))
    dsimp only at hzero
    rw [hzero, zero_add, BitString.add_self]
  rw [pmac0WordEval_eq_pmac0 _ _ _ _ _ _ _ _ hwidth hfit,
    pmac0WordEval_eq_pmac0 _ _ _ _ _ _ _ _ hwidth hfit _ _ _
      ⟨msg.val.set i replacement, by simpa only [List.length_set] using msg.property⟩]
  have hmask (block : ZMod (p n)) :
      pmac0MaskedBlockWord (p n) (width n) (BitString.binaryValue maskKey) block.val i.val =
        BitString.binaryWord (width n)
          (pmac0MaskedBlock (BitString.binaryValue maskKey : ZMod (p n))
            (block, i.castLE msg.property)).val := by
    exact pmac0MaskedBlockWord_eq (width n) _ block (i.castLE msg.property)
  simp only [pmac0WordUpdate, BitString.binaryValue_binaryWord, hmask, BitString.listXor_pair,
    BitString.ofList_ofFn]
  exact pmac0Update_eq
    (fun key block => BitString.ofList (digestWidth n)
      (inner key (BitString.binaryWord (width n) block.val)))
    (fun key digest => (outer key (List.ofFn digest)).take (outWidth n))
    (fun key tag => BitString.ofList (digestWidth n) (inverse key tag))
    ⟨(BitString.binaryValue maskKey : ZMod (p n)), innerKey, outerKey⟩
    hinverse msg i replacement

end Cslib.Crypto.PRF
