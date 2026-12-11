/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.Precomposition
public import CslibFrontier.Foundations.Data.BitString.PadBlocks
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Tactic.PolyTime

/-!
# Stop-bit encoding on words

The stop-bit encoding of [BonehShoup2023], v0.6, §6.6.1, printed p. 236,
appends a zero bit to every payload block except the last, which receives a one bit.
The polynomial-time word evaluator reads complete payload blocks and agrees with the finite-block
encoding. Prefix-free PRF security on the marked blocks then gives ordinary PRF security on
nonempty, aligned payload words with the same block cap.

## Main definitions

* `Cslib.Crypto.PRF.stopBitEncodeWord`: append the markers to complete payload blocks.

## Main results

* `Cslib.Crypto.PrefixFreePseudorandomFunctionOn.precompose_stopBitEncodeWord`: ordinary
  PRF security for the stop-bit encoded payload domain.
-/

public section

namespace Cslib.Crypto.PRF

open Turing.MultiTapeTM

/-- Append one stop bit to each complete `width`-bit payload block. The last complete block
receives `true`; previous blocks receive `false`. Trailing incomplete bits are ignored. -/
@[expose] def stopBitEncodeWord (width : ℕ) (word : List Bool) : List Bool :=
  (List.range (word.length / width)).flatMap fun i =>
    BitString.listRow width i word ++ [decide (i + 1 = word.length / width)]

/-- The word evaluator is polynomial-time with a unary payload width. -/
theorem computableInPolyTime_stopBitEncodeWord :
    ComputableInPolyTime (fun p => stopBitEncodeWord p.1 p.2)
      (encProd encUnary encBits) encBits := by
  unfold stopBitEncodeWord
  refine ComputableInPolyTime.flatMapToBitsWithInput (enc := encUnary) (by polytime) ?_
  polytime

private theorem getElem_stopBitEncode {width : ℕ} :
    ∀ (blocks : List (BitString width)) (i : ℕ) (hi : i < blocks.length),
      (stopBitEncode blocks)[i]'(by rwa [length_stopBitEncode]) =
      Fin.snoc (α := fun _ => Bool) blocks[i] (decide (i + 1 = blocks.length))
  | [], _, hi => by simp at hi
  | [_], 0, _ => rfl
  | [_], i + 1, hi => by simp at hi
  | _ :: _ :: _, 0, _ => rfl
  | _ :: b :: rest, i + 1, hi => by
    simpa only [stopBitEncode, List.getElem_cons_succ, List.length_cons, Nat.add_left_inj] using
      getElem_stopBitEncode (b :: rest) i (Nat.lt_of_succ_lt_succ hi)

/-- The word evaluator agrees with flattening the finite-block stop-bit encoding. -/
theorem stopBitEncodeWord_eq_flatMap (width : ℕ) (word : List Bool) :
    stopBitEncodeWord width word =
      (stopBitEncode (BitString.toBlocks width word)).flatMap List.ofFn := by
  simp only [stopBitEncodeWord, List.flatMap_def]
  congr 1
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have hblock : i < (BitString.toBlocks width word).length := by simpa using hi
  have hrows := BitString.listRows_eq_map_ofFn_toBlocks width word
  have hrow := List.getElem_of_eq hrows (i := i) (by simpa using hblock)
  simp only [BitString.listRows, List.getElem_map, List.getElem_range] at hrow
  rw [List.getElem_map, List.getElem_range, List.getElem_map,
    getElem_stopBitEncode _ i hblock, List.ofFn_succ_last]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, BitString.length_toBlocks, hrow]

/-- Each complete payload block contributes its payload and one delimiter bit. -/
theorem length_stopBitEncodeWord (width : ℕ) (word : List Bool) :
    (stopBitEncodeWord width word).length = (word.length / width) * (width + 1) := by
  simp [stopBitEncodeWord, List.length_flatMap]

/-- On nonempty aligned words the stop-bit word evaluator is a prefix-free encoding. -/
theorem isPrefixFreeEncoding_stopBitEncodeWord (width : ℕ) :
    IsPrefixFreeEncoding
      (fun w : {w : List Bool // 0 < w.length ∧ width ∣ w.length} =>
        stopBitEncodeWord width w.val) :=
  IsPrefixFreeEncoding.iff_forall_prefix.mpr <| by
    have hblocks (w : {w : List Bool // 0 < w.length ∧ width ∣ w.length}) :
        BitString.toBlocks width w.val ≠ [] := by
      intro h
      have hflat := BitString.flatMap_ofFn_toBlocks w.property.2
      rw [h, List.flatMap_nil] at hflat
      exact List.ne_nil_of_length_pos w.property.1 hflat.symm
    constructor
    · intro w hnil
      have hcount := List.length_pos_of_ne_nil (hblocks w)
      rw [BitString.length_toBlocks] at hcount
      have hlen := Nat.mul_pos hcount (Nat.succ_pos width)
      rw [← length_stopBitEncodeWord, hnil, List.length_nil] at hlen
      exact (Nat.lt_irrefl 0) hlen
    · intro x y hpre
      simp only [stopBitEncodeWord_eq_flatMap,
        BitString.flatMap_ofFn_prefix_iff (Nat.succ_pos width)] at hpre
      have htyped :=
        IsPrefixFreeEncoding.iff_forall_prefix.mp (isPrefixFreeEncoding_stopBitEncode width)
      have h := htyped.2 ⟨BitString.toBlocks width x.val, hblocks x⟩
        ⟨BitString.toBlocks width y.val, hblocks y⟩ hpre
      exact Subtype.ext
        (BitString.toBlocks_injOn x.property.2 y.property.2 (congrArg Subtype.val h))

/-- Word-model stop-bit specialization of deterministic precomposition, a step toward
[BonehShoup2023], v0.6, Theorem 6.8 and §6.6.1 Method 2 (printed pp. 235–236). For a target
block width `blockWidth n`, payload blocks have width `blockWidth n - 1`. The same block cap
and reply schedule apply. The reduction checks nonempty alignment and delegates the cap
check to the target oracle. At target widths zero and one the payload domain is empty.
Source verification of Theorem 6.8 is tracked in #5801. -/
theorem _root_.Cslib.Crypto.PrefixFreePseudorandomFunctionOn.precompose_stopBitEncodeWord
    {F : List Bool → List Bool → List Bool} {blockWidth ℓ outLen : ℕ → ℕ}
    (hF : PrefixFreePseudorandomFunctionOn (nonemptyBlockWordValid blockWidth ℓ) outLen F)
    (hwidth : ComputableInPolyTime blockWidth encUnary encUnary) :
    PseudorandomFunctionOn (nonemptyBlockWordValid (fun n => blockWidth n - 1) ℓ) outLen
      (fun key query => F key (stopBitEncodeWord (blockWidth key.length - 1) query)) := by
  let guard (n : ℕ) (word : List Bool) :=
    decide (0 < word.length ∧ word.length % (blockWidth n - 1) = 0)
  have hpayload := hwidth.unary_sub' (ComputableInPolyTime.const 1)
  have hargs := (hpayload.comp (ComputableInPolyTime.fst encUnary encBits)).prod
    (ComputableInPolyTime.snd encUnary encBits)
  have hencode := computableInPolyTime_stopBitEncodeWord.comp hargs
  refine hF.precompose_prefixFreeEncoding_of_guard (guard := guard)
    (encode := fun n => stopBitEncodeWord (blockWidth n - 1)) (by polytime [guard]) hencode ?_ ?_ ?_
  · intro n word hword
    obtain ⟨hpos, halign, _⟩ := nonemptyBlockWordValid_spec.mp hword
    exact decide_eq_true ⟨hpos, Nat.mod_eq_zero_of_dvd halign⟩
  · intro n word hword
    obtain ⟨hpos, hmod⟩ := of_decide_eq_true hword
    have halign := Nat.dvd_of_mod_eq_zero hmod
    have hpayloadPos := Nat.pos_of_dvd_of_pos halign hpos
    have hwidthPos : 0 < blockWidth n := by omega
    have hmarked : blockWidth n - 1 + 1 = blockWidth n := by omega
    have hcount := Nat.div_pos (Nat.le_of_dvd hpos halign) hpayloadPos
    apply Bool.eq_iff_iff.mpr
    rw [nonemptyBlockWordValid_spec, nonemptyBlockWordValid_spec, length_stopBitEncodeWord, hmarked]
    constructor
    · rintro ⟨_, _, hcap⟩
      exact ⟨hpos, halign, (Nat.div_mul_cancel halign).symm.trans_le
        (Nat.mul_le_mul_right _ (Nat.le_of_mul_le_mul_right hcap hwidthPos))⟩
    · rintro ⟨_, _, hcap⟩
      have hle := Nat.div_le_of_le_mul (hcap.trans_eq (Nat.mul_comm _ _))
      exact ⟨Nat.mul_pos hcount hwidthPos, dvd_mul_left _ _, Nat.mul_le_mul_right _ hle⟩
  · intro n
    refine (isPrefixFreeEncoding_stopBitEncodeWord (blockWidth n - 1)).comp_injective
      (e := fun w : {w : List Bool //
          nonemptyBlockWordValid (fun i => blockWidth i - 1) ℓ n w = true} =>
        ⟨w.val, (nonemptyBlockWordValid_spec.mp w.property).1,
          (nonemptyBlockWordValid_spec.mp w.property).2.1⟩) ?_
    intro x y h
    apply Subtype.ext
    exact congrArg (fun w : {w : List Bool // 0 < w.length ∧ (blockWidth n - 1) ∣ w.length} =>
      w.val) h

end Cslib.Crypto.PRF
