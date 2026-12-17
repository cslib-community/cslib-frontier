/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.RandomizedPrefixFree
public import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Foundations.Data.BitString.List.Operations
import CslibFrontier.Foundations.Data.BitString.PadBlocks
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.ModifyLast

/-!
# Last-block masking of aligned words

The single-mask randomized encoding of [BonehShoup2023], v0.6, §6.7
(printed pp. 236–237) XORs a uniformly sampled mask into the final block of a
nonempty block-aligned word. It preserves the block count. The word evaluator agrees
with the typed `List.modifyLast` construction and is used by the two-mask CMAC encoding.

## Main definitions

* `Cslib.Crypto.PRF.xorLastBlockWord`: XOR a mask into the final word block.

## Main results

* `Cslib.Crypto.PRF.xorLastBlockWord_eq_flatMap`: correspondence with typed last-block masking.
* `Cslib.Crypto.PRF.computableInPolyTime_xorLastBlockWord`: polynomial-time evaluation.
* `Cslib.Crypto.PRF.isRandPrefixFreeEncoding_xorLastBlockWord`: the prefix-compatibility bound.
* `Cslib.Crypto.PrefixFreePseudorandomFunctionOn.xorLastBlockWord_indistinguishable`:
  strict oracle-PPT security of the composition.
-/

public section

namespace Cslib.Crypto.PRF

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-- XOR the first `width` bits of the mask into the last block. Missing mask bits are
read as `false`. The empty word stays empty. -/
@[expose]
def xorLastBlockWord (width : ℕ) (mask word : List Bool) : List Bool :=
  let offset := word.length - width
  word.take offset ++ (word.drop offset).zipWith Bool.xor (BitString.listRow width 0 mask)

/-- On an aligned word, last-block masking agrees with addition on the final typed block. -/
theorem xorLastBlockWord_eq_flatMap {width : ℕ} {word : List Bool} (h : width ∣ word.length)
    (mask : List Bool) :
    xorLastBlockWord width mask word =
      ((BitString.toBlocks width word).modifyLast (· + BitString.ofList width mask)).flatMap
        List.ofFn := by
  rw [xorLastBlockWord, BitString.listRow_zero]
  have hrs := BitString.flatMap_ofFn_toBlocks h
  obtain hnil | ⟨init, block, hblocks⟩ := List.eq_nil_or_concat (BitString.toBlocks width word)
  · rw [hnil] at hrs ⊢
    rw [← hrs]
    simp [List.modifyLast, List.modifyLast.go]
  · simp only [hblocks, List.concat_eq_append, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil] at hrs
    simp only [hblocks, List.modifyLast_concat, List.concat_eq_append, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [← hrs, List.length_append, List.length_ofFn, Nat.add_sub_cancel,
      List.take_left, List.drop_left, BitString.ofFn_add]

/-- Last-block masking is polynomial-time with the block width in unary. -/
theorem computableInPolyTime_xorLastBlockWord :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => xorLastBlockWord p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encBits := by
  polytime [xorLastBlockWord]

private theorem length_xorLastBlockWord (width : ℕ) (mask word : List Bool) :
    (xorLastBlockWord width mask word).length = word.length := by
  simp only [xorLastBlockWord, List.length_append, List.length_take, List.length_zipWith,
    List.length_drop, BitString.length_listRow]
  omega

/-- With a uniform mask, the last-block word encoding has prefix-compatibility probability
at most `2 ^ (-width n)` on distinct valid words. At zero width the source domain is empty. -/
theorem isRandPrefixFreeEncoding_xorLastBlockWord (width cap : ℕ → ℕ) (n : ℕ) :
    IsRandPrefixFreeEncoding (ProbComp.eval (BitString.sampleList (width n)))
      (fun mask (q : {w : List Bool // nonemptyBlockWordValid width cap n w = true}) =>
        xorLastBlockWord (width n) mask q.val)
      ((((2 : ℝ≥0) ^ width n)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  refine ⟨fun mask q => ?_, fun {a b} hab => ?_⟩
  · exact List.ne_nil_of_length_pos (by
      rw [length_xorLastBlockWord]
      exact (nonemptyBlockWordValid_spec.mp q.property).1)
  · obtain ⟨ha, haa, _⟩ := nonemptyBlockWordValid_spec.mp a.property
    obtain ⟨hb, hba, _⟩ := nonemptyBlockWordValid_spec.mp b.property
    have hn := Nat.pos_of_dvd_of_pos haa ha
    have nonempty (word : List Bool) (hlen : 0 < word.length) (halign : width n ∣ word.length) :
        BitString.toBlocks (width n) word ≠ [] := by
      intro h
      rw [← BitString.flatMap_ofFn_toBlocks halign, h] at hlen
      simp at hlen
    let x : {m : List (BitString (width n)) // m ≠ []} :=
      ⟨BitString.toBlocks (width n) a.val, nonempty a.val ha haa⟩
    let y : {m : List (BitString (width n)) // m ≠ []} :=
      ⟨BitString.toBlocks (width n) b.val, nonempty b.val hb hba⟩
    have hxy : x ≠ y := fun h => hab (Subtype.ext
      (BitString.toBlocks_injOn haa hba (congrArg Subtype.val h)))
    rw [BitString.eval_sampleList, BitString.uniformList, PMF.toOuterMeasure_map_apply]
    simpa only [Set.preimage_ofPred_eq, xorLastBlockWord_eq_flatMap haa,
      xorLastBlockWord_eq_flatMap hba, BitString.ofList_ofFn, x, y, BitString.card,
      Nat.cast_pow, Nat.cast_ofNat,
      ENNReal.coe_inv (pow_ne_zero _ two_ne_zero), ENNReal.coe_pow, ENNReal.coe_ofNat] using
      ((isRandPrefixFreeEncoding_modifyLast_add (BitString (width n))).flatMap_ofFn hn).prob_le hxy

/-- A strict oracle-PPT word-model step for Theorem 6.9 of [BonehShoup2023], v0.6, using
the simple randomized encoding in §6.7 (printed pp. 236–237). The encoding preserves the
block cap on nonempty aligned inputs. Width, cap, and reply length are unary polynomial-time,
and the inverse block alphabet size is negligible. The mask and PRF key are independent
and the reduction forwards full replies. Source verification of this instance is tracked
in #5801. -/
theorem _root_.Cslib.Crypto.PrefixFreePseudorandomFunctionOn.xorLastBlockWord_indistinguishable
    {width cap outLen : ℕ → ℕ} {F : List Bool → List Bool → List Bool}
    (hF : PrefixFreePseudorandomFunctionOn (nonemptyBlockWordValid width cap) outLen F)
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hcap : ComputableInPolyTime cap encUnary encUnary)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hε : Negligible fun n => ((2 : ℝ≥0) ^ width n)⁻¹) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (randomizedPrecompositionRealGame
        (fun n => BitString.sampleList (width n)) (nonemptyBlockWordValid width cap)
        (fun n => xorLastBlockWord (width n)) F A n))
      (fun A n => ProbComp.eval (prfIdealGameOn (nonemptyBlockWordValid width cap) outLen A n))
      (IsOraclePPT (Operation := Unit) encBool) := by
  have hinput : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => (width p.1, p.2))
      (encKeyedInput encBits) (encKeyedInput encBits) :=
    (hwidth.comp (.fst _ _)).prod (.snd _ _)
  refine randomizedPrecomposition_indistinguishable
    (isPPTOn_sampleList.preprocess hwidth) (computableInPolyTime_nonemptyBlockWordValid hwidth hcap)
    (computableInPolyTime_xorLastBlockWord.comp hinput) houtLen
    (isRandPrefixFreeEncoding_xorLastBlockWord width cap) ?_ hε hF
  intro n mask _ word hw
  simpa only [nonemptyBlockWordValid_spec, length_xorLastBlockWord] using
    (nonemptyBlockWordValid_spec.mp hw)

end Cslib.Crypto.PRF
