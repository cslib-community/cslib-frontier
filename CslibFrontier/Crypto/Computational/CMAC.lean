/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Crypto.Computational.CBCMAC
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.Precomposition
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.RandomizedPrefixFree
public import CslibFrontier.Crypto.Encoding
public import CslibFrontier.Crypto.Primitives.PRF.RandPrefixFreeEncoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.BitString.List.Operations
import CslibFrontier.Foundations.Data.BitString.PadBlocks
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Data.List.ModifyLast

/-!
# CMAC with independent masks in the word model

The randomized encoding in [BonehShoup2023], §6.10 reads an encoding key as two consecutive
blocks. It pads the message when needed and XORs the selected key block into the final block.
The word evaluator agrees with `cmacRpf` on encoded keys and composes with prefix-free CBC-MAC
using randomized prefix-free precomposition. This is a step toward the security analysis in
§6.10, tracked in #5801. The security theorem uses independent keys for CBC and the two masks
and the full CBC output.

## Main definitions

* `Cslib.Crypto.PRF.cmacRpfWord`: the bit-list evaluator.

## Main results

* `Cslib.Crypto.PRF.cmacRpfWord_eq_flatMap`: correspondence with `cmacRpf`.
* `Cslib.Crypto.PRF.computableInPolyTime_cmacRpfWord`: the unary-width evaluator is polynomial time.
* `Cslib.Crypto.PRF.nonemptyBlockWordValid_cmacRpfWord` and
  `Cslib.Crypto.PRF.isRandPrefixFreeEncoding_cmacRpfWord`: domain validity and `2⁻¹ ^ n`-randomized
  prefix-freeness for `cmacRpfWord`.
* `Cslib.Crypto.PrefixFreePseudorandomFunctionOn.cmacRpfWord_indistinguishable`:
  security of CMAC encoding composed with a prefix-free secure PRF on nonempty aligned words.
* `Cslib.Crypto.PseudorandomFunction.cmacIndependentMasks_word_indistinguishable`:
  the independently keyed construction is indistinguishable from a random function on bounded bit
  messages.
-/

public section

namespace Cslib.Crypto.PRF

open Turing.MultiTapeTM
open Cslib.Probability
open scoped ENNReal NNReal

/-- Evaluate CMAC's randomized encoding on words. `key` concatenates the two `n`-bit masks.
A nonempty block-aligned message uses the first mask. Other messages use `10*` padding and the
second mask. Missing key bits are read as `false`. At width zero the output is empty. -/
@[expose]
def cmacRpfWord (n : ℕ) (key msg : List Bool) : List Bool :=
  if n == 0 then [] else
    let aligned := (0 < msg.length) && (msg.length % n == 0)
    let word := if aligned then msg else BitString.pad10star n msg
    let mask := if aligned then BitString.listRow n 0 key else BitString.listRow n 1 key
    let offset := word.length - n
    word.take offset ++ (word.drop offset).zipWith Bool.xor mask

private theorem xorFinalBlock_eq_modifyLast {n : ℕ} {word : List Bool} (h : n ∣ word.length)
    (mask : BitString n) :
    word.take (word.length - n) ++ (word.drop (word.length - n)).zipWith Bool.xor (List.ofFn mask) =
      ((BitString.toBlocks n word).modifyLast (· + mask)).flatMap List.ofFn := by
  have hrs := BitString.flatMap_ofFn_toBlocks h
  obtain hnil | ⟨init, block, hblocks⟩ := List.eq_nil_or_concat (BitString.toBlocks n word)
  · rw [hnil] at hrs ⊢
    rw [← hrs]
    simp [List.modifyLast, List.modifyLast.go]
  · simp only [hblocks, List.concat_eq_append, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil] at hrs
    simp only [hblocks, List.modifyLast_concat, List.concat_eq_append, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [← hrs, List.length_append, List.length_ofFn, Nat.add_sub_cancel,
      List.take_left, List.drop_left, BitString.ofFn_add]

/-- On bit-list keys, `cmacRpfWord` reads the first `n` bits and remaining bits as a pair of
`n`-bit masks for `cmacRpf`. -/
private theorem cmacRpfWord_eq_ofList (n : ℕ) (key msg : List Bool) :
    cmacRpfWord n key msg =
      (cmacRpf n (BitString.ofList n key, BitString.ofList n (key.drop n)) msg).flatMap
        List.ofFn := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [cmacRpfWord, cmacRpf, cmacCore, BitString.toBlocks, BitString.padBlocks]
  have hrow : BitString.listRow n 1 key = List.ofFn (BitString.ofList n (key.drop n)) := by
    rw [BitString.listRow, Nat.one_mul, BitString.ofFn_ofList_eq_take]
  unfold cmacRpfWord cmacRpf cmacCore
  simp only [beq_iff_eq, hn.ne', ↓reduceIte, ← Nat.dvd_iff_mod_eq_zero,
    Bool.and_eq_true, decide_eq_true_eq, BitString.listRow_zero, hrow]
  by_cases ha : 0 < msg.length ∧ n ∣ msg.length
  · simpa only [ha, true_and, ↓reduceIte, Bool.true_eq] using
      xorFinalBlock_eq_modifyLast ha.2 (BitString.ofList n key)
  · simpa only [ha, ↓reduceIte, Bool.false_eq_true] using
      xorFinalBlock_eq_modifyLast (BitString.dvd_length_pad10star hn msg)
        (BitString.ofList n (key.drop n))

/-- On concatenated key blocks the word evaluator returns the concatenation of the blocks
from `cmacRpf`. -/
theorem cmacRpfWord_eq_flatMap {n : ℕ} (k₁ k₂ : BitString n) (msg : List Bool) :
    cmacRpfWord n (List.ofFn k₁ ++ List.ofFn k₂) msg =
      (cmacRpf n (k₁, k₂) msg).flatMap List.ofFn := by
  rw [cmacRpfWord_eq_ofList n, BitString.ofList_ofFn_append, List.drop_left' List.length_ofFn,
    BitString.ofList_ofFn]

/-- The word evaluator runs in polynomial time given the block width in unary. -/
theorem computableInPolyTime_cmacRpfWord :
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => cmacRpfWord p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encBits := by
  polytime [cmacRpfWord, BitString.pad10star]

/-- Concatenated `n`-bit masks sampled by `BitString.sampleList (n + n)` agree with uniform
`(BitString n × BitString n)`. -/
private theorem eval_sampleList_cmac_masks (n : ℕ) :
    ProbComp.eval (BitString.sampleList (n + n)) =
      (PMF.uniformOfFintype (BitString n × BitString n)).map
        (fun k => List.ofFn k.1 ++ List.ofFn k.2) := by
  rw [BitString.eval_sampleList, BitString.uniformList]
  relabel_uniform (Fin.appendEquiv (α := Bool) n n) with k
  exact (List.ofFn_fin_append k.1 k.2).symm

/-- Encodings of `boundedBitWordValid id ℓ` messages under `cmacRpfWord` lie in the padded block
domain `nonemptyBlockWordValid id (fun i => ℓ i + 1)`. -/
theorem nonemptyBlockWordValid_cmacRpfWord {ℓ : ℕ → ℕ} {n : ℕ} (key msg : List Bool)
    (hmsg : boundedBitWordValid id ℓ n msg = true) :
    nonemptyBlockWordValid id (fun i => ℓ i + 1) n (cmacRpfWord n key msg) = true := by
  have hm : 0 < n ∧ msg.length ≤ n * ℓ n := by
    simpa [boundedBitWordValid, id_eq, Bool.and_eq_true, decide_eq_true_eq] using hmsg
  rcases hm with ⟨hn, hlen⟩
  let k1 := BitString.ofList n key
  let k2 := BitString.ofList n (key.drop n)
  let blocks := cmacRpf n (k1, k2) msg
  have hne : blocks ≠ [] := (isRandPrefixFreeEncoding_cmacRpf hn).ne_nil (k1, k2) msg
  have hlenB : blocks.length ≤ ℓ n + 1 :=
    length_cmacRpf_le hn (Nat.succ_pos (ℓ n)) _ (hlen.trans (Nat.mul_le_mul_left n (Nat.le_succ _)))
  have hword : (cmacRpfWord n key msg).length = blocks.length * n := by
    dsimp only [blocks, k1, k2]
    rw [cmacRpfWord_eq_ofList n key msg]
    simp [List.length_flatMap, List.length_ofFn]
  simp only [nonemptyBlockWordValid_spec, id_eq, hword]
  exact ⟨Nat.mul_pos (List.length_pos_of_ne_nil hne) hn,
    Nat.dvd_of_mod_eq_zero (Nat.mul_mod_left _ _), Nat.mul_le_mul_right n hlenB⟩

/-- `cmacRpfWord n` with uniform `2 * n`-bit masks is a `2⁻¹ ^ n`-randomized prefix-free encoding
on `boundedBitWordValid id ℓ`. -/
theorem isRandPrefixFreeEncoding_cmacRpfWord (ℓ : ℕ → ℕ) (n : ℕ) :
    IsRandPrefixFreeEncoding (ProbComp.eval (BitString.sampleList (n + n)))
      (fun key (q : {w : List Bool // boundedBitWordValid id ℓ n w = true}) =>
        cmacRpfWord n key q.val)
      ((((2 : ℝ≥0) ^ n)⁻¹ : ℝ≥0) : ENNReal) := by
  have hvalidPos (m : {w : List Bool // boundedBitWordValid id ℓ n w = true}) : 0 < n :=
    (of_decide_eq_true m.property).1
  refine ⟨fun key m => ?_, fun a b hab => ?_⟩
  · have hm := nonemptyBlockWordValid_cmacRpfWord key m.val m.property
    exact List.ne_nil_of_length_pos (nonemptyBlockWordValid_spec.mp hm).1
  · have hn := hvalidPos a
    rw [eval_sampleList_cmac_masks, PMF.toOuterMeasure_map_apply]
    have hpre :
        (fun k : BitString n × BitString n =>
          PrefixCompatible (cmacRpfWord n (List.ofFn k.1 ++ List.ofFn k.2) a.val)
            (cmacRpfWord n (List.ofFn k.1 ++ List.ofFn k.2) b.val)) =
        fun k : BitString n × BitString n =>
          PrefixCompatible ((cmacRpf n k a.val).flatMap List.ofFn)
            ((cmacRpf n k b.val).flatMap List.ofFn) := by
      funext ⟨k₁, k₂⟩
      rw [cmacRpfWord_eq_flatMap, cmacRpfWord_eq_flatMap]
    simpa only [Set.preimage_ofPred_eq, hpre, ENNReal.coe_inv (pow_ne_zero n two_ne_zero),
      ENNReal.coe_pow, ENNReal.coe_ofNat] using
      ((isRandPrefixFreeEncoding_cmacRpf hn).flatMap_ofFn hn).prob_le (Subtype.val_injective.ne hab)

/-- The CMAC encoding turns a prefix-free secure PRF on nonempty aligned words into a
secure PRF on bounded bit messages. The two uniform masks are independent of the PRF key.
The encoded domain allows one extra block for padding. -/
theorem _root_.Cslib.Crypto.PrefixFreePseudorandomFunctionOn.cmacRpfWord_indistinguishable
    {F : List Bool → List Bool → List Bool} {ℓ : ℕ → ℕ}
    (hF : PrefixFreePseudorandomFunctionOn (nonemptyBlockWordValid id (fun i => ℓ i + 1)) id F)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (randomizedPrecompositionRealGame
        (fun n => BitString.sampleList (n + n)) (boundedBitWordValid id ℓ) cmacRpfWord F A n))
      (fun A n => ProbComp.eval (prfIdealGameOn (boundedBitWordValid id ℓ) id A n))
      (IsOraclePPT (Operation := Unit) encBool) := by
  refine randomizedPrecomposition_indistinguishable (encode := cmacRpfWord) (outLen := id)
    (isPPTOn_sampleList.preprocess (by fun_prop)) ?_ computableInPolyTime_cmacRpfWord
    (by fun_prop) (isRandPrefixFreeEncoding_cmacRpfWord ℓ)
    (fun _ key _ msg hmsg => nonemptyBlockWordValid_cmacRpfWord key msg hmsg)
    negligible_inv_two_pow hF
  polytime [boundedBitWordValid]

/-- Independent-mask word-model security, a step toward the analysis of CMAC in
[BonehShoup2023], v0.6, §6.10, pp. 241–243, tracked in #5801. The game samples the CBC key and
both `n`-bit masks independently and uses the full CBC output. Valid messages have at most
`ℓ n * n` bits at positive security levels. Even at cap zero the empty message uses one padded
block. The ideal oracle answers with uniform `n`-bit words. The domain is empty at level zero. -/
theorem _root_.Cslib.Crypto.PseudorandomFunction.cmacIndependentMasks_word_indistinguishable
    {F : List Bool → List Bool → List Bool} (hF : PseudorandomFunction F) {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (randomizedPrecompositionRealGame
        (fun n => BitString.sampleList (n + n)) (boundedBitWordValid id ℓ) cmacRpfWord
        (cbcMacFamily F) A n))
      (fun A n => ProbComp.eval (prfIdealGameOn (boundedBitWordValid id ℓ) id A n))
      (IsOraclePPT (Operation := Unit) encBool) := by
  have hCBC := hF.prefixFreePRF_cbcMac (hℓ.unary_add' (ComputableInPolyTime.const 1))
  exact hCBC.cmacRpfWord_indistinguishable hℓ

end Cslib.Crypto.PRF
