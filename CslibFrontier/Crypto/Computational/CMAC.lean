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
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PolyTime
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

private theorem eval_sampleList_cmac_masks (n : ℕ) :
    ProbComp.eval (BitString.sampleList (n + n)) =
      (PMF.uniformOfFintype (BitString n × BitString n)).map
        (fun k => List.ofFn k.1 ++ List.ofFn k.2) := by
  rw [BitString.eval_sampleList, BitString.uniformList,
    ← PMF.uniformOfFintype_map_equiv (Fin.appendEquiv (α := Bool) n n), PMF.map_comp]
  congr 1 with k : 1
  exact List.ofFn_fin_append k.1 k.2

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
  have htarget := hF.prefixFreePRF_cbcMac (hℓ.unary_add' (ComputableInPolyTime.const 1))
  refine randomizedPrecomposition_indistinguishable (ε := fun n => ((2 : ℝ≥0) ^ n)⁻¹)
    (isPPTOn_sampleList.preprocess (by fun_prop)) ?_ computableInPolyTime_cmacRpfWord
    (by fun_prop) ?_ ?_ negligible_inv_two_pow htarget
  · polytime [boundedBitWordValid]
  · intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have empty (msg : {w : List Bool // boundedBitWordValid id ℓ 0 w = true}) : False := by
        simpa [boundedBitWordValid] using msg.property
      exact ⟨fun _ msg => (empty msg).elim, fun {a _} _ => (empty a).elim⟩
    have h := (isRandPrefixFreeEncoding_cmacRpf hn).flatMap_ofFn hn
    refine ⟨?_, ?_⟩
    · intro key msg
      rw [cmacRpfWord_eq_ofList n]
      exact h.ne_nil _ msg.val
    · intro a b hab
      rw [eval_sampleList_cmac_masks, PMF.toOuterMeasure_map_apply]
      simpa only [Set.preimage_ofPred_eq, cmacRpfWord_eq_flatMap,
        ENNReal.coe_inv (pow_ne_zero n two_ne_zero), ENNReal.coe_pow, ENNReal.coe_ofNat] using
        h.prob_le (Subtype.val_injective.ne hab)
  · intro n key _ msg hm
    obtain ⟨hn, hm⟩ := of_decide_eq_true hm
    change 0 < n at hn
    change msg.length ≤ n * ℓ n at hm
    let masks := (BitString.ofList n key, BitString.ofList n (key.drop n))
    rw [cmacRpfWord_eq_ofList n]
    change cbcBlockValid (fun i => ℓ i + 1) n ((cmacRpf n masks msg).flatMap List.ofFn) = true
    have h := (isRandPrefixFreeEncoding_cmacRpf hn).flatMap_ofFn hn
    simp only [cbcBlockValid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨⟨List.length_pos_iff.mpr (h.ne_nil masks msg), ?_⟩, ?_⟩
    · simp [List.length_flatMap]
    · have hcap := hm.trans (Nat.mul_le_mul_left n (Nat.le_succ (ℓ n)))
      simpa [List.length_flatMap] using
        Nat.mul_le_mul_right n (length_cmacRpf_le hn (Nat.succ_pos (ℓ n)) masks hcap)

end Cslib.Crypto.PRF
