/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.Precomposition
public import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Foundations.Data.BitString.List.LowBits
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Length-prepending PRF composition

`prependLengthWord` writes the number of payload blocks as a single little-endian block.
This is Method 1 in [BonehShoup2023], Section 6.6.1 (printed p. 235).
The associated composition theorem extends a prefix-free PRF to bounded aligned words.

## Main results

* `eq_of_prependLengthWord_prefix`: at representable caps, an encoded prefix of an
  encoded bounded aligned word has the same payload.
* `nonemptyBlockWordValid_prependLengthWord_eq`: a positive-width header takes one
  extra block in the target domain.
-/

public section

namespace Cslib.Crypto

open PRF Probability Turing.MultiTapeTM

/-- Prepend the `n`-bit little-endian binary block count `BitString.lowBits n (msg.length / n)` to
`msg` ([BonehShoup2023], Section 6.6.1, Method 1, printed p. 235). -/
@[expose]
def prependLengthWord (n : ℕ) (msg : List Bool) : List Bool :=
  BitString.lowBits n (msg.length / n) ++ msg

/-- If the length-prepended word for `x` is a prefix of the one for a bounded aligned word
`y` and the cap fits the header, then `x = y`. -/
theorem eq_of_prependLengthWord_prefix {width cap : ℕ → ℕ} {n : ℕ}
    (hcap : cap n < 2 ^ width n) {x y : List Bool}
    (hy : boundedBlockWordValid width cap n y = true)
    (hprefix : prependLengthWord (width n) x <+: prependLengthWord (width n) y) :
    x = y := by
  let w := width n
  have hya := (boundedBlockWordValid_spec.mp hy).1
  have hxy : x.length ≤ y.length := by
    have hlen := hprefix.length_le
    simp only [prependLengthWord, List.length_append, BitString.length_lowBits] at hlen
    omega
  have hyc := boundedBlockWordValid_blockCount_le hy
  have hxc : x.length / w ≤ cap n := (Nat.div_le_div_right hxy).trans hyc
  have header (word : List Bool) :
      (prependLengthWord w word).take w =
        BitString.lowBits w (word.length / w) := by
    rw [prependLengthWord, List.take_append_of_le_length (by simp),
      List.take_of_length_le (by simp)]
  have hheaders := hprefix.take w
  rw [header, header] at hheaders
  have hcount := BitString.lowBits_injective_of_lt (hxc.trans_lt hcap) (hyc.trans_lt hcap)
    (hheaders.eq_of_length (by simp))
  have hyx : y.length ≤ x.length := calc
    y.length = y.length / w * w := (Nat.div_mul_cancel hya).symm
    _ = x.length / w * w := by rw [hcount]
    _ ≤ x.length := Nat.div_mul_le_self _ _
  have hlen := le_antisymm hxy hyx
  have hword := hprefix.eq_of_length
    (by simp only [prependLengthWord, List.length_append, BitString.length_lowBits, hlen])
  change x.length / width n = y.length / width n at hcount
  simpa only [prependLengthWord, hcount, List.append_cancel_left_eq] using hword

/-- At positive width, allowing one further block in the target recognizer accounts
exactly for the length header. -/
theorem nonemptyBlockWordValid_prependLengthWord_eq {width cap : ℕ → ℕ} {n : ℕ}
    (hn : 0 < width n) (word : List Bool) :
    nonemptyBlockWordValid width (fun k => cap k + 1) n (prependLengthWord (width n) word) =
      boundedBlockWordValid width cap n word := by
  have hlen : (prependLengthWord (width n) word).length = width n + word.length := by
    simp [prependLengthWord]
  rw [Bool.eq_iff_iff, nonemptyBlockWordValid_spec, boundedBlockWordValid_spec, hlen,
    Nat.add_mul, Nat.one_mul, ← Nat.dvd_add_iff_right (dvd_refl (width n))]
  exact ⟨fun h => ⟨h.2.1, by omega⟩, fun h => ⟨by omega, h.1, by omega⟩⟩

/-- Word-model step toward Theorem 6.8 of [BonehShoup2023], v0.6, via §6.6.1 Method 1
(printed p. 235). Independent source verification and registration are tracked in #5801.

The target accepts one further block for the header and checks the cap. At positive block
width, payload block counts must eventually fit in the header. The empty message is admitted
at positive width, and the domain is empty at width zero. The width schedule is unary
polynomial-time. Security uses strict oracle-PPT word tests and full replies. -/
theorem PrefixFreePseudorandomFunctionOn.precompose_prependLengthWord
    {width cap outLen : ℕ → ℕ} {F : List Bool → List Bool → List Bool}
    (hF : PrefixFreePseudorandomFunctionOn (nonemptyBlockWordValid width (fun n => cap n + 1))
      outLen F)
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hcap : ∀ᶠ n in Filter.atTop, 0 < width n → cap n < 2 ^ width n) :
    PseudorandomFunctionOn (positiveBlockDomain width (boundedBlockWordValid width cap)) outLen
      (fun key word => F key (prependLengthWord (width key.length) word)) := by
  obtain ⟨threshold, hfit⟩ := Filter.eventually_atTop.mp hcap
  let valid := positiveBlockDomain width (boundedBlockWordValid width cap)
  let admitted (n : ℕ) (word : List Bool) := decide (threshold ≤ n) && valid n word
  let guard (n : ℕ) (word : List Bool) :=
    decide (threshold ≤ n ∧ 0 < width n ∧ word.length % width n = 0)
  have hcomp := hF.precompose_prefixFreeEncoding_of_guard (valid := admitted) (guard := guard)
    (encode := fun n => prependLengthWord (width n))
    (by polytime [guard]) (by realize_ppt [prependLengthWord])
    (by
      intro n word hw
      obtain ⟨ht, hv⟩ := Bool.and_eq_true_iff.mp hw
      obtain ⟨hn, hb⟩ := positiveBlockDomain_spec hv
      exact decide_eq_true ⟨of_decide_eq_true ht, hn,
        Nat.mod_eq_zero_of_dvd (boundedBlockWordValid_spec.mp hb).1⟩)
    (by
      intro n word hg
      obtain ⟨ht, hn, _⟩ := of_decide_eq_true hg
      simpa only [admitted, valid, positiveBlockDomain, decide_eq_true ht, decide_eq_true hn,
        Bool.true_and] using nonemptyBlockWordValid_prependLengthWord_eq (cap := cap) hn word)
    (by
      intro n
      refine IsPrefixFreeEncoding.iff_forall_prefix.mpr ⟨?_, ?_⟩
      · intro x hnil
        have hn := (positiveBlockDomain_spec (Bool.and_eq_true_iff.mp x.property).2).1
        have hlen := congrArg List.length hnil
        simp only [prependLengthWord, List.length_append, BitString.length_lowBits,
          List.length_nil] at hlen
        omega
      · intro x y hpre
        obtain ⟨ht, hx⟩ := Bool.and_eq_true_iff.mp x.property
        have hn := (positiveBlockDomain_spec hx).1
        have hyb := (positiveBlockDomain_spec (Bool.and_eq_true_iff.mp y.property).2).2
        exact Subtype.ext
          (eq_of_prependLengthWord_prefix (hfit n (of_decide_eq_true ht) hn) hyb hpre))
  refine ⟨hcomp.polyTime, ?_, ?_⟩
  · intro key word hw
    obtain ⟨hn, hv⟩ := positiveBlockDomain_spec hw
    apply hF.length_eq
    exact (nonemptyBlockWordValid_prependLengthWord_eq hn word).trans hv
  · intro A hA
    refine negligible_of_eventually_le (hcomp.secure A hA) ?_
    filter_upwards [Filter.eventually_ge_atTop threshold] with n hn
    simp only [prfRealGameOn, prfIdealGameOn, admitted, valid, decide_eq_true hn, Bool.true_and]
    exact le_rfl

end Cslib.Crypto
