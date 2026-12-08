/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.PRF.PMAC0.MaskReduction
public import CslibFrontier.Probability.HashFamily
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Tactic.PolyTime

/-!
# Tagged word domain for the PMAC0 mask

The inner mask of [BonehShoup2023], v0.6, §7.3.3, printed p. 266, takes a residue
and a position. The word game recognizes their canonical encoding and bounds
the collision probability under the fair-bit mask draw.

## Main definitions

* `Cslib.Crypto.PRF.pmac0TaggedWordValid`: the domain test for the inner wrapper.

## Main results

* `Cslib.Crypto.PRF.pmac0TaggedWordValid_iff`: the test recognizes the tagged residue words.
* `Cslib.Crypto.PRF.computableInPolyTime_pmac0TaggedWordValid`: the test runs in polynomial time.
* `Cslib.Crypto.PRF.isUniversalHash_pmac0MaskedWord`: the uniform-residue collision bound.
* `Cslib.Crypto.PRF.isUniversalHash_pmac0MaskWordHash`: the fair-bit mask has collision
  probability at most `1 / p + 1 / 2 ^ n` on distinct valid requests.
-/

public section

namespace Cslib.Crypto.PRF

open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal

/-- Check that the padded unary position is below the cap and the binary residue is
below the modulus. Re-encoding checks the canonical tag and binary padding. -/
@[expose] def pmac0TaggedWordValid (p ℓ width : ℕ) (word : List Bool) : Bool :=
  let i := (word.take ℓ).count true
  let a := BitString.binaryValue (word.drop ℓ)
  decide (i < ℓ) && decide (a < p) &&
    decide (word = UHF.xorHashTaggedWord ℓ (BitString.binaryWord width a) i)

/-- The valid words represent exactly one residue and one position below the block cap.
A modulus that fits in the declared width gives fixed-width binary blocks. -/
theorem pmac0TaggedWordValid_iff {p ℓ width : ℕ} [NeZero p] {word : List Bool} :
    pmac0TaggedWordValid p ℓ width word = true ↔
      ∃ (block : ZMod p) (i : Fin ℓ),
        word = UHF.xorHashTaggedWord ℓ (BitString.binaryWord width block.val) i.val := by
  simp only [pmac0TaggedWordValid, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hi, ha⟩, hword⟩
    exact ⟨_, ⟨_, hi⟩, (ZMod.val_natCast_of_lt ha).symm ▸ hword⟩
  · rintro ⟨block, i, rfl⟩
    simp [UHF.count_take_xorHashTaggedWord i.isLt.le, UHF.drop_xorHashTaggedWord i.isLt.le,
      i.isLt, ZMod.val_lt block]

/-- The scheduled test runs in polynomial time with a binary modulus, unary cap and unary
residue width. -/
theorem computableInPolyTime_pmac0TaggedWordValid {p ℓ width : ℕ → ℕ}
    (hp : ComputableInPolyTime p encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hwidth : ComputableInPolyTime width encUnary encUnary) :
    ComputableInPolyTime (fun x => pmac0TaggedWordValid (p x.1) (ℓ x.1) (width x.1) x.2)
      (encProd encUnary encBits) encBool := by
  let enc := encProd encUnary encBits
  have hcap := hℓ.comp (ComputableInPolyTime.fst encUnary encBits)
  have hidx : ComputableInPolyTime
      (fun x : ℕ × List Bool => (x.2.take (ℓ x.1)).count true) enc encUnary :=
    .bitsCountWithInput (by polytime) (.const true)
  have hres : ComputableInPolyTime
      (fun x : ℕ × List Bool => BitString.binaryValue (x.2.drop (ℓ x.1))) enc encNat :=
    ComputableInPolyTime.bitsBinaryValue.comp (by polytime)
  have hblock := Complexity.binaryWord_polyTime (hwidth.comp (.fst _ _)) hres
  unfold pmac0TaggedWordValid
  refine ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.unary_lt' hidx hcap).prod
        (ComputableInPolyTime.binary_lt' hres (hp.comp (.fst _ _))))).prod ?_)
  refine ComputableInPolyTime.decide_eq' (.snd _ _) ?_
  unfold UHF.xorHashTaggedWord
  exact ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsAppend
    ((ComputableInPolyTime.bitsReplicate true).comp hidx)
    ((ComputableInPolyTime.bitsReplicate false).comp (.unary_sub' hcap hidx))) hblock

/-- The affine evaluator on canonical tagged words has collision bound `1/p`
under a uniform residue key and the textbook's position cap. -/
theorem isUniversalHash_pmac0MaskedWord (p ℓ width : ℕ) [Fact p.Prime] (hcap : ℓ ≤ p) :
    IsUniversalHash (PMF.uniformOfFintype (ZMod p))
      (fun mask (word : {w // pmac0TaggedWordValid p ℓ width w = true}) =>
        pmac0MaskedWord ⟨p, ℓ, width, mask.val, word.val⟩)
      (1 / (p : ℝ≥0∞)) := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  intro word word' hne
  obtain ⟨b, i, hb⟩ := pmac0TaggedWordValid_iff.mp word.property
  obtain ⟨b', i', hb'⟩ := pmac0TaggedWordValid_iff.mp word'.property
  have hpair : (b, i) ≠ (b', i') := by
    intro he
    apply hne
    apply Subtype.ext
    rw [hb, hb']
    cases he
    rfl
  refine le_trans ?_ ((isUniversalHash_pmac0MaskedBlock hcap) (b, i) (b', i') hpair)
  apply PMF.toOuterMeasure_mono
  intro key ⟨hcollision, _⟩
  simp only [Set.mem_ofPred_eq, hb, hb', pmac0MaskedWord_tagged] at hcollision
  apply ZMod.val_injective
  simpa only [BitString.binaryValue_binaryWord] using congrArg BitString.binaryValue hcollision

/-- With the textbook's prime modulus and position cap, the affine mask on valid words is
almost universal under the actual fair-bit draw. The `2⁻ⁿ` term is the sampling error. -/
theorem isUniversalHash_pmac0MaskWordHash (p ℓ width n : ℕ) [Fact p.Prime] (hcap : ℓ ≤ p) :
    IsUniversalHash (ProbComp.eval (BitString.sampleList (pmac0MaskKeyWidth p n)))
      (fun key (word : {w // pmac0TaggedWordValid p ℓ width w = true}) =>
        pmac0MaskWordHash (fun _ => p) (fun _ => ℓ) (fun _ => width) n key word.val)
      ((p : ℝ≥0∞)⁻¹ + 1 / 2 ^ n) := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  intro word word' hne
  let event : Set (ZMod p) := {mask | pmac0MaskedWord ⟨p, ℓ, width, mask.val, word.val⟩ =
    pmac0MaskedWord ⟨p, ℓ, width, mask.val, word'.val⟩}
  have hmeasure := (closeTo_uniform_pmac0MaskKey p n).symm event
  rw [PMF.toOuterMeasure_map_apply] at hmeasure
  rw [← one_div (p : ℝ≥0∞)]
  have hUniform := isUniversalHash_pmac0MaskedWord p ℓ width hcap word word' hne
  simpa only [event, Set.preimage, Set.mem_ofPred_eq, pmac0MaskWordHash, ZMod.val_natCast]
    using hmeasure.trans (add_le_add hUniform le_rfl)

end Cslib.Crypto.PRF
