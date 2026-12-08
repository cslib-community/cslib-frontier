/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.AffineProximityWordCheck
public import CslibFrontier.Computability.PCP.BinaryAffineVerifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.PCP.ReedSolomonEncodedPath
import CslibFrontier.Computability.PCP.ReedSolomonEncodedVerifier
import CslibFrontier.Computability.PolyTime.BinaryField

/-!
# A binary affine verifier with encoded Reed–Solomon subchecks

Use the supplied ordered basis and the modulus of the affine evaluation data for both
Reed–Solomon subchecks. Their data channels are the labeling and quotient channels,
respectively. The auxiliary proof channels are distinct. The two checks use their
designated prefixes of the shared affine tape. The native version tests each word at the
one-eighth cutoff. The paired version also tests each word multiplied by a supplied monomial,
using a separate proof for each multiple. The source-specific choice of exponents and the
affine rejection bound are tracked in #8457.

The full-field paired verifier constructs the coordinate masks and computes the tape widths
and monomial shifts from the supplied affine data and answer degree bound.

## Main definitions

* `binaryAffineCanonicalPairedReedSolomonRandomCheck`: the full-field affine verifier with
  paired checks for the labeling and quotient words.

## Main results

* `isOraclePPTOn_binaryAffineReedSolomonRandomCheck`: strict oracle time for the composition.
* `isOraclePPTOn_binaryAffineCanonicalPairedReedSolomonRandomCheck`: strict oracle time for
  the paired composition, including computation of the binary exponents.
-/

public section

namespace Cslib.PCP

open Probability Turing.MultiTapeTM ComputableInPolyTime

private abbrev Channel := AffineProximityWordOp Unit Unit

private def reedSolomonSubcheck {α Op : Type}
    (prepare : α → BinaryAffineVerifierInput) (basisWords : α → List (List Bool))
    (check : α → ℕ → List (List (List Bool)) → List (List Bool) → List Bool →
      WordOracleComp Op Bool)
    (p : α × List Bool) : WordOracleComp Op Bool :=
  let tail := (prepare p.1).modulusTail
  check p.1 tail.length (BinaryField.powerMulTable (tail ++ [true])) (basisWords p.1) p.2

/-- Use fixed-tape encoded Reed–Solomon checks for both the labeling and quotient words.
The affine preparation supplies the shared-tape prefix lengths. The supplied basis words
are used for both checks, with distinct auxiliary proof channels. -/
noncomputable def binaryAffineReedSolomonRandomCheck {α : Type}
    (prepare : α → BinaryAffineVerifierInput) (basisWords : α → List (List Bool))
    (a : α) : WordOracleComp (AffineProximityWordOp Unit Unit) Bool :=
  binaryAffineRandomCheck (.inl (.inl ())) (.inr (.inl ())) (.inr (.inr (.inl ()))) prepare
    (reedSolomonSubcheck prepare basisWords (fun _ =>
      reedSolomonEncodedOracleCheckOnTapeWithChannels (.inl (.inl ())) (.inl (.inr ()))))
    (reedSolomonSubcheck prepare basisWords (fun _ =>
      reedSolomonEncodedOracleCheckOnTapeWithChannels (.inr (.inr (.inl ())))
        (.inr (.inr (.inr ()))))) a

private theorem isOraclePPTOn_reedSolomonSubcheck {α : Type} {input : α ↪ List Bool}
    (dataChannel proofChannel : Channel)
    {prepare : α → BinaryAffineVerifierInput} {basisWords : α → List (List Bool)}
    (hprepare : ComputableInPolyTime prepare input BinaryAffineVerifierInput.enc)
    (hbasis : ComputableInPolyTime basisWords input (encList encBits)) :
    IsOraclePPTOn (encProd input encBits) encBool
      (reedSolomonSubcheck prepare basisWords (fun _ =>
        reedSolomonEncodedOracleCheckOnTapeWithChannels dataChannel proofChannel)) := by
  have hinput := fst input encBits
  have htail := BinaryAffineVerifierInput.enc_modulusTail_polyTime (hprepare.comp hinput)
  exact isOraclePPTOn_reedSolomonEncodedOracleCheckOnTapeWithChannels dataChannel proofChannel
    (length_bits.comp htail)
    (BinaryField.computableInPolyTime_powerMulTable.comp (htail.bitsAppend (const [true])))
    (hbasis.comp hinput) (snd input encBits)

/-- The assembled shared-tape checker is strict oracle PPT given certificates for the affine
preparation and the framed basis words. Reply handling is bounded on all five channels. -/
theorem isOraclePPTOn_binaryAffineReedSolomonRandomCheck {α : Type} {input : α ↪ List Bool}
    {prepare : α → BinaryAffineVerifierInput} {basisWords : α → List (List Bool)}
    (hprepare : ComputableInPolyTime prepare input BinaryAffineVerifierInput.enc)
    (hbasis : ComputableInPolyTime basisWords input (encList encBits)) :
    IsOraclePPTOn input encBool (binaryAffineReedSolomonRandomCheck prepare basisWords) :=
  isOraclePPTOn_binaryAffineRandomCheck _ _ _ _ _ _ hprepare
    (isOraclePPTOn_reedSolomonSubcheck _ _ hprepare hbasis)
    (isOraclePPTOn_reedSolomonSubcheck _ _ hprepare hbasis)

/-- Check both the labeling and quotient words and their respective monomial multiples.
Both tests of a pair read the same data channel and receive the same tape prefix. Within each
proof channel, `false` selects the original proof and `true` selects the shifted proof. -/
private noncomputable def binaryAffinePairedReedSolomonRandomCheck {α : Type}
    (prepare : α → BinaryAffineVerifierInput) (basisWords : α → List (List Bool))
    (labelingExponent quotientExponent : α → ℕ) (a : α) :
    WordOracleComp (AffineProximityWordOp Bool Bool) Bool :=
  binaryAffineRandomCheck (.inl (.inl ())) (.inr (.inl ())) (.inr (.inr (.inl ()))) prepare
    (reedSolomonSubcheck prepare basisWords (fun x w table basis tape =>
      reedSolomonEncodedOracleCheckOnTapePaired (.inl (.inl ())) (.inl (.inr false))
        (.inl (.inr true)) w table basis tape (labelingExponent x)))
    (reedSolomonSubcheck prepare basisWords (fun x w table basis tape =>
      reedSolomonEncodedOracleCheckOnTapePaired (.inr (.inr (.inl ()))) (.inr (.inr (.inr false)))
        (.inr (.inr (.inr true))) w table basis tape (quotientExponent x))) a

/-- The paired affine checker is strict oracle PPT given polynomial-time preparation of the
affine data, basis words and both binary exponents. It bounds reply handling on every channel. -/
private theorem isOraclePPTOn_binaryAffinePairedReedSolomonRandomCheck
    {α : Type} {input : α ↪ List Bool}
    {prepare : α → BinaryAffineVerifierInput} {basisWords : α → List (List Bool)}
    {labelingExponent quotientExponent : α → ℕ}
    (hprepare : ComputableInPolyTime prepare input BinaryAffineVerifierInput.enc)
    (hbasis : ComputableInPolyTime basisWords input (encList encBits))
    (hlabeling : ComputableInPolyTime labelingExponent input encNat)
    (hquotient : ComputableInPolyTime quotientExponent input encNat) :
    IsOraclePPTOn input encBool (binaryAffinePairedReedSolomonRandomCheck prepare basisWords
      labelingExponent quotientExponent) := by
  have hinput := fst input encBits
  have htail := BinaryAffineVerifierInput.enc_modulusTail_polyTime (hprepare.comp hinput)
  have hcheck (data original shifted : AffineProximityWordOp Bool Bool) {exponent : α → ℕ}
      (h : ComputableInPolyTime exponent input encNat) :=
    isOraclePPTOn_reedSolomonEncodedOracleCheckOnTapePaired data original shifted
      (length_bits.comp htail)
      (BinaryField.computableInPolyTime_powerMulTable.comp (htail.bitsAppend (const [true])))
      (hbasis.comp hinput) (snd input encBits) (h.comp hinput)
  exact isOraclePPTOn_binaryAffineRandomCheck _ _ _ _ _ _ hprepare
    (hcheck _ _ _ hlabeling) (hcheck _ _ _ hquotient)

private def canonicalPreparation (input : BinaryAffineVerifierInput) : BinaryAffineVerifierInput :=
  let width := input.modulusTail.length
  let coins := reedSolomonTapeBudget width
  { input with labelingWidth := coins, quotientWidth := coins, pointWidth := width }

private theorem canonicalPreparation_polyTime : ComputableInPolyTime canonicalPreparation
    BinaryAffineVerifierInput.enc BinaryAffineVerifierInput.enc := by
  have htail := BinaryAffineVerifierInput.enc_modulusTail_polyTime id'
  have hw := length_bits.comp htail
  have hcoins := computableInPolyTime_reedSolomonTapeBudget.comp hw
  exact BinaryAffineVerifierInput.enc_mk_polyTime htail
    (BinaryAffineVerifierInput.enc_roots_polyTime id')
    (BinaryAffineVerifierInput.enc_slots_polyTime id')
    (BinaryAffineVerifierInput.enc_terms_polyTime id') hcoins hcoins hw

private def nativeCutoff (p : BinaryAffineVerifierInput) : ℕ :=
  2 ^ p.modulusTail.length / 8

/-- Prepare the paired affine verifier using the supplied modulus tail followed by its monic
leading bit. The constructor uses the full coordinate basis and derives the three tape widths
and the shifts from the affine input and the binary answer degree bound. Each shift is the
native cutoff minus its target cutoff, with natural subtraction giving zero if the target
exceeds the native cutoff. -/
noncomputable def binaryAffineCanonicalPairedReedSolomonRandomCheck {α : Type}
    (prepare : α → BinaryAffineVerifierInput) (answerDegree : α → ℕ) (a : α) :
    WordOracleComp (AffineProximityWordOp Bool Bool) Bool :=
  binaryAffinePairedReedSolomonRandomCheck (canonicalPreparation ∘ prepare)
    (fun x => BitString.listSingles (prepare x).modulusTail.length)
    (fun x => nativeCutoff (prepare x) - (prepare x).roots.length)
    (fun x => nativeCutoff (prepare x) -
      (prepare x).slots.length * answerDegree x * ((prepare x).roots.length - 1)) a

/-- The full-field verifier is strict oracle PPT in the encoded affine data and binary answer
degree bound. The field-size power is kept in binary when computing the shifts. -/
theorem isOraclePPTOn_binaryAffineCanonicalPairedReedSolomonRandomCheck
    {α : Type} {input : α ↪ List Bool}
    {prepare : α → BinaryAffineVerifierInput} {answerDegree : α → ℕ}
    (hprepare : ComputableInPolyTime prepare input BinaryAffineVerifierInput.enc)
    (hdegree : ComputableInPolyTime answerDegree input encNat) :
    IsOraclePPTOn input encBool (binaryAffineCanonicalPairedReedSolomonRandomCheck
      prepare answerDegree) := by
  have hw := length_bits.comp (BinaryAffineVerifierInput.enc_modulusTail_polyTime hprepare)
  have hcutoff := binary_div' (binary_two_pow.comp hw) (const 8)
  have hroots := (length_list encBits).comp
    (BinaryAffineVerifierInput.enc_roots_polyTime hprepare)
  have hslots := (length_list AffineLabelSlot.enc).comp
    (BinaryAffineVerifierInput.enc_slots_polyTime hprepare)
  have hquotient := binary_mul' (binary_mul' (unary_to_binary.comp hslots) hdegree)
    (unary_to_binary.comp (unary_sub' hroots (const 1)))
  exact isOraclePPTOn_binaryAffinePairedReedSolomonRandomCheck
    (canonicalPreparation_polyTime.comp hprepare) (bitsSingles.comp hw)
    (binary_sub' hcutoff (unary_to_binary.comp hroots)) (binary_sub' hcutoff hquotient)

end Cslib.PCP
