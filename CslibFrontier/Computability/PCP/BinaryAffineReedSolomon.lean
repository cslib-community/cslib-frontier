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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.PCP.ReedSolomonEncodedVerifier
import CslibFrontier.Computability.PolyTime.BinaryField

/-!
# A binary affine verifier with encoded Reed–Solomon subchecks

Use the supplied ordered basis and the modulus of the affine evaluation data for both
Reed–Solomon subchecks. Their data channels are the labeling and quotient channels,
respectively. The auxiliary proof channels are distinct. The two checks use their
designated prefixes of the shared affine tape and enforce the Reed–Solomon verifier's
native one-eighth cutoff. This module supplies the executable composition and its time
bound. Realizing the affine consistency step with its source degree cutoffs is tracked in #8457.

## Main results

* `isOraclePPTOn_binaryAffineReedSolomonRandomCheck`: strict oracle time for the composition.
-/

public section

namespace Cslib.PCP

open Probability Turing.MultiTapeTM ComputableInPolyTime

private abbrev Channel := AffineProximityWordOp Unit Unit

private def reedSolomonSubcheck {α : Type} (dataChannel proofChannel : Channel)
    (prepare : α → BinaryAffineVerifierInput) (basisWords : α → List (List Bool))
    (p : α × List Bool) : WordOracleComp Channel Bool :=
  let tail := (prepare p.1).modulusTail
  reedSolomonEncodedOracleCheckOnTapeWithChannels dataChannel proofChannel tail.length
    (BinaryField.powerMulTable (tail ++ [true])) (basisWords p.1) p.2

/-- Use fixed-tape encoded Reed–Solomon checks for both the labeling and quotient words.
The affine preparation supplies the shared-tape prefix lengths. The supplied basis words
are used for both checks, with distinct auxiliary proof channels. -/
noncomputable def binaryAffineReedSolomonRandomCheck {α : Type}
    (prepare : α → BinaryAffineVerifierInput) (basisWords : α → List (List Bool))
    (a : α) : WordOracleComp (AffineProximityWordOp Unit Unit) Bool :=
  binaryAffineRandomCheck (.inl (.inl ())) (.inr (.inl ())) (.inr (.inr (.inl ()))) prepare
    (reedSolomonSubcheck (.inl (.inl ())) (.inl (.inr ())) prepare basisWords)
    (reedSolomonSubcheck (.inr (.inr (.inl ()))) (.inr (.inr (.inr ()))) prepare basisWords) a

private theorem isOraclePPTOn_reedSolomonSubcheck {α : Type} {input : α ↪ List Bool}
    (dataChannel proofChannel : Channel)
    {prepare : α → BinaryAffineVerifierInput} {basisWords : α → List (List Bool)}
    (hprepare : ComputableInPolyTime prepare input BinaryAffineVerifierInput.enc)
    (hbasis : ComputableInPolyTime basisWords input (encList encBits)) :
    IsOraclePPTOn (encProd input encBits) encBool
      (reedSolomonSubcheck dataChannel proofChannel prepare basisWords) := by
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

end Cslib.PCP
