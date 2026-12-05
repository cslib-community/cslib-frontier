/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.Pairing.SOK
import CslibFrontierTests.Crypto.BLSSignature
import CslibFrontierTests.Crypto.PrimeFieldGroups
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Tactic.PPT

/-!
# Passive SOK key-exchange step: boundary and nonvacuity checks

Concrete checks for `CslibFrontier.Crypto.Computational.Pairing.SOK`:

1. **`decide` algebraic and degeneracy boundaries (`d₇`):** ordered key agreement
   `pair (msk • hA) hB = pair hA (msk • hB)`, `msk = 0` zero collapse, `hA = 0` collapse, and
   mismatched `msk ≠ msk'` disagreement on a private `ZMod p` pairing fixture.
2. **Fixed-group `EavSecure` nonvacuity:** derives `not_sokKeyExchange_eavSecure_const` by reusing
   `CslibFrontierTests.Crypto.BLSSignature.not_decisionBDH_const` through the PPT inverse of
   `sokEavToDBDH`.
-/

namespace CslibFrontierTests.Crypto.SakaiOhgishiKasahara

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PairingGroupFamily
open Cslib.Crypto.KeyExchange CslibFrontierTests.Crypto.PrimeFieldGroups
open Turing.MultiTapeTM

private abbrev d₇ : PrimeDesc := ⟨7, by decide⟩

private def primePairEncoded : PrimeDesc × List Bool × List Bool → List Bool
  | (p, x, y) => ((ofBits x * ofBits y) % p.val).bits

private noncomputable abbrev primePairing : PairingGroupFamily where
  G₀ := primeFields
  G₁ := primeFields.self
  GT := primeFields.self
  pair d := LinearMap.mul (ZMod d.val) (ZMod d.val)
  pair_generator _ := by
    simp only [primeFields, PrimeOrderGroupFamily.self, LinearMap.mul_apply', mul_one]
  pairEncoded := primePairEncoded
  pairEncoded_encode p u v := by
    have : NeZero p.val := ⟨p.property.ne_zero⟩
    simp only [primePairEncoded, primeFields, PrimeOrderGroupFamily.self, LinearMap.mul_apply',
      ofBits_bits, ZMod.val_mul]
  computableInPolyTime_pairEncoded := by
    have hp := ComputableInPolyTime.id' (encIn := encDescBitsPair encPrime)
    exact (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_mul'
        (Decoder.nat.computableInPolyTime.comp hp.snd'.fst')
        (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
      (computableInPolyTime_val.comp hp.fst')).encoding_comp

/-! ### Concrete `decide` boundary witnesses on `ZMod 7` -/

example :
    primePairing.pair d₇ ((3 : ZMod 7) • (2 : ZMod 7)) (5 : ZMod 7) =
      primePairing.pair d₇ (2 : ZMod 7) ((3 : ZMod 7) • (5 : ZMod 7)) ∧
    (∀ a b : ZMod 7, primePairing.pair d₇ ((0 : ZMod 7) • a) b = 0) ∧
    primePairing.pair d₇ ((3 : ZMod 7) • (0 : ZMod 7)) (5 : ZMod 7) = 0 ∧
    primePairing.pair d₇ ((3 : ZMod 7) • (2 : ZMod 7)) (5 : ZMod 7) ≠
      primePairing.pair d₇ (2 : ZMod 7) ((4 : ZMod 7) • (5 : ZMod 7)) := by
  decide

/-! ### Fixed-group passive eavesdropper nonvacuity via `BLSSignature.not_decisionBDH_const` -/

open scoped KeyExchange in
/-- On a constant group `d`, passive security of `sokKeyExchange` fails by reduction from
`BLSSignature.not_decisionBDH_const` through the PPT inverse of `sokEavToDBDH`. -/
public theorem not_sokKeyExchange_eavSecure_const (P : PairingGroupFamily) (d : P.G₀.Desc) :
    ¬ (P.sokKeyExchange fun _ => PMF.pure d).EavSecure
        P.encSOKTranscript P.encSOKKey fun _ => P.sokIdealKey := by
  intro hsec
  refine BLSSignature.not_decisionBDH_const P d fun D hD => ?_
  let A : Eavesdropper P.SOKTranscript P.SOKKey :=
    fun n v => D n v.transcript.groupParameters v.transcript.masterPubZero
      v.transcript.masterPubOne v.transcript.aliceShare v.transcript.bobShare v.key
  have hkey : ComputableInPolyTime
      (fun p : ℕ × View P.SOKTranscript P.SOKKey =>
        P.GT.encode p.2.transcript.groupParameters p.2.key)
      (encEavInput P.encSOKTranscript P.encSOKKey) encBits := by
    change ComputableInPolyTime
      (fun p : ℕ × View P.SOKTranscript P.SOKKey => P.encSOKKey p.2.transcript p.2.key) _ _
    fun_prop
  have hA : A.IsPPT P.encSOKTranscript P.encSOKKey :=
    IsPPTOn.preprocess (input := encEavInput P.encSOKTranscript P.encSOKKey) hD
      (prepare := fun p : ℕ × View P.SOKTranscript P.SOKKey =>
        (⟨p.1, p.2.transcript.groupParameters, p.2.transcript.masterPubZero,
          p.2.transcript.masterPubOne, p.2.transcript.aliceShare, p.2.transcript.bobShare,
          p.2.key⟩ : P.DBDHInput))
      (by fun_prop)
  have hEq : P.sokEavToDBDH A = D := rfl
  simpa only [realGame_sokKeyExchange, idealGame_sokKeyExchange, hEq] using hsec A hA

end CslibFrontierTests.Crypto.SakaiOhgishiKasahara
