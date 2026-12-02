/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.ThresholdBLS
public import CslibFrontierTests.Crypto.PrimeFieldGroups
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete and Boundary Tests for Threshold BLS Signatures

Concrete `ZMod 11` pairing tests reusing `CslibFrontierTests.Crypto.PrimeFieldGroups.primeFields`:
1. Standard BLS signing, concrete value computation (`blsSign 4 5 = 9`), and tampering rejection.
2. `(2, 3)`-threshold Shamir BLS (`threshold = 1`, `n = 3`) over `ZMod 11`: non-vacuity of
   `Shamir.Params` (`threshold_lt_card`, `point_injective`, `point_nonzero`), negative boundary
   `¬ Shamir.authorized params23 {0}`, concrete quorum aggregation `{0, 1}` and `{1, 2}` both
   evaluating to `9`, and single-share corruption detection.
-/

public section

namespace CslibFrontierTests.Crypto.ThresholdBLS

open Cslib Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily
open Cslib.Crypto.Protocols.SecretSharing Cslib.Crypto.Protocols.ThresholdBLS
open Turing.MultiTapeTM CslibFrontierTests.Crypto.PrimeFieldGroups

/-- Encoded multiplication modulo `p.val` for concrete `ZMod 11` pairing tests. -/
def tblsPairEncoded : PrimeDesc × List Bool × List Bool → List Bool
  | (p, x, y) => ((ofBits x * ofBits y) % p.val).bits

/-- Concrete `PairingGroupFamily` over prime-order `ZMod` additive groups. -/
abbrev testPairing : PairingGroupFamily :=
  PairingGroupFamily.ofSmulGenerator primeFields primeFields.self primeFields.self
    (fun _ u v => u * v)
    (fun _ α β => by simp [primeFields, self])
    tblsPairEncoded
    (fun p u v => by
      have : NeZero p.val := ⟨p.property.ne_zero⟩
      simp only [tblsPairEncoded, primeFields, self, ofBits_bits, ZMod.val_mul])
    (by
      have hp := ComputableInPolyTime.id' (encIn := encDescBitsPair encPrime)
      exact (ComputableInPolyTime.binary_mod'
        (ComputableInPolyTime.binary_mul'
          (Decoder.nat.computableInPolyTime.comp hp.snd'.fst')
          (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
        (computableInPolyTime_val.comp hp.fst')).encoding_comp)

/-- Prime modulus `q = 11` descriptor. -/
abbrev d11 : PrimeDesc := ⟨11, by norm_num⟩

local instance : Fact (Nat.Prime 11) := ⟨d11.property⟩

/-- Concrete `(2, 3)` Shamir parameter witness over `ZMod 11` (`threshold = 1`, points `1, 2, 3`).
-/
def params23 : Shamir.Params (ZMod 11) (Fin 3) where
  threshold := 1
  threshold_lt_card := by decide
  point i := (i.val : ZMod 11) + 1
  point_injective := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd hij (by decide)
  point_nonzero := by
    intro i
    fin_cases i <;> decide

/-- Concrete polynomial tail coefficient `![3]` for `params23`. -/
def coeffs23 : Shamir.Randomness params23 := ![3]

theorem standardBLS_zmod11 :
    let pk := blsPubKey (P := testPairing) (desc := d11) 4
    let sig := blsSign (P := testPairing) (desc := d11) 4 5
    blsVerify pk 5 sig = true ∧
      blsVerify pk 5 (sig + 1) = false ∧
      pk = (4 : ZMod 11) ∧ sig = (9 : ZMod 11) := by
  refine ⟨blsVerify_blsSign (P := testPairing) (desc := d11) 4 5,
    blsVerify_tamper_sig_false (P := testPairing) (desc := d11) 4 5 (by decide), ?_, ?_⟩
  · simp only [blsPubKey, primeFields, PrimeOrderGroupFamily.self, smul_eq_mul, mul_one]
  · simp only [blsSign, smul_eq_mul]
    decide

theorem threshold23_quorum_and_boundary_zmod11 :
    let keys := dealBLSKeys (P := testPairing) (desc := d11) params23 coeffs23 4
    let σ := fun i : Fin 3 =>
      blsSign (P := testPairing) (desc := d11) (Shamir.share params23 coeffs23 4 i) 5
    ¬ Shamir.authorized params23 {0} ∧
      blsAggregateSig (P := testPairing) (desc := d11) params23 {0, 1} σ = (9 : ZMod 11) ∧
      blsAggregateSig (P := testPairing) (desc := d11) params23 {1, 2} σ = (9 : ZMod 11) ∧
      blsVerify keys.pk 5 (blsAggregateSig (P := testPairing) (desc := d11) params23 {0, 1} σ) =
        true := by
  have hunauth0 : ¬ Shamir.authorized params23 {0} := by
    change ¬ params23.threshold < ({0} : Finset (Fin 3)).card
    decide
  have hauth01 : Shamir.authorized params23 {0, 1} := by
    change params23.threshold < ({0, 1} : Finset (Fin 3)).card
    decide
  have hauth12 : Shamir.authorized params23 {1, 2} := by
    change params23.threshold < ({1, 2} : Finset (Fin 3)).card
    decide
  have hpart : ∀ i : Fin 3,
      blsVerifyPartial (dealBLSKeys (P := testPairing) (desc := d11) params23 coeffs23 4) i 5
        (blsSign (P := testPairing) (desc := d11) (Shamir.share params23 coeffs23 4 i) 5) =
        true :=
    fun i => blsVerifyPartial_honest (P := testPairing) (desc := d11) params23 coeffs23 4 i 5
  have hsig : blsSign (P := testPairing) (desc := d11) 4 5 = (9 : ZMod 11) := by
    simp only [blsSign, smul_eq_mul]
    decide
  refine ⟨hunauth0, ?_, ?_,
    blsVerify_blsAggregateSig (P := testPairing) (desc := d11) params23 coeffs23 4 hauth01 5 _
      (fun i _ => hpart i)⟩
  · exact (blsAggregateSig_eq_blsSign (P := testPairing) (desc := d11) params23 coeffs23 4
      hauth01 5 _ (fun i _ => hpart i)).trans hsig
  · exact (blsAggregateSig_eq_blsSign (P := testPairing) (desc := d11) params23 coeffs23 4
      hauth12 5 _ (fun i _ => hpart i)).trans hsig

theorem threshold23_tamper_detected_zmod11 :
    let keys := dealBLSKeys (P := testPairing) (desc := d11) params23 coeffs23 4
    let σ := fun i : Fin 3 =>
      blsSign (P := testPairing) (desc := d11) (Shamir.share params23 coeffs23 4 i) 5
    blsVerifyPartial keys 0 5 (σ 0 + 1) = false ∧
      blsAggregateSig (P := testPairing) (desc := d11) params23 {0, 1}
          (Function.update σ 0 (σ 0 + 1)) ≠
        blsAggregateSig (P := testPairing) (desc := d11) params23 {0, 1} σ := by
  refine ⟨blsVerifyPartial_tamper_false (P := testPairing) (desc := d11) params23 coeffs23 4 0
      (5 : testPairing.G₀.Carrier d11) (by decide),
    blsAggregateSig_tampered_ne (P := testPairing) (desc := d11) params23 {0, 1} _ (by simp)
      (by decide)⟩

end CslibFrontierTests.Crypto.ThresholdBLS
