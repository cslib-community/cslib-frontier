/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.KZG
public import CslibFrontierTests.Crypto.PrimeFieldGroups
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete and Boundary Tests for KZG Polynomial Commitments

Concrete `ZMod 11` pairing tests reusing `CslibFrontierTests.Crypto.PrimeFieldGroups.primeFields`:
1. Single-point concrete `kzgVerifySingle` evaluation via `decide`
   (`kzgVerifySingle_concrete_decide`).
2. Equivocation `1`-SDH witness extraction (`extractTrapdoor_of_equivocation`, tested by
   `kzgExtractTrapdoor_equivocation_zmod11`) recovering `(7 - 4)⁻¹ = 4 : ZMod 11`.
3. Negative and boundary checks for wrong evaluation (`kzgVerifySingle_wrong_value_false`),
   wrong proof (`kzgVerifySingle_wrong_proof_false`), and degree-bound overflow
   (`kzgCommit_degree_overflow_mismatch` with `f.natDegree > d`).
-/

public section

namespace CslibFrontierTests.Crypto.KZG

open Cslib Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.KZG Polynomial Turing.MultiTapeTM
open CslibFrontierTests.Crypto.PrimeFieldGroups

/-- Encoded multiplication modulo `p` on binary representations. -/
def kzgPairEncoded : PrimeDesc × List Bool × List Bool → List Bool
  | (p, x, y) => ((ofBits x * ofBits y) % p.val).bits

/-- Toy prime-order symmetric pairing over `ZMod p` for concrete KZG tests. -/
abbrev testPairing : PairingGroupFamily :=
  PairingGroupFamily.ofSmulGenerator primeFields primeFields.self primeFields.self
    (fun _ u v => u * v)
    (fun _ α β => by simp [primeFields, self])
    kzgPairEncoded
    (fun p u v => by
      have : NeZero p.val := ⟨p.property.ne_zero⟩
      simp only [kzgPairEncoded, primeFields, self, ofBits_bits, ZMod.val_mul])
    (by
      have hp := ComputableInPolyTime.id' (encIn := encDescBitsPair encPrime)
      exact (ComputableInPolyTime.binary_mod'
        (ComputableInPolyTime.binary_mul'
          (Decoder.nat.computableInPolyTime.comp hp.snd'.fst')
          (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
        (computableInPolyTime_val.comp hp.fst')).encoding_comp)

/-- Test prime group parameter `p = 11`. -/
abbrev d11 : PrimeDesc := ⟨11, by norm_num⟩

local instance : Fact (Nat.Prime 11) := ⟨d11.property⟩

/-- Honest degree-3 SRS over `ZMod 11` with trapdoor `τ = 7`. -/
noncomputable def srs11 : KZGSRS testPairing d11 3 :=
  KZGSRS.setup testPairing d11 3 7

/-- Explicit concrete SRS over `ZMod 11` matching `τ = 7`. -/
def srs11Concrete : KZGSRS testPairing d11 3 where
  g0Pow := ![1, 7, 5, 2]
  g1Tau := 7
  g1Pow := ![1, 7, 5, 2]

theorem kzgVerifySingle_concrete_decide :
    kzgVerifySingle srs11Concrete 3 4 5 3 = true := by
  rw [kzgVerifySingle_eq_true_iff]
  simp only [srs11Concrete, testPairing, PairingGroupFamily.ofSmulGenerator,
    bilinearOfSmulGenerator_apply, primeFields, self, smul_eq_mul, mul_one]
  decide

theorem kzgExtractTrapdoor_equivocation_zmod11 :
    let w := kzgExtractTrapdoor (P := testPairing) (desc := d11) 5 3 8 2
    (7 : ZMod 11) ≠ 4 ∧ w = (7 - 4 : ZMod 11)⁻¹ ∧ w = 4 ∧
      testPairing.pair d11 w (srs11.g1Tau - (4 : ZMod 11) • testPairing.G₁.generator d11) =
        testPairing.GT.generator d11 := by
  have hv1 : kzgVerifySingle srs11 3 4 5 3 = true := by
    rw [kzgVerifySingle_eq_true_iff]
    simp only [srs11, KZGSRS.setup, testPairing, PairingGroupFamily.ofSmulGenerator,
      bilinearOfSmulGenerator_apply, primeFields, self, smul_eq_mul, mul_one]
    decide
  have hv2 : kzgVerifySingle srs11 3 4 8 2 = true := by
    rw [kzgVerifySingle_eq_true_iff]
    simp only [srs11, KZGSRS.setup, testPairing, PairingGroupFamily.ofSmulGenerator,
      bilinearOfSmulGenerator_apply, primeFields, self, smul_eq_mul, mul_one]
    decide
  obtain ⟨hne, hw, hpair⟩ :=
    extractTrapdoor_of_equivocation (P := testPairing) (desc := d11) (d := 3) 7 3 4 5 3 8 2
      (by decide) hv1 hv2
  have hw4 : kzgExtractTrapdoor (P := testPairing) (desc := d11) 5 3 8 2 = 4 := by
    have hmul : (7 - 4 : ZMod 11) * 4 = 1 := by decide
    have hinv : (7 - 4 : ZMod 11)⁻¹ = 4 := inv_eq_of_mul_eq_one_right hmul
    simpa [testPairing, primeFields, hinv] using hw
  exact ⟨hne, by simpa [testPairing, primeFields] using hw, hw4, hpair⟩

theorem kzgVerifySingle_wrong_value_false :
    kzgVerifySingle srs11Concrete 3 4 6 3 = false := by
  simp only [kzgVerifySingle, decide_eq_false_iff_not, srs11Concrete, testPairing,
    PairingGroupFamily.ofSmulGenerator, bilinearOfSmulGenerator_apply, primeFields, self,
    smul_eq_mul, mul_one]
  decide

theorem kzgVerifySingle_wrong_proof_false :
    kzgVerifySingle srs11Concrete 3 4 5 4 = false := by
  simp only [kzgVerifySingle, decide_eq_false_iff_not, srs11Concrete, testPairing,
    PairingGroupFamily.ofSmulGenerator, bilinearOfSmulGenerator_apply, primeFields, self,
    smul_eq_mul, mul_one]
  decide

theorem kzgCommit_degree_overflow_mismatch :
    let srs2 := KZGSRS.setup testPairing d11 2 7
    kzgCommit srs2 (X ^ 3 : Polynomial (ZMod 11)) ≠
      ((X ^ 3 : Polynomial (ZMod 11)).eval 7) • testPairing.G₀.generator d11 := by
  intro srs2 h
  have hc : kzgCommit srs2 (X ^ 3 : Polynomial (ZMod 11)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi : i.val ≠ 3 := by omega
    simp [coeff_X_pow, hi]
  have he : ((X ^ 3 : Polynomial (ZMod 11)).eval 7) • testPairing.G₀.generator d11 =
      (2 : ZMod 11) := by
    simp only [eval_pow, eval_X, smul_eq_mul, mul_one]
    decide
  rw [hc, he] at h
  exact (by decide : (0 : ZMod 11) ≠ 2) h

end CslibFrontierTests.Crypto.KZG
