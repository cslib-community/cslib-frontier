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
1. Single-point `kzgCommit`, `kzgOpenSingle`, `kzgVerifySingle` (both theorem-driven and kernel
   `decide` evaluation), plus `Add`/`SMul` commitment and opening homomorphisms.
2. Integration with `PolyCommitScheme` (`kzgScheme_evalComplete`, `kzgScheme_openValueCorrect`,
   `kzgScheme_evaluationBindingExtract`).
3. Batch multi-point opening on `S = {1, 3}` (`kzgVerifyMulti_openMulti`), singleton correspondence
   (`kzgVerifyMulti_singleton`), and multi-point divisor trapdoor extraction.
4. Equivocation `1`-SDH witness extraction (`extractTrapdoor_of_equivocation`) recovering
   `(7 - 4)⁻¹ = 4 : ZMod 11`, plus negative checks for wrong evaluation, wrong proof, and
   degree-bound violation (`f.natDegree > d`).
-/

@[expose] public section

namespace CslibFrontierTests.Crypto.KZG

open Cslib Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.KZG Polynomial Turing.MultiTapeTM
open CslibFrontierTests.Crypto.PrimeFieldGroups

def kzgPairEncoded : PrimeDesc × List Bool × List Bool → List Bool
  | (p, x, y) => ((ofBits x * ofBits y) % p.val).bits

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

abbrev d11 : PrimeDesc := ⟨11, by norm_num⟩

local instance : Fact (Nat.Prime 11) := ⟨d11.property⟩

noncomputable def srs11 : KZGSRS testPairing d11 3 :=
  KZGSRS.setup testPairing d11 3 7

def srs11Concrete : KZGSRS testPairing d11 3 where
  g0Pow := ![1, 7, 5, 2]
  g1Tau := 7
  g1Pow := ![1, 7, 5, 2]

noncomputable def polyF : Polynomial (ZMod 11) :=
  C 2 * X ^ 2 + C 3 * X + C 5

noncomputable def polyG : Polynomial (ZMod 11) :=
  X ^ 3 + C 2 * X + C 1

private theorem polyF_deg : polyF.natDegree ≤ 3 := by
  unfold polyF
  compute_degree!

private theorem polyG_deg : polyG.natDegree ≤ 3 := by
  unfold polyG
  compute_degree!

theorem kzgVerifySingle_polyF_zmod11 :
    kzgVerifySingle srs11 (kzgCommit srs11 polyF) 4 (polyF.eval 4)
      (kzgOpenSingle srs11 polyF 4).proof = true :=
  kzgVerifySingle_openSingle (P := testPairing) (desc := d11) (d := 3) 7 polyF_deg 4

theorem kzgVerifySingle_concrete_decide :
    kzgVerifySingle srs11Concrete 3 4 5 3 = true := by
  rw [kzgVerifySingle_eq_true_iff]
  simp only [srs11Concrete, testPairing, PairingGroupFamily.ofSmulGenerator,
    bilinearOfSmulGenerator_apply, primeFields, self, smul_eq_mul, mul_one]
  decide

theorem kzgCommit_homomorphism_zmod11 :
    kzgCommit srs11 (polyF + polyG) = kzgCommit srs11 polyF + kzgCommit srs11 polyG ∧
      kzgCommit srs11 ((5 : ZMod 11) • polyF) = (5 : ZMod 11) • kzgCommit srs11 polyF :=
  ⟨kzgCommit_add srs11 polyF polyG, kzgCommit_smul srs11 5 polyF⟩

theorem kzgOpenSingle_homomorphism_zmod11 :
    (kzgOpenSingle srs11 (polyF + polyG) 4).proof =
        (kzgOpenSingle srs11 polyF 4).proof + (kzgOpenSingle srs11 polyG 4).proof ∧
      (kzgOpenSingle srs11 ((5 : ZMod 11) • polyF) 4).proof =
        (5 : ZMod 11) • (kzgOpenSingle srs11 polyF 4).proof :=
  ⟨kzgOpenSingle_add_proof srs11 polyF polyG 4, kzgOpenSingle_smul_proof srs11 5 polyF 4⟩

theorem kzgScheme_properties_zmod11 :
    (kzgScheme srs11).EvalComplete ∧
      (kzgScheme srs11).OpenValueCorrect ∧
      (kzgScheme srs11).EvaluationBindingExtract
        (fun (w : ZMod 11 × ZMod 11) => (7 : ZMod 11) ≠ w.fst ∧ w.snd = (7 - w.fst)⁻¹)
        (fun _ z y₁ π₁ y₂ π₂ => (z, kzgExtractTrapdoor y₁ π₁ y₂ π₂)) := by
  refine ⟨kzgScheme_evalComplete (P := testPairing) (desc := d11) (d := 3) 7,
    kzgScheme_openValueCorrect srs11, ?_⟩
  simpa [srs11, testPairing, primeFields] using
    kzgScheme_evaluationBindingExtract (P := testPairing) (desc := d11) (d := 3) 7

theorem kzgVerifyMulti_batch_zmod11 :
    kzgVerifyMulti srs11 (kzgCommit srs11 polyG) ({1, 3} : Finset (ZMod 11))
      (fun z => polyG.eval z) (kzgOpenMulti srs11 polyG {1, 3}) = true :=
  kzgVerifyMulti_openMulti (P := testPairing) (desc := d11) (d := 3) 7 polyG_deg (by decide)

theorem kzgVerifyMulti_singleton_zmod11 :
    kzgVerifyMulti srs11 (kzgCommit srs11 polyF) {4} (fun z => polyF.eval z)
        (kzgOpenSingle srs11 polyF 4).proof =
      kzgVerifySingle srs11 (kzgCommit srs11 polyF) 4 (polyF.eval 4)
        (kzgOpenSingle srs11 polyF 4).proof :=
  kzgVerifyMulti_singleton (P := testPairing) (desc := d11) (d := 3) 7 (by decide)
    (kzgCommit srs11 polyF) 4 (fun z => polyF.eval z) (kzgOpenSingle srs11 polyF 4).proof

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
