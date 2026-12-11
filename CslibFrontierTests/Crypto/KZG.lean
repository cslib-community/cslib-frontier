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
import CslibFrontier.Crypto.Protocols.KZG.Concrete
import CslibFrontier.Tactic.PolyTime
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

section ConcreteKzgTests

open Cslib.Crypto.Protocols
open NNReal

/-- Concrete single-point KZG equivocation and extracted asymmetric `t`-SDH witness on
`testPairing` (`d11`, `τ = 7`, `comm = 3`, `point = 4`, `(5, 3)` vs `(8, 2)`). -/
private theorem kzg_testPairing_singleSrs_equivocation_d11 :
    let srs := KzgSingleSrs.setup testPairing d11 3 7
    let b : KzgBindOutput testPairing d11 := ⟨3, 4, 5, 3, 8, 2⟩
    isEvalEquivocation testPairing srs b = true ∧
      isSdhSolution testPairing srs (kzgExtractSdh b) = true ∧
      (kzgExtractSdh b).witness = 4 := by
  intro srs b
  have hv1 : kzgVerifySingle srs.toKZGSRS 3 4 5 3 = true := by
    rw [kzgVerifySingle_toKZGSRS_setup, kzgVerifySingle_eq_true_iff]
    simp only [KZGSRS.setup, testPairing, PairingGroupFamily.ofSmulGenerator,
      bilinearOfSmulGenerator_apply, PrimeFieldGroups.primeFields, PrimeOrderGroupFamily.self,
      smul_eq_mul, mul_one]
    decide
  have hv2 : kzgVerifySingle srs.toKZGSRS 3 4 8 2 = true := by
    rw [kzgVerifySingle_toKZGSRS_setup, kzgVerifySingle_eq_true_iff]
    simp only [KZGSRS.setup, testPairing, PairingGroupFamily.ofSmulGenerator,
      bilinearOfSmulGenerator_apply, PrimeFieldGroups.primeFields, PrimeOrderGroupFamily.self,
      smul_eq_mul, mul_one]
    decide
  have hne : (5 : ZMod (testPairing.G₀.order d11)) ≠ 8 := by decide
  have heq : isEvalEquivocation testPairing srs b = true := by
    simp only [isEvalEquivocation, b, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hne, hv1⟩, hv2⟩
  have hsdh : isSdhSolution testPairing srs (kzgExtractSdh b) = true := by
    simp only [isSdhSolution, srs, kzgExtractSdh, b, hne, ↓reduceIte, KzgSingleSrs.setup,
      decide_eq_true_eq]
    rw [kzgExtractTrapdoor_equivocation_zmod11.2.2.1]
    simp only [bilinearOfSmulGenerator_apply, smul_eq_mul, mul_one]
    decide
  refine ⟨heq, hsdh, ?_⟩
  simp only [kzgExtractSdh, b, hne, ↓reduceIte]
  exact kzgExtractTrapdoor_equivocation_zmod11.2.2.1

/-- Non-trivial input-reading KZG binding adversary that reads `srs.g0Pow 0` from the SRS input
word and targets `τ = 0` (`comm = 0`, `point = 1`, `(0, 0)` vs `(1, srs.g0Pow 0)`). -/
private def kzgSrsReaderAttacker (P : PairingGroupFamily) (d : ℕ → ℕ) : KzgBindAdversary P d :=
  fun _ _ srs => pure ⟨0, 1, 0, 0, 1, srs.g0Pow 0⟩

private theorem headD_ofFn_encKzgSingleSrs (P : PairingGroupFamily) (desc : P.G₀.Desc) (d : ℕ)
    (srs : KzgSingleSrs P desc d) :
    (List.ofFn fun i : Fin (d + 1) => P.G₀.encode desc (srs.g0Pow i)).getD 0 [] =
      P.G₀.encode desc (srs.g0Pow 0) := by
  simp [List.ofFn_succ]

private theorem computableInPolyTime_kzgSrsReaderAttacker (P : PairingGroupFamily) (d : ℕ → ℕ) :
    ComputableInPolyTime
      (fun x : KzgSrsInput P d =>
        toKzgBindWord x.groupParameters ⟨0, 1, 0, 0, 1, x.srs.g0Pow 0⟩)
      (encKzgSrsInput P d) encKzgBindWord := by
  have hd : ComputableInPolyTime (fun x : KzgSrsInput P d => x.groupParameters)
      (encKzgSrsInput P d) P.G₀.encDesc := by fun_prop
  have hsrsBits : ComputableInPolyTime
      (fun x : KzgSrsInput P d => encKzgSingleSrs P x.groupParameters (d x.secParam) x.srs)
      (encKzgSrsInput P d) encBits :=
    encKzgSrsInput_srs_polyTime P d ComputableInPolyTime.id'
  have hsrsPair : ComputableInPolyTime
      (fun x : KzgSrsInput P d =>
        (List.ofFn fun i : Fin (d x.secParam + 1) =>
            P.G₀.encode x.groupParameters (x.srs.g0Pow i),
          P.G₁.encode x.groupParameters x.srs.g1Tau))
      (encKzgSrsInput P d) (encProd (encList encBits) encBits) :=
    hsrsBits.of_enc_eq fun _ => rfl
  have hsrsList : ComputableInPolyTime
      (fun x : KzgSrsInput P d =>
        List.ofFn fun i : Fin (d x.secParam + 1) =>
          P.G₀.encode x.groupParameters (x.srs.g0Pow i))
      (encKzgSrsInput P d) (encList encBits) :=
    hsrsPair.fst'
  have hg0 : ComputableInPolyTime
      (fun x : KzgSrsInput P d => P.G₀.encode x.groupParameters (x.srs.g0Pow 0))
      (encKzgSrsInput P d) encBits :=
    (ComputableInPolyTime.listGetDWithInput hsrsList (ComputableInPolyTime.const 0) []).of_enc_eq
      fun x =>
        congrArg encBits (headD_ofFn_encKzgSingleSrs P x.groupParameters (d x.secParam) x.srs).symm
  have h0 : ComputableInPolyTime (fun x : KzgSrsInput P d => P.G₀.encode x.groupParameters 0)
      (encKzgSrsInput P d) encBits := by
    have hs : ComputableInPolyTime (fun x : KzgSrsInput P d =>
        P.G₀.smul (x.groupParameters, 0,
          P.G₀.encode x.groupParameters (P.G₀.generator x.groupParameters)))
        (encKzgSrsInput P d) encBits := by polytime
    exact hs.of_enc_eq fun x => by
      simp only [P.G₀.smul_encode, Nat.cast_zero, zero_smul]
  have h1 : ComputableInPolyTime (fun _ : KzgSrsInput P d => (1 : ℕ))
      (encKzgSrsInput P d) encNat := ComputableInPolyTime.const 1
  have hz : ComputableInPolyTime (fun _ : KzgSrsInput P d => (0 : ℕ))
      (encKzgSrsInput P d) encNat := ComputableInPolyTime.const 0
  have h1val : ComputableInPolyTime
      (fun x : KzgSrsInput P d => (1 : ZMod (P.G₀.order x.groupParameters)).val)
      (encKzgSrsInput P d) encNat := by
    refine h1.of_enc_eq fun x => ?_
    have : Fact (1 < P.G₀.order x.groupParameters) := ⟨(P.G₀.prime_order _).one_lt⟩
    exact congrArg encNat (ZMod.val_one (P.G₀.order x.groupParameters))
  refine (encKzgBindWord_mk_polyTime h0 h1val hz h0 h1val hg0).of_enc_eq fun x => ?_
  have : NeZero (P.G₀.order x.groupParameters) := ⟨(P.G₀.prime_order _).ne_zero⟩
  simp only [toKzgBindWord, ZMod.val_zero]

/-- `kzgSrsReaderAttacker` is strict PPT, reads `srs.g0Pow 0`, and breaks both `kzgEvalBindingGame`
and the reduced `kzgSdhGame` on `testPairing` at `d11` with probability at least `1 / 11`. -/
private theorem kzg_srsReader_d11_nonVacuity (d : ℕ → ℕ) (n : ℕ) :
    (kzgSrsReaderAttacker testPairing d).IsPPT ∧
      (kzgBindToSdhAdversary (kzgSrsReaderAttacker testPairing d)).IsPPT ∧
      (1 : ℝ≥0) / 11 ≤ Game.succProbability (kzgEvalBindingGame testPairing
        (fun _ => PMF.pure d11) d (kzgSrsReaderAttacker testPairing d) n) ∧
      (1 : ℝ≥0) / 11 ≤ Game.succProbability (kzgSdhGame testPairing
        (fun _ => PMF.pure d11) d (kzgBindToSdhAdversary (kzgSrsReaderAttacker testPairing d))
        n) := by
  have hppt : (kzgSrsReaderAttacker testPairing d).IsPPT := by
    refine (computableInPolyTime_kzgSrsReaderAttacker testPairing d).isPPTOn.congr fun x => ?_
    dsimp only [kzgSrsReaderAttacker]
    simp only [ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]
  have heq : kzgEvalBindingGame testPairing (fun _ => PMF.pure d11) d
        (kzgSrsReaderAttacker testPairing d) n =
      kzgEvalBindingGame testPairing (fun _ => PMF.pure d11) d
        (kzgZeroTauAttacker testPairing d) n := by
    simp only [kzgEvalBindingGame]
    refine congrArg ((PMF.pure d11).bind) (funext fun desc => ?_)
    refine congrArg _ (funext fun τ => ?_)
    dsimp only [kzgSrsReaderAttacker, kzgZeroTauAttacker]
    have hg0 : (KzgSingleSrs.setup testPairing desc (d n) τ).g0Pow 0 =
        testPairing.G₀.generator desc := by
      simp [KzgSingleSrs.setup]
    simp only [hg0]
  have hlow : (1 : ℝ≥0) / 11 ≤ Game.succProbability (kzgEvalBindingGame testPairing
      (fun _ => PMF.pure d11) d (kzgSrsReaderAttacker testPairing d) n) := by
    rw [heq]
    simpa [d11] using succProbability_kzgZeroTauAttacker_ge testPairing d11 d n
  exact ⟨hppt, isPPT_kzgBindToSdhAdversary hppt, hlow,
    hlow.trans (succProbability_kzgEvalBindingGame_le testPairing (fun _ => PMF.pure d11) d
      (kzgSrsReaderAttacker testPairing d) n)⟩

/-- Non-vacuity refutation for `PairingGroupFamily.AsymmetricTSDH` on `testPairing` with constant
group `d11`. Referenced by the hardness-assumption inventory (`assumptions.md`). -/
private theorem not_asymmetricTSDH_const_d11 (d : ℕ → ℕ) :
    ¬ testPairing.AsymmetricTSDH (fun _ => PMF.pure d11) d :=
  not_asymmetricTSDH_const_group testPairing d11 d

end ConcreteKzgTests

end CslibFrontierTests.Crypto.KZG
