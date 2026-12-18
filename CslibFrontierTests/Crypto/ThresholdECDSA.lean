/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.Threshold.ThresholdECDSA
import Mathlib.Tactic.NormNum

/-!
# Tests for Threshold ECDSA (GG20 / CGGMP21, `MtA`, Non-Malleability, Proactive Refresh, Reuse)

Concrete prime-field witnesses (`q = 11`, `G = ZMod 11`, `g = 1`, 3-party committee `Fin 3`,
Paillier modulus `N = 59 * 61 = 3599`, `B_β = 3000`) and negative boundary checks for
`Cslib.Crypto.Protocols.Threshold.ThresholdECDSA`:

* **Shamir-to-additive conversion & committee multiplication**: 2-of-3 Shamir committee `{0, 2}`
  and full 3-party committee `Finset.univ`, ideal and Paillier `MtA` correctness, plus a Paillier
  wraparound counterexample (`maskNat = 3550`, `a = 9, b = 10`) breaking `α + β = a * b`.
* **`MtA` privacy games & unmasked leakage**: ideal zero-advantage privacy, Paillier statistical
  privacy (`≤ 121 / 3000 ≤ 1 / 16` at `σ = 4`) and modulus sizing, plus unmasked `MtA` secret
  recovery achieving `Game.advantage = 1`.
* **GG20 / CGGMP21 threshold ECDSA signing**: full correctness (`ecdsaVerify = true`) from both
  ideal and Paillier `MtA`, plus Shamir-initialized threshold signing over `{0, 2}`.
* **Presigning rerandomization, non-malleability, & naive malleability**: Groth–Shoup additive
  rerandomization (`R' = R + 3 • g`), GG20 multiplicative rerandomization (`τ = 4`), committed
  non-malleability (`Game.advantage = 0`), ROM target unpredictability (`≤ 1 / 11` and `≤ 2 / 11`
  on the non-injective 2-to-1 map `a ↦ a ^ 2`), and naive `Γ`-shift / `δ`-shift attacks
  (`Game.advantage = 1`).
* **Proactive share refresh against a covering mobile adversary**: `C₁ = {0, 1}`, `C₂ = {1, 2}`
  with `C₁ ∪ C₂ = Finset.univ` (covering all 3 parties!), verifying key preservation, zero
  advantage under honest refresh (`Game.advantage = 0`), and key recovery (`Game.advantage = 1`)
  when refresh is omitted.
* **Presignature-reuse key-recovery attack**: exact recovery of `k = 7`, `k⁻¹ = 8`, and `x = 9`
  from two signatures on `m₁ = 3` and `m₂ = 7`, with `Game.advantage = 1`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.ThresholdECDSA

open Cslib Cslib.Crypto Cslib.Crypto.Paillier
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.Threshold
open Cslib.Crypto.Protocols.Threshold.ThresholdECDSA
open Cslib.Probability
open scoped NNReal

private theorem prime_11 : Nat.Prime 11 := by decide
private theorem prime_59 : Nat.Prime 59 := by decide
private theorem prime_61 : Nat.Prime 61 := by decide

private theorem coprime_3599_totient : (3599 : ℕ).Coprime (3599 : ℕ).totient := by
  have h : (3599 : ℕ) = 59 * 61 := by norm_num
  rw [h]
  exact Paillier.coprime_totient prime_59 prime_61 (by decide) (by decide) (by decide) (by decide)

section ConcreteQ11

local instance : Fact (Nat.Prime 11) := ⟨prime_11⟩

private def shamirParams3 : Shamir.Params (ZMod 11) (Fin 3) where
  threshold := 1
  threshold_lt_card := by decide
  point i := ((i.val + 1 : ℕ) : ZMod 11)
  point_injective := by decide
  point_nonzero := by decide

private def xShares3 : Fin 3 → ZMod 11 := ![2, 3, 4]
private def kShares3 : Fin 3 → ZMod 11 := ![1, 2, 4]
private def gammaShares3 : Fin 3 → ZMod 11 := ![3, 1, 2]
private def presigSec3 : PresignSecrets (Fin 3) 11 := ⟨kShares3, gammaShares3⟩
private def deltaMasks3 : Fin 3 → Fin 3 → ZMod 11 := fun i j => ((i.val + 2 * j.val : ℕ) : ZMod 11)
private def sigmaMasks3 : Fin 3 → Fin 3 → ZMod 11 := fun i j => ((3 * i.val + j.val : ℕ) : ZMod 11)

private def idealTranscript3 : PresignMtATranscript (Fin 3) 11 :=
  ⟨idealMtAMatrix kShares3 gammaShares3 deltaMasks3,
    idealMtAMatrix kShares3 xShares3 sigmaMasks3⟩

private theorem ecdsaSign_ne_zero_zmod11 (x k : (ZMod 11)ˣ) (m' : ZMod 11)
    (hnum : m' + (k : ZMod 11) * (x : ZMod 11) ≠ 0) :
    (ecdsaSign (1 : ZMod 11) id x k m').1 ≠ 0 ∧
      (ecdsaSign (1 : ZMod 11) id x k m').2 ≠ 0 := by
  refine ⟨?_, ?_⟩
  · simpa only [ecdsaSign, id_eq, smul_eq_mul, mul_one] using Units.ne_zero k
  · intro h0
    have hmul : (k : ZMod 11) * (ecdsaSign (1 : ZMod 11) id x k m').2 = 0 := by
      rw [h0, mul_zero]
    rw [ecdsaSign] at hmul
    dsimp only at hmul
    rw [mul_inv_cancel_left₀ (Units.ne_zero k)] at hmul
    simp only [id_eq, smul_eq_mul, mul_one] at hmul
    exact hnum hmul

private theorem inv_seven_zmod11 : ((7 : ZMod 11)⁻¹) = 8 :=
  inv_eq_of_mul_eq_one_right (by decide)

private theorem inv_five_zmod11 : ((5 : ZMod 11)⁻¹) = 9 :=
  inv_eq_of_mul_eq_one_right (by decide)

/-! ### 1. Shamir-to-Additive, Committee Multiplication, and Paillier `MtA` Boundaries -/

/-- Concrete Shamir-to-additive conversion on authorized 2-of-3 committee `{0, 2}` and ideal
committee multiplication over `Fin 3` (`q = 11`). -/
theorem witness_shamir_and_committeeMul_q11 :
    let rand : Shamir.Randomness shamirParams3 := fun _ => (5 : ZMod 11)
    let sub : Finset (Fin 3) := {0, 2}
    (∑ i ∈ sub, shamirToAdditive shamirParams3 sub
      (Shamir.share shamirParams3 rand (9 : ZMod 11)) i = (9 : ZMod 11)) ∧
    (∑ i ∈ (Finset.univ : Finset (Fin 3)),
      committeeMulShare Finset.univ kShares3 gammaShares3
        (idealMtAMatrix kShares3 gammaShares3 deltaMasks3) i = (42 : ZMod 11)) := by
  intro rand sub
  have hauth : Shamir.authorized shamirParams3 sub := by
    change shamirParams3.threshold + 1 ≤ sub.card
    decide
  refine ⟨sum_shamirToAdditive shamirParams3 rand (9 : ZMod 11) hauth, ?_⟩
  rw [sum_committeeMulShare Finset.univ kShares3 gammaShares3 _
    (idealMtAMatrix_validOn Finset.univ kShares3 gammaShares3 deltaMasks3)]
  decide

/-- Concrete Paillier `MtA` correctness (`N = 3599`, `B_β = 3000`), statistical privacy bound
(`≤ 121 / 3000 ≤ 1 / 16` at `σ = 4`), modulus sizing, and unmasked leakage (`Game.advantage = 1`).
-/
theorem witness_mta_paillier_and_privacy_q11 (D : (ZMod (3599 ^ 2))ˣ → Game)
    (D_ideal : ZMod 11 → Game) :
    let a : ZMod 11 := 9
    let b : ZMod 11 := 10
    let c_a : (ZMod (3599 ^ 2))ˣ :=
      oneAddPowHom 3599 (.ofAdd (a.val : ZMod 3599)) * powSelfHom 3599 1
    let mask : Fin 3000 := ⟨2500, by omega⟩
    ((mtaPaillierShares 3599 11 c_a b mask.val 1).alpha +
      (mtaPaillierShares 3599 11 c_a b mask.val 1).beta = a * b) ∧
    (Game.advantage (mtaIdealRealGame a b D_ideal) (mtaIdealSimGame D_ideal) = 0) ∧
    (Game.advantage (mtaPaillierRealGame 3599 3000 c_a b D) (mtaPaillierSimGame 3599 3000 D) ≤
      (121 : ℝ≥0) / 3000) ∧
    (11 ^ 2 * 2 ^ 4 + 11 ^ 2 ≤ 3599) ∧
    (Game.advantage
      (mtaUnmaskedRecoveryGame b (fun b α => PMF.pure (mtaUnmaskedRecover b α)))
      (PMF.pure false) = 1) ∧
    (Game.advantage
      (mtaPaillierUnmaskedRecoveryGame 3599 b fun b c_b =>
        PMF.pure (mtaUnmaskedRecover b (mtaPaillierDecrypt 3599 11 (3599 : ℕ).totient c_b)))
      (PMF.pure false) = 1) := by
  intro a b c_a mask
  have hc_a : c_a ∈ (ProbComp.eval (paillierEncrypt 3599 (a.val : ZMod 3599))).support :=
    mem_support_paillierEncrypt.2 ⟨1, rfl⟩
  have hguard : 11 ^ 2 + 3000 ≤ 3599 := by norm_num
  have hnowrap : a.val * b.val + mask.val < 3599 :=
    mtaPaillier_no_wraparound a b mask hguard
  refine ⟨mtaPaillier_correct coprime_3599_totient hc_a b mask.val hnowrap 1,
    advantage_mtaIdealPrivacy_eq_zero a b D_ideal, ?_, ?_,
    advantage_mtaUnmaskedRecovery_eq_one (by decide),
    advantage_mtaPaillierUnmaskedRecovery_eq_one coprime_3599_totient (by norm_num) (by decide)⟩
  · refine (advantage_mtaPaillierPrivacy_le 3599 3000 hc_a b D).trans ?_
    rw [← NNReal.coe_le_coe]
    norm_num
  · exact @mtaPaillier_modulus_sizing_bound 11 3599 3000 4 ⟨by norm_num⟩ hguard (by
      rw [← NNReal.coe_le_coe]
      norm_num)

/-- Negative boundary for Paillier `MtA`: violating `a.val * b.val + maskNat < N` (`9 * 10 + 3550 =
3640 ≥ 3599`) causes wraparound modulo `3599` so `α + β ≠ a * b` in `ZMod 11`. -/
theorem witness_mta_paillier_wraparound_fails_q11 :
    let a : ZMod 11 := 9
    let b : ZMod 11 := 10
    let c_a : (ZMod (3599 ^ 2))ˣ :=
      oneAddPowHom 3599 (.ofAdd (a.val : ZMod 3599)) * powSelfHom 3599 1
    (mtaPaillierShares 3599 11 c_a b 3550 1).alpha +
      (mtaPaillierShares 3599 11 c_a b 3550 1).beta ≠ a * b := by
  intro a b c_a
  have hc_a : c_a ∈ (ProbComp.eval (paillierEncrypt 3599 (a.val : ZMod 3599))).support :=
    mem_support_paillierEncrypt.2 ⟨1, rfl⟩
  simp only [mtaPaillierShares_alpha, mtaPaillierShares_beta, mtaPaillierDecrypt]
  rw [paillierDecrypt_mtaPaillierEval coprime_3599_totient a.val b.val 3550 hc_a 1]
  decide

/-! ### 2. Full GG20 / CGGMP21 Threshold ECDSA Signing Correctness -/

/-- Concrete 3-party GG20 / CGGMP21 threshold ECDSA signing witness (`q = 11`, `G = ZMod 11`,
`g = 1`, `rx = id`, `x = 9`, `k = 7`, `γ = 6`, `m' = 3`), checking both theorem-level verification
and Paillier-backed `MtA` committee signing. -/
theorem witness_thresholdECDSA_sign_q11 :
    let xUnit : (ZMod 11)ˣ := Units.mk0 (9 : ZMod 11) (by decide)
    let sig := thresholdECDSASign Finset.univ (1 : ZMod 11) id xShares3 presigSec3
      idealTranscript3 3
    let c_k : Fin 3 → (ZMod (3599 ^ 2))ˣ :=
      fun i => oneAddPowHom 3599 (.ofAdd ((kShares3 i).val : ZMod 3599)) * powSelfHom 3599 1
    let mtaPaillier : PresignMtATranscript (Fin 3) 11 :=
      ⟨paillierMtAMatrix 3599 11 c_k gammaShares3 (fun i j => 100 * i.val + 10 * j.val)
          (fun _ _ => 1),
        paillierMtAMatrix 3599 11 c_k xShares3 (fun i j => 200 * i.val + 15 * j.val)
          (fun _ _ => 1)⟩
    let sigPaillier := thresholdECDSASign Finset.univ (1 : ZMod 11) id xShares3 presigSec3
      mtaPaillier 3
    (ecdsaVerify (1 : ZMod 11) id (ecdsaPublicKey (1 : ZMod 11) xUnit) 3 sig = true) ∧
    (ecdsaVerify (1 : ZMod 11) id (ecdsaPublicKey (1 : ZMod 11) xUnit) 3 sigPaillier = true) ∧
    (sigPaillier = sig) := by
  intro xUnit sig c_k mtaPaillier sigPaillier
  have hx : ∑ i ∈ (Finset.univ : Finset (Fin 3)), xShares3 i = (xUnit : ZMod 11) := by decide
  have hk : ∑ i ∈ (Finset.univ : Finset (Fin 3)), presigSec3.kShare i ≠ 0 := by decide
  have hγ : ∑ i ∈ (Finset.univ : Finset (Fin 3)), presigSec3.gammaShare i ≠ 0 := by decide
  have hδ_id := idealMtAMatrix_validOn (Finset.univ : Finset (Fin 3)) kShares3 gammaShares3
    deltaMasks3
  have hσ_id := idealMtAMatrix_validOn (Finset.univ : Finset (Fin 3)) kShares3 xShares3 sigmaMasks3
  have hc_k : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      c_k i ∈ (ProbComp.eval (paillierEncrypt 3599 ((kShares3 i).val : ZMod 3599))).support :=
    fun _ _ => mem_support_paillierEncrypt.2 ⟨1, rfl⟩
  have hδ_p : mtaPaillier.deltaMtA.ValidOn Finset.univ kShares3 gammaShares3 :=
    paillierMtAMatrix_validOn coprime_3599_totient Finset.univ kShares3 gammaShares3 c_k _ _ hc_k
      (by decide)
  have hσ_p : mtaPaillier.sigmaMtA.ValidOn Finset.univ kShares3 xShares3 :=
    paillierMtAMatrix_validOn coprime_3599_totient Finset.univ kShares3 xShares3 c_k _ _ hc_k
      (by decide)
  have heq_id := thresholdECDSASign_eq_ecdsaSign Finset.univ (1 : ZMod 11) id xShares3 hx
    presigSec3 idealTranscript3 3 hk hγ hδ_id hσ_id
  have heq_p := thresholdECDSASign_eq_ecdsaSign Finset.univ (1 : ZMod 11) id xShares3 hx
    presigSec3 mtaPaillier 3 hk hγ hδ_p hσ_p
  have hksum : ∑ i ∈ (Finset.univ : Finset (Fin 3)), presigSec3.kShare i = 7 := by decide
  have ⟨hr_ne, hs_ne⟩ := ecdsaSign_ne_zero_zmod11 xUnit
    (Units.mk0 (∑ i ∈ (Finset.univ : Finset (Fin 3)), presigSec3.kShare i) hk)⁻¹ 3 (by
      rw [Units.val_inv_eq_inv_val, Units.val_mk0, hksum, inv_seven_zmod11]
      decide)
  refine ⟨?_, ?_, heq_p.trans heq_id.symm⟩
  · exact thresholdECDSASign_correct Finset.univ (1 : ZMod 11) id xShares3 hx presigSec3
      idealTranscript3 3 hk hγ hδ_id hσ_id (heq_id ▸ hr_ne) (heq_id ▸ hs_ne)
  · exact thresholdECDSASign_correct Finset.univ (1 : ZMod 11) id xShares3 hx presigSec3
      mtaPaillier 3 hk hγ hδ_p hσ_p (heq_p ▸ hr_ne) (heq_p ▸ hs_ne)

/-- Concrete Shamir-initialized threshold ECDSA signing over 2-of-3 committee `{0, 2}`. -/
theorem witness_thresholdECDSA_shamir_q11 :
    let xUnit : (ZMod 11)ˣ := Units.mk0 (9 : ZMod 11) (by decide)
    let rand : Shamir.Randomness shamirParams3 := fun _ => (4 : ZMod 11)
    let sub : Finset (Fin 3) := {0, 2}
    let addX := shamirToAdditive shamirParams3 sub
      (Shamir.share shamirParams3 rand (xUnit : ZMod 11))
    let mta : PresignMtATranscript (Fin 3) 11 :=
      ⟨idealMtAMatrix kShares3 gammaShares3 deltaMasks3,
        idealMtAMatrix kShares3 addX sigmaMasks3⟩
    ecdsaVerify (1 : ZMod 11) id (ecdsaPublicKey (1 : ZMod 11) xUnit) 5
      (thresholdECDSASign sub (1 : ZMod 11) id addX presigSec3 mta 5) = true := by
  intro xUnit rand sub addX mta
  have hS : Shamir.authorized shamirParams3 sub := by
    change shamirParams3.threshold + 1 ≤ sub.card
    decide
  have hx : ∑ i ∈ sub, addX i = (xUnit : ZMod 11) :=
    sum_shamirToAdditive shamirParams3 rand (xUnit : ZMod 11) hS
  have hk : ∑ i ∈ sub, presigSec3.kShare i ≠ 0 := by decide
  have hγ : ∑ i ∈ sub, presigSec3.gammaShare i ≠ 0 := by decide
  have hδ := idealMtAMatrix_validOn sub kShares3 gammaShares3 deltaMasks3
  have hσ := idealMtAMatrix_validOn sub kShares3 addX sigmaMasks3
  have heq := thresholdECDSASign_eq_ecdsaSign sub (1 : ZMod 11) id addX hx presigSec3 mta 5
    hk hγ hδ hσ
  have hksum : ∑ i ∈ sub, presigSec3.kShare i = 5 := by decide
  have ⟨hr_ne, hs_ne⟩ := ecdsaSign_ne_zero_zmod11 xUnit
    (Units.mk0 (∑ i ∈ sub, presigSec3.kShare i) hk)⁻¹ 5 (by
      rw [Units.val_inv_eq_inv_val, Units.val_mk0, hksum, inv_five_zmod11]
      decide)
  exact thresholdECDSASign_shamir_correct shamirParams3 rand hS (1 : ZMod 11) id presigSec3 mta 5
    hk hγ hδ hσ (heq ▸ hr_ne) (heq ▸ hs_ne)

/-! ### 3. Presignature Rerandomization, Non-Malleability, & Naive Malleability Attacks -/

/-- Concrete Groth–Shoup additive rerandomization (`R' = R + 3 • g`), committed non-malleability
(`Game.advantage = 0`), ROM target unpredictability (`≤ 1 / 11` and `≤ 2 / 11` on the non-injective
2-to-1 EC-style map `a ↦ a ^ 2`), and naive `Γ`-shift / `δ`-shift attacks (`Game.advantage = 1`).
-/
theorem witness_presig_rerand_and_malleability_q11
    (A : (Fin 3 → PresigOpening 11 (ZMod 11)) → PMF (Fin 3 → PresigOpening 11 (ZMod 11))) :
    let xUnit : (ZMod 11)ˣ := Units.mk0 (9 : ZMod 11) (by decide)
    let rSec : RerandPresignSecrets (Fin 3) 11 := ⟨![2, 1, 1], gammaShares3⟩
    let rMtA : RerandPresignMtA (Fin 3) 11 :=
      ⟨idealMtAMatrix rSec.uShare rSec.gammaShare deltaMasks3,
        idealMtAMatrix rSec.gammaShare xShares3 sigmaMasks3⟩
    let rSig := rerandPresignSign Finset.univ (1 : ZMod 11) id
      (rerandPresignBuild Finset.univ (1 : ZMod 11) xShares3 rSec rMtA) 3 5
    let rxSq : ZMod 11 → ZMod 11 := fun a => a ^ 2
    let hon : Fin 3 → PresigOpening 11 (ZMod 11) :=
      fun i => ⟨gammaShares3 i • (1 : ZMod 11),
        committeeMulShare Finset.univ kShares3 gammaShares3 idealTranscript3.deltaMtA i⟩
    let cUnit : (ZMod 11)ˣ := Units.mk0 (3 : ZMod 11) (by decide)
    (ecdsaVerify (1 : ZMod 11) id (ecdsaPublicKey (1 : ZMod 11) xUnit) 5 rSig = true) ∧
    (Game.advantage (committedPresigMalleabilityGame Finset.univ {0} (1 : ZMod 11) hon hon A)
      (PMF.pure false) = 0) ∧
    (Game.advantage (rerandTargetGame 11 (1 : ZMod 11) (8 : ZMod 11) {5}) (PMF.pure false) ≤
      (11 : ℝ≥0)⁻¹) ∧
    (¬ Function.Injective fun a : ZMod 11 => rxSq (a • (1 : ZMod 11))) ∧
    (Game.advantage (rerandRxTargetGame (1 : ZMod 11) rxSq ((8 : ZMod 11) • (1 : ZMod 11)) 4)
      (PMF.pure false) ≤ 2 / (11 : ℝ≥0)) ∧
    (Game.advantage
      (naivePresigMalleabilityGame Finset.univ (0 : Fin 3) hon (9 : ZMod 11)
        (fun h => PMF.pure (naiveGammaShiftOpening Finset.univ (0 : Fin 3) h (9 : ZMod 11))))
      (PMF.pure false) = 1) ∧
    (Game.advantage
      (naivePresigMalleabilityGame Finset.univ (0 : Fin 3) hon
        ((cUnit : ZMod 11) • assembleNoncePoint Finset.univ hon)
        (fun h => PMF.pure (naiveDeltaShiftOpening (0 : Fin 3) h
          (((cUnit : ZMod 11)⁻¹ - 1) * ∑ i ∈ Finset.univ, (h i).deltaShare))))
      (PMF.pure false) = 1) := by
  intro xUnit rSec rMtA rSig rxSq hon cUnit
  have hx : ∑ i ∈ (Finset.univ : Finset (Fin 3)), xShares3 i = (xUnit : ZMod 11) := by decide
  have huτ : (∑ i ∈ (Finset.univ : Finset (Fin 3)), rSec.uShare i) + (3 : ZMod 11) ≠ 0 := by decide
  have hγ : ∑ i ∈ (Finset.univ : Finset (Fin 3)), rSec.gammaShare i ≠ 0 := by decide
  have hug := idealMtAMatrix_validOn (Finset.univ : Finset (Fin 3)) rSec.uShare rSec.gammaShare
    deltaMasks3
  have hgx := idealMtAMatrix_validOn (Finset.univ : Finset (Fin 3)) rSec.gammaShare xShares3
    sigmaMasks3
  have heq := rerandPresignSign_eq_ecdsaSign Finset.univ (1 : ZMod 11) id xShares3 hx rSec rMtA 3 5
    huτ hγ hug hgx
  have huτ_val : (∑ i ∈ (Finset.univ : Finset (Fin 3)), rSec.uShare i) + (3 : ZMod 11) = 7 := by
    decide
  have ⟨hr_ne, hs_ne⟩ := ecdsaSign_ne_zero_zmod11 xUnit
    (Units.mk0 ((∑ i ∈ (Finset.univ : Finset (Fin 3)), rSec.uShare i) + 3) huτ) 5 (by
      rw [Units.val_mk0, huτ_val]
      decide)
  have hsym : ∀ a b : ZMod 11, rxSq (a • (1 : ZMod 11)) = rxSq (b • (1 : ZMod 11)) →
      a = b ∨ a = -b := by
    intro a b hab
    have hsq : a ^ 2 = b ^ 2 := by simpa only [rxSq, smul_eq_mul, mul_one] using hab
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  have hnotinj : ¬ Function.Injective fun a : ZMod 11 => rxSq (a • (1 : ZMod 11)) := by
    intro hinj
    have h1 : (1 : ZMod 11) = (-1 : ZMod 11) := hinj (by decide)
    exact absurd h1 (by decide)
  have hδ_hon : ∑ i ∈ (Finset.univ : Finset (Fin 3)), (hon i).deltaShare ≠ 0 := by decide
  refine ⟨rerandPresignSign_correct Finset.univ (1 : ZMod 11) id xShares3 hx rSec rMtA 3 5
      huτ hγ hug hgx (heq ▸ hr_ne) (heq ▸ hs_ne),
    advantage_committedPresigMalleability_eq_zero Finset.univ {0} (by decide) hon hon A,
    advantage_rerandPointTargetGame_le (by decide) 8 5,
    hnotinj,
    advantage_rerandRxTargetGame_le (1 : ZMod 11) rxSq hsym 8 4,
    advantage_naiveGammaShiftMalleability_eq_one Finset.univ (Finset.mem_univ (0 : Fin 3)) hon
      hδ_hon 9,
    advantage_naiveDeltaShiftMalleability_eq_one Finset.univ (Finset.mem_univ (0 : Fin 3)) hon
      cUnit⟩

/-! ### 4. Proactive Share Refresh: Covering Mobile Adversary (`C₁ = {0, 1}`, `C₂ = {1, 2}`) -/

private theorem cov_fin3 :
    (Finset.univ : Finset (Fin 3)) ⊆
      ({0, 1} : Finset (Fin 3)) ∪ ({1, 2} : Finset (Fin 3)) := by
  decide

/-- Concrete 3-party proactive share refresh witness with mobile adversary corrupting `C₁ = {0, 1}`
in epoch 1 and `C₂ = {1, 2}` in epoch 2 (`C₁ ∪ C₂ = Finset.univ`, covering every party!):
verifies key preservation, zero distinguishing advantage under honest refresh, and exact
`Game.advantage = 1` distinguishing and key recovery when refresh is omitted. -/
theorem witness_proactiveRefresh_mobileAdv_q11
    (D : MobileAdvView (Fin 3) ({0, 1} : Finset (Fin 3)) ({1, 2} : Finset (Fin 3)) 11 → Game) :
    let S : Finset (Fin 3) := Finset.univ
    let C₁ : Finset (Fin 3) := {0, 1}
    let C₂ : Finset (Fin 3) := {1, 2}
    let zOther : Fin 3 → Fin 3 → ZMod 11 := fun i =>
      if i = 0 then ![3, 4, 4] else if i = 1 then ![5, 1, 5] else ![0, 0, 0]
    let D_rec : MobileAdvView (Fin 3) C₁ C₂ 11 → Game :=
      fun v => PMF.pure (decide (staleRefreshRecoverSk S C₁ C₂ cov_fin3 v = (2 : ZMod 11)))
    (C₁ ∪ C₂ = S) ∧
    (∑ j ∈ S, proactiveRefresh S xShares3 zOther j = ∑ j ∈ S, xShares3 j) ∧
    (Game.advantage
      (proactiveRefreshGame S C₁ C₂ (0 : Fin 3) (2 : Fin 3) zOther (2 : ZMod 11) D)
      (proactiveRefreshGame S C₁ C₂ (0 : Fin 3) (2 : Fin 3) zOther (9 : ZMod 11) D) = 0) ∧
    (Game.advantage (staleRefreshGame S C₁ C₂ (0 : Fin 3) (2 : ZMod 11) D_rec)
      (staleRefreshGame S C₁ C₂ (0 : Fin 3) (9 : ZMod 11) D_rec) = 1) ∧
    (Game.advantage
      (staleRefreshKeyRecoveryGame (q := 11) S C₁ C₂ (0 : Fin 3) (fun v =>
        PMF.pure (staleRefreshRecoverSk S C₁ C₂ cov_fin3 v)))
      (PMF.pure false) = 1) := by
  intro S C₁ C₂ zOther D_rec
  have hz : ∀ i ∈ S, ∑ j ∈ S, zOther i j = 0 := by decide
  have hzOther : ∀ i ∈ S.erase (2 : Fin 3), ∑ j ∈ S, zOther i j = 0 := by decide
  refine ⟨by decide, sum_proactiveRefresh S xShares3 zOther hz,
    advantage_proactiveRefreshGame_eq_zero S C₁ C₂ (Finset.mem_univ (0 : Fin 3))
      (Finset.mem_univ (2 : Fin 3)) (Finset.subset_univ C₁) (Finset.mem_univ (2 : Fin 3))
      (by decide) (Finset.subset_univ C₂) (Finset.mem_univ (0 : Fin 3)) (by decide) zOther
      hzOther (2 : ZMod 11) (9 : ZMod 11) D,
    advantage_staleRefreshDistinguish_eq_one S C₁ C₂ (Finset.mem_univ (0 : Fin 3)) cov_fin3
      (by decide),
    advantage_staleRefreshKeyRecovery_eq_one S C₁ C₂ (Finset.mem_univ (0 : Fin 3)) cov_fin3⟩

/-! ### 5. Presignature-Reuse Key-Recovery Attack (`q = 11`, `Fin 3`, `m₁ = 3`, `m₂ = 7`) -/

/-- Concrete presignature-reuse key-recovery witness: signing `m₁ = 3` and `m₂ = 7` under the same
3-party presignature produces `s₁ ≠ s₂`, recovers `k = 7`, `k⁻¹ = 8`, and exact secret key `x = 9`,
and wins `presigReuseKeyRecoveryGame` with exact `Game.advantage = 1`. -/
theorem witness_presigReuse_keyRecovery_q11 :
    let sig₁ := thresholdECDSASign Finset.univ (1 : ZMod 11) id xShares3 presigSec3
      idealTranscript3 3
    let sig₂ := thresholdECDSASign Finset.univ (1 : ZMod 11) id xShares3 presigSec3
      idealTranscript3 7
    (sig₁.2 ≠ sig₂.2) ∧
    (presigReuseRecoverInvNonce 3 7 sig₁.2 sig₂.2 = (7 : ZMod 11)) ∧
    (presigReuseRecoverEffNonce 3 7 sig₁.2 sig₂.2 = (8 : ZMod 11)) ∧
    (presigReuseRecoverSk 3 7 sig₁.1 sig₁.2 sig₂.2 = (9 : ZMod 11)) ∧
    (Game.advantage
      (presigReuseKeyRecoveryGame Finset.univ (0 : Fin 3) (1 : ZMod 11) id presigSec3
        deltaMasks3 sigmaMasks3 3 7
        (fun m₁ m₂ s₁ s₂ => PMF.pure (presigReuseRecoverSk m₁ m₂ s₁.1 s₁.2 s₂.2)))
      (PMF.pure false) = 1) := by
  intro sig₁ sig₂
  have hδ := idealMtAMatrix_validOn (Finset.univ : Finset (Fin 3)) kShares3 gammaShares3 deltaMasks3
  have hσ := idealMtAMatrix_validOn (Finset.univ : Finset (Fin 3)) kShares3 xShares3 sigmaMasks3
  have hksum : ∑ i ∈ (Finset.univ : Finset (Fin 3)), presigSec3.kShare i = 7 := by decide
  have hk : ∑ i ∈ (Finset.univ : Finset (Fin 3)), presigSec3.kShare i ≠ 0 := by decide
  have hγ : ∑ i ∈ (Finset.univ : Finset (Fin 3)), presigSec3.gammaShare i ≠ 0 := by decide
  have hr : id ((∑ i ∈ (Finset.univ : Finset (Fin 3)), presigSec3.kShare i)⁻¹ • (1 : ZMod 11)) ≠
      0 := by
    rw [hksum, inv_seven_zmod11]
    decide
  have hr1 : sig₁.1 ≠ 0 := by
    change id (presignBuild Finset.univ (1 : ZMod 11) id xShares3 presigSec3
      idealTranscript3).pub.noncePoint ≠ 0
    rw [presignBuild_noncePoint Finset.univ (1 : ZMod 11) id xShares3 presigSec3 idealTranscript3
      hγ hδ]
    exact hr
  refine ⟨presigReuse_s_ne Finset.univ (1 : ZMod 11) id xShares3 presigSec3 idealTranscript3
      (by decide) hk hσ,
    (presigReuseRecoverInvNonce_eq Finset.univ (1 : ZMod 11) id xShares3 presigSec3
      idealTranscript3 (by decide) hσ).trans hksum,
    (presigReuseRecoverEffNonce_eq Finset.univ (1 : ZMod 11) id xShares3 presigSec3
      idealTranscript3 (by decide) hσ).trans (by rw [hksum, inv_seven_zmod11]),
    (presigReuseRecoverSk_eq_secretKey Finset.univ (1 : ZMod 11) id xShares3 presigSec3
      idealTranscript3 (by decide) hk hr1 hσ).trans (by decide),
    advantage_presigReuseKeyRecoveryGame_eq_one Finset.univ (Finset.mem_univ (0 : Fin 3))
      (1 : ZMod 11) id presigSec3 deltaMasks3 sigmaMasks3 (by decide) hk hγ hr⟩

end ConcreteQ11

end CslibFrontierTests.ThresholdECDSA
