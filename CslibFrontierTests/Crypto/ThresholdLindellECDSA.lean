/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Protocols.Threshold.LindellECDSA.Word
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Tests for Lindell '17 Two-Party ECDSA Building Blocks

Concrete executable and theorem-level non-vacuity witnesses and negative boundary tests for
`Cslib.Crypto.Protocols.Threshold.LindellECDSA`:

* **Concrete non-vacuity witness (`q = 7`, `N = 29 * 41 = 1189`, `B_ρ = 140`, `G = ZMod 7`)**:
  instantiates `lindell2PSign_correct`, `lindell_party1_session_view_stat_sim_le` (`≤ 1 / 20`),
  `lindell_modulus_sizing_bound` (`σ = 4`), and `lindell_malformed_c3_verify_eq_decide`
  separating `x₁_lo = 2 < 4` (`true`) from `x₁_hi = 5 ≥ 4` (`false`).
* **Pointwise 2-to-1 `rx` fiber witnesses**: instantiates `lindell_malformed_c3_verify_eq_decide`
  on both the non-injective `rxSquare a = a ^ 2` over `ZMod 7` and a wraparound/infinity-colliding
  map `rxWrap` with a 4-to-1 fiber elsewhere and `rxWrap 0 = rxWrap 3`.
* **Semi-honest Corrupt-Party-2 hybrid witness**: exercises `lindellParty2RealView`,
  `lindellParty2HybridView`, and `eval_lindellParty2RealView_eq_hybrid` at `q = 7, N = 1189`.
* **Negative boundaries**:
  - Violating `B_ρ * q + q ^ 2 ≤ N` (`B_ρ = 200` with `ρ = 180`) causes wraparound modulo `1189` so
    `lindell2PSign` disagrees with `ecdsaSign` and fails `ecdsaVerify`.
  - Degenerate zero-coordinate signatures `(0, s)` and `(r, 0)`, point-at-infinity recovery `X = 0`
    even when `rx 0 = 1 ≠ 0`, and unvalidated public key `Q = 0` are rejected by `ecdsaVerify`.
  - Wraparound collision on `q = 5, N = 77` (modeling `E(𝔽_7)` of prime order `5`): when the
    pointwise 2-to-1 fiber condition fails, `ecdsaVerify` returns `true ≠ decide (3 < 2)`.
* **Word-level Schnorr-group witness (`(p, q, g) = (23, 11, 2)`, `N = 59 * 61 = 3599`,
  `B_ρ = 300`, `n = 6`) and asymptotic/secrecy-boundary checks**: exercises concrete executable
  word signing (`q = 5, N = 11 * 13 = 143`, `lindellWordParty1Finish` on `lindellWordScaleAddC3`,
  `s = 0` rejection, and `ecdsaWordRecoverNoncePoint`), `LindellWordSchedule schnorrGroups`,
  `lindellWordParty1Finish_mem_support_lindellWordParty2Msg`,
  `closeTo_lindellWordParty1RealView_simView` (against factored
  `ecdsaWordIdeal >>= lindellWordSemiHonestParty1Sim` with abort term `1 / 10`),
  `isPPTOn_lindellWordSemiHonestParty1Sim`, `computableInPolyTime_ecdsaWordSign`, positive
  asymptotic `lindell_party1_word_stat_indistinguishable`, negative small-`q` `s = 0` abort
  separation, negative zero-`r` fiber separation, negative key-leakage secrecy-boundary separation
  from `PrimeOrderGroupFamily.DiscreteLog`, and universal plus concrete negative boundary checks
  for zero/out-of-range scalars, `B_ρ = 0`, `pk = []`, `encNat 1`, `cKey = encNat 0`,
  `c₃ ∈ {encNat 0, encNat 1}`, `vTilde = 0`, and trailing-`false` framing separation.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.ThresholdLindellECDSA

open Cslib Cslib.Crypto Cslib.Crypto.Paillier Turing.MultiTapeTM
open Cslib.Crypto.Protocols.Threshold Cslib.Probability
open scoped Cslib.Probability.PMF ENNReal NNReal

private theorem prime_7 : Nat.Prime 7 := by decide
private theorem prime_29 : Nat.Prime 29 := by decide
private theorem prime_41 : Nat.Prime 41 := by decide

private theorem totient_1189 : (1189 : ℕ).totient = 1120 := by
  have h : (1189 : ℕ) = 29 * 41 := by norm_num
  rw [h, Nat.totient_mul ((Nat.coprime_primes prime_29 prime_41).mpr (by decide)),
    Nat.totient_prime prime_29, Nat.totient_prime prime_41]

private theorem coprime_1189_totient : (1189 : ℕ).Coprime (1189 : ℕ).totient := by
  rw [totient_1189]
  decide

section Concrete

local instance : Fact (Nat.Prime 7) := ⟨prime_7⟩

private theorem ecdsaSign_snd_ne_zero_zmod7 (rx : ZMod 7 → ZMod 7) (x k : (ZMod 7)ˣ)
    (m' : ZMod 7) (hnum : m' + rx ((k : ZMod 7) • (1 : ZMod 7)) * (x : ZMod 7) ≠ 0) :
    (ecdsaSign (1 : ZMod 7) rx x k m').2 ≠ 0 := by
  intro h0
  have hmul : (k : ZMod 7) * (ecdsaSign (1 : ZMod 7) rx x k m').2 = 0 := by
    rw [h0, mul_zero]
  rw [ecdsaSign] at hmul
  dsimp only at hmul
  rw [mul_inv_cancel_left₀ (Units.ne_zero k)] at hmul
  simpa only [mul_assoc] using hnum hmul

private theorem k1_mul_inv_k1k2_zmod7 (k₁ k₂ : (ZMod 7)ˣ) :
    (k₁ : ZMod 7) * ((k₁ * k₂ : (ZMod 7)ˣ) : ZMod 7)⁻¹ = (k₂ : ZMod 7)⁻¹ := by
  rw [Units.val_mul, mul_inv, mul_inv_cancel_left₀ (Units.ne_zero k₁)]

private theorem two_mul_k1_ecdsaSign_ne_1189 (rx : ZMod 7 → ZMod 7) (x₁ x₂ k₁ : (ZMod 7)ˣ)
    (h : 2 * (5 : ZMod 7) * (2 + rx (((k₁ * Units.mk0 (3 : ZMod 7) (by decide) : (ZMod 7)ˣ) :
      ZMod 7) • (1 : ZMod 7)) * ((x₁ * x₂ : (ZMod 7)ˣ) : ZMod 7)) ≠ (1189 : ZMod 7)) :
    2 * (k₁ : ZMod 7) * (ecdsaSign (1 : ZMod 7) rx (x₁ * x₂)
      (k₁ * Units.mk0 (3 : ZMod 7) (by decide)) 2).2 ≠ (1189 : ZMod 7) := by
  rw [mul_assoc, ecdsaSign]
  dsimp only
  rw [← mul_assoc (k₁ : ZMod 7), k1_mul_inv_k1k2_zmod7,
    show ((Units.mk0 (3 : ZMod 7) (by decide) : (ZMod 7)ˣ) : ZMod 7)⁻¹ = 5 from
      inv_eq_of_mul_eq_one_right (by decide)]
  simpa only [mul_assoc] using h

/-- Concrete non-vacuity witness at `q = 7`, `N = 29 * 41 = 1189`, `B_ρ = 140` over `G = ZMod 7`
(`g = 1`, `rx = id`), certifying correctness, full-session Corrupt-Party-1 statistical simulation
(`≤ 1 / 20`), modulus sizing (`σ = 4`), and active 1-bit selective-failure separation at `τ = 4`. -/
theorem witness_lindell_q7_N1189 :
    let x₁_lo : (ZMod 7)ˣ := Units.mk0 (2 : ZMod 7) (by decide)
    let x₁_hi : (ZMod 7)ˣ := Units.mk0 (5 : ZMod 7) (by decide)
    let x₂ : (ZMod 7)ˣ := Units.mk0 (3 : ZMod 7) (by decide)
    let k₁ : (ZMod 7)ˣ := Units.mk0 (2 : ZMod 7) (by decide)
    let k₂ : (ZMod 7)ˣ := Units.mk0 (3 : ZMod 7) (by decide)
    let c_key_lo : (ZMod (1189 ^ 2))ˣ :=
      oneAddPowHom 1189 (.ofAdd ((x₁_lo : ZMod 7).val : ZMod 1189)) * powSelfHom 1189 1
    let c_key_hi : (ZMod (1189 ^ 2))ˣ :=
      oneAddPowHom 1189 (.ofAdd ((x₁_hi : ZMod 7).val : ZMod 1189)) * powSelfHom 1189 1
    let r : ZMod 7 := id (((k₁ * k₂ : (ZMod 7)ˣ) : ZMod 7) • (1 : ZMod 7))
    (ecdsaVerify (1 : ZMod 7) id (lindellJointPublicKey (1 : ZMod 7) x₁_lo x₂) 2
      (lindell2PSign 1189 (B_ρ := 140) (1 : ZMod 7) id c_key_lo x₂ k₁ k₂ 2
        ⟨50, by omega⟩ 1) = true) ∧
    (dist (lindellParty1RealView 1189 140 (1 : ZMod 7) id c_key_lo x₁_lo k₁ 2)
      (lindellParty1SimView 1189 140 (1 : ZMod 7) id x₁_lo k₁ 2) ≤ (1 : ℝ) / 20) ∧
    (7 ^ 2 * 2 ^ 4 + 7 ^ 2 ≤ 1189) ∧
    (ecdsaVerify (1 : ZMod 7) id (lindellJointPublicKey (1 : ZMod 7) x₁_lo x₂) 2
      (r, lindellParty1Finish 1189 7 (1189 : ℕ).totient k₁
        (lindellMaliciousC3 1189 7 c_key_lo
          (lindellMtilde k₂ 2) (lindellVtilde k₂ x₂ r) 4 1)) = true) ∧
    (ecdsaVerify (1 : ZMod 7) id (lindellJointPublicKey (1 : ZMod 7) x₁_hi x₂) 2
      (r, lindellParty1Finish 1189 7 (1189 : ℕ).totient k₁
        (lindellMaliciousC3 1189 7 c_key_hi
          (lindellMtilde k₂ 2) (lindellVtilde k₂ x₂ r) 4 1)) = false) := by
  intro x₁_lo x₁_hi x₂ k₁ k₂ c_key_lo c_key_hi r
  have hc_lo : c_key_lo ∈
      (ProbComp.eval (paillierEncrypt 1189 ((x₁_lo : ZMod 7).val : ZMod 1189))).support :=
    mem_support_paillierEncrypt.2 ⟨1, rfl⟩
  have hc_hi : c_key_hi ∈
      (ProbComp.eval (paillierEncrypt 1189 ((x₁_hi : ZMod 7).val : ZMod 1189))).support :=
    mem_support_paillierEncrypt.2 ⟨1, rfl⟩
  have hguard : 140 * 7 + 7 ^ 2 ≤ 1189 := by norm_num
  have hcop : (1189 : ℕ).Coprime (1189 : ℕ).totient := coprime_1189_totient
  have hndvd : ¬ (7 : ℕ) ∣ 1189 := by decide
  have hsym : ∀ a : ZMod 7, a ≠ 0 →
      id (a • (1 : ZMod 7)) = id (((k₁ * k₂ : (ZMod 7)ˣ) : ZMod 7) • (1 : ZMod 7)) →
        a = ((k₁ * k₂ : (ZMod 7)ˣ) : ZMod 7) ∨ a = -((k₁ * k₂ : (ZMod 7)ˣ) : ZMod 7) := by
    intro a _ hab
    exact Or.inl (by simpa only [id_eq, smul_eq_mul, mul_one] using hab)
  have hsig_eq := lindell2PSign_eq_ecdsaSign (B_ρ := 140) hcop hguard
    (1 : ZMod 7) id hc_lo x₂ k₁ k₂ 2 ⟨50, by omega⟩ 1
  have hr_ne : (ecdsaSign (1 : ZMod 7) id (x₁_lo * x₂) (k₁ * k₂) 2).1 ≠ 0 := by decide
  have hs_lo_ne := ecdsaSign_snd_ne_zero_zmod7 id (x₁_lo * x₂) (k₁ * k₂) 2 (by decide)
  have hs_hi_ne := ecdsaSign_snd_ne_zero_zmod7 id (x₁_hi * x₂) (k₁ * k₂) 2 (by decide)
  have hne_neg_lo : 2 * (k₁ : ZMod 7) * (ecdsaSign (1 : ZMod 7) id (x₁_lo * x₂) (k₁ * k₂) 2).2 ≠
      (1189 : ZMod 7) := two_mul_k1_ecdsaSign_ne_1189 id x₁_lo x₂ k₁ (by decide)
  have hne_neg_hi : 2 * (k₁ : ZMod 7) * (ecdsaSign (1 : ZMod 7) id (x₁_hi * x₂) (k₁ * k₂) 2).2 ≠
      (1189 : ZMod 7) := two_mul_k1_ecdsaSign_ne_1189 id x₁_hi x₂ k₁ (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact lindell2PSign_correct hcop hguard (1 : ZMod 7) (by decide) id hc_lo x₂ k₁ k₂ 2
      ⟨50, by omega⟩ 1 (hsig_eq ▸ hr_ne) (hsig_eq ▸ hs_lo_ne)
  · exact (lindell_party1_session_view_stat_sim_le 1189 140 (1 : ZMod 7) id hcop hguard hc_lo k₁
      2).trans_eq (by norm_num)
  · exact @lindell_modulus_sizing_bound 7 1189 140 4 ⟨by norm_num⟩ hguard (by norm_num)
  · exact (lindell_malformed_c3_verify_eq_decide hcop hndvd (by norm_num)
      (by decide) (by decide) (1 : ZMod 7) (by decide) id hc_lo x₂ k₁ k₂ 2 1 hsym hr_ne hs_lo_ne
      (by simpa [mul_assoc] using hne_neg_lo)).trans (by decide)
  · exact (lindell_malformed_c3_verify_eq_decide hcop hndvd (by norm_num)
      (by decide) (by decide) (1 : ZMod 7) (by decide) id hc_hi x₂ k₁ k₂ 2 1 hsym hr_ne hs_hi_ne
      (by simpa [mul_assoc] using hne_neg_hi)).trans (by decide)

/-- Non-injective 2-to-1 projection `a ↦ a ^ 2` on `ZMod 7`: it satisfies
`rxSquare ((-a) • 1) = rxSquare (a • 1)` (matching unreduced affine `x`-coordinate negation
symmetry, without the `p > q` wraparound collisions of `x mod q`) while separating `x₁_lo = 2 < 4`
(`true`) from `x₁_hi = 5 ≥ 4` (`false`) under `lindell_malformed_c3_verify_eq_decide`. -/
theorem witness_lindell_ec_rxSquare_q7_N1189 :
    let rxSquare : ZMod 7 → ZMod 7 := fun a => a ^ 2
    let x₁_lo : (ZMod 7)ˣ := Units.mk0 (2 : ZMod 7) (by decide)
    let x₁_hi : (ZMod 7)ˣ := Units.mk0 (5 : ZMod 7) (by decide)
    let x₂ : (ZMod 7)ˣ := Units.mk0 (3 : ZMod 7) (by decide)
    let k₁ : (ZMod 7)ˣ := Units.mk0 (2 : ZMod 7) (by decide)
    let k₂ : (ZMod 7)ˣ := Units.mk0 (3 : ZMod 7) (by decide)
    let c_key_lo : (ZMod (1189 ^ 2))ˣ :=
      oneAddPowHom 1189 (.ofAdd ((x₁_lo : ZMod 7).val : ZMod 1189)) * powSelfHom 1189 1
    let c_key_hi : (ZMod (1189 ^ 2))ˣ :=
      oneAddPowHom 1189 (.ofAdd ((x₁_hi : ZMod 7).val : ZMod 1189)) * powSelfHom 1189 1
    let r : ZMod 7 := rxSquare (((k₁ * k₂ : (ZMod 7)ˣ) : ZMod 7) • (1 : ZMod 7))
    (¬ Function.Injective fun a : ZMod 7 => rxSquare (a • (1 : ZMod 7))) ∧
    (ecdsaVerify (1 : ZMod 7) rxSquare (lindellJointPublicKey (1 : ZMod 7) x₁_lo x₂) 2
      (r, lindellParty1Finish 1189 7 (1189 : ℕ).totient k₁
        (lindellMaliciousC3 1189 7 c_key_lo
          (lindellMtilde k₂ 2) (lindellVtilde k₂ x₂ r) 4 1)) = true) ∧
    (ecdsaVerify (1 : ZMod 7) rxSquare (lindellJointPublicKey (1 : ZMod 7) x₁_hi x₂) 2
      (r, lindellParty1Finish 1189 7 (1189 : ℕ).totient k₁
        (lindellMaliciousC3 1189 7 c_key_hi
          (lindellMtilde k₂ 2) (lindellVtilde k₂ x₂ r) 4 1)) = false) := by
  intro rxSquare x₁_lo x₁_hi x₂ k₁ k₂ c_key_lo c_key_hi r
  have hc_lo : c_key_lo ∈
      (ProbComp.eval (paillierEncrypt 1189 ((x₁_lo : ZMod 7).val : ZMod 1189))).support :=
    mem_support_paillierEncrypt.2 ⟨1, rfl⟩
  have hc_hi : c_key_hi ∈
      (ProbComp.eval (paillierEncrypt 1189 ((x₁_hi : ZMod 7).val : ZMod 1189))).support :=
    mem_support_paillierEncrypt.2 ⟨1, rfl⟩
  have hsym : ∀ a : ZMod 7, a ≠ 0 →
      rxSquare (a • (1 : ZMod 7)) = rxSquare (((k₁ * k₂ : (ZMod 7)ˣ) : ZMod 7) • (1 : ZMod 7)) →
        a = ((k₁ * k₂ : (ZMod 7)ˣ) : ZMod 7) ∨ a = -((k₁ * k₂ : (ZMod 7)ˣ) : ZMod 7) := by
    intro a _ hab
    simpa [rxSquare, sq_eq_sq_iff_eq_or_eq_neg] using hab
  have hr_ne : (ecdsaSign (1 : ZMod 7) rxSquare (x₁_lo * x₂) (k₁ * k₂) 2).1 ≠ 0 := by decide
  have hs_lo_ne := ecdsaSign_snd_ne_zero_zmod7 rxSquare (x₁_lo * x₂) (k₁ * k₂) 2 (by decide)
  have hs_hi_ne := ecdsaSign_snd_ne_zero_zmod7 rxSquare (x₁_hi * x₂) (k₁ * k₂) 2 (by decide)
  have hne_neg_lo : 2 * (k₁ : ZMod 7) *
      (ecdsaSign (1 : ZMod 7) rxSquare (x₁_lo * x₂) (k₁ * k₂) 2).2 ≠ (1189 : ZMod 7) :=
    two_mul_k1_ecdsaSign_ne_1189 rxSquare x₁_lo x₂ k₁ (by decide)
  have hne_neg_hi : 2 * (k₁ : ZMod 7) *
      (ecdsaSign (1 : ZMod 7) rxSquare (x₁_hi * x₂) (k₁ * k₂) 2).2 ≠ (1189 : ZMod 7) :=
    two_mul_k1_ecdsaSign_ne_1189 rxSquare x₁_hi x₂ k₁ (by decide)
  refine ⟨fun hinj => absurd (hinj (a₁ := (1 : ZMod 7)) (a₂ := (6 : ZMod 7)) (by decide))
    (by decide), ?_, ?_⟩
  · exact (lindell_malformed_c3_verify_eq_decide coprime_1189_totient (by decide) (by norm_num)
      (by decide) (by decide) (1 : ZMod 7) (by decide) rxSquare hc_lo x₂ k₁ k₂ 2 1 hsym hr_ne
      hs_lo_ne hne_neg_lo).trans (by decide)
  · exact (lindell_malformed_c3_verify_eq_decide coprime_1189_totient (by decide) (by norm_num)
      (by decide) (by decide) (1 : ZMod 7) (by decide) rxSquare hc_hi x₂ k₁ k₂ 2 1 hsym hr_ne
      hs_hi_ne hne_neg_hi).trans (by decide)

/-- Positive witness for the weakened pointwise nonzero-scalar fiber hypothesis of
`lindell_malformed_c3_verify_eq_decide`: `rxWrap` has BOTH a 4-to-1 fiber (`{1, 2, 5, 6} ↦ 1`)
AND an infinity collision (`rxWrap 0 = rxWrap 3 = 2`), so global 2-to-1 symmetry fails, yet at
session nonce `k₁ * k₂ = 3` (`r = 2`) the nonzero-scalar fiber `{3, 4}` is 2-to-1 and verification
still separates `x₁_lo = 1 < 4` (`true`) from `x₁_hi = 5 ≥ 4` (`false`). -/
theorem witness_lindell_pointwise_fiber_q7_N1189 :
    let rxWrap : ZMod 7 → ZMod 7 := fun a =>
      if a = 0 then 2 else if a = 2 ∨ a = 5 then 1 else a ^ 2
    let x₁_lo : (ZMod 7)ˣ := Units.mk0 (1 : ZMod 7) (by decide)
    let x₁_hi : (ZMod 7)ˣ := Units.mk0 (5 : ZMod 7) (by decide)
    let x₂ : (ZMod 7)ˣ := Units.mk0 (3 : ZMod 7) (by decide)
    let k₁ : (ZMod 7)ˣ := Units.mk0 (1 : ZMod 7) (by decide)
    let k₂ : (ZMod 7)ˣ := Units.mk0 (3 : ZMod 7) (by decide)
    let c_key_lo : (ZMod (1189 ^ 2))ˣ :=
      oneAddPowHom 1189 (.ofAdd ((x₁_lo : ZMod 7).val : ZMod 1189)) * powSelfHom 1189 1
    let c_key_hi : (ZMod (1189 ^ 2))ˣ :=
      oneAddPowHom 1189 (.ofAdd ((x₁_hi : ZMod 7).val : ZMod 1189)) * powSelfHom 1189 1
    let r : ZMod 7 := rxWrap (((k₁ * k₂ : (ZMod 7)ˣ) : ZMod 7) • (1 : ZMod 7))
    (¬ ∀ a b : ZMod 7, rxWrap (a • (1 : ZMod 7)) = rxWrap (b • (1 : ZMod 7)) →
      a = b ∨ a = -b) ∧
    (ecdsaVerify (1 : ZMod 7) rxWrap (lindellJointPublicKey (1 : ZMod 7) x₁_lo x₂) 2
      (r, lindellParty1Finish 1189 7 (1189 : ℕ).totient k₁
        (lindellMaliciousC3 1189 7 c_key_lo
          (lindellMtilde k₂ 2) (lindellVtilde k₂ x₂ r) 4 1)) = true) ∧
    (ecdsaVerify (1 : ZMod 7) rxWrap (lindellJointPublicKey (1 : ZMod 7) x₁_hi x₂) 2
      (r, lindellParty1Finish 1189 7 (1189 : ℕ).totient k₁
        (lindellMaliciousC3 1189 7 c_key_hi
          (lindellMtilde k₂ 2) (lindellVtilde k₂ x₂ r) 4 1)) = false) := by
  intro rxWrap x₁_lo x₁_hi x₂ k₁ k₂ c_key_lo c_key_hi r
  have hc_lo : c_key_lo ∈
      (ProbComp.eval (paillierEncrypt 1189 ((x₁_lo : ZMod 7).val : ZMod 1189))).support :=
    mem_support_paillierEncrypt.2 ⟨1, rfl⟩
  have hc_hi : c_key_hi ∈
      (ProbComp.eval (paillierEncrypt 1189 ((x₁_hi : ZMod 7).val : ZMod 1189))).support :=
    mem_support_paillierEncrypt.2 ⟨1, rfl⟩
  have hsym : ∀ a : ZMod 7, a ≠ 0 →
      rxWrap (a • (1 : ZMod 7)) = rxWrap (((k₁ * k₂ : (ZMod 7)ˣ) : ZMod 7) • (1 : ZMod 7)) →
        a = ((k₁ * k₂ : (ZMod 7)ˣ) : ZMod 7) ∨ a = -((k₁ * k₂ : (ZMod 7)ˣ) : ZMod 7) := by
    decide
  have hr_ne : (ecdsaSign (1 : ZMod 7) rxWrap (x₁_lo * x₂) (k₁ * k₂) 2).1 ≠ 0 := by decide
  have hs_lo_ne := ecdsaSign_snd_ne_zero_zmod7 rxWrap (x₁_lo * x₂) (k₁ * k₂) 2 (by decide)
  have hs_hi_ne := ecdsaSign_snd_ne_zero_zmod7 rxWrap (x₁_hi * x₂) (k₁ * k₂) 2 (by decide)
  have hne_neg_lo : 2 * (k₁ : ZMod 7) *
      (ecdsaSign (1 : ZMod 7) rxWrap (x₁_lo * x₂) (k₁ * k₂) 2).2 ≠ (1189 : ZMod 7) :=
    two_mul_k1_ecdsaSign_ne_1189 rxWrap x₁_lo x₂ k₁ (by decide)
  have hne_neg_hi : 2 * (k₁ : ZMod 7) *
      (ecdsaSign (1 : ZMod 7) rxWrap (x₁_hi * x₂) (k₁ * k₂) 2).2 ≠ (1189 : ZMod 7) :=
    two_mul_k1_ecdsaSign_ne_1189 rxWrap x₁_hi x₂ k₁ (by decide)
  refine ⟨fun h => absurd (h 1 2 (by decide)) (by decide), ?_, ?_⟩
  · exact (lindell_malformed_c3_verify_eq_decide coprime_1189_totient (by decide) (by norm_num)
      (by decide) (by decide) (1 : ZMod 7) (by decide) rxWrap hc_lo x₂ k₁ k₂ 2 1 hsym hr_ne
      hs_lo_ne hne_neg_lo).trans (by decide)
  · exact (lindell_malformed_c3_verify_eq_decide coprime_1189_totient (by decide) (by norm_num)
      (by decide) (by decide) (1 : ZMod 7) (by decide) rxWrap hc_hi x₂ k₁ k₂ 2 1 hsym hr_ne
      hs_hi_ne hne_neg_hi).trans (by decide)

/-- Concrete non-vacuity witness for semi-honest Section 3B (`lindellParty2RealView`,
`lindellParty2HybridView`, and `eval_lindellParty2RealView_eq_hybrid`) at `q = 7, N = 1189`: the
real and Schnorr-HVZK hybrid view laws coincide, and any view in the hybrid support preserves
`v.state.pk = x₂ • v.state.pk1`. -/
theorem witness_lindell_party2_q7_N1189 :
    let x₂ : (ZMod 7)ˣ := Units.mk0 (3 : ZMod 7) (by decide)
    let k₂ : (ZMod 7)ˣ := Units.mk0 (3 : ZMod 7) (by decide)
    let ι : ZMod 7 ↪ ZMod 7 := Function.Embedding.refl (ZMod 7)
    ProbComp.eval (lindellParty2RealView 1189 ι (1 : ZMod 7) id x₂ k₂ 2) =
        ProbComp.eval (lindellParty2HybridView 1189 ι (1 : ZMod 7) id x₂ k₂ 2) ∧
      ∀ v ∈ (ProbComp.eval (lindellParty2HybridView 1189 ι (1 : ZMod 7) id x₂ k₂ 2)).support,
        v.state.pk = (x₂ : ZMod 7) • v.state.pk1 := by
  intro x₂ k₂ ι
  refine ⟨eval_lindellParty2RealView_eq_hybrid 1189 ι (1 : ZMod 7) id x₂ k₂ 2, fun v hv => ?_⟩
  simp only [lindellParty2HybridView, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hv
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hv
  dsimp only
  rw [smul_smul, mul_inv_cancel₀ (Units.ne_zero x₂), one_smul]

/-- **Negative boundary (guard violation causes wraparound corruption)**: setting `B_ρ = 200` at
`q = 7`, `N = 1189` violates `B_ρ * q + q ^ 2 ≤ N` (`200 * 7 + 49 = 1449 > 1189`), and at `ρ = 180`
the plaintext `180 * 7 + m̃ + ṽ * x₁ ≥ 1260` wraps around modulo `1189`, causing `lindell2PSign`
to differ from `ecdsaSign` and fail `ecdsaVerify`. -/
theorem boundary_guard_violation_corrupts_sig :
    let x₁ : (ZMod 7)ˣ := Units.mk0 (2 : ZMod 7) (by decide)
    let x₂ : (ZMod 7)ˣ := Units.mk0 (3 : ZMod 7) (by decide)
    let k₁ : (ZMod 7)ˣ := Units.mk0 (2 : ZMod 7) (by decide)
    let k₂ : (ZMod 7)ˣ := Units.mk0 (3 : ZMod 7) (by decide)
    let c_key : (ZMod (1189 ^ 2))ˣ :=
      oneAddPowHom 1189 (.ofAdd ((x₁ : ZMod 7).val : ZMod 1189)) * powSelfHom 1189 1
    let sig_mal := lindell2PSign 1189 (B_ρ := 200) (1 : ZMod 7) id c_key x₂ k₁ k₂ 2
      ⟨180, by omega⟩ 1
    sig_mal ≠ ecdsaSign (1 : ZMod 7) id (x₁ * x₂) (k₁ * k₂) 2 ∧
      ecdsaVerify (1 : ZMod 7) id (lindellJointPublicKey (1 : ZMod 7) x₁ x₂) 2 sig_mal = false := by
  intro x₁ x₂ k₁ k₂ c_key sig_mal
  have hc : c_key ∈
      (ProbComp.eval (paillierEncrypt 1189 ((x₁ : ZMod 7).val : ZMod 1189))).support :=
    mem_support_paillierEncrypt.2 ⟨1, rfl⟩
  have hdec : paillierDecrypt 1189 (1189 : ℕ).totient
      (lindellParty2Msg 1189 7 200 c_key x₂ k₂
        (id (((k₁ * k₂ : (ZMod 7)ˣ) : ZMod 7) • (1 : ZMod 7))) 2 ⟨180, by omega⟩ 1) =
      ((180 * 7 + lindellMtilde k₂ 2 +
        lindellVtilde k₂ x₂ (id (((k₁ * k₂ : (ZMod 7)ˣ) : ZMod 7) • (1 : ZMod 7))) *
          (x₁ : ZMod 7).val : ℕ) : ZMod 1189) :=
    paillierDecrypt_lindellEvalC3 coprime_1189_totient 7 (x₁ : ZMod 7).val _ _ 180 hc 1
  have hk2_inv : ((k₂ : ZMod 7)⁻¹) = 5 := inv_eq_of_mul_eq_one_right (by decide)
  have hk1_inv : ((k₁ : ZMod 7)⁻¹) = 4 := inv_eq_of_mul_eq_one_right (by decide)
  have hs_val : sig_mal.2 = 1 := by
    change lindellParty1Finish 1189 7 (1189 : ℕ).totient k₁ _ = (1 : ZMod 7)
    unfold lindellParty1Finish
    rw [hdec, lindellMtilde, lindellVtilde, hk2_inv, hk1_inv]
    decide
  have hr_val : sig_mal.1 = 6 := by decide
  constructor
  · intro heq
    have hmul := congrArg (fun p : ZMod 7 × ZMod 7 => ((k₁ * k₂ : (ZMod 7)ˣ) : ZMod 7) * p.2) heq
    rw [hs_val, ecdsaSign] at hmul
    dsimp only [id_eq, smul_eq_mul] at hmul
    rw [mul_one, mul_inv_cancel_left₀ (Units.ne_zero (k₁ * k₂))] at hmul
    revert hmul
    decide
  · rw [Bool.eq_false_iff, ne_eq, ecdsaVerify_eq_true_iff]
    rintro ⟨_, _, _, _, hrx⟩
    rw [ecdsaRecoverNoncePoint, lindellJointPublicKey, ecdsaPublicKey, hr_val, hs_val] at hrx
    simp only [inv_one, id_eq, smul_eq_mul] at hrx
    revert hrx
    decide

/-- **Negative boundary (degenerate zero coordinates fail verification)**: `ecdsaVerify` rejects
any pair with `r = 0` or `s = 0`. -/
theorem boundary_zero_sig_rejected :
    let Q : ZMod 7 := 6
    ecdsaVerify (1 : ZMod 7) id Q 2 (0, 1) = false ∧
      ecdsaVerify (1 : ZMod 7) id Q 2 (1, 0) = false := by
  decide

/-- **Negative boundary (point at infinity and zero public key rejected)**: even when
`rx 0 = 1 ≠ 0`, `ecdsaVerify` rejects `X = ecdsaRecoverNoncePoint g Q m' sig = 0` (both on honest
`Q = 2, m' = 5` and on `Q = 0, m' = 0`), and rejects unvalidated `Q = 0` even when `X = 1 ≠ 0`. -/
theorem boundary_infinity_and_zero_pk_rejected :
    let rxInf : ZMod 7 → ZMod 7 := fun a => if a = 0 then 1 else a
    ecdsaRecoverNoncePoint (q := 7) (1 : ZMod 7) 2 5 (1, 1) = 0 ∧
    ecdsaVerify (1 : ZMod 7) rxInf 2 5 (1, 1) = false ∧
    ecdsaVerify (1 : ZMod 7) rxInf 0 0 (1, 1) = false ∧
    ecdsaVerify (1 : ZMod 7) rxInf 0 1 (1, 1) = false := by
  simp only [ecdsaVerify, ecdsaRecoverNoncePoint, inv_one]
  decide

/-- **Negative boundary (wraparound collision breaks selective-failure characterization)**: on
`q = 5`, `N = 7 * 11 = 77` with `rxWrap a := if a = 0 then 0 else 1` (modeling `E(𝔽_7)` of prime
order `5` where all 4 nonzero points satisfy `x mod 5 = 1`), all non-fiber hypotheses of
`lindell_malformed_c3_verify_eq_decide` hold at `τ = 2, x₁ = 3, x₂ = k₁ = k₂ = 1, m' = 1`, yet the
forged `s_mal = 2` recovers `R' = 2 ≠ 0` with `rxWrap R' = 1 = r`, so `ecdsaVerify` returns
`true ≠ decide (3 < 2)`. -/
theorem boundary_wraparound_breaks_selective_failure_q5_N77 :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let rxWrap : ZMod 5 → ZMod 5 := fun a => if a = 0 then 0 else 1
    let x₁ : (ZMod 5)ˣ := Units.mk0 (3 : ZMod 5) (by decide)
    let c_key : (ZMod (77 ^ 2))ˣ :=
      oneAddPowHom 77 (.ofAdd ((x₁ : ZMod 5).val : ZMod 77)) * powSelfHom 77 1
    let r : ZMod 5 := rxWrap (((1 * 1 : (ZMod 5)ˣ) : ZMod 5) • (1 : ZMod 5))
    let c₃_mal := lindellMaliciousC3 77 5 c_key (lindellMtilde (1 : (ZMod 5)ˣ) 1)
      (lindellVtilde (1 : (ZMod 5)ˣ) 1 r) 2 1
    let s_mal := lindellParty1Finish 77 5 (77 : ℕ).totient (1 : (ZMod 5)ˣ) c₃_mal
    (77 : ℕ).Coprime (77 : ℕ).totient ∧ ¬ (5 : ℕ) ∣ 77 ∧ 2 * 5 ^ 2 ≤ 77 ∧
    ecdsaVerify (1 : ZMod 5) rxWrap (lindellJointPublicKey (1 : ZMod 5) x₁ 1) 1 (r, s_mal) =
      true ∧
    decide ((x₁ : ZMod 5).val < 2) = false := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro rxWrap x₁ c_key r c₃_mal s_mal
  have htot : (77 : ℕ).totient = 60 := by
    have h77 : (77 : ℕ) = 7 * 11 := by norm_num
    rw [h77, Nat.totient_mul ((Nat.coprime_primes (by decide) (by decide)).mpr (by decide)),
      Nat.totient_prime (by decide), Nat.totient_prime (by decide)]
  have hcop : (77 : ℕ).Coprime (77 : ℕ).totient := by rw [htot]; decide
  have hc : c_key ∈ (ProbComp.eval (paillierEncrypt 77 ((x₁ : ZMod 5).val : ZMod 77))).support :=
    mem_support_paillierEncrypt.2 ⟨1, rfl⟩
  have hdec := paillierDecrypt_lindellEvalC3 hcop 5 (x₁ : ZMod 5).val
    (lindellMaliciousOffset 77 5 (lindellMtilde (1 : (ZMod 5)ˣ) 1)
      (lindellVtilde (1 : (ZMod 5)ˣ) 1 r) 2)
    (lindellVtilde (1 : (ZMod 5)ˣ) 1 r + 5) 0 hc 1
  have hs : s_mal = 2 := by
    dsimp only [s_mal, c₃_mal, lindellParty1Finish, lindellMaliciousC3]
    rw [hdec]
    simp only [lindellMtilde, lindellVtilde, lindellMaliciousOffset, Units.val_one, inv_one]
    decide
  refine ⟨hcop, by decide, by norm_num, ?_, by decide⟩
  have h2inv : ((2 : ZMod 5)⁻¹) = 3 := inv_eq_of_mul_eq_one_right (by decide)
  rw [hs, ecdsaVerify_eq_true_iff, ecdsaRecoverNoncePoint, lindellJointPublicKey, ecdsaPublicKey,
    h2inv]
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

end Concrete

section WordConcrete

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Concrete Schnorr-group description `(p, q, g) = (23, 11, 2)` of prime order `q = 11`. -/
private def schnorr23 : SchnorrGroup.Desc where
  modulus := 23
  order := 11
  generatorResidue := 2
  prime_modulus := by decide
  prime_order := by decide
  one_lt_generator := by decide
  generator_lt := by decide
  generator_pow := by decide

/-- Concrete balanced Paillier modulus `N = 59 * 61 = 3599` (both primes have `size = 6`). -/
private def balMod3599 : BalancedModulus.Desc :=
  ⟨(59, 61), by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Concrete polynomial-time `LindellWordSchedule` over `schnorrGroups` at `(23, 11, 2)` with
`B_ρ = 300`, `m' = 2`, `x_corrupt = 3`, `k_corrupt = 4`. -/
private def testWordSchedule : LindellWordSchedule schnorrGroups where
  groupDesc _ := schnorr23
  rxWord _ w := ofBits w
  blindingBound _ := 300
  msg _ := 2
  corruptKeyShare _ := 3
  corruptNonceShare _ := 4
  blindingBound_pos _ := by decide
  corruptKeyShare_ne_zero _ := by decide
  corruptNonceShare_ne_zero _ := by decide
  computableInPolyTime_groupDesc := by realize_ppt
  computableInPolyTime_rxWord := by realize_ppt
  computableInPolyTime_blindingBound := by realize_ppt
  computableInPolyTime_msg := by realize_ppt
  computableInPolyTime_corruptKeyShare := by realize_ppt
  computableInPolyTime_corruptNonceShare := by realize_ppt

/-- Concrete executable check: at `q = 5, N = 11 * 13 = 143, ρ = 12` (`20 * 5 + 5 ^ 2 = 125 ≤ 143`),
the validated `Option` word pipeline (`lindellWordMtilde`, `lindellWordVtilde`,
`lindellWordScaleAddC3`, `lindellWordParty1Finish`) recovers the exact nonzero `s`-coordinate of
`ecdsaWordSign 5 (2 * 3 % 5) (3 * 4 % 5) 4 2` (`some 3`), while rejecting the degenerate `s = 0`
message `m' = 1` (`1 + 4 * 1 ≡ 0 [MOD 5]`) with `none` on both sides. -/
theorem witness_lindell_word_exec_q5_N143 :
    let pk := encNat 143
    let sk := encProd encNat encNat (143, 10 * 12)
    let cKey := encNat (Paillier.ciphertext 143 2 1)
    let run (m' : ℕ) :=
      (lindellWordMtilde 5 4 m').bind fun mT =>
        (lindellWordVtilde 5 4 3 4).bind fun vT =>
          let ctShift := encNat (Paillier.ciphertext 143 (12 * 5 + mT) 1)
          (lindellWordScaleAddC3 pk cKey ctShift vT).bind (lindellWordParty1Finish sk 5 3)
    Paillier.validCiphertext 143 cKey = true ∧
    run 2 = some 3 ∧
    run 2 = (ecdsaWordSign 5 (2 * 3 % 5) (3 * 4 % 5) 4 2).map Prod.snd ∧
    run 1 = none ∧
    ecdsaWordSign 5 (2 * 3 % 5) (3 * 4 % 5) 4 1 = none := by
  decide

/-- On `schnorr23`, every nonzero multiple of `g = 2` has residue modulo `23` not divisible by
`11`, so `testWordSchedule.rxZeroCard n = 0`. -/
private theorem testWordSchedule_rxZeroCard (n : ℕ) : testWordSchedule.rxZeroCard n = 0 := by
  rw [LindellWordSchedule.rxZeroCard, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k _
  let k' : ZMod schnorr23.order := k.val
  have hval : k'.val < 11 := ZMod.val_lt _
  have hpos : 0 < k'.val := ZMod.val_pos.mpr (Units.ne_zero k)
  change ((ofBits (SchnorrGroup.encode schnorr23 (k' •
      SchnorrGroup.generator schnorr23)) : ℕ) : ZMod 11) ≠ 0
  rw [← ZMod.natCast_zmod_val k', ← SchnorrGroup.smul_encode,
    SchnorrGroup.encode_generator, SchnorrGroup.smul, ofBits_bits, ofBits_bits]
  change ((Nat.powMod 2 k'.val 23 : ℕ) : ZMod 11) ≠ 0
  generalize k'.val = m at hval hpos ⊢
  interval_cases m <;> decide

/-- Concrete word-level non-vacuity witness on `schnorrGroups` `(23, 11, 2)` and `N = 59 * 61 =
3599` (`B_ρ = 300`, `n = 6`): instantiates
`lindellWordParty1Finish_mem_support_lindellWordParty2Msg`, `closeTo_lindellWordParty2Msg_simC3`
(including at `B_ρ = 0`), `closeTo_lindellWordParty1RealView_simView` (against factored
`ecdsaWordIdeal >>= lindellWordSemiHonestParty1Sim` with abort bound `1 / 10` and total error
`< 1`), `ecdsaWordRecoverNoncePoint_eq`, `isPPTOn_lindellWordSemiHonestParty1Sim`, and
`computableInPolyTime_ecdsaWordSign` across the nonempty `Paillier.encrypt` support. -/
theorem witness_lindell_word_schnorr23_N3599 :
    (ProbComp.eval (Paillier.encrypt 6 (encNat balMod3599.modulus) 3)).support.Nonempty ∧
    (∀ cKey ∈ (ProbComp.eval (Paillier.encrypt 6 (encNat balMod3599.modulus) 3)).support,
      (∀ c₃Opt ∈ (ProbComp.eval (lindellWordParty2Msg 6 (encNat balMod3599.modulus) 11 300 cKey
          5 8 7 2)).support,
        c₃Opt.isSome = true ∧
        c₃Opt.bind (lindellWordParty1Finish
          (encProd encNat encNat (balMod3599.modulus, balMod3599.totient)) 11 4) =
          (ecdsaWordSign 11 (3 * 5 % 11) (4 * 8 % 11) 7 2).map Prod.snd) ∧
      CloseTo
        (ProbComp.eval (lindellWordParty2Msg 6 (encNat balMod3599.modulus) 11 0 cKey 5 8 7 2))
        (ProbComp.eval (lindellWordParty1SimC3 6 (encNat balMod3599.modulus) 11 0 4
          (((Units.mk0 (4 : ZMod 11) (by decide) * Units.mk0 8 (by decide) : (ZMod 11)ˣ) :
              ZMod 11)⁻¹ *
            (2 + 7 * ((Units.mk0 (3 : ZMod 11) (by decide) * Units.mk0 5 (by decide) :
              (ZMod 11)ˣ) : ZMod 11))).val))
        ((11 : ℝ≥0∞) / 0 + 12 / 2 ^ 6) ∧
      CloseTo
        (ProbComp.eval (lindellWordParty1RealView schnorrGroups testWordSchedule 6
          (encNat balMod3599.modulus)
          (encProd encNat encNat (balMod3599.modulus, balMod3599.totient)) cKey))
        (ProbComp.eval (lindellWordParty1SimView schnorrGroups testWordSchedule 6
          (encNat balMod3599.modulus)
          (encProd encNat encNat (balMod3599.modulus, balMod3599.totient)) cKey))
        ((11 : ℝ≥0∞) / 300 + 16 / 2 ^ 6 + 1 / 10)) ∧
    ecdsaWordRecoverNoncePoint schnorrGroups schnorr23
        (schnorrGroups.smul (schnorr23, 4, schnorrGroups.encode schnorr23
          (schnorrGroups.generator schnorr23))) 2 7 3 =
      schnorrGroups.smul (schnorr23, 10, schnorrGroups.encode schnorr23
        (schnorrGroups.generator schnorr23)) ∧
    IsPPTOn encLindellParty1SimInput encLindellParty1WordView
      (fun ⟨n, pk, sk, cK, pkW, sig⟩ =>
        lindellWordSemiHonestParty1Sim schnorrGroups testWordSchedule n pk sk cK pkW sig) ∧
    ComputableInPolyTime (fun n : ℕ =>
      ecdsaWordSign (schnorrGroups.order (testWordSchedule.groupDesc n)) 4 10 7 2)
      encUnary (encOption (encProd encNat encNat)) := by
  have hguard : 300 * 11 + 11 ^ 2 ≤ balMod3599.modulus := by decide
  have hsize : 6 ≤ balMod3599.p.size ∧ 6 ≤ balMod3599.q.size := by decide
  let x₁ : (ZMod 11)ˣ := Units.mk0 3 (by decide)
  let k₁ : (ZMod 11)ˣ := Units.mk0 4 (by decide)
  let x₂ : (ZMod 11)ˣ := Units.mk0 5 (by decide)
  let k₂ : (ZMod 11)ˣ := Units.mk0 8 (by decide)
  have hx₁ : (x₁ : ZMod 11).val = 3 := rfl
  have hk₁ : (k₁ : ZMod 11).val = 4 := rfl
  have hx₂ : (x₂ : ZMod 11).val = 5 := rfl
  have hk₂ : (k₂ : ZMod 11).val = 8 := rfl
  have hr : (7 : ZMod 11).val = 7 := rfl
  have hm : (2 : ZMod 11).val = 2 := rfl
  have hrne : (7 : ZMod 11) ≠ 0 := by decide
  refine ⟨PMF.support_nonempty _, fun cKey hcKey => ⟨?_, ?_, ?_⟩, by decide,
    isPPTOn_lindellWordSemiHonestParty1Sim schnorrGroups testWordSchedule,
    computableInPolyTime_ecdsaWordSign testWordSchedule.computableInPolyTime_groupDesc
      (.const 4) (.const 10) (.const 7) (.const 2)⟩
  · intro c₃Opt hc₃
    rw [← hx₁] at hcKey
    rw [← hx₂, ← hk₂, ← hr, ← hm] at hc₃
    have hfin := lindellWordParty1Finish_mem_support_lindellWordParty2Msg balMod3599 6 300 hguard
      x₁ k₁ x₂ k₂ (7 : ZMod 11) (2 : ZMod 11) hcKey hc₃
    rw [hk₁] at hfin
    refine ⟨hfin.1.trans (decide_eq_true hrne), hfin.2.trans ?_⟩
    have hecdsa := ecdsaWordSign_eq (x₁ * x₂) (k₁ * k₂) (7 : ZMod 11) (2 : ZMod 11)
    have hmulx : ((x₁ * x₂ : (ZMod 11)ˣ) : ZMod 11).val = 3 * 5 % 11 := rfl
    have hmulk : ((k₁ * k₂ : (ZMod 11)ˣ) : ZMod 11).val = 4 * 8 % 11 := rfl
    rw [hmulx, hmulk, hr, hm] at hecdsa
    rw [hecdsa]
    split_ifs <;> rfl
  · rw [← hx₁] at hcKey
    have hc0 := closeTo_lindellWordParty2Msg_simC3 balMod3599 6 0 hsize x₁ k₁ x₂ k₂ (7 : ZMod 11)
      (2 : ZMod 11) hrne hcKey
    dsimp only at hc0
    simpa only [hx₂, hk₂, hr, hm, hk₁, Nat.cast_zero, Nat.cast_ofNat] using hc0
  · have h3 : testWordSchedule.corruptKeyShare 6 %
        schnorrGroups.order (testWordSchedule.groupDesc 6) = 3 := rfl
    have hord : schnorrGroups.order (testWordSchedule.groupDesc 6) = 11 := rfl
    have hB : testWordSchedule.blindingBound 6 = 300 := rfl
    rw [← h3] at hcKey
    have hsim := closeTo_lindellWordParty1RealView_simView schnorrGroups testWordSchedule 6
      balMod3599 hsize hguard hcKey
    rw [testWordSchedule_rxZeroCard, hord, hB] at hsim
    simpa only [zero_add, Nat.cast_one, Nat.reduceSub, Nat.cast_ofNat] using hsim

/-- **Negative boundary (zero nonces/shares/r and degenerate `s = 0` rejected universally)**:
`lindellWordMtilde`, `lindellWordVtilde`, `lindellWordParty2Msg`, `lindellWordParty1Finish`, and
`ecdsaWordSign` universally reject zero nonces/shares/`r`, `B_ρ = 0`, and `s = 0` outcomes. -/
theorem boundary_word_zero_nonces_and_zero_sig_rejected
    (n q B_ρ x x₂ k k₂ r m' : ℕ) (pk sk cKey c₃ : List Bool) :
    lindellWordMtilde q 0 m' = none ∧
    lindellWordVtilde q 0 x₂ r = none ∧
    lindellWordVtilde q k₂ 0 r = none ∧
    lindellWordVtilde q k₂ x₂ 0 = none ∧
    ProbComp.eval (lindellWordParty2Msg n pk q B_ρ cKey x₂ 0 r m') = PMF.pure none ∧
    ProbComp.eval (lindellWordParty2Msg n pk q B_ρ cKey 0 k₂ r m') = PMF.pure none ∧
    ProbComp.eval (lindellWordParty2Msg n pk q B_ρ cKey x₂ k₂ 0 m') = PMF.pure none ∧
    ProbComp.eval (lindellWordParty2Msg n pk q 0 cKey x₂ k₂ r m') = PMF.pure none ∧
    lindellWordParty1Finish sk q 0 c₃ = none ∧
    ecdsaWordSign q x 0 r m' = none ∧
    ecdsaWordSign q 0 k r m' = none ∧
    ecdsaWordSign q x k 0 m' = none ∧
    ecdsaWordSign 5 2 3 4 2 = none := by
  refine ⟨by simp [lindellWordMtilde], by simp [lindellWordVtilde],
    by simp [lindellWordVtilde], by simp [lindellWordVtilde],
    by simp [lindellWordParty2Msg, lindellWordMtilde], ?_, ?_, ?_,
    by simp [lindellWordParty1Finish],
    by simp [ecdsaWordSign], by simp [ecdsaWordSign], by simp [ecdsaWordSign], by decide⟩
  · unfold lindellWordParty2Msg lindellWordVtilde
    cases lindellWordMtilde q k₂ r <;> simp
  · unfold lindellWordParty2Msg lindellWordVtilde
    cases lindellWordMtilde q k₂ m' <;> simp
  · unfold lindellWordParty2Msg
    cases lindellWordMtilde q k₂ m' <;> cases lindellWordVtilde q k₂ x₂ r <;> simp

/-- **Negative boundary (degenerate `pk`/`sk`, zero/trivial ciphertexts, and trailing-`false`
framing rejected universally)**: `lindellWordScaleAddC3`, `lindellWordParty2Msg`, and
`lindellWordParty1Finish` reject `pk = []`, `pk = encNat 1`, `cKey = encNat 0`, `vTilde = 0`,
`c₃ ∈ {encNat 0, encNat 1}`, and non-canonical trailing `false` bits. -/
theorem boundary_word_paillier_framing_and_trivial_ct_rejected
    (n q B_ρ x₂ k₂ r m' k₁ vTilde : ℕ) (pk sk cKey ctShift : List Bool) :
    lindellWordScaleAddC3 [] cKey ctShift vTilde = none ∧
    lindellWordScaleAddC3 (encNat 1) cKey ctShift vTilde = none ∧
    lindellWordScaleAddC3 pk (encNat 0) ctShift vTilde = none ∧
    lindellWordScaleAddC3 pk cKey ctShift 0 = none ∧
    lindellWordParty1Finish sk q k₁ (encNat 0) = none ∧
    lindellWordParty1Finish sk q k₁ (encNat 1) = none ∧
    ProbComp.eval (lindellWordParty2Msg n (pk ++ [false]) q B_ρ cKey x₂ k₂ r m') =
      PMF.pure none ∧
    ProbComp.eval (lindellWordParty2Msg n pk q B_ρ (cKey ++ [false]) x₂ k₂ r m') =
      PMF.pure none := by
  have htrail : ∀ w : List Bool, (encNat (ofBits (w ++ [false])) == w ++ [false]) = false :=
    fun w => beq_eq_false_iff_ne.mpr fun h => by
      have hof : ofBits (w ++ [false]) = ofBits w := by
        rw [ofBits, List.foldr_append]
        rfl
      have hlen := congrArg List.length h
      have hle := length_encNat_ofBits_le w
      rw [hof, List.length_append, List.length_singleton] at hlen
      omega
  have hv1 : ∀ ct, Paillier.validCiphertext 1 ct = false := fun ct => by
    rw [Bool.eq_false_iff, ne_eq, Paillier.validCiphertext_eq_true_iff]
    omega
  refine ⟨by simp [lindellWordScaleAddC3, Paillier.validCiphertext, show ofBits [] = 0 from rfl],
    ?_, ?_, by simp [lindellWordScaleAddC3], ?_, ?_, ?_, ?_⟩
  · dsimp only [lindellWordScaleAddC3]
    rw [ofBits_encNat, hv1]
    rfl
  · have hv0 : Paillier.validCiphertext (ofBits pk) (encNat 0) = false := rfl
    dsimp only [lindellWordScaleAddC3]
    rw [hv0]
    simp
  · have hdec0 : Paillier.decrypt sk (encNat 0) = none := by
      rw [Paillier.decrypt_eq_none_iff, ofBits_encNat, Nat.coprime_zero_left]
      omega
    rw [lindellWordParty1Finish, hdec0]
    split_ifs <;> rfl
  · unfold lindellWordParty1Finish
    split_ifs with hk
    · dsimp only [Paillier.decrypt, Paillier.decryptNat]
      rw [ofBits_encNat]
      split_ifs with h1 h2
      · have hN2 : ofBits (undelimit sk) ^ 2 ≠ 0 := by
          have := h2.1
          positivity
        have h1lt : 1 < ofBits (undelimit sk) ^ 2 := one_lt_pow₀ h2.1 two_ne_zero
        simp [powMod_of_ne_zero hN2, Nat.mod_eq_of_lt h1lt, show ofBits [] = 0 from rfl]
      · rfl
      · rfl
    · rfl
  · unfold lindellWordParty2Msg
    cases lindellWordMtilde q k₂ m' <;> cases lindellWordVtilde q k₂ x₂ r <;>
      simp only [htrail, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure]
  · unfold lindellWordParty2Msg
    cases lindellWordMtilde q k₂ m' <;> cases lindellWordVtilde q k₂ x₂ r <;>
      simp only [Paillier.validCiphertext, htrail, Bool.false_and, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure]

/-- **Negative boundary (concrete canonical vs trailing-`false` separation)**: on `N = 143, q = 5`,
appending trailing `false` bits to `pk` or `cKey` changes `lindellWordParty2Msg` from a valid
ciphertext distribution (supported on `some _`) to deterministic `PMF.pure none`. -/
theorem boundary_word_trailing_false_separation_q5_N143 :
    let pk := encNat 143
    let cKey := encNat (Paillier.ciphertext 143 2 1)
    ProbComp.eval (lindellWordParty2Msg 4 (pk ++ [false]) 5 20 cKey 3 4 4 1) ≠
      ProbComp.eval (lindellWordParty2Msg 4 pk 5 20 cKey 3 4 4 1) ∧
    ProbComp.eval (lindellWordParty2Msg 4 pk 5 20 (cKey ++ [false]) 3 4 4 1) ≠
      ProbComp.eval (lindellWordParty2Msg 4 pk 5 20 cKey 3 4 4 1) := by
  intro pk cKey
  have hvalid : ProbComp.eval (lindellWordParty2Msg 4 pk 5 20 cKey 3 4 4 1) ≠ PMF.pure none := by
    intro heq
    have hm : lindellWordMtilde 5 4 1 = some 4 := by decide
    have hv : lindellWordVtilde 5 4 3 4 = some 3 := by decide
    have hok : ((encNat (ofBits pk) == pk) && Paillier.validCiphertext (ofBits pk) cKey &&
        decide (0 < 20)) = true := by decide
    have hmem : none ∈ (ProbComp.eval (lindellWordParty2Msg 4 pk 5 20 cKey 3 4 4 1)).support := by
      rw [heq]
      simp
    dsimp only [lindellWordParty2Msg] at hmem
    rw [hm, hv, hok] at hmem
    simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hmem
    obtain ⟨ρ, _, ctShift, hct, hnone⟩ := hmem
    obtain ⟨r₃, hr₃, rfl⟩ := Paillier.exists_of_mem_support_encrypt
      (by simpa only [pk] using hct)
    have hct_valid : Paillier.validCiphertext 143 (encNat (Paillier.ciphertext 143 (ρ * 5 + 4) r₃))
        = true :=
      Paillier.validCiphertext_encNat (by decide) (Paillier.ciphertext_lt (by decide) _ _)
        (Paillier.coprime_ciphertext hr₃)
    have hpk1 : (encNat (ofBits pk) == pk) = true := by decide
    have hcK1 : Paillier.validCiphertext (ofBits pk) cKey = true := by decide
    have hct1 : Paillier.validCiphertext (ofBits pk)
        (encNat (Paillier.ciphertext 143 (ρ * 5 + 4) r₃)) = true := by
      simpa only [show ofBits pk = 143 from by decide] using hct_valid
    dsimp only [lindellWordScaleAddC3] at hnone
    rw [hpk1, hcK1, hct1] at hnone
    simp at hnone
  have hrej := boundary_word_paillier_framing_and_trivial_ct_rejected 4 5 20 3 4 4 1 3 1 pk []
    cKey []
  exact ⟨hrej.2.2.2.2.2.2.1.symm ▸ hvalid.symm, hrej.2.2.2.2.2.2.2.symm ▸ hvalid.symm⟩

/-- Asymptotic `LindellWordSchedule` over `schnorrGroups` built from any polynomial-time sequence
of Schnorr group descriptions `desc`, with `blindingBound n = q_n * 2 ^ n` and constant nonzero
`rxWord _ _ = 1`. -/
private def asympWordSchedule (desc : ℕ → schnorrGroups.Desc)
    (hdesc : ComputableInPolyTime desc encUnary schnorrGroups.encDesc) :
    LindellWordSchedule schnorrGroups where
  groupDesc := desc
  rxWord _ _ := 1
  blindingBound n := schnorrGroups.order (desc n) * 2 ^ n
  msg _ := 2
  corruptKeyShare _ := 1
  corruptNonceShare _ := 1
  blindingBound_pos n := mul_pos (schnorrGroups.prime_order (desc n)).pos (by positivity)
  corruptKeyShare_ne_zero n := by
    let : Fact (schnorrGroups.order (desc n)).Prime := ⟨schnorrGroups.prime_order (desc n)⟩
    simpa only [Nat.cast_one] using (one_ne_zero : (1 : ZMod (schnorrGroups.order (desc n))) ≠ 0)
  corruptNonceShare_ne_zero n := by
    let : Fact (schnorrGroups.order (desc n)).Prime := ⟨schnorrGroups.prime_order (desc n)⟩
    simpa only [Nat.cast_one] using (one_ne_zero : (1 : ZMod (schnorrGroups.order (desc n))) ≠ 0)
  computableInPolyTime_groupDesc := hdesc
  computableInPolyTime_rxWord := .const 1
  computableInPolyTime_blindingBound :=
    (schnorrGroups.computableInPolyTime_order_comp hdesc).binary_mul'
      ComputableInPolyTime.binary_two_pow
  computableInPolyTime_msg := .const 2
  computableInPolyTime_corruptKeyShare := .const 1
  computableInPolyTime_corruptNonceShare := .const 1

/-- Positive asymptotic witness: for any polynomial-time Schnorr-group schedule `desc` with
`2 ^ n ≤ order (desc n)` and any balanced-modulus generator `gen` satisfying the sizing and
no-wraparound guard for `B_ρ n = q_n * 2 ^ n`, `lindellWordSemiHonestParty1Sim` is uniform strict
PPT and `lindell_party1_word_stat_indistinguishable` yields `StatisticallyIndistinguishable` real
and factored ideal-world ensembles. -/
theorem witness_lindell_word_asymptotic_stat_indistinguishable (desc : ℕ → schnorrGroups.Desc)
    (hdesc : ComputableInPolyTime desc encUnary schnorrGroups.encDesc)
    (hord_ge : ∀ n, 2 ^ n ≤ schnorrGroups.order (desc n))
    (gen : ℕ → ProbComp BalancedModulus.Desc)
    (hsize : ∀ n, ∀ d_p ∈ (ProbComp.eval (gen n)).support,
      n ≤ d_p.p.size ∧ n ≤ d_p.q.size)
    (hguard : ∀ n, ∀ d_p ∈ (ProbComp.eval (gen n)).support,
      schnorrGroups.order (desc n) * 2 ^ n * schnorrGroups.order (desc n) +
        (schnorrGroups.order (desc n)) ^ 2 ≤ d_p.modulus) :
    let cfg := asympWordSchedule desc hdesc
    IsPPTOn encLindellParty1SimInput encLindellParty1WordView
      (fun ⟨n, pk, sk, cK, pkW, sig⟩ =>
        lindellWordSemiHonestParty1Sim schnorrGroups cfg n pk sk cK pkW sig) ∧
    StatisticallyIndistinguishable
      (lindellWordParty1RealEnsemble schnorrGroups gen cfg)
      (lindellWordParty1SimEnsemble schnorrGroups gen cfg) := by
  intro cfg
  have hstat : Negligible fun n => (schnorrGroups.order (cfg.groupDesc n) : ℝ≥0) /
      cfg.blindingBound n := by
    refine negligible_of_le (by negligible : Negligible fun n => (1 : ℝ≥0) / 2 ^ n) fun n => ?_
    have hq0 : (schnorrGroups.order (desc n) : ℝ≥0) ≠ 0 :=
      Nat.cast_ne_zero.mpr (schnorrGroups.prime_order (desc n)).ne_zero
    simp only [cfg, asympWordSchedule, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [div_mul_eq_div_div, div_self hq0]
  have hord : Negligible fun n => 1 / (schnorrGroups.order (cfg.groupDesc n) : ℝ≥0) :=
    negligible_of_le (by negligible : Negligible fun n => (1 : ℝ≥0) / 2 ^ n) fun n =>
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast hord_ge n)
  have hrx : Negligible fun n => (cfg.rxZeroCard n : ℝ≥0) /
      schnorrGroups.order (cfg.groupDesc n) := by
    have hzero : ∀ n, cfg.rxZeroCard n = 0 := fun n => by
      rw [LindellWordSchedule.rxZeroCard, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k _ h
      change ((1 : ℕ) : ZMod (schnorrGroups.order (desc n))) = 0 at h
      have hval := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (schnorrGroups.prime_order (desc n)).one_lt, ZMod.val_zero] at hval
      exact Nat.one_ne_zero hval
    simpa only [hzero, Nat.cast_zero, zero_div] using negligible_zero
  exact ⟨isPPTOn_lindellWordSemiHonestParty1Sim schnorrGroups cfg,
    lindell_party1_word_stat_indistinguishable schnorrGroups gen cfg hsize hguard hstat hord hrx⟩

/-- Small-order (`q = 11`) schedule with `rxWord _ _ = 1`, `msg _ = 10`, and `B_ρ n = 11 * 2 ^ n`:
satisfies `Negligible (q / B_ρ)` and `rxZeroCard = 0`, yet `s = 0` aborts whenever `x = 1`. -/
private def smallQSchedule : LindellWordSchedule schnorrGroups where
  groupDesc _ := schnorr23
  rxWord _ _ := 1
  blindingBound n := 11 * 2 ^ n
  msg _ := 10
  corruptKeyShare _ := 1
  corruptNonceShare _ := 1
  blindingBound_pos n := mul_pos (by decide) (by positivity)
  corruptKeyShare_ne_zero _ := by decide
  corruptNonceShare_ne_zero _ := by decide
  computableInPolyTime_groupDesc := by realize_ppt
  computableInPolyTime_rxWord := .const 1
  computableInPolyTime_blindingBound :=
    ComputableInPolyTime.binary_mul' (.const 11) ComputableInPolyTime.binary_two_pow
  computableInPolyTime_msg := .const 10
  computableInPolyTime_corruptKeyShare := .const 1
  computableInPolyTime_corruptNonceShare := .const 1

/-- An event containing the entire support of a `PMF` has measure `1`. -/
private theorem toOuterMeasure_eq_one_of_support {α : Type*} (μ : PMF α) (E : Set α)
    (h : ∀ a ∈ μ.support, a ∈ E) : μ.toOuterMeasure E = 1 := by
  rw [PMF.toOuterMeasure_apply, ← μ.tsum_coe]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ μ.support
  · exact Set.indicator_of_mem (h a ha) _
  · rw [PMF.mem_support_iff, not_not] at ha
    simp [ha]

/-- In `smallQSchedule`, no word in the support of `lindellWordParty1SimEnsemble` has
`sigR = 1 ∧ sigS = none`. -/
private theorem smallQ_simEnsemble_toOuterMeasure_eq_zero
    (gen : ℕ → ProbComp BalancedModulus.Desc) (n : ℕ) :
    (lindellWordParty1SimEnsemble schnorrGroups gen smallQSchedule n).toOuterMeasure
      {w | ∃ v : LindellParty1WordView,
        w = encLindellParty1WordView v ∧ v.sigR = 1 ∧ v.sigS = none} = 0 := by
  rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
  intro w hw hE
  rcases hE with ⟨v, rfl, hr1, hsNone⟩
  simp only [lindellWordParty1SimEnsemble, lindellWordParty1SimView,
    lindellWordSemiHonestParty1Sim, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hw
  obtain ⟨_, _, _, _, v', hv', henc⟩ := hw
  have hv : v = v' := encLindellParty1WordView.injective henc
  subst hv
  obtain ⟨⟨_, sig⟩, _, hv'⟩ := hv'
  cases sig with
  | none =>
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hv'
    subst hv'
    simp at hr1
  | some rs =>
    dsimp only at hv'
    split_ifs at hv'
    · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at hv'
      obtain ⟨_, _, rfl⟩ := hv'
      simp at hsNone
    · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hv'
      subst hv'
      simp at hr1

/-- In `smallQSchedule`, `sampleNonzeroExp n schnorr23` outputs `1` with probability at least
`1 / 10 - 1 / 2 ^ n`. -/
private theorem smallQ_sampleNonzeroExp_one_ge (n : ℕ) :
    (1 / 10 : ℝ≥0∞) ≤
      ProbComp.eval (schnorrGroups.sampleNonzeroExp n schnorr23) 1 + (1 / 2 ^ n : ℝ≥0) := by
  have hunit := (schnorrGroups.closeTo_sampleNonzeroExp_units n schnorr23).symm {(1 : ZMod 11)}
  change ((PMF.uniformOfFintype (ZMod 11)ˣ).map Units.val).toOuterMeasure {(1 : ZMod 11)} ≤
    ((ProbComp.eval (schnorrGroups.sampleNonzeroExp n schnorr23)).map
      (Nat.cast : ℕ → ZMod 11)).toOuterMeasure {(1 : ZMod 11)} + (1 / 2 ^ n : ℝ≥0) at hunit
  have hcard : Fintype.card (ZMod 11)ˣ = 10 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime (by decide)]
  have hL : ((PMF.uniformOfFintype (ZMod 11)ˣ).map Units.val).toOuterMeasure {(1 : ZMod 11)} =
      (1 / 10 : ℝ≥0∞) := by
    rw [PMF.toOuterMeasure_apply_singleton, PMF.map_apply, tsum_eq_single (1 : (ZMod 11)ˣ)]
    · simp [PMF.uniformOfFintype_apply, hcard, one_div]
    · intro u hu
      split_ifs with h
      · exact absurd (Units.ext (h.symm.trans Units.val_one.symm)) hu
      · rfl
  have hR : ((ProbComp.eval (schnorrGroups.sampleNonzeroExp n schnorr23)).map
      (Nat.cast : ℕ → ZMod 11)).toOuterMeasure {(1 : ZMod 11)} =
      ProbComp.eval (schnorrGroups.sampleNonzeroExp n schnorr23) 1 := by
    rw [PMF.toOuterMeasure_apply_singleton, PMF.map_apply, tsum_eq_single 1]
    · simp
    · intro a ha
      split_ifs with hcast
      · by_cases hmem : a ∈ (ProbComp.eval (schnorrGroups.sampleNonzeroExp n schnorr23)).support
        · have hlt : a < 11 := (schnorrGroups.mem_support_sampleNonzeroExp n schnorr23 hmem).2
          have hval := congrArg ZMod.val hcast
          rw [ZMod.val_one, ZMod.val_natCast_of_lt hlt] at hval
          exact absurd hval.symm ha
        · rw [PMF.mem_support_iff, not_not] at hmem
          exact hmem
      · rfl
  rwa [hL, hR] at hunit

/-- In `smallQSchedule`, for any balanced modulus satisfying the no-wraparound guard and any
supported `cKey`, the real view hits `sigR = 1 ∧ sigS = none` whenever `x₂ = 1`. -/
private theorem smallQ_realView_toOuterMeasure_ge (n : ℕ) (d_p : BalancedModulus.Desc)
    (hguard : 11 * 2 ^ n * 11 + 11 ^ 2 ≤ d_p.modulus) {cKey : List Bool}
    (hcKey : cKey ∈ (ProbComp.eval (Paillier.encrypt n (encNat d_p.modulus) 1)).support) :
    ProbComp.eval (schnorrGroups.sampleNonzeroExp n schnorr23) 1 ≤
      ((ProbComp.eval (lindellWordParty1RealView schnorrGroups smallQSchedule n
        (encNat d_p.modulus) (encProd encNat encNat (d_p.modulus, d_p.totient)) cKey)).bind
        fun v => PMF.pure (encLindellParty1WordView v)).toOuterMeasure
        {w | ∃ v : LindellParty1WordView,
          w = encLindellParty1WordView v ∧ v.sigR = 1 ∧ v.sigS = none} := by
  let E : Set (List Bool) := {w | ∃ v : LindellParty1WordView,
    w = encLindellParty1WordView v ∧ v.sigR = 1 ∧ v.sigS = none}
  have hinner : ∀ k₂ ∈ (ProbComp.eval (schnorrGroups.sampleNonzeroExp n schnorr23)).support,
      ((ProbComp.eval (lindellWordParty2Msg n (encNat d_p.modulus) 11 (11 * 2 ^ n) cKey 1 k₂ 1
        10)).bind fun c₃ => PMF.pure (encLindellParty1WordView
          ⟨encNat d_p.modulus, encProd encNat encNat (d_p.modulus, d_p.totient), cKey,
            schnorrGroups.smul (schnorr23, 1, schnorrGroups.encode schnorr23
              (schnorrGroups.generator schnorr23)),
            schnorrGroups.smul (schnorr23, 1, schnorrGroups.encode schnorr23
              (schnorrGroups.generator schnorr23)),
            schnorrGroups.smul (schnorr23, k₂ % 11, schnorrGroups.encode schnorr23
              (schnorrGroups.generator schnorr23)),
            schnorrGroups.smul (schnorr23, k₂, schnorrGroups.encode schnorr23
              (schnorrGroups.generator schnorr23)),
            1, c₃.bind (lindellWordParty1Finish
              (encProd encNat encNat (d_p.modulus, d_p.totient)) 11 1), c₃⟩)).toOuterMeasure E =
        1 := fun k₂ hk₂ => by
    refine toOuterMeasure_eq_one_of_support _ E fun w hw => ?_
    simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hw
    obtain ⟨c₃Opt, hc₃, rfl⟩ := hw
    have hk₂_ne : (k₂ : ZMod 11) ≠ 0 :=
      schnorrGroups.natCast_ne_zero_of_mem_sampleNonzeroExp n schnorr23 hk₂
    have hk₂_val : (Units.mk0 (k₂ : ZMod 11) hk₂_ne : ZMod 11).val = k₂ := by
      have hlt : k₂ < 11 := (schnorrGroups.mem_support_sampleNonzeroExp n schnorr23 hk₂).2
      rw [Units.val_mk0, ZMod.val_natCast_of_lt hlt]
    have hfin := (lindellWordParty1Finish_mem_support_lindellWordParty2Msg (q := 11) d_p n
      (11 * 2 ^ n) hguard (1 : (ZMod 11)ˣ) (1 : (ZMod 11)ˣ) (1 : (ZMod 11)ˣ)
      (Units.mk0 (k₂ : ZMod 11) hk₂_ne) (1 : ZMod 11) (10 : ZMod 11) hcKey
      (by simpa only [hk₂_val, Units.val_one, ZMod.val_one,
        show (10 : ZMod 11).val = 10 by decide] using hc₃)).2
    have hs0 : ((1 * Units.mk0 (k₂ : ZMod 11) hk₂_ne : (ZMod 11)ˣ) : ZMod 11)⁻¹ *
        ((10 : ZMod 11) + (1 : ZMod 11) * ((1 * 1 : (ZMod 11)ˣ) : ZMod 11)) = 0 := by
      simp only [mul_one, Units.val_one, show (10 : ZMod 11) + 1 = 0 by decide, mul_zero]
    rw [hs0] at hfin
    simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte] at hfin
    exact ⟨_, rfl, rfl, hfin⟩
  simp only [lindellWordParty1RealView, smallQSchedule, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]
  rw [PMF.toOuterMeasure_bind_apply]
  refine le_trans ?_ (le_tsum (f := fun x₂ => ProbComp.eval
    (schnorrGroups.sampleNonzeroExp n schnorr23) x₂ * _) (1 : ℕ))
  rw [PMF.toOuterMeasure_bind_apply]
  calc ProbComp.eval (schnorrGroups.sampleNonzeroExp n schnorr23) 1
      = ProbComp.eval (schnorrGroups.sampleNonzeroExp n schnorr23) 1 *
          ∑' k₂, ProbComp.eval (schnorrGroups.sampleNonzeroExp n schnorr23) k₂ := by
        rw [(ProbComp.eval (schnorrGroups.sampleNonzeroExp n schnorr23)).tsum_coe, mul_one]
    _ ≤ _ := mul_le_mul_right (tsum_le_tsum fun k₂ => by
        by_cases hk₂ : k₂ ∈ (ProbComp.eval (schnorrGroups.sampleNonzeroExp n schnorr23)).support
        · simp only [show schnorrGroups.order schnorr23 = 11 from rfl,
            show 1 % 11 = 1 from rfl, show 10 % 11 = 10 from rfl, one_mul]
          rw [hinner k₂ hk₂, mul_one]
        · rw [PMF.mem_support_iff, not_not] at hk₂
          simp [hk₂]) _

/-- **Negative boundary (small-`q` `s = 0` abort divergence)**: at constant `q = 11`
(`smallQSchedule`), both `q / B_ρ = 1 / 2 ^ n` is negligible and `rxZeroCard n = 0`, yet for any
modulus generator `gen` satisfying the no-wraparound guard, the event `sigR = 1 ∧ sigS = none`
occurs with probability `≥ 1 / 10 - 1 / 2 ^ n` in the real world (whenever `x₂ = 1`, where
`10 + 1 ≡ 0 [MOD 11]`) and probability `0` in the factored ideal world, so
`StatisticallyIndistinguishable` fails. This witnesses necessity of `Negligible (1 / q)`. -/
theorem boundary_word_small_q_not_stat_indistinguishable
    (gen : ℕ → ProbComp BalancedModulus.Desc)
    (hguard : ∀ n, ∀ d_p ∈ (ProbComp.eval (gen n)).support,
      smallQSchedule.blindingBound n * schnorrGroups.order (smallQSchedule.groupDesc n) +
        (schnorrGroups.order (smallQSchedule.groupDesc n)) ^ 2 ≤ d_p.modulus) :
    Negligible (fun n => (schnorrGroups.order (smallQSchedule.groupDesc n) : ℝ≥0) /
      smallQSchedule.blindingBound n) ∧
    (∀ n, smallQSchedule.rxZeroCard n = 0) ∧
    ¬ StatisticallyIndistinguishable
      (lindellWordParty1RealEnsemble schnorrGroups gen smallQSchedule)
      (lindellWordParty1SimEnsemble schnorrGroups gen smallQSchedule) := by
  refine ⟨?_, ?_, ?_⟩
  · refine negligible_of_le (by negligible : Negligible fun n => (1 : ℝ≥0) / 2 ^ n) fun n => ?_
    simp only [smallQSchedule, schnorrGroups, schnorr23, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [div_mul_eq_div_div, div_self (by norm_num : (11 : ℝ≥0) ≠ 0)]
  · intro n
    rw [LindellWordSchedule.rxZeroCard, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _
    change (1 : ZMod 11) ≠ 0
    decide
  · rintro ⟨ε, hε, hclose⟩
    let E : Set (List Bool) := {w | ∃ v : LindellParty1WordView,
      w = encLindellParty1WordView v ∧ v.sigR = 1 ∧ v.sigS = none}
    have hle : ∀ n, (1 / 10 : ℝ≥0) ≤ ε n + 1 / 2 ^ n := fun n => by
      have hreal : ProbComp.eval (schnorrGroups.sampleNonzeroExp n schnorr23) 1 ≤
          (lindellWordParty1RealEnsemble schnorrGroups gen smallQSchedule n).toOuterMeasure E := by
        simp only [lindellWordParty1RealEnsemble, Paillier.keyGen, ProbComp.eval_bind,
          ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
        rw [PMF.toOuterMeasure_bind_apply]
        calc ProbComp.eval (schnorrGroups.sampleNonzeroExp n schnorr23) 1
            = ∑' d_p, ProbComp.eval (gen n) d_p *
                ProbComp.eval (schnorrGroups.sampleNonzeroExp n schnorr23) 1 := by
              rw [ENNReal.tsum_mul_right, (ProbComp.eval (gen n)).tsum_coe, one_mul]
          _ ≤ _ := tsum_le_tsum fun d_p => by
              by_cases hd : d_p ∈ (ProbComp.eval (gen n)).support
              · refine mul_le_mul_right ?_ _
                rw [PMF.toOuterMeasure_bind_apply]
                change ProbComp.eval (schnorrGroups.sampleNonzeroExp n schnorr23) 1 ≤
                  ∑' cKey, ProbComp.eval (Paillier.encrypt n (encNat d_p.modulus) 1) cKey * _
                calc ProbComp.eval (schnorrGroups.sampleNonzeroExp n schnorr23) 1
                    = ∑' cKey, ProbComp.eval (Paillier.encrypt n (encNat d_p.modulus) 1) cKey *
                        ProbComp.eval (schnorrGroups.sampleNonzeroExp n schnorr23) 1 := by
                      rw [ENNReal.tsum_mul_right,
                        (ProbComp.eval (Paillier.encrypt n (encNat d_p.modulus) 1)).tsum_coe,
                        one_mul]
                  _ ≤ _ := tsum_le_tsum fun cKey => by
                      by_cases hc : cKey ∈ (ProbComp.eval
                          (Paillier.encrypt n (encNat d_p.modulus) 1)).support
                      · exact mul_le_mul_right
                          (smallQ_realView_toOuterMeasure_ge n d_p (hguard n d_p hd) hc) _
                      · rw [PMF.mem_support_iff, not_not] at hc
                        rw [hc, zero_mul, zero_mul]
              · rw [PMF.mem_support_iff, not_not] at hd
                simp [hd]
      have h1 := (smallQ_sampleNonzeroExp_one_ge n).trans
        (add_le_add (hreal.trans (hclose n E)) le_rfl)
      rw [smallQ_simEnsemble_toOuterMeasure_eq_zero gen n, zero_add] at h1
      rw [← ENNReal.coe_le_coe, ENNReal.coe_add]
      simpa only [ENNReal.coe_div (by norm_num : (10 : ℝ≥0) ≠ 0), ENNReal.coe_one,
        ENNReal.coe_ofNat] using h1
    have hneg : Negligible fun n => ε n + (1 : ℝ≥0) / 2 ^ n := hε.add (by negligible)
    exact not_negligible_const (by norm_num : (1 / 10 : ℝ≥0) ≠ 0) (negligible_of_le hneg hle)

/-- When `cfg.rx` vanishes identically at parameter `n`, `ecdsaWordIdeal` always emits `sig = none`
independently of `k`. -/
private theorem eval_ecdsaWordIdeal_zero_rx (F : PrimeOrderGroupFamily)
    (cfg : LindellWordSchedule F) (n : ℕ) (hrx0 : ∀ P, cfg.rx (cfg.groupDesc n) P = 0) :
    ProbComp.eval (ecdsaWordIdeal F cfg n) =
      (ProbComp.eval (F.sampleNonzeroExp n (cfg.groupDesc n))).map fun x =>
        (F.smul (cfg.groupDesc n, x, F.encode (cfg.groupDesc n) (F.generator (cfg.groupDesc n))),
          none) := by
  have hrx : ∀ k : ℕ, cfg.rxWord (cfg.groupDesc n)
      (F.smul (cfg.groupDesc n, k, F.encode (cfg.groupDesc n) (F.generator (cfg.groupDesc n)))) %
        F.order (cfg.groupDesc n) = 0 := fun k => by
    rw [F.smul_encode]
    simpa only [LindellWordSchedule.rx, ZMod.val_natCast, ZMod.val_zero] using
      congrArg ZMod.val (hrx0 ((k : ZMod (F.order (cfg.groupDesc n))) •
        F.generator (cfg.groupDesc n)))
  simp only [ecdsaWordIdeal, ProbComp.eval_bind, ProbComp.eval_pure, hrx, ecdsaWordSign,
    lt_self_iff_false, and_false, false_and, ↓reduceIte, PMF.bind_const, ← PMF.bind_pure_comp,
    Function.comp_def]

/-- **Negative boundary (zero-`r` fiber necessity)**: for any `PrimeOrderGroupFamily` and schedule
whose `rx` projection vanishes identically (`rxZeroCard n = q - 1`), `realView` always emits a
nonzero nonce point while `lindellWordParty1SimView` always emits `F.encode d 0`, so the ensembles
are at statistical distance `1` and cannot be `StatisticallyIndistinguishable`. -/
theorem boundary_word_zero_rx_not_stat_indistinguishable (F : PrimeOrderGroupFamily)
    (gen : ℕ → ProbComp BalancedModulus.Desc) (cfg : LindellWordSchedule F)
    (hrx0 : ∀ n P, cfg.rx (cfg.groupDesc n) P = 0) :
    ¬ StatisticallyIndistinguishable
      (lindellWordParty1RealEnsemble F gen cfg)
      (lindellWordParty1SimEnsemble F gen cfg) := by
  rintro ⟨ε, hε, hclose⟩
  have hle : ∀ n, (1 : ℝ≥0) ≤ ε n := fun n => by
    let d := cfg.groupDesc n
    let E : Set (List Bool) := {w | ∃ v : LindellParty1WordView,
      w = encLindellParty1WordView v ∧ v.noncePoint = F.encode d 0}
    have hsim1 : (lindellWordParty1SimEnsemble F gen cfg n).toOuterMeasure E = 1 :=
      toOuterMeasure_eq_one_of_support _ E fun w hw => by
        simp only [lindellWordParty1SimEnsemble, lindellWordParty1SimView, ProbComp.eval_bind,
          ProbComp.eval_pure, eval_ecdsaWordIdeal_zero_rx F cfg n (hrx0 n), PMF.bind_map,
          Function.comp_def, lindellWordSemiHonestParty1Sim, PMF.mem_support_bind_iff,
          PMF.mem_support_pure_iff] at hw
        obtain ⟨_, _, _, _, _, hv', rfl⟩ := hw
        obtain ⟨_, _, rfl⟩ := hv'
        exact ⟨_, rfl, by dsimp only; rw [F.smul_encode, Nat.cast_zero, zero_smul]⟩
    have hreal0 : (lindellWordParty1RealEnsemble F gen cfg n).toOuterMeasure E = 0 := by
      rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
      intro w hw hE
      rcases hE with ⟨v, rfl, hzero⟩
      simp only [lindellWordParty1RealEnsemble, lindellWordParty1RealView, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hw
      obtain ⟨_, _, _, _, v', hv', henc⟩ := hw
      have hv : v = v' := encLindellParty1WordView.injective henc
      subst hv
      obtain ⟨_, _, k₂, hk₂, _, _, rfl⟩ := hv'
      simp only [F.smul_encode, ZMod.natCast_mod, Nat.cast_mul] at hzero
      have hmul0 : ((cfg.corruptNonceShare n : ZMod (F.order d)) * (k₂ : ZMod (F.order d))) = 0 :=
        (smul_eq_zero.mp (F.encode_injective d hzero)).resolve_right (F.generator_ne_zero d)
      exact (mul_ne_zero (cfg.corruptNonceShare_ne_zero n)
        (F.natCast_ne_zero_of_mem_sampleNonzeroExp n d hk₂)) hmul0
    have h1 := (hclose n).symm E
    rw [hsim1, hreal0, zero_add] at h1
    exact_mod_cast h1
  exact not_negligible_const one_ne_zero (negligible_of_le hε hle)

/-- Broken key-leaking real ensemble: extends `lindellWordParty1RealView` with the cleartext joint
secret key `x₁ * x₂ % q` alongside the public key `v.pk`. -/
private noncomputable def leakyKeyRealEnsemble (F : PrimeOrderGroupFamily)
    (gen : ℕ → ProbComp BalancedModulus.Desc) (cfg : LindellWordSchedule F) (n : ℕ) :
    PMF (List Bool) :=
  ProbComp.eval do
    let (pk, sk) ← Paillier.keyGen gen n
    let d := cfg.groupDesc n
    let q := F.order d
    let cKey ← Paillier.encrypt n pk (cfg.corruptKeyShare n % q)
    let x₂ ← F.sampleNonzeroExp n d
    let k₂ ← F.sampleNonzeroExp n d
    let gWord := F.encode d (F.generator d)
    let x := cfg.corruptKeyShare n % q * x₂ % q
    let pkWord := F.smul (d, x, gWord)
    let nonceWord := F.smul (d, cfg.corruptNonceShare n % q * k₂ % q, gWord)
    let r := cfg.rxWord d nonceWord % q
    let c₃ ← lindellWordParty2Msg n pk q (cfg.blindingBound n) cKey x₂ k₂ r (cfg.msg n % q)
    let v : LindellParty1WordView :=
      ⟨pk, sk, cKey, pkWord, F.smul (d, x₂, gWord), nonceWord, F.smul (d, k₂, gWord), r,
        c₃.bind (lindellWordParty1Finish sk q (cfg.corruptNonceShare n % q)), c₃⟩
    return encProd encBits (encProd encLindellParty1WordView encNat) (pkWord, v, x)

/-- Factored ideal ensemble paired with any secret-free simulator `Sim` outputting an extended
view `(v, guess)` from only `(n, pk, sk, cKey, pkWord, sig)` produced by `ecdsaWordIdeal`. -/
private noncomputable def leakyKeyIdealEnsemble (F : PrimeOrderGroupFamily)
    (gen : ℕ → ProbComp BalancedModulus.Desc) (cfg : LindellWordSchedule F)
    (Sim : ℕ → List Bool → List Bool → List Bool → List Bool → Option (ℕ × ℕ) →
      ProbComp (LindellParty1WordView × ℕ)) (n : ℕ) : PMF (List Bool) :=
  ProbComp.eval do
    let (pk, sk) ← Paillier.keyGen gen n
    let cKey ← Paillier.encrypt n pk (cfg.corruptKeyShare n % F.order (cfg.groupDesc n))
    let (pkWord, sig) ← ecdsaWordIdeal F cfg n
    let out ← Sim n pk sk cKey pkWord sig
    return encProd encBits (encProd encLindellParty1WordView encNat) (pkWord, out)

/-- Discrete-logarithm adversary built from any secret-free simulator `Sim` for
`leakyKeyIdealEnsemble` when `sig = none`. -/
private noncomputable def leakySimToDLAdv (F : PrimeOrderGroupFamily)
    (gen : ℕ → ProbComp BalancedModulus.Desc) (cfg : LindellWordSchedule F)
    (Sim : ℕ → List Bool → List Bool → List Bool → List Bool → Option (ℕ × ℕ) →
      ProbComp (LindellParty1WordView × ℕ)) (n : ℕ) (input : F.Desc × List Bool) :
    ProbComp (List Bool) := do
  let (pk, sk) ← Paillier.keyGen gen n
  let cKey ← Paillier.encrypt n pk (cfg.corruptKeyShare n % F.order input.1)
  let out ← Sim n pk sk cKey input.2 none
  return encNat out.2

/-- Key-recovery event probability under `leakyKeyIdealEnsemble` (with `rx = 0`) equals the
winning probability of `leakySimToDLAdv` on `F.sampleNonzeroExp`. -/
private theorem leakyKeyIdealEnsemble_validKey_eq (F : PrimeOrderGroupFamily)
    (gen : ℕ → ProbComp BalancedModulus.Desc) (cfg : LindellWordSchedule F) (n : ℕ)
    (hrx0 : ∀ P, cfg.rx (cfg.groupDesc n) P = 0)
    (Sim : ℕ → List Bool → List Bool → List Bool → List Bool → Option (ℕ × ℕ) →
      ProbComp (LindellParty1WordView × ℕ)) :
    let d := cfg.groupDesc n
    let E : Set (List Bool) := {w | ∃ pkWord v x,
      w = encProd encBits (encProd encLindellParty1WordView encNat) (pkWord, v, x) ∧
      F.smul (d, x, F.encode d (F.generator d)) = pkWord}
    (leakyKeyIdealEnsemble F gen cfg Sim n).toOuterMeasure E =
      (((ProbComp.eval (F.sampleNonzeroExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).bind
        fun α => (ProbComp.eval (leakySimToDLAdv F gen cfg Sim n
          (d, F.encode d (α • F.generator d)))).map fun guess =>
          decide ((ofBits guess : ZMod (F.order d)) = α)) true := by
  intro d E
  have hmem : ∀ (α : ZMod (F.order d)) (out : LindellParty1WordView × ℕ),
      (encProd encBits (encProd encLindellParty1WordView encNat)
        (F.encode d (α • F.generator d), out) ∈ E) ↔
        (ofBits (encNat out.2) : ZMod (F.order d)) = α := fun α out => by
    constructor
    · rintro ⟨pkW, v, x, henc, hsmul⟩
      have hpair := (encProd encBits (encProd encLindellParty1WordView encNat)).injective henc
      obtain ⟨hpk, hout⟩ := Prod.mk.inj hpair
      have hx : out.2 = x := (Prod.mk.inj hout).2
      rw [ofBits_encNat, hx]
      rw [F.smul_encode] at hsmul
      exact F.smul_generator_injective d (F.encode_injective d (hsmul.trans hpk.symm))
    · intro heq
      rw [ofBits_encNat] at heq
      exact ⟨F.encode d (α • F.generator d), out.1, out.2, rfl, by rw [F.smul_encode, heq]⟩
  simp only [leakyKeyIdealEnsemble, leakySimToDLAdv, ProbComp.eval_bind, ProbComp.eval_pure,
    eval_ecdsaWordIdeal_zero_rx F cfg n hrx0, PMF.bind_map, Function.comp_def, F.smul_encode]
  have hswap :
      ((ProbComp.eval (Paillier.keyGen gen n)).bind fun a =>
        (ProbComp.eval (Paillier.encrypt n a.1 (cfg.corruptKeyShare n % F.order d))).bind
          fun cKey => (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun x =>
            (ProbComp.eval (Sim n a.1 a.2 cKey
              (F.encode d ((x : ZMod (F.order d)) • F.generator d)) none)).bind fun out =>
              PMF.pure (encProd encBits (encProd encLindellParty1WordView encNat)
                (F.encode d ((x : ZMod (F.order d)) • F.generator d), out))) =
      (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun x =>
        (ProbComp.eval (Paillier.keyGen gen n)).bind fun a =>
          (ProbComp.eval (Paillier.encrypt n a.1 (cfg.corruptKeyShare n % F.order d))).bind
            fun cKey => (ProbComp.eval (Sim n a.1 a.2 cKey
              (F.encode d ((x : ZMod (F.order d)) • F.generator d)) none)).bind fun out =>
              PMF.pure (encProd encBits (encProd encLindellParty1WordView encNat)
                (F.encode d ((x : ZMod (F.order d)) • F.generator d), out)) := by
    trans (ProbComp.eval (Paillier.keyGen gen n)).bind fun a =>
      (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun x =>
        (ProbComp.eval (Paillier.encrypt n a.1 (cfg.corruptKeyShare n % F.order d))).bind
          fun cKey => (ProbComp.eval (Sim n a.1 a.2 cKey
            (F.encode d ((x : ZMod (F.order d)) • F.generator d)) none)).bind fun out =>
            PMF.pure (encProd encBits (encProd encLindellParty1WordView encNat)
              (F.encode d ((x : ZMod (F.order d)) • F.generator d), out))
    · exact congrArg (PMF.bind _) (funext fun a => PMF.bind_comm _ _ _)
    · exact PMF.bind_comm _ _ _
  rw [hswap, PMF.toOuterMeasure_bind_apply, PMF.bind_apply]
  refine tsum_congr fun x => congrArg _ ?_
  rw [PMF.map_bind, PMF.toOuterMeasure_bind_apply, PMF.bind_apply]
  refine tsum_congr fun kp => congrArg _ ?_
  rw [PMF.map_bind, PMF.toOuterMeasure_bind_apply, PMF.bind_apply]
  refine tsum_congr fun cKey => congrArg _ ?_
  rw [PMF.map_bind, PMF.toOuterMeasure_bind_apply, PMF.bind_apply]
  refine tsum_congr fun out => congrArg _ ?_
  rw [PMF.toOuterMeasure_pure_apply, PMF.pure_map, PMF.pure_apply]
  by_cases h : (ofBits (encNat out.2) : ZMod (F.order d)) = (x : ZMod (F.order d))
  · simp only [(hmem _ out).mpr h, h, decide_true, ↓reduceIte]
  · simp only [mt (hmem _ out).mp h, h, decide_false, Bool.true_eq_false, ↓reduceIte]

/-- **Negative boundary (secrecy-boundary key-leakage separation under `DiscreteLog`)**: under
`F.DiscreteLog`, no uniform strict PPT secret-free simulator `Sim` receiving only `(pkWord, sig)`
from `ecdsaWordIdeal` can statistically simulate `leakyKeyRealEnsemble` (which leaks the joint
secret key `x₁ * x₂ % q` in cleartext). -/
theorem boundary_word_key_leakage_breaks_sim_of_discreteLog (F : PrimeOrderGroupFamily)
    (gen : ℕ → ProbComp BalancedModulus.Desc) (hgen : IsPPTOn encUnary BalancedModulus.encDesc gen)
    (cfg : LindellWordSchedule F) (hrx0 : ∀ n P, cfg.rx (cfg.groupDesc n) P = 0)
    (hDL : F.DiscreteLog fun n => PMF.pure (cfg.groupDesc n))
    (Sim : ℕ → List Bool → List Bool → List Bool → List Bool → Option (ℕ × ℕ) →
      ProbComp (LindellParty1WordView × ℕ))
    (hSim : IsPPTOn encLindellParty1SimInput (encProd encLindellParty1WordView encNat)
      (fun ⟨n, pk, sk, cK, pkW, sig⟩ => Sim n pk sk cK pkW sig)) :
    ¬ StatisticallyIndistinguishable
      (leakyKeyRealEnsemble F gen cfg)
      (leakyKeyIdealEnsemble F gen cfg Sim) := by
  rintro ⟨ε, hε, hclose⟩
  have hAdvPPT : IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) encBits
      (fun p => leakySimToDLAdv F gen cfg Sim p.1 p.2) := by
    have _ := cfg.computableInPolyTime_corruptKeyShare
    have _ := Paillier.isPPTOn_keyGen hgen
    have _ := Paillier.isPPTOn_encrypt
    have _ : IsPPTOn encLindellParty1SimInput (encProd encLindellParty1WordView encNat)
        (fun p => Sim p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := hSim
    have _ : ComputableInPolyTime (fun x : ℕ => (encNat x : List Bool)) encNat encBits :=
      ComputableInPolyTime.of_eq fun _ => rfl
    realize_ppt [leakySimToDLAdv]
  have hdlNeg := hDL (leakySimToDLAdv F gen cfg Sim) hAdvPPT
  have hle : ∀ n, (1 / 2 : ℝ≥0) ≤
      Game.succProbability (F.discreteLogGame (fun n => PMF.pure (cfg.groupDesc n))
        (leakySimToDLAdv F gen cfg Sim) n) + ε n + 1 / 2 ^ n := fun n => by
    let d := cfg.groupDesc n
    let p := Game.succProbability (F.discreteLogGame (fun n => PMF.pure (cfg.groupDesc n))
      (leakySimToDLAdv F gen cfg Sim) n)
    let E : Set (List Bool) := {w | ∃ pkWord v x,
      w = encProd encBits (encProd encLindellParty1WordView encNat) (pkWord, v, x) ∧
      F.smul (d, x, F.encode d (F.generator d)) = pkWord}
    have hreal1 : (leakyKeyRealEnsemble F gen cfg n).toOuterMeasure E = 1 :=
      toOuterMeasure_eq_one_of_support _ E fun w hw => by
        simp only [leakyKeyRealEnsemble, ProbComp.eval_bind, ProbComp.eval_pure,
          PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hw
        obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := hw
        exact ⟨_, _, _, rfl, rfl⟩
    have hdl_step := (F.closeTo_sampleNonzeroExp_uniform n d).symm.bind_left
      (fun α => (ProbComp.eval (leakySimToDLAdv F gen cfg Sim n
        (d, F.encode d (α • F.generator d)))).map fun guess =>
        decide ((ofBits guess : ZMod (F.order d)) = α)) {true}
    rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton,
      ← leakyKeyIdealEnsemble_validKey_eq F gen cfg n (hrx0 n) Sim] at hdl_step
    have hgame : (p : ℝ≥0∞) = ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (ProbComp.eval (leakySimToDLAdv F gen cfg Sim n
          (d, F.encode d (α • F.generator d)))).map fun guess =>
          decide ((ofBits guess : ZMod (F.order d)) = α)) true := by
      rw [Game.coe_succProbability_ennreal]
      simp only [PrimeOrderGroupFamily.discreteLogGame, pmf_norm]; rfl
    rw [← hgame] at hdl_step
    have h1' : (1 : ℝ≥0) ≤ p + ((F.order d : ℝ≥0)⁻¹ + 1 / 2 ^ n) + ε n := by
      exact_mod_cast (hreal1.symm.trans_le (hclose n E)).trans (add_le_add hdl_step le_rfl)
    have hq2 : (F.order d : ℝ≥0)⁻¹ ≤ 1 / 2 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (F.prime_order d).two_le)
    have h2 : (1 / 2 : ℝ≥0) + 1 / 2 ≤ (p + ε n + 1 / 2 ^ n) + 1 / 2 :=
      calc (1 / 2 : ℝ≥0) + 1 / 2 = 1 := by norm_num
        _ ≤ p + ((F.order d : ℝ≥0)⁻¹ + 1 / 2 ^ n) + ε n := h1'
        _ ≤ p + (1 / 2 + 1 / 2 ^ n) + ε n := by gcongr
        _ = (p + ε n + 1 / 2 ^ n) + 1 / 2 := by ring
    exact le_of_add_le_add_right h2
  exact not_negligible_const (by norm_num : (1 / 2 : ℝ≥0) ≠ 0)
    (negligible_of_le ((hdlNeg.add hε).add (by negligible)) hle)

end WordConcrete

end CslibFrontierTests.ThresholdLindellECDSA
