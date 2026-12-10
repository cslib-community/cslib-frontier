/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.RLWE.BFV
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.PPT

/-!
# Concrete Witnesses and Non-Vacuity Tests for BFV Scale-Invariant RLWE FHE

External-module witnesses for `CslibFrontier.Crypto.Computational.RLWE.BFV`:

1. **Direct computable evaluations** (`decide` without theorem rewriting): symmetric BFV
   encryption, `ZMod.modulusSwitch`-based decryption, homomorphic addition, and rounded tensor
   multiplication + relinearization at `d = 2, t = 2, q = 32`.
2. **Primary multi-premise witness at `d = 4, t = 2, q = 2048`** (`Δ = 1024, r_t = 0`,
   `2 ∣ 2048`, `2048 ≤ 2^(6 * 2)`): verifies `decrypt_encrypt`, `decrypt_add` (`‖v_add‖_∞ ≤ 2`),
   and `decrypt_mul` with the sharper `6 * 4 * 3 * 1 = 72` KSK bound (`‖v_mul‖_∞ < 139`).
3. **Nonzero-remainder multi-premise witness at `d = 4, t = 3, q = 2048`** (`Δ = 682, r_t = 2 ≠ 0`):
   reuses the exact same unscaled relinearization key `witnessRlk`, verifying `decrypt_encrypt`,
   `decrypt_add` wrap-around noise (`≤ 4`), and `decrypt_mul` (`‖v_mul‖_∞ < 299`,
   `2 * (3 * 299 + 2 * 2) = 1802 < 2048`).
4. **Failing-instance nonvacuity for `RLWE.BFV.CircularSecure`** (`not_circularSecure_zeroNoise`):
   refutes `CircularSecure` at `d = 1, q = 2, b = 1, ℓ = 1` with zero secret and zero noise via an
   explicit strict-PPT distinguisher achieving constant advantage `1 / 2`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.BFV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.BFV Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Direct Computable Evaluation -/

/-- Direct computable check (proved by `decide` without theorem rewriting) at `d = 2, t = 2, q = 32`
(`b = 2, ℓ = 3`): fresh decryption, homomorphic addition, and multiplication + relinearization
compute the exact plaintext results. -/
example :
    let s : Negacyclic (ZMod 32) 2 := Negacyclic.ofCoeffs ![1, -1]
    let m₁ : Negacyclic (ZMod 2) 2 := Negacyclic.ofCoeffs ![1, 1]
    let m₂ : Negacyclic (ZMod 2) 2 := Negacyclic.ofCoeffs ![0, 1]
    let ct₁ := encrypt 2 s (Negacyclic.ofCoeffs ![5, 11]) (Negacyclic.ofCoeffs ![1, 0]) m₁
    let ct₂ := encrypt 2 s (Negacyclic.ofCoeffs ![13, 7]) (Negacyclic.ofCoeffs ![0, -1]) m₂
    let rlkA : Fin 3 → Negacyclic (ZMod 32) 2 :=
      ![Negacyclic.ofCoeffs ![3, 9], Negacyclic.ofCoeffs ![17, 5], Negacyclic.ofCoeffs ![21, 13]]
    let rlk : KeySwitchKey 2 32 3 :=
      ⟨fun j => ⟨rlkA j, rlkA j * s + (2 ^ (j.val * 2) : ZMod 32) • (s ^ 2) +
        castPoly (Negacyclic.ofCoeffs ![1, 0])⟩⟩
    decrypt 2 s ct₁ = m₁ ∧
      decrypt 2 s (ct₁ + ct₂) = m₁ + m₂ ∧
      decrypt 2 s (mul 2 2 3 rlk ct₁ ct₂) = m₁ * m₂ := by
  intro s m₁ m₂ ct₁ ct₂ rlkA rlk
  simp only [decrypt, ZMod.modulusSwitch, mul, BFV.tensorMul, tensorMulInt, roundScalePoly,
    ZMod.round_scale_eq_div (by decide : 0 < 32)]
  decide

/-! ### Multi-Premise Non-Vacuity Witnesses (`r_t = 0` and `r_t ≠ 0`) -/

private def witnessS : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, 0, -1, 1]
private def witnessM₁ : Negacyclic (ZMod 2) 4 := Negacyclic.ofCoeffs ![1, 1, 0, 1]
private def witnessM₂ : Negacyclic (ZMod 2) 4 := Negacyclic.ofCoeffs ![1, 0, 1, 1]
private def witnessM₁Mod3 : Negacyclic (ZMod 3) 4 := Negacyclic.ofCoeffs ![2, 1, 2, 0]
private def witnessM₂Mod3 : Negacyclic (ZMod 3) 4 := Negacyclic.ofCoeffs ![2, 2, 1, 2]
private def witnessA₁ : Negacyclic (ZMod 2048) 4 := Negacyclic.ofCoeffs ![31, 145, 509, 887]
private def witnessA₂ : Negacyclic (ZMod 2048) 4 := Negacyclic.ofCoeffs ![73, 412, 19, 603]
private def witnessV₁ : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, 0, -1, 0]
private def witnessV₂ : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![0, -1, 1, 0]

private def witnessRlkA : Fin 6 → Negacyclic (ZMod 2048) 4 :=
  ![Negacyclic.ofCoeffs ![11, 23, 37, 53], Negacyclic.ofCoeffs ![71, 89, 101, 131],
    Negacyclic.ofCoeffs ![157, 193, 211, 241], Negacyclic.ofCoeffs ![277, 307, 331, 359],
    Negacyclic.ofCoeffs ![401, 439, 463, 503], Negacyclic.ofCoeffs ![547, 577, 607, 641]]

private def witnessERlk : Fin 6 → Negacyclic ℤ 4 :=
  ![Negacyclic.ofCoeffs ![1, 0, -1, 0], Negacyclic.ofCoeffs ![0, 1, 0, -1],
    Negacyclic.ofCoeffs ![-1, 0, 1, 0], Negacyclic.ofCoeffs ![0, -1, 1, 0],
    Negacyclic.ofCoeffs ![1, -1, 0, 1], Negacyclic.ofCoeffs ![-1, 1, 0, -1]]

private def witnessRlk : KeySwitchKey 4 2048 6 :=
  ⟨fun j =>
    let s_q : Negacyclic (ZMod 2048) 4 := castPoly witnessS
    ⟨witnessRlkA j, witnessRlkA j * s_q + (2 ^ (j.val * 2) : ZMod 2048) • (s_q ^ 2) +
      castPoly (witnessERlk j)⟩⟩

private theorem witness_eval_ok {t B_add : ℕ} [NeZero t] {B_mul : ℚ}
    (m₁ m₂ : Negacyclic (ZMod t) 4)
    (hf1 : 2 * (t * 1 + (2048 % t) * (t - 1)) < 2048)
    (hadd_b : 1 + 1 + 2048 % t ≤ B_add)
    (hadd_dec : 2 * (t * (1 + 1 + 2048 % t) + (2048 % t) * (t - 1)) < 2048)
    (hmul_lt : tensorNoiseBound 4 t 2048 1 1 1 + ((6 * 4 * (2 ^ 2 - 1) * 1 : ℕ) : ℚ) < B_mul)
    (hmul_dec : 2 * ((t : ℚ) * (tensorNoiseBound 4 t 2048 1 1 1 +
      ((6 * 4 * (2 ^ 2 - 1) * 1 : ℕ) : ℚ)) + ((2048 % t : ℕ) : ℚ) * ((t - 1 : ℕ) : ℚ)) <
      (2048 : ℚ)) :
    let s_q : Negacyclic (ZMod 2048) 4 := castPoly witnessS
    let ct₁ := encrypt t s_q witnessA₁ witnessV₁ m₁
    let ct₂ := encrypt t s_q witnessA₂ witnessV₂ m₂
    let ct_mul := mul t 2 6 witnessRlk ct₁ ct₂
    (decrypt t s_q ct₁ = m₁ ∧ decrypt t s_q ct₂ = m₂) ∧
    (decrypt t s_q (ct₁ + ct₂) = m₁ + m₂ ∧
      ∃ v_add : Negacyclic ℤ 4,
        (ct₁ + ct₂).phase s_q =
          castPoly ((delta 2048 t : ℤ) • plainLift (m₁ + m₂) + v_add) ∧
        ∀ i : Fin 4, |v_add.coeffs i| ≤ B_add) ∧
    (decrypt t s_q ct_mul = m₁ * m₂ ∧
      ∃ v_mul : Negacyclic ℤ 4,
        ct_mul.phase s_q =
          castPoly ((delta 2048 t : ℤ) • plainLift (m₁ * m₂) + v_mul) ∧
        ∀ i : Fin 4, |(v_mul.coeffs i : ℚ)| < B_mul) := by
  dsimp only
  set s_q : Negacyclic (ZMod 2048) 4 := castPoly witnessS
  set ct₁ := encrypt t s_q witnessA₁ witnessV₁ m₁
  set ct₂ := encrypt t s_q witnessA₂ witnessV₂ m₂
  have hs : ∀ i : Fin 4, |witnessS.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have hv₁ : ∀ i : Fin 4, |witnessV₁.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have hv₂ : ∀ i : Fin 4, |witnessV₂.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have he : ∀ (j : Fin 6) (i : Fin 4), |(witnessERlk j).coeffs i| ≤ (1 : ℕ) :=
    fun j i => by fin_cases j <;> fin_cases i <;> decide
  have hrlk : IsKSK 2 s_q (s_q ^ 2) witnessRlk witnessERlk := fun j => by
    simp only [Ciphertext.phase, witnessRlk, s_q]
    abel
  have hph₁ := phase_encrypt t s_q witnessA₁ witnessV₁ m₁
  have hph₂ := phase_encrypt t s_q witnessA₂ witnessV₂ m₂
  obtain ⟨hadd_ph, hadd_bd⟩ := phase_add_noise_le s_q ct₁ ct₂ m₁ m₂ _ _ hph₁ hph₂ hv₁ hv₂
  obtain ⟨_, _, v_mul, _, hmul_ph, hmul_bd⟩ := mul_phase_and_noise_le (t := t) 2 6 1 1 1 1
    (by decide) witnessS hs witnessRlk witnessERlk hrlk he ct₁ ct₂ m₁ m₂
    witnessV₁ witnessV₂ hph₁ hph₂ hv₁ hv₂ (by decide) (by decide)
  refine ⟨⟨decrypt_encrypt s_q _ _ _ hv₁ hf1, decrypt_encrypt s_q _ _ _ hv₂ hf1⟩,
    ⟨decrypt_add s_q ct₁ ct₂ _ _ _ _ hph₁ hph₂ hv₁ hv₂ hadd_dec,
      ⟨_, hadd_ph, fun i => (hadd_bd i).trans (Int.ofNat_le.mpr hadd_b)⟩⟩,
    ⟨decrypt_mul (t := t) 2 6 1 1 1 1 (by decide) witnessS hs witnessRlk
        witnessERlk hrlk he ct₁ ct₂ _ _ _ _ hph₁ hph₂ hv₁ hv₂ hmul_dec,
      ⟨v_mul, hmul_ph, fun i => lt_of_le_of_lt (hmul_bd i) hmul_lt⟩⟩⟩

/-- Primary non-vacuity witness at `d = 4, t = 2, q = 2048` (`Δ = 1024, r_t = 0`), exercising
fresh decryption, addition (`‖v_add‖_∞ ≤ 2`), and multiplication + relinearization
(`‖v_mul‖_∞ < 139`). -/
example :
    let s_q : Negacyclic (ZMod 2048) 4 := castPoly witnessS
    let ct₁ := encrypt 2 s_q witnessA₁ witnessV₁ witnessM₁
    let ct₂ := encrypt 2 s_q witnessA₂ witnessV₂ witnessM₂
    let ct_mul := mul 2 2 6 witnessRlk ct₁ ct₂
    (decrypt 2 s_q ct₁ = witnessM₁ ∧ decrypt 2 s_q ct₂ = witnessM₂) ∧
    (decrypt 2 s_q (ct₁ + ct₂) = witnessM₁ + witnessM₂ ∧
      ∃ v_add : Negacyclic ℤ 4,
        (ct₁ + ct₂).phase s_q =
          castPoly ((delta 2048 2 : ℤ) • plainLift (witnessM₁ + witnessM₂) + v_add) ∧
        ∀ i : Fin 4, |v_add.coeffs i| ≤ 2) ∧
    (decrypt 2 s_q ct_mul = witnessM₁ * witnessM₂ ∧
      ∃ v_mul : Negacyclic ℤ 4,
        ct_mul.phase s_q =
          castPoly ((delta 2048 2 : ℤ) • plainLift (witnessM₁ * witnessM₂) + v_mul) ∧
        ∀ i : Fin 4, |(v_mul.coeffs i : ℚ)| < 139) :=
  witness_eval_ok witnessM₁ witnessM₂ (by decide) (by decide) (by decide)
    (by norm_num [tensorNoiseBound]) (by norm_num [tensorNoiseBound])

/-- Nonzero-remainder non-vacuity witness at `d = 4, t = 3, q = 2048` (`Δ = 682, r_t = 2 ≠ 0`),
reusing the exact same unscaled relinearization key `witnessRlk`, with `‖v_add‖_∞ ≤ 4` and
`‖v_mul‖_∞ < 299` (`2 * (3 * 299 + 2 * 2) = 1802 < 2048`). -/
example :
    let s_q : Negacyclic (ZMod 2048) 4 := castPoly witnessS
    let ct₁ := encrypt 3 s_q witnessA₁ witnessV₁ witnessM₁Mod3
    let ct₂ := encrypt 3 s_q witnessA₂ witnessV₂ witnessM₂Mod3
    let ct_mul := mul 3 2 6 witnessRlk ct₁ ct₂
    (decrypt 3 s_q ct₁ = witnessM₁Mod3 ∧ decrypt 3 s_q ct₂ = witnessM₂Mod3) ∧
    (decrypt 3 s_q (ct₁ + ct₂) = witnessM₁Mod3 + witnessM₂Mod3 ∧
      ∃ v_add : Negacyclic ℤ 4,
        (ct₁ + ct₂).phase s_q =
          castPoly ((delta 2048 3 : ℤ) • plainLift (witnessM₁Mod3 + witnessM₂Mod3) + v_add) ∧
        ∀ i : Fin 4, |v_add.coeffs i| ≤ 4) ∧
    (decrypt 3 s_q ct_mul = witnessM₁Mod3 * witnessM₂Mod3 ∧
      ∃ v_mul : Negacyclic ℤ 4,
        ct_mul.phase s_q =
          castPoly ((delta 2048 3 : ℤ) • plainLift (witnessM₁Mod3 * witnessM₂Mod3) + v_mul) ∧
        ∀ i : Fin 4, |(v_mul.coeffs i : ℚ)| < 299) :=
  witness_eval_ok witnessM₁Mod3 witnessM₂Mod3 (by decide) (by decide) (by decide)
    (by norm_num [tensorNoiseBound]) (by norm_num [tensorNoiseBound])

/-! ### Failing-Instance Nonvacuity for `RLWE.BFV.CircularSecure` -/

/-- Zero secret/error law on `Fin 1 → Fin 1 → ZMod 2`. -/
private noncomputable def zeroLaw : PMF (Fin 1 → Fin 1 → ZMod 2) :=
  PMF.pure 0

/-- Poly-time distinguisher checking whether the encoded sample's `b` vector equals `[0]`. -/
private def sampleBIsZero : Distinguisher :=
  fun _ word =>
    let sampleWord := ((Decoder.pair Decoder.bits Decoder.bits).decode word).2
    let bList := ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode sampleWord).2
    pure (bList == [0])

private theorem sampleBIsZero_ppt : IsPPT encBool sampleBIsZero := by
  unfold sampleBIsZero
  ppt

private theorem sampleBIsZero_encode (κ : ℕ) {rlk : KeySwitchKey 1 2 1}
    {p : Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod 2) × (Fin 1 → Fin 1 → ZMod 2)} :
    sampleBIsZero κ (encodeRelinAndSample rlk (ModuleLWE.encodeSample p)) =
      pure ([(p.2 0 0).val] == [0]) := by
  simp only [sampleBIsZero, encodeRelinAndSample, ModuleLWE.encodeSample, Decoder.decode_enc]
  rfl

/-- Failing-instance nonvacuity for `RLWE.BFV.CircularSecure`: at `d = 1, q = 2, b = 1, ℓ = 1`
with zero secret and zero noise, `sampleBIsZero` distinguishes `circularRealEnsemble` from
`circularIdealEnsemble` with constant advantage `1 / 2`. -/
theorem not_circularSecure_zeroNoise :
    ¬ CircularSecure (fun _ => 1) (fun _ => 2) (fun _ => 1) (fun _ => 1)
        (fun _ => zeroLaw) (fun _ => zeroLaw) := by
  intro h
  have hneg := h sampleBIsZero sampleBIsZero_ppt
  have hreal (κ : ℕ) :
      distinguishingGame (circularRealEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 1) (fun _ => 1)
        (fun _ => zeroLaw) (fun _ => zeroLaw) κ) (sampleBIsZero κ) true = 1 := by
    have hpmf : distinguishingGame (circularRealEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 1)
        (fun _ => 1) (fun _ => zeroLaw) (fun _ => zeroLaw) κ) (sampleBIsZero κ) =
        PMF.pure true := by
      simp only [distinguishingGame_eq_bind, circularRealEnsemble, zeroLaw, pmf_norm]
      have hs0 (A : Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod 2)) :
          ModuleLWE.sample A (0 : Fin 1 → Fin 1 → ZMod 2) 0 = 0 := by
        ext i j
        simp [ModuleLWE.sample]
      simp [hs0, sampleBIsZero_encode, ProbComp.eval_pure, PMF.bind_const]
    rw [hpmf, PMF.pure_apply_self]
  have hideal (κ : ℕ) :
      distinguishingGame (circularIdealEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 1) κ)
        (sampleBIsZero κ) true = 2⁻¹ := by
    simp only [distinguishingGame_eq_bind, circularIdealEnsemble, uniformKSK, pmf_norm]
    have hinner (rlk : KeySwitchKey 1 2 1) :
        ((PMF.uniformOfFintype
            (Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod 2) × (Fin 1 → Fin 1 → ZMod 2))).bind fun p =>
          ProbComp.eval (sampleBIsZero κ (encodeRelinAndSample rlk (ModuleLWE.encodeSample p))))
          true = 2⁻¹ := by
      simp only [PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply]
      rw [← Finset.mul_sum]
      have hterm (p : Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod 2) × (Fin 1 → Fin 1 → ZMod 2)) :
          ProbComp.eval (sampleBIsZero κ (encodeRelinAndSample rlk (ModuleLWE.encodeSample p)))
            true = if (p.2 0 0).val = 0 then 1 else 0 := by
        rw [sampleBIsZero_encode, ProbComp.eval_pure, PMF.pure_apply]
        by_cases hp : (p.2 0 0).val = 0 <;> simp [hp]
      simp_rw [hterm]
      rw [Finset.sum_boole]
      have hcard : Fintype.card
          (Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod 2) × (Fin 1 → Fin 1 → ZMod 2)) = 4 := by
        decide
      have hfilt :
          (Finset.univ.filter fun p :
              Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod 2) × (Fin 1 → Fin 1 → ZMod 2) =>
            (p.2 0 0).val = 0).card = 2 := by
        decide
      rw [hcard, hfilt]
      simp only [Nat.cast_ofNat]
      rw [show (4 : ENNReal) = 2 * 2 by norm_num,
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_assoc,
        ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
    simp only [PMF.bind_apply, hinner]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have hadv (κ : ℕ) : Game.advantage
      (distinguishingGame (circularRealEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 1) (fun _ => 1)
        (fun _ => zeroLaw) (fun _ => zeroLaw) κ) (sampleBIsZero κ))
      (distinguishingGame (circularIdealEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 1) κ)
        (sampleBIsZero κ)) = 2⁻¹ := by
    have hs1 : Game.succProbability
        (distinguishingGame (circularRealEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 1)
          (fun _ => 1) (fun _ => zeroLaw) (fun _ => zeroLaw) κ) (sampleBIsZero κ)) = 1 := by
      ennreal_to_nnreal [Game.succProbability] using hreal κ
    have hs2 : Game.succProbability
        (distinguishingGame (circularIdealEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 1) κ)
          (sampleBIsZero κ)) = 2⁻¹ := by
      ennreal_to_nnreal [Game.succProbability] using hideal κ
    rw [Game.advantage, hs1, hs2]
    apply NNReal.eq
    rw [coe_nnDist, NNReal.dist_eq]
    norm_num
  exact not_negligible_const (by norm_num) (hneg.congr hadv)

end CslibFrontierTests.Crypto.BFV
