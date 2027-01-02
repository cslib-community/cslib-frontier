/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE.AutomorphicNoise
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.FHEWBlindRotateNoise
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.GateINDCPAD
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.MultiBitPBSNoise
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.WindowedAutomorphicNoise

import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SuppCases

/-!
# Unbounded-Depth Zero-Slack `IND-CPA^D = IND-CPA` for Modern TFHE/FHEW PBS Variants

Specializes the generic exact-PBS Boolean-gate engine `BoolPBSEngine` (from
`CslibFrontier/Crypto/Computational/RLWE/TFHE/GateINDCPAD.lean`) with zero proof duplication to
four modern TFHE/FHEW programmable bootstrapping (PBS) variants, reusing `EncryptsBoolMod`,
`decodeBoolMod`, `decodeBoolMod_of_encryptsBoolMod`, `signLUT_eq_boolPhase_of_dist`,
`phase_shift_affine_bool_eq`, `BootBinGate`, `boolPhase`, and `signLUT` from
`CslibFrontier/Crypto/Computational/RLWE/TFHE/Gates.lean`, `GateOp`, `evalGatePlain`,
`decodeBoolMod_fails_of_overflow`, and `BoolPBSEngine.indCPADAdvantage_overflow_eq_one` from
`CslibFrontier/Crypto/Computational/RLWE/TFHE/GateINDCPAD.lean`, and `zero_mask_lweKeySwitch_eq`,
`autBlindRotate_zero_n`, and `zero_mask_pbs_correct` from
`CslibFrontier/Crypto/Computational/RLWE/TFHE/Automorphic.lean`:

1. **Integer-secret rounding-slack flatness** (`bootGateMarginOKInt`): uniform rational noise-margin
   guard for arbitrary integer secrets `s : Fin n → ℤ` and rounding slack `pad : ℚ` (with
   `1 ≤ m` and `B_eff < q / 8` derived directly from `bootGateMarginOKInt`).
2. **Four concrete modern PBS instantiations**:
   * **Automorphic TFHE PBS** (`autGatePBSScheme`, `n ≠ 0 →` guards on gadgets and keys);
   * **Windowed Automorphic TFHE PBS** (`windowedAutGatePBSScheme`, `WindowedAutEvalKey`,
     `n ≠ 0 →` guards on `w`, gadgets, and keys);
   * **Multi-Bit TFHE PBS** (`multiBitGatePBSScheme`, `MultiBitEvalKey`, `k ≠ 0 →` guards on
     gadgets and keys over grouped binary secrets `Fin (k * β) → Bool`);
   * **FHEW/AP Blind-Rotation PBS** (`apGatePBSScheme`, `APEvalKey`, `n ≠ 0 →` guards on radix
     coverage, gadgets, and keys).

## Scope

Proves exact (`δ = 0`) statistical `IND-CPA^D`-to-passive-`IND-CPA` simulation steps via
`toPassiveAdversary` under bounded-support fresh and evaluation-key errors, for arbitrary adaptive
adversaries of unbounded gate depth and unbounded query count. Does not claim an `IsOraclePPT`
witness for `toPassiveAdversary`, unbounded or sub-Gaussian error tails, or passive
RLWE/LWE/circular-security reductions. Wrong-arity `Eval` inputs default to `false` in
`evalGatePlain` and `⟨0, (boolPhase q false : ZMod q)⟩` in `BoolPBSEngine.toScheme`. Results are
registered in `CslibFrontierResults.Entries.TFHEPBSVariantINDCPAD`.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.bootGateMarginOKInt`: uniform rational noise-margin guard covering
  `and`, `or`, and `xor` for arbitrary integer secrets and rounding slack `pad : ℚ`.
* `Cslib.Crypto.RLWE.TFHE.autGatePBSEngine`, `Cslib.Crypto.RLWE.TFHE.autGatePBSScheme`:
  automorphic TFHE PBS engine and Boolean-gate `ApproxHEScheme`.
* `Cslib.Crypto.RLWE.TFHE.WindowedAutEvalKey`,
  `Cslib.Crypto.RLWE.TFHE.windowedAutGatePBSEngine`,
  `Cslib.Crypto.RLWE.TFHE.windowedAutGatePBSScheme`: windowed automorphic TFHE evaluation key,
  engine, and Boolean-gate `ApproxHEScheme`.
* `Cslib.Crypto.RLWE.TFHE.MultiBitEvalKey`, `Cslib.Crypto.RLWE.TFHE.multiBitGatePBSEngine`,
  `Cslib.Crypto.RLWE.TFHE.multiBitGatePBSScheme`: multi-bit TFHE evaluation key, engine, and
  Boolean-gate `ApproxHEScheme`.
* `Cslib.Crypto.RLWE.TFHE.APEvalKey`, `Cslib.Crypto.RLWE.TFHE.apGatePBSEngine`,
  `Cslib.Crypto.RLWE.TFHE.apGatePBSScheme`: FHEW/AP blind-rotation evaluation key, engine, and
  Boolean-gate `ApproxHEScheme`.

## Main results

* `Cslib.Crypto.RLWE.TFHE.autGatePBSScheme_dec_enc_eq`,
  `Cslib.Crypto.RLWE.TFHE.indCPADRealGame_autGatePBSScheme_eq_indCPAGame`,
  `Cslib.Crypto.RLWE.TFHE.indCPADAdvantage_autGatePBSScheme_eq_indCPAAdvantage`,
  `Cslib.Crypto.RLWE.TFHE.indCPADGuessAdvantage_autGatePBSScheme_eq_sim`: automorphic TFHE PBS.
* `Cslib.Crypto.RLWE.TFHE.windowedAutGatePBSScheme_dec_enc_eq`,
  `Cslib.Crypto.RLWE.TFHE.indCPADRealGame_windowedAutGatePBSScheme_eq_indCPAGame`,
  `Cslib.Crypto.RLWE.TFHE.indCPADAdvantage_windowedAutGatePBSScheme_eq_indCPAAdvantage`,
  `Cslib.Crypto.RLWE.TFHE.indCPADGuessAdvantage_windowedAutGatePBSScheme_eq_sim`: windowed
  automorphic TFHE PBS.
* `Cslib.Crypto.RLWE.TFHE.multiBitGatePBSScheme_dec_enc_eq`,
  `Cslib.Crypto.RLWE.TFHE.indCPADRealGame_multiBitGatePBSScheme_eq_indCPAGame`,
  `Cslib.Crypto.RLWE.TFHE.indCPADAdvantage_multiBitGatePBSScheme_eq_indCPAAdvantage`,
  `Cslib.Crypto.RLWE.TFHE.indCPADGuessAdvantage_multiBitGatePBSScheme_eq_sim`: multi-bit TFHE PBS.
* `Cslib.Crypto.RLWE.TFHE.apGatePBSScheme_dec_enc_eq`,
  `Cslib.Crypto.RLWE.TFHE.indCPADRealGame_apGatePBSScheme_eq_indCPAGame`,
  `Cslib.Crypto.RLWE.TFHE.indCPADAdvantage_apGatePBSScheme_eq_indCPAAdvantage`,
  `Cslib.Crypto.RLWE.TFHE.indCPADGuessAdvantage_apGatePBSScheme_eq_sim`: FHEW/AP blind-rotation
  PBS.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], Advances in
  Cryptology – ASIACRYPT 2016, LNCS 10031, pp. 3–33, Springer, 2016.
* [L. Ducas and D. Micciancio, *FHEW: Bootstrapping Homomorphic Encryption in Less Than a
  Second*][DucasMicciancio2015], Advances in Cryptology – EUROCRYPT 2015, Part I, LNCS 9056,
  pp. 617–640, Springer, 2015.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013], Advances
  in Cryptology – CRYPTO 2013, LNCS 8042, pp. 75–92, Springer, 2013.
* [B. Li and D. Micciancio, *On the Security of Homomorphic Encryption on Approximate
  Numbers*][LiMicciancio2021], Advances in Cryptology – EUROCRYPT 2021, LNCS, Springer, 2021.
* [D. Micciancio and Y. Polyakov, *Bootstrapping in FHEW-like
  Cryptosystems*][MicciancioPolyakov2021], WAHC 2021.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKSAndTFHE Cslib.Negacyclic
open Cslib.Probability
open scoped NNReal

/-! ### 1. Integer-Secret Rounding-Slack Flatness -/

/-- Uniform rational noise-margin guard covering all three `BootBinGate` operators (`and`, `or`,
`xor`) simultaneously for arbitrary integer secrets and rounding slack `pad : ℚ`. Unlike
`BootBinGate.marginOK` (which compares integers directly without separating the octant slot), this
guard adds `1` whenever `¬(4 ∣ d)` so the rounded octant slot `mNat = (k * d + 2) / 4` stays within
distance `1 / 2` of `k * d / 4` before adding `pad`. -/
@[expose] def bootGateMarginOKInt (d q B : ℕ) (pad : ℚ) : Prop :=
  (2 * d : ℚ) / q * (2 * B : ℚ) + pad + (if 4 ∣ d then 0 else 1) < (d : ℚ) / 4

private theorem one_le_of_marginOKInt_two_pow {m q B : ℕ} {pad : ℚ} (hpad : 0 ≤ pad)
    (h : bootGateMarginOKInt (2 ^ m) q B pad) : 1 ≤ m := by
  by_contra h0
  have hm0 : m = 0 := by omega
  subst hm0
  unfold bootGateMarginOKInt at h
  norm_num at h
  linarith [show (0 : ℚ) ≤ 2 / q * (2 * B : ℚ) by positivity]

private theorem lt_q_div_eight_of_marginOKInt {d q B : ℕ} [NeZero d] [NeZero q] (hq8 : 8 ∣ q)
    {pad : ℚ} (hpad : 0 ≤ pad) (h : bootGateMarginOKInt d q B pad) : B < q / 8 := by
  unfold bootGateMarginOKInt at h
  have hd : (0 : ℚ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hq : (0 : ℚ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hnn : (0 : ℚ) ≤ if 4 ∣ d then 0 else 1 := by split_ifs <;> norm_num
  have h1 : (2 * d : ℚ) / q * (2 * B : ℚ) < (d : ℚ) / 4 := by linarith
  have hmul : (2 * d : ℚ) * (2 * B : ℚ) < (d : ℚ) / 4 * q := by
    rwa [div_mul_eq_mul_div, div_lt_iff₀ hq] at h1
  have h3 : 16 * B < q := by exact_mod_cast (by nlinarith : (16 * B : ℚ) < q)
  obtain ⟨t, rfl⟩ := hq8
  omega

/-! ### 2. Automorphic TFHE PBS (`autGatePBSScheme`) -/

private theorem boot_pbs_modSwitch {d n q B : ℕ} [NeZero d] [NeZero q] (hq8 : 8 ∣ q)
    {s : Fin n → ℤ} {pad : ℚ} (hpad : 0 ≤ pad) (hm : bootGateMarginOKInt d q B pad)
    (op : BootBinGate) {ct₁ ct₂ : LWECiphertext n q} {b₁ b₂ : Bool}
    (h₁ : EncryptsBoolMod q (fun i => (s i : ZMod q)) B ct₁ b₁)
    (h₂ : EncryptsBoolMod q (fun i => (s i : ZMod q)) B ct₂ b₂) :
    ∃ (μ_q : ℤ) (mSlot : ZMod (2 * d)) (tol : ℚ),
      (op.affineInput ct₁ ct₂).phase (fun i => (s i : ZMod q)) = (μ_q : ZMod q) ∧
      |(2 * d : ℚ) / q * μ_q - (mSlot.val : ℚ)| ≤ tol ∧
      (∀ δ : ℤ, |(δ : ℚ)| ≤ tol + pad →
        signLUT d q (mSlot + (δ : ZMod (2 * d))) = signLUT d q mSlot) ∧
      signLUT d q mSlot = (boolPhase q (op.eval b₁ b₂) : ZMod q) := by
  obtain ⟨⟨e₁, hp₁, he₁⟩, ⟨e₂, hp₂, he₂⟩⟩ := And.intro h₁ h₂
  let scale : ℕ := match op with | .xor => 2 | _ => 1
  let off : ℤ := match op with | .and => -1 | .or => 1 | .xor => 2
  let k : ℕ := (((scale : ℤ) * ((if b₁ then 1 else -1) + (if b₂ then 1 else -1)) + off) % 8).toNat
  let mNat : ℕ := (k * d + 2) / 4
  let errSlot : ℚ := if (4 / scale) ∣ d then 0 else 1 / 2
  let tol : ℚ := (2 * d : ℚ) / q * (2 * scale * B : ℚ) + errSlot
  have : NeZero (2 * d) := ⟨(Nat.mul_pos (by decide) (NeZero.pos d)).ne'⟩
  have hk : (if op.eval b₁ b₂ then scale ≤ k ∧ k + scale ≤ 4 else 4 + scale ≤ k ∧ k + scale ≤ 8) ∧
      (scale = 2 → Even k ∧ k ≤ 6) := by cases op <;> cases b₁ <;> cases b₂ <;> decide
  have hnn : (0 : ℚ) ≤ (2 * d : ℚ) / q * (2 * scale * B : ℚ) := by positivity
  have hmargin : tol + pad + errSlot < scale * (d : ℚ) / 4 := by
    unfold bootGateMarginOKInt at hm
    cases op <;> simp only [tol, errSlot, scale, Nat.cast_one, one_mul, Nat.div_one,
      Nat.cast_ofNat, show (4 / 2 : ℕ) = 2 by decide] at hm ⊢ <;> split_ifs at hm ⊢ <;>
      first | exact absurd (dvd_trans (by decide : 2 ∣ 4) ‹_›) ‹_› | linarith
  have hkd_err : |(mNat : ℚ) - (k * d : ℚ) / 4| ≤ errSlot := by
    simp only [errSlot, mNat, abs_le]
    split_ifs with hd
    · obtain ⟨t, ht⟩ : 4 ∣ k * d := by
        cases op <;> simp only [scale, Nat.div_one, show (4 / 2 : ℕ) = 2 by decide] at hd hk
          <;> try exact dvd_mul_of_dvd_right hd k
        exact (show 4 = 2 * 2 by decide) ▸ mul_dvd_mul (even_iff_two_dvd.mp (hk.2 trivial).1) hd
      have ht' : (k * d + 2) / 4 = t := by omega
      exact ⟨by cast_linarith [ht, ht'], by cast_linarith [ht, ht']⟩
    · exact ⟨by cast_linarith [Nat.lt_mul_div_succ (k * d + 2) (by decide : 0 < 4)],
        by cast_linarith [Nat.mul_div_le (k * d + 2) 4]⟩
  have hm_val : (mNat : ZMod (2 * d)).val = mNat := by
    have hge : 4 ≤ scale * d := by
      by_cases hd : (4 / scale) ∣ d
      · cases op <;> simp only [scale, Nat.div_one, show (4 / 2 : ℕ) = 2 by decide] at hd ⊢
          <;> linarith [Nat.le_of_dvd (NeZero.pos d) hd]
      · exact_mod_cast (show (4 : ℚ) ≤ scale * d by
          cases op <;> simp only [scale, tol, errSlot, hd, ↓reduceIte, Nat.cast_one, one_mul,
            Nat.cast_ofNat] at hmargin ⊢ <;> linarith)
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by
      cases op <;> simp only [scale] at hge hk <;> try nlinarith [show k ≤ 7 by omega]
      nlinarith [(hk.2 trivial).2]))]
  have heval (δ : ℤ) (hδ : |(δ : ℚ)| ≤ tol + pad) :=
    signLUT_eq_boolPhase_of_dist (q := q) δ (op.eval b₁ b₂) hk.1 (mNat := mNat) (by
      rw [show (mNat : ℚ) + δ - (k * d : ℚ) / 4 = ((mNat : ℚ) - (k * d : ℚ) / 4) + δ by ring]
      linarith [abs_add_le ((mNat : ℚ) - (k * d : ℚ) / 4) (δ : ℚ)])
  have hslot := heval 0 (by
    linarith [abs_nonneg ((mNat : ℚ) - (k * d : ℚ) / 4), show |((0 : ℤ) : ℚ)| = 0 by simp])
  refine ⟨(k : ℤ) * (q / 8 : ℕ) + (scale : ℤ) * (e₁ + e₂), mNat, tol, ?_, ?_,
    fun δ hδ => (heval δ hδ).trans (by simpa using hslot.symm), by simpa using hslot⟩
  · exact (show op.affineInput ct₁ ct₂ = shiftLWECt ((off : ZMod q) * ((q / 8 : ℕ) : ZMod q))
        ⟨scale • (ct₁.mask + ct₂.mask), scale • (ct₁.body + ct₂.body)⟩ by cases op <;>
      simp [BootBinGate.affineInput, scale, off]) ▸ phase_shift_affine_bool_eq hq8 rfl hp₁ hp₂
  rw [hm_val, show (2 * d : ℚ) / q * (((k : ℤ) * (q / 8 : ℕ) + (scale : ℤ) * (e₁ + e₂) : ℤ) : ℚ)
      - mNat = (2 * d : ℚ) / q * (((scale : ℤ) * (e₁ + e₂) : ℤ) : ℚ) - (mNat - k * d / 4) by
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast,
      show ((q / 8 : ℕ) : ℚ) = (q : ℚ) / 8 by cast_linarith [Nat.mul_div_cancel' hq8]]
    field_simp [(Nat.cast_pos.mpr (NeZero.pos q) : (0 : ℚ) < q).ne']
    ring]
  refine (abs_sub _ _).trans (add_le_add ?_ hkd_err)
  rw [abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Int.cast_mul, Int.cast_natCast, Int.cast_add, abs_mul, abs_of_nonneg (by positivity)]
  cast_nlinarith [abs_add_le (e₁ : ℚ) (e₂ : ℚ)]

private theorem zero_mask_pbs_encryptsBoolMod {m q ℓ_ks B_out : ℕ} [NeZero q]
    {b_ks : ℕ} {s_in : Fin 0 → ℤ} {ksk : LWEKeySwitchKey (2 ^ m) 0 q ℓ_ks}
    {g : BootBinGate} {ct₁ ct₂ : LWECiphertext 0 q} {b₁ b₂ : Bool}
    {mSlot : ZMod (2 * 2 ^ m)} {μ_q : ℤ} {tol : ℚ}
    (hct : (g.affineInput ct₁ ct₂).phase (fun i => (s_in i : ZMod q)) = (μ_q : ZMod q))
    (htol : |(2 * ((2 ^ m : ℕ) : ℚ)) / q * μ_q - (mSlot.val : ℚ)| ≤ tol)
    (hflat : ∀ δ : ℤ, |(δ : ℚ)| ≤ tol + (1 / 2 + ∑ i : Fin 0, |(s_in i : ℚ)|) →
      signLUT (2 ^ m) q (mSlot + (δ : ZMod (2 * 2 ^ m))) = signLUT (2 ^ m) q mSlot)
    (hval : signLUT (2 ^ m) q mSlot = (boolPhase q (g.eval b₁ b₂) : ZMod q)) :
    let : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
    let ct_ms := lweModSwitchOdd (2 * 2 ^ m) (g.affineInput ct₁ ct₂)
    EncryptsBoolMod q (fun i => (s_in i : ZMod q)) B_out
      (lweKeySwitch b_ks ksk (sampleExtract
        ⟨0, negacyclicMonomial (2 * 2 ^ m - ct_ms.body.val) * testPoly (signLUT (2 ^ m) q)⟩))
      (g.eval b₁ b₂) := by
  let : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
  obtain ⟨e_out, hph, hbd⟩ := zero_mask_pbs_correct b_ks s_in ksk (signLUT (2 ^ m) q)
    isNegacyclicLUT_signLUT (g.affineInput ct₁ ct₂) mSlot μ_q tol hct
    ⟨0, by simpa only [Int.cast_zero, zero_mul, add_zero] using htol⟩ hflat
  exact ⟨e_out, by rwa [hval, ← Int.cast_add] at hph, hbd⟩

private theorem pow2_modSwitch_cast {m q n : ℕ} {μ_q : ℤ} {mSlot : ZMod (2 * 2 ^ m)} {tol : ℚ}
    {s_in : Fin n → ℤ} {f : ZMod (2 * 2 ^ m) → ZMod q}
    (htol : |(2 * ((2 ^ m : ℕ) : ℚ)) / q * μ_q - (mSlot.val : ℚ)| ≤ tol)
    (hflat : ∀ δ : ℤ, |(δ : ℚ)| ≤ tol + (1 / 2 + ∑ i : Fin n, |(s_in i : ℚ)|) →
      f (mSlot + (δ : ZMod (2 * 2 ^ m))) = f mSlot) :
    (∃ k : ℤ,
      |(2 * 2 ^ m : ℚ) / q * μ_q - ((mSlot.val : ℚ) + (k : ℚ) * (2 * 2 ^ m : ℚ))| ≤ tol) ∧
    (∀ δ : ℤ, |(δ : ℚ)| ≤ tol + (1 / 2 + ∑ i : Fin n, |(s_in i : ℚ)|) →
      f (mSlot + (δ : ZMod (2 * 2 ^ m))) = f mSlot) :=
  ⟨⟨0, by simpa only [Int.cast_zero, zero_mul, add_zero, Nat.cast_pow, Nat.cast_ofNat] using htol⟩,
    by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hflat⟩

private theorem exists_isLWEKSK_of_mem_support {d n q ℓ_ks B_lweks : ℕ} [NeZero q]
    {b_ks : ℕ} {s : Fin n → ZMod q} {S : Fin d → ZMod q}
    {kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ)}
    (hksk : ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_lweks : ℤ))
    {ksk : LWEKeySwitchKey d n q ℓ_ks}
    (hmem : ksk ∈ (lweKskLaw b_ks s S kskErrLaw).support) :
    ∃ e_ksk : Fin d → Fin ℓ_ks → ℤ,
      IsLWEKeySwitchKey b_ks s S ksk e_ksk ∧ ∀ j r, |e_ksk j r| ≤ (B_lweks : ℤ) := by
  supp_cases hmem [lweKskLaw] with ⟨a_ks, eks, heks, rfl⟩
  exact ⟨eks, fun j r => phase_lweEncrypt _ _ _, hksk eks heks⟩

section AutSection
variable {m q ℓ_g ℓ_ak ℓ_ks n : ℕ} [NeZero q] (b_g b_ak b_ks : ℕ)
  (sInLaw : PMF (Fin n → ℤ)) (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m))) (eInLaw : PMF ℤ)
  (bkErrLaw : PMF ((Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m)) ×
    (Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))))
  (akErrLaw : PMF ((Fin ℓ_ak → Negacyclic ℤ (2 ^ m)) × (Fin ℓ_ak → Negacyclic ℤ (2 ^ m))))
  (kskErrLaw : PMF (Fin (2 ^ m) → Fin ℓ_ks → ℤ))

/-- `BoolPBSEngine` for two-automorphism-key TFHE PBS (`autPBS`). -/
@[expose] noncomputable def autGatePBSEngine :
    let : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
    BoolPBSEngine (2 ^ m) n q (AutEvalKey m n q ℓ_g ℓ_ak ℓ_ks) (Fin n → ℤ) :=
  letI : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
  { secretCast := fun s i => (s i : ZMod q)
    pbs := fun ek f ct => autPBS b_g b_ak b_ks ek.abk ek.ksk f ct
    keyGen := do
      let s_in ← sInLaw
      let S ← sRLWELaw
      let ek ← autEvalKeyLaw b_g b_ak b_ks S s_in bkErrLaw akErrLaw kskErrLaw
      pure ⟨ek, s_in⟩
    eInLaw := eInLaw }

/-- Unbounded-depth Boolean-gate `ApproxHEScheme` for automorphic TFHE PBS. -/
@[expose] noncomputable def autGatePBSScheme :
    ApproxHEScheme Bool (LWECiphertext n q) (AutEvalKey m n q ℓ_g ℓ_ak ℓ_ks) (Fin n → ℤ)
      GateOp Bool :=
  letI : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
  (autGatePBSEngine b_g b_ak b_ks sInLaw sRLWELaw eInLaw bkErrLaw akErrLaw kskErrLaw).toScheme

/-- Fresh-encryption exact decryption correctness for `autGatePBSScheme`. -/
theorem autGatePBSScheme_dec_enc_eq {B_in : ℕ}
    (hin : ∀ e ∈ eInLaw.support, |e| ≤ (B_in : ℤ)) (hB : B_in < q / 8)
    (ek : AutEvalKey m n q ℓ_g ℓ_ak ℓ_ks) (s_in : Fin n → ℤ) (b : Bool) {ct : LWECiphertext n q}
    (hct : ct ∈ ((autGatePBSScheme b_g b_ak b_ks sInLaw sRLWELaw eInLaw bkErrLaw akErrLaw
      kskErrLaw).enc ek s_in b).support) :
    (autGatePBSScheme b_g b_ak b_ks sInLaw sRLWELaw eInLaw bkErrLaw akErrLaw kskErrLaw).dec
      s_in ct = PMF.pure b :=
  letI : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
  (autGatePBSEngine b_g b_ak b_ks sInLaw sRLWELaw eInLaw bkErrLaw akErrLaw kskErrLaw).dec_enc_eq
    hin hB ek s_in b hct

section AutSecurity
variable {B_in B_rgsw B_ak B_lweks : ℕ} (hq8 : 8 ∣ q)
  (hq_g : n ≠ 0 → q ≤ 2 ^ (ℓ_g * b_g)) (hq_ak : n ≠ 0 → q ≤ 2 ^ (ℓ_ak * b_ak))
  (hq_ks : n ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks)) (hin : ∀ e ∈ eInLaw.support, |e| ≤ (B_in : ℤ))
  (hbk : n ≠ 0 → ∀ err ∈ bkErrLaw.support, ∀ k j i,
    |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw)
  (hak : n ≠ 0 → ∀ err ∈ akErrLaw.support, ∀ j i,
    |(err.1 j).coeffs i| ≤ B_ak ∧ |(err.2 j).coeffs i| ≤ B_ak)
  (hksk : n ≠ 0 → ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_lweks : ℤ))
  (hmargin : ∀ s ∈ sInLaw.support, bootGateMarginOKInt (2 ^ m) q
    (max B_in (if n = 0 then 0 else
      autPBSNoiseBound m n b_g ℓ_g B_rgsw b_ak ℓ_ak B_ak b_ks ℓ_ks B_lweks))
    (1 / 2 + ∑ i : Fin n, |(s i : ℚ)|))
include hq8 hq_g hq_ak hq_ks hbk hak hksk hmargin

private theorem autGatePBS_valid :
    let : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
    let B_eff := max B_in (if n = 0 then 0 else
      autPBSNoiseBound m n b_g ℓ_g B_rgsw b_ak ℓ_ak B_ak b_ks ℓ_ks B_lweks)
    let E := autGatePBSEngine b_g b_ak b_ks sInLaw sRLWELaw eInLaw bkErrLaw akErrLaw kskErrLaw
    B_eff < q / 8 ∧
    ∀ kp ∈ E.keyGen.support, ∀ (g : BootBinGate) (ct₁ ct₂ : LWECiphertext n q) (b₁ b₂ : Bool),
      EncryptsBoolMod q (E.secretCast kp.sk) B_eff ct₁ b₁ →
      EncryptsBoolMod q (E.secretCast kp.sk) B_eff ct₂ b₂ →
      EncryptsBoolMod q (E.secretCast kp.sk) B_eff
        (E.pbs kp.pk (signLUT (2 ^ m) q) (g.affineInput ct₁ ct₂)) (g.eval b₁ b₂) := by
  let : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
  obtain ⟨s₀, hs₀⟩ := sInLaw.support_nonempty
  have hpad₀ : (0 : ℚ) ≤ 1 / 2 + ∑ i : Fin n, |(s₀ i : ℚ)| :=
    add_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hm : 1 ≤ m := one_le_of_marginOKInt_two_pow hpad₀ (hmargin s₀ hs₀)
  refine ⟨lt_q_div_eight_of_marginOKInt hq8 hpad₀ (hmargin s₀ hs₀), ?_⟩
  intro kp hkp g ct₁ ct₂ b₁ b₂ h₁ h₂
  supp_cases hkp [autGatePBSEngine] with ⟨s_in, hs_in, S, _, ek, hek, rfl⟩
  obtain ⟨μ_q, mSlot, tol, hct, htol, hflat, hval⟩ := boot_pbs_modSwitch hq8
    (add_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)) (hmargin s_in hs_in)
    g h₁ h₂
  obtain ⟨htol', hflat'⟩ := pow2_modSwitch_cast htol hflat
  cases n with
  | zero =>
    dsimp only [autGatePBSEngine]
    rw [autPBS_eq, Subsingleton.elim (lweModSwitchOdd (2 * 2 ^ m) _).mask Fin.elim0,
      autBlindRotate_zero_n]
    exact zero_mask_pbs_encryptsBoolMod hct htol hflat hval
  | succ n' =>
    have hn0 : n' + 1 ≠ 0 := Nat.succ_ne_zero n'
    simp only [autEvalKeyLaw, autBootKeyLaw, rgswVecLaw, supp_norm] at hek
    rcases hek with ⟨_, ⟨_, ⟨a₀, a₁, ebk, hebk, rfl⟩,
      a₅, a_neg, eak, heak, rfl⟩, ksk, hksk_s, rfl⟩
    obtain ⟨eks, hks_is, hks_bd⟩ := exists_isLWEKSK_of_mem_support (hksk hn0) hksk_s
    obtain ⟨e_out, hph, hbd⟩ := autPBS_correct hm b_g b_ak b_ks B_rgsw B_ak B_lweks
      (hq_g hn0) (hq_ak hn0) (hq_ks hn0) S s_in
      ⟨fun i => rgswEncrypt b_g S (negacyclicMonomial (s_in i : ZMod (2 * 2 ^ m)).val)
        (a₀ i) (a₁ i) (ebk.1 i) (ebk.2 i),
        kskEncrypt b_ak S (galoisAutomorph 5 odd_five S) a₅ eak.1,
        kskEncrypt b_ak S (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) S)
          a_neg eak.2⟩
      ebk.1 ebk.2 eak.1 eak.2
      ⟨fun i => isRGSW_rgswEncrypt b_g S _ (a₀ i) (a₁ i) _ _,
        isKSK_kskEncrypt b_ak S _ a₅ _, isKSK_kskEncrypt b_ak S _ a_neg _⟩
      (fun k j i => (hbk hn0 ebk hebk k j i).1) (fun k j i => (hbk hn0 ebk hebk k j i).2)
      (fun j i => (hak hn0 eak heak j i).1) (fun j i => (hak hn0 eak heak j i).2)
      ksk eks hks_is hks_bd
      (signLUT (2 ^ m) q) isNegacyclicLUT_signLUT (g.affineInput ct₁ ct₂) mSlot μ_q tol hct
      htol' hflat'
    rw [hval, ← Int.cast_add] at hph
    exact ⟨e_out, hph, hbd.trans (Nat.cast_le.mpr (by
      simp only [hn0, ↓reduceIte]
      exact le_max_right _ _))⟩

include hin

/-- Exact (`δ = 0`) unbounded-depth `IND-CPA^D` game equality with passive `IND-CPA` for
`autGatePBSScheme` (all key and gadget premises guarded on `n ≠ 0 →`). -/
theorem indCPADRealGame_autGatePBSScheme_eq_indCPAGame (b : Bool)
    (A : INDCPADAdversary Bool (LWECiphertext n q) (AutEvalKey m n q ℓ_g ℓ_ak ℓ_ks) GateOp Bool) :
    let S := autGatePBSScheme b_g b_ak b_ks sInLaw sRLWELaw eInLaw bkErrLaw akErrLaw kskErrLaw
    indCPADRealGame S b A =
      indCPAGame S b (toPassiveAdversary evalGatePlain (fun _ m => pure m) A) :=
  letI : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
  let hv := autGatePBS_valid b_g b_ak b_ks sInLaw sRLWELaw eInLaw bkErrLaw akErrLaw
    kskErrLaw hq8 hq_g hq_ak hq_ks hbk hak hksk hmargin
  (autGatePBSEngine b_g b_ak b_ks sInLaw sRLWELaw eInLaw bkErrLaw akErrLaw
    kskErrLaw).indCPADRealGame_eq_indCPAGame hin (le_max_left _ _) hv.1 hv.2 b A

/-- Exact two-world `IND-CPA^D`-to-passive-`IND-CPA` advantage equality for `autGatePBSScheme`. -/
theorem indCPADAdvantage_autGatePBSScheme_eq_indCPAAdvantage
    (A : INDCPADAdversary Bool (LWECiphertext n q) (AutEvalKey m n q ℓ_g ℓ_ak ℓ_ks) GateOp Bool) :
    let S := autGatePBSScheme b_g b_ak b_ks sInLaw sRLWELaw eInLaw bkErrLaw akErrLaw kskErrLaw
    indCPADAdvantage S A =
      indCPAAdvantage S (toPassiveAdversary evalGatePlain (fun _ m => pure m) A) :=
  letI : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
  let hv := autGatePBS_valid b_g b_ak b_ks sInLaw sRLWELaw eInLaw bkErrLaw akErrLaw
    kskErrLaw hq8 hq_g hq_ak hq_ks hbk hak hksk hmargin
  (autGatePBSEngine b_g b_ak b_ks sInLaw sRLWELaw eInLaw bkErrLaw akErrLaw
    kskErrLaw).indCPADAdvantage_eq_indCPAAdvantage hin (le_max_left _ _) hv.1 hv.2 A

/-- Exact random-bit `IND-CPA^D` guessing-advantage equality for `autGatePBSScheme`. -/
theorem indCPADGuessAdvantage_autGatePBSScheme_eq_sim
    (A : INDCPADAdversary Bool (LWECiphertext n q) (AutEvalKey m n q ℓ_g ℓ_ak ℓ_ks) GateOp Bool) :
    let S := autGatePBSScheme b_g b_ak b_ks sInLaw sRLWELaw eInLaw bkErrLaw akErrLaw kskErrLaw
    Game.guessingAdvantage (indCPADGuessGame S A) =
      Game.guessingAdvantage (indCPADSimGuessGame S (fun _ b => PMF.pure b) A) :=
  letI : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
  let hv := autGatePBS_valid b_g b_ak b_ks sInLaw sRLWELaw eInLaw bkErrLaw akErrLaw
    kskErrLaw hq8 hq_g hq_ak hq_ks hbk hak hksk hmargin
  (autGatePBSEngine b_g b_ak b_ks sInLaw sRLWELaw eInLaw bkErrLaw akErrLaw
    kskErrLaw).indCPADGuessAdvantage_eq_sim hin (le_max_left _ _) hv.1 hv.2 A

end AutSecurity
end AutSection

/-! ### 3. Windowed Automorphic TFHE PBS (`windowedAutGatePBSScheme`) -/

/-- Evaluation key bundle for windowed automorphic TFHE PBS. -/
@[ext] structure WindowedAutEvalKey (w m n q ℓ_g ℓ_ak ℓ_ks : ℕ) where
  /-- Windowed automorphic bootstrapping key (`n` RGSW keys, `w` power-of-5 keys, `akNeg`). -/
  wbk : WindowedAutBootKey w m q ℓ_g ℓ_ak n
  /-- LWE key-switching key from the RLWE secret coefficients to the input LWE secret. -/
  ksk : LWEKeySwitchKey (2 ^ m) n q ℓ_ks

section WindowedAutSection
variable {w m q ℓ_g ℓ_ks n : ℕ} [NeZero q] (ℓ_ak b_g b_ak b_ks : ℕ)
  (sInLaw : PMF (Fin n → ℤ)) (sRLWELaw : PMF (Negacyclic (ZMod q) (2 ^ m))) (eInLaw : PMF ℤ)
  (bkErrLaw : PMF ((Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m)) ×
    (Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))))
  (akErrLaw : Fin w → PMF (Negacyclic ℤ (2 ^ m))) (akNegErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
  (kskErrLaw : PMF (Fin (2 ^ m) → Fin ℓ_ks → ℤ))

/-- `BoolPBSEngine` for windowed automorphic TFHE PBS (`windowedAutPBS`). -/
@[expose] noncomputable def windowedAutGatePBSEngine :
    let : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
    BoolPBSEngine (2 ^ m) n q (WindowedAutEvalKey w m n q ℓ_g ℓ_ak ℓ_ks) (Fin n → ℤ) :=
  letI : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
  { secretCast := fun s i => (s i : ZMod q)
    pbs := fun ek f ct => windowedAutPBS b_g b_ak b_ks ek.wbk ek.ksk f ct
    keyGen := do
      let s_in ← sInLaw
      let S ← sRLWELaw
      let wbk ← windowedAutBootKeyLaw ℓ_ak b_g b_ak S s_in bkErrLaw akErrLaw akNegErrLaw
      let ksk ← lweKskLaw b_ks (fun i => (s_in i : ZMod q)) S.coeffs kskErrLaw
      pure ⟨⟨wbk, ksk⟩, s_in⟩
    eInLaw := eInLaw }

/-- Unbounded-depth Boolean-gate `ApproxHEScheme` for windowed automorphic TFHE PBS. -/
@[expose] noncomputable def windowedAutGatePBSScheme :
    ApproxHEScheme Bool (LWECiphertext n q) (WindowedAutEvalKey w m n q ℓ_g ℓ_ak ℓ_ks)
      (Fin n → ℤ) GateOp Bool :=
  letI : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
  (windowedAutGatePBSEngine ℓ_ak b_g b_ak b_ks sInLaw sRLWELaw eInLaw bkErrLaw akErrLaw akNegErrLaw
    kskErrLaw).toScheme

/-- Fresh-encryption exact decryption correctness for `windowedAutGatePBSScheme`. -/
theorem windowedAutGatePBSScheme_dec_enc_eq {B_in : ℕ}
    (hin : ∀ e ∈ eInLaw.support, |e| ≤ (B_in : ℤ)) (hB : B_in < q / 8)
    (ek : WindowedAutEvalKey w m n q ℓ_g ℓ_ak ℓ_ks) (s_in : Fin n → ℤ) (b : Bool)
    {ct : LWECiphertext n q}
    (hct : ct ∈ ((windowedAutGatePBSScheme ℓ_ak b_g b_ak b_ks sInLaw sRLWELaw eInLaw bkErrLaw
      akErrLaw akNegErrLaw kskErrLaw).enc ek s_in b).support) :
    (windowedAutGatePBSScheme ℓ_ak b_g b_ak b_ks sInLaw sRLWELaw eInLaw bkErrLaw akErrLaw
      akNegErrLaw kskErrLaw).dec s_in ct = PMF.pure b :=
  letI : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
  (windowedAutGatePBSEngine ℓ_ak b_g b_ak b_ks sInLaw sRLWELaw eInLaw bkErrLaw akErrLaw akNegErrLaw
    kskErrLaw).dec_enc_eq hin hB ek s_in b hct

section WindowedAutSecurity
variable {B_in B_rgsw B_ak B_lweks : ℕ} (hw : n ≠ 0 → 1 ≤ w) (hq8 : 8 ∣ q)
  (hq_g : n ≠ 0 → q ≤ 2 ^ (ℓ_g * b_g)) (hq_ak : n ≠ 0 → q ≤ 2 ^ (ℓ_ak * b_ak))
  (hq_ks : n ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks)) (hin : ∀ e ∈ eInLaw.support, |e| ≤ (B_in : ℤ))
  (hbk : n ≠ 0 → ∀ err ∈ bkErrLaw.support, ∀ k j i,
    |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw)
  (hak : n ≠ 0 → ∀ r : Fin w, ∀ err ∈ (akErrLaw r).support, ∀ i, |err.coeffs i| ≤ B_ak)
  (hneg : n ≠ 0 → ∀ err ∈ akNegErrLaw.support, ∀ i, |err.coeffs i| ≤ B_ak)
  (hksk : n ≠ 0 → ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_lweks : ℤ))
  (hmargin : ∀ s ∈ sInLaw.support, bootGateMarginOKInt (2 ^ m) q
    (max B_in (if n = 0 then 0 else
      windowedAutPBSNoiseBound w m n b_g ℓ_g B_rgsw b_ak ℓ_ak B_ak b_ks ℓ_ks B_lweks))
    (1 / 2 + ∑ i : Fin n, |(s i : ℚ)|))
include hw hq8 hq_g hq_ak hq_ks hbk hak hneg hksk hmargin

private theorem windowedAutGatePBS_valid :
    let : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
    let B_eff := max B_in (if n = 0 then 0 else
      windowedAutPBSNoiseBound w m n b_g ℓ_g B_rgsw b_ak ℓ_ak B_ak b_ks ℓ_ks B_lweks)
    let E := windowedAutGatePBSEngine ℓ_ak b_g b_ak b_ks sInLaw sRLWELaw eInLaw bkErrLaw akErrLaw
      akNegErrLaw kskErrLaw
    B_eff < q / 8 ∧
    ∀ kp ∈ E.keyGen.support, ∀ (g : BootBinGate) (ct₁ ct₂ : LWECiphertext n q) (b₁ b₂ : Bool),
      EncryptsBoolMod q (E.secretCast kp.sk) B_eff ct₁ b₁ →
      EncryptsBoolMod q (E.secretCast kp.sk) B_eff ct₂ b₂ →
      EncryptsBoolMod q (E.secretCast kp.sk) B_eff
        (E.pbs kp.pk (signLUT (2 ^ m) q) (g.affineInput ct₁ ct₂)) (g.eval b₁ b₂) := by
  let : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
  obtain ⟨s₀, hs₀⟩ := sInLaw.support_nonempty
  have hpad₀ : (0 : ℚ) ≤ 1 / 2 + ∑ i : Fin n, |(s₀ i : ℚ)| :=
    add_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hm : 1 ≤ m := one_le_of_marginOKInt_two_pow hpad₀ (hmargin s₀ hs₀)
  refine ⟨lt_q_div_eight_of_marginOKInt hq8 hpad₀ (hmargin s₀ hs₀), ?_⟩
  intro kp hkp g ct₁ ct₂ b₁ b₂ h₁ h₂
  simp only [windowedAutGatePBSEngine, windowedAutBootKeyLaw, rgswVecLaw, supp_norm] at hkp
  rcases hkp with ⟨s_in, hs_in, S, _, wbk, ⟨_, ⟨a₀, a₁, ebk, hebk, rfl⟩,
    ak, hak_s, akNeg, hneg_s, rfl⟩, ksk, hksk_s, rfl⟩
  obtain ⟨μ_q, mSlot, tol, hct, htol, hflat, hval⟩ := boot_pbs_modSwitch hq8
    (add_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)) (hmargin s_in hs_in)
    g h₁ h₂
  obtain ⟨htol', hflat'⟩ := pow2_modSwitch_cast htol hflat
  cases n with
  | zero =>
    dsimp only [windowedAutGatePBSEngine]
    have hact (t : ℕ → ZMod (2 * 2 ^ m)) (a' : Fin 0 → ZMod (2 * 2 ^ m)) :
        activeIndices a' t = [] := by simp [activeIndices]
    rw [windowedAutPBS_eq]
    simp only [windowedAutBlindRotate_eq, hact, Ciphertext.mulConst, mul_zero]
    exact zero_mask_pbs_encryptsBoolMod hct htol hflat hval
  | succ n' =>
    have hn0 : n' + 1 ≠ 0 := Nat.succ_ne_zero n'
    obtain ⟨eks, hks_is, hks_bd⟩ := exists_isLWEKSK_of_mem_support (hksk hn0) hksk_s
    have haks : ∀ r : Fin w, ∃ e_r : Fin ℓ_ak → Negacyclic ℤ (2 ^ m),
        IsKSK b_ak S (galoisAutomorph (5 ^ (r.val + 1)) odd_five.pow S) (ak r) e_r ∧
        ∀ j i, |(e_r j).coeffs i| ≤ B_ak := fun r => by
      obtain ⟨e_r, he_r, hmem⟩ := exists_isKSK_of_mem_support_kskLaw
        ((Probability.PMF.mem_support_pi_iff _ _).mp hak_s r)
      exact ⟨e_r, he_r, fun j i => hak hn0 r (e_r j) (hmem j) i⟩
    choose e_ak he_ak_is he_ak_bd using haks
    obtain ⟨e_neg, he_neg_is, he_neg_mem⟩ := exists_isKSK_of_mem_support_kskLaw hneg_s
    obtain ⟨e_out, hph, hbd⟩ := windowedAutPBS_correct hm (hw hn0) b_g b_ak b_ks
      B_rgsw B_ak B_lweks (hq_g hn0) (hq_ak hn0) (hq_ks hn0) S s_in
      ⟨fun i => rgswEncrypt b_g S (negacyclicMonomial (s_in i : ZMod (2 * 2 ^ m)).val)
        (a₀ i) (a₁ i) (ebk.1 i) (ebk.2 i), ak, akNeg⟩
      ebk.1 ebk.2 e_ak e_neg
      ⟨fun i => isRGSW_rgswEncrypt b_g S _ (a₀ i) (a₁ i) _ _, he_ak_is, he_neg_is⟩
      (fun k j i => (hbk hn0 ebk hebk k j i).1) (fun k j i => (hbk hn0 ebk hebk k j i).2)
      he_ak_bd (fun j i => hneg hn0 (e_neg j) (he_neg_mem j) i)
      ksk eks hks_is hks_bd
      (signLUT (2 ^ m) q) isNegacyclicLUT_signLUT (g.affineInput ct₁ ct₂) mSlot μ_q tol hct
      htol' hflat'
    rw [hval, ← Int.cast_add] at hph
    exact ⟨e_out, hph, hbd.trans (Nat.cast_le.mpr (by
      simp only [hn0, ↓reduceIte]
      exact le_max_right _ _))⟩

include hin

/-- Exact (`δ = 0`) unbounded-depth `IND-CPA^D` game equality with passive `IND-CPA` for
`windowedAutGatePBSScheme` (key, gadget, and `1 ≤ w` premises guarded on `n ≠ 0 →`). -/
theorem indCPADRealGame_windowedAutGatePBSScheme_eq_indCPAGame (b : Bool)
    (A : INDCPADAdversary Bool (LWECiphertext n q) (WindowedAutEvalKey w m n q ℓ_g ℓ_ak ℓ_ks)
      GateOp Bool) :
    let S := windowedAutGatePBSScheme ℓ_ak b_g b_ak b_ks sInLaw sRLWELaw eInLaw bkErrLaw akErrLaw
      akNegErrLaw kskErrLaw
    indCPADRealGame S b A =
      indCPAGame S b (toPassiveAdversary evalGatePlain (fun _ m => pure m) A) :=
  letI : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
  let hv := windowedAutGatePBS_valid ℓ_ak b_g b_ak b_ks sInLaw sRLWELaw eInLaw bkErrLaw
    akErrLaw akNegErrLaw kskErrLaw hw hq8 hq_g hq_ak hq_ks hbk hak hneg hksk hmargin
  (windowedAutGatePBSEngine ℓ_ak b_g b_ak b_ks sInLaw sRLWELaw eInLaw bkErrLaw akErrLaw
    akNegErrLaw kskErrLaw).indCPADRealGame_eq_indCPAGame hin (le_max_left _ _) hv.1 hv.2 b A

/-- Exact two-world `IND-CPA^D`-to-passive-`IND-CPA` advantage equality for
`windowedAutGatePBSScheme`. -/
theorem indCPADAdvantage_windowedAutGatePBSScheme_eq_indCPAAdvantage
    (A : INDCPADAdversary Bool (LWECiphertext n q) (WindowedAutEvalKey w m n q ℓ_g ℓ_ak ℓ_ks)
      GateOp Bool) :
    let S := windowedAutGatePBSScheme ℓ_ak b_g b_ak b_ks sInLaw sRLWELaw eInLaw bkErrLaw akErrLaw
      akNegErrLaw kskErrLaw
    indCPADAdvantage S A =
      indCPAAdvantage S (toPassiveAdversary evalGatePlain (fun _ m => pure m) A) :=
  letI : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
  let hv := windowedAutGatePBS_valid ℓ_ak b_g b_ak b_ks sInLaw sRLWELaw eInLaw bkErrLaw
    akErrLaw akNegErrLaw kskErrLaw hw hq8 hq_g hq_ak hq_ks hbk hak hneg hksk hmargin
  (windowedAutGatePBSEngine ℓ_ak b_g b_ak b_ks sInLaw sRLWELaw eInLaw bkErrLaw akErrLaw
    akNegErrLaw kskErrLaw).indCPADAdvantage_eq_indCPAAdvantage hin (le_max_left _ _) hv.1 hv.2 A

/-- Exact random-bit `IND-CPA^D` guessing-advantage equality for `windowedAutGatePBSScheme`. -/
theorem indCPADGuessAdvantage_windowedAutGatePBSScheme_eq_sim
    (A : INDCPADAdversary Bool (LWECiphertext n q) (WindowedAutEvalKey w m n q ℓ_g ℓ_ak ℓ_ks)
      GateOp Bool) :
    let S := windowedAutGatePBSScheme ℓ_ak b_g b_ak b_ks sInLaw sRLWELaw eInLaw bkErrLaw akErrLaw
      akNegErrLaw kskErrLaw
    Game.guessingAdvantage (indCPADGuessGame S A) =
      Game.guessingAdvantage (indCPADSimGuessGame S (fun _ b => PMF.pure b) A) :=
  letI : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
  let hv := windowedAutGatePBS_valid ℓ_ak b_g b_ak b_ks sInLaw sRLWELaw eInLaw bkErrLaw
    akErrLaw akNegErrLaw kskErrLaw hw hq8 hq_g hq_ak hq_ks hbk hak hneg hksk hmargin
  (windowedAutGatePBSEngine ℓ_ak b_g b_ak b_ks sInLaw sRLWELaw eInLaw bkErrLaw akErrLaw
    akNegErrLaw kskErrLaw).indCPADGuessAdvantage_eq_sim hin (le_max_left _ _) hv.1 hv.2 A

end WindowedAutSecurity
end WindowedAutSection

/-! ### 4. Multi-Bit TFHE PBS (`multiBitGatePBSScheme`) -/

/-- Evaluation key bundle for `β`-bit grouped multi-bit TFHE PBS. -/
@[ext] structure MultiBitEvalKey (d q ℓ ℓ_ks k β : ℕ) where
  /-- One-hot indicator RGSW keys for each group `g : Fin k` and bit pattern `v : Fin β → Bool`. -/
  bk : Fin k → (Fin β → Bool) → RGSWCiphertext d q ℓ
  /-- LWE key-switching key from the RLWE secret coefficients to the binary input LWE secret. -/
  ksk : LWEKeySwitchKey d (k * β) q ℓ_ks

section MultiBitSection
variable {d q ℓ ℓ_ks k β : ℕ} [NeZero d] [NeZero q] (b_g b_ks : ℕ)
  (sInLaw : PMF (Fin (k * β) → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d)) (eInLaw : PMF ℤ)
  (bkErrLaw : Fin k → (Fin β → Bool) →
    PMF ((Fin ℓ → Negacyclic ℤ d) × (Fin ℓ → Negacyclic ℤ d)))
  (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))

/-- `BoolPBSEngine` for multi-bit TFHE PBS (`multiBitPBS`). -/
@[expose] noncomputable def multiBitGatePBSEngine :
    BoolPBSEngine d (k * β) q (MultiBitEvalKey d q ℓ ℓ_ks k β) (Fin (k * β) → ℤ) where
  secretCast := fun s i => (s i : ZMod q)
  pbs ek f ct := multiBitPBS b_g b_ks ek.bk ek.ksk f ct
  keyGen := do
    let s_b ← sInLaw
    let S ← sRLWELaw
    let bk ← multiBitBootKeyLaw b_g S s_b bkErrLaw
    let ksk ← lweKskLaw b_ks (binarySecret q s_b) S.coeffs kskErrLaw
    pure ⟨⟨bk, ksk⟩, fun i => if s_b i then 1 else 0⟩
  eInLaw := eInLaw

/-- Unbounded-depth Boolean-gate `ApproxHEScheme` for multi-bit TFHE PBS. -/
@[expose] noncomputable def multiBitGatePBSScheme :
    ApproxHEScheme Bool (LWECiphertext (k * β) q) (MultiBitEvalKey d q ℓ ℓ_ks k β)
      (Fin (k * β) → ℤ) GateOp Bool :=
  (multiBitGatePBSEngine b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw).toScheme

/-- Fresh-encryption exact decryption correctness for `multiBitGatePBSScheme`. -/
theorem multiBitGatePBSScheme_dec_enc_eq {B_in : ℕ}
    (hin : ∀ e ∈ eInLaw.support, |e| ≤ (B_in : ℤ)) (hB : B_in < q / 8)
    (ek : MultiBitEvalKey d q ℓ ℓ_ks k β) (s_in : Fin (k * β) → ℤ) (b : Bool)
    {ct : LWECiphertext (k * β) q}
    (hct : ct ∈ ((multiBitGatePBSScheme b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw).enc
      ek s_in b).support) :
    (multiBitGatePBSScheme b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw).dec s_in ct =
      PMF.pure b :=
  (multiBitGatePBSEngine b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw).dec_enc_eq
    hin hB ek s_in b hct

section MultiBitSecurity
variable {B_in B_rgsw B_lweks : ℕ} (hq8 : 8 ∣ q)
  (hq_g : k ≠ 0 → q ≤ 2 ^ (ℓ * b_g)) (hq_ks : k ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
  (hin : ∀ e ∈ eInLaw.support, |e| ≤ (B_in : ℤ))
  (hbk : k ≠ 0 → ∀ (g : Fin k) (v : Fin β → Bool), ∀ err ∈ (bkErrLaw g v).support, ∀ j i,
    |(err.1 j).coeffs i| ≤ B_rgsw ∧ |(err.2 j).coeffs i| ≤ B_rgsw)
  (hksk : k ≠ 0 → ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_lweks : ℤ))
  (hmargin : ∀ s ∈ sInLaw.support, bootGateMarginOKInt d q
    (max B_in (if k = 0 then 0 else
      pbsNoiseBound k d b_g ℓ (2 ^ β * B_rgsw) b_ks ℓ_ks B_lweks))
    ((1 + (BitString.weight s : ℚ)) / 2))
include hq8 hq_g hq_ks hbk hksk hmargin

private theorem multiBitGatePBS_valid :
    let B_eff := max B_in (if k = 0 then 0 else
      pbsNoiseBound k d b_g ℓ (2 ^ β * B_rgsw) b_ks ℓ_ks B_lweks)
    let E := multiBitGatePBSEngine b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw
    B_eff < q / 8 ∧
    ∀ kp ∈ E.keyGen.support, ∀ (op : BootBinGate) (ct₁ ct₂ : LWECiphertext (k * β) q)
      (b₁ b₂ : Bool), EncryptsBoolMod q (E.secretCast kp.sk) B_eff ct₁ b₁ →
      EncryptsBoolMod q (E.secretCast kp.sk) B_eff ct₂ b₂ →
      EncryptsBoolMod q (E.secretCast kp.sk) B_eff
        (E.pbs kp.pk (signLUT d q) (op.affineInput ct₁ ct₂)) (op.eval b₁ b₂) := by
  obtain ⟨s₀, hs₀⟩ := sInLaw.support_nonempty
  refine ⟨lt_q_div_eight_of_marginOKInt hq8 (by positivity) (hmargin s₀ hs₀), ?_⟩
  intro kp hkp op ct₁ ct₂ b₁ b₂ h₁ h₂
  supp_cases hkp [multiBitGatePBSEngine] with ⟨s_b, hs_b, S, _, bk, hbk_s, ksk, hksk_s, rfl⟩
  have hsec : (fun i => Int.cast (R := ZMod q) (if s_b i then 1 else 0)) = binarySecret q s_b :=
    funext fun i => by cases h : s_b i <;> simp [binarySecret, h]
  obtain ⟨μ_q, mSlot, tol, hct, htol, hflat, hval⟩ := boot_pbs_modSwitch hq8
    (by positivity) (hmargin s_b hs_b) op h₁ h₂
  cases k with
  | zero =>
    have : NeZero (2 * d) := ⟨by
      have := NeZero.pos d
      omega⟩
    dsimp only [multiBitGatePBSEngine]
    rw [multiBitPBS_eq, multiBitBlindRotate_eq, multiBitBlindRotateAcc_eq]
    simp only [Fin.foldl_zero, Ciphertext.mulConst, mul_zero, materializeCiphertext_eq,
      zero_mask_lweKeySwitch_eq, materializeLWECt_eq]
    obtain ⟨μ_ms, hms_ph, hms_bd⟩ := phase_lweModSwitch_int_error_le (NeZero.pos q) (q' := 2 * d)
      (fun i => if s_b i then 1 else 0) (op.affineInput ct₁ ct₂) μ_q hct
    have hbody : (lweModSwitch (2 * d) (op.affineInput ct₁ ct₂)).body = (μ_ms : ZMod (2 * d)) := by
      simpa [LWECiphertext.phase, dotProduct] using hms_ph
    have hwt0 : BitString.weight s_b = 0 := by simp [BitString.weight]
    have hsum0 : ∑ i : Fin (0 * β), (if s_b i = true then (1 : ℤ) else 0).natAbs = 0 :=
      Finset.sum_eq_zero fun i _ => absurd i.isLt (by omega)
    rw [hsum0] at hms_bd
    obtain ⟨δ, hδ, hwrap⟩ := exists_offset_mod_eq μ_ms mSlot ((2 * d : ℚ) / q * μ_q) tol
      ((1 + (BitString.weight s_b : ℚ)) / 2)
      (by simpa only [hwt0, Nat.cast_mul, Nat.cast_ofNat] using hms_bd)
      ⟨0, by simpa only [Int.cast_zero, zero_mul, add_zero] using htol⟩
    exact ⟨0, by simp [LWECiphertext.phase, coeffs_zero_negacyclicMonomial_mul_testPoly _
      isNegacyclicLUT_signLUT, hbody, hwrap, hflat δ hδ, hval], by simp⟩
  | succ k' =>
    have hk0 : k' + 1 ≠ 0 := Nat.succ_ne_zero k'
    obtain ⟨eks, hks_is, hks_bd⟩ := exists_isLWEKSK_of_mem_support (hksk hk0) hksk_s
    have hkeys : ∀ (g : Fin (k' + 1)) (v : Fin β → Bool),
        ∃ e₀ e₁ : Fin ℓ → Negacyclic ℤ d,
          IsRGSW b_g S (if BitString.block s_b g = v then 1 else 0) (bk g v) e₀ e₁ ∧
          (∀ j i, |(e₀ j).coeffs i| ≤ B_rgsw) ∧ (∀ j i, |(e₁ j).coeffs i| ≤ B_rgsw) := by
      intro g v
      have hg := (Probability.PMF.mem_support_piFin_iff _ _).mp hbk_s g
      have hv := (Probability.PMF.mem_support_piFintype_iff _ _).mp hg v
      supp_cases hv with ⟨a₀, a₁, err, herr, hbk_eq⟩
      rw [hbk_eq]
      exact ⟨err.1, err.2, isRGSW_rgswEncrypt b_g S _ a₀ a₁ _ _,
        fun j i => (hbk hk0 g v err herr j i).1, fun j i => (hbk hk0 g v err herr j i).2⟩
    choose e₀ e₁ hrgsw he₀ he₁ using hkeys
    obtain ⟨e_out, hph, hbd⟩ := multiBitPBS_correct b_g b_ks B_rgsw B_lweks hq_g (hq_ks hk0)
      S s_b bk e₀ e₁ hrgsw he₀ he₁ ksk eks hks_is hks_bd
      (signLUT d q) isNegacyclicLUT_signLUT (op.affineInput ct₁ ct₂) mSlot μ_q tol
      (by
        dsimp only at hct
        rwa [hsec] at hct) htol hflat
    dsimp only [multiBitGatePBSEngine]
    rw [hval, ← Int.cast_add] at hph
    exact ⟨e_out, by rwa [← hsec] at hph,
      hbd.trans (Nat.cast_le.mpr (by
        simp only [hk0, ↓reduceIte]
        exact le_max_right _ _))⟩

include hin

/-- Exact (`δ = 0`) unbounded-depth `IND-CPA^D` game equality with passive `IND-CPA` for
`multiBitGatePBSScheme` (all key and gadget premises guarded on `k ≠ 0 →`). -/
theorem indCPADRealGame_multiBitGatePBSScheme_eq_indCPAGame (b : Bool)
    (A : INDCPADAdversary Bool (LWECiphertext (k * β) q) (MultiBitEvalKey d q ℓ ℓ_ks k β)
      GateOp Bool) :
    let S := multiBitGatePBSScheme b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw
    indCPADRealGame S b A =
      indCPAGame S b (toPassiveAdversary evalGatePlain (fun _ m => pure m) A) :=
  let hv := multiBitGatePBS_valid b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw
    hq8 hq_g hq_ks hbk hksk hmargin
  (multiBitGatePBSEngine b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw
    kskErrLaw).indCPADRealGame_eq_indCPAGame hin (le_max_left _ _) hv.1 hv.2 b A

/-- Exact two-world `IND-CPA^D`-to-passive-`IND-CPA` advantage equality for
`multiBitGatePBSScheme`. -/
theorem indCPADAdvantage_multiBitGatePBSScheme_eq_indCPAAdvantage
    (A : INDCPADAdversary Bool (LWECiphertext (k * β) q) (MultiBitEvalKey d q ℓ ℓ_ks k β)
      GateOp Bool) :
    let S := multiBitGatePBSScheme b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw
    indCPADAdvantage S A =
      indCPAAdvantage S (toPassiveAdversary evalGatePlain (fun _ m => pure m) A) :=
  let hv := multiBitGatePBS_valid b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw
    hq8 hq_g hq_ks hbk hksk hmargin
  (multiBitGatePBSEngine b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw
    kskErrLaw).indCPADAdvantage_eq_indCPAAdvantage hin (le_max_left _ _) hv.1 hv.2 A

/-- Exact random-bit `IND-CPA^D` guessing-advantage equality for `multiBitGatePBSScheme`. -/
theorem indCPADGuessAdvantage_multiBitGatePBSScheme_eq_sim
    (A : INDCPADAdversary Bool (LWECiphertext (k * β) q) (MultiBitEvalKey d q ℓ ℓ_ks k β)
      GateOp Bool) :
    let S := multiBitGatePBSScheme b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw
    Game.guessingAdvantage (indCPADGuessGame S A) =
      Game.guessingAdvantage (indCPADSimGuessGame S (fun _ b => PMF.pure b) A) :=
  let hv := multiBitGatePBS_valid b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw
    hq8 hq_g hq_ks hbk hksk hmargin
  (multiBitGatePBSEngine b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw
    kskErrLaw).indCPADGuessAdvantage_eq_sim hin (le_max_left _ _) hv.1 hv.2 A

end MultiBitSecurity
end MultiBitSection

/-! ### 5. FHEW/AP Blind-Rotation PBS (`apGatePBSScheme`) -/

/-- Evaluation key bundle for FHEW/AP base-`B_r` `r`-digit programmable bootstrapping. -/
@[ext] structure APEvalKey (n d q ℓ_br ℓ_ks B_r r : ℕ) where
  /-- Base-`B_r` `r`-digit AP/FHEW bootstrapping key. -/
  bk : APBootKey n d q ℓ_br B_r r
  /-- LWE key-switching key from the RLWE secret coefficients to the integer input LWE secret. -/
  ksk : LWEKeySwitchKey d n q ℓ_ks

section APSection
variable {n d q ℓ_br ℓ_ks B_r r : ℕ} [NeZero d] [NeZero q] (b_g b_ks : ℕ)
  (sInLaw : PMF (Fin n → ℤ)) (sRLWELaw : PMF (Negacyclic (ZMod q) d)) (eInLaw : PMF ℤ)
  (bkErrLaw : Fin n → Fin r → Fin (B_r - 1) →
    PMF ((Fin ℓ_br → Negacyclic ℤ d) × (Fin ℓ_br → Negacyclic ℤ d)))
  (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))

/-- `BoolPBSEngine` for FHEW/AP blind-rotation PBS (`apPBS`). -/
@[expose] noncomputable def apGatePBSEngine :
    BoolPBSEngine d n q (APEvalKey n d q ℓ_br ℓ_ks B_r r) (Fin n → ℤ) where
  secretCast := fun s i => (s i : ZMod q)
  pbs ek f ct := apPBS b_g b_ks ek.bk ek.ksk f ct
  keyGen := do
    let s_in ← sInLaw
    let S ← sRLWELaw
    let bk ← apBootKeyLaw b_g S (fun i => (s_in i : ZMod (2 * d))) bkErrLaw
    let ksk ← lweKskLaw b_ks (fun i => (s_in i : ZMod q)) S.coeffs kskErrLaw
    pure ⟨⟨bk, ksk⟩, s_in⟩
  eInLaw := eInLaw

/-- Unbounded-depth Boolean-gate `ApproxHEScheme` for FHEW/AP blind-rotation PBS. -/
@[expose] noncomputable def apGatePBSScheme :
    ApproxHEScheme Bool (LWECiphertext n q) (APEvalKey n d q ℓ_br ℓ_ks B_r r) (Fin n → ℤ)
      GateOp Bool :=
  (apGatePBSEngine b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw).toScheme

/-- Fresh-encryption exact decryption correctness for `apGatePBSScheme`. -/
theorem apGatePBSScheme_dec_enc_eq {B_in : ℕ}
    (hin : ∀ e ∈ eInLaw.support, |e| ≤ (B_in : ℤ)) (hB : B_in < q / 8)
    (ek : APEvalKey n d q ℓ_br ℓ_ks B_r r) (s_in : Fin n → ℤ) (b : Bool)
    {ct : LWECiphertext n q}
    (hct : ct ∈ ((apGatePBSScheme b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw).enc
      ek s_in b).support) :
    (apGatePBSScheme b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw).dec s_in ct =
      PMF.pure b :=
  (apGatePBSEngine b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw).dec_enc_eq
    hin hB ek s_in b hct

section APSecurity
variable {B_in B_rgsw B_lweks : ℕ} (hq8 : 8 ∣ q) (hpow : n ≠ 0 → 2 * d ≤ B_r ^ r)
  (hq_g : n ≠ 0 → q ≤ 2 ^ (ℓ_br * b_g)) (hq_ks : n ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
  (hin : ∀ e ∈ eInLaw.support, |e| ≤ (B_in : ℤ))
  (hbk : n ≠ 0 → ∀ (i : Fin n) (j : Fin r) (u : Fin (B_r - 1)),
    ∀ err ∈ (bkErrLaw i j u).support, ∀ c idx,
      |(err.1 c).coeffs idx| ≤ B_rgsw ∧ |(err.2 c).coeffs idx| ≤ B_rgsw)
  (hksk : n ≠ 0 → ∀ err ∈ kskErrLaw.support, ∀ j c, |err j c| ≤ (B_lweks : ℤ))
  (hmargin : ∀ s ∈ sInLaw.support, bootGateMarginOKInt d q
    (max B_in (apPBSNoiseBound (n * r) d b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks))
    ((1 + ((∑ i : Fin n, (s i).natAbs : ℕ) : ℚ)) / 2))
include hq8 hpow hq_g hq_ks hbk hksk hmargin

private theorem apGatePBS_valid :
    let B_eff := max B_in (apPBSNoiseBound (n * r) d b_g ℓ_br B_rgsw b_ks ℓ_ks B_lweks)
    let E := apGatePBSEngine b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw
    B_eff < q / 8 ∧
    ∀ kp ∈ E.keyGen.support, ∀ (op : BootBinGate) (ct₁ ct₂ : LWECiphertext n q) (b₁ b₂ : Bool),
      EncryptsBoolMod q (E.secretCast kp.sk) B_eff ct₁ b₁ →
      EncryptsBoolMod q (E.secretCast kp.sk) B_eff ct₂ b₂ →
      EncryptsBoolMod q (E.secretCast kp.sk) B_eff
        (E.pbs kp.pk (signLUT d q) (op.affineInput ct₁ ct₂)) (op.eval b₁ b₂) := by
  obtain ⟨s₀, hs₀⟩ := sInLaw.support_nonempty
  refine ⟨lt_q_div_eight_of_marginOKInt hq8 (by positivity) (hmargin s₀ hs₀), ?_⟩
  intro kp hkp op ct₁ ct₂ b₁ b₂ h₁ h₂
  supp_cases hkp [apGatePBSEngine] with ⟨s_in, hs_in, S, _, bk, hbk_s, ksk, hksk_s, rfl⟩
  obtain ⟨μ_q, mSlot, tol, hct, htol, hflat, hval⟩ := boot_pbs_modSwitch hq8
    (by positivity) (hmargin s_in hs_in) op h₁ h₂
  cases n with
  | zero =>
    have hact0 : apActiveDigits B_r r (lweModSwitch (2 * d) (op.affineInput ct₁ ct₂)).mask = 0 := by
      simp [apActiveDigits]
    obtain ⟨e_out, hph, hbd⟩ := apPBS_correct b_g b_ks B_rgsw B_lweks (op.affineInput ct₁ ct₂)
      (fun ⟨i, _⟩ => i.elim0) (fun h => absurd hact0 h) (fun h => absurd hact0 h) S s_in bk
      (fun i => i.elim0) (fun i => i.elim0) (fun h => absurd hact0 h) (fun h => absurd hact0 h)
      (fun h => absurd hact0 h) ksk (fun _ _ => 0) (fun h => absurd hact0 h)
      (fun h => absurd hact0 h) (signLUT d q) isNegacyclicLUT_signLUT mSlot μ_q tol hct htol hflat
    rw [hval, ← Int.cast_add] at hph
    exact ⟨e_out, hph, hbd.trans (Nat.cast_le.mpr (by simp [hact0, apPBSNoiseBound]))⟩
  | succ n' =>
    have hn0 : n' + 1 ≠ 0 := Nat.succ_ne_zero n'
    obtain ⟨eks, hks_is, hks_bd⟩ := exists_isLWEKSK_of_mem_support (hksk hn0) hksk_s
    obtain ⟨f, hf, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbk_s
    have hcell : ∀ i j u, ∃ e₀ e₁ : Fin ℓ_br → Negacyclic ℤ d,
        IsRGSW b_g S (negacyclicMonomial (((u.val + 1) * B_r ^ j.val *
          (s_in i : ZMod (2 * d)).val) % (2 * d))) (f i j u) e₀ e₁ ∧
        (∀ c idx, |(e₀ c).coeffs idx| ≤ B_rgsw) ∧ (∀ c idx, |(e₁ c).coeffs idx| ≤ B_rgsw) := by
      intro i j u
      have hu := (Probability.PMF.mem_support_piFin_iff _ _).mp
        ((Probability.PMF.mem_support_piFin_iff _ _).mp
          ((Probability.PMF.mem_support_piFin_iff _ _).mp hf i) j) u
      supp_cases hu with ⟨a₀, a₁, err, herr, hfeq⟩
      rw [hfeq]
      exact ⟨err.1, err.2, isRGSW_rgswEncrypt b_g S _ a₀ a₁ _ _,
        fun c idx => (hbk hn0 i j u err herr c idx).1,
        fun c idx => (hbk hn0 i j u err herr c idx).2⟩
    choose e₀ e₁ hrgsw he₀ he₁ using hcell
    obtain ⟨e_out, hph, hbd⟩ := apPBS_correct b_g b_ks B_rgsw B_lweks (op.affineInput ct₁ ct₂)
      (fun _ => hpow hn0) (fun _ => hq_g hn0) (fun _ => hq_ks hn0) S s_in ⟨f⟩ e₀ e₁
      (fun _ => hrgsw) (fun _ => he₀) (fun _ => he₁) ksk eks (fun _ => hks_is) (fun _ => hks_bd)
      (signLUT d q) isNegacyclicLUT_signLUT mSlot μ_q tol hct htol hflat
    rw [hval, ← Int.cast_add] at hph
    refine ⟨e_out, hph, hbd.trans (Nat.cast_le.mpr (le_trans ?_ (le_max_right _ _)))⟩
    unfold apPBSNoiseBound
    by_cases hact : apActiveDigits B_r r (lweModSwitch (2 * d) (op.affineInput ct₁ ct₂)).mask = 0
    · simp [hact]
    · have hnr : (n' + 1) * r ≠ 0 := fun h0 =>
        hact (Nat.eq_zero_of_le_zero (h0 ▸ apActiveDigits_le B_r r _))
      simp only [hact, hnr, ↓reduceIte]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (apActiveDigits_le B_r r _)) _

include hin

/-- Exact (`δ = 0`) unbounded-depth `IND-CPA^D` game equality with passive `IND-CPA` for
`apGatePBSScheme` (all radix, gadget, and key premises guarded on `n ≠ 0 →`). -/
theorem indCPADRealGame_apGatePBSScheme_eq_indCPAGame (b : Bool)
    (A : INDCPADAdversary Bool (LWECiphertext n q) (APEvalKey n d q ℓ_br ℓ_ks B_r r) GateOp Bool) :
    let S := apGatePBSScheme b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw
    indCPADRealGame S b A =
      indCPAGame S b (toPassiveAdversary evalGatePlain (fun _ m => pure m) A) :=
  let hv := apGatePBS_valid b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw
    hq8 hpow hq_g hq_ks hbk hksk hmargin
  (apGatePBSEngine b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw
    kskErrLaw).indCPADRealGame_eq_indCPAGame hin (le_max_left _ _) hv.1 hv.2 b A

/-- Exact two-world `IND-CPA^D`-to-passive-`IND-CPA` advantage equality for `apGatePBSScheme`. -/
theorem indCPADAdvantage_apGatePBSScheme_eq_indCPAAdvantage
    (A : INDCPADAdversary Bool (LWECiphertext n q) (APEvalKey n d q ℓ_br ℓ_ks B_r r) GateOp Bool) :
    let S := apGatePBSScheme b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw
    indCPADAdvantage S A =
      indCPAAdvantage S (toPassiveAdversary evalGatePlain (fun _ m => pure m) A) :=
  let hv := apGatePBS_valid b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw
    hq8 hpow hq_g hq_ks hbk hksk hmargin
  (apGatePBSEngine b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw
    kskErrLaw).indCPADAdvantage_eq_indCPAAdvantage hin (le_max_left _ _) hv.1 hv.2 A

/-- Exact random-bit `IND-CPA^D` guessing-advantage equality for `apGatePBSScheme`. -/
theorem indCPADGuessAdvantage_apGatePBSScheme_eq_sim
    (A : INDCPADAdversary Bool (LWECiphertext n q) (APEvalKey n d q ℓ_br ℓ_ks B_r r) GateOp Bool) :
    let S := apGatePBSScheme b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw
    Game.guessingAdvantage (indCPADGuessGame S A) =
      Game.guessingAdvantage (indCPADSimGuessGame S (fun _ b => PMF.pure b) A) :=
  let hv := apGatePBS_valid b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw kskErrLaw
    hq8 hpow hq_g hq_ks hbk hksk hmargin
  (apGatePBSEngine b_g b_ks sInLaw sRLWELaw eInLaw bkErrLaw
    kskErrLaw).indCPADGuessAdvantage_eq_sim hin (le_max_left _ _) hv.1 hv.2 A

end APSecurity
end APSection

end Cslib.Crypto.RLWE.TFHE
