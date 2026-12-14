/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.RLWE.TFHE

/-!
# Concrete Witnesses for TFHE Blind Rotation and Programmable Bootstrapping

External-module tests and multi-premise non-vacuity witnesses for
`CslibFrontier.Crypto.Computational.RLWE.TFHE` (without `import all`):

1. **Concrete PBS phase witness at `d = 4`, `n = 2`, `q = 257`, `b_g = b_ks = 3`,
   `ℓ = ℓ_ks = 3`** (`257 ≤ 2 ^ 9`): exercises `coeffs_zero_negacyclicMonomial_mul_testPoly`,
   `phase_blindRotate` (`‖e_br‖_∞ ≤ 336`), `phase_sampleExtract`, `phase_lweKeySwitch`,
   `abs_lweKSNoise_le` (`|e_ks| ≤ 84`), and `pbs_correct_of_scaled` (`|e_out| ≤ 420`) with a
   non-constant negacyclic sign LUT, mixed binary secret `s_in = ![true, false]`, and nonzero
   input, RGSW, and LWE-KSK noise.
2. **Concrete end-to-end `pbs_decode_correct` witness at `d = 4`, `n = 2`, `p = 4`, `q = 2048`,
   `b_g = b_ks = 1`, `ℓ = ℓ_ks = 11`** (`2048 ≤ 2 ^ 11`, `2 * 4 * 220 < 2048`): exercises
   `ZMod.modulusSwitch 4` decoding after `pbs` on a noisy scaled input of `m = 6` (`e_in = 10`)
   with nonzero RGSW and LWE-KSK noise, recovering `outMsg = 3 : ZMod 4` (`-512 ≡ 3 * 512`).
3. **External defining-equation check**: exercises `blindRotate_eq`, `sampleExtract_mask`,
   `sampleExtract_body`, `lweKeySwitch_mask`, `lweKeySwitch_body`, `lweModSwitch_mask`,
   `lweModSwitch_body`, and `pbs_eq` without `import all`.
-/

set_option linter.privateModule false

open Cslib Cslib.Negacyclic Cslib.Crypto.RLWE Cslib.Crypto.RLWE.TFHE
open scoped _root_.Matrix

private def signLUT257 : ZMod (2 * 4) → ZMod 257 :=
  fun k => if k.val < 4 then (64 : ZMod 257) else (-64 : ZMod 257)

private theorem signLUT257_negacyclic : IsNegacyclicLUT 4 257 signLUT257 := by
  intro k
  fin_cases k <;> decide

private def signLUT2048 : ZMod (2 * 4) → ZMod 2048 :=
  fun k => if k.val < 4 then (512 : ZMod 2048) else (-512 : ZMod 2048)

private theorem signLUT2048_negacyclic : IsNegacyclicLUT 4 2048 signLUT2048 := by
  intro k
  fin_cases k <;> decide

/-- Concrete multi-premise non-vacuity witness at `d = 4`, `n = 2`, `q = 257`, `b_g = b_ks = 3`,
`ℓ = ℓ_ks = 3`, `B_rgsw = B_lweks = 1`, exercising test-polynomial lookup, blind rotation
(`‖e_br‖_∞ ≤ 336`), sample extraction, LWE key-switching (`|e_ks| ≤ 84`), and
`pbs_correct_of_scaled` (`|e_out| ≤ 420`) with mixed secret `s_in = ![true, false]` and nonzero
input, RGSW, and LWE-KSK noise. -/
example
    (bkA₀ bkA₁ : Fin 2 → Fin 3 → Negacyclic (ZMod 257) 4)
    (kskA : Fin 4 → Fin 3 → Fin 2 → ZMod 257)
    (a_in : Fin 2 → ZMod 257) (a_br : Fin 2 → ZMod 8) (b_br : ZMod 8) :
    let S : Negacyclic (ZMod 257) 4 := Negacyclic.ofCoeffs ![1, 0, -1, 1]
    let s_in : Fin 2 → Bool := ![true, false]
    let e₀ : Fin 2 → Fin 3 → Negacyclic ℤ 4 := fun _ _ => Negacyclic.ofCoeffs ![1, 0, -1, 0]
    let e₁ : Fin 2 → Fin 3 → Negacyclic ℤ 4 := fun _ _ => Negacyclic.ofCoeffs ![0, 1, 0, -1]
    let bk : Fin 2 → RGSWCiphertext 4 257 3 := fun i =>
      rgswEncrypt 3 S (if s_in i then 1 else 0) (bkA₀ i) (bkA₁ i) (e₀ i) (e₁ i)
    let e_ksk : Fin 4 → Fin 3 → ℤ := fun _ _ => 1
    let ksk : LWEKeySwitchKey 4 2 257 3 := ⟨fun j r =>
      ⟨kskA j r, kskA j r ⬝ᵥ binarySecret 257 s_in +
        (2 ^ (r.val * 3) : ZMod 257) * S.coeffs j + (e_ksk j r : ZMod 257)⟩⟩
    let m : ZMod 8 := 6
    let ct_in : LWECiphertext 2 257 :=
      ⟨a_in, a_in ⬝ᵥ binarySecret 257 s_in + (((m.val : ℤ) * (257 / 8 : ℕ) + 3 : ℤ) : ZMod 257)⟩
    let br_ct := blindRotate 3 bk a_br b_br (testPoly signLUT257)
    let ext_ct := sampleExtract br_ct
    (∀ x : ZMod 8, (negacyclicMonomial (2 * 4 - x.val) * testPoly signLUT257).coeffs 0 =
      signLUT257 x) ∧
    (∃ e_br : Negacyclic ℤ 4,
      br_ct.phase S =
        negacyclicMonomial (2 * 4 - (b_br - a_br ⬝ᵥ binarySecret 8 s_in).val) *
          testPoly signLUT257 + castPoly e_br ∧
      ∀ i : Fin 4, |e_br.coeffs i| ≤ 336) ∧
    (ext_ct.phase S.coeffs = (br_ct.phase S).coeffs 0) ∧
    ((lweKeySwitch 3 ksk ext_ct).phase (binarySecret 257 s_in) =
        ext_ct.phase S.coeffs - (lweKSNoise 3 ext_ct.mask e_ksk : ZMod 257) ∧
      |lweKSNoise 3 ext_ct.mask e_ksk| ≤ 84) ∧
    (∃ e_out : ℤ,
      (pbs 3 3 bk ksk signLUT257 ct_in).phase (binarySecret 257 s_in) =
        (-64 : ZMod 257) + (e_out : ZMod 257) ∧
      |e_out| ≤ 420) := by
  intro S s_in e₀ e₁ bk e_ksk ksk m ct_in br_ct ext_ct
  have hbk : IsBootstrappingKey 3 S s_in bk e₀ e₁ := fun i =>
    isRGSW_rgswEncrypt 3 S (if s_in i then 1 else 0) (bkA₀ i) (bkA₁ i) (e₀ i) (e₁ i)
  have he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ (1 : ℕ) := fun _ _ i => by fin_cases i <;> decide
  have he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ (1 : ℕ) := fun _ _ i => by fin_cases i <;> decide
  have hksk : IsLWEKeySwitchKey 3 (binarySecret 257 s_in) S.coeffs ksk e_ksk := fun j r => by
    simp only [ksk, LWECiphertext.phase]; ring
  have he_ksk : ∀ j r, |e_ksk j r| ≤ (1 : ℕ) := fun _ _ => by decide
  have hct : ct_in.phase (binarySecret 257 s_in) =
      (((m.val : ℤ) * (257 / 8 : ℕ) + 3 : ℤ) : ZMod 257) := by
    simp only [ct_in, LWECiphertext.phase]; ring
  have hflat : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ ((2 * 4 : ℚ) / 257 * |(3 : ℚ)| +
          (m.val : ℚ) * ((257 % (2 * 4) : ℕ) : ℚ) / 257) +
        (1 + (BitString.weight s_in : ℚ)) / 2 →
      signLUT257 (m + (δ : ZMod (2 * 4))) = signLUT257 m := by
    intro δ hδ
    have hm_val : (m.val : ℚ) = 6 := by decide
    have hwt : (BitString.weight s_in : ℚ) = 1 := by decide
    rw [hm_val, hwt] at hδ
    have hδ_lt : |(δ : ℚ)| < (2 : ℤ) := by norm_num at hδ ⊢; linarith
    rcases abs_lt.mp hδ_lt with ⟨h1, h2⟩
    have h1z : (-2 : ℤ) < δ := by exact_mod_cast h1
    have h2z : δ < (2 : ℤ) := by exact_mod_cast h2
    have hcases : δ = -1 ∨ δ = 0 ∨ δ = 1 := by omega
    rcases hcases with rfl | rfl | rfl <;> decide
  refine ⟨fun x => coeffs_zero_negacyclicMonomial_mul_testPoly signLUT257 signLUT257_negacyclic x,
    ?_, phase_sampleExtract S br_ct, ?_, ?_⟩
  · obtain ⟨e_br, hbr_ph, hbr_bd⟩ :=
      phase_blindRotate 3 1 (by decide) S s_in bk e₀ e₁ hbk he₀ he₁ a_br b_br
        (testPoly signLUT257)
    exact ⟨e_br, hbr_ph, fun i => (hbr_bd i).trans (by decide)⟩
  · exact ⟨phase_lweKeySwitch 3 (by decide) (binarySecret 257 s_in) S.coeffs ksk e_ksk hksk ext_ct,
      (abs_lweKSNoise_le 3 1 ext_ct.mask e_ksk he_ksk).trans (by decide)⟩
  · have hfm : signLUT257 m = (-64 : ZMod 257) := by decide
    have hpbs := pbs_correct_of_scaled 3 3 1 1 (by decide) (by decide) S s_in bk e₀ e₁ hbk he₀ he₁
      ksk e_ksk hksk he_ksk signLUT257 signLUT257_negacyclic ct_in m 3 hct hflat
    simpa only [hfm, show ((pbsNoiseBound 2 4 3 3 1 3 3 1 : ℕ) : ℤ) = 420 by decide] using hpbs

/-- Concrete non-vacuity witness for `pbs_decode_correct` at `d = 4`, `n = 2`, `p = 4`, `q = 2048`,
`b_g = b_ks = 1`, `ℓ = ℓ_ks = 11`, `B_rgsw = B_lweks = 1` (`pbsNoiseBound = 220`,
`2 * 4 * 220 = 1760 < 2048`): decodes `pbs` on a noisy input of `m = 6` (`e_in = 10`) to
`outMsg = 3 : ZMod 4` via `ZMod.modulusSwitch 4`. -/
example
    (bkA₀ bkA₁ : Fin 2 → Fin 11 → Negacyclic (ZMod 2048) 4)
    (kskA : Fin 4 → Fin 11 → Fin 2 → ZMod 2048) (a_in : Fin 2 → ZMod 2048) :
    let S : Negacyclic (ZMod 2048) 4 := Negacyclic.ofCoeffs ![1, 0, -1, 1]
    let s_in : Fin 2 → Bool := ![true, false]
    let e₀ : Fin 2 → Fin 11 → Negacyclic ℤ 4 := fun _ _ => Negacyclic.ofCoeffs ![1, 0, -1, 0]
    let e₁ : Fin 2 → Fin 11 → Negacyclic ℤ 4 := fun _ _ => Negacyclic.ofCoeffs ![0, 1, 0, -1]
    let bk : Fin 2 → RGSWCiphertext 4 2048 11 := fun i =>
      rgswEncrypt 1 S (if s_in i then 1 else 0) (bkA₀ i) (bkA₁ i) (e₀ i) (e₁ i)
    let e_ksk : Fin 4 → Fin 11 → ℤ := fun _ _ => 1
    let ksk : LWEKeySwitchKey 4 2 2048 11 := ⟨fun j r =>
      ⟨kskA j r, kskA j r ⬝ᵥ binarySecret 2048 s_in +
        (2 ^ (r.val * 1) : ZMod 2048) * S.coeffs j + (e_ksk j r : ZMod 2048)⟩⟩
    let m : ZMod 8 := 6
    let ct_in : LWECiphertext 2 2048 :=
      ⟨a_in, a_in ⬝ᵥ binarySecret 2048 s_in + (((m.val : ℤ) * (2048 / 8 : ℕ) + 10 : ℤ) : ZMod 2048)⟩
    ZMod.modulusSwitch 4 ((pbs 1 1 bk ksk signLUT2048 ct_in).phase (binarySecret 2048 s_in)) =
      (3 : ZMod 4) := by
  intro S s_in e₀ e₁ bk e_ksk ksk m ct_in
  have hbk : IsBootstrappingKey 1 S s_in bk e₀ e₁ := fun i =>
    isRGSW_rgswEncrypt 1 S (if s_in i then 1 else 0) (bkA₀ i) (bkA₁ i) (e₀ i) (e₁ i)
  have he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ (1 : ℕ) := fun _ _ i => by fin_cases i <;> decide
  have he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ (1 : ℕ) := fun _ _ i => by fin_cases i <;> decide
  have hksk : IsLWEKeySwitchKey 1 (binarySecret 2048 s_in) S.coeffs ksk e_ksk := fun j r => by
    simp only [ksk, LWECiphertext.phase]; ring
  have he_ksk : ∀ j r, |e_ksk j r| ≤ (1 : ℕ) := fun _ _ => by decide
  have hct : ct_in.phase (binarySecret 2048 s_in) =
      (((m.val : ℤ) * (2048 / 8 : ℕ) + 10 : ℤ) : ZMod 2048) := by
    simp only [ct_in, LWECiphertext.phase]; ring
  have htol : |(2 * 4 : ℚ) / 2048 * (((m.val : ℤ) * (2048 / 8 : ℕ) + 10 : ℤ) : ℚ) -
      (m.val : ℚ)| ≤ 1 / 8 := by
    have hm_val : (m.val : ℚ) = 6 := by decide
    push_cast
    rw [hm_val]
    norm_num
  have hflat : ∀ δ : ℤ, |(δ : ℚ)| ≤ 1 / 8 + (1 + (BitString.weight s_in : ℚ)) / 2 →
      signLUT2048 (m + (δ : ZMod (2 * 4))) = signLUT2048 m := by
    intro δ hδ
    have hwt : (BitString.weight s_in : ℚ) = 1 := by decide
    rw [hwt] at hδ
    have hδ_lt : |(δ : ℚ)| < (2 : ℤ) := by norm_num at hδ ⊢; linarith
    rcases abs_lt.mp hδ_lt with ⟨h1, h2⟩
    have h1z : (-2 : ℤ) < δ := by exact_mod_cast h1
    have h2z : δ < (2 : ℤ) := by exact_mod_cast h2
    have hcases : δ = -1 ∨ δ = 0 ∨ δ = 1 := by omega
    rcases hcases with rfl | rfl | rfl <;> decide
  exact pbs_decode_correct 1 1 1 1 (by decide) (by decide) S s_in bk e₀ e₁ hbk he₀ he₁
    ksk e_ksk hksk he_ksk signLUT2048 signLUT2048_negacyclic ct_in m
    ((m.val : ℤ) * (2048 / 8 : ℕ) + 10) (1 / 8) (3 : ZMod 4) hct htol hflat
    (by decide) (by decide)

/-- Exercise defining equation lemmas (`blindRotate_eq`, `sampleExtract_mask`,
`sampleExtract_body`, `lweKeySwitch_mask`, `lweKeySwitch_body`, `lweModSwitch_mask`,
`lweModSwitch_body`, `pbs_eq`) from an external module without `import all`. -/
example {d q ℓ ℓ_ks n : ℕ} [NeZero d] (b_g b_ks : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (f : ZMod (2 * d) → ZMod q) (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d))
    (tv : Negacyclic (ZMod q) d) (ct : Ciphertext d q) (lwe_d : LWECiphertext d q)
    (lwe_n : LWECiphertext n q) (j : Fin d) (i : Fin n) :
    (blindRotate b_g bk a b tv =
      Fin.foldl n
        (fun acc r => rgswCMux b_g ℓ (bk r) acc (acc.mulConst (negacyclicMonomial (a r).val)))
        ⟨0, negacyclicMonomial (2 * d - b.val) * tv⟩) ∧
    (sampleExtract ct).body = ct.body.coeffs 0 ∧
    (sampleExtract ct).mask j =
      (if hj : j.val = 0 then ct.mask.coeffs 0
        else -ct.mask.coeffs ⟨d - j.val, by have := j.isLt; omega⟩) ∧
    (lweKeySwitch b_ks ksk lwe_d).body =
      lwe_d.body - ∑ r : Fin d, ∑ s : Fin ℓ_ks,
        (Radix.digit (2 ^ b_ks) (lwe_d.mask r).val s.val : ZMod q) * (ksk.entries r s).body ∧
    (lweKeySwitch b_ks ksk lwe_d).mask =
      -∑ r : Fin d, ∑ s : Fin ℓ_ks,
        (Radix.digit (2 ^ b_ks) (lwe_d.mask r).val s.val : ZMod q) • (ksk.entries r s).mask ∧
    (lweModSwitch (2 * d) lwe_n).mask i = ZMod.modulusSwitch (2 * d) (lwe_n.mask i) ∧
    (lweModSwitch (2 * d) lwe_n).body = ZMod.modulusSwitch (2 * d) lwe_n.body ∧
    pbs b_g b_ks bk ksk f lwe_n =
      lweKeySwitch b_ks ksk (sampleExtract (blindRotate b_g bk (lweModSwitch (2 * d) lwe_n).mask
        (lweModSwitch (2 * d) lwe_n).body (testPoly f))) := by
  exact ⟨blindRotate_eq .., sampleExtract_body ct, sampleExtract_mask ct j,
    lweKeySwitch_body .., lweKeySwitch_mask .., lweModSwitch_mask .., lweModSwitch_body ..,
    pbs_eq ..⟩
