/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.RLWE.TFHE
import CslibFrontier.Crypto.Computational.RLWE.TFHE.Concrete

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
4. **Concrete finite-control, noise-margin, and boundary breaks (`section Concrete`)**: exercises
   `TFHE.Concrete` evaluation-key approximation, `pbs_decode_correct_of_scaled`, iterated
   `pbs_iter_correct`, `< 1` and `= 1` `pbsDecodeErrorGame` bounds, concrete `(t, ε)`
   transfers + asymptotic recoveries, and `n = 0` (`adv = 1`) / `n = 1, q = 2` (`adv = 1 / 2`)
   PPT security breaks without `import all`.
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

section Concrete

open Cslib.Crypto Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal ENNReal

private theorem signLUT2048_flat_of_lt {m : ZMod 8} (hm : m = 2 ∨ m = 6) {δ : ℤ}
    (hδ : |(δ : ℚ)| < (2 : ℤ)) : signLUT2048 (m + ↑δ) = signLUT2048 m := by
  rcases abs_lt.mp hδ with ⟨h1, h2⟩
  have h1z : (-2 : ℤ) < δ := by exact_mod_cast h1
  have h2z : δ < (2 : ℤ) := by exact_mod_cast h2
  have hcases : δ = -1 ∨ δ = 0 ∨ δ = 1 := by omega
  rcases hm with rfl | rfl <;> rcases hcases with rfl | rfl | rfl <;> decide

/-- Concrete Section 1 witness: margin predicate decides cleanly at `(4, 2, 2048)` and
`sampleApproxEvalKeyWord` matches `uniformTFHEEvalKeyLaw` within `count * 2^(-8)`. -/
example :
    pbsNoiseMarginOK 2 4 1 11 1 1 11 1 4 2048 ∧
    CloseTo ((uniformTFHEEvalKeyLaw 4 2 2048 11 11).map encodeTFHEEvalKey)
      (ProbComp.eval (sampleApproxEvalKeyWord 2048 8 4 2 11 11))
      ((evalKeyResidueCount 4 2 11 11 : ℕ) * ((1 : ENNReal) / 2 ^ 8)) := by
  exact ⟨by unfold pbsNoiseMarginOK; decide,
    closeTo_uniformTFHEEvalKey_sampleApproxEvalKeyWord 4 2 2048 11 11 8⟩

/-- Concrete Section 2 witness for `pbs_decode_correct_of_scaled` at `d = 4`, `n = 2`, `p = 4`,
`q = 2048` with nonzero noise. -/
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
    let ct_in : LWECiphertext 2 2048 :=
      ⟨a_in, a_in ⬝ᵥ binarySecret 2048 s_in +
        (((6 : ZMod 8).val : ℤ) * (2048 / 8 : ℕ) + 10 : ℤ)⟩
    ZMod.modulusSwitch 4 ((pbs 1 1 bk ksk signLUT2048 ct_in).phase (binarySecret 2048 s_in)) =
      (3 : ZMod 4) := by
  intro S s_in e₀ e₁ bk e_ksk ksk ct_in
  have hbk : IsBootstrappingKey 1 S s_in bk e₀ e₁ := fun i =>
    isRGSW_rgswEncrypt 1 S (if s_in i then 1 else 0) (bkA₀ i) (bkA₁ i) (e₀ i) (e₁ i)
  have he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ (1 : ℕ) := fun _ _ i => by fin_cases i <;> decide
  have he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ (1 : ℕ) := fun _ _ i => by fin_cases i <;> decide
  have hksk : IsLWEKeySwitchKey 1 (binarySecret 2048 s_in) S.coeffs ksk e_ksk := fun j r => by
    simp only [ksk, LWECiphertext.phase]
    ring
  have heksk : ∀ j r, |e_ksk j r| ≤ (1 : ℕ) := fun _ _ => by decide
  have hph : ct_in.phase (binarySecret 2048 s_in) =
      ↑(↑(6 : ZMod 8).val * ↑(2048 / 8) + (10 : ℤ)) := by
    simp only [ct_in, LWECiphertext.phase]
    push_cast
    ring
  have htol : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 2 * ↑(4 : ℕ) / ↑(2048 : ℕ) * |((10 : ℤ) : ℚ)| +
        ↑(6 : ZMod 8).val * ↑(2048 % (2 * 4) : ℕ) / ↑(2048 : ℕ) +
        (1 + ↑(BitString.weight s_in)) / 2 →
      signLUT2048 (6 + ↑δ) = signLUT2048 6 := by
    intro δ hδ
    have hwt : (BitString.weight s_in : ℚ) = 1 := by decide
    rw [hwt] at hδ
    exact signLUT2048_flat_of_lt (Or.inr rfl) (by
      norm_num at hδ ⊢
      linarith)
  have hmargin : pbsNoiseMarginOK 2 4 1 11 1 1 11 1 4 2048 := by
    unfold pbsNoiseMarginOK
    decide
  exact (pbs_decode_correct_of_scaled (p := 4) 1 1 1 1 (by decide) (by decide) S s_in bk
    e₀ e₁ hbk he₀ he₁ ksk e_ksk hksk heksk signLUT2048 signLUT2048_negacyclic ct_in 6 10 hph htol
    3 (by decide) hmargin).1

/-- Concrete Section 2 witness for 2-step `pbs_iter_correct` alternating `6 → 2 → 6` modulo `8`
via `-signLUT2048` with nonzero noise and depth-independent noise bound `|e₂| ≤ 220`. -/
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
    let ct_in : LWECiphertext 2 2048 :=
      ⟨a_in, a_in ⬝ᵥ binarySecret 2048 s_in +
        (((6 : ZMod 8).val : ℤ) * (2048 / 8 : ℕ) + 10 : ℤ)⟩
    let funs : ℕ → ZMod 8 → ZMod 2048 := fun _ k => -signLUT2048 k
    let msgs : ℕ → ZMod 8 := fun r => if r % 2 = 0 then 6 else 2
    ∃ e₂ : ℤ,
      (pbsIter 1 1 bk ksk funs 2 ct_in).phase (binarySecret 2048 s_in) =
        ↑(↑(msgs 2).val * ↑(2048 / 8) + e₂) ∧
      |e₂| ≤ ↑(pbsNoiseBound 2 4 1 11 1 1 11 1) := by
  intro S s_in e₀ e₁ bk e_ksk ksk ct_in funs msgs
  have hbk : IsBootstrappingKey 1 S s_in bk e₀ e₁ := fun i =>
    isRGSW_rgswEncrypt 1 S (if s_in i then 1 else 0) (bkA₀ i) (bkA₁ i) (e₀ i) (e₁ i)
  have he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ (1 : ℕ) := fun _ _ i => by fin_cases i <;> decide
  have he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ (1 : ℕ) := fun _ _ i => by fin_cases i <;> decide
  have hksk : IsLWEKeySwitchKey 1 (binarySecret 2048 s_in) S.coeffs ksk e_ksk := fun j r => by
    simp only [ksk, LWECiphertext.phase]
    ring
  have heksk : ∀ j r, |e_ksk j r| ≤ (1 : ℕ) := fun _ _ => by decide
  have hph : ct_in.phase (binarySecret 2048 s_in) =
      ↑(↑(msgs 0).val * ↑(2048 / 8) + (10 : ℤ)) := by
    simp only [ct_in, msgs, LWECiphertext.phase]
    push_cast
    ring
  have hflut : ∀ r, IsNegacyclicLUT 4 2048 (funs r) := fun _ k => by
    have hneg := signLUT2048_negacyclic k
    simp only [funs, hneg]
  have hfnext : ∀ r, funs r (msgs r) = (↑(↑(msgs (r + 1)).val * ↑(2048 / 8) : ℤ) : ZMod 2048) := by
    intro r
    rcases Nat.mod_two_eq_zero_or_one r with h | h
    · have h1 : (r + 1) % 2 = 1 := by omega
      simp only [funs, msgs, h, h1, Nat.one_ne_zero, ↓reduceIte]
      decide
    · have h0 : (r + 1) % 2 = 0 := by omega
      simp only [funs, msgs, h, h0, Nat.one_ne_zero, ↓reduceIte]
      decide
  have htolIter : ∀ r (e_cur : ℤ),
      |e_cur| ≤ max (10 : ℤ) ↑(pbsNoiseBound 2 4 1 11 1 1 11 1) →
      ∀ δ : ℤ, |(δ : ℚ)| ≤ 2 * ↑(4 : ℕ) / ↑(2048 : ℕ) * |(e_cur : ℚ)| +
          ↑(msgs r).val * ↑(2048 % (2 * 4) : ℕ) / ↑(2048 : ℕ) +
          (1 + ↑(BitString.weight s_in)) / 2 →
        funs r (msgs r + ↑δ) = funs r (msgs r) := by
    intro r e_cur he_cur δ hδ
    have hbd : pbsNoiseBound 2 4 1 11 1 1 11 1 = 220 := by decide
    have hwt : (BitString.weight s_in : ℚ) = 1 := by decide
    have hq_e : |(e_cur : ℚ)| ≤ 220 := by
      exact_mod_cast (by simpa [hbd] using he_cur : |e_cur| ≤ 220)
    have hmod : (↑(2048 % (2 * 4) : ℕ) : ℚ) = 0 := by norm_num
    rw [hwt, hmod] at hδ
    have hlt2 : |(δ : ℚ)| < (2 : ℤ) := by
      norm_num at hδ ⊢
      linarith
    rcases Nat.mod_two_eq_zero_or_one r with hr | hr
    · simp only [funs, msgs, hr, ↓reduceIte]
      exact congrArg (-·) (signLUT2048_flat_of_lt (Or.inr rfl) hlt2)
    · simp only [funs, msgs, hr, Nat.one_ne_zero, ↓reduceIte]
      exact congrArg (-·) (signLUT2048_flat_of_lt (Or.inl rfl) hlt2)
  obtain ⟨e₂, hph₂, _, hbd₂⟩ := pbs_iter_correct 1 1 1 1 10 (by decide) (by decide) S s_in bk
    e₀ e₁ hbk he₀ he₁ ksk e_ksk hksk heksk funs msgs hflut hfnext htolIter ct_in 10 hph
    (by decide) 2
  exact ⟨e₂, hph₂, hbd₂ (by decide)⟩

/-- Concrete Section 2 `< 1` regime witness on a randomized uniform-mod-4 input error law
(`P(e = 200) = 1 / 4`, `P(e = 0) = 3 / 4`). -/
example
    (sInLaw : PMF (Fin 2 → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod 2048) 4)) :
    let inErrLaw : PMF ℤ :=
      (PMF.uniformOfFintype (Fin 4)).map (fun i : Fin 4 => if i = 0 then (200 : ℤ) else 0)
    let bkErrLaw : PMF ((Fin 2 → Fin 11 → Negacyclic ℤ 4) ×
        (Fin 2 → Fin 11 → Negacyclic ℤ 4)) :=
      PMF.pure (fun _ _ => 0, fun _ _ => 0)
    let kskErrLaw : PMF (Fin 4 → Fin 11 → ℤ) := PMF.pure (fun _ _ => 0)
    Game.succProbability (pbsDecodeErrorGame 1 1 sInLaw sRLWELaw inErrLaw bkErrLaw
      kskErrLaw signLUT2048 6 (3 : ZMod 4)) < 1 := by
  intro inErrLaw bkErrLaw kskErrLaw
  have hin : inErrLaw.toOuterMeasure {e | ¬ |e| ≤ (10 : ℤ)} ≤ (1 / 4 : ℝ≥0) := by
    rw [PMF.toOuterMeasure_apply]
    have hsingle : (∑' e : ℤ, ({e : ℤ | ¬ |e| ≤ 10}.indicator inErrLaw) e) = inErrLaw 200 := by
      rw [tsum_eq_single (200 : ℤ)]
      · simp [Set.indicator]
      · intro e he
        by_cases h0 : e = 0
        · subst h0
          simp [Set.indicator]
        · have hz : inErrLaw e = 0 := by
            simp only [inErrLaw, PMF.map_apply, tsum_fintype, Fin.sum_univ_four]
            simp [h0, he]
          simp [Set.indicator, hz]
    rw [hsingle]
    have hval : inErrLaw 200 = (1 / 4 : ENNReal) := by
      simp only [inErrLaw, PMF.map_apply, tsum_fintype, Fin.sum_univ_four]
      norm_num
    rw [hval]
    norm_num
  have hbk : bkErrLaw.toOuterMeasure
      {err | ¬ ∀ k j i, |(err.1 k j).coeffs i| ≤ (1 : ℕ) ∧
        |(err.2 k j).coeffs i| ≤ (1 : ℕ)} ≤ (0 : ℝ≥0) := by
    simp [bkErrLaw, PMF.toOuterMeasure_pure_apply]
  have hksk : kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (1 : ℤ)} ≤ (0 : ℝ≥0) := by
    simp [kskErrLaw, PMF.toOuterMeasure_pure_apply]
  have htolLt : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 2 * ↑(4 : ℕ) / ↑(2048 : ℕ) * ↑(10 : ℕ) +
        ↑(6 : ZMod 8).val * ↑(2048 % (2 * 4) : ℕ) / ↑(2048 : ℕ) +
        (1 + ↑(2 : ℕ)) / 2 → signLUT2048 (6 + ↑δ) = signLUT2048 6 := by
    intro δ hδ
    have hmod : (↑(2048 % (2 * 4) : ℕ) : ℚ) = 0 := by norm_num
    rw [hmod] at hδ
    exact signLUT2048_flat_of_lt (Or.inr rfl) (by
      norm_num at hδ ⊢
      linarith)
  have hmargin : pbsNoiseMarginOK 2 4 1 11 1 1 11 1 4 2048 := by
    unfold pbsNoiseMarginOK
    decide
  exact succProbability_pbsDecodeErrorGame_lt_one (p := 4) 1 1 10 1 1 sInLaw sRLWELaw inErrLaw
    bkErrLaw kskErrLaw (by decide) (by decide) signLUT2048 signLUT2048_negacyclic 6 (3 : ZMod 4)
    (by decide) hmargin htolLt hin hbk hksk (by norm_num)

/-- Concrete Section 2 `= 1` boundary sharpness witnesses (`modulusSwitch_halfStep_ne_zero`,
`succProbability_pbsDecodeErrorGame_halfModulus_eq_one`,
`not_pbsDecodeError_succWithin_of_halfModulus`). -/
example
    (sInLaw : PMF (Fin 2 → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod 2048) 4)) :
    let bkErrLaw : PMF ((Fin 2 → Fin 11 → Negacyclic ℤ 4) ×
        (Fin 2 → Fin 11 → Negacyclic ℤ 4)) :=
      PMF.pure (fun _ _ => 0, fun _ _ => 0)
    let kskErrLaw : PMF (Fin 4 → Fin 11 → ℤ) := PMF.pure (fun _ _ => 0)
    ZMod.modulusSwitch 4 ((256 : ℤ) : ZMod 2048) ≠ 0 ∧
      Game.succProbability (pbsDecodeErrorGame 1 1 sInLaw sRLWELaw
        (PMF.pure ((2048 / 2 : ℕ) : ℤ)) bkErrLaw kskErrLaw signLUT2048 6 (3 : ZMod 4)) = 1 ∧
      ¬ Game.SuccWithin
        (fun (_ : Unit) (_ : ℕ) => pbsDecodeErrorGame 1 1 sInLaw sRLWELaw
          (PMF.pure ((2048 / 2 : ℕ) : ℤ)) bkErrLaw kskErrLaw signLUT2048 6 (3 : ZMod 4))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro bkErrLaw kskErrLaw
  have hmargin : pbsNoiseMarginOK 2 4 1 11 1 1 11 1 4 2048 := by
    unfold pbsNoiseMarginOK
    decide
  have hhalf : ZMod.modulusSwitch 4 ((256 : ℤ) : ZMod 2048) ≠ 0 := by
    simpa using modulusSwitch_halfStep_ne_zero (p := 4) (B := 256) (by decide) (by decide)
  have hbkS : ∀ err ∈ bkErrLaw.support,
      ∀ k j i, |(err.1 k j).coeffs i| ≤ (1 : ℕ) ∧ |(err.2 k j).coeffs i| ≤ (1 : ℕ) := by
    intro err herr
    simp only [bkErrLaw, PMF.support_pure, Set.mem_singleton_iff] at herr
    subst herr
    intro _ _ _
    simp
  have hkskS : ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (1 : ℤ) := by
    intro err herr
    simp only [kskErrLaw, PMF.support_pure, Set.mem_singleton_iff] at herr
    subst herr
    intro _ _
    simp
  have htolHalf : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ ↑(6 : ZMod 8).val * ↑(2048 % (2 * 4) : ℕ) / ↑(2048 : ℕ) +
        (1 + ↑(2 : ℕ)) / 2 → signLUT2048 (6 + ↑δ) = signLUT2048 6 := by
    intro δ hδ
    have hmod : (↑(2048 % (2 * 4) : ℕ) : ℚ) = 0 := by norm_num
    rw [hmod] at hδ
    exact signLUT2048_flat_of_lt (Or.inr rfl) (by
      norm_num at hδ ⊢
      linarith)
  refine ⟨hhalf, ?_, ?_⟩
  · exact succProbability_pbsDecodeErrorGame_halfModulus_eq_one (p := 4) 1 1 1 1 sInLaw sRLWELaw
      bkErrLaw kskErrLaw (by decide) (by decide) (by decide) (by decide) hbkS hkskS signLUT2048
      signLUT2048_negacyclic 6 (3 : ZMod 4) (by decide) (by decide) hmargin htolHalf
  · exact not_pbsDecodeError_succWithin_of_halfModulus (p := 4) 1 1 1 1 sInLaw sRLWELaw bkErrLaw
      kskErrLaw (by decide) (by decide) (by decide) (by decide) hbkS hkskS signLUT2048
      signLUT2048_negacyclic 6 (3 : ZMod 4) (by decide) (by decide) hmargin htolHalf (by norm_num)

/-- Section 3 witness: finite-control `(t, ε)` transfers and asymptotic recoveries for scalar LWE
and RLWE test-polynomial accumulators without constructed-reduction premises. -/
example {n d q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {sLWE : (κ : ℕ) → PMF (Fin (n κ) → ZMod (q κ))} {eLWE : (κ : ℕ) → PMF (ZMod (q κ))}
    {m₀ m₁ : (κ : ℕ) → ZMod (q κ)}
    {sRLWE eRLWE : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))}
    {f₀ f₁ : (κ : ℕ) → ZMod (2 * d κ) → ZMod (q κ)}
    {εLWE εRLWE : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime (fun κ => [(m₀ κ).val]) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime (fun κ => [(m₁ κ).val]) encUnary (encList encNat))
    (hf₀ : ComputableInPolyTime (fun κ => coeffResidues (testPoly (f₀ κ))) encUnary
      (encList encNat))
    (hf₁ : ComputableInPolyTime (fun κ => coeffResidues (testPoly (f₁ κ))) encUnary
      (encList encNat))
    (hLWE : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (ModuleLWE.realEnsemble (fun _ => 1) n (fun _ => 1) q
          (fun κ => lweSecretLaw (sLWE κ)) (fun κ => lweErrorLaw (eLWE κ)) κ) (W κ))
      (fun W κ => distinguishingGame
        (ModuleLWE.uniformEnsemble (fun _ => 1) n (fun _ => 1) q κ) (W κ))
      (WithinModuleLWEControl (fun _ => 1) n (fun _ => 1) q) εLWE)
    (hRLWE : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) d q sRLWE eRLWE κ) (W κ))
      (fun W κ => distinguishingGame
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ) (W κ))
      (WithinModuleLWEControl (fun _ => 1) (fun _ => 1) d q) εRLWE)
    (hnegLWE : ∀ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun κ => εLWE κ B)
    (hnegRLWE : ∀ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun κ => εRLWE κ B) :
    ComputationallyIndistinguishable
      (lweCtEnsemble n q sLWE eLWE m₀) (lweCtEnsemble n q sLWE eLWE m₁) ∧
    ComputationallyIndistinguishable
      (rlweTestPolyEnsemble d q sRLWE eRLWE f₀) (rlweTestPolyEnsemble d q sRLWE eRLWE f₁) ∧
    DecisionModuleLWEWith (fun _ => 1) n (fun _ => 1) q
      (fun κ => lweSecretLaw (sLWE κ)) (fun κ => lweErrorLaw (eLWE κ)) := by
  exact ⟨lweCt_indistinguishable_of_controlWithin hq hm₀ hm₁ hLWE hnegLWE,
    rlweTestPoly_indistinguishable_of_controlWithin hq hf₀ hf₁ hRLWE hnegRLWE,
    moduleLWE_of_controlWithin hLWE hnegLWE⟩

/-- Section 3 witness: 4-hop `(bk, ksk, ct)` finite-control transfers and asymptotic recoveries
for joint evaluation keys paired with scalar LWE or RLWE test-polynomial ciphertexts. -/
example {d q ℓ ℓ_ks n b_g b_ks prec : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {sInLaw : (κ : ℕ) → PMF (Fin (n κ) → Bool)}
    {sNegLaw : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ))}
    {sRLWELaw : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))}
    {bkErrLaw : (κ : ℕ) →
      PMF ((Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ)) ×
        (Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ)))}
    {kskErrLaw : (κ : ℕ) → PMF (Fin (d κ) → Fin (ℓ_ks κ) → ℤ)}
    {ctErrLaw : (κ : ℕ) → PMF (ZMod (q κ))}
    {rlweErrLaw : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))}
    {m : (κ : ℕ) → ZMod (q κ)}
    {f : (κ : ℕ) → ZMod (2 * d κ) → ZMod (q κ)}
    {εKL εKR εL εR : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hq : ComputableInPolyTime q encUnary encNat)
    (hprec : ComputableInPolyTime prec encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hℓks : ComputableInPolyTime ℓ_ks encUnary encUnary)
    (hm : ComputableInPolyTime (fun κ => [(m κ).val]) encUnary (encList encNat))
    (hf : ComputableInPolyTime (fun κ => coeffResidues (testPoly (f κ))) encUnary (encList encNat))
    (hKL : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (tfheLweKeyRealBaseEnsemble d q ℓ ℓ_ks n b_g b_ks
        sInLaw sNegLaw bkErrLaw kskErrLaw ctErrLaw κ) (W κ))
      (fun W κ => distinguishingGame (tfheLweKeyHybridBaseEnsemble d q ℓ ℓ_ks n
        sInLaw ctErrLaw κ) (W κ))
      WithinDistinguisherControl εKL)
    (hKR : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (tfheRlweKeyRealBaseEnsemble d q ℓ ℓ_ks n b_g b_ks
        sInLaw sRLWELaw bkErrLaw kskErrLaw rlweErrLaw κ) (W κ))
      (fun W κ => distinguishingGame (tfheRlweKeyHybridBaseEnsemble d q ℓ ℓ_ks n
        sRLWELaw rlweErrLaw κ) (W κ))
      WithinDistinguisherControl εKR)
    (hL : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (ModuleLWE.realEnsemble (fun _ => 1) n (fun _ => 1) q
          (fun κ => lweSecretLaw ((sInLaw κ).map (binarySecret (q κ))))
          (fun κ => lweErrorLaw (ctErrLaw κ)) κ) (W κ))
      (fun W κ => distinguishingGame
        (ModuleLWE.uniformEnsemble (fun _ => 1) n (fun _ => 1) q κ) (W κ))
      (WithinModuleLWEControl (fun _ => 1) n (fun _ => 1) q) εL)
    (hR : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) d q sRLWELaw rlweErrLaw κ) (W κ))
      (fun W κ => distinguishingGame
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ) (W κ))
      (WithinModuleLWEControl (fun _ => 1) (fun _ => 1) d q) εR)
    (hnegKL : ∀ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun κ => εKL κ B)
    (hnegKR : ∀ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun κ => εKR κ B)
    (hnegL : ∀ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun κ => εL κ B)
    (hnegR : ∀ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun κ => εR κ B)
    (hnegPrec : Negligible fun κ =>
      2 * (evalKeyResidueCount (d κ) (n κ) (ℓ κ) (ℓ_ks κ) : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ prec κ)) :
    ComputationallyIndistinguishable
      (tfheLweWithKeyEnsemble d q ℓ ℓ_ks n b_g b_ks sInLaw sNegLaw bkErrLaw kskErrLaw ctErrLaw m)
      (tfheLweUniformViewEnsemble d q ℓ ℓ_ks n) ∧
    ComputationallyIndistinguishable
      (tfheRlweWithKeyEnsemble d q ℓ ℓ_ks n b_g b_ks sInLaw sRLWELaw bkErrLaw kskErrLaw
        rlweErrLaw f)
      (tfheRlweUniformViewEnsemble d q ℓ ℓ_ks n) := by
  exact ⟨tfheLweWithKey_indistinguishable_of_controlWithin hq hprec hd hn hℓ hℓks hm hKL hL
      hnegKL hnegL hnegPrec,
    tfheRlweWithKey_indistinguishable_of_controlWithin hq hprec hd hn hℓ hℓks hf hKR hR
      hnegKR hnegR hnegPrec⟩

/-- Section 4 concrete PPT security breaks at `n = 0` (`q = 4`, exact `advantage = 1`) and
`n = 1, q = 2` (uniform binary secret, zero noise, exact `advantage = 1 / 2`). -/
example (hq4 : ComputableInPolyTime (fun _ : ℕ => 4) encUnary encNat)
    (s0 : (κ : ℕ) → PMF (Fin 0 → ZMod 4)) :
    Game.advantage
      (distinguishingGame
        (lweCtEnsemble (fun _ => 0) (fun _ => 4) s0 (fun _ => PMF.pure 0) (fun _ => 0) 0)
        (zeroDimWordDistinguisher (fun _ => 4) 0))
      (distinguishingGame
        (lweCtEnsemble (fun _ => 0) (fun _ => 4) s0 (fun _ => PMF.pure 0)
          (fun _ => ((4 / 2 : ℕ) : ZMod 4)) 0)
        (zeroDimWordDistinguisher (fun _ => 4) 0)) = 1 ∧
    ¬ ComputationallyIndistinguishable
      (lweCtEnsemble (fun _ => 0) (fun _ => 4) s0 (fun _ => PMF.pure 0) (fun _ => 0))
      (lweCtEnsemble (fun _ => 0) (fun _ => 4) s0 (fun _ => PMF.pure 0)
        (fun _ => ((4 / 2 : ℕ) : ZMod 4))) ∧
    ¬ Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (lweCtEnsemble (fun _ => 0) (fun _ => 4) s0 (fun _ => PMF.pure 0) (fun _ => 0) κ) (W κ))
      (fun W κ => distinguishingGame
        (lweCtEnsemble (fun _ => 0) (fun _ => 4) s0 (fun _ => PMF.pure 0)
          (fun _ => ((4 / 2 : ℕ) : ZMod 4)) κ) (W κ))
      WithinDistinguisherControl (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    Game.advantage
      (distinguishingGame
        (lweCtEnsemble (fun _ => 1) (fun _ => 2) (fun _ => uniformBinarySecretLaw 1 2)
          (fun _ => PMF.pure 0) (fun _ => 0) 0)
        (zeroMaskZeroNoiseWordDistinguisher (fun _ => 2) 0))
      (distinguishingGame
        (lweCtEnsemble (fun _ => 1) (fun _ => 2) (fun _ => uniformBinarySecretLaw 1 2)
          (fun _ => PMF.pure 0) (fun _ => 1) 0)
        (zeroMaskZeroNoiseWordDistinguisher (fun _ => 2) 0)) = 1 / 2 ∧
    ¬ ComputationallyIndistinguishable
      (lweCtEnsemble (fun _ => 1) (fun _ => 2) (fun _ => uniformBinarySecretLaw 1 2)
        (fun _ => PMF.pure 0) (fun _ => 0))
      (lweCtEnsemble (fun _ => 1) (fun _ => 2) (fun _ => uniformBinarySecretLaw 1 2)
        (fun _ => PMF.pure 0) (fun _ => 1)) ∧
    ¬ Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (lweCtEnsemble (fun _ => 1) (fun _ => 2) (fun _ => uniformBinarySecretLaw 1 2)
          (fun _ => PMF.pure 0) (fun _ => 0) κ) (W κ))
      (fun W κ => distinguishingGame
        (lweCtEnsemble (fun _ => 1) (fun _ => 2) (fun _ => uniformBinarySecretLaw 1 2)
          (fun _ => PMF.pure 0) (fun _ => 1) κ) (W κ))
      WithinDistinguisherControl (fun _ _ => (1 / 4 : ℝ≥0)) := by
  refine ⟨advantage_zeroDimWordDistinguisher_eq_one s0 (by decide),
    not_lweCt_indistinguishable_zeroDim s0 hq4 (fun _ => by decide),
    not_lweCt_controlWithin_zeroDim s0 hq4 (κ := 0) (by decide) (fun _ _ => by norm_num),
    advantage_zeroMaskZeroNoiseWordDistinguisher_eq_half 0,
    not_lweCt_indistinguishable_zeroNoiseBinary,
    not_lweCt_controlWithin_zeroNoiseBinary (κ := 0) (fun _ _ => by norm_num)⟩

end Concrete
