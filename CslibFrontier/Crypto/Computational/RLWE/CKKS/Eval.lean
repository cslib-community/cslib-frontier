/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.Embedding
public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch
public import CslibFrontier.Foundations.Data.ZMod.ModulusSwitch

import CslibFrontier.Crypto.Computational.SIS.ModulusSwitch

/-!
# CKKS Homomorphic Operations, Rescaling, Rotation, and Leveled Approximate Evaluation

Formalizes symmetric encryption, approximate decryption, homomorphic addition, tensor
multiplication with relinearization, modulus rescaling, cyclic slot rotation, and end-to-end
leveled circuit approximate evaluation for a Cheon–Kim–Kim–Song (CKKS)–style approximate RLWE
scheme [CheonKimKimSong2017], reusing `Ciphertext`, `KeySwitchKey`, `keySwitch`, and
`automorphKeySwitch` from `CslibFrontier.Crypto.Computational.RLWE.KeySwitch` and
`ZMod.modulusSwitch` / `exists_moduleLWEModulusSwitch_phase_of_intCast` from
`CslibFrontier.Foundations.Data.ZMod.ModulusSwitch` and
`CslibFrontier.Crypto.Computational.SIS.ModulusSwitch`:

1. **Centered lift (`centerLiftPoly`)**: exact no-wrap recovery under `‖v‖_∞ < q / 2`
   (`centerLiftPoly_castPoly_eq_of_real`).
2. **Encryption, decryption, and single-gate bounds (`encrypt`, `decrypt`, `QuadCiphertext`,
   `mulRelin`, `rescale`, `rotate`)**:
   - `add_phase_and_error_le`: additive phase and canonical-embedding error for `ct₁ + ct₂`.
   - `mulRelin_error_le`: relinearized multiplication error using the sharp `(2 ^ b - 1)` gadget
     digit bound from `phase_keySwitch_noise_le`.
   - `rescale_phase_error_le`: rescaling `q → q'` via `ZMod.modulusSwitch` maps phase `v` to
     `(q' / q) • v + e_rs` with `ℓ₁`-sharp `‖e_rs‖_∞ ≤ (1 + ∑ l, |s_l|) / 2` and
     `‖σ(e_rs)‖_∞ ≤ d * (1 + ∑ l, |s_l|) / 2`.
   - `rotate_phase_and_error_le`: cyclic `+1` slot rotation with purely additive KSK error.
   - `mulRescale_phase_and_error_le`: combined multiplication + relinearization + rescaling step.
3. **End-to-end leveled approximate evaluation (`LeveledParams`, `Circuit`,
   `circuit_eval_phase_and_error_le`, `approx_eval_error_le`)**: structural error propagation
   discharging the coefficient no-wrap guard automatically via `abs_coeffs_int_le_of_embedInt`.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.centerLiftPoly`.
* `Cslib.Crypto.RLWE.CKKS.encrypt`, `Cslib.Crypto.RLWE.CKKS.decrypt`,
  `Cslib.Crypto.RLWE.CKKS.IsKSK`, `Cslib.Crypto.RLWE.CKKS.QuadCiphertext`,
  `Cslib.Crypto.RLWE.CKKS.tensorMul`, `Cslib.Crypto.RLWE.CKKS.relin`,
  `Cslib.Crypto.RLWE.CKKS.mulRelin`, `Cslib.Crypto.RLWE.CKKS.rescale`,
  `Cslib.Crypto.RLWE.CKKS.rotate`.
* `Cslib.Crypto.RLWE.CKKS.LeveledParams`, `Cslib.Crypto.RLWE.CKKS.Circuit`.

## Main results

* `Cslib.Crypto.RLWE.CKKS.add_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.mulRelin_error_le`, `Cslib.Crypto.RLWE.CKKS.rescale_phase_error_le`,
  `Cslib.Crypto.RLWE.CKKS.rotate_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.mulRescale_phase_and_error_le`.
* `Cslib.Crypto.RLWE.CKKS.decrypt_approx_error_le`,
  `Cslib.Crypto.RLWE.CKKS.circuit_eval_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.approx_eval_error_le`.

## Scope

* `[CheonKimKimSong2017]` is cited as background context; no internal section or lemma locators
  have been independently verified against the published PDF, and no `register_result` claim is
  made.
* Material differences from `[CheonKimKimSong2017]`:
  1. `encrypt` is symmetric (`⟨a, a * s + m + e⟩`), not public-key encryption
     (`pk = (-a * s + e, a)`, `ct = v * pk + (m + e₀, e₁)`).
  2. `relin`, `mulRelin`, and `rotate` use base-`2^b` gadget key-switching (`polyDecomp` from
     `KeySwitch`) rather than CKKS's special-modulus (`P * q_L`) modulus-raising key-switching.
  3. Input encoding (`encode`) uses deterministic coefficientwise rounding rather than
     coordinate-wise random rounding in `σ(R)`.
  4. All error bounds are deterministic worst-case bounds rather than high-probability / sparse
     secret bounds.

## References

* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017]
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto Cslib.Crypto.RLWE

/-! ### Centered Integer Lift -/

/-- Coefficientwise centered integer lift `(-q/2, q/2]` of `p : Negacyclic (ZMod q) d`. -/
@[expose] def centerLiftPoly {d q : ℕ} (p : Negacyclic (ZMod q) d) : Negacyclic ℤ d :=
  Negacyclic.ofCoeffs fun i => ZMod.valMinAbs (p.coeffs i)

@[simp] theorem coeffs_centerLiftPoly {d q : ℕ} (p : Negacyclic (ZMod q) d) (i : Fin d) :
    (centerLiftPoly p).coeffs i = ZMod.valMinAbs (p.coeffs i) := rfl

@[simp] theorem castPoly_centerLiftPoly {d q : ℕ} (p : Negacyclic (ZMod q) d) :
    castPoly (q := q) (centerLiftPoly p) = p := by
  ext i
  simp [castPoly, centerLiftPoly]

/-- No-wrap recovery of an integer polynomial from its reduction modulo `q`: if every coefficient
satisfies `2 * |v.coeffs i| < q`, then `centerLiftPoly (castPoly v) = v`. -/
theorem centerLiftPoly_castPoly_eq {d q : ℕ} {v : Negacyclic ℤ d}
    (hv : ∀ i : Fin d, 2 * |v.coeffs i| < (q : ℤ)) :
    centerLiftPoly (castPoly (q := q) v) = v := by
  ext i
  simp only [coeffs_centerLiftPoly, castPoly, coeffs_mapPoly, eq_intCast]
  have hvi := hv i
  have hq : 0 < q := by have := abs_nonneg (v.coeffs i); omega
  have : NeZero q := ⟨hq.ne'⟩
  obtain ⟨k, hk⟩ : (q : ℤ) ∣ ZMod.valMinAbs (v.coeffs i : ZMod q) - v.coeffs i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, ZMod.coe_valMinAbs, sub_self]
  have hle : 2 * |ZMod.valMinAbs (v.coeffs i : ZMod q)| ≤ (q : ℤ) := by
    have hnat := ZMod.natAbs_valMinAbs_le (v.coeffs i : ZMod q)
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Int.natCast_natAbs] using
      (Int.ofNat_le.mpr (by omega) :
        ((2 * (ZMod.valMinAbs (v.coeffs i : ZMod q)).natAbs : ℕ) : ℤ) ≤ (q : ℤ))
  have habs : |ZMod.valMinAbs (v.coeffs i : ZMod q) - v.coeffs i| < (q : ℤ) := by
    linarith [abs_sub (ZMod.valMinAbs (v.coeffs i : ZMod q)) (v.coeffs i)]
  rw [hk, abs_mul, abs_of_pos (Int.natCast_pos.mpr hq)] at habs
  have hk_bounds := abs_lt.mp (by nlinarith : |k| < 1)
  have hk0 : k = 0 := by omega
  rw [hk0, mul_zero] at hk
  linarith

/-- Real-guard form of `centerLiftPoly_castPoly_eq`: if `∀ i, |(v.coeffs i : ℝ)| < q / 2`,
then `centerLiftPoly (castPoly v) = v`. -/
theorem centerLiftPoly_castPoly_eq_of_real {d q : ℕ} {v : Negacyclic ℤ d}
    (hv : ∀ i : Fin d, |(v.coeffs i : ℝ)| < (q : ℝ) / 2) :
    centerLiftPoly (castPoly (q := q) v) = v :=
  centerLiftPoly_castPoly_eq fun i => by
    exact_mod_cast (show (2 : ℝ) * |(v.coeffs i : ℝ)| < q by linarith [hv i])

/-! ### Encryption, Decryption, Addition, Multiplication, Rescaling, and Rotation -/

/-- Symmetric CKKS RLWE encryption `⟨a, a * s + m + e⟩` mod `q`. -/
def encrypt {d q : ℕ} (s a : Negacyclic (ZMod q) d)
    (m e : Negacyclic ℤ d) : Ciphertext d q :=
  ⟨a, a * s + castPoly m + castPoly e⟩

theorem encrypt_eq {d q : ℕ} (s a : Negacyclic (ZMod q) d) (m e : Negacyclic ℤ d) :
    encrypt s a m e = ⟨a, a * s + castPoly m + castPoly e⟩ := by rfl

theorem phase_encrypt {d q : ℕ} (s a : Negacyclic (ZMod q) d) (m e : Negacyclic ℤ d) :
    (encrypt s a m e).phase s = castPoly (m + e) := by
  simp only [Ciphertext.phase, encrypt, map_add]
  ring

/-- CKKS approximate decryption: centers `ct.phase s` to `(-q/2, q/2]` and decodes at `Δ`. -/
noncomputable def decrypt {d q : ℕ} (hd : d ≠ 0) (Δ : ℝ)
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q) : Fin (d / 2) → ℂ :=
  decode hd Δ (centerLiftPoly (ct.phase s))

@[simp] theorem decrypt_apply {d q : ℕ} (hd : d ≠ 0) (Δ : ℝ) (s : Negacyclic (ZMod q) d)
    (ct : Ciphertext d q) (j : Fin (d / 2)) :
    decrypt hd Δ s ct j = decode hd Δ (centerLiftPoly (ct.phase s)) j := by rfl

/-- Predicate asserting that `ksk` is a valid base-`2^b` CKKS key-switching key from `s_in` to `s`
with integer noise vector `e_int`. -/
@[expose] def IsKSK {d q ℓ : ℕ} (b : ℕ) (s s_in : Negacyclic (ZMod q) d)
    (ksk : KeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d) : Prop :=
  ∀ j : Fin ℓ,
    (ksk.entries j).phase s = (2 ^ (j.val * b) : ZMod q) • s_in + castPoly (e_int j)

/-- Exact phase and canonical-embedding error bound for homomorphic addition `ct₁ + ct₂`. -/
theorem add_phase_and_error_le {d q : ℕ} (hd : d ≠ 0) (s : Negacyclic (ZMod q) d)
    (ct₁ ct₂ : Ciphertext d q) (m₁ m₂ e₁ e₂ : Negacyclic ℤ d) {B₁ B₂ : ℝ}
    (hph₁ : ct₁.phase s = castPoly (m₁ + e₁)) (hph₂ : ct₂.phase s = castPoly (m₂ + e₂))
    (hB₁ : ∀ j : Fin (d / 2), ‖embedInt hd e₁ j‖ ≤ B₁)
    (hB₂ : ∀ j : Fin (d / 2), ‖embedInt hd e₂ j‖ ≤ B₂) :
    (ct₁ + ct₂).phase s = castPoly ((m₁ + m₂) + (e₁ + e₂)) ∧
      ∀ j : Fin (d / 2), ‖embedInt hd (e₁ + e₂) j‖ ≤ B₁ + B₂ := by
  refine ⟨?_, fun j => ?_⟩
  · rw [Ciphertext.phase_add, hph₁, hph₂, ← map_add]
    congr 1
    ring
  · rw [map_add, Pi.add_apply]
    exact (norm_add_le _ _).trans (add_le_add (hB₁ j) (hB₂ j))

/-- A three-component quadratic CKKS ciphertext with phase `c0 - c1 * s + c2 * s^2`. -/
@[ext]
structure QuadCiphertext (d q : ℕ) where
  /-- Constant term (`b₁ * b₂`). -/
  c0 : Negacyclic (ZMod q) d
  /-- Linear term (`a₁ * b₂ + a₂ * b₁`). -/
  c1 : Negacyclic (ZMod q) d
  /-- Quadratic term (`a₁ * a₂`). -/
  c2 : Negacyclic (ZMod q) d

/-- Quadratic decryption phase `c0 - c1 * s + c2 * s^2`. -/
def QuadCiphertext.phase {d q : ℕ} (s : Negacyclic (ZMod q) d)
    (qct : QuadCiphertext d q) : Negacyclic (ZMod q) d :=
  qct.c0 - qct.c1 * s + qct.c2 * s ^ 2

theorem QuadCiphertext.phase_eq {d q : ℕ} (s : Negacyclic (ZMod q) d) (qct : QuadCiphertext d q) :
    qct.phase s = qct.c0 - qct.c1 * s + qct.c2 * s ^ 2 := by rfl

/-- CKKS tensor product of two RLWE ciphertexts into a quadratic ciphertext. -/
def tensorMul {d q : ℕ} (ct₁ ct₂ : Ciphertext d q) : QuadCiphertext d q where
  c0 := ct₁.body * ct₂.body
  c1 := ct₁.mask * ct₂.body + ct₂.mask * ct₁.body
  c2 := ct₁.mask * ct₂.mask

theorem tensorMul_eq {d q : ℕ} (ct₁ ct₂ : Ciphertext d q) :
    tensorMul ct₁ ct₂ =
      ⟨ct₁.body * ct₂.body, ct₁.mask * ct₂.body + ct₂.mask * ct₁.body,
        ct₁.mask * ct₂.mask⟩ := by rfl

theorem phase_tensorMul {d q : ℕ} (s : Negacyclic (ZMod q) d) (ct₁ ct₂ : Ciphertext d q) :
    (tensorMul ct₁ ct₂).phase s = ct₁.phase s * ct₂.phase s := by
  simp only [QuadCiphertext.phase, tensorMul, Ciphertext.phase]
  ring

/-- CKKS relinearization via `keySwitch` from `s^2` back to `s`. -/
def relin {d q : ℕ} (b ℓ : ℕ) (rlk : KeySwitchKey d q ℓ)
    (qct : QuadCiphertext d q) : Ciphertext d q :=
  ⟨qct.c1, qct.c0⟩ - keySwitch b ℓ rlk ⟨qct.c2, 0⟩

theorem relin_eq {d q : ℕ} (b ℓ : ℕ) (rlk : KeySwitchKey d q ℓ) (qct : QuadCiphertext d q) :
    relin b ℓ rlk qct = ⟨qct.c1, qct.c0⟩ - keySwitch b ℓ rlk ⟨qct.c2, 0⟩ := by rfl

/-- CKKS homomorphic multiplication followed by relinearization. -/
def mulRelin {d q : ℕ} (b ℓ : ℕ) (rlk : KeySwitchKey d q ℓ)
    (ct₁ ct₂ : Ciphertext d q) : Ciphertext d q :=
  relin b ℓ rlk (tensorMul ct₁ ct₂)

theorem mulRelin_eq {d q : ℕ} (b ℓ : ℕ) (rlk : KeySwitchKey d q ℓ)
    (ct₁ ct₂ : Ciphertext d q) :
    mulRelin b ℓ rlk ct₁ ct₂ = relin b ℓ rlk (tensorMul ct₁ ct₂) := by rfl

/-- Relinearization phase identity and sharp `ℓ_∞` noise bound
`‖e_ks‖_∞ ≤ ℓ * d * (2 ^ b - 1) * B_ksk`. -/
theorem relin_phase_and_noise_le {d q : ℕ} [NeZero q] (b ℓ B_ksk : ℕ)
    (hq : q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) d) (rlk : KeySwitchKey d q ℓ)
    (e_int : Fin ℓ → Negacyclic ℤ d) (hrlk : IsKSK b s (s ^ 2) rlk e_int)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk) (qct : QuadCiphertext d q) :
    let e_ks := polyDecomp b ℓ qct.c2 ⬝ᵥ e_int
    (relin b ℓ rlk qct).phase s = qct.phase s + castPoly e_ks ∧
      ∀ i : Fin d, |e_ks.coeffs i| ≤ ℓ * d * (2 ^ b - 1 : ℕ) * B_ksk := by
  obtain ⟨hks_ph, hks_bd⟩ := phase_keySwitch_noise_le b ℓ B_ksk hq s (s ^ 2) rlk
    e_int hrlk he ⟨qct.c2, 0⟩
  refine ⟨?_, hks_bd⟩
  rw [relin, Ciphertext.phase_sub, hks_ph]
  simp only [Ciphertext.phase, QuadCiphertext.phase]
  ring

private theorem norm_embedInt_ks_le {d b ℓ B_ksk : ℕ} (hd : d ≠ 0) (e_ks : Negacyclic ℤ d)
    (hbd : ∀ i : Fin d, |e_ks.coeffs i| ≤ ℓ * d * (2 ^ b - 1 : ℕ) * B_ksk)
    (j : Fin (d / 2)) :
    ‖embedInt hd e_ks j‖ ≤
      (d : ℝ) * (ℓ : ℝ) * (d : ℝ) * ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ) := by
  have h := norm_embedInt_le hd e_ks (fun i => by
    have hi : |(e_ks.coeffs i : ℝ)| ≤ ((ℓ * d * (2 ^ b - 1 : ℕ) * B_ksk : ℕ) : ℝ) := by
      exact_mod_cast hbd i
    simpa only [Nat.cast_mul] using hi) j
  linarith

private theorem norm_mul_approx_add_le {a b x y k : ℂ} {M₁ M₂ E₁ E₂ K : ℝ}
    (hM₁ : ‖a‖ ≤ M₁) (hM₂ : ‖b‖ ≤ M₂) (hE₁ : ‖x - a‖ ≤ E₁) (hE₂ : ‖y - b‖ ≤ E₂)
    (hK : ‖k‖ ≤ K) : ‖x * y + k - a * b‖ ≤ M₁ * E₂ + M₂ * E₁ + E₁ * E₂ + K := by
  let t₁ := a * (y - b)
  let t₂ := b * (x - a)
  let t₃ := (x - a) * (y - b)
  rw [show x * y + k - a * b = t₁ + t₂ + t₃ + k by simp only [t₁, t₂, t₃]; ring]
  have hm (u v : ℂ) {U V : ℝ} (hu : ‖u‖ ≤ U) (hv : ‖v‖ ≤ V) : ‖u * v‖ ≤ U * V := by
    rw [norm_mul]
    exact mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu)
  linarith [norm_add_le (t₁ + t₂ + t₃) k, norm_add_le (t₁ + t₂) t₃, norm_add_le t₁ t₂,
    hm a (y - b) hM₁ hE₂, hm b (x - a) hM₂ hE₁, hm (x - a) (y - b) hE₁ hE₂]

/-- CKKS multiplication + relinearization error bound:
`‖σ(e_mul) j‖ ≤ ‖σ(m₁) j‖ * B₂ + ‖σ(m₂) j‖ * B₁ + B₁ * B₂ + d * ℓ * d * (2^b - 1) * B_ksk`. -/
theorem mulRelin_error_le {d q : ℕ} [NeZero q] (hd : d ≠ 0) (b ℓ B_ksk : ℕ)
    (hq : q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) d) (rlk : KeySwitchKey d q ℓ)
    (e_int : Fin ℓ → Negacyclic ℤ d) (hrlk : IsKSK b s (s ^ 2) rlk e_int)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (ct₁ ct₂ : Ciphertext d q) (m₁ m₂ e₁ e₂ : Negacyclic ℤ d) {B₁ B₂ : ℝ}
    (hph₁ : ct₁.phase s = castPoly (m₁ + e₁))
    (hph₂ : ct₂.phase s = castPoly (m₂ + e₂))
    (hB₁ : ∀ j : Fin (d / 2), ‖embedInt hd e₁ j‖ ≤ B₁)
    (hB₂ : ∀ j : Fin (d / 2), ‖embedInt hd e₂ j‖ ≤ B₂) :
    let e_ks := polyDecomp b ℓ (ct₁.mask * ct₂.mask) ⬝ᵥ e_int
    let e_mul := m₁ * e₂ + m₂ * e₁ + e₁ * e₂ + e_ks
    (mulRelin b ℓ rlk ct₁ ct₂).phase s = castPoly (m₁ * m₂ + e_mul) ∧
      ∀ j : Fin (d / 2), ‖embedInt hd e_mul j‖ ≤
        ‖embedInt hd m₁ j‖ * B₂ + ‖embedInt hd m₂ j‖ * B₁ + B₁ * B₂ +
          (d : ℝ) * (ℓ : ℝ) * (d : ℝ) * ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ) := by
  obtain ⟨hrel_ph, hrel_bd⟩ := relin_phase_and_noise_le b ℓ B_ksk hq s rlk e_int
    hrlk he (tensorMul ct₁ ct₂)
  refine ⟨?_, fun j => ?_⟩
  · rw [mulRelin, hrel_ph, phase_tensorMul, hph₁, hph₂, ← map_mul, ← map_add]
    congr 1
    simp only [tensorMul]
    ring
  · have hks := norm_embedInt_ks_le hd _ hrel_bd j
    dsimp only [tensorMul] at hks
    have hmain := norm_mul_approx_add_le (le_refl ‖embedInt hd m₁ j‖)
      (le_refl ‖embedInt hd m₂ j‖)
      (by simpa only [add_sub_cancel_left] using hB₁ j :
        ‖(embedInt hd m₁ j + embedInt hd e₁ j) - embedInt hd m₁ j‖ ≤ B₁)
      (by simpa only [add_sub_cancel_left] using hB₂ j :
        ‖(embedInt hd m₂ j + embedInt hd e₂ j) - embedInt hd m₂ j‖ ≤ B₂) hks
    convert hmain using 2
    simp only [map_add, map_mul, Pi.add_apply, Pi.mul_apply]
    ring

/-- CKKS rescaling from modulus `q` to modulus `q'`: coefficientwise nearest-integer scaling via
`ZMod.modulusSwitch`. -/
def rescale {d : ℕ} (q q' : ℕ) (ct : Ciphertext d q) : Ciphertext d q' where
  mask := Negacyclic.ofCoeffs fun i => ZMod.modulusSwitch q' (ct.mask.coeffs i)
  body := Negacyclic.ofCoeffs fun i => ZMod.modulusSwitch q' (ct.body.coeffs i)

@[simp] theorem rescale_mask_coeffs {d : ℕ} (q q' : ℕ) (ct : Ciphertext d q) (i : Fin d) :
    (rescale q q' ct).mask.coeffs i = ZMod.modulusSwitch q' (ct.mask.coeffs i) := by rfl

@[simp] theorem rescale_body_coeffs {d : ℕ} (q q' : ℕ) (ct : Ciphertext d q) (i : Fin d) :
    (rescale q q' ct).body.coeffs i = ZMod.modulusSwitch q' (ct.body.coeffs i) := by rfl

/-- CKKS rescaling phase and `ℓ₁`-sharp error bound, derived from
`exists_moduleLWEModulusSwitch_phase_of_intCast`: rescaling `ct` from `q` to `q'` maps phase `v`
to `v' = (q' / q) • v + e_rs` (exact over `ℝ`) with coefficient error
`|e_rs.coeffs i| ≤ (1 + ∑ l, |s.coeffs l|) / 2` and canonical-embedding error
`‖σ(e_rs) j‖ ≤ d * (1 + ∑ l, |s.coeffs l|) / 2`. -/
theorem rescale_phase_error_le {d q q' : ℕ} [NeZero q] (hd : d ≠ 0)
    (s : Negacyclic ℤ d) (ct : Ciphertext d q) (v : Negacyclic ℤ d)
    (hph : ct.phase (castPoly (q := q) s) = castPoly (q := q) v) :
    ∃ (v' : Negacyclic ℤ d) (e_rs : Negacyclic ℝ d),
      (rescale q q' ct).phase (castPoly (q := q') s) = castPoly (q := q') v' ∧
      mapPoly (Int.castRingHom ℝ) v' =
        ((q' : ℝ) / (q : ℝ)) • mapPoly (Int.castRingHom ℝ) v + e_rs ∧
      (∀ i : Fin d, |e_rs.coeffs i| ≤ (1 + ∑ l : Fin d, |(s.coeffs l : ℝ)|) / 2) ∧
      (∀ j : Fin (d / 2),
        ‖canonicalEmbed d hd (mapPoly Complex.ofRealHom e_rs) j‖ ≤
          (d : ℝ) * ((1 + ∑ l : Fin d, |(s.coeffs l : ℝ)|) / 2)) := by
  by_cases hq' : q' = 0
  · subst hq'
    refine ⟨0, 0, ?_, by simp, ?_, ?_⟩
    · have h0 : ∀ p : Negacyclic (ZMod q) d,
          Negacyclic.ofCoeffs (fun i => ZMod.modulusSwitch 0 (p.coeffs i)) = 0 := fun p => by
        ext i
        simp [ZMod.modulusSwitch]
      simp [Ciphertext.phase, rescale, h0]
    · intro _
      simp only [Negacyclic.coeffs_zero, Pi.zero_apply, abs_zero]
      positivity
    · intro _
      simp only [map_zero, norm_zero, Pi.zero_apply]
      positivity
  · let mct : ModuleLWECiphertext 1 d q := (fun _ => ct.mask.coeffs, ct.body.coeffs)
    let ms : Fin 1 → Fin d → ℤ := fun _ => s.coeffs
    have hs_cast (q₀ : ℕ) : (castPoly (q := q₀) s).coeffs = fun l => (s.coeffs l : ZMod q₀) :=
      funext fun l => by simp [castPoly]
    have he : (fun i => (v.coeffs i : ZMod q)) =
        mct.2 - innerPoly mct.1 (fun j l => (ms j l : ZMod q)) := funext fun i => by
      have hi := congrArg (fun p : Negacyclic (ZMod q) d => p.coeffs i) hph.symm
      simpa only [mct, ms, Ciphertext.phase, hs_cast q, castPoly, coeffs_mapPoly, eq_intCast,
        Negacyclic.coeffs_sub, Negacyclic.coeffs_mul, Pi.sub_apply, innerPoly,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] using hi
    obtain ⟨e', he'_ph, he'_near, _⟩ := exists_moduleLWEModulusSwitch_phase_of_intCast
      (NeZero.pos q) (Nat.pos_of_ne_zero hq') mct ms v.coeffs he
    let v' : Negacyclic ℤ d := Negacyclic.ofCoeffs e'
    let e_rs : Negacyclic ℝ d :=
      mapPoly (Int.castRingHom ℝ) v' - ((q' : ℝ) / (q : ℝ)) • mapPoly (Int.castRingHom ℝ) v
    have he_coeff : ∀ i : Fin d, |e_rs.coeffs i| ≤ (1 + ∑ l : Fin d, |(s.coeffs l : ℝ)|) / 2 :=
      fun i => by
        have hq := he'_near i
        simp only [ms, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hq
        have hr : (((e' i : ℚ) - (q' : ℚ) / (q : ℚ) * (v.coeffs i : ℚ) : ℚ) : ℝ) =
            e_rs.coeffs i := by
          simp [e_rs, v']
        rw [← hr, ← Rat.cast_abs]
        exact_mod_cast hq
    refine ⟨v', e_rs, ?_, by simp [e_rs], he_coeff, fun j =>
      norm_canonicalEmbed_le d hd _ (fun k => by
        simp only [coeffs_mapPoly, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs]
        exact he_coeff k) j⟩
    ext i
    simpa only [mct, ms, moduleLWEModulusSwitch, rescale, Ciphertext.phase, hs_cast q', castPoly,
      coeffs_mapPoly, eq_intCast, Negacyclic.coeffs_sub, Negacyclic.coeffs_mul, Pi.sub_apply,
      innerPoly, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, v'] using
      congrFun he'_ph i

/-- CKKS cyclic 1-slot homomorphic rotation via `automorphKeySwitch` with `k = 5`. -/
def rotate {d q : ℕ} (b ℓ : ℕ)
    (rk : KeySwitchKey d q ℓ) (ct : Ciphertext d q) : Ciphertext d q :=
  automorphKeySwitch b ℓ 5 odd_five rk ct

theorem rotate_eq {d q : ℕ} (b ℓ : ℕ) (rk : KeySwitchKey d q ℓ) (ct : Ciphertext d q) :
    rotate b ℓ rk ct = automorphKeySwitch b ℓ 5 odd_five rk ct := by rfl

/-- CKKS cyclic rotation phase and error bound: `rotate` shifts every slot by `+1 mod d/2`
with purely additive key-switching error `d * ℓ * d * (2^b - 1) * B_ksk`. -/
theorem rotate_phase_and_error_le {m q : ℕ} [NeZero q] (hm : 1 ≤ m) (b ℓ B_ksk : ℕ)
    (hq : q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) (2 ^ m)) (rk : KeySwitchKey (2 ^ m) q ℓ)
    (e_int : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrk : IsKSK b s (galoisAutomorph 5 odd_five s) rk e_int)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext (2 ^ m) q) (msg err : Negacyclic ℤ (2 ^ m)) {B : ℝ}
    (hph : ct.phase s = castPoly (msg + err))
    (hB : ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) err j‖ ≤ B) :
    let hd := pow_ne_zero m two_ne_zero
    let e_ks := polyDecomp b ℓ (galoisAutomorph 5 odd_five ct.mask) ⬝ᵥ e_int
    let e_rot := galoisAutomorph 5 odd_five err - e_ks
    (rotate b ℓ rk ct).phase s =
        castPoly (galoisAutomorph 5 odd_five msg + e_rot) ∧
      (∀ j : Fin (2 ^ m / 2),
        embedInt hd (galoisAutomorph 5 odd_five msg) j =
          embedInt hd msg ⟨(j.val + 1) % (2 ^ m / 2), Nat.mod_lt _ (halfDim_pos hm)⟩) ∧
      (∀ j : Fin (2 ^ m / 2),
        ‖embedInt hd e_rot j‖ ≤
          B + ((2 ^ m : ℕ) : ℝ) * (ℓ : ℝ) * ((2 ^ m : ℕ) : ℝ) *
            ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ)) := by
  let hd := pow_ne_zero m two_ne_zero
  obtain ⟨hks_ph, hks_bd⟩ := phase_automorphKeySwitch_noise_le b ℓ B_ksk hq 5 odd_five
    s rk e_int hrk he ct
  refine ⟨?_, fun j => by
    simp only [embedInt_apply, mapPoly_galoisAutomorph, canonicalEmbed_automorph_five hm],
    fun j => ?_⟩
  · rw [rotate, hks_ph, hph, ← mapPoly_galoisAutomorph, map_add, ← map_sub, add_sub_assoc]
  · have hks := norm_embedInt_ks_le hd _ hks_bd j
    have herr_rot : ‖embedInt hd (galoisAutomorph 5 odd_five err) j‖ ≤ B := by
      rw [embedInt_apply, mapPoly_galoisAutomorph, canonicalEmbed_automorph_five hm,
        ← embedInt_apply]
      exact hB _
    simp only [map_sub, Pi.sub_apply]
    linarith [norm_sub_le (embedInt hd (galoisAutomorph 5 odd_five err) j)
      (embedInt hd (polyDecomp b ℓ (galoisAutomorph 5 odd_five ct.mask) ⬝ᵥ e_int) j)]

/-! ### Approximate Decryption and Leveled Circuit Evaluation -/

/-- CKKS approximate decryption bound: if `ct.phase s = castPoly v` without wrap-around
(`‖v‖_∞ < q / 2`) and `‖σ(v) j - Δ * target j‖ ≤ B` for `Δ > 0`, then
`‖decrypt hd Δ s ct j - target j‖ ≤ B / Δ`. -/
theorem decrypt_approx_error_le {d q : ℕ} (hd : d ≠ 0) {Δ : ℝ} (hΔ : 0 < Δ)
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q) (v : Negacyclic ℤ d)
    (target : Fin (d / 2) → ℂ) {B : ℝ}
    (hph : ct.phase s = castPoly (q := q) v)
    (hnowrap : ∀ i : Fin d, |(v.coeffs i : ℝ)| < (q : ℝ) / 2)
    (herr : ∀ j : Fin (d / 2), ‖embedInt hd v j - (Δ : ℂ) * target j‖ ≤ B)
    (j : Fin (d / 2)) :
    ‖decrypt hd Δ s ct j - target j‖ ≤ B / Δ := by
  have hΔC : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
  rw [decrypt, hph, centerLiftPoly_castPoly_eq_of_real hnowrap,
    show decode hd Δ v j - target j =
        ((Δ : ℂ)⁻¹) * (embedInt hd v j - (Δ : ℂ) * target j) by
      simp only [decode_apply, embedInt_apply]; field_simp [hΔC],
    norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΔ, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (herr j) hΔ.le

/-- Parameters for a leveled CKKS circuit with modulus chain `q`, scale chain `Δ`, base-`2^b`
key-switching gadget `(b, ksLen, kskBound)`, secret bound `secretBound`, and fresh noise bound
`freshBound`. -/
structure LeveledParams (m : ℕ) where
  /-- Ciphertext modulus at level `ℓ`. -/
  q : ℕ → ℕ
  /-- Positivity of every level modulus. -/
  q_pos : ∀ ℓ, 0 < q ℓ
  /-- Scaling factor at level `ℓ`. -/
  Δ : ℕ → ℝ
  /-- Positivity of every level scale. -/
  Δ_pos : ∀ ℓ, 0 < Δ ℓ
  /-- Rescaling compatibility `Δ ℓ = (q ℓ / q (ℓ + 1)) * (Δ (ℓ + 1))^2`. -/
  scale_step : ∀ ℓ, Δ ℓ = ((q ℓ : ℝ) / (q (ℓ + 1) : ℝ)) * (Δ (ℓ + 1)) ^ 2
  /-- Base exponent `b` of the `2^b` key-switching gadget. -/
  b : ℕ
  /-- Number of gadget digits at level `ℓ`. -/
  ksLen : ℕ → ℕ
  /-- Gadget completeness `q ℓ ≤ 2 ^ (ksLen ℓ * b)`. -/
  q_le_gadget : ∀ ℓ, q ℓ ≤ 2 ^ (ksLen ℓ * b)
  /-- `ℓ_∞` noise bound on key-switching keys. -/
  kskBound : ℕ
  /-- `ℓ_∞` norm bound on the secret key polynomial. -/
  secretBound : ℕ
  /-- Canonical-embedding `ℓ_∞` bound on fresh encryption noise. -/
  freshBound : ℝ

/-- Leveled CKKS arithmetic circuits supporting fresh inputs, homomorphic addition, multiplication
with relinearization and rescaling, and cyclic slot rotation (`τ_5`). -/
inductive Circuit (m : ℕ) : ℕ → Type
  /-- Fresh encrypted input at level `ℓ` with index `idx`. -/
  | input (ℓ : ℕ) (idx : ℕ) : Circuit m ℓ
  /-- Homomorphic addition at level `ℓ`. -/
  | add {ℓ : ℕ} (c₁ c₂ : Circuit m ℓ) : Circuit m ℓ
  /-- Homomorphic multiplication, relinearization, and rescaling from level `ℓ + 1` to `ℓ`. -/
  | mulRescale {ℓ : ℕ} (c₁ c₂ : Circuit m (ℓ + 1)) : Circuit m ℓ
  /-- Cyclic 1-slot rotation (`τ_5`) at level `ℓ`. -/
  | rotate {ℓ : ℕ} (c : Circuit m ℓ) : Circuit m ℓ

/-- Exact plaintext slot-vector semantics of a `Circuit`. -/
@[expose] def Circuit.evalPlain {m : ℕ} (hm : 1 ≤ m)
    (inputs : (ℓ : ℕ) → ℕ → Fin (2 ^ m / 2) → ℂ) :
    {ℓ : ℕ} → Circuit m ℓ → Fin (2 ^ m / 2) → ℂ
  | _, .input ℓ idx => inputs ℓ idx
  | _, .add c₁ c₂ => fun j => c₁.evalPlain hm inputs j + c₂.evalPlain hm inputs j
  | _, .mulRescale c₁ c₂ => fun j => c₁.evalPlain hm inputs j * c₂.evalPlain hm inputs j
  | _, .rotate c => fun j =>
      c.evalPlain hm inputs ⟨(j.val + 1) % (2 ^ m / 2), Nat.mod_lt _ (halfDim_pos hm)⟩

/-- Homomorphic ciphertext evaluation of a `Circuit`. -/
@[expose] def Circuit.evalCt {m : ℕ} (P : LeveledParams m)
    (rlk rotk : (ℓ : ℕ) → KeySwitchKey (2 ^ m) (P.q ℓ) (P.ksLen ℓ))
    (inCt : (ℓ : ℕ) → ℕ → Ciphertext (2 ^ m) (P.q ℓ)) :
    {ℓ : ℕ} → Circuit m ℓ → Ciphertext (2 ^ m) (P.q ℓ)
  | _, .input ℓ idx => inCt ℓ idx
  | _, .add c₁ c₂ => c₁.evalCt P rlk rotk inCt + c₂.evalCt P rlk rotk inCt
  | ℓ, .mulRescale c₁ c₂ =>
      rescale (P.q (ℓ + 1)) (P.q ℓ)
        (mulRelin P.b (P.ksLen (ℓ + 1)) (rlk (ℓ + 1))
          (c₁.evalCt P rlk rotk inCt) (c₂.evalCt P rlk rotk inCt))
  | ℓ, .rotate c =>
      CKKS.rotate P.b (P.ksLen ℓ) (rotk ℓ) (c.evalCt P rlk rotk inCt)

/-- Slot-magnitude bound propagated structurally through a `Circuit`. -/
@[expose] noncomputable def Circuit.plainBound {m : ℕ}
    (inMag : ℕ → ℕ → ℝ) : {ℓ : ℕ} → Circuit m ℓ → ℝ
  | _, .input ℓ idx => inMag ℓ idx
  | _, .add c₁ c₂ => c₁.plainBound inMag + c₂.plainBound inMag
  | _, .mulRescale c₁ c₂ => c₁.plainBound inMag * c₂.plainBound inMag
  | _, .rotate c => c.plainBound inMag

/-- Unscaled canonical-embedding error bound `‖σ(v) j - Δ ℓ * f(z) j‖ ≤ errorBound` propagated
structurally through a `Circuit`. -/
@[expose] noncomputable def Circuit.errorBound {m : ℕ} (P : LeveledParams m)
    (inMag : ℕ → ℕ → ℝ) : {ℓ : ℕ} → Circuit m ℓ → ℝ
  | _, .input _ _ => ((2 ^ m : ℕ) : ℝ) / 2 + P.freshBound
  | _, .add c₁ c₂ => c₁.errorBound P inMag + c₂.errorBound P inMag
  | ℓ, .mulRescale c₁ c₂ =>
      let dR : ℝ := (2 ^ m : ℕ)
      let E₁ := c₁.errorBound P inMag
      let E₂ := c₂.errorBound P inMag
      let M₁ := c₁.plainBound inMag
      let M₂ := c₂.plainBound inMag
      let E_ks :=
        dR * (P.ksLen (ℓ + 1) : ℝ) * dR * ((2 ^ P.b - 1 : ℕ) : ℝ) * (P.kskBound : ℝ)
      ((P.q ℓ : ℝ) / (P.q (ℓ + 1) : ℝ)) *
          (P.Δ (ℓ + 1) * M₁ * E₂ + P.Δ (ℓ + 1) * M₂ * E₁ + E₁ * E₂ + E_ks) +
        (dR / 2) * (1 + dR * (P.secretBound : ℝ))
  | ℓ, .rotate c =>
      let dR : ℝ := (2 ^ m : ℕ)
      c.errorBound P inMag +
        dR * (P.ksLen ℓ : ℝ) * dR * ((2 ^ P.b - 1 : ℕ) : ℝ) * (P.kskBound : ℝ)

theorem Circuit.norm_evalPlain_le {m : ℕ} (hm : 1 ≤ m)
    (inputs : (ℓ : ℕ) → ℕ → Fin (2 ^ m / 2) → ℂ) (inMag : ℕ → ℕ → ℝ)
    (hin : ∀ ℓ idx j, ‖inputs ℓ idx j‖ ≤ inMag ℓ idx) :
    ∀ {ℓ : ℕ} (c : Circuit m ℓ) (j : Fin (2 ^ m / 2)),
      ‖c.evalPlain hm inputs j‖ ≤ c.plainBound inMag
  | _, .input ℓ idx, j => hin ℓ idx j
  | _, .add c₁ c₂, j => (norm_add_le _ _).trans
      (add_le_add (c₁.norm_evalPlain_le hm inputs inMag hin j)
        (c₂.norm_evalPlain_le hm inputs inMag hin j))
  | _, .mulRescale c₁ c₂, j => by
      simp only [Circuit.evalPlain, Circuit.plainBound, norm_mul]
      have h1 := c₁.norm_evalPlain_le hm inputs inMag hin j
      exact mul_le_mul h1 (c₂.norm_evalPlain_le hm inputs inMag hin j)
        (norm_nonneg _) ((norm_nonneg _).trans h1)
  | _, .rotate c, j => c.norm_evalPlain_le hm inputs inMag hin _

/-- Validity of evaluation keys (`rlk`, `rotk`) across all levels for a `LeveledParams`. -/
@[expose] def LeveledParams.ValidKeys {m : ℕ} (P : LeveledParams m)
    (s : Negacyclic ℤ (2 ^ m))
    (rlk rotk : (ℓ : ℕ) → KeySwitchKey (2 ^ m) (P.q ℓ) (P.ksLen ℓ)) : Prop :=
  (∀ i : Fin (2 ^ m), |s.coeffs i| ≤ P.secretBound) ∧
  (∀ ℓ, ∃ e_rlk : Fin (P.ksLen ℓ) → Negacyclic ℤ (2 ^ m),
    IsKSK P.b (castPoly (q := P.q ℓ) s) ((castPoly (q := P.q ℓ) s) ^ 2) (rlk ℓ) e_rlk ∧
    ∀ j i, |(e_rlk j).coeffs i| ≤ P.kskBound) ∧
  (∀ ℓ, ∃ e_rot : Fin (P.ksLen ℓ) → Negacyclic ℤ (2 ^ m),
    IsKSK P.b (castPoly (q := P.q ℓ) s)
      (galoisAutomorph 5 odd_five (castPoly (q := P.q ℓ) s))
      (rotk ℓ) e_rot ∧
    ∀ j i, |(e_rot j).coeffs i| ≤ P.kskBound)

/-- Validity of fresh input ciphertexts across all levels for a `LeveledParams`. -/
@[expose] def LeveledParams.ValidInputs {m : ℕ} (hm : 1 ≤ m) (P : LeveledParams m)
    (s : Negacyclic ℤ (2 ^ m)) (inputs : (ℓ : ℕ) → ℕ → Fin (2 ^ m / 2) → ℂ)
    (inCt : (ℓ : ℕ) → ℕ → Ciphertext (2 ^ m) (P.q ℓ)) : Prop :=
  ∀ ℓ idx, ∃ e_in : Negacyclic ℤ (2 ^ m),
    (inCt ℓ idx).phase (castPoly (q := P.q ℓ) s) =
      castPoly (q := P.q ℓ) (encode hm (P.Δ ℓ) (inputs ℓ idx) + e_in) ∧
    ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e_in j‖ ≤ P.freshBound

/-- Single-gate multiplication, relinearization, and rescaling phase and error bound: combines
`relin_phase_and_noise_le` and `rescale_phase_error_le` for arbitrary ciphertexts approximating
`z₁, z₂` at scale `Δ₁` and modulus `q` rescaled to `q'` with scale `Δ' = (q' / q) * Δ₁^2`. -/
theorem mulRescale_phase_and_error_le {d q q' : ℕ} [NeZero q] (hd : d ≠ 0)
    (b ℓ B_ksk B_s : ℕ) (hq : q ≤ 2 ^ (ℓ * b)) {Δ₁ Δ' M₁ M₂ E₁ E₂ : ℝ}
    (hΔ₁ : 0 < Δ₁) (hstep : Δ' = ((q' : ℝ) / (q : ℝ)) * Δ₁ ^ 2)
    (s : Negacyclic ℤ d) (hs : ∀ i : Fin d, |s.coeffs i| ≤ B_s)
    (rlk : KeySwitchKey d q ℓ) (e_rlk : Fin ℓ → Negacyclic ℤ d)
    (hrlk : IsKSK b (castPoly (q := q) s) ((castPoly (q := q) s) ^ 2) rlk e_rlk)
    (he_rlk : ∀ j i, |(e_rlk j).coeffs i| ≤ B_ksk)
    (ct₁ ct₂ : Ciphertext d q) (v₁ v₂ : Negacyclic ℤ d) (z₁ z₂ : Fin (d / 2) → ℂ)
    (hph₁ : ct₁.phase (castPoly (q := q) s) = castPoly (q := q) v₁)
    (hph₂ : ct₂.phase (castPoly (q := q) s) = castPoly (q := q) v₂)
    (hM₁ : ∀ j, ‖z₁ j‖ ≤ M₁) (hM₂ : ∀ j, ‖z₂ j‖ ≤ M₂)
    (hE₁ : ∀ j, ‖embedInt hd v₁ j - (Δ₁ : ℂ) * z₁ j‖ ≤ E₁)
    (hE₂ : ∀ j, ‖embedInt hd v₂ j - (Δ₁ : ℂ) * z₂ j‖ ≤ E₂) :
    ∃ v' : Negacyclic ℤ d,
      (rescale q q' (mulRelin b ℓ rlk ct₁ ct₂)).phase (castPoly (q := q') s) =
        castPoly (q := q') v' ∧
      ∀ j : Fin (d / 2),
        ‖embedInt hd v' j - (Δ' : ℂ) * (z₁ j * z₂ j)‖ ≤
          ((q' : ℝ) / (q : ℝ)) *
            (Δ₁ * M₁ * E₂ + Δ₁ * M₂ * E₁ + E₁ * E₂ +
              (d : ℝ) * (ℓ : ℝ) * (d : ℝ) * ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ)) +
          ((d : ℝ) / 2) * (1 + (d : ℝ) * (B_s : ℝ)) := by
  obtain ⟨hrel_ph, hrel_bd⟩ := relin_phase_and_noise_le b ℓ B_ksk hq (castPoly (q := q) s) rlk
    e_rlk hrlk he_rlk (tensorMul ct₁ ct₂)
  let e_ks := polyDecomp b ℓ (ct₁.mask * ct₂.mask) ⬝ᵥ e_rlk
  let v_mul : Negacyclic ℤ d := v₁ * v₂ + e_ks
  have hmul_ph : (mulRelin b ℓ rlk ct₁ ct₂).phase (castPoly (q := q) s) =
      castPoly (q := q) v_mul := by
    rw [mulRelin, hrel_ph, phase_tensorMul, hph₁, hph₂, ← map_mul, ← map_add]
    rfl
  obtain ⟨v', e_rs, hrs_ph, hrs_eq, _, hrs_emb⟩ :=
    rescale_phase_error_le (q' := q') hd s _ v_mul hmul_ph
  have hrs_emb_Bs (j : Fin (d / 2)) :
      ‖canonicalEmbed d hd (mapPoly Complex.ofRealHom e_rs) j‖ ≤
        ((d : ℝ) / 2) * (1 + (d : ℝ) * (B_s : ℝ)) := by
    have hsum : ∑ l : Fin d, |(s.coeffs l : ℝ)| ≤ (d : ℝ) * (B_s : ℝ) :=
      (Finset.sum_le_sum fun l _ => (by exact_mod_cast hs l : |(s.coeffs l : ℝ)| ≤ B_s)).trans_eq
        (by simp)
    exact (hrs_emb j).trans (by nlinarith)
  refine ⟨v', hrs_ph, fun j => ?_⟩
  let r : ℝ := (q' : ℝ) / (q : ℝ)
  have hr_nn : 0 ≤ r := by positivity
  have hscale (z : ℂ) {M : ℝ} (hM : ‖z‖ ≤ M) : ‖(Δ₁ : ℂ) * z‖ ≤ Δ₁ * M := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΔ₁]
    exact mul_le_mul_of_nonneg_left hM hΔ₁.le
  have hmul_err : ‖embedInt hd v_mul j - ((Δ₁ : ℂ) ^ 2) * (z₁ j * z₂ j)‖ ≤
      Δ₁ * M₁ * E₂ + Δ₁ * M₂ * E₁ + E₁ * E₂ +
        (d : ℝ) * (ℓ : ℝ) * (d : ℝ) * ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ) := by
    have h := norm_mul_approx_add_le (hscale (z₁ j) (hM₁ j)) (hscale (z₂ j) (hM₂ j))
      (hE₁ j) (hE₂ j) (norm_embedInt_ks_le hd e_ks hrel_bd j)
    convert h using 2
    simp only [v_mul, map_add, map_mul, Pi.add_apply, Pi.mul_apply]
    ring
  have hcastC : ∀ p : Negacyclic ℤ d, mapPoly (Int.castRingHom ℂ) p =
      mapPoly Complex.ofRealHom (mapPoly (Int.castRingHom ℝ) p) := fun p => by ext k; simp
  have hv'_emb : embedInt hd v' j = (r : ℂ) * embedInt hd v_mul j +
      canonicalEmbed d hd (mapPoly Complex.ofRealHom e_rs) j := by
    simp only [embedInt_apply, hcastC v', hrs_eq, map_add, mapPoly_smul,
      Complex.ofRealHom_eq_coe, canonicalEmbed_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, ← hcastC v_mul, r]
  have hstepC : (Δ' : ℂ) = (r : ℂ) * (Δ₁ : ℂ) ^ 2 := by exact_mod_cast hstep
  rw [show embedInt hd v' j - (Δ' : ℂ) * (z₁ j * z₂ j) =
        (r : ℂ) * (embedInt hd v_mul j - (Δ₁ : ℂ) ^ 2 * (z₁ j * z₂ j)) +
          canonicalEmbed d hd (mapPoly Complex.ofRealHom e_rs) j by
      rw [hv'_emb, hstepC]; ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hrs_emb_Bs j))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr_nn]
  exact mul_le_mul_of_nonneg_left hmul_err hr_nn

/-- Structural phase and canonical-embedding error invariant for `Circuit.evalCt`. -/
theorem circuit_eval_phase_and_error_le {m : ℕ} (hm : 1 ≤ m) (P : LeveledParams m)
    (s : Negacyclic ℤ (2 ^ m))
    (rlk rotk : (ℓ : ℕ) → KeySwitchKey (2 ^ m) (P.q ℓ) (P.ksLen ℓ))
    (inputs : (ℓ : ℕ) → ℕ → Fin (2 ^ m / 2) → ℂ) (inMag : ℕ → ℕ → ℝ)
    (inCt : (ℓ : ℕ) → ℕ → Ciphertext (2 ^ m) (P.q ℓ))
    (hkeys : P.ValidKeys s rlk rotk) (hinCt : P.ValidInputs hm s inputs inCt)
    (hinMag : ∀ ℓ idx j, ‖inputs ℓ idx j‖ ≤ inMag ℓ idx) :
    ∀ {ℓ : ℕ} (c : Circuit m ℓ),
      ∃ v : Negacyclic ℤ (2 ^ m),
        (c.evalCt P rlk rotk inCt).phase (castPoly (q := P.q ℓ) s) =
          castPoly (q := P.q ℓ) v ∧
        ∀ j : Fin (2 ^ m / 2),
          ‖embedInt (pow_ne_zero m two_ne_zero) v j -
              (P.Δ ℓ : ℂ) * c.evalPlain hm inputs j‖ ≤ c.errorBound P inMag
  | ℓ, .input _ idx => by
      obtain ⟨e_in, hph, he_bd⟩ := hinCt ℓ idx
      refine ⟨encode hm (P.Δ ℓ) (inputs ℓ idx) + e_in, hph, fun j => ?_⟩
      simp only [Circuit.evalPlain, Circuit.errorBound, map_add, Pi.add_apply]
      rw [show embedInt (pow_ne_zero m two_ne_zero) (encode hm (P.Δ ℓ) (inputs ℓ idx)) j +
            embedInt (pow_ne_zero m two_ne_zero) e_in j - (P.Δ ℓ : ℂ) * inputs ℓ idx j =
          (embedInt (pow_ne_zero m two_ne_zero) (encode hm (P.Δ ℓ) (inputs ℓ idx)) j -
            (P.Δ ℓ : ℂ) * inputs ℓ idx j) + embedInt (pow_ne_zero m two_ne_zero) e_in j by ring]
      exact (norm_add_le _ _).trans
        (add_le_add (norm_embedInt_encode_sub_le hm (P.Δ_pos ℓ) (inputs ℓ idx) j) (he_bd j))
  | ℓ, .add c₁ c₂ => by
      obtain ⟨v₁, hph₁, herr₁⟩ :=
        circuit_eval_phase_and_error_le hm P s rlk rotk inputs inMag inCt hkeys hinCt hinMag c₁
      obtain ⟨v₂, hph₂, herr₂⟩ :=
        circuit_eval_phase_and_error_le hm P s rlk rotk inputs inMag inCt hkeys hinCt hinMag c₂
      refine ⟨v₁ + v₂, by simp only [Circuit.evalCt, Ciphertext.phase_add, hph₁, hph₂, map_add],
        fun j => ?_⟩
      simp only [Circuit.evalPlain, Circuit.errorBound, map_add, Pi.add_apply]
      rw [show embedInt (pow_ne_zero m two_ne_zero) v₁ j +
            embedInt (pow_ne_zero m two_ne_zero) v₂ j -
            (P.Δ ℓ : ℂ) * (c₁.evalPlain hm inputs j + c₂.evalPlain hm inputs j) =
          (embedInt (pow_ne_zero m two_ne_zero) v₁ j - (P.Δ ℓ : ℂ) * c₁.evalPlain hm inputs j) +
          (embedInt (pow_ne_zero m two_ne_zero) v₂ j - (P.Δ ℓ : ℂ) * c₂.evalPlain hm inputs j) by
        ring]
      exact (norm_add_le _ _).trans (add_le_add (herr₁ j) (herr₂ j))
  | ℓ, .mulRescale c₁ c₂ => by
      have : NeZero (P.q (ℓ + 1)) := ⟨(P.q_pos (ℓ + 1)).ne'⟩
      obtain ⟨v₁, hph₁, herr₁⟩ :=
        circuit_eval_phase_and_error_le hm P s rlk rotk inputs inMag inCt hkeys hinCt hinMag c₁
      obtain ⟨v₂, hph₂, herr₂⟩ :=
        circuit_eval_phase_and_error_le hm P s rlk rotk inputs inMag inCt hkeys hinCt hinMag c₂
      obtain ⟨e_rlk, hrlk, he_rlk⟩ := hkeys.2.1 (ℓ + 1)
      exact mulRescale_phase_and_error_le (pow_ne_zero m two_ne_zero) P.b (P.ksLen (ℓ + 1))
        P.kskBound P.secretBound (P.q_le_gadget (ℓ + 1)) (P.Δ_pos (ℓ + 1)) (P.scale_step ℓ)
        s hkeys.1 (rlk (ℓ + 1)) e_rlk hrlk he_rlk _ _ v₁ v₂ _ _ hph₁ hph₂
        (c₁.norm_evalPlain_le hm inputs inMag hinMag)
        (c₂.norm_evalPlain_le hm inputs inMag hinMag) herr₁ herr₂
  | ℓ, .rotate c => by
      let hd := pow_ne_zero m two_ne_zero
      have : NeZero (P.q ℓ) := ⟨(P.q_pos ℓ).ne'⟩
      obtain ⟨v, hph, herr⟩ :=
        circuit_eval_phase_and_error_le hm P s rlk rotk inputs inMag inCt hkeys hinCt hinMag c
      obtain ⟨e_rot, hrot, he_rot⟩ := hkeys.2.2 ℓ
      obtain ⟨hks_ph, hks_bd⟩ := phase_automorphKeySwitch_noise_le P.b (P.ksLen ℓ) P.kskBound
        (P.q_le_gadget ℓ) 5 odd_five (castPoly (q := P.q ℓ) s) (rotk ℓ) e_rot hrot
        he_rot (c.evalCt P rlk rotk inCt)
      let e_ks := polyDecomp P.b (P.ksLen ℓ)
        (galoisAutomorph 5 odd_five (c.evalCt P rlk rotk inCt).mask) ⬝ᵥ e_rot
      refine ⟨galoisAutomorph 5 odd_five v - e_ks,
        by rw [Circuit.evalCt, CKKS.rotate, hks_ph, hph, ← mapPoly_galoisAutomorph, ← map_sub],
        fun j => ?_⟩
      let j' : Fin (2 ^ m / 2) := ⟨(j.val + 1) % (2 ^ m / 2), Nat.mod_lt _ (halfDim_pos hm)⟩
      simp only [Circuit.evalPlain, Circuit.errorBound, map_sub, Pi.sub_apply]
      rw [show embedInt hd (galoisAutomorph 5 odd_five v) j = embedInt hd v j' by
            simp only [embedInt_apply, mapPoly_galoisAutomorph, canonicalEmbed_automorph_five hm,
              j'],
        show embedInt hd v j' - embedInt hd e_ks j - (P.Δ ℓ : ℂ) * c.evalPlain hm inputs j' =
          (embedInt hd v j' - (P.Δ ℓ : ℂ) * c.evalPlain hm inputs j') - embedInt hd e_ks j by ring]
      exact (norm_sub_le _ _).trans (add_le_add (herr j') (norm_embedInt_ks_le hd e_ks hks_bd j))

/-- End-to-end CKKS approximate evaluation theorem: evaluating any leveled `Circuit`
homomorphically and decrypting at level `ℓ` approximates `c.evalPlain hm inputs` to within
`c.errorBound P inMag / P.Δ ℓ` in every slot, whenever the total unscaled magnitude
`P.Δ ℓ * c.plainBound inMag + c.errorBound P inMag < P.q ℓ / 2` prevents modular wrap-around
(automatically verified via `abs_coeffs_int_le_of_embedInt`). -/
theorem approx_eval_error_le {m ℓ : ℕ} (hm : 1 ≤ m) (P : LeveledParams m)
    (s : Negacyclic ℤ (2 ^ m))
    (rlk rotk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (inputs : (k : ℕ) → ℕ → Fin (2 ^ m / 2) → ℂ) (inMag : ℕ → ℕ → ℝ)
    (inCt : (k : ℕ) → ℕ → Ciphertext (2 ^ m) (P.q k))
    (hkeys : P.ValidKeys s rlk rotk) (hinCt : P.ValidInputs hm s inputs inCt)
    (hinMag : ∀ k idx j, ‖inputs k idx j‖ ≤ inMag k idx) (c : Circuit m ℓ)
    (hnowrap : P.Δ ℓ * c.plainBound inMag + c.errorBound P inMag < (P.q ℓ : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) :
    ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s)
        (c.evalCt P rlk rotk inCt) j - c.evalPlain hm inputs j‖ ≤
      c.errorBound P inMag / P.Δ ℓ := by
  have : NeZero (P.q ℓ) := ⟨(P.q_pos ℓ).ne'⟩
  obtain ⟨v, hph, herr⟩ :=
    circuit_eval_phase_and_error_le hm P s rlk rotk inputs inMag inCt hkeys hinCt hinMag c
  have hv_emb : ∀ j' : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) v j'‖ ≤
        P.Δ ℓ * c.plainBound inMag + c.errorBound P inMag := fun j' => by
    have hΔ_pos := P.Δ_pos ℓ
    have hpl : ‖(P.Δ ℓ : ℂ) * c.evalPlain hm inputs j'‖ ≤ P.Δ ℓ * c.plainBound inMag := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΔ_pos]
      exact mul_le_mul_of_nonneg_left (c.norm_evalPlain_le hm inputs inMag hinMag j') hΔ_pos.le
    rw [show embedInt (pow_ne_zero m two_ne_zero) v j' = (P.Δ ℓ : ℂ) * c.evalPlain hm inputs j' +
      (embedInt (pow_ne_zero m two_ne_zero) v j' - (P.Δ ℓ : ℂ) * c.evalPlain hm inputs j') by ring]
    exact (norm_add_le _ _).trans (add_le_add hpl (herr j'))
  exact decrypt_approx_error_le (pow_ne_zero m two_ne_zero) (P.Δ_pos ℓ) (castPoly s) _ v
    (c.evalPlain hm inputs) hph
    (fun i => (abs_coeffs_int_le_of_embedInt hm v hv_emb i).trans_lt hnowrap) herr j

end Cslib.Crypto.RLWE.CKKS
