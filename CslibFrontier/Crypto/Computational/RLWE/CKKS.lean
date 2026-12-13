/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.Embedding
public import CslibFrontier.Crypto.Computational.RLWE.CenterLift
public import CslibFrontier.Crypto.Computational.RLWE.RankOne
public import CslibFrontier.Crypto.Computational.RLWE.Tensor
public import CslibFrontier.Foundations.Data.ZMod.ModulusSwitch

import CslibFrontier.Crypto.Computational.SIS.ModulusSwitch
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# CKKS Approximate Arithmetic Homomorphic Encryption

Formalizes symmetric encryption, approximate decryption, leveled homomorphic evaluation, diagonal
linear transforms and homomorphic-sine bootstrapping modular-reduction bounds, and single-ciphertext
indistinguishability for a Cheon–Kim–Kim–Song (CKKS)–style approximate Ring-LWE homomorphic
encryption scheme [CheonKimKimSong2017] over `Negacyclic (ZMod q) (2 ^ m)` (`1 ≤ m`), stacked on
`CslibFrontier.Crypto.Computational.RLWE.CKKS.Embedding`:

1. **Centered lift, encryption, decryption, and single-gate bounds**
   (`centerLiftPoly_castPoly_eq_of_real`, `encrypt`, `decrypt`, `rescale`, `rotate`, with the shared
   `Cslib.Crypto.RLWE.mulRelin`): additive phase and canonical-embedding error
   (`add_phase_and_error_le`), relinearized multiplication error (`mulRelin_error_le`), modulus
   rescaling via `ZMod.modulusSwitch` (`rescale_phase_error_le`), cyclic `+1` slot rotation
   (`rotate_phase_and_error_le`), combined multiplication-relinearization-rescaling
   (`mulRescale_phase_and_error_le`), and end-to-end leveled circuit approximate evaluation
   (`LeveledParams`, `Circuit`, `circuit_eval_phase_and_error_le`, `approx_eval_error_le`).
2. **Diagonal homomorphic linear transforms and homomorphic-sine modular reduction**
   (`diagMatVec`, `diagLinear`, `diagMatVec_eq_mulVec`,
   `canonicalEmbed_diagTransform_eq_mulVec`, `diagLinear_phase_and_error_le`, `scaledSin`,
   `doubleAngleStep`, `scaled_sine_mod_approx_le`, `abs_scaledSin_sub_le`,
   `doubleAngleStep_iter_cos_shift_eq_sin`, `doubleAngleStep_iter_error_le`,
   `bootstrap_modReduce_error_le`): `CoeffToSlot` / `SlotToCoeff` diagonal linear-transform algebra
   and real/complex analytic `EvalMod` bootstrapping modular-reduction error bounds.
3. **Single-ciphertext indistinguishability from rank-1 Module-LWE** (`ciphertextLaw`,
   `ciphertextLaw_eq_encrypt`, `oneTime_advantage_le`, `encodedEnsemble`,
   `oneTime_indistinguishable_of_moduleLWEWith`, `oneTime_indistinguishable_of_moduleLWE`): concrete
   and asymptotic single-ciphertext, fixed-two-message symmetric eavesdropping indistinguishability
   via `Cslib.Crypto.RLWE.shiftCtLaw_eq_moduleLWE_map` and
   `Cslib.Crypto.RLWE.shiftCt_indistinguishable_uniform_of_moduleLWEWith`.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.encrypt`, `Cslib.Crypto.RLWE.CKKS.decrypt`,
  `Cslib.Crypto.RLWE.CKKS.rescale`, `Cslib.Crypto.RLWE.CKKS.rotate`.
* `Cslib.Crypto.RLWE.CKKS.LeveledParams`, `Cslib.Crypto.RLWE.CKKS.Circuit`.
* `Cslib.Crypto.RLWE.CKKS.diagMatVec`, `Cslib.Crypto.RLWE.CKKS.diagLinear`,
  `Cslib.Crypto.RLWE.CKKS.scaledSin`, `Cslib.Crypto.RLWE.CKKS.doubleAngleStep`.
* `Cslib.Crypto.RLWE.CKKS.ciphertextLaw`, `Cslib.Crypto.RLWE.CKKS.encodedEnsemble`: ciphertext law
  and encoded ensemble built on `Cslib.Crypto.RLWE.shiftCt`.

## Main results

* `Cslib.Crypto.RLWE.CKKS.add_phase_and_error_le`, `Cslib.Crypto.RLWE.CKKS.mulRelin_error_le`,
  `Cslib.Crypto.RLWE.CKKS.rescale_phase_error_le`,
  `Cslib.Crypto.RLWE.CKKS.rotate_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.mulRescale_phase_and_error_le`.
* `Cslib.Crypto.RLWE.CKKS.decrypt_approx_error_le`,
  `Cslib.Crypto.RLWE.CKKS.circuit_eval_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.approx_eval_error_le`.
* `Cslib.Crypto.RLWE.CKKS.diagMatVec_eq_mulVec`,
  `Cslib.Crypto.RLWE.CKKS.canonicalEmbed_diagTransform_eq_mulVec`,
  `Cslib.Crypto.RLWE.CKKS.diagLinear_phase_and_error_le`.
* `Cslib.Crypto.RLWE.CKKS.scaled_sine_mod_approx_le`, `Cslib.Crypto.RLWE.CKKS.abs_scaledSin_sub_le`,
  `Cslib.Crypto.RLWE.CKKS.doubleAngleStep_iter_cos_shift_eq_sin`,
  `Cslib.Crypto.RLWE.CKKS.doubleAngleStep_iter_error_le`,
  `Cslib.Crypto.RLWE.CKKS.bootstrap_modReduce_error_le`.
* `Cslib.Crypto.RLWE.CKKS.ciphertextLaw_eq_encrypt`, `Cslib.Crypto.RLWE.CKKS.oneTime_advantage_le`,
  `Cslib.Crypto.RLWE.CKKS.oneTime_indistinguishable_of_moduleLWEWith`,
  `Cslib.Crypto.RLWE.CKKS.oneTime_indistinguishable_of_moduleLWE`.

## Scope

* `[CheonKimKimSong2017]`, `[CheonHanKimKimSong2018]`, `[LeeLeeLeeKimNo2021]`, and
  `[LeeLeeKimKimNoKang2022]` are cited as background context; no internal section or theorem
  locators have been independently verified against the published PDFs, and no `register_result`
  claim is made.
* Material differences from `[CheonKimKimSong2017]`: (1) `encrypt` is symmetric rather than
  public-key encryption; (2) `relin`, `mulRelin`, `rotate`, and `diagLinear` use base-`2^b` gadget
  key-switching (`polyDecomp` from `KeySwitch`) rather than special-modulus (`P * q_L`)
  modulus-raising key-switching; (3) input encoding (`encode`) uses deterministic coefficientwise
  rounding; (4) all evaluation and bootstrapping error bounds are deterministic worst-case bounds.
* Bootstrapping results cover the diagonal linear transform (`CoeffToSlot`/`SlotToCoeff` algebraic
  layer) and real/complex analytic modular-reduction approximation bounds (`EvalMod` error budget),
  not homomorphic Chebyshev polynomial evaluation circuits, modulus raising, or bootstrapping
  circular security.
* Security results prove **single-ciphertext, fixed-two-message symmetric eavesdropping
  indistinguishability** against uniform strict-PPT word distinguishers, with no public key, no
  evaluation keys in the adversary view, no chosen-plaintext oracle, and no adversary message
  choice (not full IND-CPA).

## References

* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017]
* [J. H. Cheon, K. Han, A. Kim, M. Kim, and Y. Song, *Bootstrapping for Approximate Homomorphic
  Encryption*][CheonHanKimKimSong2018]
* [J.-W. Lee, E. Lee, Y. Lee, Y.-S. Kim, and J.-S. No, *High-Precision Bootstrapping of RNS-CKKS
  Homomorphic Encryption Using Optimal Minimax Polynomial Approximation and Inverse Sine
  Function*][LeeLeeLeeKimNo2021]
* [Y. Lee, J.-W. Lee, Y.-S. Kim, Y. Kim, J.-S. No, and H. Kang, *High-Precision Bootstrapping for
  Approximate Homomorphic Encryption by Error Variance Minimization*][LeeLeeKimKimNoKang2022]
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010]
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

/-! ## Homomorphic Operations, Rescaling, Rotation, and Leveled Evaluation -/

section

open Cslib Cslib.Crypto Cslib.Crypto.RLWE

/-! ### Centered Integer Lift -/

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

private theorem norm_embedInt_ks_le {d b ℓ B_ksk : ℕ} (hd : d ≠ 0) (e_ks : Negacyclic ℤ d)
    (hbd : ∀ i : Fin d, |e_ks.coeffs i| ≤ (ℓ * d * (2 ^ b - 1) * B_ksk : ℕ))
    (j : Fin (d / 2)) :
    ‖embedInt hd e_ks j‖ ≤
      (d : ℝ) * (ℓ : ℝ) * (d : ℝ) * ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ) := by
  have h := norm_embedInt_le hd e_ks (fun i => by
    have hi : |(e_ks.coeffs i : ℝ)| ≤ ((ℓ * d * (2 ^ b - 1) * B_ksk : ℕ) : ℝ) := by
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

end

/-! ## Diagonal Linear Transforms and Homomorphic-Sine Modular Reduction -/

section

open Cslib Cslib.Crypto Cslib.Crypto.RLWE

/-! ### Diagonal Homomorphic Linear Transform (`CoeffToSlot` / `SlotToCoeff`) -/

/-- Diagonal-sum representation of `M *ᵥ v`:
`∑ k, fun j => M j (j + k) * v (j + k)` over any non-unital non-associative semiring `R`. -/
def diagMatVec {R : Type*} [NonUnitalNonAssocSemiring R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (v : Fin n → R) : Fin n → R :=
  ∑ k : Fin n, fun j => M j (j + k) * v (j + k)

@[simp] theorem diagMatVec_apply {R : Type*} [NonUnitalNonAssocSemiring R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (v : Fin n → R) (j : Fin n) :
    diagMatVec M v j = ∑ k : Fin n, M j (j + k) * v (j + k) := by
  simp [diagMatVec]

/-- Diagonal matrix-vector identity: `M *ᵥ v = diagMatVec M v` for every `n : ℕ`. -/
theorem diagMatVec_eq_mulVec {R : Type*} [NonUnitalNonAssocSemiring R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (v : Fin n → R) :
    M.mulVec v = diagMatVec M v := by
  funext j
  have : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt)⟩
  simp only [Matrix.mulVec, dotProduct, diagMatVec_apply]
  exact (Fintype.sum_equiv (Equiv.addLeft j) (fun k => M j (j + k) * v (j + k))
    (fun i => M j i * v i) fun _ => rfl).symm

/-- Plaintext-level `CoeffToSlot` / `SlotToCoeff` identity over `canonicalEmbed`: summing diagonal
products `diag k * τ_{5^k}(p)` computes `M *ᵥ canonicalEmbed (2 ^ m) hd p` whenever
`M j (j + k) = canonicalEmbed (2 ^ m) hd (diag k) j`. -/
theorem canonicalEmbed_diagTransform_eq_mulVec {m : ℕ}
    (M : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ)
    (diag : Fin (2 ^ m / 2) → Negacyclic ℂ (2 ^ m))
    (hdiag : ∀ j k : Fin (2 ^ m / 2),
      canonicalEmbed (2 ^ m) (pow_ne_zero m two_ne_zero) (diag k) j = M j (j + k))
    (p : Negacyclic ℂ (2 ^ m)) :
    canonicalEmbed (2 ^ m) (pow_ne_zero m two_ne_zero)
        (∑ k : Fin (2 ^ m / 2),
          diag k * galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) p) =
      M.mulVec (canonicalEmbed (2 ^ m) (pow_ne_zero m two_ne_zero) p) := by
  rw [diagMatVec_eq_mulVec]
  funext j
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr fun hm0 => by
    subst hm0
    exact Fin.elim0 j
  rw [map_sum, Finset.sum_apply, diagMatVec_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, Pi.mul_apply, hdiag j k]
  simpa only [Fin.add_def] using
    congrArg (M j (j + k) * ·) (canonicalEmbed_automorph_five_pow hm k.val p j)

/-- Homomorphic diagonal linear transform (`CoeffToSlot` / `SlotToCoeff`) on a `Ciphertext`,
combining `automorphKeySwitch` for `τ_{5^k}` with `Ciphertext.mulConst` by `castPoly (diagPt k)`. -/
def diagLinear {m q ℓ : ℕ} (b : ℕ)
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ)
    (diagPt : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (ct : Ciphertext (2 ^ m) q) : Ciphertext (2 ^ m) q :=
  let term (k : Fin (2 ^ m / 2)) : Ciphertext (2 ^ m) q :=
    (automorphKeySwitch b ℓ (5 ^ k.val) (Odd.pow odd_five) (rotPow k) ct).mulConst
      (castPoly (diagPt k))
  ⟨∑ k : Fin (2 ^ m / 2), (term k).mask, ∑ k : Fin (2 ^ m / 2), (term k).body⟩

theorem diagLinear_mask {m q ℓ : ℕ} (b : ℕ)
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ)
    (diagPt : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (ct : Ciphertext (2 ^ m) q) :
    (diagLinear b rotPow diagPt ct).mask =
      ∑ k : Fin (2 ^ m / 2),
        ((automorphKeySwitch b ℓ (5 ^ k.val) (Odd.pow odd_five) (rotPow k) ct).mulConst
          (castPoly (diagPt k))).mask := by rfl

theorem diagLinear_body {m q ℓ : ℕ} (b : ℕ)
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ)
    (diagPt : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (ct : Ciphertext (2 ^ m) q) :
    (diagLinear b rotPow diagPt ct).body =
      ∑ k : Fin (2 ^ m / 2),
        ((automorphKeySwitch b ℓ (5 ^ k.val) (Odd.pow odd_five) (rotPow k) ct).mulConst
          (castPoly (diagPt k))).body := by rfl

/-- Homomorphic diagonal linear transform phase and canonical-embedding error bound: given valid
base-`2^b` rotation keys for `τ_{5^k}`, `diagLinear` evaluates `M *ᵥ embedInt hd msg` slotwise
with error at most `(∑ i, ‖M j i‖) * (B_err + d * ℓ * d * (2^b - 1) * B_ksk)`. -/
theorem diagLinear_phase_and_error_le {m q : ℕ} [NeZero q]
    (b ℓ B_ksk : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) (2 ^ m))
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ)
    (e_rot : Fin (2 ^ m / 2) → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrk : ∀ k : Fin (2 ^ m / 2),
      IsKSK b s (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) s) (rotPow k) (e_rot k))
    (he : ∀ k j i, |(e_rot k j).coeffs i| ≤ B_ksk)
    (diagPt : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (M : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ)
    (hM : ∀ j k : Fin (2 ^ m / 2),
      embedInt (pow_ne_zero m two_ne_zero) (diagPt k) j = M j (j + k))
    (ct : Ciphertext (2 ^ m) q) (msg err : Negacyclic ℤ (2 ^ m)) {B_err : ℝ}
    (hph : ct.phase s = castPoly (msg + err))
    (hBerr : ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) err j‖ ≤ B_err) :
    let hd := pow_ne_zero m two_ne_zero
    let msg_out : Negacyclic ℤ (2 ^ m) := ∑ k : Fin (2 ^ m / 2),
      diagPt k * galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) msg
    let err_out : Negacyclic ℤ (2 ^ m) := ∑ k : Fin (2 ^ m / 2),
      diagPt k * (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) err -
        polyDecomp b ℓ (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) ct.mask) ⬝ᵥ e_rot k)
    (diagLinear b rotPow diagPt ct).phase s = castPoly (msg_out + err_out) ∧
      embedInt hd msg_out = M.mulVec (embedInt hd msg) ∧
      ∀ j : Fin (2 ^ m / 2), ‖embedInt hd err_out j‖ ≤
        (∑ i : Fin (2 ^ m / 2), ‖M j i‖) * (B_err +
          ((2 ^ m : ℕ) : ℝ) * (ℓ : ℝ) * ((2 ^ m : ℕ) : ℝ) *
            ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ)) := by
  let hd := pow_ne_zero m two_ne_zero
  have hterm (k : Fin (2 ^ m / 2)) :
      let rct := automorphKeySwitch b ℓ (5 ^ k.val) (Odd.pow odd_five) (rotPow k) ct
      let e_ks :=
        polyDecomp b ℓ (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) ct.mask) ⬝ᵥ e_rot k
      let e_k := galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) err - e_ks
      (rct.mulConst (castPoly (diagPt k))).phase s =
        castPoly (diagPt k * galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) msg +
          diagPt k * e_k) ∧
      ∀ j : Fin (2 ^ m / 2), ‖embedInt hd e_k j‖ ≤
        B_err + ((2 ^ m : ℕ) : ℝ) * (ℓ : ℝ) * ((2 ^ m : ℕ) : ℝ) *
          ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ) := by
    obtain ⟨hks_ph, hks_bd⟩ := phase_automorphKeySwitch_noise_le b ℓ B_ksk hq (5 ^ k.val)
      (Odd.pow odd_five) s (rotPow k) (e_rot k) (hrk k) (he k) ct
    refine ⟨?_, fun j => ?_⟩
    · rw [Ciphertext.phase_mulConst, hks_ph, hph, ← mapPoly_galoisAutomorph, map_add, ← map_sub,
        add_sub_assoc, ← map_mul]
      congr 1
      ring
    · have hks_emb : ‖embedInt hd
          (polyDecomp b ℓ (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) ct.mask) ⬝ᵥ e_rot k) j‖ ≤
          ((2 ^ m : ℕ) : ℝ) * (ℓ : ℝ) * ((2 ^ m : ℕ) : ℝ) *
            ((2 ^ b - 1 : ℕ) : ℝ) * (B_ksk : ℝ) := by
        have h1 := norm_embedInt_le hd _ (fun i => by
          have hi : |((polyDecomp b ℓ (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) ct.mask) ⬝ᵥ
              e_rot k).coeffs i : ℝ)| ≤ ((ℓ * 2 ^ m * (2 ^ b - 1 : ℕ) * B_ksk : ℕ) : ℝ) := by
            exact_mod_cast hks_bd i
          simpa only [Nat.cast_mul] using hi) j
        linarith
      have herr_rot : ‖embedInt hd (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) err) j‖ ≤
          B_err := by
        have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr fun h0 =>
          Fin.elim0 (cast (congrArg (fun t => Fin (2 ^ t / 2)) h0) j)
        rw [embedInt_apply, mapPoly_galoisAutomorph, canonicalEmbed_automorph_five_pow hm,
          ← embedInt_apply]
        exact hBerr _
      simp only [map_sub, Pi.sub_apply]
      exact (norm_sub_le _ _).trans (add_le_add herr_rot hks_emb)
  refine ⟨?_, ?_, fun j => ?_⟩
  · have hph_sum : (diagLinear b rotPow diagPt ct).phase s = ∑ k : Fin (2 ^ m / 2),
        ((automorphKeySwitch b ℓ (5 ^ k.val) (Odd.pow odd_five) (rotPow k) ct).mulConst
          (castPoly (diagPt k))).phase s := by
      simp only [Ciphertext.phase, diagLinear, Finset.sum_mul, Finset.sum_sub_distrib]
    rw [hph_sum, Finset.sum_congr rfl fun k _ => (hterm k).1, ← map_sum, Finset.sum_add_distrib]
  · have hmul := canonicalEmbed_diagTransform_eq_mulVec M
      (fun k => mapPoly (Int.castRingHom ℂ) (diagPt k))
      (fun j k => by rw [← embedInt_apply]; exact hM j k)
      (mapPoly (Int.castRingHom ℂ) msg)
    funext j
    have hj := congrFun hmul j
    simpa only [embedInt_apply, map_sum, map_mul, mapPoly_galoisAutomorph, Matrix.mulVec,
      dotProduct] using hj
  · have : NeZero (2 ^ m / 2) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt)⟩
    rw [← Fintype.sum_equiv (Equiv.addLeft j) (fun k => ‖M j (j + k)‖)
      (fun i => ‖M j i‖) fun _ => rfl, Finset.sum_mul]
    simp only [map_sum, Finset.sum_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [map_mul, Pi.mul_apply, norm_mul, ← hM j k]
    exact mul_le_mul_of_nonneg_left ((hterm k).2 j) (norm_nonneg _)

/-! ### Scaled-Sine Modular Reduction & Double-Angle Cosine Recurrence -/

/-- Scaled sine approximation to modular reduction modulo `q`:
`scaledSin q x = (q / (2 * π)) * sin (2 * π * x / q)`. -/
noncomputable def scaledSin (q x : ℝ) : ℝ :=
  (q / (2 * Real.pi)) * Real.sin (2 * Real.pi * x / q)

@[simp] theorem scaledSin_apply (q x : ℝ) :
    scaledSin q x = (q / (2 * Real.pi)) * Real.sin (2 * Real.pi * x / q) := by rfl

/-- Cubic remainder bound for scaled-sine modular reduction: for any `q ≠ 0`, `x : ℝ`, and
`k : ℤ`, `|scaledSin q x - (x - k * q)| ≤ (2 * π ^ 2 / (3 * q ^ 2)) * |x - k * q| ^ 3`. -/
theorem scaled_sine_mod_approx_le {q : ℝ} (hq : q ≠ 0) (x : ℝ) (k : ℤ) :
    |scaledSin q x - (x - (k : ℝ) * q)| ≤
      (2 * Real.pi ^ 2 / (3 * q ^ 2)) * |x - (k : ℝ) * q| ^ 3 := by
  let m : ℝ := x - (k : ℝ) * q
  let u : ℝ := 2 * Real.pi * m / q
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin_shift : Real.sin (2 * Real.pi * x / q) = Real.sin u := by
    have harg : 2 * Real.pi * x / q = u + (k : ℤ) * (2 * Real.pi) := by
      simp only [u, m]
      field_simp [hq]
      ring
    rw [harg, Real.sin_add_int_mul_two_pi]
  have hm_eq : m = (q / (2 * Real.pi)) * u := by
    simp only [u]
    field_simp [hq, hpi.ne']
  have hdiff : scaledSin q x - m = (q / (2 * Real.pi)) * (Real.sin u - u) := by
    rw [scaledSin_apply, hsin_shift]
    nth_rw 1 [hm_eq]
    ring
  rw [hdiff, abs_mul]
  have hsin_le : |Real.sin u - u| ≤ |u| ^ 3 / 6 := by
    rw [abs_sub_comm]
    exact Real.abs_sub_sin_le u
  have hcube := mul_le_mul_of_nonneg_left hsin_le (abs_nonneg (q / (2 * Real.pi)))
  have hu_abs : |u| = (2 * Real.pi / |q|) * |m| := by
    rw [show u = (2 * Real.pi / q) * m by simp only [u]; ring, abs_mul, abs_div,
      abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  have hq_abs : |q / (2 * Real.pi)| = |q| / (2 * Real.pi) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  refine hcube.trans_eq ?_
  rw [hq_abs, hu_abs, mul_pow, ← sq_abs q]
  have hqabs_ne : |q| ≠ 0 := abs_ne_zero.mpr hq
  dsimp only [m]
  field_simp [hqabs_ne, hpi.ne']
  ring

/-- Global `1`-Lipschitzness of `scaledSin q`: `|scaledSin q x₁ - scaledSin q x₂| ≤ |x₁ - x₂|`
for every `q : ℝ`. -/
theorem abs_scaledSin_sub_le (q x₁ x₂ : ℝ) :
    |scaledSin q x₁ - scaledSin q x₂| ≤ |x₁ - x₂| := by
  by_cases hq : q = 0
  · subst hq
    simp [scaledSin_apply]
  · have hpi : 0 < Real.pi := Real.pi_pos
    have hqabs : 0 < |q| := abs_pos.mpr hq
    rw [scaledSin_apply, scaledSin_apply, ← mul_sub, abs_mul, abs_div,
      abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    have hsin := Real.abs_sin_sub_sin_le (2 * Real.pi * x₁ / q) (2 * Real.pi * x₂ / q)
    have harg : |2 * Real.pi * x₁ / q - 2 * Real.pi * x₂ / q| =
        (2 * Real.pi / |q|) * |x₁ - x₂| := by
      rw [show 2 * Real.pi * x₁ / q - 2 * Real.pi * x₂ / q = (2 * Real.pi / q) * (x₁ - x₂) by ring,
        abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    calc (|q| / (2 * Real.pi)) *
          |Real.sin (2 * Real.pi * x₁ / q) - Real.sin (2 * Real.pi * x₂ / q)|
        ≤ (|q| / (2 * Real.pi)) * ((2 * Real.pi / |q|) * |x₁ - x₂|) :=
          mul_le_mul_of_nonneg_left (hsin.trans_eq harg) (by positivity)
      _ = |x₁ - x₂| := by field_simp [hqabs.ne', hpi.ne']

/-- Double-angle cosine step `y ↦ 2 * y ^ 2 - 1` (`cos (2 * θ) = doubleAngleStep (cos θ)`). -/
noncomputable def doubleAngleStep (y : ℝ) : ℝ := 2 * y ^ 2 - 1

@[simp] theorem doubleAngleStep_apply (y : ℝ) : doubleAngleStep y = 2 * y ^ 2 - 1 := by rfl

/-- Iterated double-angle recurrence: `doubleAngleStep^[r] (cos θ) = cos (2 ^ r * θ)`. -/
theorem doubleAngleStep_iter_cos (r : ℕ) (θ : ℝ) :
    doubleAngleStep^[r] (Real.cos θ) = Real.cos (2 ^ r * θ) := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [Function.iterate_succ_apply', ih, doubleAngleStep_apply]
      have h2 := Real.cos_two_mul (2 ^ r * θ)
      rw [show (2 : ℝ) ^ (r + 1) * θ = 2 * (2 ^ r * θ) by rw [pow_succ']; ring, h2]

/-- Cosine-to-sine double-angle identity for CKKS `EvalMod`: `r` double-angle steps at
`cos ((2 * π * x / q - π / 2) / 2 ^ r)` yield `sin (2 * π * x / q)` for every `q : ℝ`. -/
theorem doubleAngleStep_iter_cos_shift_eq_sin (q : ℝ) (r : ℕ) (x : ℝ) :
    doubleAngleStep^[r] (Real.cos ((2 * Real.pi * x / q - Real.pi / 2) / 2 ^ r)) =
      Real.sin (2 * Real.pi * x / q) := by
  have h2r : (2 : ℝ) ^ r ≠ 0 := by positivity
  rw [doubleAngleStep_iter_cos, mul_div_cancel₀ _ h2r, Real.cos_sub_pi_div_two]

/-- Single-step error amplification for `doubleAngleStep`: if `|y - cos θ| ≤ δ ≤ 1 / 2`, then
`|doubleAngleStep y - cos (2 * θ)| ≤ 5 * δ`. -/
theorem doubleAngleStep_step_error_le {y θ δ : ℝ} (hy : |y - Real.cos θ| ≤ δ)
    (hδ : δ ≤ 1 / 2) :
    |doubleAngleStep y - Real.cos (2 * θ)| ≤ 5 * δ := by
  let e : ℝ := y - Real.cos θ
  have hy_eq : y = Real.cos θ + e := by simp [e]
  have hcos2 : Real.cos (2 * θ) = 2 * (Real.cos θ) ^ 2 - 1 := Real.cos_two_mul θ
  have hdiff : doubleAngleStep y - Real.cos (2 * θ) = (4 * Real.cos θ + 2 * e) * e := by
    rw [doubleAngleStep_apply, hcos2, hy_eq]
    ring
  have hfac : |4 * Real.cos θ + 2 * e| ≤ 5 := by
    have h1 := abs_add_le (4 * Real.cos θ) (2 * e)
    have hcos_bd : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
    have he_bd : |e| ≤ 1 / 2 := hy.trans hδ
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    linarith
  rw [hdiff, abs_mul]
  calc |4 * Real.cos θ + 2 * e| * |e| ≤ 5 * |e| :=
        mul_le_mul_of_nonneg_right hfac (abs_nonneg e)
    _ ≤ 5 * δ := mul_le_mul_of_nonneg_left hy (by norm_num)

/-- Multi-step double-angle error propagation: if `|y₀ - cos θ₀| ≤ δ₀` and
`r ≠ 0 → 5 ^ (r - 1) * δ₀ ≤ 1 / 2`, then
`|doubleAngleStep^[r] y₀ - cos (2 ^ r * θ₀)| ≤ 5 ^ r * δ₀`. -/
theorem doubleAngleStep_iter_error_le :
    ∀ {r : ℕ} {y₀ θ₀ δ₀ : ℝ},
      |y₀ - Real.cos θ₀| ≤ δ₀ → (r ≠ 0 → 5 ^ (r - 1) * δ₀ ≤ 1 / 2) →
      |doubleAngleStep^[r] y₀ - Real.cos (2 ^ r * θ₀)| ≤ 5 ^ r * δ₀
  | 0, y₀, θ₀, δ₀, hy, _ => by simpa using hy
  | r + 1, y₀, θ₀, δ₀, hy, hδ => by
      have hδ_nn : 0 ≤ δ₀ := (abs_nonneg _).trans hy
      have hδr_top : (5 : ℝ) ^ r * δ₀ ≤ 1 / 2 := by simpa using hδ (Nat.succ_ne_zero r)
      have hδr_prev : r ≠ 0 → (5 : ℝ) ^ (r - 1) * δ₀ ≤ 1 / 2 := fun _ =>
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le r 1))
          hδ_nn).trans hδr_top
      have ih := doubleAngleStep_iter_error_le (r := r) hy hδr_prev
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc (2 : ℝ) (2 ^ r) θ₀]
      exact (doubleAngleStep_step_error_le ih hδr_top).trans_eq (by rw [pow_succ']; ring)

/-! ### Combined CKKS Homomorphic-Sine Modular-Reduction Error Bound -/

/-- Combined CKKS homomorphic-sine modular-reduction error bound: for any `x = m + k * q` with
`|m| ≤ ε` (`0 < q`), `CoeffToSlot` slot value `x_c2s` with `|x_c2s - x| ≤ ε_c2s`, depth-`r`
double-angle approximation `y₀` of `cos ((2 * π * x_c2s / q - π / 2) / 2 ^ r)` within `δ₀`
(`r ≠ 0 → 5 ^ (r - 1) * δ₀ ≤ 1 / 2`), and `EvalMod` evaluation error `ε_eval` around the
scaled double-angle output, the `EvalMod` slot output satisfies:
`‖out_eval - m‖ ≤ (2 * π^2 / (3 * q^2)) * ε^3 + (q / (2 * π)) * (5^r * δ₀) + ε_c2s + ε_eval`.
-/
theorem bootstrap_modReduce_error_le
    {q m ε x x_c2s ε_c2s y₀ δ₀ ε_eval : ℝ} {k : ℤ} {r : ℕ}
    {out_eval : ℂ}
    (hq : 0 < q) (hx : x = m + (k : ℝ) * q) (hm : |m| ≤ ε)
    (hc2s : |x_c2s - x| ≤ ε_c2s)
    (hy : |y₀ - Real.cos ((2 * Real.pi * x_c2s / q - Real.pi / 2) / 2 ^ r)| ≤ δ₀)
    (hδ : r ≠ 0 → 5 ^ (r - 1) * δ₀ ≤ 1 / 2)
    (heval : ‖out_eval - (((q / (2 * Real.pi)) * doubleAngleStep^[r] y₀ : ℝ) : ℂ)‖ ≤ ε_eval) :
    ‖out_eval - (m : ℂ)‖ ≤
      (2 * Real.pi ^ 2 / (3 * q ^ 2)) * ε ^ 3 +
      (q / (2 * Real.pi)) * (5 ^ r * δ₀) +
      ε_c2s + ε_eval := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hqpi : 0 ≤ q / (2 * Real.pi) := by positivity
  let ideal_c2s : ℝ := (q / (2 * Real.pi)) * doubleAngleStep^[r] y₀
  have h_mod : |scaledSin q x - m| ≤ (2 * Real.pi ^ 2 / (3 * q ^ 2)) * ε ^ 3 := by
    have happrox := scaled_sine_mod_approx_le hq.ne' x k
    rw [show x - (k : ℝ) * q = m by linarith [hx]] at happrox
    exact happrox.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg m) hm 3)
      (by positivity))
  have h_c2s_lip : |scaledSin q x_c2s - scaledSin q x| ≤ ε_c2s :=
    (abs_scaledSin_sub_le q x_c2s x).trans hc2s
  have h_dbl : |ideal_c2s - scaledSin q x_c2s| ≤ (q / (2 * Real.pi)) * (5 ^ r * δ₀) := by
    have herr := doubleAngleStep_iter_error_le hy hδ
    rw [mul_div_cancel₀ _ (by positivity : (2 : ℝ) ^ r ≠ 0), Real.cos_sub_pi_div_two] at herr
    have hdiff : ideal_c2s - scaledSin q x_c2s =
        (q / (2 * Real.pi)) * (doubleAngleStep^[r] y₀ - Real.sin (2 * Real.pi * x_c2s / q)) := by
      simp only [ideal_c2s, scaledSin_apply]
      ring
    rw [hdiff, abs_mul, abs_of_nonneg hqpi]
    exact mul_le_mul_of_nonneg_left herr hqpi
  have h_real : ‖((ideal_c2s : ℝ) : ℂ) - (m : ℂ)‖ ≤
      (2 * Real.pi ^ 2 / (3 * q ^ 2)) * ε ^ 3 + (q / (2 * Real.pi)) * (5 ^ r * δ₀) + ε_c2s := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h1 := abs_sub_le ideal_c2s (scaledSin q x_c2s) m
    have h2 := abs_sub_le (scaledSin q x_c2s) (scaledSin q x) m
    linarith
  have hB := norm_sub_le (out_eval - (ideal_c2s : ℂ)) (-((ideal_c2s : ℂ) - (m : ℂ)))
  simp only [sub_neg_eq_add, norm_neg, sub_add_sub_cancel] at hB
  linarith

end

/-! ## Single-Ciphertext Indistinguishability from Rank-1 Module-LWE -/

section

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Rank-1 Module-LWE Ciphertext Law and Concrete One-Time Bound -/

/-- Distribution of a CKKS ciphertext `⟨a, a * s + e + castPoly m⟩` encrypting `m`. -/
noncomputable def ciphertextLaw {d q : ℕ} [NeZero q]
    (secretLaw errorLaw : PMF (Negacyclic (ZMod q) d))
    (m : Negacyclic ℤ d) : PMF (Ciphertext d q) :=
  shiftCtLaw secretLaw errorLaw (castPoly m)

theorem ciphertextLaw_eq {d q : ℕ} [NeZero q]
    (secretLaw errorLaw : PMF (Negacyclic (ZMod q) d)) (m : Negacyclic ℤ d) :
    ciphertextLaw secretLaw errorLaw m = do
      let s ← secretLaw
      let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) d)
      let e ← errorLaw
      return ⟨a, a * s + e + castPoly m⟩ := by rfl

/-- `ciphertextLaw` with integer-cast errors agrees with sampling `s`, uniform `a`, and integer
error `e`, then applying `CKKS.encrypt`. -/
theorem ciphertextLaw_eq_encrypt {d q : ℕ} [NeZero q]
    (secretLaw : PMF (Negacyclic (ZMod q) d)) (errorIntLaw : PMF (Negacyclic ℤ d))
    (m : Negacyclic ℤ d) :
    ciphertextLaw secretLaw (errorIntLaw.map castPoly) m = do
      let s ← secretLaw
      let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) d)
      let e ← errorIntLaw
      return encrypt s a m e := by
  simp only [ciphertextLaw, shiftCtLaw, encrypt_eq, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.bind_map, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun s => congrArg (PMF.bind _) (funext fun a =>
    congrArg (PMF.bind _) (funext fun e => congrArg PMF.pure ?_)))
  congr 1
  ring

/-- Concrete single-ciphertext, fixed-two-message symmetric distinguishing advantage bound for CKKS
from rank-1 `ModuleLWE`, valid for any modulus `q` and arbitrary secret/error distributions. -/
theorem oneTime_advantage_le {d q : ℕ} [NeZero q]
    (secretLaw errorLaw : PMF (Fin 1 → Fin d → ZMod q)) (m₀ m₁ : Negacyclic ℤ d)
    (D : Ciphertext d q → ProbComp Bool) :
    Game.advantage
        ((ciphertextLaw (polyLaw secretLaw) (polyLaw errorLaw) m₀).bind fun ct =>
          ProbComp.eval (D ct))
        ((ciphertextLaw (polyLaw secretLaw) (polyLaw errorLaw) m₁).bind fun ct =>
          ProbComp.eval (D ct)) ≤
      ModuleLWE.advantage secretLaw errorLaw (fun A b =>
        D (shiftCt (castPoly m₀) (pairToCtEquiv d q (A, b)))) +
      ModuleLWE.advantage secretLaw errorLaw (fun A b =>
        D (shiftCt (castPoly m₁) (pairToCtEquiv d q (A, b)))) :=
  shiftCt_oneTime_advantage_le secretLaw errorLaw (castPoly m₀) (castPoly m₁) D

/-! ### Asymptotic Single-Ciphertext Indistinguishability from Rank-1 Module-LWE -/

/-- Encoded CKKS ciphertext ensemble encrypting integer plaintext family `m κ` at security
parameter `κ`. -/
noncomputable def encodedEnsemble (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ)))
    (m : (κ : ℕ) → Negacyclic ℤ (d κ)) (κ : ℕ) : PMF (List Bool) :=
  (ciphertextLaw (secret κ) (error κ) (m κ)).map encodeCiphertext

theorem encodedEnsemble_eq (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ)))
    (m : (κ : ℕ) → Negacyclic ℤ (d κ)) (κ : ℕ) :
    encodedEnsemble d q secret error m κ =
      (ciphertextLaw (secret κ) (error κ) (m κ)).map encodeCiphertext := by rfl

/-- Asymptotic single-ciphertext, fixed-two-message symmetric indistinguishability of CKKS from
rank-1 `DecisionModuleLWEWith` for any two poly-time computable encoded plaintext families
`m₀, m₁`. -/
theorem oneTime_indistinguishable_of_moduleLWEWith (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic ℤ (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime (fun κ => coeffResidues (castPoly (q := q κ) (m₀ κ)))
      encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime (fun κ => coeffResidues (castPoly (q := q κ) (m₁ κ)))
      encUnary (encList encNat))
    (hlwe : DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) d q secret error) :
    ComputationallyIndistinguishable
      (encodedEnsemble d q (fun κ => polyLaw (secret κ)) (fun κ => polyLaw (error κ)) m₀)
      (encodedEnsemble d q (fun κ => polyLaw (secret κ)) (fun κ => polyLaw (error κ)) m₁) :=
  shiftCtLaw_indistinguishable_of_moduleLWEWith d q hlwe
    (fun κ => castPoly (q := q κ) (m₀ κ)) (fun κ => castPoly (q := q κ) (m₁ κ)) hq hm₀ hm₁

/-- Asymptotic single-ciphertext, fixed-two-message symmetric indistinguishability of CKKS from
rank-1 `DecisionModuleLWE` (uniform secret and independent polynomial errors). -/
theorem oneTime_indistinguishable_of_moduleLWE (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (noise : (κ : ℕ) → PMF (Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic ℤ (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime (fun κ => coeffResidues (castPoly (q := q κ) (m₀ κ)))
      encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime (fun κ => coeffResidues (castPoly (q := q κ) (m₁ κ)))
      encUnary (encList encNat))
    (hlwe : DecisionModuleLWE (fun _ => 1) (fun _ => 1) d q noise) :
    ComputationallyIndistinguishable
      (encodedEnsemble d q
        (fun κ => polyLaw (PMF.uniformOfFintype (Fin 1 → Fin (d κ) → ZMod (q κ))))
        (fun κ => polyLaw (PMF.pi fun _ : Fin 1 => noise κ)) m₀)
      (encodedEnsemble d q
        (fun κ => polyLaw (PMF.uniformOfFintype (Fin 1 → Fin (d κ) → ZMod (q κ))))
        (fun κ => polyLaw (PMF.pi fun _ : Fin 1 => noise κ)) m₁) :=
  oneTime_indistinguishable_of_moduleLWEWith d q _ _ m₀ m₁ hq hm₀ hm₁
    ((decisionModuleLWE_iff_decisionModuleLWEWith _ _ _ _ _).mp hlwe)

end

end Cslib.Crypto.RLWE.CKKS
