/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.RLWE.RGSW

/-!
# Concrete Witnesses for Core RGSW External Product and Homomorphic CMux

External-module tests and multi-premise non-vacuity witnesses for
`CslibFrontier.Crypto.Computational.RLWE.RGSW` (without `import all`):

1. **Concrete RGSW witness at `d = 4`, `b = 4`, `ℓ = 3`, `q = 2017`**
   (`2017 ≤ 2 ^ (3 * 4) = 4096` and `2 * 360 < 2017`): exercises `rgswEncrypt`,
   `isRGSW_rgswEncrypt`, `phase_rgswExternalProduct`, `abs_rgswExtNoise_le`, and
   `phase_rgswCMux_bool` on both selector bits (`false` and `true`) with manifestly nonzero
   external-product noise bounded by `2 * 3 * 4 * (2 ^ 4 - 1) * 1 = 360`.
2. **External defining-equation check**: exercises `rgswEncrypt_maskPart`,
   `rgswEncrypt_bodyPart`, `rgswExternalProduct_eq`, and `rgswCMux_eq` without `import all`.
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto.RLWE
open scoped Matrix

/-- Concrete multi-premise non-vacuity witness at `d = 4`, `b = 4`, `ℓ = 3`, `q = 2017`
(`2017 ≤ 2 ^ (3 * 4)`): exercises `rgswEncrypt`, `phase_rgswExternalProduct`,
`abs_rgswExtNoise_le`, and `phase_rgswCMux_bool` for both `false` and `true` selector bits with
nonzero external-product noise bounded by `360`. -/
example :
    let s : Negacyclic (ZMod 2017) 4 := Negacyclic.ofCoeffs ![1, 0, -1, 1]
    let e₀ : Fin 3 → Negacyclic ℤ 4 := fun _ => Negacyclic.ofCoeffs ![1, 0, 0, -1]
    let e₁ : Fin 3 → Negacyclic ℤ 4 := fun _ => Negacyclic.ofCoeffs ![0, -1, 1, 0]
    let a₀ : Fin 3 → Negacyclic (ZMod 2017) 4 := fun _ => Negacyclic.ofCoeffs ![7, 13, 29, 41]
    let a₁ : Fin 3 → Negacyclic (ZMod 2017) 4 := fun _ => Negacyclic.ofCoeffs ![11, 19, 31, 53]
    let m : Negacyclic (ZMod 2017) 4 := Negacyclic.ofCoeffs ![2, 0, 1, 0]
    let C_m : RGSWCiphertext 4 2017 3 := rgswEncrypt 4 s m a₀ a₁ e₀ e₁
    let C_zero : RGSWCiphertext 4 2017 3 := rgswEncrypt 4 s 0 a₀ a₁ e₀ e₁
    let C_one : RGSWCiphertext 4 2017 3 := rgswEncrypt 4 s 1 a₀ a₁ e₀ e₁
    let ct₀ : Ciphertext 4 2017 :=
      ⟨Negacyclic.ofCoeffs ![3, 1, 4, 2],
       Negacyclic.ofCoeffs ![3, 1, 4, 2] * s + Negacyclic.ofCoeffs ![10, 20, 30, 40]⟩
    let ct₁ : Ciphertext 4 2017 :=
      ⟨Negacyclic.ofCoeffs ![5, 2, 1, 7],
       Negacyclic.ofCoeffs ![5, 2, 1, 7] * s + Negacyclic.ofCoeffs ![11, 22, 33, 44]⟩
    let e_prod := rgswExtNoise 4 3 ct₀ e₀ e₁
    let e_cmux := rgswExtNoise 4 3 (ct₁ - ct₀) e₀ e₁
    -- 1. External product multiplies phase by `m` with nonzero noise `≤ 360`.
    ((rgswExternalProduct 4 3 C_m ct₀).phase s = m * ct₀.phase s + castPoly e_prod ∧
      (∀ i : Fin 4, |e_prod.coeffs i| ≤ 360) ∧ e_prod ≠ 0) ∧
    -- 2. Boolean CMux selects `ct₀` when `bit = false` and `ct₁` when `bit = true`.
    ((rgswCMux 4 3 C_zero ct₀ ct₁).phase s = ct₀.phase s + castPoly e_cmux ∧
      (rgswCMux 4 3 C_one ct₀ ct₁).phase s = ct₁.phase s + castPoly e_cmux ∧
      (∀ i : Fin 4, |e_cmux.coeffs i| ≤ 360) ∧ e_cmux ≠ 0) := by
  intro s e₀ e₁ a₀ a₁ m C_m C_zero C_one ct₀ ct₁ e_prod e_cmux
  have he₀ : ∀ (j : Fin 3) (i : Fin 4), |(e₀ j).coeffs i| ≤ (1 : ℕ) := fun _ i => by
    fin_cases i <;> decide
  have he₁ : ∀ (j : Fin 3) (i : Fin 4), |(e₁ j).coeffs i| ≤ (1 : ℕ) := fun _ i => by
    fin_cases i <;> decide
  have hCm : IsRGSW 4 s m C_m e₀ e₁ := isRGSW_rgswEncrypt 4 s m a₀ a₁ e₀ e₁
  have hCzero : IsRGSW 4 s (if false then 1 else 0) C_zero e₀ e₁ := by
    simpa only [Bool.false_eq_true, ↓reduceIte] using isRGSW_rgswEncrypt 4 s 0 a₀ a₁ e₀ e₁
  have hCone : IsRGSW 4 s (if true then 1 else 0) C_one e₀ e₁ := by
    simpa only [↓reduceIte] using isRGSW_rgswEncrypt 4 s 1 a₀ a₁ e₀ e₁
  refine ⟨⟨phase_rgswExternalProduct 4 3 (by decide) s m C_m e₀ e₁ hCm ct₀,
      fun i => (abs_rgswExtNoise_le 4 3 1 ct₀ e₀ e₁ he₀ he₁ i).trans (by decide), by decide⟩,
    ?_⟩
  obtain ⟨hph0, hbd⟩ := phase_rgswCMux_bool (d := 4) (q := 2017) 4 3 1 (by decide) s false
    C_zero e₀ e₁ hCzero he₀ he₁ ct₀ ct₁
  obtain ⟨hph1, _⟩ := phase_rgswCMux_bool (d := 4) (q := 2017) 4 3 1 (by decide) s true
    C_one e₀ e₁ hCone he₀ he₁ ct₀ ct₁
  exact ⟨by simpa only [Bool.false_eq_true, ↓reduceIte] using hph0,
    by simpa only [↓reduceIte] using hph1,
    fun i => (hbd i).trans (by decide), by decide⟩

/-- Exercise defining equation lemmas (`rgswEncrypt_maskPart`, `rgswEncrypt_bodyPart`,
`rgswExternalProduct_eq`, `rgswCMux_eq`) from an external module without `import all`. -/
example {d q ℓ : ℕ} (b : ℕ) (s m : Negacyclic (ZMod q) d)
    (a₀ a₁ : Fin ℓ → Negacyclic (ZMod q) d) (e₀ e₁ : Fin ℓ → Negacyclic ℤ d)
    (ct₀ ct₁ : Ciphertext d q) (j : Fin ℓ) :
    let C := rgswEncrypt b s m a₀ a₁ e₀ e₁
    (C.maskPart j).mask = a₀ j ∧ (C.bodyPart j).mask = a₁ j ∧
      (rgswExternalProduct b ℓ C ct₀).mask =
        (∑ k : Fin ℓ, castPoly (polyDecomp b ℓ ct₀.mask k) * (C.maskPart k).mask) +
          ∑ k : Fin ℓ, castPoly (polyDecomp b ℓ ct₀.body k) * (C.bodyPart k).mask ∧
      rgswCMux b ℓ C ct₀ ct₁ = ct₀ + rgswExternalProduct b ℓ C (ct₁ - ct₀) := by
  intro C
  refine ⟨?_, ?_, ?_, rgswCMux_eq b ℓ C ct₀ ct₁⟩
  · rw [rgswEncrypt_maskPart]
  · rw [rgswEncrypt_bodyPart]
  · rw [rgswExternalProduct_eq]
