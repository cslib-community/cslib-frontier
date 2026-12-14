/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.RLWE.RGSW.Concrete

/-!
# Concrete Witnesses for Core RGSW External Product and Homomorphic CMux

External-module tests and multi-premise non-vacuity witnesses for
`CslibFrontier.Crypto.Computational.RLWE.RGSW` and
`CslibFrontier.Crypto.Computational.RLWE.RGSW.Concrete` (without `import all`):

1. **Concrete RGSW witness at `d = 4`, `b = 4`, `ℓ = 3`, `q = 2017`**
   (`2017 ≤ 2 ^ (3 * 4) = 4096` and `2 * 360 < 2017`): exercises `rgswEncrypt`,
   `isRGSW_rgswEncrypt`, `phase_rgswExternalProduct`, `abs_rgswExtNoise_le`, and
   `phase_rgswCMux_bool` on both selector bits (`false` and `true`) with manifestly nonzero
   external-product noise bounded by `2 * 3 * 4 * (2 ^ 4 - 1) * 1 = 360`.
2. **External defining-equation check**: exercises `rgswEncrypt_maskPart`,
   `rgswEncrypt_bodyPart`, `rgswExternalProduct_eq`, and `rgswCMux_eq` without `import all`.
3. **Concrete noise margins, scaled CMux-tree decryption, algebraic/rounding sharpness,
   finite-control transfers, and breaks** (`section Concrete`): exercises
   `rgswScaledDecryptCorrect_cmuxTree` at `d = 2, Q = 1024, p = 2, b = 5, ℓ = 2, k = 1`,
   `rgswConcreteError_lt_one`, `not_phase_rgswExternalProduct_of_overflow`,
   `not_phase_rgswCMux_of_overflow`, `not_modulusSwitch_two_of_noise_quarter_q`,
   `rgsw_indistinguishableWithin_of_moduleLWEWith`, `advantage_rgswNoiselessParity_zero_one`
   (`3 / 4` at `d = 2, q = 4, ℓ = 1`), `not_rgsw_indistinguishable_of_noiseless`,
   `not_decisionModuleLWEWith_of_noiseless`, and `not_rgsw_secretSearch_indistinguishableWithin`
   (`3 ^ 4 = 81 < 512 = 8 ^ 3` at `d = 1, q = 8, ℓ = 2, B_e = 1`).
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

section Concrete

open Cslib.Crypto Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal

/-- Concrete noise-margin formulas, `< 1` advantage criteria, and depth-`1` scaled CMux-tree
modulus-switching witness at `d = 2, Q = 1024, p = 2, b = 5, ℓ = 2, B_rgsw = 1, B_M = 1, B_in = 1`
(`2 ^ (2 * 5) = 1024` and `2 * (2 * (1 + 248) + 0) = 996 < 1024`). -/
example :
    rgswExternalNoiseBound 4 4 3 1 = 360 ∧
    cmuxTreeNoiseBound 2 5 2 1 1 = 248 ∧
    monomialFoldNoiseBound 2 5 2 1 1 = 249 ∧
    rgswConcreteError (1 / 4 : ℝ≥0) < 1 ∧
    rgswConcreteError (1 / 2 ^ 129 : ℝ≥0) ≤ 1 / 2 ^ 128 ∧
    rgswConcreteError (1 / 2 ^ 129 : ℝ≥0) < 1 ∧
    (let s : Negacyclic (ZMod 1024) 2 := Negacyclic.ofCoeffs ![1, -1]
     let a₀ : Fin 2 → Negacyclic (ZMod 1024) 2 := fun _ => Negacyclic.ofCoeffs ![3, 7]
     let a₁ : Fin 2 → Negacyclic (ZMod 1024) 2 := fun _ => Negacyclic.ofCoeffs ![5, 11]
     let e₀ : Fin 1 → Fin 2 → Negacyclic ℤ 2 := fun _ _ => Negacyclic.ofCoeffs ![1, 0]
     let e₁ : Fin 1 → Fin 2 → Negacyclic ℤ 2 := fun _ _ => Negacyclic.ofCoeffs ![0, -1]
     let mInt : Fin 2 → Negacyclic ℤ 2 := fun j =>
       if j.val = 0 then Negacyclic.ofCoeffs ![1, 0] else Negacyclic.ofCoeffs ![0, 1]
     let eLeaf : Fin 2 → Negacyclic ℤ 2 := fun _ => Negacyclic.ofCoeffs ![1, -1]
     let cts : Fin 2 → Ciphertext 2 1024 := fun j =>
       ⟨Negacyclic.ofCoeffs ![2, 5],
        Negacyclic.ofCoeffs ![2, 5] * s +
          ((1024 / 2 : ℕ) : ZMod 1024) • castPoly (mInt j) + castPoly (eLeaf j)⟩
     let selF : Fin 1 → RGSWCiphertext 2 1024 2 := fun lvl =>
       rgswEncrypt 5 s 0 a₀ a₁ (e₀ lvl) (e₁ lvl)
     let selT : Fin 1 → RGSWCiphertext 2 1024 2 := fun lvl =>
       rgswEncrypt 5 s 1 a₀ a₁ (e₀ lvl) (e₁ lvl)
     (∀ i : Fin 2,
       ZMod.modulusSwitch 2 (((cmuxTree 5 2 1 selF cts).phase s).coeffs i) =
         ((mInt (BitString.equivFin 1 fun _ => false)).coeffs i : ZMod 2)) ∧
     (∀ i : Fin 2,
       ZMod.modulusSwitch 2 (((cmuxTree 5 2 1 selT cts).phase s).coeffs i) =
         ((mInt (BitString.equivFin 1 fun _ => true)).coeffs i : ZMod 2))) := by
  refine ⟨rfl, rfl, rfl,
    rgswConcreteError_lt_one (by norm_num),
    rgswConcreteError_le_inv_two_pow le_rfl,
    rgswConcreteError_lt_one_of_two_pow (s := 128) (by omega) le_rfl, ?_⟩
  intro s a₀ a₁ e₀ e₁ mInt eLeaf cts selF selT
  have he₀ : ∀ lvl (j : Fin 2) (i : Fin 2), |(e₀ lvl j).coeffs i| ≤ (1 : ℕ) :=
    fun _ _ i => by fin_cases i <;> decide
  have he₁ : ∀ lvl (j : Fin 2) (i : Fin 2), |(e₁ lvl j).coeffs i| ≤ (1 : ℕ) :=
    fun _ _ i => by fin_cases i <;> decide
  have hm : ∀ (j : Fin 2) (i : Fin 2), |(mInt j).coeffs i| ≤ (1 : ℕ) :=
    fun j i => by fin_cases j <;> fin_cases i <;> decide
  have heL : ∀ (j : Fin 2) (i : Fin 2), |(eLeaf j).coeffs i| ≤ (1 : ℕ) :=
    fun _ i => by fin_cases i <;> decide
  have hcts : ∀ j : Fin 2, (cts j).phase s =
      ((1024 / 2 : ℕ) : ZMod 1024) • castPoly (mInt j) + castPoly (eLeaf j) := by
    intro j
    simp [cts, Ciphertext.phase, add_assoc]
  have hselF : ∀ lvl : Fin 1,
      IsRGSW 5 s (if (fun _ : Fin 1 => false) lvl then 1 else 0) (selF lvl) (e₀ lvl) (e₁ lvl) :=
    fun lvl => by simpa using isRGSW_rgswEncrypt 5 s 0 a₀ a₁ (e₀ lvl) (e₁ lvl)
  have hselT : ∀ lvl : Fin 1,
      IsRGSW 5 s (if (fun _ : Fin 1 => true) lvl then 1 else 0) (selT lvl) (e₀ lvl) (e₁ lvl) :=
    fun lvl => by simpa using isRGSW_rgswEncrypt 5 s 1 a₀ a₁ (e₀ lvl) (e₁ lvl)
  exact ⟨fun i => rgswScaledDecryptCorrect_cmuxTree 5 2 1 1 1 1 (by decide) s (fun _ => false)
      selF e₀ e₁ hselF he₀ he₁ cts mInt eLeaf hcts hm heL (by decide) i,
    fun i => rgswScaledDecryptCorrect_cmuxTree 5 2 1 1 1 1 (by decide) s (fun _ => true)
      selT e₀ e₁ hselT he₀ he₁ cts mInt eLeaf hcts hm heL (by decide) i⟩

/-- Concrete algebraic overflow (`2 ^ (2 * 2) = 16 < 17`), exact quarter-modulus binary rounding
boundary (`Q = 16`, `e = 4` hitting `2 * (2 * 4) = 16`), and zero-length / zero-dim collapse. -/
example :
    Nonempty (Subsingleton (RGSWCiphertext 4 17 0)) ∧
    Nonempty (Subsingleton (RGSWCiphertext 0 17 3)) ∧
    (let C := rgswEncrypt 2 (1 : Negacyclic (ZMod 17) 2) 1 (0 : Fin 2 → _) 0 0 0
     let ct : Ciphertext 2 17 := ⟨((2 ^ (2 * 2) : ℕ) : ZMod 17) • 1, 0⟩
     IsRGSW 2 1 1 C 0 0 ∧
       (rgswExternalProduct 2 2 C ct).phase 1 ≠
         1 * ct.phase 1 + castPoly (rgswExtNoise 2 2 ct 0 0)) ∧
    (let C := rgswEncrypt 2 (1 : Negacyclic (ZMod 17) 2) (if true then 1 else 0)
       (0 : Fin 2 → _) 0 0 0
     let ct₀ : Ciphertext 2 17 := 0
     let ct₁ : Ciphertext 2 17 := ⟨((2 ^ (2 * 2) : ℕ) : ZMod 17) • 1, 0⟩
     (rgswCMux 2 2 C ct₀ ct₁).phase 1 ≠
       (if true then ct₁ else ct₀).phase 1 + castPoly (rgswExtNoise 2 2 (ct₁ - ct₀) 0 0)) ∧
    ZMod.modulusSwitch 2 ((4 : ℤ) : ZMod (4 * 4)) ≠ (0 : ZMod 2) :=
  ⟨⟨subsingleton_rgswCiphertext_of_zero_length 4 17⟩,
    ⟨subsingleton_rgswCiphertext_of_zero_dim 17 3⟩,
    not_phase_rgswExternalProduct_of_overflow (d := 2) (q := 17) (by decide) 2 2 (by decide) 0 0,
    not_phase_rgswCMux_of_overflow (d := 2) (q := 17) (by decide) 2 2 (by decide) 0 0,
    not_modulusSwitch_two_of_noise_quarter_q (H := 4) (by decide)⟩

/-- Concrete `< 1` finite-control transfer at fixed parameters `d = 2, q = 17, b = 3, ℓ = 2`
(`2 ^ (2 * 3) = 64 ≥ 17`), discharging all six polytime schedule premises concretely via
`ComputableInPolyTime.const` and yielding concrete `< 1` bound `rgswConcreteError (1 / 8) < 1`. -/
example (secret : (κ : ℕ) → PMF (Fin 1 → Fin 2 → ZMod 17))
    (errMask errBody : (κ : ℕ) → PMF (Fin 2 → Negacyclic (ZMod 17) 2))
    (hLWE : Game.IndistinguishableWithin
      (fun D κ => ModuleLWE.realGame (secret κ)
        (combineRGSWErrorLaw (errMask κ) (errBody κ)) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ))
      (WithinModuleLWEControl (fun _ => 2 * 2) (fun _ => 1) (fun _ => 2) (fun _ => 17))
      (fun _ _ => (1 / 8 : ℝ≥0))) :
    Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (rgswEncodedEnsemble (fun _ => 2) (fun _ => 17) (fun _ => 3) (fun _ => 2)
          (fun k => polyLaw (secret k)) errMask errBody (fun _ => 0) κ) (W κ))
      (fun W κ => distinguishingGame
        (rgswEncodedEnsemble (fun _ => 2) (fun _ => 17) (fun _ => 3) (fun _ => 2)
          (fun k => polyLaw (secret k)) errMask errBody (fun _ => 1) κ) (W κ))
      WithinDistinguisherControl (fun _ _ => rgswConcreteError (1 / 8 : ℝ≥0)) ∧
    rgswConcreteError (1 / 8 : ℝ≥0) < 1 := by
  have hd : ComputableInPolyTime (fun _ : ℕ => 2) encUnary encUnary :=
    ComputableInPolyTime.const 2
  have hq : ComputableInPolyTime (fun _ : ℕ => 17) encUnary encNat :=
    ComputableInPolyTime.const 17
  have hb : ComputableInPolyTime (fun _ : ℕ => 3) encUnary encNat :=
    ComputableInPolyTime.const 3
  have hℓ : ComputableInPolyTime (fun _ : ℕ => 2) encUnary encUnary :=
    ComputableInPolyTime.const 2
  have hm₀ : ComputableInPolyTime
      (fun _ : ℕ => polyResidues (0 : Negacyclic (ZMod 17) 2).coeffs) encUnary (encList encNat) :=
    ComputableInPolyTime.const _
  have hm₁ : ComputableInPolyTime
      (fun _ : ℕ => polyResidues (1 : Negacyclic (ZMod 17) 2).coeffs) encUnary (encList encNat) :=
    ComputableInPolyTime.const _
  obtain ⟨_, _, _, _, _, _, hInd⟩ :=
    rgsw_indistinguishableWithin_of_moduleLWEWith (fun _ => 2) (fun _ => 17) (fun _ => 3)
      (fun _ => 2) secret errMask errBody (fun _ => 0) (fun _ => 1)
      hd hq hb hℓ hm₀ hm₁ (ε := fun _ _ => (1 / 8 : ℝ≥0)) (fun _ _ _ _ _ _ => le_rfl) hLWE
  exact ⟨hInd, rgswConcreteError_lt_one (by norm_num)⟩

/-- Concrete strict-PPT noiseless even-modulus parity break at `d = 2, q = 4, b = 1, ℓ = 1`
(exact advantage `3 / 4` between `0` and `1`, refuting `< 3 / 4` concrete bounds, asymptotic
indistinguishability, and noiseless `DecisionModuleLWEWith`) plus exponential secret-search break
at `d = 1, q = 8, b = 2, ℓ = 2, B_e = 1` (`3 ^ 4 = 81 < 512 = 8 ^ 3`, advantage
`≥ 1 - 81 / 512 > 0`). -/
example :
    let d : ℕ → ℕ := fun _ => 2
    let q : ℕ → ℕ := fun _ => 4
    let b : ℕ → ℕ := fun _ => 1
    let ℓ : ℕ → ℕ := fun _ => 1
    let sec : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)) :=
      fun _ => PMF.uniformOfFintype _
    let secP : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ)) := fun k => polyLaw (sec k)
    IsPPTOn (encProd encUnary encBits) encBool
      (fun x => rgswNoiselessParityDistinguisher ℓ d x.1 x.2) ∧
    Game.advantage
      (distinguishingGame
        (rgswEncodedEnsemble d q b ℓ secP (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
          (fun _ => 0) 0) (rgswNoiselessParityDistinguisher ℓ d 0))
      (distinguishingGame
        (rgswEncodedEnsemble d q b ℓ secP (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
          (fun _ => 1) 0) (rgswNoiselessParityDistinguisher ℓ d 0)) =
      1 - (1 / 2 : ℝ≥0) ^ (2 * 1) ∧
    ¬ Game.IndistinguishableWithin
      (fun (D : Crypto.Distinguisher) k => distinguishingGame
        (rgswEncodedEnsemble d q b ℓ secP (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
          (fun _ => 0) k) (D k))
      (fun (D : Crypto.Distinguisher) k => distinguishingGame
        (rgswEncodedEnsemble d q b ℓ secP (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
          (fun _ => 1) k) (D k))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ ComputationallyIndistinguishable
      (rgswEncodedEnsemble d q b ℓ secP (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 0))
      (rgswEncodedEnsemble d q b ℓ secP (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 1)) ∧
    ¬ DecisionModuleLWEWith (fun k => 2 * ℓ k) (fun _ => 1) d q sec (fun _ => PMF.pure 0) ∧
    (let eInt : (κ : ℕ) → PMF (Fin 2 → Negacyclic ℤ 1) :=
       fun _ => PMF.pure (fun _ => Negacyclic.ofCoeffs ![1])
     (0 : ℝ≥0) < 1 - (((2 * 1 + 1 : ℕ) : ℝ≥0) ^ (2 * 2) / (8 : ℝ≥0) ^ (2 * 2 - 1)) ^ 1 ∧
     ¬ Game.IndistinguishableWithin
       (fun (D : Crypto.Distinguisher) k => distinguishingGame
         (rgswEncodedEnsemble (fun _ => 1) (fun _ => 8) (fun _ => 2) (fun _ => 2)
           (fun _ => PMF.uniformOfFintype _)
           (fun m => (eInt m).map fun e j => castPoly (e j))
           (fun m => (eInt m).map fun e j => castPoly (e j)) (fun _ => 0) k) (D k))
       (fun (D : Crypto.Distinguisher) k => distinguishingGame
         (rgswUniformEnsemble (fun _ => 1) (fun _ => 8) (fun _ => 2) k) (D k))
       (fun _ (_ : Unit) _ => True) (fun _ _ => (0 : ℝ≥0))) := by
  intro d q b ℓ sec secP
  have hℓ : ComputableInPolyTime ℓ encUnary encUnary := ComputableInPolyTime.const 1
  have hd : ComputableInPolyTime d encUnary encUnary := ComputableInPolyTime.const 2
  have hle14 : (1 / 2 : ℝ≥0) ^ (2 * 1) ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    norm_num
  have hlt : (1 / 2 : ℝ≥0) < 1 - (1 / 2 : ℝ≥0) ^ (2 * 1) := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_sub hle14]
    norm_num
  refine ⟨isPPT_rgswNoiselessParityDistinguisher hℓ hd,
    advantage_rgswNoiselessParity_zero_one d q b ℓ secP (by decide) (by decide) (by decide),
    not_rgsw_controlWithin_of_noiseless d q b ℓ secP (κ := 0) (r := ())
      (Within := fun _ (_ : Unit) _ => True) (ε := fun _ _ => (1 / 2 : ℝ≥0))
      (by decide) (by decide) (by decide) trivial hlt,
    not_rgsw_indistinguishable_of_noiseless d q b ℓ secP hℓ hd
      (Filter.Eventually.of_forall fun _ => by decide)
      (Filter.Eventually.of_forall fun _ => by decide)
      (Filter.Eventually.of_forall fun _ => by decide),
    not_decisionModuleLWEWith_of_noiseless d q ℓ sec hℓ hd
      (Filter.Eventually.of_forall fun _ => by decide)
      (Filter.Eventually.of_forall fun _ => by decide)
      (Filter.Eventually.of_forall fun _ => by decide), ?_⟩
  intro eInt
  have hpos : (0 : ℝ≥0) <
      1 - (((2 * 1 + 1 : ℕ) : ℝ≥0) ^ (2 * 2) / (8 : ℝ≥0) ^ (2 * 2 - 1)) ^ 1 :=
    one_sub_secretSearch_ratio_pos (d := 1) (q := 8) (ℓ := 2) (B_e := 1) (by decide) (by decide)
  have he : ∀ e ∈ (eInt 0).support, ∀ (j : Fin 2) (i : Fin 1), |(e j).coeffs i| ≤ (1 : ℕ) := by
    intro e he j i
    have hmem : e = fun _ => Negacyclic.ofCoeffs ![1] := by simpa [eInt] using he
    subst hmem
    fin_cases i
    simp
  exact ⟨hpos, not_rgsw_secretSearch_indistinguishableWithin (fun _ => 1) (fun _ => 8)
    (fun _ => 2) (fun _ => 2) (fun _ => 1) (fun _ => PMF.uniformOfFintype _) eInt eInt
    (κ := 0) (r := ()) (by decide) he he trivial hpos⟩

end Concrete
