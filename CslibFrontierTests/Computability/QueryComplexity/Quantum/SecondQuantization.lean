/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.SecondQuantization.SamplingBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for `SecondQuantization`

Concrete and non-vacuity checks exercising the second-quantization compressed-oracle engine
(`FockSpace`, `QuasiEvenBound`, `PolynomialApprox`, `CondensateSandwich`, `Purification`,
`ProgressBound`, and `SamplingBound`), including strictly positive `κ > 0` parameter witnesses for
Theorem 7.1 (`expected_sample_distinct_prob_le`), Theorem 8.1 (`normBound_qec_succProj`),
Lemma 9.1 (`expected_succ_prob_eq_norm_sq`), Corollary 9.1
(`bosonPurifyV1_conj_phaseV2_eq_bosonOracle`), Theorem 10.1
(`norm_bosonPostQueryState_sub_sandwiched_le`), and Theorem 11.1
(`norm_compl_qecProj_postQuery_le`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.SecondQuantization

open Matrix Finset Cslib Cslib.Quantum Cslib.Quantum.CompressedOracle
open Cslib.Quantum.CompressedOracle.SecondQuantization
open scoped BigOperators Kronecker

/-! ### 1. Fock space, zero-momentum condensate, and momentum Hadamard -/

example : nonZeroOcc 2 2 (zeroModeSym 2 2) = 0 :=
  nonZeroOcc_zeroModeSym 2 2

example : oddNonZeroCount 2 2 (zeroModeSym 2 2) = 0 :=
  oddNonZeroCount_zeroModeSym 2 2

example : gammaWeight 2 2 (zeroModeSym 2 2) 0 = 2 := by
  simpa using gammaWeight_zero_mode (n := 2) (ℓ := 2) (by decide) (zeroModeSym 2 2)

example : fockHadamard 2 2 * fockHadamard 2 2 = 1 :=
  fockHadamard_mul_self 2 2

/-! ### 2. Concrete Theorem 8.1 (`normBound_qec_succProj`) witness -/

private def distinctFour : Unit → Fin 4 → BitString 4 :=
  fun _ j i => decide (i = j)

example :
    NormBound
      (((1 : Matrix Unit Unit ℂ) ⊗ₖ qecProj 4 4 1 1) *
        (((1 : Matrix Unit Unit ℂ) ⊗ₖ fockHadamard 4 4) * succProj 4 4 4 distinctFour *
          ((1 : Matrix Unit Unit ℂ) ⊗ₖ fockHadamard 4 4)) *
        ((1 : Matrix Unit Unit ℂ) ⊗ₖ qecProj 4 4 1 1))
      (2 * (2 * (4 : ℝ) * ((1 + 1 : ℕ) : ℝ) ^ 3 * Real.sqrt (4 : ℝ) /
        Real.sqrt (Real.sqrt ((2 : ℝ) ^ 4))) ^ 4) :=
  normBound_qec_succProj distinctFour (n := 4) (ℓ := 4) (v := 4) (r := 1) (o := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ### 3. Concrete Corollary 9.1 and Lemma 9.1 witnesses -/

example :
    (bosonPurifyV1 2 2 (W := Unit) (1 / 10))ᴴ * bosonPhaseV2 2 2 (W := Unit) *
        bosonPurifyV1 2 2 (W := Unit) (1 / 10) =
      bosonOracle 2 2 (W := Unit) (1 / 10) :=
  bosonPurifyV1_conj_phaseV2_eq_bosonOracle (by norm_num) 2 2

example (ψ₀ : EuclideanSpace ℂ ((Bool × BitString 2) × Unit)) :
    ∑ s : Sym (BitString 2) 2, ∑ u : BitString 2 → Bool,
        strongWeight (1 / 10) 2 2 s u *
          ‖(succProjAt s (fun _ (_ : Fin 1) => (0 : BitString 2))).toEuclideanLin
            (runQueryAlg 1 (fun _ => (1 : Matrix _ _ ℂ)) (classicalPhaseOracle u) ψ₀)‖ ^ 2 =
      ‖((((1 : Matrix (((Bool × BitString 2) × Unit) × (BitString 2 → Bool))
              (((Bool × BitString 2) × Unit) × (BitString 2 → Bool)) ℂ) ⊗ₖ fockHadamard 2 2) *
          succProj 2 2 1 (fun _ (_ : Fin 1) => (0 : BitString 2)) *
          ((1 : Matrix (((Bool × BitString 2) × Unit) × (BitString 2 → Bool))
              (((Bool × BitString 2) × Unit) × (BitString 2 → Bool)) ℂ) ⊗ₖ
            fockHadamard 2 2)).toEuclideanLin
          (bosonPostQueryState 2 2 (1 / 10) 1 (fun _ => (1 : Matrix _ _ ℂ)) ψ₀))‖ ^ 2 :=
  expected_succ_prob_eq_norm_sq (by norm_num) (fun _ => 1) ψ₀ _

/-! ### 4. Strictly positive `κ > 0` non-vacuity witness for Theorems 10.1, 11.1, and 7.1 -/

private noncomputable def witnessR (n : ℕ) : ℕ :=
  let r := max 1 (sandwichInnerRad 1 ((1 / 2 : ℝ) / (2 : ℝ) ^ (n + 2)))
  r + 2 * aKrausDeg 1 r ((1 / 2 : ℝ) / (2 : ℝ) ^ (n + 2) / (4 * ((1 : ℕ) + 1 : ℝ)))

example (n : ℕ) (ℓ : ℕ) (hrℓ : max 1 (sandwichInnerRad 1 ((1 / 2 : ℝ) / (2 : ℝ) ^ (n + 2))) ≤ ℓ)
    (hℓN : 4 * ℓ ≤ 2 ^ n)
    (ψ₀ : EuclideanSpace ℂ ((Bool × BitString n) × Unit))
    (guesses : (Bool × BitString n) × Unit → Fin 4 → BitString n) :
    let r := max 1 (sandwichInnerRad 1 ((1 / 2 : ℝ) / (2 : ℝ) ^ (n + 2)))
    let R := witnessR n
    let κ : ℝ := (2 * ((R + 1 : ℕ) : ℝ) ^ 4)⁻¹
    0 < κ ∧
      ∑ s : Sym (BitString n) ℓ, ∑ u : BitString n → Bool,
          strongWeight κ n ℓ s u *
            ‖(succProjAt s guesses).toEuclideanLin
              (runQueryAlg 1 (fun _ => (1 : Matrix _ _ ℂ)) (classicalPhaseOracle u) ψ₀)‖ ^ 2 ≤
        (4 * (2 * (4 : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 3 * Real.sqrt (ℓ : ℝ) /
              Real.sqrt (Real.sqrt ((2 : ℝ) ^ n))) ^ 4 +
          2 * (1 / 2 + (Nat.choose (1 + 1) (1 - 1) : ℝ) *
            (32 * qecStepRate κ R ℓ) ^ (1 + 1)) ^ 2) *
        ‖ψ₀‖ ^ 2 := by
  intro r R κ
  have hκpos : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 := by
    refine inv_le_one_of_one_le₀ ?_
    have hR1 : (1 : ℝ) ≤ ((R + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos R
    have hpow : (1 : ℝ) ≤ ((R + 1 : ℕ) : ℝ) ^ 4 := one_le_pow₀ hR1
    linarith
  have hℓ1 : (1 : ℝ) ≤ Real.sqrt (ℓ : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _), one_pow]
    exact_mod_cast (le_trans (le_max_left 1 _) hrℓ)
  have hsmall : κ * ((R + 1 : ℕ) : ℝ) ^ 4 / Real.sqrt (ℓ : ℝ) ≤ 1 / 2 := by
    have hne : ((R + 1 : ℕ) : ℝ) ^ 4 ≠ 0 := by positivity
    have hprod : κ * ((R + 1 : ℕ) : ℝ) ^ 4 = 1 / 2 := by
      simp only [κ]; field_simp [hne]
    rw [hprod]
    exact div_le_self (by norm_num) hℓ1
  refine ⟨hκpos, ?_⟩
  have hbound := expected_sample_distinct_prob_le (n := n) (ℓ := ℓ) (v := 4) (T := 1)
    (r := r) (R := R) (o := 1) (W := Unit)
    le_rfl (le_max_left _ _) hrℓ hℓN (by decide) (by decide)
    hκpos.le hκ1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    hsmall (by simpa only [mul_one] using le_max_right 1 _)
    (by simp only [R, witnessR, r, mul_one]; exact le_rfl)
    (fun _ => 1) (fun _ φ => by simp) ψ₀ guesses
  simpa only [Nat.cast_ofNat] using hbound

end CslibFrontierTests.SecondQuantization
