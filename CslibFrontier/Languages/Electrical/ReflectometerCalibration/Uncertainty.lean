/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.ReflectometerCalibration.Enclosure

/-!
# One-port measurement uncertainty after calibration

A calibrated one-port reflectometer (a vector network analyzer port is the usual instance) reads a
load `Γ` through its true error box `e` (`OnePortError.measure`), the reading is perturbed by
noise and drift, and the instrument corrects the perturbed reading `w` with an *estimate* `ê` of
the error box (`OnePortError.correct`). This file bounds the distance from the corrected value
`ê.correct w` to the true load `Γ`, exactly and with closed forms, in the three standard ways.

## The residual error box

The composition of the correction with the true box is again a one-port error box `E`, the
*residual* box, with residual directivity `E.D`, source match `E.S` and tracking `E.R` (near
`1`). The usual uncertainty model `|E.D| + |E.R - 1| |Γ| + |E.S| |Γ|²` is a first-order
approximation of `E.measure Γ - Γ`. The exact error is (`OnePortError.measure_sub_self`)

  `E.measure Γ - Γ = (E.D + (E.R - 1 - E.D E.S) Γ + E.S Γ²) / (1 - E.S Γ)`,

so (`OnePortError.norm_measure_sub_le`) with `|E.D| ≤ dD`, `|E.S| ≤ dS`, `|E.R - 1| ≤ dT`,
`|Γ| ≤ ρ` and `dS ρ < 1`:

  `|E.measure Γ - Γ| ≤ (dD + (dT + dD dS) ρ + dS ρ²) / (1 - dS ρ)`.

The second-order cross term `dD dS ρ` and the denominator are what the first-order model drops.

## From the error-box estimate

If instead the estimate `ê` is known to be within `δD`, `δS`, `δR` of the true box term by term,
the reading `w` is within `η` of the true reading `e.measure Γ`, `|Γ| ≤ ρ`, `|e.S| ≤ σ`,
`|ê.S| ≤ σ'` and `|e.R| ≥ τ > 0`, then (`norm_correct_sub_le`)

  `|ê.correct w - Γ| ≤ uncNum / (1 - uncLoss)`, where
  `uncNum = ((δD + η)(1 + σ' ρ) + δR ρ) (1 + σ ρ) / τ + δS ρ²`,
  `uncLoss = (δR + σ' (δD + η)) (1 + σ ρ) / τ + δS ρ`,

whenever `σ ρ < 1` and `uncLoss < 1`; the correction's denominator is then nonzero. The three
terms of `uncNum` are the directivity term (with the noise, which enters exactly as a directivity
error), the tracking term `∝ ρ` and the source-match term `∝ ρ²`; `uncLoss` collects the
second-order terms. The noise-only case `δD = δS = δR = 0`, `ê = e` bounds how far a perturbed
reading moves the corrected value (`norm_correct_sub_le_of_noise`). `uncBound` and `uncCheck`
evaluate the bound over `ℚ` (`norm_correct_sub_le_uncBound`).

## Chaining with OSL calibration

For an OSL-calibrated instrument the estimate is `oslSolve c m` for the standards' definitions
`c` and their *noisy* readings `m`. Noise on a standard's reading is a perturbation of the
standard: `e.correct (m i)` is a standard read exactly as `m i`, within `s i` of the true
standard `x i`. So the tolerances of `Enclosure` (`oslDisk_contains`) apply with `r + s`, at the
load `e.correct w` read exactly as `w`, which is within `t` of the true load. The
**measurement disk** `measDisk c m w r s t` has center the corrected value and radius
`oslRadius c (r + s) g + t` (`measDisk_contains`); with `s` and `t` the noise bounds of
`norm_correct_sub_le_of_noise`, the disk is certified from the definitions, the readings, the
tolerances, the noise levels and bounds `|e.S| ≤ σ`, `|e.R| ≥ τ` on the true box only
(`measDisk_contains_of_noise`). Drift between calibration and measurement is either a
perturbation of the readings (in `η`) or of the box (in `δD`, `δS`, `δR`); leakage into the
receiver is part of the directivity, and its drift is in `δD`.

## Main definitions

* `Cslib.Electrical.Reflectometer.uncNum`, `Cslib.Electrical.Reflectometer.uncLoss`: numerator
  and second-order loss of the bound.
* `Cslib.Electrical.Reflectometer.uncBound`, `Cslib.Electrical.Reflectometer.uncCheck`,
  `Cslib.Electrical.Reflectometer.noiseBound`: rational evaluation.
* `Cslib.Electrical.Reflectometer.measDisk`: the certified disk of an OSL-corrected reading.

## Main results

* `Cslib.Electrical.Reflectometer.OnePortError.measure_sub_self`,
  `Cslib.Electrical.Reflectometer.OnePortError.norm_measure_sub_le`: the residual-box model,
  exact.
* `Cslib.Electrical.Reflectometer.correct_sub_eq`,
  `Cslib.Electrical.Reflectometer.norm_correct_sub_le`,
  `Cslib.Electrical.Reflectometer.norm_correct_sub_le_of_noise`,
  `Cslib.Electrical.Reflectometer.norm_correct_sub_le_uncBound`: the bound from an error-box
  estimate and a noisy reading.
* `Cslib.Electrical.Reflectometer.measDisk_contains`,
  `Cslib.Electrical.Reflectometer.measDisk_contains_of_noise`: OSL calibration with noisy
  readings of the standards and of the load.

## References

* Hewlett-Packard, *Applying Error Correction to Network Analyzer Measurements*, Application Note
  1287-3, publication 5965-7709E, 1997 (p. 4, "One-Port Calibration"), for the error model. The
  bounds are original; they make exact the first-order residual-error model of that note.
-/

public section

namespace Cslib.Electrical.Reflectometer

open Cslib.LinearAlgebra (toComplex)

/-! ## The residual error box -/

namespace OnePortError

/-- **The exact residual error.** For any one-port error box `E` (a residual box: the
correction composed with the true box),
`E.measure Γ - Γ = (E.D + (E.R - 1 - E.D E.S) Γ + E.S Γ²) / (1 - E.S Γ)`. -/
theorem measure_sub_self {K : Type*} [Field K] (E : OnePortError K) {Γ : K}
    (hΓ : 1 - E.S * Γ ≠ 0) :
    E.measure Γ - Γ = (E.D + (E.R - 1 - E.D * E.S) * Γ + E.S * Γ ^ 2) / (1 - E.S * Γ) := by
  rw [measure_eq, eq_div_iff hΓ, sub_mul, add_mul, div_mul_cancel₀ _ hΓ]
  ring

/-- **The residual-error model, exact.** With residual directivity `|E.D| ≤ dD`, source match
`|E.S| ≤ dS`, tracking `|E.R - 1| ≤ dT` and a load `|Γ| ≤ ρ` with `dS ρ < 1`,
`|E.measure Γ - Γ| ≤ (dD + (dT + dD dS) ρ + dS ρ²) / (1 - dS ρ)`. -/
theorem norm_measure_sub_le {𝕜 : Type*} [NormedField 𝕜] (E : OnePortError 𝕜) {Γ : 𝕜}
    {dD dS dT ρ : ℝ} (hD : ‖E.D‖ ≤ dD) (hS : ‖E.S‖ ≤ dS) (hT : ‖E.R - 1‖ ≤ dT) (hΓ : ‖Γ‖ ≤ ρ)
    (h1 : dS * ρ < 1) :
    ‖E.measure Γ - Γ‖ ≤ (dD + (dT + dD * dS) * ρ + dS * ρ ^ 2) / (1 - dS * ρ) := by
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hΓ
  have hdD : 0 ≤ dD := (norm_nonneg _).trans hD
  have hdS : 0 ≤ dS := (norm_nonneg _).trans hS
  have hdT : 0 ≤ dT := (norm_nonneg _).trans hT
  have hSΓ : ‖E.S * Γ‖ ≤ dS * ρ := by
    rw [norm_mul]; exact mul_le_mul hS hΓ (norm_nonneg _) hdS
  have hP : 1 - dS * ρ ≤ ‖1 - E.S * Γ‖ := by
    have := norm_sub_norm_le (1 : 𝕜) (E.S * Γ)
    rw [norm_one] at this
    linarith
  have hP0 : 1 - E.S * Γ ≠ 0 := norm_pos_iff.1 (by linarith)
  have hN : ‖E.D + (E.R - 1 - E.D * E.S) * Γ + E.S * Γ ^ 2‖ ≤
      dD + (dT + dD * dS) * ρ + dS * ρ ^ 2 := by
    have hc : ‖E.R - 1 - E.D * E.S‖ ≤ dT + dD * dS := by
      refine (norm_sub_le _ _).trans (add_le_add hT ?_)
      rw [norm_mul]; exact mul_le_mul hD hS (norm_nonneg _) hdD
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hD ?_)) ?_)
    · rw [norm_mul]
      exact mul_le_mul hc hΓ (norm_nonneg _) (by positivity)
    · rw [norm_mul, norm_pow]
      exact mul_le_mul hS (pow_le_pow_left₀ (norm_nonneg _) hΓ 2) (by positivity) hdS
  rw [measure_sub_self E hP0, norm_div]
  exact div_le_div₀ ((norm_nonneg _).trans hN) hN (by linarith) hP

end OnePortError

/-! ## The bound from an error-box estimate -/

section Estimate

variable {F : Type*} [Field F]

/-- The numerator of the one-port uncertainty bound:
`((δD + η)(1 + σ' ρ) + δR ρ) (1 + σ ρ) / τ + δS ρ²`. -/
@[expose] def uncNum (δD δS δR η σ σ' τ ρ : F) : F :=
  ((δD + η) * (1 + σ' * ρ) + δR * ρ) * ((1 + σ * ρ) / τ) + δS * ρ ^ 2

/-- The second-order loss of the one-port uncertainty bound:
`(δR + σ' (δD + η)) (1 + σ ρ) / τ + δS ρ`. -/
@[expose] def uncLoss (δD δS δR η σ σ' τ ρ : F) : F :=
  (δR + σ' * (δD + η)) * ((1 + σ * ρ) / τ) + δS * ρ

variable {K : Type*} [Field K]

/-- **The exact error of a corrected noisy reading.** With the true box `e`, the estimate `ê`,
the perturbed reading `w` of a load `Γ` (`1 - e.S Γ ≠ 0`) and the abbreviations
`P = (1 - e.S Γ) / e.R`, `ε = (e.D - ê.D) + (w - e.measure Γ)` (directivity error plus noise),
`b = ê.S - e.S`, `c = ê.R - e.R`, the correction's denominator is
`e.R / (1 - e.S Γ) · (1 + (c + ê.S ε) P + b Γ)` and, when that is nonzero,
`ê.correct w - Γ = ((ε (1 - ê.S Γ) - c Γ) P - b Γ²) / (1 + (c + ê.S ε) P + b Γ)`. -/
theorem correct_sub_eq {e ê : OnePortError K} {Γ w : K} (hR : e.R ≠ 0) (hP : 1 - e.S * Γ ≠ 0) :
    ê.R + ê.S * (w - ê.D) = e.R / (1 - e.S * Γ) *
        (1 + (ê.R - e.R + ê.S * (e.D - ê.D + (w - e.measure Γ))) * ((1 - e.S * Γ) / e.R) +
          (ê.S - e.S) * Γ) ∧
      (1 + (ê.R - e.R + ê.S * (e.D - ê.D + (w - e.measure Γ))) * ((1 - e.S * Γ) / e.R) +
          (ê.S - e.S) * Γ ≠ 0 →
        ê.correct w - Γ =
          (((e.D - ê.D + (w - e.measure Γ)) * (1 - ê.S * Γ) - (ê.R - e.R) * Γ) *
              ((1 - e.S * Γ) / e.R) - (ê.S - e.S) * Γ ^ 2) /
            (1 + (ê.R - e.R + ê.S * (e.D - ê.D + (w - e.measure Γ))) * ((1 - e.S * Γ) / e.R) +
              (ê.S - e.S) * Γ)) := by
  have hm : e.measure Γ = e.D + e.R * Γ / (1 - e.S * Γ) := OnePortError.measure_eq e Γ
  have hP' : 1 - Γ * e.S ≠ 0 := by rwa [mul_comm]
  have hden : ê.R + ê.S * (w - ê.D) = e.R / (1 - e.S * Γ) *
      (1 + (ê.R - e.R + ê.S * (e.D - ê.D + (w - e.measure Γ))) * ((1 - e.S * Γ) / e.R) +
        (ê.S - e.S) * Γ) := by
    rw [hm]; field_simp; ring
  refine ⟨hden, fun hX => ?_⟩
  have hnum : w - ê.D = e.R / (1 - e.S * Γ) *
      (Γ * (1 + (ê.R - e.R + ê.S * (e.D - ê.D + (w - e.measure Γ))) * ((1 - e.S * Γ) / e.R) +
          (ê.S - e.S) * Γ) +
        (((e.D - ê.D + (w - e.measure Γ)) * (1 - ê.S * Γ) - (ê.R - e.R) * Γ) *
            ((1 - e.S * Γ) / e.R) - (ê.S - e.S) * Γ ^ 2)) := by
    rw [hm]; field_simp; ring
  rw [OnePortError.correct_eq, hden, hnum, mul_div_mul_left _ _ (div_ne_zero hR hP), add_div,
    mul_div_cancel_right₀ _ hX, add_sub_cancel_left]

variable {𝕜 : Type*} [NormedField 𝕜]

/-- **One-port uncertainty from an error-box estimate.** If the estimate `ê` is within `δD`,
`δS`, `δR` of the true box `e` term by term, the reading `w` is within `η` of the true reading
`e.measure Γ`, the load has `|Γ| ≤ ρ`, `|e.S| ≤ σ`, `|ê.S| ≤ σ'`, `|e.R| ≥ τ > 0`, `σ ρ < 1`
and `uncLoss < 1`, then the correction of `w` has a nonzero denominator and
`|ê.correct w - Γ| ≤ uncNum / (1 - uncLoss)`. -/
theorem norm_correct_sub_le {e ê : OnePortError 𝕜} {Γ w : 𝕜} {δD δS δR η σ σ' τ ρ : ℝ}
    (hD : ‖ê.D - e.D‖ ≤ δD) (hS : ‖ê.S - e.S‖ ≤ δS) (hR : ‖ê.R - e.R‖ ≤ δR)
    (hw : ‖w - e.measure Γ‖ ≤ η) (hΓ : ‖Γ‖ ≤ ρ) (hσ : ‖e.S‖ ≤ σ) (hσ' : ‖ê.S‖ ≤ σ')
    (hτ : 0 < τ) (hτR : τ ≤ ‖e.R‖) (hσρ : σ * ρ < 1)
    (hloss : uncLoss δD δS δR η σ σ' τ ρ < 1) :
    ê.R + ê.S * (w - ê.D) ≠ 0 ∧
      ‖ê.correct w - Γ‖ ≤ uncNum δD δS δR η σ σ' τ ρ / (1 - uncLoss δD δS δR η σ σ' τ ρ) := by
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hΓ
  have hσ0 : 0 ≤ σ := (norm_nonneg _).trans hσ
  have hσ'0 : 0 ≤ σ' := (norm_nonneg _).trans hσ'
  have hδS : 0 ≤ δS := (norm_nonneg _).trans hS
  have hδR : 0 ≤ δR := (norm_nonneg _).trans hR
  have hR0 : e.R ≠ 0 := norm_pos_iff.1 (hτ.trans_le hτR)
  -- `|1 - e.S Γ|` is between `1 - σ ρ` and `1 + σ ρ`.
  have hSΓ : ‖e.S * Γ‖ ≤ σ * ρ := by
    rw [norm_mul]; exact mul_le_mul hσ hΓ (norm_nonneg _) hσ0
  have hPlo : 1 - σ * ρ ≤ ‖1 - e.S * Γ‖ := by
    have := norm_sub_norm_le (1 : 𝕜) (e.S * Γ)
    rw [norm_one] at this
    linarith
  have hP0 : 1 - e.S * Γ ≠ 0 := norm_pos_iff.1 (by linarith)
  have hPR : ‖(1 - e.S * Γ) / e.R‖ ≤ (1 + σ * ρ) / τ := by
    rw [norm_div]
    refine div_le_div₀ (by positivity) ?_ hτ hτR
    exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  set ε := e.D - ê.D + (w - e.measure Γ) with hε
  have hεb : ‖ε‖ ≤ δD + η := (norm_add_le _ _).trans (add_le_add (by rwa [norm_sub_rev]) hw)
  have hδη : 0 ≤ δD + η := (norm_nonneg _).trans hεb
  have hbΓ : ‖(ê.S - e.S) * Γ‖ ≤ δS * ρ := by
    rw [norm_mul]; exact mul_le_mul hS hΓ (norm_nonneg _) hδS
  -- The denominator.
  have hXlo : 1 - uncLoss δD δS δR η σ σ' τ ρ ≤
      ‖1 + (ê.R - e.R + ê.S * ε) * ((1 - e.S * Γ) / e.R) + (ê.S - e.S) * Γ‖ := by
    have hc : ‖(ê.R - e.R + ê.S * ε) * ((1 - e.S * Γ) / e.R)‖ ≤
        (δR + σ' * (δD + η)) * ((1 + σ * ρ) / τ) := by
      rw [norm_mul]
      refine mul_le_mul ((norm_add_le _ _).trans (add_le_add hR ?_)) hPR (norm_nonneg _)
        (by positivity)
      rw [norm_mul]; exact mul_le_mul hσ' hεb (norm_nonneg _) hσ'0
    have h1 := norm_sub_norm_le (1 : 𝕜)
      (-((ê.R - e.R + ê.S * ε) * ((1 - e.S * Γ) / e.R) + (ê.S - e.S) * Γ))
    rw [norm_one, norm_neg, sub_neg_eq_add, ← add_assoc] at h1
    have h2 := norm_add_le ((ê.R - e.R + ê.S * ε) * ((1 - e.S * Γ) / e.R)) ((ê.S - e.S) * Γ)
    rw [uncLoss]
    linarith
  have hX0 : 1 + (ê.R - e.R + ê.S * ε) * ((1 - e.S * Γ) / e.R) + (ê.S - e.S) * Γ ≠ 0 :=
    norm_pos_iff.1 (by linarith)
  obtain ⟨hden, hsub⟩ := correct_sub_eq (ê := ê) (w := w) hR0 hP0
  refine ⟨by rw [hden]; exact mul_ne_zero (div_ne_zero hR0 hP0) hX0, ?_⟩
  -- The numerator.
  have hY : ‖(ε * (1 - ê.S * Γ) - (ê.R - e.R) * Γ) * ((1 - e.S * Γ) / e.R) -
      (ê.S - e.S) * Γ ^ 2‖ ≤ uncNum δD δS δR η σ σ' τ ρ := by
    have ha : ‖ε * (1 - ê.S * Γ) - (ê.R - e.R) * Γ‖ ≤ (δD + η) * (1 + σ' * ρ) + δR * ρ := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        refine mul_le_mul hεb ((norm_sub_le _ _).trans ?_) (norm_nonneg _) hδη
        rw [norm_one, norm_mul]
        exact add_le_add le_rfl (mul_le_mul hσ' hΓ (norm_nonneg _) hσ'0)
      · rw [norm_mul]; exact mul_le_mul hR hΓ (norm_nonneg _) hδR
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]; exact mul_le_mul ha hPR (norm_nonneg _) (by positivity)
    · rw [norm_mul, norm_pow]
      exact mul_le_mul hS (pow_le_pow_left₀ (norm_nonneg _) hΓ 2) (by positivity) hδS
  rw [hsub hX0, norm_div]
  exact div_le_div₀ ((norm_nonneg _).trans hY) hY (by linarith) hXlo

/-- **Noise through a known box.** A reading `w` within `η` of the reading `e.measure Γ` of a load
`|Γ| ≤ ρ`, corrected with the true box (`|e.S| ≤ σ`, `|e.R| ≥ τ > 0`, `σ ρ < 1`), is within
`uncNum 0 0 0 η σ σ τ ρ / (1 - uncLoss 0 0 0 η σ σ τ ρ)` of `Γ`, when
`uncLoss 0 0 0 η σ σ τ ρ < 1`. -/
theorem norm_correct_sub_le_of_noise {e : OnePortError 𝕜} {Γ w : 𝕜} {η σ τ ρ : ℝ}
    (hw : ‖w - e.measure Γ‖ ≤ η) (hΓ : ‖Γ‖ ≤ ρ) (hσ : ‖e.S‖ ≤ σ) (hτ : 0 < τ)
    (hτR : τ ≤ ‖e.R‖) (hσρ : σ * ρ < 1) (hloss : uncLoss 0 0 0 η σ σ τ ρ < 1) :
    e.R + e.S * (w - e.D) ≠ 0 ∧
      ‖e.correct w - Γ‖ ≤ uncNum 0 0 0 η σ σ τ ρ / (1 - uncLoss 0 0 0 η σ σ τ ρ) :=
  norm_correct_sub_le (by simp) (by simp) (by simp) hw hΓ hσ hσ hτ hτR hσρ hloss

/-! ### Rational evaluation -/

/-- The one-port uncertainty bound `uncNum / (1 - uncLoss)` over `ℚ`. -/
@[expose] def uncBound (δD δS δR η σ σ' τ ρ : ℚ) : ℚ :=
  uncNum δD δS δR η σ σ' τ ρ / (1 - uncLoss δD δS δR η σ σ' τ ρ)

/-- The bound on the move of a corrected value under a reading perturbation `η`
(`norm_correct_sub_le_of_noise`). -/
@[expose] def noiseBound (η σ τ ρ : ℚ) : ℚ := uncBound 0 0 0 η σ σ τ ρ

/-- The side conditions of `norm_correct_sub_le` that are not norms: `0 < τ`, `σ ρ < 1` and
`uncLoss < 1`. -/
@[expose] def uncCheck (δD δS δR η σ σ' τ ρ : ℚ) : Bool :=
  decide (0 < τ) && decide (σ * ρ < 1) && decide (uncLoss δD δS δR η σ σ' τ ρ < 1)

private theorem cast_uncNum (δD δS δR η σ σ' τ ρ : ℚ) :
    ((uncNum δD δS δR η σ σ' τ ρ : ℚ) : ℝ) = uncNum (δD : ℝ) δS δR η σ σ' τ ρ := by
  simp only [uncNum]; push_cast; ring

private theorem cast_uncLoss (δD δS δR η σ σ' τ ρ : ℚ) :
    ((uncLoss δD δS δR η σ σ' τ ρ : ℚ) : ℝ) = uncLoss (δD : ℝ) δS δR η σ σ' τ ρ := by
  simp only [uncLoss]; push_cast; ring

/-- **The rational evaluator is sound.** If `uncCheck` accepts rational parameters, the
hypotheses of `norm_correct_sub_le` on norms give `|ê.correct w - Γ| ≤ uncBound`. -/
theorem norm_correct_sub_le_uncBound {δD δS δR η σ σ' τ ρ : ℚ}
    (h : uncCheck δD δS δR η σ σ' τ ρ = true) {e ê : OnePortError 𝕜} {Γ w : 𝕜}
    (hD : ‖ê.D - e.D‖ ≤ δD) (hS : ‖ê.S - e.S‖ ≤ δS) (hR : ‖ê.R - e.R‖ ≤ δR)
    (hw : ‖w - e.measure Γ‖ ≤ η) (hΓ : ‖Γ‖ ≤ ρ) (hσ : ‖e.S‖ ≤ σ) (hσ' : ‖ê.S‖ ≤ σ')
    (hτR : τ ≤ ‖e.R‖) :
    ê.R + ê.S * (w - ê.D) ≠ 0 ∧ ‖ê.correct w - Γ‖ ≤ uncBound δD δS δR η σ σ' τ ρ := by
  simp only [uncCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hτ, hσρ⟩, hl⟩ := h
  have hl' : uncLoss (δD : ℝ) δS δR η σ σ' τ ρ < 1 := by
    rw [← cast_uncLoss]; exact_mod_cast hl
  obtain ⟨h0, hb⟩ := norm_correct_sub_le hD hS hR hw hΓ hσ hσ' (by exact_mod_cast hτ) hτR
    (by exact_mod_cast hσρ) hl'
  refine ⟨h0, hb.trans_eq ?_⟩
  rw [uncBound, Rat.cast_div, Rat.cast_sub, Rat.cast_one, cast_uncNum, cast_uncLoss]

end Estimate

/-! ## OSL calibration with noisy readings -/

section Disk

local notation "ℚi" => QuadraticAlgebra ℚ (-1) 0

/-- `-1` is not a square in `ℚ`, so `ℚ(i)` is a field (local, as in `Enclosure`). -/
local instance : Fact (¬ IsSquare (-1 : ℚ)) :=
  ⟨by rintro ⟨r, hr⟩; nlinarith [mul_self_nonneg r]⟩

/-- The **measurement disk** of an OSL-corrected reading `w`: centered at the value corrected
with the OSL solve on the definitions `c` and the readings `m` of the standards, with radius
`oslRadius c (r + s) g + t`, for definition tolerances `r`, standard-reading noise radii `s`
and load-reading noise radius `t`. -/
@[expose] def measDisk (c m : Fin 3 → ℚi) (w : ℚi) (r s : Fin 3 → ℚ) (t : ℚ) : RatDisk :=
  ⟨(oslSolve c m).correct w, oslRadius c (r + s) ((oslSolve c m).correct w) + t⟩

/-- **The measurement disk is sound.** If `oslDiskCheck c m w (r + s)` accepts, then for every
error box `e` over `ℂ` with `e.R ≠ 0`, all true standards `xᵢ` within `rᵢ` of `cᵢ` and every
load `Γ`: if correcting the readings with the true box moves each `mᵢ` to within `sᵢ` of `xᵢ`
and `w` to within `t` of `Γ` (with nonzero denominators), the true load lies in
`measDisk c m w r s t`. -/
theorem measDisk_contains {c m : Fin 3 → ℚi} {w : ℚi} {r s : Fin 3 → ℚ} {t : ℚ}
    (h : oslDiskCheck c m w (r + s) = true) {e : OnePortError ℂ} {x : Fin 3 → ℂ} {Γ : ℂ}
    (hR : e.R ≠ 0) (hx : ∀ i, ‖x i - toComplex (c i)‖ ≤ r i)
    (hm : ∀ i, e.R + e.S * (toComplex (m i) - e.D) ≠ 0)
    (hs : ∀ i, ‖e.correct (toComplex (m i)) - x i‖ ≤ s i)
    (hw : e.R + e.S * (toComplex w - e.D) ≠ 0) (ht : ‖e.correct (toComplex w) - Γ‖ ≤ t) :
    (measDisk c m w r s t).Contains Γ := by
  have hd := oslDisk_contains h (e := e) (x := fun i => e.correct (toComplex (m i)))
    (z := e.correct (toComplex w))
    (fun i => by
      have := (norm_sub_le_norm_sub_add_norm_sub (e.correct (toComplex (m i)))
        (x i) (toComplex (c i))).trans (add_le_add (hs i) (hx i))
      simp only [Pi.add_apply, Rat.cast_add]
      linarith)
    (fun i => OnePortError.one_sub_S_mul_correct_ne_zero hR (hm i))
    (OnePortError.one_sub_S_mul_correct_ne_zero hR hw)
    (fun i => OnePortError.measure_correct hR (hm i)) (OnePortError.measure_correct hR hw)
  rw [RatDisk.contains_iff] at hd ⊢
  have h1 := norm_sub_le_norm_sub_add_norm_sub Γ (e.correct (toComplex w))
    (toComplex (oslDisk c m w (r + s)).center)
  have ht' : ‖Γ - e.correct (toComplex w)‖ ≤ t := by rw [norm_sub_rev]; exact ht
  have h2 : ((measDisk c m w r s t).radius : ℝ) = t + (oslDisk c m w (r + s)).radius := by
    simp only [measDisk, oslDisk]; push_cast; ring
  rw [show (measDisk c m w r s t).center = (oslDisk c m w (r + s)).center from rfl, h2]
  linarith

/-- **Certified OSL measurement with noisy readings.** Standards within `rᵢ` of the definitions
`cᵢ` and a load `Γ`, all with `|·| ≤ ρ`, are read through an error box `e` with `|e.S| ≤ σ` and
`|e.R| ≥ τ`, the standards' readings `mᵢ` within `ηs` and the load's reading `w` within `ηw` of
the exact readings. If the checks accept, the true load lies in the measurement disk with noise
radii `noiseBound ηs σ τ ρ` and `noiseBound ηw σ τ ρ`. -/
theorem measDisk_contains_of_noise {c m : Fin 3 → ℚi} {w : ℚi} {r : Fin 3 → ℚ}
    {ηs ηw σ τ ρ : ℚ}
    (h : oslDiskCheck c m w (r + fun _ => noiseBound ηs σ τ ρ) = true)
    (hs : uncCheck 0 0 0 ηs σ σ τ ρ = true) (hw : uncCheck 0 0 0 ηw σ σ τ ρ = true)
    {e : OnePortError ℂ} {x : Fin 3 → ℂ} {Γ : ℂ} (hσ : ‖e.S‖ ≤ σ) (hτ : τ ≤ ‖e.R‖)
    (hx : ∀ i, ‖x i - toComplex (c i)‖ ≤ r i) (hxρ : ∀ i, ‖x i‖ ≤ ρ) (hΓ : ‖Γ‖ ≤ ρ)
    (hm : ∀ i, ‖toComplex (m i) - e.measure (x i)‖ ≤ ηs)
    (hwΓ : ‖toComplex w - e.measure Γ‖ ≤ ηw) :
    (measDisk c m w r (fun _ => noiseBound ηs σ τ ρ) (noiseBound ηw σ τ ρ)).Contains Γ := by
  have hτ0 : (0 : ℝ) < τ := by
    simp only [uncCheck, Bool.and_eq_true, decide_eq_true_eq] at hs
    exact_mod_cast hs.1.1
  have hR : e.R ≠ 0 := norm_pos_iff.1 (hτ0.trans_le hτ)
  have nb (i : Fin 3) := norm_correct_sub_le_uncBound hs (ê := e) (by simp) (by simp) (by simp)
    (hm i) (hxρ i) hσ hσ hτ
  have nw := norm_correct_sub_le_uncBound hw (ê := e) (by simp) (by simp) (by simp) hwΓ hΓ hσ hσ hτ
  exact measDisk_contains h hR hx (fun i => (nb i).1) (fun i => (nb i).2) nw.1 nw.2

/-! ### Clients

Synthetic values, not taken from a measurement or from any instrument. -/

/-- Residual errors of one percent on each term, a reading perturbation of `0.001`, `|S| ≤ 0.1`,
`|R| ≥ 0.9` and a passive load: the corrected value is within `0.04`. -/
private example : uncCheck (1 / 100) (1 / 100) (1 / 100) (1 / 1000) (1 / 10) (1 / 10) (9 / 10) 1 =
      true ∧
    uncBound (1 / 100) (1 / 100) (1 / 100) (1 / 1000) (1 / 10) (1 / 10) (9 / 10) 1 ≤ 1 / 25 := by
  decide +kernel

/-- A made-up error box with `|S| ≤ 0.1` and `|R| ≥ 0.9`. -/
private def box : OnePortError ℚi := ⟨⟨0.031, -0.012⟩, ⟨0.08, 0.045⟩, ⟨0.92, -0.21⟩⟩

/-- Short `-1`, open `0.985 + 0.17 i`, load `0`. -/
private def defs : Fin 3 → ℚi := ![⟨-1, 0⟩, ⟨0.985, 0.17⟩, 0]

/-- A reading of the standards perturbed by `0.0007` in each, and of a device `0.3 - 0.45 i`
perturbed by `-0.0006 i`. -/
private def readings : Fin 3 → ℚi := fun i => box.measure (defs i) + ⟨0.0007, 0⟩

private def dutReading : ℚi := box.measure ⟨0.3, -0.45⟩ + ⟨0, -0.0006⟩

/-- With tolerances `0.005`, `0.01`, `0.02` on the standards and reading noise `0.001`, the checks
accept, the box satisfies the bounds, and the certified radius is at most `0.045`, of which the
load's reading noise contributes at most `0.0015`. -/
private example :
    oslDiskCheck defs readings dutReading
        (![0.005, 0.01, 0.02] + fun _ => noiseBound (1 / 1000) (1 / 10) (9 / 10) 1) = true ∧
      uncCheck 0 0 0 (1 / 1000) (1 / 10) (1 / 10) (9 / 10) 1 = true ∧
      QuadraticAlgebra.norm box.S ≤ (1 / 10) ^ 2 ∧ (9 / 10) ^ 2 ≤ QuadraticAlgebra.norm box.R ∧
      noiseBound (1 / 1000) (1 / 10) (9 / 10) 1 ≤ 3 / 2000 ∧
      (measDisk defs readings dutReading ![0.005, 0.01, 0.02]
          (fun _ => noiseBound (1 / 1000) (1 / 10) (9 / 10) 1)
          (noiseBound (1 / 1000) (1 / 10) (9 / 10) 1)).radius ≤ 9 / 200 := by
  decide +kernel

end Disk

end Cslib.Electrical.Reflectometer
