/-
Copyright (c) 2026 Samuel Schlesinger, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Probability.Extractor.LeftoverHash
import CslibFrontier.Probability.EventCount
import Mathlib.Tactic.NormNum
import CslibFrontier.Probability.FiniteSampleInformation.Estimation

/-!
# Seeded extractor, expected event count, and finite-sample estimation tests

Consolidated tests for strong extractors and seedless failure, dependent
event-count bounds, and unbiased finite-sample polynomial estimation.
-/

set_option linter.privateModule false

/-! ## Seeded extractors: concrete instances, a satisfiable entropy hypothesis and seedless
failure. -/
namespace Section_Extractor
namespace CslibFrontierTests.Extractor

open Cslib Cslib.Probability Cslib.Probability.PMF

/-- Multiplying a 4-bit source by a random `1 × 4` Boolean matrix is a strong
`(3, 1 / 4)`-extractor: `1 + 2 log₂ 2 = 3`. -/
theorem linearHash_isStrongExtractor :
    IsStrongExtractor (fun (x : BitString 4) (rows : Fin 1 → BitString 4) =>
      BitString.LinearHash.hash rows x) 3 (1 / 4) := by
  have h := BitString.LinearHash.isStrongExtractor 4 1 (δ := 1 / 2) (by norm_num) (k := 3)
    (by norm_num [Real.logb_self_eq_one])
  norm_num at h ⊢
  exact h

-- The entropy hypothesis is satisfiable: the uniform 4-bit source has min-entropy 4.
example :
    dist ((PMF.uniformOfFintype (BitString 4)).bind fun x =>
        (PMF.uniformOfFintype (Fin 1 → BitString 4)).map fun rows =>
          (rows, BitString.LinearHash.hash rows x))
      (PMF.uniformOfFintype ((Fin 1 → BitString 4) × BitString 1)) ≤ 1 / 4 := by
  refine linearHash_isStrongExtractor _ ?_
  rw [minEntropy_uniformOfFintype, BitString.logb_card]
  norm_num

-- Strong extractors are extractors.
example :
    IsExtractor (fun (x : BitString 4) (rows : Fin 1 → BitString 4) =>
      BitString.LinearHash.hash rows x) 3 (1 / 4) :=
  linearHash_isStrongExtractor.isExtractor

-- Without a seed, reading the first bit of a 3-bit source fails for 2-sources.
example : ¬ IsExtractor (fun (x : BitString 3) (_ : Unit) => x 0) 2 (1 / 4) := by
  have h := not_isExtractor_bool_of_subsingleton (Input := BitString 3) (Seed := Unit)
    (fun x _ => x 0) (ε := 1 / 4) (by norm_num)
  rw [BitString.logb_card] at h
  norm_num at h
  exact h

end CslibFrontierTests.Extractor
end Section_Extractor

/-! ## Expected event counts -/
namespace Section_EventCount
namespace CslibFrontierTests.EventCount

open Cslib.Probability MeasureTheory
open scoped ENNReal

-- The PMF interface does not introduce a finite or measurable sample-space requirement.
example (μ : PMF ℕ) :
    ∑' ω, μ ω * ((([] : List ℕ).countP fun x => decide (ω = x) : ℕ) : ℝ≥0∞) ≤ 0 := by
  have h := PMF.tsum_mul_countP_le μ (fun ω x => ω = x) 0 [] (by simp)
  simpa only [List.length_nil, Nat.cast_zero, zero_mul] using h

-- Both list entries describe the same event, so they are completely dependent.
example :
    ∑' ω : Bool, PMF.uniformOfFintype Bool ω *
      ((([false, false] : List Bool).countP fun x => decide (ω = x) : ℕ) : ℝ≥0∞) ≤ 1 := by
  have h := PMF.tsum_mul_countP_le (PMF.uniformOfFintype Bool)
    (fun ω x : Bool => ω = x) (1 / 2) [false, false] (by
      intro x _
      change (PMF.uniformOfFintype Bool).toOuterMeasure {x} ≤ 1 / 2
      rw [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply,
        Fintype.card_bool, Nat.cast_ofNat, one_div])
  refine h.trans ?_
  change (2 : ℝ≥0∞) * (1 / 2) ≤ 1
  rw [one_div, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]

-- The upper bound above is attained; treating the list as a set would incorrectly halve it.
example :
    ∑' ω : Bool, PMF.uniformOfFintype Bool ω *
      ((([false, false] : List Bool).countP fun x => decide (ω = x) : ℕ) : ℝ≥0∞) = 1 := by
  rw [tsum_fintype, Fintype.sum_bool]
  norm_num [PMF.uniformOfFintype_apply]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

-- The general measure statement requires neither probability normalization nor independence.
example :
    Measurable (fun ω : Bool =>
      ((([true, true] : List Bool).countP fun x => decide (ω = x) : ℕ) : ℝ≥0∞)) ∧
      (∫⁻ ω : Bool,
        ((([true, true] : List Bool).countP fun x => decide (ω = x) : ℕ) : ℝ≥0∞)
          ∂(Measure.dirac true + Measure.dirac true)) ≤ 4 := by
  have h := measurable_and_lintegral_countP_le (Measure.dirac true + Measure.dirac true)
    (fun ω x : Bool => ω = x) 2 [true, true]
    (fun _ _ => MeasurableSet.of_discrete) (by
      intro x hx
      have hx' : x = true := by simpa using hx
      subst x
      simp
      norm_num)
  refine ⟨h.1, h.2.trans ?_⟩
  change (2 : ℝ≥0∞) * 2 ≤ 4
  norm_num

end CslibFrontierTests.EventCount
end Section_EventCount

/-! ## Checked examples for finite-sample unbiased estimation -/
namespace Section_FiniteSampleEstimation
noncomputable section

open Cslib.Probability.FiniteSampleInformation

/-- A statistic estimating a single outcome's squared mass. -/
def collisionAt (v : Fin 2 → Bool) : ℝ := if v 0 = false ∧ v 1 = false then 1 else 0

example (p : Bool → ℝ) : Estimation.expectation p 2 collisionAt = p false ^ 2 := by
  simp [Estimation.expectation, collisionAt, pow_two]

-- A zero-sample statistic is constant, with no probability positivity assumption.
example (p : Bool → ℝ) : Estimation.expectation p 0 (fun _ => (-3 : ℝ)) = -3 := rfl

-- The converse actually supplies a statistic with the prescribed number of tasks.
example : ∃ g : (Fin 3 → Bool) → ℝ,
    ∀ p : Convexity.StdSimplex ℝ Bool,
      Estimation.expectation p.weights 3 g = p.weights false ^ 2 - 2 * p.weights true := by
  let P : MvPolynomial Bool ℝ := MvPolynomial.X false ^ 2 -
    MvPolynomial.C 2 * MvPolynomial.X true
  obtain ⟨g, hg⟩ := Estimation.polynomial_unbiased P 3 (by
    apply (MvPolynomial.totalDegree_sub _ _).trans
    apply max_le
    · exact (MvPolynomial.totalDegree_pow _ _).trans (by norm_num)
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by norm_num))
  refine ⟨g, fun p => ?_⟩
  simpa [P] using hg p
end
end Section_FiniteSampleEstimation
