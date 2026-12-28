/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.DiscreteGaussianExactDP

/-!
# Collected results: exact discrete Gaussian `(ε, δ)`-DP and computable `sampleZ` approx-zCDP bridge
-/

register_result "cks20-discrete-gaussian-exact-dp" where
  title := "Exact (ε, δ)-differential privacy characterization of the 1-D discrete Gaussian \
    mechanism"
  topic := "differential privacy"
  sources := [
    { paper := CanonneKamathSteinke2020,
      theorem := "Section 2.2, Theorem 7 (eq. (4))",
      locator := "arXiv:2004.00010v5 / arXiv:2004.00010v6, §2.2, pp. 8, 11" }
  ]
  theorems := [
    Cslib.Privacy.discreteGaussianDelta_eq_hockeyStick,
    Cslib.Privacy.differentiallyPrivate_addNoise_discreteGaussian_exact,
    Cslib.Privacy.differentiallyPrivate_addNoise_discreteGaussian_exact_iff
  ]
  corollaries := [
    Cslib.Privacy.hockeyStick_discreteGaussian_eq,
    Cslib.Privacy.discreteGaussianDelta_mono_sensitivity,
    Cslib.Privacy.discreteGaussianDelta_pos,
    Cslib.Privacy.discreteGaussianDelta_lt_one,
    Cslib.Privacy.discreteGaussianDelta_le_zcdpDelta,
    Cslib.Privacy.differentiallyPrivateWithValidBudget_addNoise_discreteGaussian_exact
  ]
  review := .agentReviewed
  reviewNote := "6-point primary-source check (SOURCE PASS; separate-context agent check, not \
    human review) by tholop-source-cks20-thm7-exact-dp at commit \
    2d02faeb4e6e6e1764dc7f317d8b9066c51a3484 (meaning hash cea5cdb227aefdfe; full 6-point report \
    in https://github.com/cslib-community/cslib-frontier/pull/24062): verified \
    CanonneKamathSteinke2020 §2.2 Theorem 7 eq. (4) (pp. 8, 11) \
    against arXiv:2004.00010v5 \
    (SHA-256 c399f9145688dae4333da79f689a215644fada865346a97dbb998d68ec575e0b) and \
    arXiv:2004.00010v6 \
    (SHA-256 cee36ece07e84631b48ea60d3341c11c0efd7b9e27e663ee50bf704fde39e127), including the \
    real-Δ non-monotonicity erratum resolved by positive integer Δ : ℕ."
  scope := "Ideal 1-D discrete Gaussian law discreteGaussian σ hσ 0 (PMF ℤ) over arbitrary \
    (D, Adj) generalizing X^n / single-entry adjacency. Formalizes CKS20 Theorem 7 eq. (4) for \
    positive integer sensitivity Δ : ℕ (0 < Δ) and arbitrary ε : ℝ (dropping the paper's 0 < ε \
    restriction, with valid-budget specialization for 0 ≤ ε via discreteGaussianDelta_lt_one). \
    Restricting Δ to positive integers resolves a real-Δ erratum in CKS20 Theorem 7: for \
    non-integer Δ > 0 (witnessed at σ = 1, ε = 8 / 5, Δ = 6 / 5), eq. (4) drops strictly below \
    its value at ⌊Δ⌋ = 1 and fails (ε, δ)-DP for a sensitivity-1 query. Exact tightness \
    (smallest possible δ) is formalized as an iff under sensitivity attainment \
    (∃ x y, Adj x y ∧ |q x - q y| = Δ). Analytic upper bounds (CKS20 Lemmas 10–11) are not \
    formalized here."

register_result "computable-samplez-approx-zcdp-bridge" where
  title := "Midpoint-symmetric discrete Gaussian Rényi contraction and approximate-zCDP TV-slack \
    bridge for computableDiscreteGaussian"
  topic := "differential privacy"
  original := true
  sources := []
  theorems := [
    Cslib.Privacy.renyiDiv_filter_discreteGaussian_le,
    Cslib.Privacy.approxZeroConcentratedDP_of_closeTo_discreteGaussian,
    Cslib.Privacy.approxZeroConcentratedDP_computableDiscreteGaussian,
    Cslib.Privacy.approxZeroConcentratedDP_adaptiveComposition_computableDiscreteGaussian,
    Cslib.Privacy.differentiallyPrivate_exact_computableDiscreteGaussian
  ]
  corollaries := [
    Cslib.Privacy.renyiMoment_filter_discreteGaussian_le
  ]
  review := .agentReviewed
  reviewNote := "6-point statement and soundness check (SOURCE PASS; separate-context agent check, \
    not human review) by tholop-source-cks20-thm7-exact-dp at commit \
    2d02faeb4e6e6e1764dc7f317d8b9066c51a3484 (meaning hash 3c0fcc92adde0ed4; full 6-point report \
    in https://github.com/cslib-community/cslib-frontier/pull/24062): confirmed original := true, \
    sources := [] appropriateness, \
    non-vacuity (adaptive 2-round witness with δ < 1 / 2), and standard-axiom purity across all \
    6 registered theorems."
  scope := "Library-original synthesis (original := true, sources := []) proving that \
    midpoint-symmetric conditioning of 1-D discrete Gaussians contracts every finite-order Rényi \
    divergence D_α (1 < α), transferring arbitrary CloseTo approximations of discreteGaussian \
    into ApproxZeroConcentratedDP with the exact ideal zCDP parameter ρ = Δ² / (2 σ²) and \
    explicit cutoff-radius R ≥ Δ / 2 failure slack, and specializing to computableDiscreteGaussian \
    (1 ≤ sSq, 8 * (2 * tail + 6) ≤ 2 ^ prec) to yield (π Δ² / sSq, sampleZApproxZCDPDelta)-approx \
    zCDP, k-round adaptive sequential composition via ApproxZeroConcentratedDP.adaptiveComposition \
    (additive ρ_i and multiplicative survival failure 1 - ∏ (1 - δ_i)), and a sharper single-shot \
    (ε, discreteGaussianDelta + (1 + exp ε) · sampleZTVSlack)-DP guarantee via CKS20 Theorem 7."
