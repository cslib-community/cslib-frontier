/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.ZeroConcentrated
import CslibFrontier.Privacy.DifferentialPrivacy.ApproxZeroConcentrated

/-!
# Collected results: zCDP group privacy and approximate zero-concentrated differential privacy
-/

register_result "bun-steinke-zcdp-group-privacy" where
  title := "Quadratic group privacy for zero-concentrated differential privacy"
  topic := "differential privacy"
  sources := [
    { paper := BunSteinke2016,
      theorem := "Proposition 1.9, Definition 5.1, Lemma 5.2 (eq. (5)), and Proposition 5.3 \
        (at ξ = 0)",
      locator := "arXiv:1605.02065v1, §§1.2.4, 5, pp. 7, 18–19" }
  ]
  theorems := [
    Cslib.Privacy.ZeroConcentratedDP.dist_le,
    Cslib.Privacy.ZeroConcentratedDP.hammingDist_le
  ]
  corollaries := [
    Cslib.Probability.PMF.renyiDiv_le_mul_renyiDiv_add
  ]
  review := .recorded
  scope := "1-parameter ρ-zCDP (ξ = 0 specialization of Proposition 5.3, matching Proposition 1.9) \
    for discrete mechanisms M : D → PMF R over finite orders 1 < α (no α → 1 KL limit or α = ∞ \
    max-divergence endpoint). dist_le covers any ℕ-valued distance with zero-distance equality and \
    one-step Adj interpolation (no symmetry hypothesis on Adj), and hammingDist_le specializes it \
    to HammingAdjacent on finite-index datasets. The underlying Rényi triangle-like inequality \
    (Lemma 5.2, eq. (5)) holds for all 1 < α, 1 < k and arbitrary PMFs without [Fintype]; the \
    two-parameter (ξ, ρ)-zCDP harmonic-number term ξ * k * ∑_{i=1}^k 1/i of Proposition 5.3 is \
    not formalized because ZeroConcentratedDP models 1-parameter ρ-zCDP."

register_result "bun-steinke-approx-zcdp" where
  title := "Approximate zero-concentrated differential privacy: conditioning equivalence, closure, \
    DP conversions, and heterogeneous adaptive composition"
  topic := "differential privacy"
  sources := [
    { paper := BunSteinke2016,
      theorem := "Definition 1.12, Proposition 1.13, Lemma 3.5, Lemma 3.6 (at ξ = 0, second \
        branch), Definition 8.1 (at ξ = 0), Lemma 8.2 (at ξ = 0), Corollary 8.7, Lemma 8.8 (at \
        ξ = 0, third branch of four), and Corollary 8.9 (third branch of four)",
      locator := "arXiv:1605.02065v1, §§1.2.6, 3.2, 8–8.3, pp. 9, 15–16, 30–33" },
    { paper := CanonneKamathSteinke2020,
      theorem := "Section 2.3, Corollary 13 (eq. (15))",
      locator := "arXiv:2004.00010v5 / arXiv:2004.00010v6, §2.3, p. 14" }
  ]
  theorems := [
    Cslib.Privacy.ApproxZeroConcentratedDP.iff_exists_joint_filter,
    Cslib.Privacy.ApproxZeroConcentratedDP.iff_zeroConcentratedDP_of_zero,
    Cslib.Privacy.ApproxZeroConcentratedDP.bind,
    Cslib.Privacy.ApproxZeroConcentratedDP.map,
    Cslib.Privacy.ApproxZeroConcentratedDP.bind_pair,
    Cslib.Privacy.ApproxZeroConcentratedDP.prod,
    Cslib.Privacy.ApproxZeroConcentratedDP.adaptiveComposition,
    Cslib.Privacy.DifferentiallyPrivate.approxZeroConcentratedDP,
    Cslib.Privacy.ApproxZeroConcentratedDP.differentiallyPrivate_sharp,
    Cslib.Privacy.ApproxZeroConcentratedDP.differentiallyPrivate_exp_sq_div,
    Cslib.Privacy.ApproxZeroConcentratedDP.differentiallyPrivate,
    Cslib.Privacy.DifferentiallyPrivate.approxZeroConcentratedDP_adaptiveComposition,
    Cslib.Privacy.DifferentiallyPrivate.adaptiveComposition_approxZCDP_sharp,
    Cslib.Privacy.DifferentiallyPrivate.adaptiveComposition_approxZCDP_exp_sq_div,
    Cslib.Privacy.DifferentiallyPrivate.adaptiveComposition_approxZCDP
  ]
  corollaries := [
    Cslib.Privacy.zcdpDelta_le_exp_sq_div,
    Cslib.Privacy.zcdpDelta_add_two_sqrt_le
  ]
  review := .recorded
  scope := "2-parameter δ-approximate ρ-zCDP (ξ = 0 specialization of Definition 8.1, matching \
    Definition 1.12, with 0 ≤ ρ and δ : ℝ≥0∞) for discrete mechanisms M : D → PMF R over \
    arbitrary (D, Adj) and finite orders 1 < α. Formulated via sub-probability dominance \
    (1 - δ) * p₀ ≤ M x and (1 - δ) * q₀ ≤ M y (vacuous at 1 ≤ δ for 0 ≤ ρ), proved equivalent for \
    δ < 1 to conditioning an extended joint law on R × Bool on an event of mass at least 1 - δ \
    (iff_exists_joint_filter). iff_zeroConcentratedDP_of_zero, \
    DifferentiallyPrivate.approxZeroConcentratedDP, and the heterogeneous composition theorems \
    adaptiveComposition_approxZCDP* require symmetric Adj. Adaptive composition tracks the exact \
    multiplicative survival failure 1 - ∏ (1 - δ i) (matching δ₁ + δ₂ - δ₁ δ₂ on δ₁, δ₂ ≤ 1). \
    Approximate-DP to approximate-zCDP (DifferentiallyPrivate.approxZeroConcentratedDP) holds for \
    symmetric Adj and arbitrary ε : ℝ via equal-mass hockey-stick sub-probability decomposition \
    rather than Lemma 8.6. Conversions back to approximate DP cover the CKS20 Corollary 13 infimum \
    zcdpDelta (arbitrary ε : ℝ), the explicit ρ + 2 √(ρ log (1 / δ')) form (all 0 < δ' in both \
    differentiallyPrivate and adaptiveComposition_approxZCDP), and the 1 / (1 + (ε - ρ) / (2 ρ)) \
    third branch (of four) of Lemma 8.8 / Corollary 8.9 (second branch of Lemma 3.6, for \
    0 < ρ ≤ ε); the 3-parameter ξ ≠ 0 variant (Lemma 8.3, Corollary 8.7's intermediate (ε, 0)-zCDP \
    step, and the ρ = 0 (ξ, δ)-DP half of Lemma 8.8) and the √(π ρ) and Mills-ratio branches of \
    Lemmas 3.6 / 8.8 / Corollary 8.9 (via Lemma B.2) are not formalized."
