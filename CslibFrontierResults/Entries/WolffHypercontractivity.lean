/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Probability.Multilinear.ProductSpace.Wolff

/-! # Wolff sharp hypercontractivity for finite probability spaces -/

register_result "wolff-finite-space-hypercontractivity" where
  title := "Wolff (2, q) and (p, 2) hypercontractivity for finite probability spaces"
  topic := "probability"
  sources := [
    { paper := Wolff2007,
      theorem := "Theorem 3.1 and Corollary 3.1",
      locator := "Studia Math. 180(3) (2007), Section 3, printed pp. 223-225 (IMPAN PDF pp. 5-7)" },
    { paper := Mossel2010,
      theorem := "Theorem 3.17",
      locator := "arXiv:math/0703683v6, Section 3.4, printed p. 19" },
    { paper := ODonnell2014,
      theorem := "Theorem 10.18, Corollary 10.20, and Exercises 10.18-10.21",
      locator := "arXiv:2105.10386v1, §10.2, printed pp. 291-292; §10.6, printed pp. 317-319" }
  ]
  theorems := [
    Cslib.Probability.ProductSpace.finLpMean_noiseOp_one_le,
    Cslib.Probability.ProductSpace.finLpMean_two_noiseOp_one_le
  ]
  corollaries := [
    Cslib.Probability.ProductSpace.twoPoint_latala_oleszkiewicz,
    Cslib.Probability.ProductSpace.exists_nonneg_latala_minimizer,
    Cslib.Probability.ProductSpace.latala_minimizer_card_image_le_two
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source check \
    (not human review) passed (SOURCE PASS) at commit 5c7f69b8b0ab028a97370cebf9c2193122adf6e6 \
    on https://github.com/cslib-community/cslib-frontier/pull/26008."
  scope := "Single finite probability space (Ω, P : FiniteProbSpace Ω) with strictly positive \
    atom masses (excluding empty spaces and zero-mass atoms), finite exponents 1 < p ≤ 2 and \
    2 ≤ q (including the p = 2 / q = 2 endpoint and omitting the limiting q = ∞ endpoint), \
    signed noise parameter |η| ≤ wolffEta q α (respectively |η| ≤ wolffEta (p / (p - 1)) α), \
    any positive lower bound 0 < α ≤ P.minAtom (extending wolffEta q α := (√(q - 1))⁻¹ for \
    1 / 2 ≤ α, including one-point spaces at α = 1), and arbitrary real-valued f : Ω → ℝ \
    under the noise operator T_η f(ω) = (1 - η) E[f] + η f(ω). Scope distinctions against the \
    cited sources: (1) Wolff (2007) Corollary 3.1 states equality for the optimal semigroup \
    constants σ_{p,2}(μ) = σ_{p,2}(α) and σ_{2,q}(μ) = σ_{2,q}(α) (1 < q < 2 < p < ∞) plus \
    the universal-factor equivalence σ_{p,q}(μ) ~ σ_{p,q}(α) when q, p ≤ 2 or q, p ≥ 2, \
    whereas Lean proves the norm inequalities for all |η| ≤ wolffEta without proving \
    sharpness/optimality of the constant or the same-side equivalence; (2) Mossel (2010) \
    Theorem 3.17 takes α ≤ 1/2 to be the exact least nonzero atom mass and states \
    (2, q, η_q(α))-hypercontractivity for mean-zero random variables, whereas Lean accepts \
    any positive lower bound 0 < α ≤ P.minAtom and applies T_η to arbitrary f (subsuming \
    a + X via a = E[f], X = f - E[f]); (3) O'Donnell (2014) Theorem 10.18 asserts optimality \
    of the sharp constant and Corollary 10.20 states the simplified bound \
    0 ≤ ρ ≤ (√(q - 1))⁻¹ λ^{1/2 - 1/q} (Exercise 10.18(c)), whereas Lean proves the sharp \
    wolffEta single-coordinate inequalities without optimality, without the general-q \
    simplified lower bound (only q = 3 is lowered in wolff-hypercontractivity-q3), and \
    without multi-coordinate product-space tensorization."

register_result "wolff-hypercontractivity-q3" where
  title := "Exact q = 3 Wolff hypercontractivity constant and explicit lower bound"
  topic := "probability"
  sources := [
    { paper := Mossel2010,
      theorem := "Proposition 3.18",
      locator := "arXiv:math/0703683v6, Section 3.4, printed p. 19" }
  ]
  theorems := [
    Cslib.Probability.ProductSpace.wolffEta_three,
    Cslib.Probability.ProductSpace.wolffEta_three_lower_bound
  ]
  corollaries := [
    Cslib.Probability.ProductSpace.wolffEta_le_inv_sqrt
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source check \
    (not human review) passed (SOURCE PASS) at commit 5c7f69b8b0ab028a97370cebf9c2193122adf6e6 \
    on https://github.com/cslib-community/cslib-frontier/pull/26008."
  scope := "Covers the exact q = 3 algebraic formula \
    wolffEta 3 α = (((1 - α) / α) ^ (1 / 3) + ((1 - α) / α) ^ (-(1 / 3))) ^ (-(1 / 2)) \
    (wolffEta_three) and the explicit lower bound (1 / 2) * α ^ (1 / 6) ≤ wolffEta 3 α \
    (wolffEta_three_lower_bound) for 0 < α ≤ 1 / 2, together with the general upper bound \
    wolffEta q α ≤ (√(q - 1))⁻¹ (wolffEta_le_inv_sqrt, specializing at q = 3 to \
    wolffEta 3 α ≤ 2 ^ (-(1 / 2)) for all 0 < α). Compared with Mossel (2010) Proposition 3.18 \
    (which states the formula, the α → 0 asymptotic η_3(α) ~ α^{1/6}, and \
    (1 / 2) α^{1/6} ≤ η_3(α) ≤ 2^{-1/2} on α ∈ [0, 1/2]), Lean proves the exact formula and \
    the explicit lower and upper bounds on 0 < α ≤ 1 / 2, and omits the α = 0 endpoint and \
    the α → 0 asymptotic equivalence η_3(α) ~ α^{1/6} (cf. O'Donnell (2014) Corollary 10.20, \
    which uses the sharper (√2)⁻¹ α^{1/6} factor at q = 3)."
