/-
Copyright (c) 2026 Matteo Cipollina, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.NumberTheory.ZetaFiniteOrder

/-! # Collected results: Right-half-plane bounds and finite order for Riemann zeta -/

register_result "zeta-finite-order" where
  title := "Right-half-plane Euler–Maclaurin bound and finite order for Riemann zeta"
  topic := "number theory"
  sources := [
    { paper := Hadamard1893,
      theorem := "Part III, §§54–58 (citing Part II, §53)",
      locator := "J. Math. Pures Appl. (4e série) 9 (1893), pp. 210–215 \
        (PDF pp. 41–46; Part II §53 on p. 209 / PDF p. 40)" }
  ]
  theorems := [
    Cslib.ForMathlib.NumberTheory.norm_riemannZeta_le_of_re_pos,
    Cslib.ForMathlib.NumberTheory.completedRiemannZeta₀_order_one,
    Cslib.ForMathlib.NumberTheory.completedRiemannZeta_ne_zero_of_one_lt_re,
    Cslib.ForMathlib.NumberTheory.zeta_minus_pole_entire_growth
  ]
  review := .recorded
  reviewNote := "Locators and Hadamard (1893) Part II §53 (p. 209 / PDF p. 40) and Part III \
    §§54–58 (pp. 210–215 / PDF pp. 41–46) inspected locally against the NUMDAM scan (46-page \
    PDF, SHA-256 572bc10ad6861735733f3ab13c50e9321d584660088d49d0017b0a1d42c64312); awaits \
    outside-authoring-fleet six-point source comparison against Hadamard §§53–58 (PR #18152 \
    review 6414237977)."
  scope := "Hadamard (1893, Part III §54 eqs. (45)–(46), p. 210 / PDF p. 41) defines \
    ξ(x) = 1 / 2 - (x ^ 2 + 1 / 4) * ∫_1^∞ Ψ(t) t ^ (-3 / 4) cos ((x / 2) log t) dt with \
    Ψ(t) = ∑_{n ≥ 1} exp (-n ^ 2 π t). Under s = 1 / 2 + i x (so x ^ 2 + 1 / 4 = s (1 - s)), \
    Hadamard's ξ(x) equals (1 + s * (s - 1) * completedRiemannZeta₀ s) / 2 everywhere on ℂ, \
    where completedRiemannZeta₀ s = completedRiemannZeta s + 1 / s + 1 / (1 - s) is Mathlib's \
    additive pole-removal of completedRiemannZeta s = π ^ (-s / 2) * Γ(s / 2) * riemannZeta s \
    (so ξ(x) = (1 / 2) * s * (s - 1) * completedRiemannZeta s for s ≠ 0, 1). Relative to \
    Mathlib's multiplicative pole-removal DirichletCharacter.LFunctionTrivChar₁ 1 (the entire \
    extension of (s - 1) * riemannZeta s, taking value 1 at s = 1), ξ(x) equals \
    π ^ (-s / 2) * Complex.Gamma (s / 2 + 1) * DirichletCharacter.LFunctionTrivChar₁ 1 s away \
    from negative even integers -2 * (n + 1). In Hadamard §§54–58 (citing §53), Taylor \
    coefficient estimates (§§55–57, eqs. (47)–(52)) show ξ(x) as a function of x ^ 2 has genus \
    zero (order ≤ 1 / 2 in x ^ 2, hence order ≤ 1 in s) and factors without an exponential \
    factor (§58). Here completedRiemannZeta₀_order_one and zeta_minus_pole_entire_growth prove \
    only the global order ≤ 1 bound ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ (1 + ε)) for every \
    ε > 0 directly via functional equations, first-order Euler–Maclaurin continuation, and \
    right-half-plane Stirling bounds (without constructing the genus-0 product factorization). \
    Distinctly derived in this module (not in Hadamard §§53–58): norm_riemannZeta_le_of_re_pos \
    proves ‖riemannZeta s‖ ≤ 1 + ‖s - 1‖⁻¹ + ‖s‖ / s.re for 0 < s.re and s ≠ 1 from the \
    N = 1 Euler–Maclaurin continuation, and completedRiemannZeta_ne_zero_of_one_lt_re deduces \
    completedRiemannZeta s ≠ 0 on 1 < s.re from riemannZeta_ne_zero_of_one_lt_re and \
    Complex.Gammaℝ_ne_zero_of_re_pos."
