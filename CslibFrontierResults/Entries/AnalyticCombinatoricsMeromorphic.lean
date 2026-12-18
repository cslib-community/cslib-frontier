/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.Analytic.Pringsheim
import CslibFrontier.Foundations.Combinatorics.Analytic.MeromorphicTransfer
import CslibFrontier.Foundations.Combinatorics.Analytic.MeromorphicApplications

/-!
# Collected results: Pringsheim's theorem and meromorphic coefficient transfer

Checked registry entries for the Chapter IV–V complex-analytic foundations and transfer theorems
from Flajolet & Sedgewick, *Analytic Combinatorics* (Cambridge University Press, 2009).
-/

register_result "pringsheim" where
  title := "Pringsheim's theorem for nonnegative power series"
  topic := "combinatorics"
  sources := [
    { paper := FlajoletSedgewick2009,
      theorem := "Theorem IV.6 (Pringsheim's Theorem)",
      locator := "Section IV.3, printed p. 240 (proof in Note IV.13, pp. 240–241)" }
  ]
  theorems := [
    Cslib.Combinatorics.Analytic.pringsheim_no_analytic_continuation,
    Cslib.Combinatorics.Analytic.pringsheim_not_analyticAt
  ]
  corollaries := [
    Cslib.Combinatorics.Analytic.le_norm_changeOrigin_ofScalars
  ]
  review := .recorded
  reviewNote := "Locators verified against the CUP 2009 printed text (AC.pdf, Section IV.3, \
    pp. 240–241); independent source review pending."
  scope := "For a nonnegative real sequence `a : ℕ → ℝ` (`∀ n, 0 ≤ a n`) whose complex scalar \
    power series `p = FormalMultilinearSeries.ofScalars ℂ (fun n => (a n : ℂ))` represents `f` on \
    `Metric.ball 0 R` with finite positive radius of convergence `p.radius = ENNReal.ofReal R` \
    (`0 < R` implied by `HasFPowerSeriesOnBall.r_pos`), `pringsheim_no_analytic_continuation` \
    proves that `f` admits no analytic continuation to any open disk `Metric.ball (R : ℂ) δ` \
    (`δ > 0`), and `pringsheim_not_analyticAt` specializes this to `¬ AnalyticAt ℂ f (R : ℂ)`. \
    The corollary `le_norm_changeOrigin_ofScalars` is a derived coefficient lower bound on the \
    recentered power series `p.changeOrigin x₀` for `0 ≤ x₀ < p.radius` used in the proof (and \
    reused to prove `deriv G ρ ≠ 0` in the supercritical sequence schema)."

register_result "exponential-growth-formula" where
  title := "Exponential growth formula for power series coefficients"
  topic := "combinatorics"
  sources := [
    { paper := FlajoletSedgewick2009,
      theorem := "Theorem IV.7 (Exponential Growth Formula), radius-of-convergence form Eq. (17)",
      locator := "Section IV.3, printed p. 244 (Cauchy/saddle-point bound: Proposition IV.1 \
        Eq. (18), p. 246)" }
  ]
  theorems := [
    Cslib.Combinatorics.Analytic.limsup_norm_coeff_rpow_eq_inv_radius
  ]
  corollaries := [
    Cslib.Combinatorics.Analytic.norm_coeff_le_div_pow,
    Cslib.Combinatorics.Analytic.isBigO_coeff_inv_pow
  ]
  review := .recorded
  reviewNote := "Locators verified against the CUP 2009 printed text (AC.pdf, Section IV.3, \
    pp. 244 and 246); independent source review pending."
  scope := "Over any `NontriviallyNormedField 𝕜` and `NormedSpace 𝕜 E`, \
    `limsup_norm_coeff_rpow_eq_inv_radius` proves the real-valued Cauchy–Hadamard identity \
    `limsup (fun n => ‖p.coeff n‖ ^ (1 / (n : ℝ))) atTop = R⁻¹` when `0 < R` and \
    `p.radius = ENNReal.ofReal R`. This formalizes the radius-of-convergence form Eq. (17) and \
    Note IV.14 on p. 244 rather than defining `R` as the supremum radius of analytic continuation \
    in the first display of Theorem IV.7. The listed corollaries are separate complex-analytic \
    derived coefficient estimates: `norm_coeff_le_div_pow` proves the fixed-circle inequality \
    `‖p.coeff n‖ ≤ M / r ^ n` from `DiffContOnCl ℂ f (Metric.ball 0 r)` and a uniform bound `M` \
    on `Metric.sphere 0 r` (first bound of Proposition IV.1 Eq. (18), p. 246, omitting the \
    infimum over `r` and the nonnegative specialization Eq. (19)), and `isBigO_coeff_inv_pow` \
    deduces `p.coeff n = O(r⁻¹ ^ n)` by compactness of `Metric.sphere 0 r`."

register_result "meromorphic-coefficient-expansion" where
  title := "Coefficient expansion of meromorphic functions via subtracted singularities"
  topic := "combinatorics"
  sources := [
    { paper := FlajoletSedgewick2009,
      theorem := "Theorem IV.10 (Expansion of meromorphic functions), Proof (i) Subtracted \
        singularities",
      locator := "Section IV.5.2, Eq. (29)–(31), printed pp. 258–259 (derangements application: \
        Example IV.9 Eq. (33), p. 261)" }
  ]
  theorems := [
    Cslib.Combinatorics.Analytic.meromorphic_poles_isBigO
  ]
  corollaries := [
    Cslib.Combinatorics.Analytic.hasFPowerSeriesOnBall_one_div_one_sub_div_pow,
    Cslib.Combinatorics.Analytic.meromorphic_simple_pole_isBigO,
    Cslib.Combinatorics.Analytic.meromorphic_simple_pole_isEquivalent,
    Cslib.Combinatorics.Analytic.meromorphic_div_simple_pole_isBigO,
    Cslib.Combinatorics.Analytic.meromorphic_div_simple_pole_isEquivalent,
    Cslib.Combinatorics.Analytic.hasFPowerSeriesOnBall_derangements,
    Cslib.Combinatorics.Analytic.derangement_egf_asymptotics
  ]
  review := .recorded
  reviewNote := "Locators verified against the CUP 2009 printed text (AC.pdf, Section IV.5.2, \
    pp. 258–259 and 261); independent source review pending."
  scope := "`meromorphic_poles_isBigO` proves the subtracted-singularities core of Theorem IV.10: \
    given a finite family of polar principal parts `∑ i ∈ s, ∑ j ∈ range (m i), c i j / (1 - z / \
    ρ i) ^ (j + 1)` with `ρ i ≠ 0` whose difference from `f` extends to `DiffContOnCl ℂ g \
    (Metric.ball 0 r)` (`0 < r`), `p.coeff n - ∑ i ∈ s, (∑ j ∈ range (m i), c i j * \
    (n + j).choose j) * (ρ i)⁻¹ ^ n = O(r⁻¹ ^ n)`. Unlike the abstract statement of Theorem IV.10 \
    for an arbitrary meromorphic function on `|z| ≤ R`, this theorem takes the principal-part \
    decomposition as hypothesis (corresponding to Proof (i), Eq. (30)–(31), pp. 258–259) and \
    expresses the degree-(m i - 1) polynomials explicitly in the binomial basis \
    `(n + j).choose j`. Derived coefficient estimates in `MeromorphicTransfer` cover the \
    negative-binomial building block (`hasFPowerSeriesOnBall_one_div_one_sub_div_pow`), a single \
    simple pole (`meromorphic_simple_pole_isBigO`, `meromorphic_simple_pole_isEquivalent`), and \
    holomorphic quotients `A / B` at a simple zero `ρ` of `B` via `dslope` \
    (`meromorphic_div_simple_pole_isBigO` for all `0 < r < R'` with `‖ρ‖ < R'`, and \
    `meromorphic_div_simple_pole_isEquivalent` for `‖ρ‖ < r < R'`). In `MeromorphicApplications`, \
    `hasFPowerSeriesOnBall_derangements` and `derangement_egf_asymptotics` apply the quotient \
    transfer to prove `numDerangements n / n! - Real.exp (-1) = O(r⁻¹ ^ n)` for every `0 < r` \
    (the `k = 1` case of Example IV.9 Eq. (33), p. 261)."

register_result "supercritical-sequence-asymptotics" where
  title := "Univariate coefficient asymptotics of the supercritical sequence schema"
  topic := "combinatorics"
  sources := [
    { paper := FlajoletSedgewick2009,
      theorem := "Theorem V.1 (Asymptotics of supercritical sequence), univariate coefficient part",
      locator := "Section V.2.2, Definition V.1 & Theorem V.1, printed pp. 294–295 (contrast \
        Daffodil Lemma: Section IV.6, Definition IV.5 & Lemma IV.1, pp. 266–267; surjections \
        application: Example IV.7 Eq. (32), pp. 259–260 & Example V.1, p. 296)" }
  ]
  theorems := [
    Cslib.Combinatorics.Analytic.supercritical_seq_isBigO,
    Cslib.Combinatorics.Analytic.supercritical_seq_isEquivalent
  ]
  corollaries := [
    Cslib.Combinatorics.Analytic.ne_one_on_closedBall_of_aperiodic,
    Cslib.Combinatorics.Analytic.supercritical_seq_isBigO_of_ne_one,
    Cslib.Combinatorics.Analytic.hasSum_pow_div_two_pow_eq_orderedBell,
    Cslib.Combinatorics.Analytic.hasFPowerSeriesOnBall_orderedBell,
    Cslib.Combinatorics.Analytic.orderedBell_div_factorial_isBigO,
    Cslib.Combinatorics.Analytic.orderedBell_div_factorial_isEquivalent
  ]
  review := .recorded
  reviewNote := "Locators verified against the CUP 2009 printed text (AC.pdf, Section IV.6, \
    pp. 266–267; Section V.2.2, pp. 294–295; Examples IV.7 & V.1, pp. 259–260, 296); independent \
    source review pending."
  scope := "`supercritical_seq_isBigO` and `supercritical_seq_isEquivalent` formalize the \
    univariate coefficient expansion of Theorem V.1 (p. 294): for a power series `G` with \
    nonnegative real coefficients `g n ≥ 0` on `Metric.ball 0 R'`, a positive root `0 < ρ < R'` \
    with `G (ρ : ℂ) = 1`, and strong aperiodicity `∀ ζ, ‖ζ‖ = 1 → (∀ n, g n ≠ 0 → ζ ^ n = 1) → \
    ζ = 1`, the Taylor coefficients of `(1 - G(z))⁻¹` satisfy `∃ r ∈ Ioo ρ R', p.coeff n - \
    (ρ * deriv G ρ)⁻¹ * ρ⁻¹ ^ n = O(r⁻¹ ^ n)` and the `r`-free asymptotic equivalence \
    `p.coeff n ~ (ρ * deriv G ρ)⁻¹ * ρ⁻¹ ^ n`. Scope differences from Theorem V.1: the positive \
    root `ρ ∈ (0, R')` is taken as hypothesis rather than derived from `G(ρ_G) > 1`, the \
    combinatorial condition `G(0) = 0` of Definition V.1 is not needed and omitted, and the \
    bivariate mean `E_n(X)` and variance `V_n(X)` of the number of `G`-components (pp. 294–295) \
    are not formalized. The supporting lemma `ne_one_on_closedBall_of_aperiodic` assumes the \
    strong aperiodicity premise `gcd (Supp G) = 1` of Definition V.1 (p. 294)—strictly stronger \
    than the shift-aperiodicity `gcd (Supp - Supp) = 1` of Definition IV.5 and Lemma IV.1 \
    (\"Daffodil Lemma\", pp. 266–267)—and proves `G z ≠ 1` on `Metric.closedBall 0 ρ \\ {ρ}` \
    rather than the strict modulus bound `‖G z‖ < G ‖z‖` of Lemma IV.1. Derived estimates and \
    applications: `supercritical_seq_isBigO_of_ne_one` gives an `O(r⁻¹ ^ n)` bound for any \
    explicit zero-free radius `0 < r < R'`; in `MeromorphicApplications`, \
    `hasSum_pow_div_two_pow_eq_orderedBell`, `hasFPowerSeriesOnBall_orderedBell`, \
    `orderedBell_div_factorial_isBigO`, and `orderedBell_div_factorial_isEquivalent` connect \
    `(2 - Complex.exp z)⁻¹` to the ordered Bell / surjection numbers `∑ k ≤ n, k! * \
    Nat.stirlingSecond n k` and establish their `O(r⁻¹ ^ n)` error for every \
    `0 < r < √((log 2)² + (2π)²)` and `r`-free asymptotic equivalence (Example IV.7 Eq. (32), \
    pp. 259–260; Example V.1, p. 296)."
