/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Fourier.ContinuousEntropicUncertainty

/-! # Białynicki-Birula–Mycielski continuous entropic uncertainty inequality -/

register_result "bbm-entropic-uncertainty" where
  title := "Białynicki-Birula–Mycielski continuous entropic uncertainty inequality"
  topic := "quantum information"
  sources := [
    { paper := BBM1975,
      theorem := "Eq. (1) and p. 130 unnormalized n-dimensional inequality",
      locator := "Commun. math. Phys. 44 (1975), Eq. (1), p. 129; Eqs. (2)–(4) and \
        unnumbered inequality (with N = ‖Ψ‖₂), p. 130; Gaussian equality remark, p. 131" },
    { paper := BialynickiBirulaRudnicki2010,
      theorem := "§1.5 Eq. (24) and §2.1 Eqs. (46)–(51)",
      locator := "arXiv:1001.4668v2 (2011), §1.5 Eq. (24), pp. 9–11; §2.1 Eqs. (46)–(51), \
        pp. 14–16" }
  ]
  theorems := [
    Cslib.ForMathlib.Analysis.Fourier.diffEntropy_add_fourier_ge_of_memLp,
    Cslib.ForMathlib.Analysis.Fourier.diffEntropy_add_fourier_ge_of_memLp_fourier
  ]
  corollaries := [
    Cslib.ForMathlib.Analysis.Fourier.diffEntropy_add_fourier_euclidean_ge_of_memLp,
    Cslib.ForMathlib.Analysis.Fourier.diffEntropy_add_fourier_real_ge_of_memLp,
    Cslib.ForMathlib.Analysis.Fourier.diffEntropy_add_fourierIntegral_ge,
    Cslib.ForMathlib.Analysis.Fourier.diffEntropy_add_fourier_schwartz_ge
  ]
  review := .recorded
  scope := "For any finite-dimensional real inner product space V (arbitrary dimension \
    n = Module.finrank ℝ V, including EuclideanSpace ℝ (Fin n) and 1D ℝ) and any \
    L²-normalized wave function f ∈ L²(V) whose Shannon entropy densities \
    Real.negMulLog (‖f x‖ ^ 2) and Real.negMulLog (‖(𝓕 f) ξ‖ ^ 2) are integrable and which \
    lies (either in position or in frequency) in L^{p₀}(V) for some 1 < p₀ < 2 (discharged \
    automatically for L¹ ∩ L², Schwartz functions 𝓢(V, ℂ), compactly supported functions, or \
    functions with finite radial power moment ∫ ‖x‖^p ‖f x‖^2 < ∞ for p > 0), the sum of \
    position and momentum differential entropies is bounded below by \
    n * Real.log (Real.exp 1 / 2) = n * (1 - Real.log 2). Under Mathlib's unitary Fourier \
    transform 𝓕 f ξ = ∫ x, 𝐞 (-inner ℝ x ξ) • f x (versus BBM1975's (2π)^{-n/2} \
    convention), the frequency differential entropy shifts by -n ln (2π), matching \
    n * (1 + ln π) in BBM1975 Eq. (1). Proved by differentiating the sharp Babenko–Beckner \
    Hausdorff–Young inequality at p = 2⁻ via dominated convergence; centered Gaussian \
    sharpness witnesses discharge all four hypotheses of diffEntropy_add_fourierIntegral_ge \
    and verify exact attainment in n dimensions and ℝ. Gap vs. the full classical statement: \
    arbitrary L² wave functions without an L^{p₀} (1 < p₀ < 2) assumption in position or \
    frequency, uniqueness of Gaussian extremizers (conjectured in BBM1975, p. 131), the \
    Heisenberg/Gross–Nelson consequences (Eqs. (6)–(8)), and the angle–angular-momentum \
    analog (Eq. (9)) are not formalized."
