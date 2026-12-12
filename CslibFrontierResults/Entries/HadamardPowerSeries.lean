/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.HadamardPowerSeries

/-!
# Hadamard Three Circles Theorem and Extremal Power Series Bounds
-/

register_result "hadamard-three-circles" where
  title := "Hadamard's Three Circles Theorem on complex annuli"
  topic := "complex analysis"
  sources := [
    { paper := Hadamard1896, theorem := "Three Circles Theorem",
      locator := "Bull. Soc. Math. France 24, pp. 186–187 (1896)" },
    { paper := DeNadimpalliServedio2020, theorem := "Theorem 12",
      locator := "arXiv:2012.12216v1, §2.2 (conference: Theorem 11)" }
  ]
  theorems := [Cslib.Analysis.hadamard_three_circles_rpow, Cslib.Analysis.hadamard_three_circles]
  scope := "Pointwise annular formulation derived from Mathlib's Hadamard Three Lines Theorem \
    via the exponential strip map; provides both the multiplicative form (handling zero values \
    without Real.log 0 junk) and the logarithmic form."

register_result "extremal-power-series-sup-bounds" where
  title := "Sharp Θ(1 / (log M)^2) [0, 1] sup-norm bounds for bounded-length power series"
  topic := "complex analysis"
  sources := [
    { paper := DeNadimpalliServedio2020, theorem := "Lemma 13 and Claim 14",
      locator := "arXiv:2012.12216v1, §3 and Appendix A, pp. 33–34 \
        (conference: Lemma 12, Claim 13)" }
  ]
  theorems := [Cslib.Analysis.power_series_sup_lower_bound_exists,
               Cslib.Analysis.best_possible_power_series]
  scope := "Lower bound proves existence of a universal constant c₀ > 0 and witness t ∈ [0, 1] \
    with |∑ c_i t^i| ≥ c₀ / (log M)^2 for complex power series with c 0 = 0, c 1 = 1, and \
    ∑ ‖c_i‖ ≤ M (M ≥ 3/2). Upper bound constructs matching real polynomials via products of \
    rescaled Chebyshev polynomials, including the absolute-value bound from Appendix A."
