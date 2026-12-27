/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.InfluenceIdentities
import CslibFrontier.Foundations.BooleanAnalysis.RestrictionDegree

/-!
# Derivative, influence, Laplacian, and sensitivity identities
-/

register_result "odonnell-real-relevant-coordinate" where
  title := "Positive influence characterizes relevant coordinates for real functions"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Definition 2.18",
      locator := "arXiv:2105.10386v1, §2.2, printed p. 47" }
  ]
  theorems := [Cslib.BitString.influence_pos_iff_exists_update_ne]
  scope := "For every real function f on a finite cube and every coordinate i, 0 < Infᵢ[f] if \
    and only if there exists x with f(x^{⊕i}) ≠ f(x)."

register_result "odonnell-laplacian-pointwise-sensitivity" where
  title := "Pointwise Laplacian of a Boolean function equals f(x) · sens_f(x)"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Proposition 2.37",
      locator := "arXiv:2105.10386v1, §2.3, printed pp. 51–52" }
  ]
  theorems := [Cslib.BitString.laplacian_signVal]
  scope := "Covers the second bullet of Proposition 2.37: for every Boolean function f read as \
    signs and every input x, L f(x) = f(x) · #{i | f(x^{⊕i}) ≠ f(x)}. Together with the existing \
    CoordinateOperators.lean results (summing coordLaplacian_eq_flip in laplacian for the first \
    bullet, fourierCoeff_laplacian for the third, and expect_mul_laplacian for the fourth), this \
    completes Proposition 2.37."

register_result "odonnell-nonzero-fourier-implies-relevant" where
  title := "Nonzero Fourier coefficient f̂(S) implies every i ∈ S is relevant"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 2.11",
      locator := "arXiv:2105.10386v1, §2.6, printed p. 62" }
  ]
  theorems := [Cslib.BitString.exists_mem_fourierCoeff_ne_zero_iff]
  scope := "Registers the existing biconditional in RestrictionDegree.lean for every real function \
    f on a finite cube (specializing to ±1 Boolean functions): (∃ S, i ∈ S ∧ f̂(S) ≠ 0) iff \
    ∃ x, f(x^{⊕i}) ≠ f(x). Its forward direction is Exercise 2.11."

register_result "odonnell-random-boolean-influence-expectation" where
  title := "Expected influence 1/2 and total influence n/2 of a random Boolean function"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 2.12",
      locator := "arXiv:2105.10386v1, §2.6, printed p. 62" }
  ]
  theorems := [
    Cslib.BitString.expect_influence_signVal,
    Cslib.BitString.expect_totalInfluence_signVal
  ]
  scope := "For f drawn uniformly from all Boolean functions (ι → Bool) → Bool on a finite cube, \
    𝔼[Infᵢ[f]] = 1/2 for every coordinate i and 𝔼[I[f]] = |ι|/2."

register_result "odonnell-derivative-abs-contraction" where
  title := "Taking absolute values contracts discrete derivatives and influences"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 2.14",
      locator := "arXiv:2105.10386v1, §2.6, printed p. 62" }
  ]
  theorems := [
    Cslib.BitString.abs_derivative_abs_le,
    Cslib.BitString.influence_abs_le,
    Cslib.BitString.totalInfluence_abs_le
  ]
  scope := "For every real function f on the cube, |Dᵢ |f|| ≤ |Dᵢ f| pointwise, hence \
    Infᵢ[|f|] ≤ Infᵢ[f] and I[|f|] ≤ I[f]."

register_result "odonnell-shifted-derivative-covariance" where
  title := "𝔼[xᵢ xⱼ f g] = 𝔼[Dⱼ f · Dᵢ g] when f ignores i and g ignores j"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 2.19",
      locator := "arXiv:2105.10386v1, §2.6, printed p. 62" }
  ]
  theorems := [Cslib.BitString.expect_chi_mul_chi_mul_eq_expect_derivative_mul]
  scope := "For real functions f, g on a finite cube and distinct coordinates i ≠ j, if f does not \
    depend on i and g does not depend on j, then 𝔼[χ_{i} χ_{j} f g] = 𝔼[Dⱼ f · Dᵢ g]."

register_result "odonnell-sensitivity-second-moment" where
  title := "Second moment of sensitivity equals second spectral moment, failing at third moment"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 2.20",
      locator := "arXiv:2105.10386v1, §2.6, printed p. 62" }
  ]
  theorems := [
    Cslib.BitString.expect_sensitivity_sq_eq_sum_card_sq,
    Cslib.BitString.exists_expect_sensitivity_cube_ne_sum_card_cube
  ]
  scope := "For every Boolean function f read as signs, 𝔼[sens_f(x)²] = ∑_S |S|² f̂(S)² (via \
    Proposition 2.37 and Parseval). For the third moment, 3-bit AND witnesses 15/4 ≠ 27/8."

register_result "odonnell-influence-conditional-variance" where
  title := "Influence as expected conditional variance and restricted L² difference"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 2.21",
      locator := "arXiv:2105.10386v1, §2.6, printed p. 62" }
  ]
  theorems := [
    Cslib.BitString.coordVar_eq_derivative_sq,
    Cslib.BitString.influence_eq_expect_coordVar,
    Cslib.BitString.influence_eq_half_expect_restrict_sub_sq
  ]
  scope := "For every real function f on a finite cube and coordinate i: (a) Varᵢ f(x) = \
    (Dᵢ f(x))² and Infᵢ[f] = 𝔼_x Varᵢ f(x); (b) Infᵢ[f] = (1/2) 𝔼_{b, b'} ‖f|_b − f|_{b'}‖₂² \
    over independent restrictions to the remaining coordinates {j // j ≠ i}."
