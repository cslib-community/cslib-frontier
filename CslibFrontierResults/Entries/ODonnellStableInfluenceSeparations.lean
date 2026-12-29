/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.StableInfluenceSeparations
import CslibFrontier.Probability.SmallBias.InnerProductSupport

/-!
# Collected results: stable influences, pseudorandomness separations, and `supp(IP_n)` bias
-/

register_result "odonnell-stable-influence-random-and-junta" where
  title := "Expected stable influence of random functions and notable coordinates of k-juntas"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Fact 6.8, Exercise 6.3",
      locator := "arXiv:2105.10386v1, §6.1 and §6.6, printed pp. 145, 163" }
  ]
  theorems := [
    Cslib.BitString.expect_fourierCoeff_signVal_sq,
    Cslib.BitString.expect_stableInfluence_signVal,
    Cslib.BitString.exists_stableInfluence_ge_of_dependsOn
  ]
  scope := "Fact 6.8: for a uniformly random Boolean function f : (ι → Bool) → Bool, every \
    Fourier coefficient satisfies 𝔼_f f̂(S)^2 = 2^(-n), and for every coordinate i and every \
    δ ≠ 2 (in particular δ ∈ [0, 1]), 𝔼_f Inf_i^(1 - δ)[f] = (1 - δ/2)^n / (2 - δ). \
    Exercise 6.3: every nonconstant Boolean function f : (ι → Bool) → Bool depending on a set J \
    of at most k coordinates (DependsOn f J, #J ≤ k) has some i ∈ J with \
    Inf_i^(1 - δ)[f] ≥ (1/2 - δ/2)^(k - 1) / k for every δ ∈ [0, 1]."

register_result "odonnell-pseudorandomness-separations" where
  title := "Comparisons and separations between regularity, small influences, and stable influences"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 6.5(a–h)",
      locator := "arXiv:2105.10386v1, §6.6, printed p. 164" }
  ]
  theorems := [
    Cslib.BitString.isFourierRegular_sqrt_of_influence_le,
    Cslib.BitString.exists_isFourierRegular_two_pow_neg_not_influence_le,
    Cslib.BitString.exists_stableInfluence_le_not_isFourierRegular,
    Cslib.BitString.stableInfluence_zero_xor_majority,
    Cslib.BitString.one_sub_sqrt_le_stableInfluence_zero_xor_majority,
    Cslib.BitString.isFourierRegular_xor_majority,
    Cslib.BitString.abs_fourierCoeff_le_sqrt_div_of_stableInfluence_le,
    Cslib.BitString.stableInfluence_zero,
    Cslib.BitString.forall_stableInfluence_zero_le_iff_abs_fourierCoeff_le_sqrt,
    Cslib.BitString.influence_le_of_monotone_of_abs_fourierCoeff_singleton_le,
    Cslib.BitString.isFourierRegular_of_monotone_of_abs_fourierCoeff_singleton_le
  ]
  scope := "All eight parts of Exercise 6.5. (a) ε-small influences imply √ε-regularity. \
    (b) For every positive even n = 2m, IP_{2m} is 2^(-m)-regular yet fails to have ε-small \
    influences for any ε < 1/2. (c) On any nonempty cube, full parity has ((1 - δ)^(n - 1), δ)- \
    small stable influences yet is not ε-regular for any ε < 1. (d–e) For \
    f(x) = x_0 Maj_{2m+1}(x'), Inf_0^(1 - δ)[f] = Stab_{1 - δ}[Maj_{2m+1}] ≥ 1 - √δ for \
    δ ∈ [0, 1], while f is 1 / √(2m + 1)-regular. (f) (ε, δ)-small stable influences \
    (√(ε / (1 - δ)^(k - 1)), k)-regularity. (g) For 0 ≤ ε, (ε, 1)-small stable influences are \
    equivalent to (√ε, 1)-regularity. (h) A monotone (ε, 1)-regular Boolean function is ε-regular \
    and has ε-small influences."

register_result "odonnell-inner-product-support-bias" where
  title := "Exact small-bias threshold of the uniform distribution on supp(IP_n)"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 6.7",
      locator := "arXiv:2105.10386v1, §6.6, printed p. 164" }
  ]
  theorems := [
    Cslib.BitString.abs_bias_uniformInnerProductSupport,
    Cslib.BitString.isSmallBias_uniformInnerProductSupport_iff
  ]
  scope := "For every positive m (dimension n = 2m), the uniform PMF on the nonempty support \
    {z : BitString (m + m) | fstBits z ⬝ᵥ sndBits z = true} of IP_{2m} has exact bias magnitude \
    2^(-m) / (1 - 2^(-m)) at every nonempty subset S, and hence is ε-biased if and only if \
    2^(-m) / (1 - 2^(-m)) ≤ ε."
