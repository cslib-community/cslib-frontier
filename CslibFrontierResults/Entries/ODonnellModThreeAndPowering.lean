/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.ModThree
import CslibFrontier.Probability.SmallBias.BlockPowering

/-!
# Collected results: `mod₃` Fourier regularity and AGHP powering refinements
-/

register_result "odonnell-mod3-fourier-regularity" where
  title := "Exact Fourier expansion and exponential regularity of mod_3"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014,
      theorem := "Exercise 6.21",
      locator := "arXiv:2105.10386v1, §6.6, printed p. 166" }
  ]
  theorems := [
    Cslib.BitString.bitVal_mod3_eq_sum,
    Cslib.BitString.fourierCoeff_bitVal_mod3_empty,
    Cslib.BitString.fourierCoeff_bitVal_mod3_of_nonempty,
    Cslib.BitString.isFourierRegular_bitVal_mod3
  ]
  scope := "The Boolean function mod3 : (ι → Bool) → Bool over any finite coordinate type, \
    outputting true iff 3 divides the sum of the ±1 input signs. Proves the exact Fourier \
    expansion of bitVal ℝ ∘ mod3 via a primitive cube root of unity, computes its empty and \
    nonempty Fourier coefficients explicitly, and deduces (2/3) * (√3 / 2)^n-regularity."

register_result "odonnell-aghp-powering-refinements" where
  title := "Sharpened bias and basis-block length expansion for AGHP powering"
  topic := "pseudorandomness"
  sources := [
    { paper := ODonnell2014,
      theorem := "Exercise 6.23(a)–(b)",
      locator := "arXiv:2105.10386v1, §6.6, printed p. 166" }
  ]
  theorems := [
    Cslib.BitString.isSmallBias_poweringBits_sub_two_zpow,
    Cslib.BitString.exists_isSmallBias_sub_two_zpow,
    Cslib.BitString.bias_blockPowering,
    Cslib.BitString.isSmallBias_blockPowering,
    Cslib.BitString.isSmallBias_blockPoweringBits,
    Cslib.BitString.exists_isSmallBias_blockPowering,
    Cslib.BitString.exists_isSmallBias_blockPowering_sub_two_zpow,
    Cslib.BitString.isSmallBias_blockPoweringPos,
    Cslib.BitString.isSmallBias_blockPoweringPosBits,
    Cslib.BitString.exists_isSmallBias_blockPoweringPos_two_zpow
  ]
  scope := "Refinements of the Alon–Goldreich–Håstad–Peralta powering small-bias construction \
    over finite fields of size 2^ℓ. Part (a) sharpens the bias bound from 2^(-t) to \
    2^(-t) - 2^(-ℓ) whenever n ≤ 2^(ℓ - t) and t ≤ ℓ (with ℓ ≠ 0 for the existential version). \
    Part (b) formalizes both the literal Exercise 6.23(b) map using Theorem 6.30's powers 1..n \
    (blockPoweringPos / blockPoweringPosBits, achieving bias at most n / 2^ℓ ≤ 2^(-t)) and the \
    combined 6.23(a)+(b) variant using powers 0..n-1 (blockPowering / blockPoweringBits, \
    achieving bias at most (n - 1) / 2^ℓ ≤ 2^(-t) - 2^(-ℓ)), stretching 2ℓ uniform bits to nℓ \
    output bits as distributional statements without certified arithmetic time."
