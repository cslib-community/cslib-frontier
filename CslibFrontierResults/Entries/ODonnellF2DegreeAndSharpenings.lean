/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.GranularDegree
import CslibFrontier.Probability.SmallBias.ConvolutionFooling
import CslibFrontier.Probability.SmallBias.SharpenedFooling

/-!
# Collected results: `𝔽₂`-degree from granularity/sparsity, convolution fooling, and sharpened BLR
-/

register_result "odonnell-f2-degree-granularity-sparsity" where
  title := "F₂-degree bounded by Fourier granularity and log Fourier sparsity"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 6.12(a–b)",
      locator := "arXiv:2105.10386v1, §6.6, printed p. 165" }
  ]
  theorems := [
    Cslib.BitString.expect_restrict_false_eq_sum_fourierCoeff,
    Cslib.BitString.totalDegree_bitVal_le_of_granular,
    Cslib.BitString.totalDegree_bitVal_le_log_sparsity,
    Cslib.BitString.two_pow_totalDegree_bitVal_le_sparsity
  ]
  scope := "Boolean functions f : (ι → Bool) → Bool read as 0/1 over ℝ for Fourier coefficients \
    and over any commutative ring R of characteristic two (including ZMod 2) for totalDegree. \
    Part (b): if every Fourier coefficient of bitVal ℝ ∘ f is an integer multiple of 2^(-k), then \
    totalDegree (bitVal R ∘ f) ≤ k. Part (a): totalDegree (bitVal R ∘ f) ≤ Nat.log 2 (sparsity of \
    (bitVal ℝ ∘ f)^), holding even for constant false, and 2 ^ totalDegree (bitVal R ∘ f) ≤ \
    sparsity whenever f is nonzero."

register_result "odonnell-convolution-preserves-fooling" where
  title := "Convolution preserves fooling of translation-closed function classes"
  topic := "pseudorandomness"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 6.29",
      locator := "arXiv:2105.10386v1, §6.6, printed p. 167" }
  ]
  theorems := [
    Cslib.BitString.sum_xorPMF_toReal_mul,
    Cslib.BitString.fools_xorPMF_of_forall_fools_translate,
    Cslib.BitString.fools_xorPMF_of_translation_closed,
    Cslib.BitString.fools_xorPMF_of_lowDegree
  ]
  scope := "If C : Set ((ι → Bool) → ℝ) is closed under input translation (x ↦ f (x + z)) and \
    X : PMF (ι → Bool) ε-fools C, then the independent XOR convolution xorPMF X Y also ε-fools C \
    for every distribution Y : PMF (ι → Bool). Specializes via comp_add_mem_lowDegree to \
    lowDegree R ι d over any commutative ring R of characteristic two (including ZMod 2) with \
    any real readout g : R → ℝ."

register_result "odonnell-sharpened-small-bias-fooling-blr" where
  title := "Sharpened small-bias fooling, derandomized BLR, and Ex. 6.33 refutation"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 6.32(a–b), Exercise 6.33 (refuted)",
      locator := "arXiv:2105.10386v1, §6.6, printed p. 168" }
  ]
  theorems := [
    Cslib.BitString.IsSmallBias.fools_sub_abs_empty,
    Cslib.BitString.IsSmallBias.fools_sq_sub_expect_sq,
    Cslib.BitString.exists_sq_sub_le_one_sub_mul_fourierCoeff_sq_derandomizedBLR,
    Cslib.BitString.exists_sqrt_div_sqrt_le_abs_fourierCoeff_of_le_derandomizedBLRAcceptance,
    Cslib.BitString.exists_counterexample_odonnell_exercise_6_33
  ]
  scope := "Exercise 6.32(a): an ε-biased distribution X fools f up to (‖f̂‖₁ - |f̂(∅)|) ε \
    (without needing 0 ≤ ε) and, for 0 ≤ ε, fools f^2 up to (‖f̂‖₁^2 - 𝔼[f^2]) ε. Exercise \
    6.32(b): in the derandomized BLR test with ε-biased X (0 ≤ ε), θ^2 - ε ≤ (1 - ε) F̂(S)^2 for \
    some S, giving √(θ^2 - ε) / √(1 - ε) ≤ |F̂(S)| for 0 ≤ ε < 1. Exercise 6.33 (source issue): \
    the printed bound |f̂(γ*)| ≥ √(1 - 2δ - ε) / √(1 - ε) is formally refuted even at ε = 0 \
    (uniform X) by f(x) = (weight x = 1 ∨ weight x = 4) on Fin 4 → Bool, which passes with \
    probability 83/128 = 1 - 45/128 while max_S |F̂(S)| = 3/8 < √(19/64)."
