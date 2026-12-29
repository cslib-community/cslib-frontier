/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module

import CslibFrontierResults.Registry
import CslibFrontier.Probability.SmallBias.SharpenedFooling

/-!
# Collected results: sharpened small-bias fooling and derandomized BLR (O'Donnell Ex. 6.32–6.33)
-/

register_result "odonnell-sharpened-small-bias-fooling-blr" where
  title := "Sharpened small-bias fooling, derandomized BLR, and Ex. 6.33 refutation"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 6.32(a–b), Exercise 6.33 (refuted)",
      locator := "arXiv:2105.10386v1, §6.6, printed p. 168" }
  ]
  theorems := [
    Cslib.BitString.IsSmallBias.fools_sq_sub_expect_sq,
    Cslib.BitString.exists_sq_sub_le_one_sub_mul_fourierCoeff_sq_derandomizedBLR,
    Cslib.BitString.exists_sqrt_div_sqrt_le_abs_fourierCoeff_of_le_derandomizedBLRAcceptance,
    Cslib.BitString.exists_counterexample_odonnell_exercise_6_33
  ]
  scope := "Exercise 6.32(a): building on Cslib.Probability.fools_nonempty_L1_of_isSmallBias in \
    FourierFooling (which fools f up to (‖f̂‖₁ - |f̂(∅)|) ε), an ε-biased distribution X fools f^2 \
    up to (‖f̂‖₁^2 - 𝔼[f^2]) ε without needing 0 ≤ ε. Exercise 6.32(b): in the derandomized BLR \
    test with ε-biased X, θ^2 - ε ≤ (1 - ε) F̂(S)^2 for some S (no 0 ≤ ε needed), giving \
    √(θ^2 - ε) / √(1 - ε) ≤ |F̂(S)| for ε < 1. Exercise 6.33 (source issue): the printed bound \
    |f̂(γ*)| ≥ √(1 - 2δ - ε) / √(1 - ε) is formally refuted even at ε = 0 (uniform X) by \
    f(x) = (weight x = 1 ∨ weight x = 4) on Fin 4 → Bool, which passes with probability \
    83/128 = 1 - 45/128 while max_S |F̂(S)| = 3/8 < √(19/64)."
