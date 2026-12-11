/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.QueryComplexity.ZeroErrorSeparation

/-! # Randomized query separations on the pointer function and Saks–Wigderson refutation -/

register_result "pointer-function-randomized-zero-error-separation" where
  title := "One-sided bounded-error R₁ = Õ(√D) and zero-error R₀ = Õ(D^{3/4}) pointer-function \
    query separations refuting the Saks–Wigderson conjecture"
  topic := "query complexity"
  sources := [
    { paper := MukhopadhyaySanyal2015,
      theorem := unverified,
      locator := unverified },
    { paper := SaksWigderson1986,
      theorem := "Conjecture that R₀(f) = Ω(D(f)^{log₂((1+√33)/4)}) (refuted here)",
      locator := "§I pp. 30–31 (FOCS 1986, author scan SW86.pdf)" },
    { paper := AmbainisBalodisBelovsLeeSanthaSmotrovs2017,
      theorem := "Section 1.2 (pointer-function framework and Saks–Wigderson refutation)",
      locator := "arXiv:1506.04719v3 (26 Oct 2015, 25 pp., SHA-256 1b780348), Section 1.2, \
        pp. 3–5" }
  ]
  theorems := [
    Cslib.QueryComplexity.mcPointerAlg_errorProb_eq_zero_of_false,
    Cslib.QueryComplexity.mcPointerAlg_computes,
    Cslib.QueryComplexity.randomizedComplexity_pointerFn_le,
    Cslib.QueryComplexity.eventually_randomizedComplexity_lt_complexity_rpow,
    Cslib.QueryComplexity.lvPointerAlg_computes,
    Cslib.QueryComplexity.expectedCost_lvPointerAlg_le,
    Cslib.QueryComplexity.zeroErrorComplexity_pointerFn_le,
    Cslib.QueryComplexity.eventually_zeroErrorComplexity_lt_mul_complexity_rpow,
    Cslib.QueryComplexity.three_quarters_lt_logb_directionalRate,
    Cslib.QueryComplexity.eventually_zeroErrorComplexity_lt_mul_rpow_directionalRate,
    Cslib.QueryComplexity.not_saksWigderson_conjecture
  ]
  review := .recorded
  reviewNote := "Awaiting independent non-author PR review; MukhopadhyaySanyal2015 FSTTCS 2015 \
    PDF was not inspected locally (theorem/locator left unverified); not human review."
  scope := "Constructs explicit one-sided bounded-error Monte Carlo (mcPointerAlg, zero false \
    positives, error ≤ 1 / 4, depth O(m log³ m)) and zero-error Las Vegas (lvPointerAlg, \
    expected query cost O(m^{3/2} log m)) randomized decision trees for the direct-pointer \
    (fan-out) m × (m + 1) grid function pointerFn m of PointerFunction.lean (rather than the \
    sequential pointer-chain variant of Mukhopadhyay–Sanyal 2015), proving eventually \
    R_{1/3}(pointerFn m) < D(pointerFn m)^α for every α > 1 / 2, eventually \
    R₀(pointerFn m) < c * D(pointerFn m)^α for every α > 3 / 4 and c > 0, and the formal \
    negation not_saksWigderson_conjecture of the Saks–Wigderson (1986) conjecture."
