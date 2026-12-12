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
      theorem := unverified,
      locator := unverified },
    { paper := AmbainisBalodisBelovsLeeSanthaSmotrovs2017,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.QueryComplexity.mcPointerAlg_errorProb_eq_zero_of_false,
    Cslib.QueryComplexity.mcPointerAlg_computes,
    Cslib.QueryComplexity.depth_mcPointerAlg_le,
    Cslib.QueryComplexity.randomizedComplexity_pointerFn_le,
    Cslib.QueryComplexity.eventually_depth_mcPointerAlg_lt_complexity_rpow,
    Cslib.QueryComplexity.eventually_randomizedComplexity_lt_complexity_rpow,
    Cslib.QueryComplexity.lvPointerAlg_computes,
    Cslib.QueryComplexity.expectedCost_lvPointerAlg_le,
    Cslib.QueryComplexity.zeroErrorComplexity_pointerFn_le,
    Cslib.QueryComplexity.eventually_zeroErrorComplexity_lt_mul_complexity_rpow,
    Cslib.QueryComplexity.not_saksWigderson_conjecture
  ]
  review := .recorded
  reviewNote := "Awaiting independent non-author source check and PR review; the specific \
    separation, conjecture, and refutation passages in MukhopadhyaySanyal2015, SaksWigderson1986, \
    and AmbainisBalodisBelovsLeeSanthaSmotrovs2017 were not inspected locally for this entry \
    (left unverified); not human review."
  scope := "Constructs explicit one-sided bounded-error Monte Carlo (mcPointerAlg m, zero false \
    positives, error ≤ 1 / 4, depth O(m log³ m)) and zero-error Las Vegas (lvPointerAlg m, \
    expected query cost O(m^{3/2} log m)) randomized decision trees for the direct-pointer \
    (fan-out) m × (m + 1) grid function pointerFn m of PointerFunction.lean (rather than the \
    sequential pointer-chain variant of Mukhopadhyay–Sanyal 2015), proving eventually \
    (mcPointerAlg m).depth < D(pointerFn m)^α and R_ε(pointerFn m) < D(pointerFn m)^α for every \
    ε ≥ 1 / 4 and α > 1 / 2, eventually R₀(pointerFn m) < c * D(pointerFn m)^α for every \
    α > 3 / 4 and c > 0, and the formal negation not_saksWigderson_conjecture of the \
    Saks–Wigderson (1986) conjecture."
