/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.SetFamily.RaoEncodingStep
import CslibFrontier.Foundations.Combinatorics.Sunflower.RaoRobustSunflower
import CslibFrontier.Foundations.Combinatorics.BCWSunflower
import CslibFrontier.Foundations.Combinatorics.Sunflower.RobustHittingSet

/-!
# Collected results: Rao inhomogeneous cover-cost, robust sunflowers, and robust hitting sets
-/

register_result "rao-inhomogeneous-cover-cost" where
  title := "Inhomogeneous max-multiplicative C = 4 Rao / Park–Pham cover-cost threshold bounds"
  topic := "combinatorics"
  sources := [
    { paper := ParkPham2024, theorem := unverified, locator := unverified },
    { paper := Rao2020, theorem := unverified, locator := unverified },
    { paper := FrankstonKahnNarayananPark2021, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.SetFamily.inhom_coverCost_step_le,
    Cslib.SetFamily.inhom_paleyZygmund_coverCost_le,
    Cslib.SetFamily.inhom_halving_coverCost_le,
    Cslib.SetFamily.inhom_halving_coverCost_le_min
  ]
  corollaries := [
    Cslib.SetFamily.rao_coverCost_le,
    Cslib.SetFamily.rao_coverCost_le_min,
    Cslib.SetFamily.rao_ratBernProb_ge_of_isRatFracSpread,
    Cslib.SetFamily.rao_ratBernProb_ge_of_isRatSpread,
    Cslib.SetFamily.rao_spread_miss_prob_le
  ]
  review := .recorded
  scope := "Pure-ℚ, zero-Real, computable formalization on any finite ground type X ([Fintype X] \
    [DecidableEq X]) and w-bounded set family H. For any coordinate weight profile q : X → ℚ with \
    0 ≤ q x, proves the single-step max-multiplicative inhomogeneous cover-cost bound \
    c ≤ max (1 + binomTailErr ℓ t a) K * ratInhomBernProb \
    (1 - (1 - inhomOddsStep q a) * (1 - pRem)) (upperClosure H), the t = 0 single-round \
    inhomogeneous Paley–Zygmund (1 + a)^ℓ bound, and the multi-round C = 4 (5 / 4 factor, \
    hit ≥ 4 / 5) inhomogeneous cover-cost bounds, from which the homogeneous rao_coverCost_le \
    and rao_coverCost_le_min follow directly via ratInhomBernProb_const. Primary PDFs were not \
    inspected locally (recorded as unverified, matching manual/sources.md)."

register_result "rao-base5-robust-sunflower" where
  title := "Base-5 two-parameter spread lemma, Rao robust sunflower, and < 5r non-uniform \
    sunflower bounds"
  topic := "combinatorics"
  sources := [
    { paper := Rao2020, theorem := unverified, locator := unverified },
    { paper := AlweissLovettWuZhang2021, theorem := unverified, locator := unverified },
    { paper := BellChueluechaWarnke2021, theorem := unverified, locator := unverified },
    { paper := FrankstonKahnNarayananPark2021, theorem := unverified, locator := unverified },
    { paper := ParkPham2024, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.SetFamily.raoSpread_base5_hit_gt,
    Cslib.SetFamily.exists_isRobustSunflower_of_antichain_pow_le,
    Cslib.SetFamily.exists_isRobustSunflower_of_uniform_pow_le,
    Cslib.SetFamily.exists_pairwiseDisjoint_of_isRatSpread_raoSunflowerBase,
    Cslib.containsSunflower_of_antichain_raoSunflowerBase_pow_le,
    Cslib.containsSunflower_of_forall_card_le_raoSunflowerBase,
    Cslib.card_pluckNormalForm_le_raoSunflowerBase
  ]
  corollaries := [
    Cslib.SetFamily.raoSunflowerBase_le_five_mul_sub_one,
    Cslib.SetFamily.raoSunflowerBase_lt_ratSunflowerBase,
    Cslib.exists_pairwiseDisjoint_of_raoSunflowerBase,
    Cslib.ratSunflowerBase_lt_spreadThreshold,
    Cslib.ratSunflowerBase_pow_lt_improvedSunflowerBound,
    Cslib.ratSunflowerBase_mul_lt_spreadThreshold_eventually
  ]
  review := .recorded
  scope := "Pure-ℚ, zero-Real formalization (with real-valued spread bridges in BCWSunflower.lean) \
    proving the base-5 two-parameter (α, β)-spread lemma raoSpread_base5_hit_gt, weak-inequality \
    antichain and uniform (α, β)-robust sunflower extraction under \
    ((4 * (⌊log₅ ⌊β⁻¹⌋₊⌋ + 1) * (⌊log₂ w⌋ + 1)) / α)^w ≤ #F, and integer core-erasure \
    pairwise-disjoint, sunflower, and plucking bounds with base raoSunflowerBase r w = \
    4 * ((5 * (r - 1)) / 4 + 1) * (Nat.log 2 w + 1) ≤ (5r - 1)(⌊log₂ w⌋ + 1) on arbitrary \
    [DecidableEq α] ground types without a (w + 1) non-uniform factor. Primary PDFs were not \
    inspected locally (recorded as unverified, matching manual/sources.md)."

register_result "robust-hitting-set-sunflower-extraction" where
  title := "Deterministic and Bernoulli robust hitting-set extraction for pairwise disjoint sets \
    and sunflowers"
  topic := "combinatorics"
  sources := [
    { paper := AlweissLovettWuZhang2021, theorem := unverified, locator := unverified },
    { paper := Rao2020, theorem := unverified, locator := unverified },
    { paper := BellChueluechaWarnke2021, theorem := unverified, locator := unverified },
    { paper := ParkPham2024, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.exists_pairwiseDisjoint_of_forall_not_isHittingSet,
    Cslib.exists_pairwiseDisjoint_sdiff_of_robustHittingSet_det,
    Cslib.exists_pairwiseDisjoint_of_ratHittingSet_prob_lt,
    Cslib.exists_pairwiseDisjoint_of_robustHittingSet_prob_inv,
    Cslib.exists_pairwiseDisjoint_of_robustHittingSet_prob
  ]
  corollaries := [
    Cslib.containsSunflower_of_link_forall_not_isHittingSet,
    Cslib.containsSunflower_of_link_ratHittingSet_prob_lt,
    Cslib.containsSunflower_of_link_robustHittingSet_prob,
    Cslib.ratHittingSet_prob_lt_of_isRatSpread,
    Cslib.robustHittingSet_prob_lt_of_isSpread
  ]
  review := .recorded
  scope := "Provides deterministic transversal and deletion-resilient hitting-set extraction on \
    arbitrary ground types α ([DecidableEq α]), pure-ℚ Bernoulli robust hitting-set extraction \
    (ratBernProb at parameter 1 - 1 / m with threshold 1 - (r - 1) / m), and real-valued \
    bernoulliSubsetPMF extraction on finite ground types ([Fintype α] [DecidableEq α]), together \
    with sunflowerLink core-lifting and spread-lemma bridges. Primary PDFs were not inspected \
    locally (recorded as unverified, matching manual/sources.md)."
