/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.Sunflower.WreathLowerBound

/-!
# Collected results: Abbott–Hanson–Sauer wreath-product 3-sunflower-free lower bounds
-/

register_result "abbott-hanson-sauer-wreath-sunflower-lower-bound" where
  title := "Abbott–Hanson–Sauer hemi-icosahedron wreath lower bound for 3-sunflower-free families \
    and spread sharpness"
  topic := "combinatorics"
  sources := [
    { paper := AbbottHansonSauer1972, theorem := unverified, locator := unverified },
    { paper := ErdosRado1960, theorem := unverified, locator := unverified },
    { paper := AlweissLovettWuZhang2021, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Sunflower.card_hemiWreath10,
    Cslib.Sunflower.not_containsSunflower_three_hemiWreath10,
    Cslib.Sunflower.card_hemiWreath20,
    Cslib.Sunflower.not_containsSunflower_three_hemiWreath20,
    Cslib.Sunflower.isSpread_hemiWreath10,
    Cslib.Sunflower.isSpread_hemiWreath20,
    Cslib.Sunflower.tendsto_hemiWreathSpread_sqrt_ten
  ]
  corollaries := [
    Cslib.Sunflower.pairwiseIntersecting_hemiWreath10,
    Cslib.Sunflower.three_lt_hemiWreathSpread_two,
    Cslib.Sunflower.not_isSpread_hemiWreath10_of_lt,
    Cslib.Sunflower.not_isSpread_hemiWreath20_of_lt
  ]
  review := .recorded
  scope := "Constructs the 10-triple hemi-icosahedron on Fin 6, the 20-triple doubled base on \
    Fin 12, and the general wreath product wreath A B, iterating to produce 3^k-uniform \
    3-sunflower-free families hemiWreath10 k (pairwise intersecting, cardinality \
    10 ^ ((3 ^ k - 1) / 2)) and hemiWreath20 k (for k ≥ 1, cardinality \
    2 * 10 ^ ((3 ^ k - 1) / 2)), proving exact spreadness hemiWreathSpread (k - 1) and \
    hemiWreathSpread k with sharpness counterexamples and limit √10 > 3. Primary PDFs were not \
    inspected locally (recorded as unverified, matching manual/sources.md)."
