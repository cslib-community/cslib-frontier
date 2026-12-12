/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Kolmogorov.RegularLanguage

/-!
# Collected results: Kolmogorov-complexity characterization of regular languages
-/

register_result "kolmogorov-regular-language" where
  title := "Kolmogorov-complexity characterization of regular languages and incompressibility \
    criterion"
  topic := "Kolmogorov complexity"
  sources := [
    { paper := LiVitanyi1995, theorem := unverified, locator := unverified },
    { paper := LiVitanyi2019, theorem := unverified, locator := unverified },
    { paper := CaludeHromkovic1997, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Kolmogorov.isRegular_iff_exists_condComplexity_leftQuotientPrefix_le,
    Cslib.Kolmogorov.IsRegular.exists_condComplexity_nth_leftQuotient_le
  ]
  review := .recorded
  scope := "Plain conditional Kolmogorov complexity (DescriptionMethod.condUniversal) on binary \
    languages (Language Bool) via the canonical shortlex bijection Cslib.BitString.rankEncode / \
    rankDecode (rankEquiv : ℕ ≃ List Bool). Proves both the exact characterization—L is regular \
    iff the conditional complexity C(χ(L_x, n) | n) of the first n characteristic bits of every \
    left quotient L_x is uniformly bounded by a constant independent of x and n—and the \
    Li–Vitányi incompressibility criterion C(y | n) ≤ c when y is the n-th word of L_x in \
    shortlex order. Cited texts LiVitanyi1995, LiVitanyi2019, and CaludeHromkovic1997 were not \
    inspected firsthand (locators unverified)."
