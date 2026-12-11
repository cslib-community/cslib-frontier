/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.SecondOrder.WordMSO.Schutzenberger

/-! # Collected results: Schützenberger's theorem and `FO[<] = star-free = aperiodic` -/

register_result "schutzenberger-star-free-aperiodic" where
  title := "Schützenberger: star-free languages are exactly the aperiodic regular languages \
    (and FO[<] = star-free = aperiodic)"
  topic := "descriptive complexity"
  sources := [
    { paper := Kufleitner2014,
      theorem := "Lemmas 1–4, Proposition 1, and Theorem 1 (Schützenberger)",
      locator := "arXiv:1408.2842 (SHA-256 3141ccb1), §2–§3, pp. 2–6" },
    { paper := Schutzenberger1965, theorem := unverified, locator := unverified },
    { paper := DiekertGastin2008, theorem := unverified, locator := unverified },
    { paper := McNaughtonPapert1971, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Language.isStarFree_iff_exists_isAperiodicMonoid,
    Cslib.Language.isStarFree_iff_isRegular_and_isAperiodicMonoid_syntacticMonoid,
    Cslib.Language.isStarFree_iff_isRegular_and_exists_isAperiodicOfIndex,
    Cslib.Logic.WordMSO.foDefinable_iff_exists_isAperiodicMonoid,
    Cslib.Logic.WordMSO.foDefinable_iff_isRegular_and_isAperiodicMonoid_syntacticMonoid,
    Cslib.Language.starFreeTest_eq_true_iff
  ]
  corollaries := [
    Cslib.Language.IsStarFree.exists_isAperiodicOfIndex,
    Cslib.Language.IsAperiodicOfIndex.isAperiodicMonoid_syntacticMonoid,
    Cslib.Language.isStarFree_preimage_of_isAperiodicMonoid
  ]
  review := .recorded
  scope := "Over any finite alphabet, proves Schützenberger's theorem following Kufleitner's \
    local-divisor proof (arXiv:1408.2842, Lemmas 1–4, Proposition 1, Theorem 1, and decidability \
    remark, pp. 2–6): a language L is star-free iff it is recognized by a finite aperiodic \
    monoid, iff it is regular and its syntactic monoid is aperiodic, iff it is regular and \
    n-aperiodic for some n. Combining with McNaughton–Papert \
    (Cslib.Logic.WordMSO.foDefinable_iff_isStarFree) yields FO[<] = star-free = aperiodic over \
    finite alphabets, and starFreeTest_eq_true_iff gives a computable decision procedure for \
    star-freeness of DFA languages. Full texts of Schutzenberger1965, DiekertGastin2008, and \
    McNaughtonPapert1971 were not inspected locally."
