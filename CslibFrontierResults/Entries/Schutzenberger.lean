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
      theorem := "Proposition 1, Lemma 4, Theorem 1 (Schützenberger; star-free ↔ aperiodic \
        equivalences), and decidability remark",
      locator := "arXiv:1408.2842v1 (SHA-256 3141ccb1), §3, pp. 3–6" }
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
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by reviewer-t1-1c-shard8 on 2026-12-11 \
    at 6234d7e3c2 against Kufleitner2014 (https://arxiv.org/pdf/1408.2842v1, SHA-256 \
    3141ccb1: §3 Prop. 1 pp. 3–4, Lemma 4 & Thm 1 p. 5, decidability remark p. 6; internal \
    helpers §2 Lemmas 1–3 pp. 2–3 also checked). Opened IsStarFree, FODefinable, \
    IsAperiodicMonoid, IsAperiodicOfIndex, starFreeTest, and all primary + corollary theorems. \
    Uninspected historical references Schutzenberger1965, DiekertGastin2008, and \
    McNaughtonPapert1971 moved out of sources into scope."
  scope := "Over any finite alphabet, proves Schützenberger's theorem following Kufleitner's \
    local-divisor proof (arXiv:1408.2842v1, Proposition 1, Lemma 4, Theorem 1, and decidability \
    remark, §3 pp. 3–6; using §2 Lemmas 1–3 pp. 2–3 internally): a language L is star-free iff it \
    is recognized by a finite aperiodic monoid, iff it is regular and its syntactic monoid is \
    aperiodic, iff it is regular and n-aperiodic for some n. Kufleitner2014 proves the star-free \
    ↔ aperiodic equivalences and decidability only; the two FO[<] theorems combine these with \
    McNaughton–Papert (Cslib.Logic.WordMSO.foDefinable_iff_isStarFree) to yield \
    FO[<] = star-free = aperiodic over finite alphabets, and starFreeTest_eq_true_iff gives a \
    computable decision procedure for star-freeness of DFA languages. Full texts of \
    Schutzenberger1965, DiekertGastin2008, and McNaughtonPapert1971 were not inspected locally."
