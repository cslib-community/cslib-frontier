/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.AgnosticLowerBound

/-!
# Agnostic online learning regret lower bounds

Result registry entry accompanying `MistakeBound/AgnosticLowerBound.lean`.
-/

open Cslib.MachineLearning.OnlineLearning.MistakeBound

register_result "agnostic-online-mistake-lower-bound" where
  title := "Ben-David–Pál–Shalev-Shwartz: Ω(√(d T)) agnostic online learning regret lower bound"
  topic := "online learning"
  sources := [
    { paper := BenDavidPalShalevShwartz2009,
      theorem := "Theorem 1, Section 2 ('Randomized Predictions'), and Lemma 14",
      locator := "COLT 2009 PDF (032.pdf, SHA-256 8ac55e73): Section 1.1 Theorem 1 (PDF p. 2), \
        Section 2 p. 5 (Ldim(H)/2), and Section 3.3 Lemma 14 (PDF p. 7, sqrt(Ldim(H) T / 8))" },
    { paper := ShalevShwartzBenDavid2014,
      theorem := "Theorem 21.10 (and Defs. 21.4--21.5, Lemma 21.6)",
      locator := "HUJI official author PDF (SHA-256 5ad0c69c), Chapter 21: Section 21.1.1 \
        pp. 291--292 and Section 21.2 Theorem 21.10 p. 295" }
  ]
  theorems := [
    exists_expectedMistakes_ge_of_hasMistakeTree_mul,
    exists_realizable_expectedMistakes_ge_of_hasMistakeTree,
    exists_expectedMistakes_ge_of_hasMistakeTree,
    exists_expectedMistakes_ge_of_le_littlestoneDim,
    exists_expectedMistakes_ge_of_littlestoneDim_eq,
    exists_realizable_expectedMistakes_ge_of_littlestoneDim_eq_top
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-c (not human \
    review; separate from ordinary code review). Verified against BenDavidPalShalevShwartz2009 \
    COLT 2009 PDF (032.pdf, SHA-256 8ac55e73: Thm 1 PDF p. 2, Sec. 2 Ldim(H)/2 PDF p. 5, \
    Sec. 3.3 Lemma 14 PDF p. 7) and ShalevShwartzBenDavid2014 HUJI official PDF (SHA-256 \
    5ad0c69c: Ch. 21 pp. 291--292 and Thm 21.10 p. 295). Littlestone1988 (Machine Learning \
    2(4):285--318, historical background for mistake trees and Ldim) is paywalled and \
    unverified in this check."
  scope := "Oblivious-adversary expected regret lower bounds for arbitrary randomized binary \
    online learners (RandomizedLearner α) over any concept class C : ConceptClass α Bool \
    (historically crediting Littlestone1988 for mistake trees and Ldim, paywalled/unverified). \
    Proves the sharp √(d (d k) / 8) bound on exact block horizons d * k via Khintchine–Kahane \
    L¹ lower bound on a shattered mistake tree of height d, the √(d T / 16) bound for every \
    general horizon T ≥ d ≥ 1 (via integer block rounding d ⌊T / d⌋ ≥ T / 2 and zero-mistake \
    padding), the randomized realizable d / 2 mistake lower bound, and linear T / 2 expected \
    regret whenever littlestoneDim C = ⊤."
