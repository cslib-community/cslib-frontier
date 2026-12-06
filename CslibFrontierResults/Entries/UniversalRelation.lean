/-
Copyright (c) 2026 Nissan Hajaj, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj, Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Communication.UniversalRelation

/-!
# Deterministic communication bounds for the universal relation
-/

register_result "universal-relation-communication-bounds" where
  title := "Deterministic communication lower and upper bounds for the universal relation"
  topic := "communication complexity"
  sources := [
    { paper := KarchmerRazWigderson1995,
      theorem := "Theorems 2.2–2.3, Corollary 2.7, Lemma 6.1, Lemma 7.1, and Theorem 7.2 \
        (U_{1,n}, U^m_{1,n}, and KW depth bridges)",
      locator := "Author full PDF (Computational Complexity 5, 1995), §2 pp. 192–193, §6 p. 198, \
        §7 pp. 199–200" },
    { paper := HastadWigderson1993,
      theorem := "§1 and §3 Definition 1 (c(U_1) ≥ n and total-position single-instance \
        universal relation)",
      locator := "Author PDF (universal.pdf, 1997 revision), §1 p. 2, §3 p. 5" }
  ]
  theorems := [
    Cslib.Communication.two_pow_pred_lt_size_of_universalRel,
    Cslib.Communication.le_ecomplexity_universalRel,
    Cslib.Communication.ecomplexity_universalRel_le
  ]
  corollaries := [
    Cslib.Communication.ecomplexity_universalRel_one,
    Cslib.Communication.ecomplexity_universalRel_zero,
    Cslib.Communication.choose_le_size_of_monotoneUniversalRel,
    Cslib.Communication.clog_choose_le_ecomplexity_monotoneUniversalRel,
    Cslib.Communication.formulaDepth_le_ecomplexity_universalRel,
    Cslib.Communication.eformulaDepth_le_ecomplexity_monotoneUniversalRel
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-a (not human review). \
    Verified open-access sources: Avi Wigderson's IAS PDF KarchmerRaWi1995.pdf for \
    KarchmerRazWigderson1995 (SHA-256 929a9ba4, §2 Thms. 2.2–2.3 & Cor. 2.7 pp. 192–193, §6 \
    Lemma 6.1 p. 198, §7 Lemma 7.1 & Thm. 7.2 pp. 199–200) and Johan Håstad's author PDF \
    universal.pdf for HastadWigderson1993 (SHA-256 80737e34, §1 p. 2, §3 Def. 1 p. 5). \
    Paywalled KarchmerWigderson1990 (SIDMA 3(2):255–265; only 1-page abstract verified) and AMS \
    DIMACS Vol. 13 pagination (pp. 119–134) are unverified. Non-vacuity witnesses verified in \
    CslibFrontierTests/Computability/Communication/UniversalRelation.lean."
  scope := "Single-instance deterministic communication complexity of UniversalRel (Fin n) and \
    MonotoneUniversalRel (Fin n) over total Boolean inputs Fin n → Bool (historically rooted in \
    KarchmerWigderson1990, whose paywalled full text is unverified, and DIMACS Vol. 13 \
    HastadWigderson1993, whose published pagination is unverified). For 2 ≤ n, every rectangle \
    partition solving UniversalRel (Fin n) has strictly more than 2 ^ (n - 1) pieces \
    (two_pow_pred_lt_size_of_universalRel), yielding the n-bit deterministic lower bound \
    (le_ecomplexity_universalRel), with exact boundaries ⊤ at n = 0 and 0 at n = 1. The \
    constructive upper bound (ecomplexity_universalRel_le) achieves (n - 1) + Nat.clog 2 n bits \
    for 1 ≤ n by sending Alice's first n - 1 bits and Bob's index encoding (weaker than the \
    n + 2 upper bound noted in HastadWigderson1993 §1). For MonotoneUniversalRel (Fin n), \
    middle-slice counting gives partition size ≥ Nat.choose n (n / 2) and depth \
    ≥ Nat.clog 2 (Nat.choose n (n / 2)) = n - O(log n) (versus n - 2 in KarchmerRazWigderson1995 \
    Theorem 7.2). Formula-depth bridges upper-bound De Morgan and monotone formula depth via the \
    Karchmer–Wigderson theorems. Composed universal relations and direct-sum lower bounds are not \
    formalized in this module."
