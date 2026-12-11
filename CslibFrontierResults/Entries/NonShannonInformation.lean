/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.NonShannon

/-! # Collected results: Copy Lemma and non-Shannon information inequalities -/

open Cslib.Probability.PMF in
register_result "zhang-yeung-non-shannon-inequality" where
  title := "Zhang–Yeung non-Shannon information inequality and strict separation of the \
    almost-entropic cone from the Shannon polymatroid cone for n ≥ 4"
  topic := "probability"
  sources := [
    { paper := ZhangYeung1998,
      theorem := "Section II, Theorem 3 (eqs. (20)–(21)) and Theorem 4 (eq. (26))",
      locator := "IEEE Trans. Inform. Theory 44(4), 1998, 1440–1452 (Cornell PDF, \
        SHA-256 4f61aae8), §II Theorem 3 pp. 1442–1443 and Theorem 4 p. 1443" },
    { paper := DoughertyFreilingZeger2011,
      theorem := "Section II, Lemma 2 (Copy Lemma)",
      locator := "arXiv:1104.3602v1 (SHA-256 0e46a170), §II Lemma 2, p. 3" }
  ]
  theorems := [
    zhangYeung_ineq_entropic,
    zhangYeung_ineq_almostEntropic,
    zhangYeung_ineq_pmf,
    almostEntropicCone_ne_polymatroids
  ]
  corollaries := [
    zhangYeungExpr_eq_classic,
    vamos4Vec_isPolymatroid,
    zhangYeungExpr_vamos4Vec,
    vamos4Vec_not_mem_almostEntropic
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent outside-authoring-fleet 6-point primary-source check by \
    coordinator-codex-edemaine at 85549ad7025eaaf6464c01d0238d82dea84ffb59 against the open \
    Cornell ZhangYeung1998 PDF (SHA-256 4f61aae8, §II Theorem 3 eqs. (20)–(21) and Theorem 4 \
    eq. (26)) and DoughertyFreilingZeger2011 arXiv:1104.3602v1 (SHA-256 0e46a170, §II Lemma 2) \
    in https://github.com/cslib-community/cslib-frontier/pull/11697#pullrequestreview-6211373335."
  scope := "Finite-alphabet random variables modeled as PMF (∀ i : Fin n, α i) (or arbitrary \
    ν : PMF Ω with finite-valued projections A, B, C, D in zhangYeung_ineq_pmf), whereas \
    Zhang–Yeung (1998) states discrete random variables. Proves Theorem 3 eqs. (20)–(21) under \
    (X, Y, Z, U) = (A, B, C, D) on EntropicRegion n, AlmostEntropicCone n, and directly on PMF Ω, \
    and proves Theorem 4 eq. (26) (AlmostEntropicCone n ≠ {h | IsPolymatroid h} for all n ≥ 4) \
    by lifting the scale-1 witness vamos4Vec. Theorem 5 (n + 2 variables) and Theorem 6 (inner \
    bound) are not covered."

open Cslib.Probability.PMF in
register_result "non-shannon-infinite-families" where
  title := "Copy Lemma, Matúš's first infinite non-Shannon family, and the \
    Dougherty–Freiling–Zeger Rule [2] infinite non-Shannon family"
  topic := "probability"
  sources := [
    { paper := DoughertyFreilingZeger2011,
      theorem := "Lemma 2 (Copy Lemma), Section IX eq. (80), Section XI Rule [2] family",
      locator := "arXiv:1104.3602v1 (SHA-256 0e46a170), §II Lemma 2 p. 3, §V eqs. (37) and (40) \
        p. 8, §IX eqs. (80) and (82) pp. 20–21, §XI p. 36" },
    { paper := Matus2007, theorem := unverified, locator := unverified },
    { paper := DoughertyFreilingZeger2006, theorem := unverified, locator := unverified }
  ]
  theorems := [
    condCopy_map_orig,
    condCopy_map_copy,
    condMutualInfo_condCopy_eq_zero,
    matusFirst_ineq_entropic,
    matusFirst_ineq_almostEntropic,
    dfzRule2_ineq_entropic,
    dfzRule2_ineq_almostEntropic
  ]
  corollaries := [
    entVec_copyTuple_map,
    entVec_copyTuple_insert_last,
    vecCondMutualInfo_copyTuple_eq_zero,
    dfzRule2Expr_one_eq_zhangYeung
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent outside-authoring-fleet 6-point primary-source check by \
    coordinator-codex-edemaine at 85549ad7025eaaf6464c01d0238d82dea84ffb59 against \
    DoughertyFreilingZeger2011 arXiv:1104.3602v1 (SHA-256 0e46a170, §II Lemma 2, §V eqs. (37) \
    and (40), §IX eqs. (80)–(82), §XI p. 36) in \
    https://github.com/cslib-community/cslib-frontier/pull/11697#pullrequestreview-6211373335; \
    Matus2007 and DoughertyFreilingZeger2006 IEEE ISIT proceedings remain paywalled and their \
    direct locators stay marked unverified."
  scope := "Finite-alphabet random variables over Cslib.Probability.PMF. Proves the Copy Lemma \
    (condCopy and tuple-level copyTuple, mapping (C, A, B, A')_Lean = ((A, B), C, D, R)_DFZ), \
    Matúš's first infinite non-Shannon family (arXiv:1104.3602v1 eq. (80), quoting Matúš 2007 \
    Corollary 3 formula (4), under (A, B, C, D)_DFZ = (C, D, A, B)), and the DFZ Rule [2] \
    infinite family (arXiv:1104.3602v1 §XI p. 36, under the same variable map) on both \
    EntropicRegion n and AlmostEntropicCone n for all s : ℕ. Matúš's second infinite list \
    (eq. (81), p. 21) and non-polyhedrality of AlmostEntropicCone 4 are not covered."

open Cslib.Probability.PMF in
register_result "matus-second-infinite-family" where
  title := "Matúš's five-variable infinite non-Shannon family and second four-variable infinite \
    non-Shannon family"
  topic := "probability"
  sources := [
    { paper := DoughertyFreilingZeger2011,
      theorem := "Section V Theorem 5 eq. (38), Section VI Theorem 6 eq. (48), and Section IX \
        eq. (81)",
      locator := "arXiv:1104.3602v1, pp. 8–10 and p. 21" },
    { paper := CsirmazCsirmaz2025,
      theorem := "Section 9 Theorem 22 eq. (29)",
      locator := "arXiv:2512.23316v2, p. 34" }
  ]
  theorems := [
    matusFive_ineq_entropic,
    matusFiveAlt_ineq_entropic,
    matusFive_ineq_almostEntropic,
    matusFiveAlt_ineq_almostEntropic,
    matusSecond_ineq_entropic,
    matusSecond_ineq_almostEntropic
  ]
  corollaries := [
    matusSecondExpr_eq_classic,
    matusSecondExpr_zero,
    matusSecondExpr_one_eq_zhangYeung,
    matusFiveExpr_eq_matusFirst,
    matusFiveExpr_eq_matusSecond,
    matusSecondExpr_vamos4Vec
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit at 0d67ba64b39 on 2026-12-11 by \
    reviewer-t1-1c-shard2 (not human review). Checked all 6 theorems, 6 corollaries, and exact \
    entropy expressions (ingletonExpr, matusFiveExpr, matusFiveAltExpr, matusSecondExpr, \
    matusSecondExpr_eq_classic) term-by-term. Verified DoughertyFreilingZeger2011 \
    (https://arxiv.org/pdf/1104.3602v1.pdf, SHA-256 0e46a1700e59d99a) at §V Thm. 5 eq. (38) \
    (pp. 8–9), §VI Thm. 6 eq. (48) (pp. 9–10), and §IX eq. (81) (p. 21), and CsirmazCsirmaz2025 \
    (https://arxiv.org/pdf/2512.23316v2.pdf, SHA-256 9dda45a1169f2edb) at §9 Thm. 22 eq. (29) \
    (p. 34). Moved paywalled Matus2007 (IEEE ISIT 2007) credit to scope."
  scope := "Finite-alphabet random variables over Cslib.Probability.PMF. Proves Matúš's \
    five-variable infinite non-Shannon family (CsirmazCsirmaz2025 §9 Theorem 22 eq. (29), p. 34) \
    for both □(A, B; C, D) (matusFiveExpr) and □(A, C; B, D) (matusFiveAltExpr) on \
    EntropicRegion n and AlmostEntropicCone n for all s : ℕ via induction on s using tuple-level \
    copyTuple and three polymatroid identities. Specializing Z = B under \
    (A, B, C, D)_DFZ = (C, D, A, B) yields Matúš's second four-variable infinite non-Shannon \
    family (DoughertyFreilingZeger2011 §IX eq. (81), p. 21; matusSecondExpr_eq_classic verifies \
    exact coefficient equality for all s : ℕ), and specializing Z = A recovers matusFirstExpr \
    (eq. (80), p. 20). The five-variable downward-closed lattice families of \
    CsirmazCsirmaz2025 Theorems 11 and 16 are not covered. Originating inequalities due to \
    Matúš (2007, IEEE ISIT, paywalled)."
