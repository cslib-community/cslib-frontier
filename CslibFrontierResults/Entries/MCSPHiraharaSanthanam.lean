/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.MCSP.FormulaLowerBound.Hastad

/-!
# Hirahara–Santhanam `N^(2 - o(1))` De Morgan formula lower bound for MCSP
-/

register_result "hirahara-santhanam-mcsp-formula-lower-bound" where
  title := "Unconditional N^(2 - ε) De Morgan formula lower bound for exact MCSP"
  topic := "circuit complexity"
  sources := [
    { paper := HiraharaSanthanam2017,
      theorem := "Theorem 2 (§1.1, MCSP clause)",
      locator := "32nd Computational Complexity Conference (CCC 2017), LIPIcs Vol. 79, \
        pp. 7:1–7:20 (DOI 10.4230/LIPIcs.CCC.2017.7); §1.1 p. 7:4, §2.1 p. 7:5, §4 pp. 7:11–7:13" }
  ]
  theorems := [
    Cslib.MCSP.eventually_truthTableLength_rpow_le_formulaSize
  ]
  corollaries := [
    Cslib.MCSP.eventually_truthTableLength_pow_le_formulaSize_pow
  ]
  scope := "For every ε > 0 and truth-table length N = 2^m, every De Morgan formula computing \
    the 2^m-bit slice of MCSP[hastadFormulaCutoff] (at the fixed quintic cutoff O(m^5)) has \
    native input-leaf size at least N^(2 - ε) for all sufficiently large m (strengthening i.o. \
    to ∀ᶠ m). Theorem 2's separate MKTP[s'] and AC^0[p] clauses are not formalized here, and \
    Theorem 26 of the source achieves the sharper quantitative rate N^(2 - O(1 / √(log N))) at \
    s(N) = 2^(√m / 2). In the source, §2.1 wire count is the inner circuit-size measure for \
    MCSP[s] (vs Lean's De Morgan gate count complexity interpretation), whereas §4.1 already uses \
    leaf size for De Morgan formulas (vs Lean's input-leaf formulaSize)."
  review := .agentReviewed
  reviewNote := "Independent AI agent primary-source check by srccheck-6d07-12131 (not human \
    review) at commit c4af9b9ba9 against HiraharaSanthanam2017 CCC 2017 (LIPIcs Vol. 79, \
    LIPIcs.CCC.2017.7.pdf, SHA-256 0b4db7bb; §1.1 Theorem 2 p. 7:4, §2.1–§2.2 pp. 7:5–7:6, \
    §4 Theorem 26 & §§4.1–4.2 pp. 7:11–7:13), checking \
    eventually_truthTableLength_rpow_le_formulaSize, \
    eventually_truthTableLength_pow_le_formulaSize_pow, and opened definitions of formulaSize, \
    Formula.leafSize, GapMCSP.yesSet, Language.slice, complexity, and hastadFormulaCutoff \
    (PR #12131, issuecomment-7489880400)."
