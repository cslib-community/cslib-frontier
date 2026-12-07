/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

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
      theorem := "Theorem 2 (§1.1) and Theorem 26 (§4)",
      locator := "ITCS 2017, LIPIcs Vol. 67, §1.1 p. 7:4 and §4 pp. 7:11–7:13; \
        wire-count model in §2.1 p. 7:5" }
  ]
  theorems := [
    Cslib.MCSP.eventually_truthTableLength_rpow_le_formulaSize
  ]
  corollaries := [
    Cslib.MCSP.eventually_truthTableLength_pow_le_formulaSize_pow
  ]
  scope := "For every ε > 0 and truth-table length N = 2^m, every De Morgan formula computing \
    the m-bit slice of MCSP[hastadFormulaCutoff] (at the fixed quintic cutoff O(m^5)) has \
    native input-leaf size at least N^(2 - ε) for all sufficiently large m (strengthening i.o. \
    to ∀ᶠ m). Theorem 26 of the source achieves the sharper quantitative rate \
    N^(2 - O(1 / √(log N))) at s(N) = 2^(√m / 2) and counts wires (§2.1) rather than leaves."
  review := .recorded
  reviewNote := "Source-to-Lean mapping recorded from ITCS 2017 (LIPIcs Vol. 67); awaiting \
    independent source check."
