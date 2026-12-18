/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.InformationBounds

/-!
# Collected results: KL divergence and mutual-information bounds for pure differential privacy
-/

register_result "vadhan2016-kl-and-mutual-info" where
  title := "Pure differential privacy implies quadratic KL divergence and linear mutual information"
  topic := "differential privacy"
  sources := [
    { paper := Vadhan2016,
      theorem := "Section 2.2 Claim 2.5 and Section 9.2 Theorem 9.5",
      locator := "August 9, 2016 tutorial manuscript, §§2.2, 9.2, printed pp. 16–17 and 76–77 \
        (PDF pp. 17–18 and 77–78)" }
  ]
  theorems := [
    Cslib.Privacy.DifferentiallyPrivate.klDiv_le_of_pure,
    Cslib.Privacy.DifferentiallyPrivate.mutualInfo_le_of_pure
  ]
  corollaries := [
    Cslib.Privacy.klDiv_le_of_apply_le,
    Cslib.Privacy.klDiv_add_klDiv_le_of_le_mul,
    Cslib.Privacy.DifferentiallyPrivate.klDiv_add_klDiv_le_of_pure,
    Cslib.Privacy.DifferentiallyPrivate.mutualInfo_le_div_log_two_of_pure
  ]
  review := .recorded
  scope := "Discrete mechanisms M : D → PMF R (for Claim 2.5) and M : (ι → X) → PMF Y (for \
    Theorem 9.5) on finite output/input types. Claim 2.5 (klDiv_le_of_pure) generalizes \
    Vadhan2016's ε ≤ 1 restriction to all ε ≥ 0 (deriving 0 ≤ ε on adjacent pairs under symmetric \
    Adj) via the symmetrized bound D(M x ‖ M y) + D(M y ‖ M x) ≤ 2 ε (1 - exp (-ε)) \
    (klDiv_add_klDiv_le_of_pure). Theorem 9.5 (mutualInfo_le_of_pure) uses bits-valued \
    Cslib.Probability.PMF.mutualInfo and proves both the sharp |ι| · ε / log 2 bound \
    (mutualInfo_le_div_log_two_of_pure) and the manuscript's 1.5 ε n = (3 / 2) * ε * |ι| bound \
    without extra nonnegativity or measurability hypotheses on the public statement."
