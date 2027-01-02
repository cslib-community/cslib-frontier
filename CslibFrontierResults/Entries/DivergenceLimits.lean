/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.Divergence.AlgebraDense
import CslibFrontier.Probability.Divergence.Grid
import CslibFrontier.Probability.MutualInformation.Quantization

/-!
# Divergence under limits of observations
-/

register_result "relative-entropy-on-algebras" where
  title := "Divergence along growing algebras and finite observation prefixes"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Definition 4.10 and Theorem 4.11",
      locator := "CUP prepublication 2024-08-16, pp. 79–80 (PDF pp. 104–105)" }
  ]
  theorems := [
    Cslib.Probability.algebraKL_eq_of_dense,
    Cslib.Probability.exists_dense_algebraKL_top_zero,
    Cslib.Probability.tendsto_algebraKL_of_generateFrom,
    Cslib.Probability.algebraKL_comap,
    Cslib.Probability.tendsto_klDiv_map_of_iSup,
    Cslib.Probability.tendsto_klDiv_prefix
  ]
  corollaries := [
    Cslib.Probability.algebraKL_mono,
    Cslib.Probability.algebraKL_eq_iSup_map,
    Cslib.Probability.algebraKL_measurableSet,
    Cslib.Probability.tendsto_algebraKL_iUnion
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    0e42ba8a585c58a201c7f77e10fc041826f3d776 \
    (https://github.com/cslib-community/cslib-frontier/pull/25863#independent-source-check)."
  scope := "Finite-valued contents. Equality assumes inclusion. Footnote 4 alone is insufficient."

register_result "divergence-grid-limits" where
  title := "Separate finite quantization and prefix limits for mutual information"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Remark 4.3 and (4.29)–(4.31)",
      locator := "CUP prepublication 2024-08-16, pp. 71, 83 (PDF pp. 96, 108)" }
  ]
  theorems := [
    Cslib.Probability.measureMutualInfo_eq_iSup_map_grid,
    Cslib.Probability.tendsto_measureMutualInfo_prefix_left,
    Cslib.Probability.tendsto_measureMutualInfo_prefix
  ]
  corollaries := [
    Cslib.Probability.klDiv_eq_iSup_map_grid
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    f6d3214b45e27e1552856a9c758328b41206c3dd \
    (https://github.com/cslib-community/cslib-frontier/pull/25923#independent-source-check)."
  scope := "On arbitrary product measurable spaces two finite-valued observations suffice \
    in the supremum. Increasing prefixes on one or both sides recover information, \
    including infinite limits."
