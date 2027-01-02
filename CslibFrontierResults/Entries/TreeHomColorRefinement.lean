/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeHom

/-! # Tree homomorphism counts and color refinement -/

register_result "tree-hom-counts-color-refinement" where
  title := "Tree homomorphism counts characterize color refinement"
  topic := "graph theory"
  sources := [
    { paper := DellGroheRattan2018,
      theorem := "Theorem 1(i) iff (ii)",
      locator := "ICALP 2018 proceedings PDF, p. 40:3; model and color update in §§2, 3.1, \
        pp. 40:5–40:6" }
  ]
  theorems := [Cslib.ForMathlib.SimpleGraph.treeHomCounts_eq_iff_colorHistogram_eq]
  review := .recorded
  reviewNote := "An independent nonauthor agent checked Theorem 1(i) iff (ii), the finite-graph \
    model in §2, and the shared color maps for §3.1 locally. No public review record is linked."
  scope := "Arbitrary finite simple undirected targets, including empty targets. Tree tests on \
    `Fin n` range over every finite tree up to relabeling. The source's neighbor-only colors \
    and the retained colors used here give the same histogram equality; the shared round \
    maps witnessing this are proved in the color-refinement fixtures. Clause (iii), \
    fractional isomorphism, and the height and runtime bounds are not claimed."
