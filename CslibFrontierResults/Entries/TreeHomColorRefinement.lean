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
  review := .agentReviewed
  reviewNote := "Independent nonauthor AI source check by tree-count-final-source (not human \
    review) at f5c2c4ea5a9873a9fe0f1756eb6942fce50d4575. Dell–Grohe–Rattan, ICALP 2018 \
    proceedings PDF https://drops.dagstuhl.de/storage/00lipics/lipics-vol107-icalp2018/\
    LIPIcs.ICALP.2018.40/LIPIcs.ICALP.2018.40.pdf, \
    SHA-256 87f32e080addef0b4b4cfe4a99abc8e27770672100f2b1064c03b9902f416082. \
    Theorem 1(i) iff (ii), p. 40:3; graph model §2, p. 40:5; color refinement §3.1, p. 40:6. \
    Source report: https://github.com/cslib-community/cslib-frontier/pull/25892#issuecomment-8296141716"
  scope := "Arbitrary finite simple undirected targets, including empty targets. Tree tests on \
    `Fin n` range over every finite tree up to relabeling. The source's neighbor-only colors \
    and the retained colors used here give the same histogram equality; the shared round \
    maps witnessing this are proved in the color-refinement fixtures. Clause (iii), \
    fractional isomorphism, and the height and runtime bounds are not claimed."
