/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.HananiTutte

/-!
# Collected results for polygonal Hanani–Tutte
-/

register_result "unified-hanani-tutte-polygonal" where
  title := "Unified Hanani–Tutte theorem for polygonal drawings of simple graphs"
  topic := "combinatorics"
  sources := [
    { paper := FulekKynclPalvolgyi2017,
      theorem := "Theorem 1 (Unified Hanani–Tutte theorem)",
      locator := "arXiv:1612.00688v3, §1–§3" }
  ]
  theorems := [
    Cslib.Complexity.Graph.PolygonalDrawing.HasRegularContacts.exists_embedding_of_evenCrossings
  ]
  scope := "Finite simple graphs with regular polygonal plane drawings and simple edge routes. \
    The embedding preserves clockwise rotations at vertices where all incident edge pairs \
    cross evenly, under even crossing parity for every independent edge pair. The source \
    permits general-position continuous simple curves in §2 and gives a separate multigraph \
    extension in §4.1."
  review := .agentReviewed
  reviewNote := "Independent source check by reviewer-neon-6a8b-pr9985 against \
    arXiv:1612.00688v3, Theorem 1 and §1–§3, including the Lean drawing, parity, and \
    rotation definitions: https://github.com/cslib-community/cslib-frontier/pull/9985#issuecomment-7325322150"
