/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Brouwer.Contractible
import CslibFrontier.Foundations.Analysis.Brouwer.NoRetraction

/-!
# Collected results: Brouwer no-retraction theorem and topological consequences
-/

register_result "brouwer-no-retraction" where
  title := "No-retraction theorem for compact convex sets and closed balls, with sphere \
    non-contractibility and frontier-fixing surjectivity"
  topic := "topology"
  original := true
  sources := []
  theorems := [
    Cslib.Brouwer.not_exists_retraction_frontier,
    Cslib.Brouwer.not_exists_retraction_sphere
  ]
  corollaries := [
    Cslib.Brouwer.not_contractibleSpace_frontier,
    Cslib.Brouwer.not_contractibleSpace_sphere,
    Cslib.Brouwer.subset_image_of_eqOn_frontier
  ]
  review := .recorded
  reviewNote := "Classical topology theorems recorded with original := true and sources := [] \
    because no external reference source was consulted during formalization. Not yet reviewed by \
    a non-author."
  scope := "Formalizes the no-retraction theorem for any compact convex subset with nonempty \
    interior in a real normed space (deriving finite-dimensionality locally from compactness and \
    nonempty interior via ClosedBall compactness, Cslib.Brouwer.not_exists_retraction_frontier) \
    and for positive-radius closed balls in finite-dimensional real normed spaces \
    (Cslib.Brouwer.not_exists_retraction_sphere), reduced to \
    Cslib.Brouwer.exists_isFixedPt_of_isCompact_convex via the Minkowski gauge. Downstream \
    consequences in Brouwer/Contractible.lean establish non-contractibility of the frontier of a \
    compact convex set with nonempty interior (not_contractibleSpace_frontier) and of \
    positive-radius spheres (not_contractibleSpace_sphere), and show that any continuous map on a \
    compact (not necessarily convex) set fixing its frontier pointwise covers the set \
    (subset_image_of_eqOn_frontier)."
