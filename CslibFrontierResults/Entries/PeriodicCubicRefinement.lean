/-
Copyright (c) 2027 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Geometry.Orthogonal.PeriodicSubdivisionLocality

/-! # Cubic refinement of periodic polygonal drawings -/

register_result "periodic-polygonal-cubic-refinement" where
  title := "Cubic orthogonal refinement of planar local periodic polygonal drawings"
  topic := "computational geometry"
  sources := [
    { paper := Tromino2025, theorem := "polygonal_cubic_refinement (Lean companion Theorem 2.2)",
      locator := "edemaine/lean-trominoes, commit 96661a4d0aec857da619478f5f6ac0e3b4011f9c, \
        LeanTrominoes/Graphs/Drawings/Grid/PeriodicGridDrawingCubicRefinementTheorem.lean, \
        lines 17–28" }
  ]
  theorems := [Cslib.Orthogonal.PeriodicDrawing.polygonal_cubic_refinement]
  scope := "One or two periods on a well-formed finite graph presentation with maximum degree \
    four. Locality includes the graph's edge offsets and containment of each continuous route \
    in its endpoint cells. The output is planar, local, and orthogonal on the same graph, with \
    period at most 84480·M³. The period and vertex coordinates scale by (16·M+32)(160·M+1600), \
    preserving rational vertex placements. Loops and bends on periodic seams are included. \
    The bound is the companion's cubic bound. Lemma 2.2 of arXiv v1 states a quadratic bound."
