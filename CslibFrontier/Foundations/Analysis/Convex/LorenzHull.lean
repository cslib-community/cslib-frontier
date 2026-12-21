/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Convex.LorenzHull.Inscribed
public import CslibFrontier.Foundations.Analysis.Convex.LorenzHull.PolygonGeometry
public import CslibFrontier.Foundations.Analysis.Convex.LorenzHull.Projection
public import CslibFrontier.Foundations.Analysis.Convex.LorenzHull.ScoreRegularity

/-!
# Probability Lorenz Hulls, Lorenz Products, Inscribed Polygons, and Score-Regularity Descent

Umbrella module re-exporting the general geometric, algebraic, and potential-descent foundations
for probability Lorenz polygons and coordinate-wise Lorenz products from Steinberger and Zhang
([SteinbergerZhang2026], Sections 2, 3, 5, 8, and 9, pp. 2–7):

* `LorenzHull.Basic`: probability Lorenz polygons (`LorenzPolygon`), Minkowski-sum hulls,
  nonexpansive Euclidean projections, Farkas support-function containment in error boxes,
  distribution Lorenz hulls (`distLorenzPolygon`), coordinate-wise Lorenz products (`lorenzProd`,
  `lorenzProdList`), polygon factorization (Lemma 2, p. 3), and error-box stability (Lemma 7, p. 7).
* `LorenzHull.Inscribed`: shared nonzero-generator slope sorting and small inscribed Lorenz
  polygon approximation (Lemma 3, p. 4).
* `LorenzHull.GridHalfplane`: affine half-planes, region representations, and exact small-integer
  grid half-plane representation with coefficients bounded by `6 * m ^ 2` (Lemma 4, p. 5).
* `LorenzHull.PolygonGeometry`: strict-slope generator coalescing, cyclic boundary geometry,
  boundary uniqueness, and normal-cone characterization.
* `LorenzHull.Projection`: piecewise-affine Euclidean projection coefficients with at most
  `6 * L.gens.length` regions of at most `4` affine half-planes (Lemma 4, pp. 4–5).
* `LorenzHull.ScoreRegularity`: quadratic potential-descent grid-score regularity with an explicit
  update trace of length `< m ^ 2` and `errBox (4 / m)` hull domination (Lemma 6, pp. 6–7).

## References

* [J. Steinberger and Z. Zhang, *Products of Distinguisher Hulls*][SteinbergerZhang2026],
  arXiv:2611.26169v2 [cs.CC], 22 November 2026, Sections 2, 3, 5, 8, and 9, pp. 2–7.
-/
