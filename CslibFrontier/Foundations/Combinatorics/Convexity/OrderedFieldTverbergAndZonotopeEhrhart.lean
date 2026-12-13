/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Convexity.OrderedFieldTverbergAndZonotopeEhrhart.TverbergKirchbergerRado
public import CslibFrontier.Foundations.Combinatorics.Convexity.OrderedFieldTverbergAndZonotopeEhrhart.EhrhartReciprocityAndPick

/-!
# Ordered-Field Discrete Convexity and Zonotope Ehrhart–Macdonald Reciprocity

Umbrella re-export module for our pure-Mathlib, strictly zero-`Real` (`assert_not_exists Real`)
formalization of two pillars of discrete convex geometry:

1. **All-Ordered-Field Discrete Convexity (`[Field K] [LinearOrder K] [IsStrictOrderedRing K]`,
   including `ℚ` and non-Archimedean ordered fields, with zero compactness and zero `sqrt`):**
   - `WolfeGramProjection`: indexed convex hulls, rational Gram-matrix affine projection, origin
     case of Wolfe's (1976) minimum squared-distance simplex theorem, strict hyperplane separation,
     and Kirchberger `d + 1` sharpness.
   - `TverbergKirchbergerRado`: Wolfe's theorem (`exists_simplex_min_sqDist`), Kirchberger's (1903)
     strict hyperplane separation theorem (`kirchberger_separation`), Bárány's (1982) Colorful
     Carathéodory theorem (`colorful_caratheodory`), Tverberg's theorem (1966/1981, via Sarkaria
     1992 and Bárány–Onn 1997, `tverberg_partition`) with strictly injective `(r - 1)(d + 1)`
     sharpness (`exists_injective_no_tverberg_partition`), and Rado's (1946) centerpoint theorem
     (`exists_rado_centerpoint`).
2. **Shephard–Stanley Zonotope Ehrhart Polynomial, Ehrhart–Macdonald Reciprocity, & 2D Pick:**
   - `FourierMotzkin`: computable rational Fourier–Motzkin feasibility engine, zonotope
     decidability, lattice-point enumerators, and 1D fiber interval bounds.
   - `MinorGcdAndUnimodular`: minor GCDs, `zonotopeEhrhartPoly`, `generatorRank`, `GL(d, ℤ)`
     invariance, and `2 × 2` Bézout unimodular vector reduction.
   - `LaplaceDeletionContraction`: Laplace expansion along a basis generator and polynomial/rank
     deletion–contraction identities.
   - `LatticeTriangleGeometry`: 2D minor-gcd formulas, quadratic zonogon Ehrhart evaluation, and
     lattice-triangle Cramer/segment/parallelogram-splitting counts.
   - `EhrhartReciprocityAndPick`: Shephard–Stanley zonotope Ehrhart theorem
     (`card_zonotopeLatticePts_eq_eval`), unimodular specialization
     (`card_zonotopeLatticePts_of_isUnimodular`), Ehrhart–Macdonald reciprocity
     (`card_zonotopeRelIntLatticePts_reciprocity`), and 2D Pick's theorem for zonogons
     (`pick_zonogon`) and lattice triangles (`pick_lattice_triangle`).

## References

* C. Carathéodory, *Über den Variabilitätsbereich der Koeffizienten von Potenzreihen*, Math. Ann.
  64:95–115, 1907.
* P. Kirchberger, *Über Tschebyschefsche Annäherungsmethoden*, Math. Ann. 57:509–540, 1903
  [Kirchberger1903].
* J. Radon, *Mengen konvexer Körper, die einen gemeinsamen Punkt enthalten*, Math. Ann.
  83:113–115, 1921.
* E. Helly, *Über Mengen konvexer Körper mit gemeinschaftlichen Punkten*, Jahresber. DMV
  32:175–176, 1923.
* R. Rado, *A theorem on general measure*, J. London Math. Soc. 21:291–300, 1946 [Rado1946].
* H. Tverberg, *A generalization of Radon's theorem*, J. London Math. Soc. 41:123–128, 1966
  [Tverberg1966]; H. Tverberg, *A generalization of Radon's theorem II*, Bull. Austral. Math. Soc.
  24(3):321–325, 1981 [Tverberg1981].
* P. Wolfe, *Finding the nearest point in a polytope*, Math. Programming 11:128–149, 1976
  [Wolfe1976].
* I. Bárány, *A generalization of Carathéodory's theorem*, Discrete Math. 40:141–152, 1982
  [Barany1982].
* K. S. Sarkaria, *Tverberg's theorem via number fields*, Israel J. Math. 79:317–320, 1992
  [Sarkaria1992].
* I. Bárány and S. Onn, *Colourful linear programming and its relatives*, Math. Oper. Res.
  22:550–567, 1997 [BaranyOnn1997].
* G. C. Shephard, *Combinatorial properties of associated zonotopes*, Canad. J. Math. 26:302–321,
  1974 [Shephard1974].
* R. P. Stanley, *A zonotope associated with graphical degree sequences*, in *Applied Geometry
  and Discrete Mathematics*, DIMACS Ser. Discrete Math. Theoret. Comput. Sci. 4:555–570, AMS,
  1991 [Stanley1991].
* I. G. Macdonald, *Polynomials associated with finite cell-complexes*, J. London Math. Soc. (2)
  4:181–192, 1971 [Macdonald1971].
* G. Pick, *Geometrisches zur Zahlenlehre*, Sitzungsber. Lotos Prag 19:311–319, 1899 [Pick1899].
-/
