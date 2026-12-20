/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BSS.HopcroftIncidenceLowerBound.IncidenceGeometry
public import CslibFrontier.Computability.BSS.HopcroftIncidenceLowerBound.SignCover
public import CslibFrontier.Computability.BSS.HopcroftIncidenceLowerBound.FixedLinesUpperBound
public import CslibFrontier.Computability.BSS.HopcroftIncidenceLowerBound.CircuitLowerBounds

/-!
# Point–Line and Point–Hyperplane Incidence Lower Bounds for Hopcroft's Problem and Range Searching

Umbrella module re-exporting the real planar and `d`-dimensional incidence geometry development
(built directly on `Cslib.Incidence` from
`CslibFrontier.Foundations.Combinatorics.Incidence.SzemerediTrotter`) and its consequences for
canonical `Cslib.BSS.OrdAlgTree`, `Cslib.Circuits.SumOfTerms`, and `Cslib.Circuits.Monotone` lower
bounds across four cohesive submodules:

* `CslibFrontier.Computability.BSS.HopcroftIncidenceLowerBound.IncidenceGeometry`:
  field-polymorphic planar lines (`AffineLine2`), threshold-free quantitative Beck Two-Extremes
  Theorem (`beck_two_extremes_r2`, [Beck1983]), Elekes rich-lattice tightness witnesses
  (`elekesRectPoints`, `elekesRectLines`, `elekesLattice_incidenceCount_eq`), all-field Reiman
  `K_{2,2}` bound and exact `AG(2, 47)` real-vs-finite-field barrier ([Reiman1958]),
  `d`-dimensional `AffineHyperplane`, pure-math `SatisfiesIncidenceBound`, unconditional `ℝ²`
  discharge from `szemerediTrotter_incidences_le`, and the biclique size dichotomy
  (`biclique_card_le_of_satisfiesIncidenceBound`).
* `CslibFrontier.Computability.BSS.HopcroftIncidenceLowerBound.SignCover`:
  canonical `Cslib.BSS.OrdAlgTree` Hopcroft interface (`HopcroftCoord`, `hopcroftInput`,
  `HasIncidence`, `ordTreeLeafPath`), Erickson ([Erickson1996], §3) unconditional `Ω(n^(4/3))`
  monochromatic sign-cover lower bound (`hopcroft_signCover_work_ge_elekes`), leaf-cover-certified
  `OrdAlgTree` wrapper (`SignCoverCertifiedOrdAlgTree`,
  `signCoverCertifiedOrdAlgTree_leafWork_ge_elekes`, `nonempty_signCoverCertifiedOrdAlgTree`;
  Erickson §4 Theorem 4.2 / Corollary 4.3 operational runtime extraction remains open), and
  `d`-dimensional `IncidenceBicliqueCover` transfer (`bicliqueCover_work_ge_of_incidenceBound`).
* `CslibFrontier.Computability.BSS.HopcroftIncidenceLowerBound.FixedLinesUpperBound`:
  explicit `O(n * (Nat.log 2 (m ^ 2 + m) + 1))` fixed-line `OrdAlgTree.depth` upper bound
  (`exists_fixedLines_ordAlgTree_depth_le`), separating monochromatic sign-cover work from
  fixed-line non-uniform `OrdAlgTree.depth`.
* `CslibFrontier.Computability.BSS.HopcroftIncidenceLowerBound.CircuitLowerBounds`:
  point-on-hyperplane and point-on-line incidence semigroup space–query tradeoffs on canonical
  `SumOfTerms.supportInterpretation` circuits
  (`hyperplaneSemigroupRange_tradeoff_of_incidenceBound`, `lineSemigroupRange_tradeoff_r2`,
  distinct from orthogonal range searching) and unbounded-depth AND-free `Monotone` OR-circuit
  lower bounds (`monotone_orCost_ge_of_k22Free`, `monotone_orCost_ge_incidence_sub_lines`,
  `monotone_orCost_ge_elekes`; [Nechiporuk1970]; [JuknaSergeev2013], §3.3, Theorem 3.9).

## Implementation notes

* Downstream callers importing `CslibFrontier.Computability.BSS.HopcroftIncidenceLowerBound` keep
  full access to the entire `Cslib.Incidence` surface, while new developments can import only the
  narrower submodule they depend on (for instance, `IncidenceGeometry` without `OrdAlgTree` or
  circuit dependencies).

## References

* [J. Beck, *On the lattice property of the plane and some problems of Dirac, Motzkin and Erdős in
  combinatorial geometry*][Beck1983].
* [B. Chazelle, *Lower bounds for orthogonal range searching: Part II. The arithmetic
  model*][Chazelle1990]; [B. Chazelle, *Lower bounds for off-line range searching*][Chazelle1997].
* [G. Elekes, *On the number of sums and products*][Elekes1997].
* [J. Erickson, *New lower bounds for Hopcroft's problem*][Erickson1996], §3.
* [S. Jukna and I. Sergeev, *Complexity of Linear Boolean Operators*][JuknaSergeev2013], §3.3
  (Theorem 3.9, pp. 32–33).
* [E. I. Nechiporuk, *On the Topological Principles of Self-Correction*][Nechiporuk1970].
* [I. Reiman, *Über ein Problem von K. Zarankiewicz*][Reiman1958].
* [L. A. Székely, *Crossing numbers and hard Erdős problems in discrete geometry*][Szekely1997].
* [E. Szemerédi and W. T. Trotter, *Extremal problems in discrete
  geometry*][SzemerediTrotter1983].
-/
