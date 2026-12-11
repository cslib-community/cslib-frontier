/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.PBWGrassmann.FreeLieMonomials
public import CslibFrontier.Foundations.Algebra.PBWGrassmann.PBWEnvelopingAlgebra
public import CslibFrontier.Foundations.Algebra.PBWGrassmann.PBWUniversalAndFiltration
public import CslibFrontier.Foundations.Algebra.PBWGrassmann.GrassmannPlucker

/-!
# The Poincaré–Birkhoff–Witt Theorem and Grassmann–Plücker Quadratic Relations

Umbrella module re-exporting the strictly computable (`0 noncomputable`), zero-`Real`, and
zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`) formalization of the
Poincaré–Birkhoff–Witt theorem for finite-rank free `R`-Lie algebras and the
Grassmann–Sylvester–Plücker quadratic decomposability theory across four focused submodules:

## Main results

* `CslibFrontier/Foundations/Algebra/PBWGrassmann/FreeLieMonomials.lean`: characteristic-free Lie
  structure constants `FreeLieStruct R d`, `IsLieBracket`, `FreeLieStruct.ofLinearEquiv`, ordered
  PBW monomials `PBWMonomial d` with graded (`Nat.choose (d + k - 1) k`) and filtered
  (`Nat.choose (d + k) k`) binomial cardinalities, and Humphreys's bounded-degree straightening
  action `PBWAction.rhoMon`.
* `CslibFrontier/Foundations/Algebra/PBWGrassmann/PBWEnvelopingAlgebra.lean`: computable universal
  enveloping `R`-algebra `PBWEnvAlg L`, associative unital `Ring` and `Algebra R` instances,
  free-module extension `pbwLinearLift`, unconditional injectivity of `pbwEmbed L`, and computable
  ordered-monomial basis `pbwBasis` (`exists_pbwBasis` over arbitrary `[CommRing R]`).
* `CslibFrontier/Foundations/Algebra/PBWGrassmann/PBWUniversalAndFiltration.lean`: `∃!` universal
  property `pbwEnvAlg_universal`, computable `R`-algebra isomorphism `universalEnvelopingEquivPBW`
  with Mathlib's `UniversalEnvelopingAlgebra R L`, unconditional injectivity of
  `UniversalEnvelopingAlgebra.ι R`, ordered-monomial basis `universalEnvelopingPBWBasis`, filtered
  and graded free isomorphisms, commutator degree drop, and concrete `3`-D Heisenberg and `sl_2(R)`
  (with universal integral Casimir centrality) realizations.
* `CslibFrontier/Foundations/Algebra/PBWGrassmann/GrassmannPlucker.lean`: universal all-`CommRing`
  odd-size alternating determinant vanishing (`altMatrix_odd_det_eq_zero`), Sylvester–Plücker
  quadratic exchange (`sylvester_pluecker_exchange`), complete all-field two-way decomposability
  (`grassmann_pluecker_decomposable_iff`), unconditional `GL_k` covariance and projective `∃!`
  uniqueness (`grassmann_pluecker_gl_unique`), and Klein's `G(2, 4)` quadric (`kleinQuadric`,
  `klein_quadric_g24_minor_identity`, `klein_quadric_g24_decomposable_iff`).

## Implementation notes

* All submodules preserve the `Cslib.Algebra.PBWAndGrassmannPlucker` namespace and enforce
  `assert_not_exists Real` and `assert_not_exists Complex`.
* Downstream clients may import either this umbrella module or an individual submodule under
  `CslibFrontier.Foundations.Algebra.PBWGrassmann`.
-/

public section

assert_not_exists Real
assert_not_exists Complex
