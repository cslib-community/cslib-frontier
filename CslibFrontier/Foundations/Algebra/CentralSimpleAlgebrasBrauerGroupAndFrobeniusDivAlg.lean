/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.CentralSimpleAlgebras.Wedderburn
public import CslibFrontier.Foundations.Algebra.CentralSimpleAlgebras.DoubleCentralizer
public import CslibFrontier.Foundations.Algebra.CentralSimpleAlgebras.BrauerGroup
public import CslibFrontier.Foundations.Algebra.CentralSimpleAlgebras.QuaternionAlbert
public import CslibFrontier.Foundations.Algebra.CentralSimpleAlgebras.Frobenius

/-!
# Central Simple Algebras, the Brauer Group, Albert Biquaternions, and Frobenius Classification

Umbrella re-export module for the strictly zero-`Real` and zero-`Complex` theory of
finite-dimensional central simple algebras over an arbitrary field `K`, organized into five
focused submodules under `CslibFrontier.Foundations.Algebra.CentralSimpleAlgebras`:

* `CentralSimpleAlgebras.Wedderburn`: `IsDivisionRingProp`, Wedderburn's (1907) structure and
  uniqueness theorems (`wedderburn_csa_structure`, `wedderburn_matrix_divAlg_unique`),
  all-characteristic Azumaya–Bourbaki tensor product simplicity and centrality
  (`isSimpleRing_tensorProduct`, `isCentral_tensorProduct`), and the field Azumaya equivalence
  (`isAzumaya_iff_isCentralSimple`).
* `CentralSimpleAlgebras.DoubleCentralizer`: Noether–Brauer–Artin Double Centralizer Theorem
  (`csa_double_centralizer`), `csaDegree`, maximal subfields
  (`csa_exists_maximal_subfield_eq_degree`), square dimension (`csa_finrank_eq_sq`), and
  all-characteristic maximal-subfield splitting (`csa_divAlg_split_of_subfield`).
* `CentralSimpleAlgebras.BrauerGroup`: R. Brauer's (1929) `CommGroup` structure on Mathlib's
  `BrauerGroup.{u, u} K` (`brauerClass`, `instCommGroupBrauerGroup`,
  `brauerGroup_ops_and_eq_one_iff`) and triviality over algebraically closed and finite fields
  (`instSubsingletonBrauerGroupOfIsAlgClosed`, `instSubsingletonBrauerGroupOfFinite`).
* `CentralSimpleAlgebras.QuaternionAlbert`: generalized quaternion algebras `ℍ[K,a,b]`
  (`quaternionAlgebra_csa_and_norm_mul`, `quaternionAlgebra_char_two_comm`,
  `quaternionAlgebra_four_way_dichotomy`, `quaternionAlgebra_brauer_two_torsion_and_bilinear`,
  `hamiltonRatQuat_brauer_ne_one`) and A. A. Albert's (1932) 6-variable biquaternion division
  criterion (`albertBiquatForm`, `albert_biquaternion_division_iff`).
* `CentralSimpleAlgebras.Frobenius`: real-closed generalization of F. G. Frobenius's (1878)
  division-algebra classification (`instFactNotSqNegOne`,
  `frobenius_real_closed_div_alg_classification`) and exact real-closed Brauer group
  `BrauerGroup.{u, u} R ≃* Multiplicative (ZMod 2)` (`brauerGroupRealClosedMulEquiv`,
  `brauerGroupRealClosedMulEquiv_apply`).

## Main definitions

* `Cslib.Algebra.BrauerAndCentralSimple.IsDivisionRingProp`, `csaDegree`.
* `Cslib.Algebra.BrauerAndCentralSimple.brauerClass`, `instCommGroupBrauerGroup`.
* `Cslib.Algebra.BrauerAndCentralSimple.albertBiquatForm`.
* `Cslib.Algebra.BrauerAndCentralSimple.instFactNotSqNegOne`, `brauerGroupRealClosedMulEquiv`.

## Main results

* `Cslib.Algebra.BrauerAndCentralSimple.wedderburn_csa_structure`,
  `wedderburn_matrix_divAlg_unique`, `isSimpleRing_tensorProduct`, `isCentral_tensorProduct`,
  `isAzumaya_iff_isCentralSimple`, `csa_double_centralizer`, `csa_finrank_eq_sq`,
  `csa_exists_maximal_subfield_eq_degree`, `csa_divAlg_split_of_subfield`.
* `Cslib.Algebra.BrauerAndCentralSimple.brauerGroup_ops_and_eq_one_iff`,
  `instSubsingletonBrauerGroupOfIsAlgClosed`, `instSubsingletonBrauerGroupOfFinite`.
* `Cslib.Algebra.BrauerAndCentralSimple.quaternionAlgebra_csa_and_norm_mul`,
  `quaternionAlgebra_char_two_comm`, `quaternionAlgebra_four_way_dichotomy`,
  `quaternionAlgebra_brauer_two_torsion_and_bilinear`, `hamiltonRatQuat_brauer_ne_one`,
  `albert_biquaternion_division_iff`.
* `Cslib.Algebra.BrauerAndCentralSimple.frobenius_real_closed_div_alg_classification`,
  `brauerGroupRealClosedMulEquiv_apply`.

## Implementation notes

* All public declarations live in namespace `Cslib.Algebra.BrauerAndCentralSimple`, so existing
  clients importing this umbrella module continue to resolve every name unchanged while new
  clients may import any individual submodule directly with minimal transitive dependencies.

## References

* F. G. Frobenius, *Über lineare Substitutionen und bilineare Formen*, *J. Reine Angew. Math.* 84
  (1878), §14 ("Complexe Zahlen"), pp. 59–63, DOI `10.1515/crelle-1878-18788403` (collected edition
  pp. 401–405)
-/

assert_not_exists Real
assert_not_exists Complex
