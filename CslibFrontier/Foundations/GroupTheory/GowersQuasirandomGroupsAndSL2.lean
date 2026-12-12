/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.GroupTheory.GowersQuasirandom.Basic
public import CslibFrontier.Foundations.GroupTheory.GowersQuasirandom.Mixing
public import CslibFrontier.Foundations.GroupTheory.GowersQuasirandom.SL2
public import CslibFrontier.Foundations.GroupTheory.GowersQuasirandom.Alternating

/-!
# Gowers Quasirandom Groups, Rational Mixing, and Frobenius Bounds for `SL₂(F)` and `Aₙ`

This umbrella module re-exports the theory of quasirandom finite groups over algebraically closed
fields of characteristic zero, rational/integer Gowers mixing and Nikolov–Pyber triple-product
coverage, and universal Frobenius lower bounds for `SL₂(F)` and alternating groups `Aₙ`:

* `CslibFrontier.Foundations.GroupTheory.GowersQuasirandom.Basic`: augmentation space
  `groupAugSpace`, `IsQuasirandomGroup`, representation-theoretic equivalence, quotient
  preservation, permutation-action upper bounds, abelian collapse, and perfection.
* `CslibFrontier.Foundations.GroupTheory.GowersQuasirandom.Mixing`: rational Rayleigh–trace
  multiplicity bound, Gowers convolution `ℓ₂` and centered bilinear/triple mixing inequalities,
  product-free and expansion bounds, Nikolov–Pyber `A * B * C = univ`, and bipartite Cayley
  biclique-freeness.
* `CslibFrontier.Foundations.GroupTheory.GowersQuasirandom.SL2`: universal Frobenius lower bounds
  for `SL₂(F)` in odd characteristic and characteristic `2`, the projective-line Steinberg ceiling,
  and the universal `SL₂(F)` Nikolov–Pyber theorem.
* `CslibFrontier.Foundations.GroupTheory.GowersQuasirandom.Alternating`: uniform `(n - 2)`-
  quasirandomness of `Aₙ` (`n ≥ 5`), exactness at `n = 5` (`d(A₅) = 3`) via `Cslib.icosahedralRep`,
  and the standard `(n - 1)`-dimensional permutation ceiling.

## Main definitions

* `Cslib.GroupTheory.groupAugSpace`
* `Cslib.GroupTheory.IsQuasirandomGroup`
* `Cslib.GroupTheory.groupMean`
* `Cslib.GroupTheory.frobeniusSL2Bound`

## Main results

1. **Algebraic quasirandomness foundations:**
   * `Cslib.GroupTheory.finrank_groupAugSpace`
   * `Cslib.GroupTheory.isQuasirandomGroup_iff_forall_nontrivial_rep`
   * `Cslib.GroupTheory.IsQuasirandomGroup.of_surjective`
   * `Cslib.GroupTheory.IsQuasirandomGroup.le_card_sub_one_of_nontrivial_permRep`
   * `Cslib.GroupTheory.not_isQuasirandomGroup_two_of_commGroup`
   * `Cslib.GroupTheory.commutator_eq_top_of_isQuasirandomGroup_two`
2. **Rational/integer Gowers mixing, Nikolov–Pyber `A * B * C = univ`, and Cayley bicliques:**
   * `Cslib.GroupTheory.rayleigh_mul_le_trace_mul_of_eigenspace_finrank_ge`
   * `Cslib.GroupTheory.gowers_conv_l2_sq_le`
   * `Cslib.GroupTheory.gowers_bilinear_mixing_sq_le`
   * `Cslib.GroupTheory.gowers_triple_mixing_sq_le`
   * `Cslib.GroupTheory.gowers_card_mul_le_of_disjoint`
   * `Cslib.GroupTheory.gowers_productFree_card_le`
   * `Cslib.GroupTheory.gowers_card_mul_ge`
   * `Cslib.GroupTheory.nikolov_pyber_mul_triple_eq_univ_centered`
   * `Cslib.GroupTheory.nikolov_pyber_mul_triple_eq_univ`
   * `Cslib.GroupTheory.gowers_cayley_biclique_free`
3. **Universal Frobenius bounds for `SL₂(F)` and alternating groups `Aₙ`:**
   * `Cslib.GroupTheory.isQuasirandomGroup_sl2_odd`,
     `Cslib.GroupTheory.isQuasirandomGroup_sl2_charTwo`, `Cslib.GroupTheory.isQuasirandomGroup_sl2`,
     `Cslib.GroupTheory.not_isQuasirandomGroup_card_succ_sl2`, and
     `Cslib.GroupTheory.nikolov_pyber_sl2_eq_univ`
   * `Cslib.GroupTheory.isQuasirandomGroup_alternatingGroup`,
     `Cslib.GroupTheory.not_isQuasirandomGroup_four_alternatingGroup_five`, and
     `Cslib.GroupTheory.not_isQuasirandomGroup_alternatingGroup`

## Implementation notes

The public API keeps `Real` and `Complex` out of all public signatures and public imports,
isolating spectral, Pontryagin duality, and icosahedral representation dependencies inside private
imports of the respective submodules.
-/
