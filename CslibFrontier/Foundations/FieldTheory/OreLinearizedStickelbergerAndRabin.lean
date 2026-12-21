/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.FieldTheory.OreStickelbergerRabin.DiscriminantAndFactors
public import CslibFrontier.Foundations.FieldTheory.OreStickelbergerRabin.GaussRabin
public import CslibFrontier.Foundations.FieldTheory.OreStickelbergerRabin.MooreAndLinearized
public import CslibFrontier.Foundations.FieldTheory.OreStickelbergerRabin.NormalBasis
public import CslibFrontier.Foundations.FieldTheory.OreStickelbergerRabin.StickelbergerSwan
public import CslibFrontier.Foundations.FieldTheory.OreStickelbergerRabin.TrinomialDiscriminant

/-!
# Moore Determinants, Ore `q`-Linearized Polynomials, Normal Bases, Rabin, and Stickelberger–Swan

Umbrella module re-exporting the strictly zero-`Real` and zero-`Complex` pure-Mathlib
formalization of finite-field polynomial algebra under
`CslibFrontier.Foundations.FieldTheory.OreStickelbergerRabin`:

* `OreStickelbergerRabin.MooreAndLinearized`: E. H. Moore's (1896) general all-`q` Moore
  determinant and `F`-linear independence criterion (`oreMooreMatrix`, `det_oreMooreMatrix`,
  `linearIndependent_iff_det_oreMooreMatrix_ne_zero`) and Ø. Ore's (1933) `q`-linearized
  subspace-vanishing and affine-coset polynomials (`subspaceVanishingPoly`,
  `subspaceVanishingPoly_spec`, `eval_subspaceVanishingPoly_linear`,
  `prod_sub_affineCoset_eq_subspaceVanishingPoly`, `card_image_eval_subspaceVanishingPoly`)
  [Ore1933].
* `OreStickelbergerRabin.NormalBasis`: K. Hensel (1888) and Ø. Ore's (1933/1934) polynomial Euler
  totient `Φ_q` and exact finite-field normal-basis enumeration (`polyEulerTotient`,
  `polyEulerTotient_irred_pow`, `polyEulerTotient_mul_coprime`,
  `card_normalBasisElems_eq_polyEulerTotient`, `card_normalBasisElems_char_pow`)
  [Ore1933], [LidlNiederreiter1997].
* `OreStickelbergerRabin.GaussRabin`: C. F. Gauss (1801) and R. Dedekind's (1857) Möbius
  irreducible-polynomial count and M. O. Rabin's (1980) irreducibility criterion
  (`monicIrredOfDeg`, `X_pow_card_pow_sub_X_eq_prod`,
  `mul_card_monicIrredOfDeg_eq_sum_moebius`, `rabin_irreducible_iff`) [Rabin1980b],
  [LidlNiederreiter1997].
* `OreStickelbergerRabin.DiscriminantAndFactors`: monic discriminant multiplicativity
  (`discr_mul_of_monic`), distinct monic irreducible factor counting (`monicIrredFactorCount`),
  and squarefree monic factorization (`MonicIrredFactorSpec`) [Swan1962].
* `OreStickelbergerRabin.TrinomialDiscriminant`: R. G. Swan's (1962) all-`CommRing` trinomial
  discriminant formulas (`discr_trinomial_general`, `discr_trinomial`), computable parity
  classifier (`swanSquarefreeEvenFactors`), and binary trinomial `mod 8` discriminant evaluations
  [Swan1962].
* `OreStickelbergerRabin.StickelbergerSwan`: L. Stickelberger's (1897) odd-`q` discriminant parity
  theorem (`stickelberger_parity_iff`), L. Carlitz's (1953) characteristic-`2` `mod 8` parity
  theorem (`carlitz_stickelberger_mod_eight`), and Swan's binary trinomial parity and `8 ∣ n`
  reducibility theorems (`swan_zmod_two_trinomial_iff`,
  `swan_not_irreducible_trinomial_of_eight_dvd`) [Swan1962].

## Implementation notes

Each pillar lives in its own cohesive submodule under `OreStickelbergerRabin/`, forming an acyclic
import DAG rooted at `MooreAndLinearized`. All public declarations remain in
`Cslib.FieldTheory.OreStickelberger` with unchanged signatures for downstream callers, and all four
Swan-1962 parity theorems share the single defining module `StickelbergerSwan`.

## References

* [O. Ore, *On a Special Class of Polynomials*][Ore1933].
* [R. Lidl, H. Niederreiter, *Finite Fields*][LidlNiederreiter1997].
* [M. O. Rabin, *Probabilistic Algorithms in Finite Fields*][Rabin1980b].
* [R. G. Swan, *Factorization of polynomials over finite fields*][Swan1962].
-/
