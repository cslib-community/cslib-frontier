/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.GroupTheory.SymplecticBruhat.DarbouxNormalForm
public import CslibFrontier.Foundations.GroupTheory.SymplecticBruhat.GLBorelWeyl
public import CslibFrontier.Foundations.GroupTheory.SymplecticBruhat.GLBruhatBNPair
public import CslibFrontier.Foundations.GroupTheory.SymplecticBruhat.GLSchubertCells
public import CslibFrontier.Foundations.GroupTheory.SymplecticBruhat.IwasawaPSL
public import CslibFrontier.Foundations.GroupTheory.SymplecticBruhat.ProjSpSimplicity
public import CslibFrontier.Foundations.GroupTheory.SymplecticBruhat.Sp4ZMod2
public import CslibFrontier.Foundations.GroupTheory.SymplecticBruhat.SymplecticBasic
public import CslibFrontier.Foundations.GroupTheory.SymplecticBruhat.SymplecticGroup
public import CslibFrontier.Foundations.GroupTheory.SymplecticBruhat.TitsBNPair
public import CslibFrontier.Init

/-!
# Symplectic Groups, Iwasawa Simplicity of `PSL_n` and `PSp_{2m}`, and Tits BN-Pairs / Bruhat Cells

Umbrella module re-exporting the zero-`Real`, zero-`Complex`, and zero-`noncomputable`
classical-group and building-theory development over arbitrary fields `K` (including
characteristic `2`):

## Submodule layout

* `SymplecticBruhat.SymplecticBasic`: alternating matrices `IsAlternatingMat`, Darboux form
  `darbouxSympForm`, symplectic group `SympMatGroup`, Cartan–Liouville `isSympMatrix_det_eq_one`,
  and symplectic transvections `sympTransvec`.
* `SymplecticBruhat.DarbouxNormalForm`: Darboux's alternating-matrix normal form over every field
  `K` (`darboux_alternating_normal_form`, `isUnit_iff_congr_darbouxSympForm`,
  `even_of_isUnit_isAlternatingMat`).
* `SymplecticBruhat.SymplecticGroup`: Dieudonné transvection generation
  (`sympMatGroup_eq_closure_transvec`), transitivity on nonzero vectors, exact center `{±1}`
  (`mem_center_sympMatGroup_iff`), and Dickson's finite-field order formula (`sympMatGroup_card`).
* `SymplecticBruhat.Sp4ZMod2`: Dickson's exceptional isomorphism
  `sympMatGroup_two_zmod2_mulEquiv_perm6 : Sp_4(𝔽_2) ≃* S_6`, derived subgroup `≃* A_6`, and
  non-simplicity of `Sp_4(𝔽_2)`.
* `SymplecticBruhat.IwasawaPSL`: Iwasawa's primitive-action simplicity criterion
  (`iwasawa_primitive_simplicity`), all-field simplicity of `ProjSL n K` (`3 ≤ n`), finite-field
  cardinalities, and Klein's simple group `ProjSL 3 (ZMod 2)` of order `168`.
* `SymplecticBruhat.ProjSpSimplicity`: all-field simplicity and perfectness dichotomy for
  `ProjSp m K` (`2 ≤ m`), finite-field order formula, and `ProjSp 3 (ZMod 2)` of order
  `1,451,520`.
* `SymplecticBruhat.TitsBNPair`: abstract Tits `(B, N)`-pair axioms (`IsTitsBNPair`), unique
  Bruhat double-coset decomposition (`titsBNPair_bruhat_existsUnique`), and standard parabolic
  lattice order-isomorphism (`titsStandardParabolicOrderIso`, `natCard_titsStandardParabolic`).
* `SymplecticBruhat.GLBorelWeyl`: permutation units `glPermUnit`, Borel subgroup `glBorelSubgroup`,
  monomial subgroup `glMonomialSubgroup`, and computable Weyl group isomorphism `glWeylMulEquiv`.
* `SymplecticBruhat.GLBruhatBNPair`: Bruhat Gaussian elimination (`gl_exists_bruhat`), Tits
  `(B, N)`-pair on `GL_n(K)` (`gl_isTitsBNPair`), unique Bruhat cells
  (`gl_bruhatCell_existsUnique`), and `2 ^ (n - 1)` standard parabolics
  (`gl_standardParabolic_card`).
* `SymplecticBruhat.GLSchubertCells`: unique Schubert normal form
  (`gl_schubert_normal_form_existsUnique`), finite-field Bruhat cell and Borel cardinalities
  (`card_glBruhatCell`, `card_glBorelSubgroup`), and Mahonian flag Poincaré factorization
  (`flag_poincare_factorization`).

## Implementation notes

The development is split along clean mathematical boundaries into ten cohesive submodules under
`CslibFrontier/Foundations/GroupTheory/SymplecticBruhat/`. The `TitsBNPair` and `GL_*` Bruhat
modules are decoupled from the symplectic modules.
-/

assert_not_exists Real
assert_not_exists Complex
