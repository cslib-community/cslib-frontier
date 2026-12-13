/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.RepresentationTheory.SchurMackeyBrauer.BurnsideBrauer -- shake: keep
public import CslibFrontier.Foundations.RepresentationTheory.SchurMackeyBrauer.DihedralQuaternionSeparation
public import CslibFrontier.Foundations.RepresentationTheory.SchurMackeyBrauer.FrobeniusDivisibility
public import CslibFrontier.Foundations.RepresentationTheory.SchurMackeyBrauer.FrobeniusMackey
public import CslibFrontier.Foundations.RepresentationTheory.SchurMackeyBrauer.FrobeniusSchur
public import CslibFrontier.Foundations.RepresentationTheory.SchurMackeyBrauer.SchurFirst
public import CslibFrontier.Foundations.RepresentationTheory.SchurMackeyBrauer.SchurSecond

/-!
# Schur Orthogonality, Frobenius Reciprocity, Mackey Theory, Frobenius–Schur, and Brauer

Umbrella re-export module for strictly zero-`Real` and zero-`Complex` representation theory of
finite groups built directly on Mathlib's `Representation`, `Representation.character`,
`Representation.IntertwiningMap`, `Representation.Equiv`, `Representation.IsIrreducible`,
`Representation.invariants`, `Representation.coindV` / `Representation.coind`, `ConjClasses`,
`LinearMap.IsSymm` / `LinearMap.IsAlt`, and `DihedralGroup 4` / `QuaternionGroup 2`.

## Main results

* `Cslib.RepresentationTheory.CharactersAndMackey.schur_matrix_coeff_and_first_orthogonality`,
  `Cslib.RepresentationTheory.CharactersAndMackey.exists_completeIrrepSystem`,
  `Cslib.RepresentationTheory.CharactersAndMackey.isIrreducible_iff`,
  `Cslib.RepresentationTheory.CharactersAndMackey.isIrreducible_of_equiv`,
  `Cslib.RepresentationTheory.CharactersAndMackey.intertwinerCongrEquiv`,
  `Cslib.RepresentationTheory.CharactersAndMackey.equivProdOfIsCompl`: Schur's (1905)
  matrix-coefficient and first character orthogonality relations, shared representation helpers,
  and existence of complete irrep systems (in `SchurMackeyBrauer.SchurFirst`).
* `Cslib.RepresentationTheory.CharactersAndMackey.schur_second_orthogonality_and_class_functions`,
  `CharactersAndMackey.nonempty_equiv_iff_character_eq_and_isIrreducible_iff`: `∑ d_i ^ 2 = |G|`,
  `r = Nat.card (ConjClasses G)`, column orthogonality, class-function Fourier expansion, and
  characteristic-zero character determination (in `SchurMackeyBrauer.SchurSecond`).
* `Cslib.RepresentationTheory.CharactersAndMackey.coind_finrank_and_character`,
  `Cslib.RepresentationTheory.CharactersAndMackey.frobenius_reciprocity_spec_and_charInner`,
  `Cslib.RepresentationTheory.CharactersAndMackey.mackey_double_coset_decomposition`,
  `Cslib.RepresentationTheory.CharactersAndMackey.mackey_irreducibility_iff`: characteristic-free
  Frobenius reciprocity, Mackey double-coset decomposition, and Mackey's irreducibility criterion
  (in `SchurMackeyBrauer.FrobeniusMackey`).
* `Cslib.RepresentationTheory.CharactersAndMackey.frobenius_irred_finrank_dvd_card`: central
  character integrality and Frobenius's (1896) divisibility `Module.finrank K V ∣ Fintype.card G`
  (in `SchurMackeyBrauer.FrobeniusDivisibility`).
* `Cslib.RepresentationTheory.CharactersAndMackey.frobenius_schur_indicator_and_involution_count`:
  Frobenius–Schur (1906) bilinear-form classification and involution count
  (in `SchurMackeyBrauer.FrobeniusSchur`).
* `Cslib.RepresentationTheory.CharactersAndMackey.dihedral8_vs_quat8_frobenius_schur_separation`:
  separation of `DihedralGroup 4` and `QuaternionGroup 2` by the Frobenius–Schur indicator despite
  identical character tables (in `SchurMackeyBrauer.DihedralQuaternionSeparation`).
* `Cslib.RepresentationTheory.CharactersAndMackey.burnside_brauer_faithful_tensor_power`:
  Burnside–Brauer (1911/1964) faithful tensor-power theorem via cyclotomic Galois conjugates and
  Ramanujan sums (in `SchurMackeyBrauer.BurnsideBrauer`).

## Implementation notes

* Every submodule maintains `assert_not_exists Real` and `assert_not_exists Complex`, keeping all
  results valid across characteristic `0` and coprime positive characteristics `p ∤ |G|` (and
  arbitrary characteristic, including modular `char K ∣ |G|`, for Frobenius reciprocity and
  Mackey's double-coset decomposition).

## References

* G. Frobenius, *Über Gruppencharaktere*, Sitzungsber. Preuss. Akad. Wiss. Berlin (1896)
* G. Frobenius, *Über Relationen zwischen den Charakteren einer Gruppe und denen ihrer
  Untergruppen*, Sitzungsber. Preuss. Akad. Wiss. Berlin (1898)
* I. Schur, *Neue Begründung der Theorie der Gruppencharaktere*, Sitzungsber. Preuss. Akad.
  Wiss. Berlin (1905)
* G. Frobenius, I. Schur, *Über die reellen Darstellungen der endlichen Gruppen*, Sitzungsber.
  Preuss. Akad. Wiss. Berlin (1906)
* W. Burnside, *Theory of Groups of Finite Order*, 2nd ed., Cambridge Univ. Press (1911)
* G. W. Mackey, *On induced representations of groups*, Amer. J. Math. 73 (1951)
* R. Brauer, *A note on theorems of Burnside and Blichfeldt*, Proc. Amer. Math. Soc. 15 (1964)
-/

public section

assert_not_exists Real
assert_not_exists Complex
