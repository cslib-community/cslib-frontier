/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.FieldTheory.AbelRuffiniGalois.DedekindFrobenius
public import CslibFrontier.Foundations.FieldTheory.AbelRuffiniGalois.KummerAndArtinSchreier
public import CslibFrontier.Foundations.FieldTheory.AbelRuffiniGalois.Quintics
public import CslibFrontier.Foundations.FieldTheory.AbelRuffiniGalois.RadicalSolvability

/-!
# Hilbert 90, Kummer & Artin–Schreier Extensions, Dedekind Lift, and Zero-`Real` Abel–Ruffini

Umbrella module re-exporting the strictly zero-`Real` and zero-`Complex` algebraic Galois theory
development under `CslibFrontier/Foundations/FieldTheory/AbelRuffiniGalois/`:

* `CslibFrontier.Foundations.FieldTheory.AbelRuffiniGalois.KummerAndArtinSchreier`: cyclic
  multiplicative and additive Hilbert–Noether Theorem 90 (`hilbert_theorem_90_mul_iff`,
  `hilbert_theorem_90_add_iff`), Kummer cyclic extension classification (`kummer_cyclic_dvd_iff`,
  `kummer_prime_irred_and_cyclic_iff`), and characteristic-`p` Artin–Schreier theory
  (`artinSchreierPoly`, `artinSchreierPoly_dichotomy`, `artin_schreier_cyclic_iff`).
* `CslibFrontier.Foundations.FieldTheory.AbelRuffiniGalois.RadicalSolvability`: explicit finite
  radical towers (`IsRadicalIntermediate`, `IsSolvableByRadicals`), all-characteristic forward
  solvability (`isSolvable_gal_of_radical`), Galois's characteristic-`0` radical-solvability
  criterion (`galois_solvableByRadicals_iff`), and Cardano–Ferrari–Lagrange solvability for
  `natDegree ≤ 4` (`isSolvableByRadicals_of_natDegree_le_four`).
* `CslibFrontier.Foundations.FieldTheory.AbelRuffiniGalois.DedekindFrobenius`: Dedekind–van der
  Waerden's `mod p` Frobenius cycle-type theorem (`dedekind_mod_prime_cycleType`) for monic
  integer polynomials unramified at `p`.
* `CslibFrontier.Foundations.FieldTheory.AbelRuffiniGalois.Quintics`: purely algebraic
  unsolvability of `X ^ 5 - X - 1` (`quinticIntPoly`, `quinticPoly`,
  `abel_ruffini_quinticPoly_unsolvable`) and the solvable non-abelian `FrobeniusGroup20` contrast
  `X ^ 5 - 2` (`solvableQuinticPoly`, `solvableQuinticPoly_solvable_and_f20`).

## Implementation notes

Each submodule independently asserts `assert_not_exists Real` and `assert_not_exists Complex`
and exposes its main theorems in the `Cslib.FieldTheory.AbelRuffiniAndGalois` namespace.
-/
