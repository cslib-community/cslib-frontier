/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

import CslibFrontier.Foundations.Algebra.Group.IteratedPowEqOne
import CslibFrontier.Foundations.NumberTheory.Primality.StrongLiars
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Basic

/-!
# Witness extraction from iterated powers equal to one: checked instances

Checks for `CslibFrontier/Foundations/Algebra/Group/IteratedPowEqOne.lean`:

* Base-`k` extraction (`exists_pow_pow_ne_one_pow_eq_one`) and binary specialization
  (`exists_pow_two_pow_ne_one_sq_eq_one`) on noncommutative permutations (`Equiv.Perm (Fin 4)`),
  modular arithmetic (`ZMod 9`), and the `k = 0` boundary (`0 ^ 1 = 0`).
* Additive (`to_additive`) doubling and base-`3` variants
  (`exists_nsmul_pow_ne_zero_nsmul_eq_zero`, `exists_nsmul_two_pow_ne_zero_two_nsmul_eq_zero`).
* Downstream integration in `ZMod.isStrongLiar_of_prime`.
-/

namespace CslibFrontierTests.Foundations.Algebra.IteratedPowEqOne

/-- Noncommutative order-`4` permutation yields a nontrivial involution at `j < 2`. -/
example :
    let perm4 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
    perm4 ≠ 1 ∧ perm4 ^ (2 ^ 2) = 1 ∧
      ∃ j < 2, perm4 ^ (2 ^ j) ≠ 1 ∧ (perm4 ^ (2 ^ j)) ^ 2 = 1 := by
  intro perm4
  refine ⟨by decide, by decide, exists_pow_two_pow_ne_one_sq_eq_one (by decide) (by decide)⟩

/-- Base-`3` extraction on `ZMod 9` where `4 ^ 3 ≡ 1 (mod 9)` and `4 ≠ 1`. -/
example : ∃ j < 2, (4 : ZMod 9) ^ (3 ^ j) ≠ 1 ∧ ((4 : ZMod 9) ^ (3 ^ j)) ^ 3 = 1 :=
  exists_pow_pow_ne_one_pow_eq_one (k := 3) (by decide) (by decide)

/-- Boundary `k = 0`, `Δ = 1`: `x ^ (0 ^ 1) = x ^ 0 = 1` exhibits `j = 0`. -/
example : ∃ j < 1, (2 : ZMod 5) ^ (0 ^ j) ≠ 1 ∧ ((2 : ZMod 5) ^ (0 ^ j)) ^ 0 = 1 :=
  exists_pow_pow_ne_one_pow_eq_one (k := 0) (by decide) (by decide)

/-- Additive base-`3` witness extraction in `ZMod 9`. -/
example : ∃ j < 2, (3 ^ j) • (1 : ZMod 9) ≠ 0 ∧ 3 • ((3 ^ j) • (1 : ZMod 9)) = 0 :=
  exists_nsmul_pow_ne_zero_nsmul_eq_zero (k := 3) (by decide) (by decide)

/-- Additive binary doubling witness extraction in `ZMod 8`. -/
example : ∃ j < 3, (2 ^ j) • (1 : ZMod 8) ≠ 0 ∧ 2 • ((2 ^ j) • (1 : ZMod 8)) = 0 :=
  exists_nsmul_two_pow_ne_zero_two_nsmul_eq_zero (by decide) (by decide)

/-- Downstream caller: nonzero residues modulo prime `13` are strong liars. -/
example : ZMod.IsStrongLiar 13 5 :=
  @ZMod.isStrongLiar_of_prime 13 ⟨by decide⟩ 5 (by decide)

end CslibFrontierTests.Foundations.Algebra.IteratedPowEqOne
