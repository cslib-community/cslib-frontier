/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.FieldTheory.OreLinearizedStickelbergerAndRabin
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Ring

/-!
# Tests for Rabin Irreducibility and Computable Swan Trinomial Parity

Positive and negative witnesses for Rabin's irreducibility test (`rabin_irreducible_iff`),
computable evaluation of `swanSquarefreeEvenFactors`, and a zero-axiom guard for
`swanSquarefreeEvenFactors`.
-/

assert_not_exists Real
assert_not_exists Complex

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.FieldTheory.OreLinearizedStickelbergerAndRabin

open Cslib.FieldTheory.OreStickelberger

/-! ### 1. Rabin's irreducibility test: positive and negative witnesses over `ZMod 2` -/

example : Irreducible ((Polynomial.X : Polynomial (ZMod 2)) ^ 3 + Polynomial.X + 1) ∧
    ¬ Irreducible ((Polynomial.X : Polynomial (ZMod 2)) ^ 5 + Polynomial.X + 1) := by
  have h2 : (2 : Polynomial (ZMod 2)) = 0 := by
    rw [← map_ofNat Polynomial.C 2, show (2 : ZMod 2) = 0 by decide, map_zero]
  constructor
  · have hdeg : ((Polynomial.X : Polynomial (ZMod 2)) ^ 3 + Polynomial.X + 1).natDegree = 3 := by
      compute_degree!
    rw [rabin_irreducible_iff (ZMod 2), hdeg, ZMod.card]
    refine ⟨by decide, ?_, ?_⟩
    · refine ⟨Polynomial.X ^ 5 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X, ?_⟩
      have hid : ((Polynomial.X : Polynomial (ZMod 2)) ^ 3 + Polynomial.X + 1) *
          (Polynomial.X ^ 5 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X) -
          (Polynomial.X ^ 2 ^ 3 - Polynomial.X) =
          2 * (Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 3 +
            Polynomial.X ^ 2 + Polynomial.X) := by ring
      rw [h2, zero_mul] at hid
      exact (sub_eq_zero.mp hid).symm
    · intro p hp
      have hp3 : p = 3 := by
        rw [Nat.prime_three.primeFactors, Finset.mem_singleton] at hp
        exact hp
      subst hp3
      refine ⟨1, Polynomial.X + 1, ?_⟩
      rw [show 3 / 3 = 1 by decide, pow_one]
      have hid : (1 : Polynomial (ZMod 2)) *
            ((Polynomial.X : Polynomial (ZMod 2)) ^ 3 + Polynomial.X + 1) +
          (Polynomial.X + 1) * (Polynomial.X ^ 2 - Polynomial.X) - 1 =
          2 * Polynomial.X ^ 3 := by ring
      rw [h2, zero_mul] at hid
      exact sub_eq_zero.mp hid
  · intro hirr
    have hfac : ((Polynomial.X : Polynomial (ZMod 2)) ^ 5 + Polynomial.X + 1) =
        (Polynomial.X ^ 2 + Polynomial.X + 1) * (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1) := by
      have hid : ((Polynomial.X : Polynomial (ZMod 2)) ^ 2 + Polynomial.X + 1) *
          (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1) -
          (Polynomial.X ^ 5 + Polynomial.X + 1) =
          2 * (Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2) := by ring
      rw [h2, zero_mul] at hid
      exact (sub_eq_zero.mp hid).symm
    rcases hirr.isUnit_or_isUnit hfac with hu | hu
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have h2d : ((Polynomial.X : Polynomial (ZMod 2)) ^ 2 + Polynomial.X + 1).natDegree = 2 := by
        compute_degree!
      omega
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have h3d : ((Polynomial.X : Polynomial (ZMod 2)) ^ 3 + Polynomial.X ^ 2 + 1).natDegree = 3 :=
        by compute_degree!
      omega

/-! ### 2. Computable Swan trinomial parity and failing squarefree/irreducible witnesses -/

example :
    swanSquarefreeEvenFactors 4 2 = false ∧
    swanSquarefreeEvenFactors 6 1 = false ∧
    swanSquarefreeEvenFactors 8 3 = true ∧
    swanSquarefreeEvenFactors 5 1 = true ∧
    swanSquarefreeEvenFactors 7 1 = false ∧
    swanSquarefreeEvenFactors 9 1 = false ∧
    swanSquarefreeEvenFactors 9 3 = true := by
  decide

example :
    ¬ Squarefree ((Polynomial.X : Polynomial (ZMod 2)) ^ 4 + Polynomial.X ^ 2 + 1) ∧
    monicIrredFactorCount (ZMod 2)
      ((Polynomial.X : Polynomial (ZMod 2)) ^ 8 + Polynomial.X ^ 3 + 1) %
      2 = 0 := by
  refine ⟨?_, ?_⟩
  · exact mt (swan_zmod_two_trinomial_iff (n := 4) (k := 2) (by decide) (by decide)).left.mp
      (by decide)
  · exact ((swan_zmod_two_trinomial_iff (n := 8) (k := 3) (by decide) (by decide)).right
      (by decide)).mpr (by decide)

example :
    ¬ Irreducible ((Polynomial.X : Polynomial (ZMod 2)) ^ 8 + Polynomial.X ^ 3 + 1) ∧
    ¬ Irreducible ((Polynomial.X : Polynomial (ZMod 2)) ^ 16 + Polynomial.X ^ 5 + 1) :=
  ⟨swan_not_irreducible_trinomial_of_eight_dvd (by decide) (by decide) (by decide),
    swan_not_irreducible_trinomial_of_eight_dvd (by decide) (by decide) (by decide)⟩

/-! ### 3. Zero-axiom guard for computable `swanSquarefreeEvenFactors` -/

/-- info: 'Cslib.FieldTheory.OreStickelberger.swanSquarefreeEvenFactors'
does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.FieldTheory.OreStickelberger.swanSquarefreeEvenFactors

end CslibFrontierTests.Foundations.FieldTheory.OreLinearizedStickelbergerAndRabin
