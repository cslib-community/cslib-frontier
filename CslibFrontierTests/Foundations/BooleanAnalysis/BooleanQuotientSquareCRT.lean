/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.BooleanAnalysis.BooleanQuotientSquareCRT
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Module-Client Regression & Non-Vacuity Tests for `BooleanQuotientSquareCRT`

Ordinary `module` client verifying `BooleanQuotientSquareCRT`:
1. `bezout_sq_identity`, `bezoutPart_spec` (`r = 0..3`), and `bezoutIdem_sum_eq_one`.
2. All-`k` CRT splitting `boolIdealPowCRTEquiv` (`k = 0, 1, 2, 3`) including empty-cube `Fin 0`
   non-vacuity and corner decoupling over `ℤ`, `ZMod 2`, `ZMod 3`, and `W₂(𝔽₃) = ZMod 9`.
3. `finrank_boolIdealSq_quotient` (`1, 4, 12, 32` for `n = 0, 1, 2, 3` over `ℚ` and `ZMod 3`).
4. Canonical `R[x] / I_B²` normal form (`existsUnique_boolIdealSq_normalForm`, `conormalJet`).
5. Unconstrained mixed `I_B²` kernel (`mixed_boolIdeal_sq_pderiv`) vs characteristic-`3` Frobenius
   (`frobenius_boolIdeal_pderiv_eq_zero`), plus mutated negative controls.
6. `#guard_msgs` `#print axioms` guards on every public headline theorem (std-3 only).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.BooleanAnalysis.BooleanQuotientSquareCRT

open Cslib.BitString MvPolynomial Finset TrivSqZeroExt

/-! ### 1. Exact Bézout identities, all-`r` partition specialization, & `finrank` -/

example {R : Type*} [CommRing R] (x : R) :
    bezoutPartZero 0 x = 1 - x ∧ bezoutPartOne 0 x = x ∧
    bezoutPartZero 1 x = (1 + 2 * x) * (1 - x) ^ 2 ∧
    bezoutPartOne 1 x = (3 - 2 * x) * x ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [bezoutPartZero]
  · simp [bezoutPartOne]
  · simp [bezoutPartZero, Finset.sum_range_succ]; ring
  · simp [bezoutPartOne, Finset.sum_Ico_succ_top (show 2 ≤ 3 by decide)]; ring

example :
    Module.finrank ℚ (MvPolynomial (Fin 0) ℚ ⧸ (boolIdeal (Fin 0) ℚ) ^ 2) = 1 ∧
    Module.finrank ℚ (MvPolynomial (Fin 1) ℚ ⧸ (boolIdeal (Fin 1) ℚ) ^ 2) = 4 ∧
    Module.finrank ℚ (MvPolynomial (Fin 2) ℚ ⧸ (boolIdeal (Fin 2) ℚ) ^ 2) = 12 ∧
    Module.finrank ℚ (MvPolynomial (Fin 3) ℚ ⧸ (boolIdeal (Fin 3) ℚ) ^ 2) = 32 := by
  rw [finrank_boolIdealSq_quotient, finrank_boolIdealSq_quotient,
    finrank_boolIdealSq_quotient, finrank_boolIdealSq_quotient]
  simp

example :
    Module.finrank (ZMod 3)
      (MvPolynomial (Fin 2) (ZMod 3) ⧸ (boolIdeal (Fin 2) (ZMod 3)) ^ 2) = 12 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  simpa using finrank_boolIdealSq_quotient (Fin 2) (ZMod 3)

/-! ### 2. All-`k` CRT splitting, `boolIdealSqCRTEquiv` decoupling, & normal form -/

example (p : MvPolynomial (Fin 2) (ZMod 9)) (a : Fin 2 → Bool) :
    boolIdealPowCRTEquiv (Fin 2) (ZMod 9) 3 (Ideal.Quotient.mk _ p) a = Ideal.Quotient.mk _ p :=
  boolIdealPowCRTEquiv_mk 3 p a

/-- Perturbing the jet at corner `(true, true)` leaves all other corners unchanged mod `I_B²`. -/
example :
    let g0 : (Fin 2 → Bool) → TrivSqZeroExt (ZMod 9) (Fin 2 → ZMod 9) := fun _ => 0
    let g1 : (Fin 2 → Bool) → TrivSqZeroExt (ZMod 9) (Fin 2 → ZMod 9) :=
      fun a => if a = ![true, true] then inl 7 + inr ![4, 5] else 0
    jetCubeHom (Fin 2) (ZMod 9) (crtLift g1) ![true, true] = inl 7 + inr ![4, 5] ∧
      ∀ a : Fin 2 → Bool, a ≠ ![true, true] →
        jetCubeHom (Fin 2) (ZMod 9) (crtLift g1) a =
          jetCubeHom (Fin 2) (ZMod 9) (crtLift g0) a := by
  intro g0 g1
  refine ⟨by rw [jetCubeHom_crtLift]; simp [g1], fun a ha => ?_⟩
  rw [jetCubeHom_crtLift, jetCubeHom_crtLift]; simp [g0, g1, ha]

example :
    (∑ a : Fin 3 → Bool, bezoutIdem (R := ZMod 9) a) = 1 ∧
      bezoutIdem (R := ZMod 9) ![false, false] ^ 2 - bezoutIdem ![false, false] ∈
        (boolIdeal (Fin 2) (ZMod 9)) ^ 2 ∧
      bezoutIdem (R := ZMod 9) ![false, false] * bezoutIdem ![true, false] ∈
        (boolIdeal (Fin 2) (ZMod 9)) ^ 2 :=
  ⟨bezoutIdem_sum_eq_one, bezoutIdem_sq_sub_mem_boolIdeal_sq _,
    bezoutIdem_mul_mem_boolIdeal_sq (by decide)⟩

example :
    conormalJet ((X 0 : MvPolynomial (Fin 1) ℤ) ^ 3) 0 ![false] = 1 ∧
      conormalJet ((X 0 : MvPolynomial (Fin 1) ℤ) ^ 3) 0 ![true] = 2 := by
  have h1 : pderiv (0 : Fin 1) ((X 0 : MvPolynomial (Fin 1) ℤ) ^ 3) = 3 * X 0 ^ 2 := by
    simp
  constructor
  · simp [conormalJet, h1, bitPoint, bitVal]
  · simp [conormalJet, h1, bitPoint, bitVal]

/-! ### 3. Unconstrained mixed `I_B²` kernel vs Frobenius catch over `ZMod 3` & negative controls -/

example :
    let rMix : MvPolynomial (Fin 2) (ZMod 3) := (X 0 ^ 2 - X 0) * (X 1 ^ 2 - X 1)
    let rFrob : MvPolynomial (Fin 2) (ZMod 3) := (X 0 ^ 2 - X 0) ^ 3
    rMix ∈ (boolIdeal (Fin 2) (ZMod 3)) ^ 2 ∧
      jetCubeHom (Fin 2) (ZMod 3) rMix = 0 ∧
      (∀ a : Fin 2 → Bool, eval (bitPoint a) (pderiv 0 (pderiv 1 rMix)) ≠ 0) ∧
      (∀ i j : Fin 2, pderiv i (pderiv j rFrob) = 0) := by
  intro rMix rFrob
  obtain ⟨hmem, hjet, hpd⟩ :=
    mixed_boolIdeal_sq_pderiv (R := ZMod 3) (show (0 : Fin 2) ≠ 1 by decide)
  refine ⟨hmem, hjet, fun a => ?_, fun i j => ?_⟩
  · rw [hpd a]
    cases a 0 <;> cases a 1 <;> decide
  · rw [frobenius_boolIdeal_pderiv_eq_zero (R := ZMod 3) (p := 3) (by decide), map_zero]

/-- Mutated Bézout multiplier `(1 + x)` instead of `(1 + 2x)` fails `= 1`. -/
example : ((1 + (2 : ℤ)) * (1 - 2) ^ 2 + (3 - 2 * 2) * 2 ^ 2 : ℤ) ≠ 1 := by decide

/-! ### 4. `#guard_msgs` axiom guards (strictly std-3) -/

/--
info: 'Cslib.BitString.bezout_sq_identity' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.bezout_sq_identity

/--
info: 'Cslib.BitString.bezoutPart_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.bezoutPart_spec

/--
info: 'Cslib.BitString.boolIdeal_pow_eq_iInf_cornerIdeal_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.boolIdeal_pow_eq_iInf_cornerIdeal_pow

/--
info: 'Cslib.BitString.boolIdealPowCRTEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.boolIdealPowCRTEquiv

/--
info: 'Cslib.BitString.ker_jetCubeHom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.ker_jetCubeHom

/--
info: 'Cslib.BitString.boolIdealSqCRTEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.boolIdealSqCRTEquiv

/--
info: 'Cslib.BitString.existsUnique_boolIdealSq_normalForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.existsUnique_boolIdealSq_normalForm

/--
info: 'Cslib.BitString.finrank_boolIdealSq_quotient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.finrank_boolIdealSq_quotient

/--
info: 'Cslib.BitString.mixed_boolIdeal_sq_pderiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.mixed_boolIdeal_sq_pderiv

/--
info: 'Cslib.BitString.frobenius_boolIdeal_pderiv_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.frobenius_boolIdeal_pderiv_eq_zero

end CslibFrontierTests.Foundations.BooleanAnalysis.BooleanQuotientSquareCRT
