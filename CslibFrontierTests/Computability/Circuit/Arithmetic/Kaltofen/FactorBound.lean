/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Arithmetic.Kaltofen.FactorBound
import CslibFrontier.Computability.Circuit.Arithmetic.Kaltofen.HenselModEval
import Mathlib.Algebra.CharZero.Infinite -- shake: keep
import Mathlib.Tactic.NormNum

/-!
# Checked client tests for `Kaltofen.{HenselModEval, HenselLift, FactorBound}`

Instantiates Kaltofen's single-factor arithmetic circuit bound (`kaltofen_factor_bound`), the
necessity counterexample (`not_factor_bound_without_ne_zero`), modular monic cancellation
(`bivarModEq_zero_of_deg_lt`, `coeff_eq_zero_of_mul_monic_eq_zero`), first-order binomial
expansion modulo `t^{2r}` (`pow_add_mod_two_mul`), and modular circuit evaluation
(`evalCircuitMod_inSLP`) over `ℚ` and positive-characteristic infinite fields.
-/

namespace CslibFrontierTests.KaltofenFactorBound

open Cslib.Circuits.Arithmetic

/-- Kaltofen's single-factor bound instantiates on `f = X₀ ^ 2 * 1` in `ℚ[X₀, X₁]`. -/
example :
    ∃ C : ℕ, 1 ≤ C ∧
      arithCircuitSize (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ≤
        C * polyMulComplexity ℚ 1 ^ 2 * polyMulComplexity ℚ 2 *
          (arithCircuitSize ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ 2 * 1) + 2 +
            1 * Nat.log 2 2) := by
  obtain ⟨C, hC, hkal⟩ := kaltofen_factor_bound
  have h := hkal ℚ ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ 2 * 1)
    (MvPolynomial.X 0) 1 2 (by norm_num) isRelPrime_one_right rfl
  refine ⟨C, hC, ?_⟩
  simpa [MvPolynomial.totalDegree_X] using h

/-- Kaltofen's single-factor bound also instantiates in positive characteristic (e.g., over any
infinite field of characteristic `5` at multiplicity `e = 2`, since `(2 : F) ≠ 0`). -/
example (F : Type*) [Field F] [Infinite F] [CharP F 5] :
    ∃ C : ℕ, 1 ≤ C ∧
      arithCircuitSize (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) ≤
        C * polyMulComplexity F 1 ^ 2 * polyMulComplexity F 2 *
          (arithCircuitSize ((MvPolynomial.X 0 : MvPolynomial (Fin 2) F) ^ 2 * 1) + 2 +
            1 * Nat.log 2 2) := by
  obtain ⟨C, hC, hkal⟩ := kaltofen_factor_bound
  have h2ne : ((2 : ℕ) : F) ≠ 0 := by
    intro h0
    have := (CharP.cast_eq_zero_iff F 5 2).mp h0
    omega
  have h := hkal F ((MvPolynomial.X 0 : MvPolynomial (Fin 2) F) ^ 2 * 1)
    (MvPolynomial.X 0) 1 2 h2ne isRelPrime_one_right rfl
  refine ⟨C, hC, ?_⟩
  simpa [MvPolynomial.totalDegree_X] using h

/-- The necessity counterexample confirms that dropping `f ≠ 0` breaks any polynomial bound in
`arithCircuitSize f` and `g.totalDegree` (here instantiated at `C = 10`, `c = 2`). -/
example :
    ∃ (n : ℕ) (f g : MvPolynomial (Fin n) ℚ),
      g ∣ f ∧ 10 * (arithCircuitSize f + g.totalDegree) ^ 2 < arithCircuitSize g :=
  not_factor_bound_without_ne_zero ℚ 10 2

/-- First-order binomial expansion `(1 + t)^2 ≡ 1 + 2 * t (mod t^2)` in `ℚ[t][Y]`. -/
example :
    ((((1 : Polynomial (Polynomial ℚ)) + Polynomial.C Polynomial.X) ^ 2 -
      (1 ^ 2 + (2 : Polynomial (Polynomial ℚ)) * 1 ^ 1 *
        Polynomial.C Polynomial.X)).coeff 0).coeff 1 = 0 :=
  pow_add_mod_two_mul (r := 1) (1 : Polynomial (Polynomial ℚ)) (Polynomial.C Polynomial.X)
    (fun j i hi ↦ by
      have hi0 : i = 0 := by omega
      subst hi0
      by_cases hj : j = 0
      · subst hj
        simp [Polynomial.coeff_C_zero]
      · simp [Polynomial.coeff_C, hj])
    2 (by decide) 0 1 (by decide)

/-- Monic right-cancellation modulo `t^2`: multiplying by `B = Y` cancels modulo `t^2`. -/
example (X : Polynomial (Polynomial ℚ))
    (hXB : ∀ j i, i < 2 → ((X * Polynomial.X).coeff j).coeff i = 0) :
    ∀ j i, i < 2 → (X.coeff j).coeff i = 0 :=
  coeff_eq_zero_of_mul_monic_eq_zero (M := 2) (D := 1) (B := Polynomial.X)
    (fun j hj ↦ by rw [Polynomial.coeff_X]; simp [show 1 ≠ j by omega])
    (fun i _ ↦ by rw [Polynomial.coeff_X_one, Polynomial.coeff_one])
    hXB

/-- Modular evaluation of `f = X₀` modulo `(t^2, Y)` over `ℚ[X₀]` produces a remainder congruent
to `Y` modulo `(t^2, Y)`. -/
example :
    ∃ (Rem : Polynomial (Polynomial (MvPolynomial (Fin 1) ℚ)))
      (L' : List (MvPolynomial (Fin 1) ℚ)),
      IsArithSLPFrom 1 id L' ∧
      BivarInSLP 2 1 L' Rem ∧
      BivarModEq 2 (Polynomial.X : Polynomial (Polynomial (MvPolynomial (Fin 1) ℚ)))
        (bivarHomLift (0 : Fin 1 → ℚ) 0 (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ)) Rem := by
  have hL0 : IsArithSLPFrom (F := ℚ) 1 id ((List.finRange 1).map fun i ↦ MvPolynomial.X i) :=
    isArithSLPFrom_inputs 1 id
  obtain ⟨L1, hL1, _, _, hB⟩ :=
    bivarConst_inSLP (M := 2) (D := 2) hL0 (Polynomial.X : Polynomial (Polynomial ℚ))
  obtain ⟨L2, hL2, hp2, _, hW⟩ :=
    bivarConst_inSLP (M := 2) (D := 1) hL1 (1 : Polynomial (Polynomial ℚ))
  have hB' :
      BivarInSLP 2 2 L2 (Polynomial.X : Polynomial (Polynomial (MvPolynomial (Fin 1) ℚ))) := by
    simpa [Polynomial.map_X] using hB.mono_list hp2
  have hW' : BivarInSLP 2 1 L2 (1 : Polynomial (Polynomial (MvPolynomial (Fin 1) ℚ))) := by
    simpa [Polynomial.map_one] using hW
  have hWinv :
      truncBivar 2 1 ((1 : Polynomial (Polynomial (MvPolynomial (Fin 1) ℚ))) *
        Polynomial.reflect 1 Polynomial.X) = truncBivar 2 1 1 :=
    truncBivar_eq_of_coeff_eq fun j hj i hi ↦ by
      have hj0 : j = 0 := by omega
      subst hj0
      simp
  obtain ⟨Rem, L', hL', _, _, hRm, _, hRmod⟩ :=
    evalCircuitMod_inSLP (M := 2) (D := 1) hL2 (by decide) (by decide) (0 : Fin 1 → ℚ) 0
      (fun j hj ↦ by rw [Polynomial.coeff_X]; simp [show 1 ≠ j by omega])
      hB' hW' hWinv (computedWithin_X (0 : Fin 2))
  exact ⟨Rem, L', hL', hRm, hRmod⟩

end CslibFrontierTests.KaltofenFactorBound
