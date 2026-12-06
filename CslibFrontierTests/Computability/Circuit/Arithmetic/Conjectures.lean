/-
Copyright (c) 2026 Alexey Cherepanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Cherepanov
-/

module
-- upstream: local-only (client and non-vacuity tests)

import CslibFrontier.Computability.Circuit.Arithmetic.Conjectures
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Client and non-vacuity tests for algebraic complexity conjectures and bounds

* Unconditional checks of `determinantalComplexity_rename`,
  `determinantalComplexity_permanent_one`, `determinantalComplexity_permanent_mono`,
  `sigmaPiSigmaSize_zero`, `one_le_sigmaPiSigmaSize_of_ne_zero`, and
  `sigmaPiSigmaSize_le_of_sum_terms`.
* Client checks confirming all five conjecture definitions
  (`DeterminantalComplexityPermanentStrictMono`, `LandsbergRessayreEquivariantConjecture`,
  `DeterminantFormulaLeafLowerBound`, `DeterminantCircuitSuperquadratic`,
  `NonhomogeneousDepthThreeExpPermanent`) compose cleanly over `ℂ` and `ℚ` under `module` +
  ordinary `import`.
-/

open Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

namespace CslibFrontierTests.Computability.Circuit.Arithmetic.Conjectures

/-- Unconditional base case, renaming invariance, and monotonicity on small permanent sizes over
`ℚ`. -/
example :
    determinantalComplexity (genericMatrix ℚ 1).permanent = 1 ∧
    (1 : ℕ∞) ≤ determinantalComplexity (genericMatrix ℚ 2).permanent ∧
    determinantalComplexity (rename (Equiv.refl (Fin 1)) (X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ)) =
      determinantalComplexity (X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) := by
  refine ⟨determinantalComplexity_permanent_one, ?_, determinantalComplexity_rename _ _⟩
  rw [← determinantalComplexity_permanent_one (K := ℚ)]
  exact determinantalComplexity_permanent_mono 1

/-- Client check: strict monotonicity implies `5 ≤ dc(perm_5)` over `ℂ`. -/
example (h : DeterminantalComplexityPermanentStrictMono) :
    (5 : ℕ∞) ≤ determinantalComplexity (genericMatrix ℂ 5).permanent :=
  h.linear_le ℂ 5 (by decide)

/-- Client check: `LandsbergRessayreEquivariantConjecture.le_of_hom` specializes to `GL_m(ℂ)`
group homomorphisms on `perm_3` (`7 ≤ m`). -/
example (h : LandsbergRessayreEquivariantConjecture) {m : ℕ}
    (M : Matrix (Fin m) (Fin m) (MvPolynomial (Fin 3 × Fin 3) ℂ))
    (hdeg : ∀ i j, (M i j).totalDegree ≤ 1)
    (hdet : M.det = (Matrix.mvPolynomialX (Fin 3) (Fin 3) ℂ).permanent)
    (ρ₁ ρ₂ : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) →*
      Matrix.GeneralLinearGroup (Fin m) ℂ)
    (heq : ∀ σ τ : Equiv.Perm (Fin 3),
      M.map (MvPolynomial.rename fun pq : Fin 3 × Fin 3 => (σ pq.1, τ pq.2)) =
        (ρ₁ (σ, τ) : Matrix (Fin m) (Fin m) ℂ).map C * M *
          (ρ₂ (σ, τ) : Matrix (Fin m) (Fin m) ℂ).map C) :
    7 ≤ m := by
  simpa using h.le_of_hom ℂ (by decide : 3 ≤ 3) M hdeg hdet ρ₁ ρ₂ heq

/-- Non-vacuity check: `0` has `sigmaPiSigmaSize = 0` while `1` has `sigmaPiSigmaSize = 1`. -/
example :
    sigmaPiSigmaSize (0 : MvPolynomial (Fin 2) ℚ) = 0 ∧
    sigmaPiSigmaSize (1 : MvPolynomial (Fin 2) ℚ) = 1 := by
  refine ⟨sigmaPiSigmaSize_zero, le_antisymm ?_ (one_le_sigmaPiSigmaSize_of_ne_zero one_ne_zero)⟩
  simpa only [Nat.cast_one] using
    sigmaPiSigmaSize_le (S := 1) ⟨1, fun _ => 0, fun _ j => j.elim0, by simp,
      fun _ j => j.elim0, by simp⟩

/-- Client check for `le_sigmaPiSigmaSize_iff` and the `DepthThree.Term` upper-bound bridge. -/
example (f : MvPolynomial (Fin 2) ℚ) (hf : f ≠ 0) (S : ℕ)
    (hS : HasSigmaPiSigmaRepresentation f S) (ts : Fin 3 → DepthThree.Term ℚ (Fin 2) 4) :
    1 ≤ S ∧ sigmaPiSigmaSize (∑ i : Fin 3, (ts i).polynomial) ≤ (15 : ℕ) :=
  ⟨by exact_mod_cast (le_sigmaPiSigmaSize_iff.1 (one_le_sigmaPiSigmaSize_of_ne_zero hf)) S hS,
    sigmaPiSigmaSize_le_of_sum_terms ts⟩

/-- Client check that the determinant formula/circuit and depth-3 permanent conjectures elaborate
cleanly over `ℂ` and `ℚ`. -/
example (hF : DeterminantFormulaLeafLowerBound) (hC : DeterminantCircuitSuperquadratic)
    (hD : NonhomogeneousDepthThreeExpPermanent) :
    (∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N,
      ∀ F : Formula (arithSignature ℂ) (n * n),
        F.eval (arithInterpretationWith ℂ (C : ℂ → MvPolynomial (Fin (n * n)) ℂ)) X =
          (detFamily ℂ).poly n →
        c * (n : ℝ) ^ 4 / Real.logb 2 (n : ℝ) ≤ (F.leafSize : ℝ)) ∧
    (∃ N : ℕ, ∀ n ≥ N, ∀ c : Circuit (arithSignature ℂ) (n * n) 1,
      c.polynomial 0 = (detFamily ℂ).poly n → (n : ℝ) ^ 2 ≤ (c.innerSize : ℝ)) ∧
    (∃ c : ℕ, 0 < c ∧ ∀ n ≥ c,
      ((2 ^ (n / c) : ℕ) : ℕ∞) ≤ sigmaPiSigmaSize (genericMatrix ℚ n).permanent) := by
  obtain ⟨N, hN⟩ := hC 1 zero_lt_one
  exact ⟨hF, ⟨N, fun n hn c hc => by simpa using hN n hn c hc⟩, hD ℚ⟩

end CslibFrontierTests.Computability.Circuit.Arithmetic.Conjectures
