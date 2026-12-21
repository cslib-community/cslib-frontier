/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Arithmetic.HamiltonianCycle.SwitchGadget
import Mathlib.Data.ZMod.Defs

/-!
# Tests for `HamiltonianCycle.SwitchGadget`

Concrete polynomial evaluation and boundary checks not proved in the library module:
- Characteristic-`2` (`ZMod 2`) repeated Boolean variable (`F(x₀, y₀, y₁) = x₀ * y₀ + y₀ * y₁`),
  verifying `(hcMatrix D.dag).hamiltonianCycleSum = 1` (`2 * X 0 + 1 = 1` in `ZMod 2`).
- Unused Boolean variable over `ZMod 2` (`F(x₀, y₀) = x₀`), verifying
  `(hcMatrix D.dag).hamiltonianCycleSum = 0` (`X 0 + X 0 = 0` in `ZMod 2`).
- Negation-free commutative semiring (`ℕ`) exact polynomial (`F(x₀, y₀) = x₀ * y₀ + y₀`),
  verifying `(hcMatrix D.dag).hamiltonianCycleSum = X 0 + 1`.
- Zero Boolean variables (`m = 0`) over `ℤ` (`F(x₀, x₁) = x₀ * x₁`), verifying
  `(hcMatrix D.dag).hamiltonianCycleSum = X 0 * X 1`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Arithmetic.HamiltonianCycle.SwitchGadget

open Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

private theorem hcSum_ofFormula_eq_booleanSum {K : Type*} [CommSemiring K] {n m : ℕ}
    (F : Formula (arithSignature K) (n + m)) :
    (GatedDAG.hcMatrix (GatedDAG.ofFormula F).dag).hamiltonianCycleSum =
      booleanSum m (F.eval (arithInterpretationWith K C) X) := by
  rw [GatedDAG.hamiltonianCycleSum_hcMatrix, booleanSum]
  exact Finset.sum_congr rfl fun α _ => GatedDAG.evalPoly_ofFormula F α

private theorem sum_fin1_bool {M : Type*} [AddCommMonoid M] (f : (Fin 1 → Bool) → M) :
    (∑ α : Fin 1 → Bool, f α) = f (fun _ => false) + f (fun _ => true) :=
  Fintype.sum_eq_add (fun _ => false) (fun _ => true) (by decide) fun α ⟨h0, h1⟩ => by
    cases h : α 0
    · exact absurd (funext fun i => by fin_cases i; exact h) h0
    · exact absurd (funext fun i => by fin_cases i; exact h) h1

private theorem add_self_zmod2 (p : MvPolynomial (Fin 1) (ZMod 2)) : p + p = 0 := by
  have hchar : (2 : MvPolynomial (Fin 1) (ZMod 2)) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (C : ZMod 2 →+* MvPolynomial (Fin 1) (ZMod 2))
      (show (2 : ZMod 2) = 0 by decide)
  rw [← two_mul, hchar, zero_mul]

/-- Characteristic-`2` (`ZMod 2`) formula `x₀ * y₀ + y₀ * y₁` with repeated Boolean variable `y₀`:
summing over `(y₀, y₁) ∈ {0, 1}²` yields `0 + 0 + X 0 + (X 0 + 1) = 1` in
`MvPolynomial (Fin 1) (ZMod 2)`. -/
example :
    let F : Formula (arithSignature (ZMod 2)) (1 + 2) :=
      .gate₂ .add rfl
        (.gate₂ .mul rfl (.input 0) (.input 1))
        (.gate₂ .mul rfl (.input 1) (.input 2))
    (GatedDAG.hcMatrix (GatedDAG.ofFormula F).dag).hamiltonianCycleSum =
      (1 : MvPolynomial (Fin 1) (ZMod 2)) := by
  intro F
  rw [hcSum_ofFormula_eq_booleanSum, booleanSum]
  have huniv : (Finset.univ : Finset (Fin 2 → Bool)) =
      {![false, false], ![false, true], ![true, false], ![true, true]} := by
    ext α
    have hvec : α = ![α 0, α 1] := funext fun i => by fin_cases i <;> rfl
    rw [hvec]
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases α 0 <;> cases α 1 <;> simp only [true_or, or_true]
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [F, Formula.eval_gate₂, Formula.eval, arithInterpretationWith,
    booleanAssignment, Fin.append, Fin.addCases, ← add_assoc, add_self_zmod2]

/-- Unused Boolean variable over `ZMod 2`: for `F(x₀, y₀) = x₀`, summing over
`y₀ ∈ {0, 1}` gives `(hcMatrix D.dag).hamiltonianCycleSum = X 0 + X 0 = 0` in
`MvPolynomial (Fin 1) (ZMod 2)`. -/
example :
    let F : Formula (arithSignature (ZMod 2)) (1 + 1) := .input 0
    (GatedDAG.hcMatrix (GatedDAG.ofFormula F).dag).hamiltonianCycleSum =
      (0 : MvPolynomial (Fin 1) (ZMod 2)) := by
  intro F
  rw [hcSum_ofFormula_eq_booleanSum, booleanSum, sum_fin1_bool]
  simp only [F, Formula.eval, booleanAssignment, projection_X, Fin.append, Fin.addCases,
    Fin.val_zero, Nat.zero_lt_one, ↓reduceDIte, Fin.castLT]
  exact add_self_zmod2 (X 0)

/-- Negation-free commutative semiring (`ℕ`) witness: for `F(x₀, y₀) = x₀ * y₀ + y₀`, summing over
`y₀ ∈ {0, 1}` gives `(hcMatrix D.dag).hamiltonianCycleSum = X 0 + 1` in `MvPolynomial (Fin 1) ℕ`. -/
example :
    let F : Formula (arithSignature ℕ) (1 + 1) :=
      .gate₂ .add rfl (.gate₂ .mul rfl (.input 0) (.input 1)) (.input 1)
    (GatedDAG.hcMatrix (GatedDAG.ofFormula F).dag).hamiltonianCycleSum =
      (X 0 + 1 : MvPolynomial (Fin 1) ℕ) := by
  intro F
  rw [hcSum_ofFormula_eq_booleanSum, booleanSum, sum_fin1_bool]
  simp [F, Formula.eval_gate₂, Formula.eval, arithInterpretationWith,
    booleanAssignment, projection_X, Fin.append, Fin.addCases]

/-- `m = 0` Boolean variables over `ℤ`: for `F(x₀, x₁) = x₀ * x₁`,
`(hcMatrix D.dag).hamiltonianCycleSum = X 0 * X 1` in `MvPolynomial (Fin 2) ℤ`. -/
example :
    let F : Formula (arithSignature ℤ) (2 + 0) :=
      .gate₂ .mul rfl (.input 0) (.input 1)
    (GatedDAG.hcMatrix (GatedDAG.ofFormula F).dag).hamiltonianCycleSum =
      (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) := by
  intro F
  rw [hcSum_ofFormula_eq_booleanSum, booleanSum, Fintype.sum_unique]
  simp [F, Formula.eval_gate₂, Formula.eval, arithInterpretationWith,
    booleanAssignment, projection_X, Fin.append, Fin.addCases]

end CslibFrontierTests.Computability.Circuit.Arithmetic.HamiltonianCycle.SwitchGadget
