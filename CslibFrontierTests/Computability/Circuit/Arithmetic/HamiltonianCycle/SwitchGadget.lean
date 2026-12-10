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
- Unused Boolean variable (`segCount = 0`) over `ZMod 2` (`F(x₀, y₀) = x₀`), verifying
  `(hcMatrix D.dag).hamiltonianCycleSum = 0` (`X 0 + X 0 = 0` in `ZMod 2`).
- Negation-free commutative semiring (`ℕ`) exact polynomial (`F(x₀, y₀) = x₀ * y₀ + y₀`),
  verifying `(hcMatrix D.dag).hamiltonianCycleSum = X 0 + 1`.
- Zero Boolean variables (`m = 0`) over `ℤ` (`F(x₀, x₁) = x₀ * x₁`), verifying
  `(hcMatrix D.dag).hamiltonianCycleSum = X 0 * X 1`.
-/

namespace CslibFrontierTests.Computability.Circuit.Arithmetic.HamiltonianCycle.SwitchGadget

open Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

/-- Characteristic-`2` (`ZMod 2`) formula `x₀ * y₀ + y₀ * y₁` with repeated Boolean variable `y₀`:
summing over `(y₀, y₁) ∈ {0, 1}²` yields `0 + 0 + X 0 + (X 0 + 1) = 1` in
`MvPolynomial (Fin 1) (ZMod 2)`. -/
example :
    let F : Formula (arithSignature (ZMod 2)) (1 + 2) :=
      .gate₂ .add rfl
        (.gate₂ .mul rfl (.input 0) (.input 1))
        (.gate₂ .mul rfl (.input 1) (.input 2))
    let D := GatedDAG.ofFormula F
    (GatedDAG.hcMatrix D.dag).hamiltonianCycleSum = (1 : MvPolynomial (Fin 1) (ZMod 2)) := by
  intro F D
  rw [GatedDAG.hamiltonianCycleSum_hcMatrix]
  have hfeq : (∑ α : Fin 2 → Bool, D.dag.evalPoly α) =
      booleanSum 2 (F.eval (arithInterpretationWith (ZMod 2) C) X) := by
    rw [booleanSum]
    exact Finset.sum_congr rfl fun α _ => GatedDAG.evalPoly_ofFormula F α
  rw [hfeq, booleanSum]
  have huniv : (Finset.univ : Finset (Fin 2 → Bool)) =
      {![false, false], ![false, true], ![true, false], ![true, true]} := by
    ext α
    have hvec : α = ![α 0, α 1] := funext fun i => by fin_cases i <;> rfl
    rw [hvec]
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases α 0 <;> cases α 1 <;> simp only [true_or, or_true]
  have h2 : (X 0 + X 0 : MvPolynomial (Fin 1) (ZMod 2)) = 0 := by
    rw [← two_mul]
    have hchar : (2 : MvPolynomial (Fin 1) (ZMod 2)) = 0 := by
      simpa only [map_ofNat, map_zero] using congrArg (C : ZMod 2 →+* MvPolynomial (Fin 1) (ZMod 2))
        (show (2 : ZMod 2) = 0 by decide)
    rw [hchar, zero_mul]
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [F, Formula.eval_gate₂, Formula.eval, arithInterpretationWith,
    booleanAssignment, Fin.append, Fin.addCases, ← add_assoc, h2]

/-- Unused Boolean variable (`segCount = 0`) over `ZMod 2`: for `F(x₀, y₀) = x₀`, summing over
`y₀ ∈ {0, 1}` gives `(hcMatrix D.dag).hamiltonianCycleSum = X 0 + X 0 = 0` in
`MvPolynomial (Fin 1) (ZMod 2)`. -/
example :
    let F : Formula (arithSignature (ZMod 2)) (1 + 1) := .input 0
    let D := GatedDAG.ofFormula F
    (GatedDAG.hcMatrix D.dag).hamiltonianCycleSum = (0 : MvPolynomial (Fin 1) (ZMod 2)) := by
  intro F D
  rw [GatedDAG.hamiltonianCycleSum_hcMatrix]
  have hfeq : (∑ α : Fin 1 → Bool, D.dag.evalPoly α) =
      booleanSum 1 (F.eval (arithInterpretationWith (ZMod 2) C) X) := by
    rw [booleanSum]
    exact Finset.sum_congr rfl fun α _ => GatedDAG.evalPoly_ofFormula F α
  rw [hfeq, booleanSum, Fintype.sum_eq_add (fun _ : Fin 1 => false) (fun _ : Fin 1 => true)
    (by decide) (fun α ⟨h0, h1⟩ => by
      cases h : α 0
      · exact absurd (funext fun i => by fin_cases i; exact h) h0
      · exact absurd (funext fun i => by fin_cases i; exact h) h1)]
  simp only [F, Formula.eval, booleanAssignment, projection_X, Fin.append, Fin.addCases,
    Fin.val_zero, Nat.zero_lt_one, ↓reduceDIte, Fin.castLT]
  rw [← two_mul]
  have hchar : (2 : MvPolynomial (Fin 1) (ZMod 2)) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (C : ZMod 2 →+* MvPolynomial (Fin 1) (ZMod 2))
      (show (2 : ZMod 2) = 0 by decide)
  rw [hchar, zero_mul]

/-- Negation-free commutative semiring (`ℕ`) witness: for `F(x₀, y₀) = x₀ * y₀ + y₀`, summing over
`y₀ ∈ {0, 1}` gives `(hcMatrix D.dag).hamiltonianCycleSum = X 0 + 1` in `MvPolynomial (Fin 1) ℕ`. -/
example :
    let F : Formula (arithSignature ℕ) (1 + 1) :=
      .gate₂ .add rfl (.gate₂ .mul rfl (.input 0) (.input 1)) (.input 1)
    let D := GatedDAG.ofFormula F
    (GatedDAG.hcMatrix D.dag).hamiltonianCycleSum = (X 0 + 1 : MvPolynomial (Fin 1) ℕ) := by
  intro F D
  rw [GatedDAG.hamiltonianCycleSum_hcMatrix]
  have hfeq : (∑ α : Fin 1 → Bool, D.dag.evalPoly α) =
      booleanSum 1 (F.eval (arithInterpretationWith ℕ C) X) := by
    rw [booleanSum]
    exact Finset.sum_congr rfl fun α _ => GatedDAG.evalPoly_ofFormula F α
  rw [hfeq, booleanSum, Fintype.sum_eq_add (fun _ : Fin 1 => false) (fun _ : Fin 1 => true)
    (by decide) (fun α ⟨h0, h1⟩ => by
      cases h : α 0
      · exact absurd (funext fun i => by fin_cases i; exact h) h0
      · exact absurd (funext fun i => by fin_cases i; exact h) h1)]
  simp [F, Formula.eval_gate₂, Formula.eval, arithInterpretationWith,
    booleanAssignment, projection_X, Fin.append, Fin.addCases]

/-- `m = 0` Boolean variables over `ℤ`: for `F(x₀, x₁) = x₀ * x₁`,
`(hcMatrix D.dag).hamiltonianCycleSum = X 0 * X 1` in `MvPolynomial (Fin 2) ℤ`. -/
example :
    let F : Formula (arithSignature ℤ) (2 + 0) :=
      .gate₂ .mul rfl (.input 0) (.input 1)
    let D := GatedDAG.ofFormula F
    (GatedDAG.hcMatrix D.dag).hamiltonianCycleSum = (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) := by
  intro F D
  rw [GatedDAG.hamiltonianCycleSum_hcMatrix]
  have hfeq : (∑ α : Fin 0 → Bool, D.dag.evalPoly α) =
      booleanSum 0 (F.eval (arithInterpretationWith ℤ C) X) := by
    rw [booleanSum]
    exact Finset.sum_congr rfl fun α _ => GatedDAG.evalPoly_ofFormula F α
  rw [hfeq, booleanSum, Fintype.sum_unique]
  simp [F, Formula.eval_gate₂, Formula.eval, arithInterpretationWith,
    booleanAssignment, projection_X, Fin.append, Fin.addCases]

end CslibFrontierTests.Computability.Circuit.Arithmetic.HamiltonianCycle.SwitchGadget
