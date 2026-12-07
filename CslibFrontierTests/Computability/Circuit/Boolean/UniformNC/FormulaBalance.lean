/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Boolean.UniformNC.FormulaBalance

/-!
# Tests for `CslibFrontier.Computability.Circuit.Boolean.UniformNC.FormulaBalance`

Concrete witnesses exercising the sizing parameters, malformed empty-word rejection,
`validSyntax_eq_true_iff`, `evalSpec_eq_true_iff`, and `evalSpec_monotone_eq_true_iff`
on positive monotone, positive non-monotone, and negative valid-syntax formula instances.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Boolean.UniformNC.FormulaBalance

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.UniformNCFormulaBalance
open Cslib.Complexity

/-- Bit-string view of `encFormulaValue x`. -/
def wordOf (x : FormulaValueInstance) : BitString (encFormulaValue x).length :=
  fun i => (encFormulaValue x)[i.val]

private theorem ofFn_wordOf (x : FormulaValueInstance) :
    List.ofFn (wordOf x) = encFormulaValue x :=
  List.ofFn_getElem

/-- Concrete positive monotone instance: `x₀ ∧ x₁` on `(true, true)`. -/
def monotoneAndInst : FormulaValueInstance :=
  ⟨2, Formula.and (.input 0) (.input 1), ![true, true]⟩

/-- Concrete positive non-monotone instance: `¬ x₀` on `(false)`. -/
def nonMonotoneInst : FormulaValueInstance :=
  ⟨1, Formula.not (.input 0), ![false]⟩

/-- Concrete negative valid-syntax instance: `x₀ ∧ x₁` on `(true, false)`. -/
def falseAndInst : FormulaValueInstance :=
  ⟨2, Formula.and (.input 0) (.input 1), ![true, false]⟩

example : innerLen 20 = 11 ∧ maxToks 20 = 3 ∧ logMaxToks 20 = 1 ∧ treeHeight 20 = 6 ∧
    dyadicK 3 1 = 3 := by
  decide

example : validSyntax (Fin.elim0 : BitString 0) = false ∧
    evalSpec false (Fin.elim0 : BitString 0) = false ∧
    evalSpec true (Fin.elim0 : BitString 0) = false := by
  decide

/-- Positive monotone witness satisfies syntax, general, and monotone evaluation specs. -/
theorem monotoneAndInst_spec :
    validSyntax (wordOf monotoneAndInst) = true ∧
    evalSpec false (wordOf monotoneAndInst) = true ∧
    evalSpec true (wordOf monotoneAndInst) = true := by
  refine ⟨(validSyntax_eq_true_iff _).mpr ⟨monotoneAndInst, (ofFn_wordOf _).symm⟩, ?_, ?_⟩
  · exact (evalSpec_eq_true_iff _).mpr ⟨monotoneAndInst, rfl, (ofFn_wordOf _).symm⟩
  · exact (evalSpec_monotone_eq_true_iff _).mpr
      ⟨monotoneAndInst, ⟨rfl, ⟨trivial, trivial⟩⟩, (ofFn_wordOf _).symm⟩

/-- Positive non-monotone witness satisfies `evalSpec false` and is rejected by `evalSpec true`. -/
theorem nonMonotoneInst_spec :
    evalSpec false (wordOf nonMonotoneInst) = true ∧
    evalSpec true (wordOf nonMonotoneInst) = false := by
  refine ⟨(evalSpec_eq_true_iff _).mpr ⟨nonMonotoneInst, rfl, (ofFn_wordOf _).symm⟩, ?_⟩
  rw [Bool.eq_false_iff, ne_eq, evalSpec_monotone_eq_true_iff]
  rintro ⟨y, ⟨_, hmono⟩, hy⟩
  rw [ofFn_wordOf] at hy
  obtain rfl := encFormulaValue.injective hy
  exact hmono

/-- Negative valid-syntax witness satisfies `validSyntax` and is rejected by `evalSpec false`. -/
theorem falseAndInst_spec :
    validSyntax (wordOf falseAndInst) = true ∧
    evalSpec false (wordOf falseAndInst) = false := by
  refine ⟨(validSyntax_eq_true_iff _).mpr ⟨falseAndInst, (ofFn_wordOf _).symm⟩, ?_⟩
  rw [Bool.eq_false_iff, ne_eq, evalSpec_eq_true_iff]
  rintro ⟨y, hev, hy⟩
  rw [ofFn_wordOf] at hy
  obtain rfl := encFormulaValue.injective hy
  exact Bool.false_ne_true hev

end CslibFrontierTests.Computability.Circuit.Boolean.UniformNC.FormulaBalance
