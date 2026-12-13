/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: local-only (tests)

-- `import all`: exercises the private SAT-to-ETR translation (`coordinate`, `cnfFormula`,
-- `variableWord`, `cnfTokens`, `encList_cnfTokens`) directly without exporting the reduction
-- from `ExistsReal`.
import all CslibFrontier.Computability.Complexity.Classes.ExistsReal
import CslibFrontier.Computability.Complexity.Problems.RealArithmetic
import CslibFrontier.Logics.RealArithmetic.FormulaEquation

/-!
# Existential theory of the reals translation and formula-to-equation tests

Consolidated regression witnesses for SAT-to-ETR translation and real-arithmetic formula equations.
-/

set_option linter.privateModule false

/-! ## SAT-to-ETR translation regression witnesses -/
namespace Section_ExistsRealTranslation
namespace CslibFrontierTests.ExistsRealTranslation

open Cslib.Complexity Cslib.Logic.PL Cslib.Logic.RealArithmetic Turing.MultiTapeTM

/-- Contradictory CNF using a large binary variable label (`2 ^ 80`) in both polarities:
`x_{2^80} ∧ ¬x_{2^80}`. -/
private def largeVarContradiction : CNF ℕ :=
  [[(2 ^ 80, true)], [(2 ^ 80, false)]]

/-- Both polarities of `2 ^ 80` renumber to rank `0` and emit a compact token stream. -/
example :
    cnfTokens (largeVarContradiction.vars.idxOf ·) largeVarContradiction =
      [FormulaToken.and, FormulaToken.or, FormulaToken.eqZero (variableWord 0), FormulaToken.false,
        FormulaToken.and, FormulaToken.or, FormulaToken.not, FormulaToken.eqZero (variableWord 0),
        FormulaToken.false, FormulaToken.not, FormulaToken.false] ∧
      (encList encFormulaToken
        (cnfTokens (largeVarContradiction.vars.idxOf ·) largeVarContradiction)).length < 200 := by
  decide +kernel

/-- The translated ETR word of `largeVarContradiction` is syntactically valid and rejected by
`ETR`, because occurrence renumbering maps both polarities of `2 ^ 80` to coordinate `0`. -/
example :
    validFormulaWord
        (encList encFormulaToken
          (cnfTokens (largeVarContradiction.vars.idxOf ·) largeVarContradiction)) = true ∧
      encList encFormulaToken
          (cnfTokens (largeVarContradiction.vars.idxOf ·) largeVarContradiction) ∉ ETR := by
  rw [encList_cnfTokens]
  refine ⟨validFormulaWord_encFormula _, ?_⟩
  rw [encFormula_mem_ETR]
  rintro ⟨x, hpos, hneg, -⟩
  exact (hneg.resolve_right id) (hpos.resolve_right id)

/-- Satisfiable CNF using `2 ^ 80` in both polarities together with a second large binary label
`2 ^ 80 + 1`: `(x_{2^80} ∨ ¬x_{2^80 + 1}) ∧ ¬x_{2^80}`. -/
private def largeVarSat : CNF ℕ :=
  [[(2 ^ 80, true), (2 ^ 80 + 1, false)], [(2 ^ 80, false)]]

/-- First-occurrence renumbering assigns `2 ^ 80 ↦ 0` in both polarities and `2 ^ 80 + 1 ↦ 1`,
producing a compact ETR word. -/
example :
    cnfTokens (largeVarSat.vars.idxOf ·) largeVarSat =
      [FormulaToken.and, FormulaToken.or, FormulaToken.eqZero (variableWord 0),
        FormulaToken.or, FormulaToken.not, FormulaToken.eqZero (variableWord 1), FormulaToken.false,
        FormulaToken.and, FormulaToken.or, FormulaToken.not, FormulaToken.eqZero (variableWord 0),
        FormulaToken.false, FormulaToken.not, FormulaToken.false] ∧
      (encList encFormulaToken
        (cnfTokens (largeVarSat.vars.idxOf ·) largeVarSat)).length < 250 := by
  decide +kernel

/-- The satisfiable large-label instance translates to a valid formula word accepted by `ETR`,
witnessed by setting every renumbered coordinate to `1` (`x_0 ≠ 0` and `x_1 ≠ 0`). -/
example :
    validFormulaWord
        (encList encFormulaToken (cnfTokens (largeVarSat.vars.idxOf ·) largeVarSat)) = true ∧
      encList encFormulaToken (cnfTokens (largeVarSat.vars.idxOf ·) largeVarSat) ∈ ETR := by
  rw [encList_cnfTokens]
  refine ⟨validFormulaWord_encFormula _, ?_⟩
  rw [encFormula_mem_ETR]
  exact ⟨fun _ => 1, Or.inr (Or.inl one_ne_zero), Or.inl one_ne_zero, id⟩

end CslibFrontierTests.ExistsRealTranslation
end Section_ExistsRealTranslation

/-! ## Real zeros for a mixed Boolean formula and rejection of malformed input. -/
namespace Section_FormulaEquation
namespace CslibFrontierTests.FormulaEquation

open Cslib.Logic.RealArithmetic Cslib.Complexity

private def mixed : Formula 1 :=
  .and (.not (.ltZero (.var 0))) (.or (.eqZero (.const 1)) (.ltZero (.const (-1))))

example : ∃ y, (formulaWordEquation true (encFormula 1 mixed)).eval y = 0 := by
  have hmem : encFormula 1 mixed ∈ ETR := (encFormula_mem_ETR _).mpr
    ⟨fun _ => 0, by simp [mixed, Formula.solutionSet, Term.eval]⟩
  obtain ⟨x, hx⟩ := (mem_ETR_iff_ofWord _).mp hmem
  obtain ⟨y, _, hy⟩ := (formulaWordEquation_eval_zero_iff true _ x).mpr hx
  exact ⟨y, hy⟩

private theorem empty_formula_word_invalid : validFormulaWord [] ≠ true := by
  intro hvalid
  obtain ⟨p, hp⟩ := validFormulaWord_eq_true_iff.mp hvalid
  cases p <;> simp [encFormula_apply, encFormula_tokens] at hp

example : ¬ ∃ y, (formulaWordEquation true []).eval y = 0 := by
  rintro ⟨y, hy⟩
  have h := (formulaWordEquation_eval_zero_iff true [] _).mp ⟨y, rfl, hy⟩
  rw [Formula.ofWord_of_not_valid empty_formula_word_invalid, Formula.solutionSet] at h
  exact h

example : ∃ y, (formulaWordEquation false []).eval y = 0 := by
  have h : Fin.elim0 ∉ (Formula.ofWord []).solutionSet := by
    simp [Formula.ofWord_of_not_valid empty_formula_word_invalid, Formula.solutionSet]
  obtain ⟨y, _, hy⟩ := (formulaWordEquation_eval_zero_iff false [] Fin.elim0).mpr h
  exact ⟨y, hy⟩

end CslibFrontierTests.FormulaEquation
end Section_FormulaEquation
