/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.FormulaValue

/-!
# Tests for `Cslib.Complexity.FormulaValue`

Strict-`module` client checks exercising `Cslib.Complexity.FormulaValue`,
`Cslib.Complexity.MonotoneFormulaValue`, `Cslib.Complexity.encFormulaValue`,
`Cslib.Complexity.formulaValue_mem_L`, `Cslib.Complexity.monotoneFormulaValue_mem_L`,
`Cslib.Complexity.formulaValue_mem_P`, and
`Cslib.Complexity.formulaValue_logSpaceReducible_circuitValue` on:

* a concrete deeply unbalanced linear-depth (`depth = n - 1`) De Morgan formula family
  (`x₀ ∧ (x₁ ∨ (x₂ ∧ …))`), verifying yes-instances, root short-circuiting no-instances, and deep
  right-subtree falsification;
* `arity = 0` constant boundary formulas (`Formula.const true`, `Formula.const false`);
* a monotone yes-instance (`MonotoneFormulaValue`) and a non-monotone true formula witness
  separating `FormulaValue` from `MonotoneFormulaValue` under the same general encoding
  `encFormulaValue`;
* prefix-token decoding round-trips and encoding injectivity.
-/

public section

namespace CslibFrontierTests.FormulaValue

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity

/-- Right-leaning linear-depth unbalanced monotone chain of exact depth `n - 1`:
alternating binary conjunction and disjunction with `and` at even `k` (`x₀ ∧ (x₁ ∨ (x₂ ∧ …))`). -/
private def unbalancedChain : (n : ℕ) → Formula Boolean.signature n
  | 0 => Formula.const true
  | 1 => Formula.input ⟨0, by omega⟩
  | k + 2 =>
    let rest := (unbalancedChain (k + 1)).rename Fin.succ
    if k % 2 = 0 then
      (Formula.input ⟨0, by omega⟩).and rest
    else
      (Formula.input ⟨0, by omega⟩).or rest

private theorem depth_rename {m r : ℕ} (f : Fin m → Fin r) (F : Formula Boolean.signature m) :
    (F.rename f).depth = F.depth := by
  induction F with
  | input _ => rfl
  | gate op args ih =>
    simp only [Formula.rename, Formula.gate_bind, Formula.depth_gate] at ih ⊢
    simp only [ih]

private theorem depth_unbalancedChain (k : ℕ) : (unbalancedChain (k + 1)).depth = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold unbalancedChain
    split_ifs
    · dsimp only
      rw [Formula.depth_and, depth_rename, ih]
      simp
    · dsimp only
      rw [Formula.depth_or, depth_rename, ih]
      simp

private theorem isMonotone_rename {m r : ℕ} (f : Fin m → Fin r)
    {F : Formula Boolean.signature m} (hF : F.IsMonotone) : (F.rename f).IsMonotone := by
  induction F with
  | input _ => exact Formula.IsMonotone_input _
  | gate op args ih =>
    cases op with
    | const _ => trivial
    | not => exact False.elim hF
    | and => exact ⟨ih 0 hF.1, ih 1 hF.2⟩
    | or => exact ⟨ih 0 hF.1, ih 1 hF.2⟩

private theorem isMonotone_unbalancedChain (n : ℕ) : (unbalancedChain n).IsMonotone := by
  induction n with
  | zero => exact Formula.IsMonotone_const true
  | succ n ih =>
    cases n with
    | zero => exact Formula.IsMonotone_input ⟨0, by omega⟩
    | succ k =>
      unfold unbalancedChain
      split_ifs
      · exact ⟨Formula.IsMonotone_input _, isMonotone_rename Fin.succ ih⟩
      · exact ⟨Formula.IsMonotone_input _, isMonotone_rename Fin.succ ih⟩

/-- A deeply unbalanced depth-13 monotone chain (`14 = 12 + 2`, root is `.and`) evaluating to
`true` (every even input and the deepest leaf `x₁₃` are `true`, forcing evaluation to full depth
13). -/
def deepYesInstance : FormulaValueInstance where
  arity := 14
  formula := unbalancedChain 14
  input := fun i => i.val % 2 = 0 || i.val = 13

/-- The same deeply unbalanced depth-13 chain with `x₀ = false`, short-circuiting to `false` at the
root `.and`. -/
def deepNoInstance : FormulaValueInstance where
  arity := 14
  formula := unbalancedChain 14
  input := fun i => i.val ≠ 0

/-- The same deeply unbalanced depth-13 chain with only `x₀ = true`, descending through the right
subtrees before evaluating to `false`. -/
def deepRightNoInstance : FormulaValueInstance where
  arity := 14
  formula := unbalancedChain 14
  input := fun i => i.val = 0

/-- A true non-monotone De Morgan formula (`¬x₀ ∧ (x₁ ∨ ¬x₂)` on `0, 0, 0`). -/
def nonMonotoneYesInstance : FormulaValueInstance where
  arity := 3
  formula := (Formula.input ⟨0, by omega⟩).not.and
    ((Formula.input ⟨1, by omega⟩).or (Formula.input ⟨2, by omega⟩).not)
  input := fun _ => false

/-- Zero-arity constant boundary instance `Formula.const true`. -/
def constTrueInstance : FormulaValueInstance where
  arity := 0
  formula := Formula.const true
  input := Fin.elim0

/-- Zero-arity constant boundary instance `Formula.const false`. -/
def constFalseInstance : FormulaValueInstance where
  arity := 0
  formula := Formula.const false
  input := Fin.elim0

/-- Depth-13 unbalanced chain has exact depth `13`, belongs to both `FormulaValue` and
`MonotoneFormulaValue`, and fails under root short-circuiting or deep right falsification. -/
theorem deep_unbalanced_chain_witnesses :
    deepYesInstance.formula.depth = 13 ∧
    deepYesInstance ∈ FormulaValue ∧
    deepYesInstance ∈ MonotoneFormulaValue ∧
    deepNoInstance ∉ FormulaValue ∧
    deepRightNoInstance ∉ FormulaValue := by
  have hyes : deepYesInstance ∈ FormulaValue := by
    rw [mem_FormulaValue]
    decide
  refine ⟨depth_unbalancedChain 13, hyes, ⟨hyes, isMonotone_unbalancedChain 14⟩, ?_, ?_⟩
  · rw [mem_FormulaValue]
    decide
  · rw [mem_FormulaValue]
    decide

/-- Zero-arity constant boundary checks and separation of `FormulaValue` from
`MonotoneFormulaValue` under the same general encoding `encFormulaValue`. -/
theorem boundary_and_monotone_separation :
    constTrueInstance ∈ MonotoneFormulaValue ∧
    constFalseInstance ∉ FormulaValue ∧
    nonMonotoneYesInstance ∈ FormulaValue ∧
    nonMonotoneYesInstance ∉ MonotoneFormulaValue := by
  refine ⟨⟨?_, Formula.IsMonotone_const true⟩, ?_, ?_, fun h => ?_⟩
  · rw [mem_FormulaValue]
    decide
  · rw [mem_FormulaValue]
    decide
  · rw [mem_FormulaValue]
    decide
  · have hm := h.2
    simp [nonMonotoneYesInstance] at hm

/-- Prefix-parser decode round-trip and encoding injectivity on concrete instances. -/
theorem prefix_decode_and_injectivity :
    PrefixParser.decode (FormulaToken.readToken deepYesInstance.arity)
        deepYesInstance.formula.tokens =
      some deepYesInstance.formula ∧
    PrefixParser.decode (FormulaToken.readToken nonMonotoneYesInstance.arity)
        nonMonotoneYesInstance.formula.tokens =
      some nonMonotoneYesInstance.formula ∧
    encFormulaValue deepYesInstance ≠ encFormulaValue deepNoInstance := by
  obtain ⟨_, hyes, _, hno, _⟩ := deep_unbalanced_chain_witnesses
  refine ⟨PrefixParser.decode_tokens parseFuel_formula_tokens deepYesInstance.formula,
    PrefixParser.decode_tokens parseFuel_formula_tokens nonMonotoneYesInstance.formula,
    fun h => hno (encFormulaValue.injective h ▸ hyes)⟩

/-- Headline membership and reduction theorems instantiate cleanly on the concrete witnesses. -/
theorem headline_membership_and_reduction :
    (∃ f, Turing.MultiTapeTM.ComputableInLogSpace f encFormulaValue Turing.MultiTapeTM.encBool ∧
      f deepYesInstance = true ∧ f deepNoInstance = false) ∧
    (∃ f, Turing.MultiTapeTM.ComputableInLogSpace f encFormulaValue Turing.MultiTapeTM.encBool ∧
      f deepYesInstance = true ∧ f nonMonotoneYesInstance = false) ∧
    FormulaValue ∈ P encFormulaValue ∧
    LogSpaceReducible encFormulaValue encCircuitValue FormulaValue CircuitValue := by
  obtain ⟨_, hyes, hmono, hno, _⟩ := deep_unbalanced_chain_witnesses
  obtain ⟨_, _, _, hnonmono⟩ := boundary_and_monotone_separation
  obtain ⟨f, hf, hmem⟩ := formulaValue_mem_L
  obtain ⟨g, hg, hmemg⟩ := monotoneFormulaValue_mem_L
  refine ⟨⟨f, hf, (hmem deepYesInstance).mp hyes,
      Bool.eq_false_iff.mpr fun h => hno ((hmem deepNoInstance).mpr h)⟩,
    ⟨g, hg, (hmemg deepYesInstance).mp hmono,
      Bool.eq_false_iff.mpr fun h => hnonmono ((hmemg nonMonotoneYesInstance).mpr h)⟩,
    formulaValue_mem_P, formulaValue_logSpaceReducible_circuitValue⟩

end CslibFrontierTests.FormulaValue
