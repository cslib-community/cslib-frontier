/-
Copyright (c) 2026 Nissan Hajaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Formula.Composition
import Mathlib.Tactic.FinCases

/-!
# Tests for block composition of Boolean functions and formulas

Concrete evaluation, exactness, and boundary witnesses for
`CslibFrontier.Computability.Circuit.Formula.Composition`:

* Semantic evaluation and monotonicity of `AND₂ ⋄ OR₂` on `BitString (2 * 2)`.
* Syntactic `Formula.blockCompose` on De Morgan `AND₂` and `OR₂`: exact `leafSize = 4`,
  `size = 3`, `NoNullary`, and exact weighted depth `1 + 1 = 2`.
* Necessity of `NoNullary` for exact depth addition: composing a nullary `const true` gate with
  `OR₂` gives strict inequality `0 < 0 + 1`.
* Concrete instantiations of `Boolean.formulaDepth_blockCompose_le`,
  `Boolean.formulaSize_blockCompose_le`, and `Monotone.eformulaDepth_blockCompose_le` (both
  monotone and non-monotone `⊤` cases).
-/

namespace Cslib.Tests.FormulaComposition

open Cslib Cslib.BooleanFunction Cslib.Circuits
open scoped Cslib.Circuits

/-- `AND₂ ⋄ OR₂` evaluates to `true` when each 2-bit block has a `true`, and `false` when the
second block is all `false`. -/
example :
    let and2 : BooleanFunction 2 := fun x => x 0 && x 1
    let or2 : BooleanFunction 2 := fun x => x 0 || x 1
    (and2 ⋄ or2) ![true, false, false, true] = true ∧
    (and2 ⋄ or2) ![true, false, false, false] = false := by
  decide

/-- Monotonicity of `AND₂ ⋄ OR₂` via `monotone_blockCompose`. -/
example :
    let and2 : BooleanFunction 2 := fun x => x 0 && x 1
    let or2 : BooleanFunction 2 := fun x => x 0 || x 1
    Monotone (and2 ⋄ or2) := by
  intro and2 or2
  refine monotone_blockCompose ?_ ?_
  · intro x y hxy
    have h0 := hxy 0
    have h1 := hxy 1
    change (x 0 && x 1) ≤ (y 0 && y 1)
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hy0 : y 0 <;> cases hy1 : y 1 <;>
      simp_all
  · intro x y hxy
    have h0 := hxy 0
    have h1 := hxy 1
    change (x 0 || x 1) ≤ (y 0 || y 1)
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hy0 : y 0 <;> cases hy1 : y 1 <;>
      simp_all

/-- Exact leaf-size, node-size, and weighted-depth laws on `fAnd2.blockCompose fOr2` (no nullary
gates). -/
example :
    let fAnd2 : Formula Boolean.signature 2 :=
      Formula.gate .and ![Formula.input 0, Formula.input 1]
    let fOr2 : Formula Boolean.signature 2 :=
      Formula.gate .or ![Formula.input 0, Formula.input 1]
    (fAnd2.blockCompose fOr2).leafSize = 4 ∧
    (fAnd2.blockCompose fOr2).size = 3 ∧
    (fAnd2.blockCompose fOr2).NoNullary ∧
    (fAnd2.blockCompose fOr2).depthWith Boolean.binaryCost =
      fAnd2.depthWith Boolean.binaryCost + fOr2.depthWith Boolean.binaryCost := by
  intro fAnd2 fOr2
  have hNoF : fAnd2.NoNullary := by
    refine ⟨by decide, fun j => ?_⟩
    fin_cases j <;> trivial
  have hNoG : fOr2.NoNullary := by
    refine ⟨by decide, fun j => ?_⟩
    fin_cases j <;> trivial
  refine ⟨?_, ?_, hNoF.blockCompose hNoG,
    Formula.depthWith_blockCompose_of_noNullary Boolean.binaryCost hNoF fOr2⟩
  · simp only [Formula.leafSize_blockCompose, fAnd2, fOr2, Formula.leafSize_gate, Fin.sum_univ_two]
    decide
  · simp only [Formula.size_blockCompose, fAnd2, fOr2, Formula.size_gate, Formula.leafSize_gate,
      Fin.sum_univ_two]
    decide

/-- Boundary witness showing `NoNullary` is necessary for exact depth addition: composing the
nullary constant formula `const true` with `fOr2` has weighted depth `0 < 0 + 1`. -/
example :
    let fConst : Formula Boolean.signature 2 := Formula.gate (.const true) Fin.elim0
    let fOr2 : Formula Boolean.signature 2 :=
      Formula.gate .or ![Formula.input 0, Formula.input 1]
    (fConst.blockCompose fOr2).depthWith Boolean.binaryCost <
      fConst.depthWith Boolean.binaryCost + fOr2.depthWith Boolean.binaryCost := by
  intro fConst fOr2
  have h0 : (fConst.blockCompose fOr2).depthWith Boolean.binaryCost = 0 := by
    simp [fConst, Formula.blockCompose_gate, Formula.depthWith_gate, Boolean.binaryCost]
  have h1 : fConst.depthWith Boolean.binaryCost = 0 := by
    simp [fConst, Formula.depthWith_gate, Boolean.binaryCost]
  have h2 : fOr2.depthWith Boolean.binaryCost = 1 := by
    simp [fOr2, Formula.depthWith_gate, Formula.depthWith_input, Boolean.binaryCost,
      Fin.univ_succ]
  omega

/-- Concrete De Morgan and monotone composition upper bounds on `AND₂ ⋄ OR₂` and on a non-monotone
outer negation (`⊤` branch of `eformulaDepth_blockCompose_le`). -/
example :
    let and2 : BooleanFunction 2 := fun x => x 0 && x 1
    let or2 : BooleanFunction 2 := fun x => x 0 || x 1
    Boolean.formulaDepth (and2 ⋄ or2) ≤ Boolean.formulaDepth and2 + Boolean.formulaDepth or2 ∧
    Boolean.formulaSize (and2 ⋄ or2) ≤ Boolean.formulaSize and2 * Boolean.formulaSize or2 ∧
    Monotone.eformulaDepth (and2 ⋄ or2) ≤
      Monotone.eformulaDepth and2 + Monotone.eformulaDepth or2 ∧
    Monotone.eformulaDepth ((fun x : BitString 1 => !x 0) ⋄ or2) ≤
      Monotone.eformulaDepth (fun x : BitString 1 => !x 0) + Monotone.eformulaDepth or2 :=
  ⟨Boolean.formulaDepth_blockCompose_le _ _,
    Boolean.formulaSize_blockCompose_le _ _,
    Monotone.eformulaDepth_blockCompose_le _ _,
    Monotone.eformulaDepth_blockCompose_le _ _⟩

end Cslib.Tests.FormulaComposition
