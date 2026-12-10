/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Boolean.Formula.B2Equivalence
import CslibFrontier.Computability.Circuit.Boolean.KhrapchenkoDepth

/-!
# Client tests for `CslibFrontier.Computability.Circuit.Boolean.Formula.B2Equivalence`

Concrete boundary and non-vacuity checks exercising De Morgan/`B₂` embeddings, Spira balancing over
`B₂`, the polynomial De Morgan simulation bound, class invariance `FormulaPolyB2 = FormulaPoly =
NC 1`, and the exact `parity` leaf-size (`n` vs. `n ^ 2`) and depth (`k` vs. `2 * k`) separations.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Boolean.Formula.B2Equivalence

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Formula
open Cslib.Circuits.Boolean.SemiCircuit

/-- Binary `XOR` operation in the full binary basis `B₂`. -/
@[expose] def xorOp : (fullSignature 2 Bool).Op := FullOp.fn fun v => v 0 ^^ v 1

theorem arity_xorOp : (fullSignature 2 Bool).Arity xorOp = 2 := rfl

/-- Single-gate `B₂` formula computing two-bit `XOR`. -/
@[expose] def xorFormula : Formula (fullSignature 2 Bool) 2 :=
  Formula.gate₂ (σ := fullSignature 2 Bool) xorOp arity_xorOp (.input 0) (.input 1)

/-- Embedding a 2-leaf De Morgan formula into `B₂` and compiling back preserves evaluation, leaf
size, and the factor-2 binary-gate depth bound. -/
theorem test_roundtrip_two_leaf :
    let F : Formula Boolean.signature 2 := (Formula.input 0).and (Formula.input 1).not
    (b2OfDeMorgan F).eval fullInterpretation ![true, false] = true ∧
      (b2OfDeMorgan F).eval fullInterpretation ![true, true] = false ∧
      (b2OfDeMorgan F).leafSize = 2 ∧
      (b2OfDeMorgan F).depthWith binaryB2Cost = 1 ∧
      (b2ToDeMorgan (b2OfDeMorgan F)).eval interpretation ![true, false] = true ∧
      (b2ToDeMorgan (b2OfDeMorgan F)).depthWith binaryCost ≤ 2 := by
  intro F
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eval_b2OfDeMorgan]; decide
  · rw [eval_b2OfDeMorgan]; decide
  · rw [leafSize_b2OfDeMorgan]; decide
  · rw [depthWith_b2OfDeMorgan]; decide
  · rw [eval_b2ToDeMorgan, eval_b2OfDeMorgan]; decide
  · exact (depthWith_b2ToDeMorgan_le _).trans (by rw [depthWith_b2OfDeMorgan]; decide)

/-- A single `B₂` `XOR` gate compiles to a De Morgan formula of binary-gate depth at most `2` and
balances under Spira's theorem over `B₂`. -/
theorem test_xorFormula_compile_and_balance :
    (b2ToDeMorgan xorFormula).eval interpretation ![true, false] = true ∧
      (b2ToDeMorgan xorFormula).eval interpretation ![true, true] = false ∧
      (b2ToDeMorgan xorFormula).depthWith binaryCost ≤ 2 ∧
      ∃ G : Formula (fullSignature 2 Bool) 2,
        (∀ x, G.eval fullInterpretation x = xorFormula.eval fullInterpretation x) ∧
        G.depthWith binaryB2Cost ≤ 4 := by
  have hd : xorFormula.depthWith binaryB2Cost = 1 := by
    rw [xorFormula, depthWith_gate₂]
    decide
  have hls : xorFormula.leafSize = 2 := by
    rw [xorFormula, leafSize_gate₂]
    decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eval_b2ToDeMorgan, xorFormula, eval_gate₂]; decide
  · rw [eval_b2ToDeMorgan, xorFormula, eval_gate₂]; decide
  · exact (depthWith_b2ToDeMorgan_le xorFormula).trans (by rw [hd])
  · obtain ⟨G, hG, hGd⟩ := exists_b2Formula_depthWith_le_four_mul_clog xorFormula
    exact ⟨G, hG, hGd.trans (by rw [hls]; decide)⟩

/-- Exact `B₂` vs. De Morgan separations on `parity` at boundary (`n = 0, 1`) and `n = 2 ^ 2 = 4`,
together with the polynomial De Morgan simulation bound. -/
theorem test_parity_separations :
    b2FormulaSize (parity 0) = 0 ∧
      b2FormulaSize (parity 1) = 1 ∧
      b2FormulaSize (parity 4) = 4 ∧
      b2FormulaDepth (parity 1) = 0 ∧
      b2FormulaDepth (parity 4) = 2 ∧
      formulaDepth (parity 4) = 4 ∧
      16 ≤ formulaSize (parity 4) ∧
      formulaSize (parity 4) ≤ 2 ^ 16 := by
  refine ⟨b2FormulaSize_parity 0, b2FormulaSize_parity 1, b2FormulaSize_parity 4,
    b2FormulaDepth_parity_two_pow 0, b2FormulaDepth_parity_two_pow 2, ?_, ?_, ?_⟩
  · exact formulaDepth_parity_two_pow 2
  · have h := sq_b2FormulaSize_parity_le_formulaSize 4
    rw [b2FormulaSize_parity] at h
    exact h
  · have h := formulaSize_le_two_pow_eight_mul_clog_b2 (parity 4)
    rw [b2FormulaSize_parity] at h
    exact h.trans (by decide)

/-- Witnessing `(0 : Language Bool) ∈ FormulaPolyB2` directly via `Formula.size` over `B₂` and
transferring to `FormulaPoly` and `NC 1`. -/
theorem test_zero_mem_FormulaPolyB2 :
    (0 : Language Bool) ∈ FormulaPolyB2 ∧
      (0 : Language Bool) ∈ FormulaPoly ∧
      (0 : Language Bool) ∈ NC 1 := by
  have h0 : (0 : Language Bool) ∈ FormulaPolyB2 := by
    rw [mem_FormulaPolyB2_iff_exists_formulas_size]
    refine ⟨fun _ => b2OfDeMorgan (Formula.const false),
      fun _ => 2, PolynomiallyBounded.const 2, fun _ => ⟨?_, fun _ => ?_⟩⟩
    · exact (size_b2OfDeMorgan_le _).trans (by simp)
    · rw [eval_b2OfDeMorgan, eval_const, Language.slice_zero]
  exact ⟨h0, FormulaPolyB2_eq_FormulaPoly ▸ h0, FormulaPolyB2_eq_NC_one ▸ h0⟩

end CslibFrontierTests.Computability.Circuit.Boolean.Formula.B2Equivalence
