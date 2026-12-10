/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Arithmetic.Permanent
import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.FormulaWitness
import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.SelectorGadget
import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.VNPComplete
import CslibFrontier.Foundations.Data.Matrix.Permanent
import CslibFrontier.Foundations.Data.Matrix.Permanent.Blocks
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

/-!
# Tests for Permanent Selector Gadget, Formula Witness, and Characteristic-2 Boundary

Concrete witnesses for `permanent_mergeMatrix` (including non-idempotence counterexample `y = 2`),
repeated-selector elimination, `exists_booleanSum_formula_of_circuit` over `ℤ` and `ZMod 2`, and
the characteristic-2 `permFamily = detFamily` boundary.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Arithmetic.Permanent.SelectorGadget

open Cslib.Circuits.Arithmetic MvPolynomial

/-! ### Concrete `permanent_mergeMatrix` checks (disjoint, shared-row, shared-col) -/

/-- Disjoint positions `(0, 0)` and `(1, 1)` over `ℚ` (`y = 1` and `y = 0`). -/
example :
    (mergeMatrix !![(1 : ℚ), 3; 5, 1] 0 0 1 1 (1 / 2) 1).permanent =
      (!![(1 : ℚ), 3; 5, 1]).permanent ∧
    (mergeMatrix !![(0 : ℚ), 3; 5, 0] 0 0 1 1 (1 / 2) 0).permanent =
      (!![(0 : ℚ), 3; 5, 0]).permanent :=
  ⟨permanent_mergeMatrix _ 0 0 1 1 (by decide) (by norm_num) (by norm_num) rfl rfl,
   permanent_mergeMatrix _ 0 0 1 1 (by decide) (by norm_num) (by norm_num) rfl rfl⟩

/-- Shared-row boundary case (`i₁ = i₂ = 0`) over `ZMod 3` (`half = 2`, `2 * 2 = 1`). -/
example :
    (mergeMatrix !![(1 : ZMod 3), 1; 2, 1] 0 0 0 1 2 1).permanent =
      (!![(1 : ZMod 3), 1; 2, 1]).permanent :=
  permanent_mergeMatrix _ 0 0 0 1 (by decide) (by decide) (by decide) rfl rfl

/-- Shared-column boundary case (`j₁ = j₂ = 0`) over `ZMod 3`. -/
example :
    (mergeMatrix !![(1 : ZMod 3), 2; 1, 2] 0 0 1 0 2 1).permanent =
      (!![(1 : ZMod 3), 2; 1, 2]).permanent :=
  permanent_mergeMatrix _ 0 0 1 0 (by decide) (by decide) (by decide) rfl rfl

/-- Boundary witness: `permanent_mergeMatrix` fails without idempotence (`y = 2` gives `2 ≠ 4`). -/
example :
    (mergeMatrix !![(2 : ℚ), 0; 0, 2] 0 0 1 1 (1 / 2) 2).permanent ≠
      (!![(2 : ℚ), 0; 0, 2]).permanent := by
  have hA : (!![(2 : ℚ), 0; 0, 2]).permanent = 4 := by
    rw [Matrix.permanent_succ_row_zero, Fin.sum_univ_two]
    simp
    norm_num
  have hM : (mergeMatrix !![(2 : ℚ), 0; 0, 2] 0 0 1 1 (1 / 2) 2).permanent = 2 := by
    let e4 : Fin 2 ⊕ Fin 2 ≃ Fin 4 :=
      { toFun := Sum.elim ![0, 1] ![2, 3]
        invFun := ![.inl 0, .inl 1, .inr 0, .inr 1]
        left_inv := by decide
        right_inv := by decide }
    let eRow : Fin 2 ⊕ (Fin 2 ⊕ Fin 2) ≃ Fin 2 ⊕ Fin 4 := Equiv.sumCongr (.refl _) e4
    let eCol : Fin 2 ⊕ (Fin 2 ⊕ Fin 2) ≃ Fin 2 ⊕ Fin 4 :=
      (Equiv.sumAssoc _ _ _).symm.trans
        ((Equiv.sumCongr (Equiv.sumComm _ _) (.refl _)).trans
          ((Equiv.sumAssoc _ _ _).trans eRow))
    let M := mergeMatrix !![(2 : ℚ), 0; 0, 2] 0 0 1 1 (1 / 2) 2
    change M.permanent = 2
    rw [← Matrix.permanent_submatrix_equiv_equiv eRow eCol M]
    have hmat : M.submatrix eRow eCol =
        Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℚ) 0
          (Matrix.of fun r c => M (eRow (.inr r)) (eCol (.inl c)))
          (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℚ)
            !![1, -1; 1, -1] 0 !![1, 1; 0, 2]) := by
      ext (r | (r | r)) (c | (c | c)) <;> fin_cases r <;> fin_cases c <;>
        simp [M, eRow, eCol, e4, mergeMatrix, eraseTwo, gadgetMatrix]
    rw [hmat, Matrix.permanent_fromBlocks_zero₁₂, Matrix.permanent_fromBlocks_zero₂₁,
      Matrix.permanent_one, one_mul, one_mul, Matrix.permanent_succ_row_zero, Fin.sum_univ_two]
    simp
  rw [hM, hA]
  norm_num

/-! ### Concrete `booleanSum_succ` and `isProjection_booleanSum_permanent` witnesses -/

example :
    booleanSum 2 (X 0 * X 1 * X 2 : MvPolynomial (Fin (1 + 2)) ℚ) =
      booleanSum 1 (booleanSum 1 (X 0 * X 1 * X 2 : MvPolynomial (Fin (1 + 2)) ℚ)) :=
  booleanSum_succ _

/-- Concrete repeated-selector elimination over `ℚ`: a `2 × 2` permanent with selector `y₁`
occurring twice and selector `y₂` occurring once sums out to a projection of the `20 × 20` generic
permanent (`4 * 2 ^ 2 + 2 + 2 = 20`). -/
example :
    let M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin (1 + 2)) ℚ) :=
      !![X 1, X 0; X 2, X 1]
    IsProjection (booleanSum 2 M.permanent) (genericMatrix ℚ 20).permanent := by
  intro M
  have hM : IsSubstMatrix M := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨.inl 1, rfl⟩
    · exact ⟨.inl 0, rfl⟩
    · exact ⟨.inl 2, rfl⟩
    · exact ⟨.inl 1, rfl⟩
  have hproj : IsProjection M.permanent (genericMatrix ℚ 2).permanent :=
    isProjection_permanent_iff_exists_isSubstMatrix.2 ⟨M, hM, rfl⟩
  exact isProjection_booleanSum_permanent (half := (1 / 2 : ℚ)) (by norm_num) hproj

/-- Concrete repeated-selector elimination over `ZMod 3` (`half = 2`). -/
example :
    let M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin (1 + 2)) (ZMod 3)) :=
      !![X 1, X 1; X 1, X 2]
    IsProjection (booleanSum 2 M.permanent) (genericMatrix (ZMod 3) 20).permanent := by
  intro M
  have hM : IsSubstMatrix M := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨.inl 1, rfl⟩
    · exact ⟨.inl 1, rfl⟩
    · exact ⟨.inl 1, rfl⟩
    · exact ⟨.inl 2, rfl⟩
  have hproj : IsProjection M.permanent (genericMatrix (ZMod 3) 2).permanent :=
    isProjection_permanent_iff_exists_isSubstMatrix.2 ⟨M, hM, rfl⟩
  exact isProjection_booleanSum_permanent (half := (2 : ZMod 3)) (by decide) hproj

end CslibFrontierTests.Computability.Circuit.Arithmetic.Permanent.SelectorGadget

namespace CslibFrontierTests.PermanentFormulaWitness

open Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

/-- Concrete 3-gate arithmetic circuit computing `(X 0 + X 1) * (X 0 + 1)` over any commutative
ring `K`. -/
private def sampleCircuit (K : Type*) [CommRing K] : Circuit (arithSignature K) 2 1 where
  program :=
    let p0 : Program (arithSignature K) 2 1 :=
      Program.empty.gate ⟨.const 1, Fin.elim0⟩
    let p1 : Program (arithSignature K) 2 2 :=
      p0.gate ⟨.add, ![.input 0, .input 1]⟩
    let p2 : Program (arithSignature K) 2 3 :=
      p1.gate ⟨.add, ![.input 0, .gate 0]⟩
    p2.gate ⟨.mul, ![.gate 1, .gate 2]⟩
  outputs := ![.gate 3]

private theorem sampleCircuit_poly (K : Type*) [CommRing K] :
    (sampleCircuit K).polynomial 0 = (X 0 + X 1) * (X 0 + 1) := by
  let p0 : Program (arithSignature K) 2 1 := Program.empty.gate ⟨.const 1, Fin.elim0⟩
  let p1 : Program (arithSignature K) 2 2 := p0.gate ⟨.add, ![.input 0, .input 1]⟩
  let p2 : Program (arithSignature K) 2 3 := p1.gate ⟨.add, ![.input 0, .gate 0]⟩
  let p3 : Program (arithSignature K) 2 4 := p2.gate ⟨.mul, ![.gate 1, .gate 2]⟩
  have h0 : p0.eval (arithInterpretationWith K C) X (Fin.last 0) = 1 := by
    dsimp only [p0]
    rw [Program.eval_gate_last]
    simp [Line.eval, arithInterpretationWith]
  have h1 : p1.eval (arithInterpretationWith K C) X (Fin.last 1) = X 0 + X 1 := by
    dsimp only [p1]
    rw [Program.eval_gate_last]
    simp [Line.eval, arithInterpretationWith]
  have h2 : p2.eval (arithInterpretationWith K C) X (Fin.last 2) = X 0 + 1 := by
    dsimp only [p2]
    rw [Program.eval_gate_last]
    simp only [Line.eval, arithInterpretationWith, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Wire.elim_input, Wire.elim_gate]
    dsimp only [p1]
    rw [show (0 : Fin 2) = Fin.castSucc (Fin.last 0) from rfl, Program.eval_gate_castSucc, h0]
  change p3.eval (arithInterpretationWith K C) X (Fin.last 3) = _
  dsimp only [p3]
  rw [Program.eval_gate_last]
  simp only [Line.eval, arithInterpretationWith, Function.comp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Wire.elim_gate]
  rw [show (1 : Fin 3) = Fin.castSucc (Fin.last 1) from rfl, show p2 = p1.gate _ from rfl,
    Program.eval_gate_castSucc, h1, show (2 : Fin 3) = Fin.last 2 from rfl]
  exact congrArg ((X 0 + X 1) * ·) h2

private theorem totalDegree_sampleCircuit (K : Type*) [CommRing K] [Nontrivial K] :
    ((sampleCircuit K).polynomial 0).totalDegree ≤ 2 := by
  rw [sampleCircuit_poly]
  calc ((X 0 + X 1 : MvPolynomial (Fin 2) K) * (X 0 + 1)).totalDegree
      ≤ (X 0 + X 1 : MvPolynomial (Fin 2) K).totalDegree +
        (X 0 + 1 : MvPolynomial (Fin 2) K).totalDegree := totalDegree_mul _ _
    _ ≤ 1 + 1 := Nat.add_le_add
        ((totalDegree_add _ _).trans
          (max_le (totalDegree_X (R := K) (0 : Fin 2)).le
            (totalDegree_X (R := K) (1 : Fin 2)).le))
        ((totalDegree_add _ _).trans
          (max_le (totalDegree_X (R := K) (0 : Fin 2)).le (by simp)))
    _ = 2 := rfl

/-- Over `ℤ`, the concrete degree-2 circuit `sampleCircuit ℤ` equals the Boolean sum of a formula
with at most `63` Boolean variables (`(2 + 1)³ + (2 + 1)² * 4 = 63`). -/
example :
    ∃ (m : ℕ) (F : Formula (arithSignature ℤ) (2 + m)),
      m ≤ 63 ∧
      booleanSum m (F.eval (arithInterpretationWith ℤ C) X) = (X 0 + X 1) * (X 0 + 1) := by
  obtain ⟨m, F, hm, -, hsum⟩ :=
    exists_booleanSum_formula_of_circuit (sampleCircuit ℤ) (totalDegree_sampleCircuit ℤ)
  refine ⟨m, F, ?_, hsum.trans (sampleCircuit_poly ℤ)⟩
  simpa [sampleCircuit, Circuit.size] using hm

/-- Over `ZMod 2` (characteristic 2), `exists_booleanSum_formula_of_circuit` still produces an exact
Boolean-sum formula witness for `(X 0 + X 1) * (X 0 + 1)`. -/
example :
    ∃ (m : ℕ) (F : Formula (arithSignature (ZMod 2)) (2 + m)),
      m ≤ 63 ∧
      booleanSum m (F.eval (arithInterpretationWith (ZMod 2) C) X) = (X 0 + X 1) * (X 0 + 1) := by
  obtain ⟨m, F, hm, -, hsum⟩ :=
    exists_booleanSum_formula_of_circuit (sampleCircuit (ZMod 2)) (totalDegree_sampleCircuit _)
  refine ⟨m, F, ?_, hsum.trans (sampleCircuit_poly (ZMod 2))⟩
  simpa [sampleCircuit, Circuit.size] using hm

end CslibFrontierTests.PermanentFormulaWitness

namespace CslibFrontierTests.Computability.Circuit.Arithmetic.Permanent.VNPComplete

open Cslib.Circuits.Arithmetic

/-- Characteristic-2 boundary: `2` has no inverse in `ZMod 2` and `permFamily (ZMod 2)` equals
`detFamily (ZMod 2)` (`permanent = det` in characteristic `2`). -/
example :
    (¬ ∃ half : ZMod 2, 2 * half = 1) ∧ permFamily (ZMod 2) = detFamily (ZMod 2) := by
  refine ⟨by decide, ?_⟩
  cases h : permFamily (ZMod 2)
  cases h' : detFamily (ZMod 2)
  have hpoly : ∀ n, (genericMatrix (ZMod 2) n).permanent = (genericMatrix (ZMod 2) n).det := by
    intro n
    rw [Matrix.permanent, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · simp [hs]
    · simp only [hs, Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_zsmul]
      ext m
      simp [CharTwo.neg_eq]
  rw [← h, ← h']
  dsimp only [permFamily, detFamily]
  congr 1
  funext n
  exact hpoly n


end CslibFrontierTests.Computability.Circuit.Arithmetic.Permanent.VNPComplete
