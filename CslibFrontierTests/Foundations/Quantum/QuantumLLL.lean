/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Quantum.QuantumLLL
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for `CslibFrontier.Foundations.Quantum.QuantumLLL`

Concrete overlapping 3-qutrit (`n = 3, q = 3, m = 2`) quantum 2-SAT witness with two rank-1
projectors on overlapping supports `{0, 1}` and `{1, 2}` (`relCodim = 1 / 9`, `d = 1`), exercising
`quantum_lll_asymmetric`, `quantum_lll_symmetric_kQSAT`, `quantum_lll_symmetric_rational`, and
`QuantumSATInstance.IsFrustrationFree`.
-/

public section

namespace CslibFrontierTests.Foundations.Quantum.QuantumLLL

open Matrix Finset Cslib.Quantum Cslib.Quantum.ErrorCorrection

private def rankOneZeroProj (S : Finset (Fin 3)) :
    Matrix (S → Fin 3) (S → Fin 3) ℂ :=
  Matrix.single (fun _ => 0) (fun _ => 0) 1

private theorem rankOneZeroProj_isCodeProjector (S : Finset (Fin 3)) :
    IsCodeProjector (rankOneZeroProj S) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, rankOneZeroProj, Matrix.conjTranspose_single, star_one]
  · rw [rankOneZeroProj, Matrix.single_mul_single_same, one_mul]

private theorem codeDim_rankOneZeroProj (S : Finset (Fin 3)) :
    codeDim (rankOneZeroProj S) = 1 := by
  have htr := (rankOneZeroProj_isCodeProjector S).trace_eq_codeDim
  rw [rankOneZeroProj, Matrix.trace_single_eq_same] at htr
  exact_mod_cast htr.symm

/-- Concrete 3-qutrit (`n = 3, q = 3, m = 2`) quantum 2-SAT instance with overlapping supports
`{0, 1}` and `{1, 2}` and rank-1 bad projectors `|00⟩⟨00|` on each bond (`relCodim = 1 / 9`). -/
def qutritChainInst : QuantumSATInstance 3 3 2 where
  supp := ![{0, 1}, {1, 2}]
  badLocal i := rankOneZeroProj (![{0, 1}, {1, 2}] i)
  isProj _ := rankOneZeroProj_isCodeProjector _

private theorem qutritChainInst_relCodim (i : Fin 2) :
    qutritChainInst.relCodim i = 1 / 9 := by
  rw [qutritChainInst.relCodim_eq i]
  change (codeDim (rankOneZeroProj (![{0, 1}, {1, 2}] i)) : ℝ) /
      (3 : ℝ) ^ (![({0, 1} : Finset (Fin 3)), {1, 2}] i).card = 1 / 9
  rw [codeDim_rankOneZeroProj]
  fin_cases i <;> norm_num

private theorem qutritChainInst_conflictCard (i : Fin 2) :
    (qutritChainInst.conflictNeighbors i).card = 1 := by
  fin_cases i
  · have h : qutritChainInst.conflictNeighbors 0 = {1} := by
      ext j
      rw [qutritChainInst.mem_conflictNeighbors_iff, Finset.mem_singleton]
      change (j ≠ 0 ∧ ¬ Disjoint ({0, 1} : Finset (Fin 3)) (![{0, 1}, {1, 2}] j)) ↔ j = 1
      fin_cases j <;> decide
    simpa [Fin.zero_eta] using congrArg Finset.card h
  · have h : qutritChainInst.conflictNeighbors 1 = {0} := by
      ext j
      rw [qutritChainInst.mem_conflictNeighbors_iff, Finset.mem_singleton]
      change (j ≠ 1 ∧ ¬ Disjoint ({1, 2} : Finset (Fin 3)) (![{0, 1}, {1, 2}] j)) ↔ j = 0
      fin_cases j <;> decide
    simpa [Fin.mk_one] using congrArg Finset.card h

/-- Overlapping 3-qutrit instance satisfies all three Quantum LLL criteria (`asymmetric`,
`e · p · (d + 1) ≤ 1`, and `4 · p · d ≤ 1`), yielding a positive-dimensional frustration-free
solution subspace (`dim ≥ 27 * (5/6)^2 = 18.75`, hence `19 ≤ dim`). -/
example :
    (3 : ℝ) ^ 3 * (∏ _i : Fin 2, (1 - (1 / 6 : ℝ))) ≤
      (Module.finrank ℂ qutritChainInst.solutionSubspace : ℝ) ∧
    0 < Module.finrank ℂ qutritChainInst.solutionSubspace ∧
    qutritChainInst.IsFrustrationFree := by
  have hasym := quantum_lll_asymmetric (by decide : 1 ≤ 3) qutritChainInst
    (fun _ => 1 / 6) (fun _ => by constructor <;> norm_num) fun i => by
      rw [qutritChainInst_relCodim i, Finset.prod_const, qutritChainInst_conflictCard i]
      norm_num
  have hsym := quantum_lll_symmetric_kQSAT (by decide : 1 ≤ 3) qutritChainInst (p := 1 / 9) (d := 1)
    (fun i => (qutritChainInst_relCodim i).le)
    (fun i => (qutritChainInst_conflictCard i).le)
    (by have he := Real.exp_one_lt_d9; linarith)
  have hrat := quantum_lll_symmetric_rational (by decide : 1 ≤ 3) qutritChainInst (p := 1 / 9)
    (d := 1) le_rfl (fun i => (qutritChainInst_relCodim i).le)
    (fun i => (qutritChainInst_conflictCard i).le) (by norm_num)
  exact ⟨hasym.1, hsym.1, hrat.2⟩

end CslibFrontierTests.Foundations.Quantum.QuantumLLL
