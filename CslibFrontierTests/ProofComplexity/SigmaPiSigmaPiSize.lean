/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.SigmaPiSigmaPiSize
import Mathlib.Algebra.Field.ZMod

/-!
# Tests: the size of semantic `ΣΠΣΠ[w]` refutations

On one part of two variables, the product of the two variables is a top product term in the
`n`-division ideal, so it is not counted by the size modulo the ideal, while it is a non-zero
function on the cube.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.ProofComplexity.SigmaPiSigmaPiSize

open Module Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.PC Cslib.Logic.PL.SemanticPC

/-- The variable at `p`, on the cube of one part of two variables. -/
private def v (p : Fin 1 × Fin 2) (x : Fin 1 × Fin 2 → Bool) : ZMod 2 :=
  bitVal (ZMod 2) (x p)

/-- A line with two top product terms: the product of the two variables, and the first variable. -/
private def lines : Fin 1 → SigmaPiSigmaPi (Fin 1 × Fin 2) :=
  ![[[v (0, 0), v (0, 1)], [v (0, 0)]]]

/-- The product of the two variables of the part lies in the `n`-division ideal. -/
private theorem eval_pair_mem :
    PiSigmaPi.eval [v (0, 0), v (0, 1)] ∈ nDivisionIdeal (Fin 1) (Fin 2) := by
  rw [mem_nDivisionIdeal_iff]
  intro x hx
  have h := hx 0 0 1
  simp only [PiSigmaPi.eval, List.prod_cons, List.prod_nil, mul_one, Pi.mul_apply, v]
  cases h0 : x (0, 0) <;> cases h1 : x (0, 1) <;> simp_all

/-- The first variable does not lie in the `n`-division ideal: it is `1` at the point where only
it is true. -/
private theorem eval_single_notMem :
    PiSigmaPi.eval [v (0, 0)] ∉ nDivisionIdeal (Fin 1) (Fin 2) := by
  rw [mem_nDivisionIdeal_iff]
  intro h
  have hx : (fun p => decide (p = ((0, 0) : Fin 1 × Fin 2))) ∈ nDivisionPoints (Fin 1) (Fin 2) := by
    intro i t t' ht ht'
    simp only [decide_eq_true_eq, Prod.mk.injEq] at ht ht'
    rw [ht.2, ht'.2]
  have := h _ hx
  simp [PiSigmaPi.eval, v] at this

/-- The product of the two variables is a non-zero function on the cube: it is `1` where both
variables are true. -/
example : PiSigmaPi.eval [v (0, 0), v (0, 1)] ≠ 0 := fun h => by
  have := congrFun h fun _ => true
  simp [PiSigmaPi.eval, v] at this

/-- Modulo the `n`-division ideal, the line has one class of top product terms: the product of the
two variables is `0` there. -/
example : (topProductClasses (nDivisionIdeal (Fin 1) (Fin 2)) lines).ncard = 1 := by
  have : topProductClasses (nDivisionIdeal (Fin 1) (Fin 2)) lines =
      {Ideal.Quotient.mk _ (PiSigmaPi.eval [v (0, 0)])} := by
    ext c
    simp only [topProductClasses, lines, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      Fin.exists_fin_one, Matrix.cons_val_fin_one, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left]
    constructor
    · rintro ⟨hc, h | h⟩
      · exact (hc (h ▸ Ideal.Quotient.eq_zero_iff_mem.2 eval_pair_mem)).elim
      · exact h.symm
    · rintro rfl
      exact ⟨fun h => eval_single_notMem (Ideal.Quotient.eq_zero_iff_mem.1 h), Or.inr rfl⟩
  rw [this, Set.ncard_singleton]

end CslibFrontierTests.ProofComplexity.SigmaPiSigmaPiSize
