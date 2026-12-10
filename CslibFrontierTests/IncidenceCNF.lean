/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.SingleCycle
import CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.Unconditional
import CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.Vandermonde
-- `import all` reads the unexposed body of `incidenceVerifier` and its private output formulas
-- `outF` and `bitF`, to evaluate the verifier's circuit on concrete guesses.
import all CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.Verifier
import CslibFrontier.Foundations.Data.Matrix.HamiltonianCycleSplit

/-! Concrete boundary and evaluation tests for the incidence-graph 2-CNF development:
Boolean and non-Boolean evaluations of `H` and `P`, cycle-cover solutions, permutation matrices and
asymmetric `Matrix.splitVertex`, Vandermonde minor tables on and off the middle layer, and concrete
guesses on the Section 11 verifier circuit. -/

set_option linter.privateModule false

namespace CslibFrontierTests.IncidenceCNF

open Cslib Cslib.Circuits Cslib.Circuits.IncidenceCNF BitString MvPolynomial

/-! ### `H` and `P` on small graphs -/

example : H (Fin 3) (fun _ => true) = true := (H_eq_true_iff _).mpr fun _ => .inl rfl

example : H (Fin 2) (fun _ => false) = false := by
  refine Bool.eq_false_iff.mpr fun h => ?_
  rcases (H_eq_true_iff _).mp h ⟨s(0, 1), by simp⟩ with h | h
  · exact Bool.false_ne_true h
  · exact Bool.false_ne_true (h 0 (Sym2.mem_mk_left _ _))

-- Non-Boolean edge value `5` on an uncovered edge.
example : MvPolynomial.eval (Sum.elim ![(1 : ℚ), 0] fun _ => 5) (P (Fin 2) ℚ) = 5 := by
  have he : ∀ e : Edge (Fin 2), e = ⟨s(0, 1), by simp⟩ := by decide
  rw [eval_P, Fintype.sum_eq_single ![true, false]]
  · rw [Fintype.prod_eq_single ⟨s(0, 1), by simp⟩ fun e h => absurd (he e) h]
    simp [Fin.prod_univ_two, Inside, Sym2.mem_iff]
  · intro x hx
    refine mul_eq_zero_of_left ?_ _
    rw [Fin.prod_univ_two]
    have hx' : ¬(x 0 = true ∧ x 1 = false) := fun ⟨h0, h1⟩ =>
      hx (funext fun i => by fin_cases i <;> simp [h0, h1])
    cases h0 : x 0 <;> cases h1 : x 1 <;> simp_all

/-! ### Hamiltonian cycle covers and vertex splitting -/

example : (Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) : ℤ) = -1 := by
  rw [Equiv.Perm.sign_eq_prod_inversions]
  decide

example : CycleCover.IsSolution (0 : Fin 3) (CycleCover.enc (finRotate 3) ∅) :=
  (CycleCover.isSolution_iff 0 _).mpr ⟨finRotate 3, ∅, by decide, by simp, by simp, rfl⟩

example :
    (finRotate 3).matrixBits = ![false, true, false, false, false, true, true, false, false] := by
  decide

example :
    Matrix.splitVertex !![(1 : ℚ), 2; 3, 4] 0 (some 0) none = 1 ∧
    Matrix.splitVertex !![(1 : ℚ), 2; 3, 4] 0 (some 0) (some 1) = 0 ∧
    Matrix.splitVertex !![(1 : ℚ), 2; 3, 4] 0 none (some 1) = 2 := by
  simp [Matrix.splitVertex]

/-! ### Vandermonde minor tables on and off the middle layer -/

private theorem minorTable_one :
    (Matrix.rectVandermonde ![(0 : ℚ), 1] 1 1).transpose.minorTable ![true, false] = 1 := by
  rw [Matrix.minorTable_rectVandermonde _ _ (by decide)]
  refine Finset.prod_eq_one fun q _ => ?_
  rcases q with ⟨⟨a, b⟩, hab⟩
  fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | simp

private theorem injective_v : Function.Injective (![0, 1] : Fin 2 → ℚ) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all

-- Nonzero on the middle layer `|x| = 1`, zero off the middle layer `|x| = 2`.
example :
    MvPolynomial.eval (vdmPoint ℚ (![0, 1] : Fin 2 → ℚ) 2 2 (BitString.bitPoint ![true, false]))
      (P (VdmV 2) ℚ) ≠ 0 := by
  rw [eval_P_vdmPoint injective_v (by norm_num) (by norm_num)]
  refine mul_ne_zero (vdmConst_ne_zero injective_v (by norm_num) (by norm_num)
    fun i j _ _ h => Nat.pow_right_injective le_rfl (by exact_mod_cast h)) ?_
  rw [show Nat.succ 1 / 2 = 1 from rfl, minorTable_one]
  exact one_ne_zero

example :
    MvPolynomial.eval (vdmPoint ℚ (![0, 1] : Fin 2 → ℚ) 2 2 (BitString.bitPoint ![true, true]))
      (P (VdmV 2) ℚ) = 0 := by
  rw [eval_P_vdmPoint injective_v (by norm_num) (by norm_num),
    Matrix.minorTable_of_card_ne _ (by decide), mul_zero]

/-! ### Section 11 verifier circuit on concrete guesses -/

example : (incidenceVerifier 2 ℚ).accepts ![true, false, false, true] = true := by
  change (Circuit.pi (m := 2 + Nat.choose 2 2 + 1 + 1) fun j =>
    (outF 2 j).toCircuit).eval fullInterpretation ![true, false, false, true] 0 = true
  simp only [Circuit.eval_pi, Formula.eval_toCircuit, outF_zero]
  decide

example : (incidenceVerifier 2 ℚ).accepts ![true, false, true, false] = false := by
  change (Circuit.pi (m := 2 + Nat.choose 2 2 + 1 + 1) fun j =>
    (outF 2 j).toCircuit).eval fullInterpretation ![true, false, true, false] 0 = false
  simp only [Circuit.eval_pi, Formula.eval_toCircuit, outF_zero]
  decide

example : (incidenceVerifier 2 ℚ).bit ![true, false, false, true] (Fin.last _) = true := by
  change (Circuit.pi (m := 2 + Nat.choose 2 2 + 1 + 1) fun j =>
    (outF 2 j).toCircuit).eval fullInterpretation ![true, false, false, true]
      (Fin.last (2 + Nat.choose 2 2)).succ = true
  simp only [Circuit.eval_pi, Formula.eval_toCircuit, outF_succ, bitF, Fin.lastCases_last]
  decide

example : (incidenceVerifier 2 ℚ).bit ![false, false, true, true] (Fin.last _) = false := by
  change (Circuit.pi (m := 2 + Nat.choose 2 2 + 1 + 1) fun j =>
    (outF 2 j).toCircuit).eval fullInterpretation ![false, false, true, true]
      (Fin.last (2 + Nat.choose 2 2)).succ = false
  simp only [Circuit.eval_pi, Formula.eval_toCircuit, outF_succ, bitF, Fin.lastCases_last]
  decide

example : eval (bitPoint fun _ => false) (incidenceVerifier 2 ℚ).value = 0 := by
  rw [value_incidenceVerifier, eval_multilinearExtension]
  simp only [fn, H, bitVal, Function.comp_apply, Bool.false_eq_true, or_self, imp_false,
    Fin.forall_fin_two, Fin.isValue, Subtype.forall, decide_eq_true_eq, ite_eq_right_iff,
    one_ne_zero, not_forall, not_and, Decidable.not_not]
  exact ⟨s(0, 1), by simp, by simp⟩

example : eval (bitPoint fun _ => true) (incidenceVerifier 2 ℚ).value = 1 := by
  rw [value_incidenceVerifier, eval_multilinearExtension]
  simp [fn, H, bitVal]

end CslibFrontierTests.IncidenceCNF
