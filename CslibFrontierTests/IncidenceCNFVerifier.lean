/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module

-- `import all` reads the unexposed body of `incidenceVerifier` and its private output formulas
-- `outF` and `bitF`, to evaluate the verifier's circuit on concrete guesses.
import all CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.Verifier
import CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.Dichotomy

/-! Tests for the verifier of Section 11 on two vertices: its circuit evaluated on concrete
guesses, and its value at concrete points; and the Section 11 transfer from the bound that
`IncidenceCNF/Dichotomy.lean` derives from either case bound. -/

set_option linter.privateModule false

namespace CslibFrontierTests.IncidenceCNFVerifier

open Cslib Cslib.Circuits Cslib.Circuits.IncidenceCNF BitString MvPolynomial

-- The guesses list `I` and then `J`. With `I = {0}` and `J = {1}` the sets are disjoint, so the
-- verifier accepts.
example : (incidenceVerifier 2 ℚ).accepts ![true, false, false, true] = true := by
  change (Circuit.pi (m := 2 + Nat.choose 2 2 + 1 + 1) fun j =>
    (outF 2 j).toCircuit).eval fullInterpretation ![true, false, false, true] 0 = true
  simp only [Circuit.eval_pi, Formula.eval_toCircuit, outF_zero]
  decide

-- With `I = J = {0}` the sets meet, so the verifier rejects.
example : (incidenceVerifier 2 ℚ).accepts ![true, false, true, false] = false := by
  change (Circuit.pi (m := 2 + Nat.choose 2 2 + 1 + 1) fun j =>
    (outF 2 j).toCircuit).eval fullInterpretation ![true, false, true, false] 0 = false
  simp only [Circuit.eval_pi, Formula.eval_toCircuit, outF_zero]
  decide

-- With `J = {1}`, `|J| = 1` is odd, so the parity bit (the last listed bit) is set; with
-- `J = {0, 1}` it is clear.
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

-- `P_2` vanishes at the all-false point (the edge is neither marked nor covered) and is one at the
-- all-true point.
example : eval (bitPoint fun _ => false) (incidenceVerifier 2 ℚ).value = 0 := by
  rw [value_incidenceVerifier, eval_multilinearExtension]
  simp only [fn, H, bitVal, Function.comp_apply, Bool.false_eq_true, or_self, imp_false,
    Fin.forall_fin_two, Fin.isValue, Subtype.forall, decide_eq_true_eq, ite_eq_right_iff,
    one_ne_zero, not_forall, not_and, Decidable.not_not]
  exact ⟨s(0, 1), by simp, by simp⟩

example : eval (bitPoint fun _ => true) (incidenceVerifier 2 ℚ).value = 1 := by
  rw [value_incidenceVerifier, eval_multilinearExtension]
  simp [fn, H, bitVal]

-- `SMLBound` is discharged by the bound derived from either case of ports, so the transfer to the
-- single-cycle predicate rests on that case bound alone.
example (F K : Type) [Field F] [Field K] [Algebra F K] [Infinite K]
    (h : PortsHCBound K ∨ NoPortsCutBound K) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ m : ℕ in Filter.atTop, ∀ A : Circuit (arithSignature F) (m * m) 1,
      A.IsSyntacticallyMultilinear → A.ComputesMultilinear (cycleFn m) →
        (2 : ℝ) ^ (((m * m : ℕ) : ℝ) ^ γ) ≤ A.size := by
  obtain ⟨δ, hδ, hT⟩ := exists_rpow_le_size_of_bound F K h
  exact ⟨δ / 4, by positivity, rpow_le_size_cycleFn_of_smlBound hT (by positivity) (by linarith)⟩

end CslibFrontierTests.IncidenceCNFVerifier
