/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fin.Tuple.Basic
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Composing a constraint polynomial with affine queries

A constraint in the address and queried values becomes a univariate polynomial when
each queried value is obtained by evaluating one labeling polynomial at an affine
function of the address. The address degree is counted once, and the sum of the
individual query degrees is multiplied by the labeling degree.

## Main results

* `Cslib.PCP.exists_affineConstraintComposition`: the composition agrees pointwise
  with the affine query check and has the stated degree bound.

## References

* [E. Ben-Sasson and M. Sudan, *Short PCPs with Polylog Query Complexity*][BenSassonSudan2008],
  §3.3, equation (3.2) and its degree bound.
-/

public section

namespace Cslib.PCP

open Polynomial MvPolynomial
open scoped BigOperators

/-- The univariate polynomial of [BenSassonSudan2008], §3.3, equation (3.2), with
the address in the last coordinate. Its evaluations agree with the constraint check. -/
theorem exists_affineConstraintComposition {F : Type*} [Field F] {k : ℕ}
    (constraint : MvPolynomial (Fin (k + 1)) F) (labeling : Polynomial F)
    (scale offset : Fin k → F) :
    ∃ p : Polynomial F,
      p.natDegree ≤ (∑ i : Fin k, constraint.degreeOf i.castSucc) * labeling.natDegree +
        constraint.degreeOf (Fin.last k) ∧
      ∀ x, p.eval x = MvPolynomial.eval
        (Fin.snoc (fun i => labeling.eval (scale i * x + offset i)) x) constraint := by
  let query (i : Fin k) := Polynomial.C (scale i) * Polynomial.X + Polynomial.C (offset i)
  let argument : Fin (k + 1) → Polynomial F :=
    Fin.snoc (fun i => labeling.comp (query i)) Polynomial.X
  let weight : Fin (k + 1) → ℕ := Fin.snoc (fun _ => labeling.natDegree) 1
  refine ⟨MvPolynomial.aeval argument constraint, ?_, fun x => ?_⟩
  · have hw (i : Fin (k + 1)) : (argument i).natDegree ≤ weight i := by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [argument, weight, Fin.snoc_last] using (Polynomial.natDegree_X_le (R := F))
      · simp only [argument, weight, Fin.snoc_castSucc]
        refine Polynomial.natDegree_comp_le.trans ?_
        have hquery : (query j).natDegree ≤ 1 := by
          change (Polynomial.C (scale j) * Polynomial.X + Polynomial.C (offset j)).natDegree ≤ 1
          rw [Polynomial.natDegree_add_C]
          simpa only [pow_one] using Polynomial.natDegree_C_mul_X_pow_le (scale j) 1
        exact (Nat.mul_le_mul_left _ hquery).trans_eq (Nat.mul_one _)
    simpa only [weight, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      Finset.sum_mul, Nat.mul_one] using natDegree_aeval_le_sum_degreeOf_mul hw constraint
  · rw [eval_polynomial_aeval]
    apply congrArg (fun y : Fin (k + 1) → F => MvPolynomial.eval y constraint)
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [argument]
    · simp [argument, query, Polynomial.eval_comp]

end Cslib.PCP
