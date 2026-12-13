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
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Foundations.Data.Code.ReedSolomon
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Tactic.NatDegree
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.List.GetD

/-!
# Composing a constraint polynomial with affine queries

A constraint in the address and queried values becomes a univariate polynomial when
each queried value is obtained by evaluating one labeling polynomial at an affine
function of the address. The address degree is counted once, and the sum of the
individual query degrees is multiplied by the labeling degree.

## Main definitions

* `Cslib.PCP.affineConstraintEval`: evaluate the constraint on the queried values and the address.

## Main results

* `Cslib.PCP.exists_affineConstraintComposition`: the composition agrees pointwise
  with the affine query check and has the stated degree bound.
* `Cslib.PCP.card_agree_affineConstraint_le_of_eval_ne_zero`: a consistency check
  that fails on the constraint domain has bounded agreement with an oracle close to
  a polynomial vanishing on that domain.
* `Cslib.PCP.affineConstraint_agreement_lt_twelve_percent`: the error and degree
  budgets in the consistency test give agreement strictly below twelve percent.

## References

* [E. Ben-Sasson and M. Sudan, *Short PCPs with Polylog Query Complexity*][BenSassonSudan2008],
  §3.3, equation (3.2) and the ensuing soundness argument.
-/

public section

namespace Cslib.PCP

open Polynomial MvPolynomial
open Finset
open scoped BigOperators

/-- Evaluate a constraint with the oracle answers to the affine queries in the first
`k` slots and the address itself in the last slot. -/
@[expose] def affineConstraintEval {F : Type*} [CommSemiring F] {k : ℕ}
    (constraint : MvPolynomial (Fin (k + 1)) F) (scale offset : Fin k → F)
    (oracle : F → F) (address : F) : F :=
  MvPolynomial.eval (Fin.snoc (fun i => oracle (scale i * address + offset i)) address) constraint

/-- Evaluating the naturally numbered constraint on the ordered labels followed by the
address agrees with the typed affine evaluation when each label is the oracle answer at its
affine query. -/
theorem eval_rename_affineConstraint_eq {F : Type*} [CommSemiring F] {k : ℕ}
    (constraint : MvPolynomial (Fin (k + 1)) F) (scale offset : Fin k → F)
    (oracle : F → F) (point : F) (labels : List F) (hlen : labels.length = k)
    (hlabels : ∀ i : Fin k, labels.getD i.val 0 = oracle (scale i * point + offset i)) :
    MvPolynomial.eval (fun j => (labels ++ [point]).getD j 0)
      (MvPolynomial.rename Fin.val constraint) =
      affineConstraintEval constraint scale offset oracle point := by
  rw [MvPolynomial.eval_rename, affineConstraintEval]
  apply congrArg (fun values => MvPolynomial.eval values constraint)
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [hlen]
  · have hj : j.val < labels.length := hlen ▸ j.isLt
    simpa only [Function.comp_apply, Fin.val_castSucc, Fin.snoc_castSucc,
      List.getD_append _ _ _ _ hj] using hlabels j

/-- The univariate polynomial of [BenSassonSudan2008], §3.3, equation (3.2), with
the address in the last coordinate. Its evaluations agree with the constraint check. -/
theorem exists_affineConstraintComposition {F : Type*} [Field F] {k : ℕ}
    (constraint : MvPolynomial (Fin (k + 1)) F) (labeling : Polynomial F)
    (scale offset : Fin k → F) :
    ∃ p : Polynomial F,
      p.natDegree ≤ (∑ i : Fin k, constraint.degreeOf i.castSucc) * labeling.natDegree +
        constraint.degreeOf (Fin.last k) ∧
      ∀ x, p.eval x = affineConstraintEval constraint scale offset labeling.eval x := by
  let query (i : Fin k) := Polynomial.C (scale i) * Polynomial.X + Polynomial.C (offset i)
  let argument : Fin (k + 1) → Polynomial F :=
    Fin.snoc (fun i => labeling.comp (query i)) Polynomial.X
  let weight : Fin (k + 1) → ℕ := Fin.snoc (fun _ => labeling.natDegree) 1
  refine ⟨MvPolynomial.aeval argument constraint, ?_, fun x => ?_⟩
  · have hw (i : Fin (k + 1)) : (argument i).natDegree ≤ weight i := by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [argument, weight, Fin.snoc_last] using (Polynomial.natDegree_X_le (R := F))
      · nat_degree [argument, weight, Fin.snoc_castSucc]
    simpa only [weight, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      Finset.sum_mul, Nat.mul_one] using natDegree_aeval_le_sum_degreeOf_mul hw constraint
  · rw [Cslib.ForMathlib.MvPolynomial.eval_polynomial_aeval, affineConstraintEval]
    apply congrArg (fun y : Fin (k + 1) → F => MvPolynomial.eval y constraint)
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [argument]
    · simp [argument, query, Polynomial.eval_comp]

private theorem hammingDist_affineConstraint_le {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {k : ℕ} (constraint : MvPolynomial (Fin (k + 1)) F)
    (scale offset : Fin k → F) (hscale : ∀ i, scale i ≠ 0) (f g : F → F) :
    let check := affineConstraintEval constraint scale offset
    hammingDist (check f) (check g) ≤ k * hammingDist f g := by
  intro check
  classical
  let bad (i : Fin k) : Finset F := {x | f (scale i * x + offset i) ≠ g (scale i * x + offset i)}
  have hbad (i : Fin k) : (bad i).card ≤ hammingDist f g := by
    apply card_le_card_of_injOn (fun x => scale i * x + offset i)
    · intro x hx
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩
    · intro x _ y _ hxy
      exact mul_left_cancel₀ (hscale i) (add_right_cancel hxy)
  calc
    hammingDist (check f) (check g) ≤ (univ.biUnion bad).card := by
      apply card_mono
      intro x hx
      by_contra h
      apply (mem_filter.1 hx).2
      apply congrArg (fun y : Fin (k + 1) → F => MvPolynomial.eval y constraint)
      funext i
      have hi (j : Fin k) : f (scale j * x + offset j) = g (scale j * x + offset j) := by
        by_contra hj
        exact h (mem_biUnion.2 ⟨j, mem_univ _, mem_filter.2 ⟨mem_univ _, hj⟩⟩)
      exact Fin.lastCases (by simp) (fun j => by simpa only [Fin.snoc_castSucc] using hi j) i
    _ ≤ ∑ i, (bad i).card := card_biUnion_le
    _ ≤ ∑ _i : Fin k, hammingDist f g := sum_le_sum fun i _ => hbad i
    _ = k * hammingDist f g := by simp

/-- The agreement estimate in the soundness proof of [BenSassonSudan2008], §3.3.
If the labeling polynomial fails a constraint on `H` and the comparison polynomial
vanishes on `H`, agreement of the two oracle answers is bounded by the two Hamming
errors and the maximum degree of the two univariate checks. Every nonzero slope
allows charging the labeling error once per query. -/
theorem card_agree_affineConstraint_le_of_eval_ne_zero {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {k : ℕ} (constraint : MvPolynomial (Fin (k + 1)) F)
    (scale offset : Fin k → F) (hscale : ∀ i, scale i ≠ 0)
    (H : Set F) (labeling comparison : Polynomial F) (p₀ p₁ : F → F)
    (hvanish : ∀ x ∈ H, comparison.eval x = 0) :
    let check := affineConstraintEval constraint scale offset
    (∃ x ∈ H, check labeling.eval x ≠ 0) →
    #{x | p₁ x = check p₀ x} ≤
      k * hammingDist p₀ labeling.eval + hammingDist p₁ comparison.eval +
        max ((∑ i : Fin k, constraint.degreeOf i.castSucc) * labeling.natDegree +
          constraint.degreeOf (Fin.last k)) comparison.natDegree := by
  intro check hfail
  obtain ⟨composed, hdegree, heval⟩ := exists_affineConstraintComposition constraint labeling
    scale offset
  have hcomposed : composed.eval = check labeling.eval := funext heval
  have hne : comparison ≠ composed := by
    obtain ⟨x, hx, hbad⟩ := hfail
    intro h
    exact hbad ((heval x).symm.trans (h ▸ hvanish x hx))
  have hroot := Code.card_filter_eval_eq_eval_le (α := id) Function.injective_id
    (le_max_right _ _) (hdegree.trans (le_max_left _ _)) hne
  have hdist : hammingDist (check p₀) composed.eval ≤ k * hammingDist p₀ labeling.eval := by
    rw [hcomposed]
    exact hammingDist_affineConstraint_le constraint scale offset hscale p₀ labeling.eval
  have hsplit (f g : F → F) : #{x | f x = g x} + hammingDist f g = Fintype.card F := by
    simpa only [hammingDist, card_univ] using
      (card_filter_add_card_filter_not (s := (univ : Finset F)) (p := fun x => f x = g x))
  have htri := hammingDist_triangle comparison.eval p₁ composed.eval
  have htri' := hammingDist_triangle p₁ (check p₀) composed.eval
  rw [hammingDist_comm comparison.eval p₁] at htri
  simp only [id_eq] at hroot
  have := hsplit p₁ (check p₀)
  have := hsplit comparison.eval composed.eval
  omega

/-- The quantitative agreement bound in [BenSassonSudan2008], §3.3.1, p. 568.
The individual degree bounds give the composition bound `(k * d + 1) * (|H| - 1)`
from equation (3.2) and its degree estimate on p. 567. The paper bounds agreement
by twelve percent on p. 568. The strict field-size inequality from Theorem 3.7(2),
p. 564, makes the degree contribution strictly less than one hundredth here. -/
theorem affineConstraint_agreement_lt_twelve_percent {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {k d : ℕ} (constraint : MvPolynomial (Fin (k + 1)) F)
    (scale offset : Fin k → F) (hscale : ∀ i, scale i ≠ 0)
    (H : Finset F) (labeling comparison : Polynomial F) (p₀ p₁ : F → F)
    (hvanish : ∀ x ∈ H, comparison.eval x = 0)
    (haddress : constraint.degreeOf (Fin.last k) ≤ H.card - 1)
    (hanswer : ∀ i : Fin k, constraint.degreeOf i.castSucc ≤ d)
    (hlabelDegree : labeling.natDegree ≤ H.card - 1)
    (hcomparisonDegree : comparison.natDegree ≤ (k * d + 1) * (H.card - 1))
    (hfield : 100 * ((k * d + 1) * (H.card - 1)) < Fintype.card F)
    (hlabelError : 10 * (k * hammingDist p₀ labeling.eval) ≤ Fintype.card F)
    (hcomparisonError : 100 * hammingDist p₁ comparison.eval ≤ Fintype.card F) :
    let check := affineConstraintEval constraint scale offset
    (∃ x ∈ H, check labeling.eval x ≠ 0) →
    100 * #{x | p₁ x = check p₀ x} < 12 * Fintype.card F := by
  intro check hfail
  have hagree := card_agree_affineConstraint_le_of_eval_ne_zero constraint scale offset hscale
    H labeling comparison p₀ p₁ hvanish hfail
  change #{x | p₁ x = check p₀ x} ≤ _ at hagree
  have hsum : (∑ i : Fin k, constraint.degreeOf i.castSucc) ≤ k * d := by
    simpa using
      (Finset.sum_le_sum (s := Finset.univ) fun i _ => hanswer i :
        (∑ i : Fin k, constraint.degreeOf i.castSucc) ≤ ∑ _ : Fin k, d)
  have hdegree : (∑ i : Fin k, constraint.degreeOf i.castSucc) * labeling.natDegree +
      constraint.degreeOf (Fin.last k) ≤ (k * d + 1) * (H.card - 1) := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul hsum hlabelDegree) haddress
  have hroot :=
    (Nat.mul_le_mul_left 100 (max_le hdegree hcomparisonDegree)).trans_lt hfield
  omega

end Cslib.PCP
