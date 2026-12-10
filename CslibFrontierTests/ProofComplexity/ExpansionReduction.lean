/-
Copyright (c) 2026 Josh Liebow-Feeser, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser, Olivia Daniels
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.ExpansionReduction

/-!
# Tests: normal forms and the expansion pseudo-reduction operator

Normal forms modulo the zero ideal and the whole ring are the identity and zero. The clause
`¬x₀ ∨ ¬x₁`, as the monomial `x₀ x₁` with each variable its own right cluster, is a
`(3, 2)`-boundary expander, local of width `2` and respectful, so every hypothesis of Lemma 5.3
holds with `K = 2`. Its supports are as in Proposition 5.1: both clusters support the clause, one
cluster supports nothing. The operator fixes `1` and `x₀` (equation (13)) and kills `x₀ x₁`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.ProofComplexity.ExpansionReduction

open Finset Cslib.BitString Cslib.Logic.PL.PC

/-! ### Normal forms -/

/-- The graded order puts smaller monomials first. -/
example : (AdmissibleOrder.graded (Fin 2)).key {0} < (AdmissibleOrder.graded (Fin 2)).key univ :=
  (AdmissibleOrder.graded (Fin 2)).lt_of_card_lt (by decide)

/-- Modulo the zero ideal every monomial is standard. -/
private theorem isStandard_bot (S : Finset (Fin 2)) :
    IsStandard (AdmissibleOrder.graded (Fin 2)) (⊥ : Ideal ((Fin 2 → Bool) → ℚ)) S := by
  intro g hg hlead
  rw [Ideal.mem_bot] at hg
  subst hg
  exact hlead.1 (by simp)

/-- Modulo the zero ideal the normal form is the identity. -/
example (g : (Fin 2 → Bool) → ℚ) : normalForm (AdmissibleOrder.graded (Fin 2)) ⊥ g = g :=
  normalForm_eq_self (mem_standardSpan_iff.2 fun S _ => isStandard_bot S)

/-- Modulo the whole ring the normal form is zero. -/
example (g : (Fin 2 → Bool) → ℚ) : normalForm (AdmissibleOrder.graded (Fin 2)) ⊤ g = 0 :=
  normalForm_eq_zero_of_mem Submodule.mem_top

/-! ### One clause -/

/-- The clause `¬x₀ ∨ ¬x₁` as the monomial `x₀ x₁`, with each variable its own right cluster and
the one left vertex adjacent to both. -/
private def clause : ClusteredAxioms ℚ (Fin 2) (Fin 1) (Fin 2) where
  axioms _ := {monomial ℚ univ}
  background := ∅
  cluster := id
  nbrs _ := univ

private theorem boundary_zero : clause.boundary {0} = univ := by
  ext v
  simp only [ClusteredAxioms.mem_boundary, ClusteredAxioms.adj_iff, mem_singleton, mem_univ,
    iff_true]
  exact ⟨0, rfl, mem_univ v, fun w' hw' _ => hw'⟩

private theorem subsets_fin_one (J : Finset (Fin 1)) : J = ∅ ∨ J = {0} := by
  revert J
  decide

private theorem expander : clause.IsBoundaryExpander 3 2 := by
  intro J _
  rcases subsets_fin_one J with rfl | rfl
  · simp
  · rw [boundary_zero]
    norm_num

private theorem isLocal : clause.IsLocal 2 := by
  intro u f _
  refine ⟨univ, by simp, fun i _ => mem_univ _, fun x y hxy => ?_⟩
  rw [funext fun i => hxy i (mem_univ i)]

private theorem isRespectful : clause.IsRespectful := by
  intro u v _
  refine ⟨fun _ => false, fun f hf => ?_, fun g hg => absurd hg (Set.notMem_empty g)⟩
  rw [Set.mem_singleton_iff.1 hf, restrictOn_monomial, ite_eq_right]
  simp only [mem_inter, mem_univ, true_and, ClusteredAxioms.mem_vars, Bool.false_eq_true,
    imp_false, not_forall, not_not]
  exact ⟨v, rfl⟩

private theorem one_notMem : (1 : (Fin 2 → Bool) → ℚ) ∉ Ideal.span clause.background :=
  clause.one_notMem_span_background (x := fun _ => true) fun g hg => absurd hg (Set.notMem_empty g)

/-- **Lemma 5.3** applies to the clause. -/
example : IsPseudoReduction (Ideal.span clause.background)
    (clause.background ∪ ⋃ u, clause.axioms u)
    (clause.expansionOperator (AdmissibleOrder.graded (Fin 2)) 3 2) :=
  clause.isPseudoReduction_expansionOperator expander (by norm_num) (by norm_num) isLocal
    isRespectful (by norm_num)

/-- So the clause has no refutation of degree at most `2`. -/
example : (1 : (Fin 2 → Bool) → ℚ) ∉
    cubeDerivableModulo (Ideal.span clause.background)
      (clause.background ∪ ⋃ u, clause.axioms u) 2 :=
  clause.one_notMem_cubeDerivableModulo expander (by norm_num) (by norm_num) isLocal isRespectful
    (by norm_num) one_notMem

/-! ### Supports and the operator -/

/-- **Proposition 5.1**: both clusters support the clause. -/
example : clause.support 3 univ = {0} :=
  subset_antisymm (fun w _ => mem_singleton.2 (Subsingleton.elim w 0))
    (ClusteredAxioms.subset_support (by norm_num) (subset_univ _))

/-- One cluster supports nothing: the other cluster is on the boundary of the clause. -/
private theorem support_zero : clause.support 3 {0} = ∅ := by
  have h := ClusteredAxioms.boundary_support_subset expander (by norm_num) (A := {0})
    (by norm_num)
  rcases subsets_fin_one (clause.support 3 {0}) with h' | h'
  · exact h'
  · rw [h', boundary_zero] at h
    exact absurd (h (mem_univ 1)) (by decide)

/-- The operator fixes the constant `1`. -/
example : clause.expansionOperator (AdmissibleOrder.graded (Fin 2)) 3 2
    ⟨1, one_mem_lowDegree 2⟩ = 1 :=
  clause.expansionOperator_one expander (by norm_num) 2 one_notMem

/-- **Equation (13)**: the monomial `x₀` is standard with empty support, so it is fixed. -/
example : clause.expansionOperator (AdmissibleOrder.graded (Fin 2)) 3 2
    ⟨monomial ℚ {0}, monomial_mem_lowDegree (by simp)⟩ = monomial ℚ {0} := by
  refine ClusteredAxioms.expansionOperator_monomial_eq_self (by simp) ?_ ?_
  · simpa [clause, Ideal.span_empty] using isStandard_bot {0}
  · rw [image_singleton]
    exact support_zero

/-- The clause polynomial `x₀ x₁` is sent to zero. -/
example : clause.expansionOperator (AdmissibleOrder.graded (Fin 2)) 3 2
    ⟨monomial ℚ univ, monomial_mem_lowDegree (by simp)⟩ = 0 :=
  (clause.isPseudoReduction_expansionOperator expander (by norm_num) (by norm_num) isLocal
    isRespectful (by norm_num)).map_axiom _
    (Set.mem_insert_of_mem _ (Or.inr (Set.mem_iUnion.2 ⟨0, Set.mem_singleton _⟩))) _ (by simp)

end CslibFrontierTests.ProofComplexity.ExpansionReduction
