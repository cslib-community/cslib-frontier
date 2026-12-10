/-
Copyright (c) 2026 Josh Liebow-Feeser, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser, Olivia Daniels
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.ResXorSimulation
import Mathlib.Tactic.FinCases

/-!
# Tests: semantic `Res(⊕)` and its simulation by semantic `ΣΠΣ`-PC

The CNF `x ∧ ¬x` has the three-line semantic `Res(⊕)` refutation `x = 1`, `x = 0`, `⊥`, and
Theorem 2.3 turns it into a semantic `ΣΠΣ` refutation of its clause polynomials with at most three
product terms, each a product of at most one affine form. The clause `(x = 0) ∨ (0 = 1)` on one
variable is not a tautology, so it agrees with a subclause of one equation. The syntactic `Res(⊕)`
refutation `x = 1`, `x = 0`, `0 = 1`, `⊥` of `x ∧ ¬x` (`ResLin.IsProof` over `ZMod 2`) is a semantic
one with four lines.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.ProofComplexity.ResXorSimulation

open Finset Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.ResLin Cslib.Logic.PL.SemanticPC

/-- The CNF `x ∧ ¬x` on one variable. -/
private def φ : CNF (Fin 1) := [[(0, true)], [(0, false)]]

/-- The lines `x = 1`, `x = 0` and the empty clause. -/
private noncomputable def lines : Fin 3 → LinClause (Fin 1) (ZMod 2) :=
  ![{LinEq.lit 0 true}, {LinEq.lit 0 false}, ∅]

private theorem holds_lines_zero (σ : Fin 1 → Bool) : (lines 0).Holds σ ↔ σ 0 = true := by
  simp [lines, LinClause.Holds, LinEq.holds_lit_iff]

private theorem holds_lines_one (σ : Fin 1 → Bool) : (lines 1).Holds σ ↔ σ 0 = false := by
  simp [lines, LinClause.Holds, LinEq.holds_lit_iff]

private theorem not_holds_lines_two (σ : Fin 1 → Bool) : ¬ (lines 2).Holds σ := by
  simp [lines, LinClause.Holds]

/-- `x = 1`, `x = 0`, `⊥` is a semantic `Res(⊕)` refutation of `x ∧ ¬x`. -/
private theorem isSemanticXorRefutation_lines : IsSemanticXorRefutation φ lines := by
  refine ⟨fun j => ?_, 2, Set.eq_empty_iff_forall_notMem.2 fun σ hσ => not_holds_lines_two σ hσ⟩
  fin_cases j
  · refine Or.inl ⟨[(0, true)], by simp [φ], Set.ext fun σ => ?_⟩
    simp [holds_lines_zero, Clause.eval, Literal.eval]
  · refine Or.inl ⟨[(0, false)], by simp [φ], Set.ext fun σ => ?_⟩
    simp [holds_lines_one, Clause.eval, Literal.eval]
  · refine Or.inr (Or.inr ⟨0, 1, by decide, by decide, fun σ hσ => ?_⟩)
    have h₀ := (holds_lines_zero σ).1 hσ.1
    have h₁ := (holds_lines_one σ).1 hσ.2
    simp [h₀] at h₁

/-- Theorem 2.3 on this refutation: a semantic `ΣΠΣ` refutation of the clause polynomials with at
most three distinct non-zero product terms, each line at most one product of one affine form. -/
example : ∃ π : Fin 3 → SigmaPiSigma (Fin 1),
    IsSemanticRefutation ((fun g => {x | g x = 0}) ''
        (evalCubeHom (Fin 1) (ZMod 2) '' {p | p ∈ φ.toBoolPolys (ZMod 2)}))
      (fun j => {x | (π j).eval x = 0}) ∧
    (productTerms π).ncard ≤ 3 ∧ ∀ j, (π j).length ≤ 1 ∧ ∀ T ∈ π j, T.length ≤ 1 := by
  simpa using isSemanticXorRefutation_lines.exists_sigmaPiSigma

/-- The clause `(x = 0) ∨ (0 = 1)` fails where `x = 1`, so it agrees with a subclause of one
equation. -/
example : ∃ B ⊆ ({LinEq.lit 0 false, LinEq.ofConst 1} : LinClause (Fin 1) (ZMod 2)),
    #B ≤ 1 ∧ ∀ σ, B.Holds σ ↔
      ({LinEq.lit 0 false, LinEq.ofConst 1} : LinClause (Fin 1) (ZMod 2)).Holds σ := by
  have h := LinClause.exists_subset_card_le
    ({LinEq.lit 0 false, LinEq.ofConst 1} : LinClause (Fin 1) (ZMod 2)) (σ₀ := fun _ => true)
    (by simp [LinClause.Holds, LinEq.Holds, LinEq.eval_lit, LinEq.eval_ofConst])
  rwa [Fintype.card_fin] at h

/-- The sum of `x = 1` and `x = 0` over `𝔽₂` is `0 = 1`. -/
private theorem lit_add_lit :
    (1 : ZMod 2) • (LinEq.lit 0 true : LinEq (Fin 1) (ZMod 2)) + (1 : ZMod 2) • LinEq.lit 0 false =
      LinEq.ofConst 1 := by
  refine LinEq.ext (Finsupp.ext fun v => ?_) ?_
  · fin_cases v
    simp [LinEq.lit, LinEq.ofConst, show (1 : ZMod 2) + 1 = 0 by decide]
  · simp [LinEq.lit, LinEq.ofConst]

/-- The lines of a syntactic `Res(⊕)` refutation of `x ∧ ¬x`, from the last: the empty clause,
`0 = 1`, `x = 0` and `x = 1`. -/
private noncomputable def proofLines : List (LinClause (Fin 1) (ZMod 2)) :=
  [∅, {LinEq.ofConst 1}, {LinEq.lit 0 false}, {LinEq.lit 0 true}]

/-- The two clauses of `x ∧ ¬x`, their sum by `linComb`, and `simplify` of `0 = 1` form a
`Res(⊕)` refutation. -/
private theorem isProof_proofLines : IsProof (cnfToLinClauses (R := ZMod 2) φ) proofLines := by
  have h₁ : ({LinEq.lit 0 true} : LinClause (Fin 1) (ZMod 2)) ∈ cnfToLinClauses φ :=
    ⟨[(0, true)], by simp [φ], by simp [clauseToLinClause]⟩
  have h₀ : ({LinEq.lit 0 false} : LinClause (Fin 1) (ZMod 2)) ∈ cnfToLinClauses φ :=
    ⟨[(0, false)], by simp [φ], by simp [clauseToLinClause]⟩
  have h₃ := ((IsProof.nil.hyp h₁).hyp h₀).linComb 1 1 (C₁ := ∅) (C₂ := ∅)
    (e₁ := LinEq.lit 0 true) (e₂ := LinEq.lit 0 false) (by simp) (by simp)
  rw [lit_add_lit, Finset.empty_union] at h₃
  exact h₃.simplify one_ne_zero (C := ∅) (by simp)

/-- The syntactic refutation is a semantic `Res(⊕)` refutation with the same four lines. -/
example :
    IsSemanticXorRefutation φ fun j : Fin proofLines.reverse.length => proofLines.reverse[j] :=
  isProof_proofLines.isSemanticXorRefutation (by simp [proofLines])

/-- `x ∧ ¬x` is refutable in `Res(⊕)` in four lines, so semantically in at most four. -/
example : ∃ L ≤ 4, ∃ C : Fin L → LinClause (Fin 1) (ZMod 2), IsSemanticXorRefutation φ C :=
  RefutableInSize.exists_isSemanticXorRefutation
    ⟨proofLines, isProof_proofLines, by simp [proofLines], by simp [proofLines]⟩

end CslibFrontierTests.ProofComplexity.ResXorSimulation
