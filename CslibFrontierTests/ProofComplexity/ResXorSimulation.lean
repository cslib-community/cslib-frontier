/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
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
variable is not a tautology, so it agrees with a subclause of one equation. A syntactic `Res(⊕)`
refutation in `s` lines gives a semantic `ΣΠΣ` refutation with at most `s` product terms.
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

/-- A syntactic `Res(⊕)` refutation in `s` lines gives a semantic `ΣΠΣ` refutation of the clause
polynomials with at most `s` distinct non-zero product terms. -/
example {V : Type*} [Fintype V] [DecidableEq V] {ψ : CNF V} {s : ℕ}
    (h : RefutableInSize (cnfToLinClauses (R := ZMod 2) ψ) s) :
    ∃ L, ∃ π : Fin L → SigmaPiSigma V,
      IsSemanticRefutation ((fun g => {x | g x = 0}) ''
          (evalCubeHom V (ZMod 2) '' {p | p ∈ ψ.toBoolPolys (ZMod 2)}))
        (fun j => {x | (π j).eval x = 0}) ∧
      (productTerms π).ncard ≤ s := by
  obtain ⟨L, hL, C, hC⟩ := h.exists_isSemanticXorRefutation
  obtain ⟨π, hπ, hS, -⟩ := hC.exists_sigmaPiSigma
  exact ⟨L, π, hπ, hS.trans hL⟩

end CslibFrontierTests.ProofComplexity.ResXorSimulation
