/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.Frege.ThresholdFrege.Basic

/-!
# Client tests for `CslibFrontier.Logics.Propositional.Frege.ThresholdFrege.Basic`

Exercises the public interface of canonical `TC⁰`-Frege from a strict `module` client:
threshold formula evaluation, negation duality, size and depth, `DMFormula` embedding,
CNF soundness and completeness, the depth-`3` polynomial-size `PHP^{n+1}_n` refutation,
and the exponential separation from bounded-depth `AC⁰`-Frege.
-/

namespace CslibFrontierTests.Logics.Propositional.Frege.ThresholdFrege.Basic

open Cslib Cslib.Logic.PL

example :
    let f : TCFormula (Fin 3) := .atLeast 2 [.lit 0 true, .lit 1 true, .lit 2 true]
    let σ : Fin 3 → Bool := fun i => i != 2
    let τ : Fin 3 → Bool := fun i => i == 0
    f.eval σ = true ∧ f.neg.eval σ = false ∧
      f.eval τ = false ∧ f.neg.eval τ = true ∧
      f.subSize = 4 ∧ f.neg.subSize = 4 ∧ f.depth = 1 ∧ f.neg.depth = 1 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

example :
    let f : PHP.DMFormula (Fin 2) :=
      .or [.lit 0 true, .and [.lit 0 false, .lit 1 true]]
    let σ : Fin 2 → Bool := fun i => i == 1
    (TCFormula.ofDM f).eval σ = true ∧ f.eval σ = true ∧
      TCFormula.ofDM f.neg = (TCFormula.ofDM f).neg ∧
      (TCFormula.ofDM f).subSize = 5 ∧ f.subSize = 5 ∧
      (TCFormula.ofDM f).depth = 2 ∧ f.depth = 2 := by
  let f : PHP.DMFormula (Fin 2) :=
    .or [.lit 0 true, .and [.lit 0 false, .lit 1 true]]
  let σ : Fin 2 → Bool := fun i => i == 1
  have hEval : (TCFormula.ofDM f).eval σ = true := rfl
  have hSz : (TCFormula.ofDM f).subSize = 5 := rfl
  have hDep : (TCFormula.ofDM f).depth = 2 := rfl
  exact ⟨hEval, (TCFormula.eval_ofDM σ f).symm.trans hEval, TCFormula.ofDM_neg f,
    hSz, (TCFormula.subSize_ofDM f).symm.trans hSz,
    hDep, (TCFormula.depth_ofDM f).symm.trans hDep⟩

example :
    let dmp : List (PHP.DMFormula (Fin 1)) :=
      [.or [.lit 0 true, (PHP.DMFormula.lit 0 true).neg]]
    TC0Frege.IsProof ([] : List (TCFormula (Fin 1))) (dmp.map TCFormula.ofDM) ∧
      TC0Frege.proofSize (dmp.map TCFormula.ofDM) = PHP.DMFrege.proofSize dmp := by
  have hdmp : PHP.DMFrege.IsProof ([] : List (PHP.DMFormula (Fin 1)))
      [.or [.lit 0 true, (PHP.DMFormula.lit 0 true).neg]] :=
    PHP.DMFrege.IsProof.excludedMiddle (.lit 0 true) .nil
  exact ⟨hdmp.toTC0Frege, TC0Frege.proofSize_map_ofDM _⟩

example :
    TC0Frege.IsProof ([] : List (TCFormula (Fin 1)))
      [.or [(TCFormula.atLeast 1 []).neg], .or [.atLeast 0 [.lit 0 true]]] :=
  (TC0Frege.IsProof.nil.atLeastZero [.lit 0 true]).atLeastNil 0

example :
    let φ : CNF (Fin 1) := [[(0, true)], [(0, false)]]
    (∃ d s, TC0Frege.RefutableInDepthAndSize (φ.map TCFormula.ofClause) d s) ∧
      ¬ CNF.Satisfiable φ := by
  let φ : CNF (Fin 1) := [[(0, true)], [(0, false)]]
  have hunsat : ¬ CNF.Satisfiable φ := by
    rintro ⟨σ, hσ⟩
    have h1 := (CNF.eval_eq_true_iff σ φ).1 hσ _ List.mem_cons_self
    have h2 := (CNF.eval_eq_true_iff σ φ).1 hσ _ (List.mem_cons_of_mem _ List.mem_cons_self)
    cases h : σ 0 <;> simp [Clause.eval, Literal.eval, h] at h1 h2
  exact ⟨CNF.exists_tc0frege_refutation_iff_not_satisfiable.mpr hunsat, hunsat⟩

example :
    TC0Frege.phpHypotheses 2 = (CNF.pigeonhole 3 2).map TCFormula.ofClause ∧
      TC0Frege.RefutableInDepthAndSize (TC0Frege.phpHypotheses 2) 3 (TC0Frege.phpSizeBound 2) ∧
      PolynomiallyBounded TC0Frege.phpSizeBound :=
  ⟨TC0Frege.phpHypotheses_eq_map_ofClause 2,
    TC0Frege.pigeonhole_refutableInDepthAndSize 2,
    TC0Frege.polynomiallyBounded_phpSizeBound⟩

example :
    (TC0Frege.RefutableInDepthAndSize (TC0Frege.phpHypotheses (64 ^ 2)) 3
        (TC0Frege.phpSizeBound (64 ^ 2)) ∧
      ∀ L : List (PHP.DMFormula (Fin (64 ^ 2 + 1) × Fin (64 ^ 2))),
        PHP.DMFrege.IsProof ((CNF.pigeonhole (64 ^ 2 + 1) (64 ^ 2)).map PHP.DMFormula.ofClause) L →
        .or [] ∈ L →
        (∀ f ∈ L, f.depth ≤ 0) →
        2 ^ (Nat.floor (((64 ^ 2 : ℕ) : ℝ) ^ (1 / (2 * 4 ^ 0 : ℝ))) / 64) ≤
          PHP.DMFrege.proofSize L) ∧
    ¬ ∃ f : ℕ → ℕ, PolynomiallyBounded f ∧
      ∀ n s, TC0Frege.RefutableInDepthAndSize (TC0Frege.phpHypotheses n) 3 s →
        ∃ L : List (PHP.DMFormula (Fin (n + 1) × Fin n)),
          PHP.DMFrege.IsProof ((CNF.pigeonhole (n + 1) n).map PHP.DMFormula.ofClause) L ∧
          .or [] ∈ L ∧ (∀ g ∈ L, g.depth ≤ 2) ∧ PHP.DMFrege.proofSize L ≤ f s :=
  ⟨TC0Frege.exponential_separation_from_DMFrege 0 (64 ^ 2),
    TC0Frege.not_exists_polynomiallyBounded_dmFrege_simulates_pigeonhole 2⟩

end CslibFrontierTests.Logics.Propositional.Frege.ThresholdFrege.Basic
