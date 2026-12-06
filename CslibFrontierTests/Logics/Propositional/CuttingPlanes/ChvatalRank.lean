/-
Copyright (c) 2026 Colin Wilkinson, Alexey Cherepanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Wilkinson, Alexey Cherepanov
-/

import CslibFrontier.Logics.Propositional.CuttingPlanes.ChvatalRank
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Concrete tests for `CuttingPlanes.ChvatalRank`

Exercises:
* boundary `n = 0` and concrete `n = 1, 3` instances of `cch_cg_rank_exact_n` and
  `card_halfCubeCornerSys`;
* concrete `cornerIneq` coefficients, bound, failure on its own corner, and satisfaction on the
  other corners of `{0, 1}²`;
* `IsProof.inCGRound` embedding and `InCGRound.holds` soundness on a 2-line cutting-planes proof;
* concrete `k = 3` exponential-weight round-1 vs round-0 separation
  (`exists_ineq_semantic_not_inCGRound_zero`).
-/

namespace CslibFrontierTests.Logics.Propositional.CuttingPlanes.ChvatalRank

open Cslib.Logic.PL Cslib.Logic.PL.CuttingPlanes

/-- Boundary case `n = 0`: `halfCubeCornerSys 0` has 1 inequality, is unsatisfiable, and derives
`Ineq.contra` already in round `0`. -/
example :
    (halfCubeCornerSys 0).card = 1 ∧
      (¬ ∃ σ : Fin 0 → Bool, ∀ I ∈ halfCubeCornerSys 0, I.Holds σ) ∧
      InCGRound (halfCubeCornerSys 0 : Set (Ineq (Fin 0))) 0 Ineq.contra := by
  obtain ⟨hunsat, h0, -⟩ := cch_cg_rank_exact_n 0
  exact ⟨by simpa using card_halfCubeCornerSys 0, hunsat, h0⟩

/-- Concrete `n = 3` exact CG-rank witness: `8` inequalities, unsatisfiable on `{0, 1}³`,
refutable in round `3` and not in round `2`. -/
example :
    (halfCubeCornerSys 3).card = 8 ∧
      (¬ ∃ σ : Fin 3 → Bool, ∀ I ∈ halfCubeCornerSys 3, I.Holds σ) ∧
      InCGRound (halfCubeCornerSys 3 : Set (Ineq (Fin 3))) 3 Ineq.contra ∧
      ¬ InCGRound (halfCubeCornerSys 3 : Set (Ineq (Fin 3))) 2 Ineq.contra := by
  obtain ⟨hunsat, h3, hlt⟩ := cch_cg_rank_exact_n 3
  exact ⟨by simpa using card_halfCubeCornerSys 3, hunsat, h3, hlt 2 (by decide)⟩

/-- Concrete `cornerIneq` API test on `Fin 2` at `a = ![true, false]`: cuts off `a` while holding on
`![false, false]`, `![true, true]`, and `![false, true]`. -/
example :
    let a : Fin 2 → Bool := ![true, false]
    (cornerIneq a).coeff 0 = -2 ∧
      (cornerIneq a).coeff 1 = 2 ∧
      (cornerIneq a).bound = -1 ∧
      ¬ (cornerIneq a).Holds a ∧
      (cornerIneq a).Holds ![false, false] ∧
      (cornerIneq a).Holds ![true, true] ∧
      (cornerIneq a).Holds ![false, true] := by
  intro a
  refine ⟨by simp [a], by simp [a], by simp [a, Fin.sum_univ_two], ?_, ?_, ?_, ?_⟩
  · intro h
    rw [Ineq.Holds, Ineq.lhs_eq_sum, Fin.sum_univ_two] at h
    simp [a, Fin.sum_univ_two] at h
  · rw [Ineq.Holds, Ineq.lhs_eq_sum, Fin.sum_univ_two]
    simp [a, Fin.sum_univ_two]
  · rw [Ineq.Holds, Ineq.lhs_eq_sum, Fin.sum_univ_two]
    simp [a, Fin.sum_univ_two]
  · rw [Ineq.Holds, Ineq.lhs_eq_sum, Fin.sum_univ_two]
    simp [a, Fin.sum_univ_two]

/-- Embedding a 2-line `CuttingPlanes.IsProof` (`2 x₀ ≥ 1 ⊢ x₀ ≥ 1` via `div 2`) into `InCGRound`
and checking `0-1` soundness via `InCGRound.holds`. -/
example :
    let I₀ : Ineq (Fin 1) := ⟨Finsupp.single 0 2, 1⟩
    let I₁ : Ineq (Fin 1) := ⟨Finsupp.single 0 1, 1⟩
    InCGRound ({I₀} : Set (Ineq (Fin 1))) 2 I₁ ∧
      ∀ σ : Fin 1 → Bool, I₀.Holds σ → I₁.Holds σ := by
  intro I₀ I₁
  have hdvd : ∀ v : Fin 1, (2 : ℤ) ∣ I₀.coeff v := by
    intro v
    fin_cases v
    simp [I₀]
  have hdiv : I₀.div 2 = I₁ := by
    refine Ineq.div_eq_of (by decide) ?_ (by simp [I₀, I₁]) (by simp [I₀, I₁])
    refine Finsupp.ext fun v => ?_
    fin_cases v
    simp [I₀, I₁]
  have hpf : IsProof ({I₀} : Set (Ineq (Fin 1))) [I₀.div 2, I₀] :=
    (IsProof.nil.hyp rfl).div 2 (by decide) hdvd List.mem_cons_self
  have hcg : InCGRound ({I₀} : Set (Ineq (Fin 1))) 2 I₁ :=
    hdiv ▸ hpf.inCGRound (I₀.div 2) List.mem_cons_self
  refine ⟨hcg, fun σ hσ => hcg.holds fun E hE => ?_⟩
  rw [Set.mem_singleton_iff.1 hE]
  exact hσ

/-- Concrete exponential-weight round-1 vs round-0 separation at `k = 0` (`2 x₀ + x₁ ≥ 2`) and
`k = 3` (`2 ^ 3 + 1 = 9`). -/
example :
    ∃ I₀ I₁ : Ineq (Fin 2),
      I₀.coeff 0 = 9 ∧
      (∀ σ : Fin 2 → Bool, I₀.Holds σ → I₁.Holds σ) ∧
      InCGRound {I₀} 1 I₁ ∧
      ¬ InCGRound {I₀} 0 I₁ := by
  simpa using exists_ineq_semantic_not_inCGRound_zero 3

example :
    ∃ I₀ I₁ : Ineq (Fin 2),
      I₀.coeff 0 = 2 ∧
      (∀ σ : Fin 2 → Bool, I₀.Holds σ → I₁.Holds σ) ∧
      InCGRound {I₀} 1 I₁ ∧
      ¬ InCGRound {I₀} 0 I₁ := by
  simpa using exists_ineq_semantic_not_inCGRound_zero 0

end CslibFrontierTests.Logics.Propositional.CuttingPlanes.ChvatalRank
