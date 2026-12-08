/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (regression tests)

import CslibFrontier.Logics.Propositional.CuttingPlanes.ChvatalRankCompleteness
import Mathlib.Algebra.BigOperators.Fin

/-!
# Checked Witnesses for `CuttingPlanes.ChvatalRankCompleteness`

Concrete binder-free witnesses exercising:
1. `forbidIneq` evaluation and `InCGRound.contra_of_unsat` on an unsatisfiable non-unit integer
   system over `Fin 2`.
2. `extremal_unsat_cgRank_eq 3` and `InCGRound.clause_of_forall_holds` on entailed clauses over
   `Fin 3`.
3. `InCGRound.relabel`, `inCGRound_cliqueIneq_iff`, and `inCGRound_cliqueIneq_clog` on `K_5` and
   `K_6`.
4. `inCGRound_pigeonhole_pincer` on `PHP^5_4`, `edmonds_blossom_cgRank_exact_one` on `K_3` and
   `K_5`, and `refutableInSize_and_cgRank_countTwo` on `Count₂(3)` and `Count₂(5)`.
5. Strict `assert_not_exists Real` / `assert_not_exists Complex` checks.
-/

assert_not_exists Real
assert_not_exists Complex

namespace CslibFrontierTests.CuttingPlanesChvatalRankCompleteness

open Cslib.Logic.PL Cslib.Logic.PL.CuttingPlanes Finset

/-! ### 1. `forbidIneq`, BEHS completeness, and entailed-clause rank -/

example :
    ¬ (forbidIneq (univ : Finset (Fin 2)) (fun i => decide (i = 0))).Holds
        (fun i => decide (i = 0)) ∧
      (forbidIneq (univ : Finset (Fin 2)) (fun i => decide (i = 0))).Holds (fun _ => false) := by
  constructor
  · intro h
    rw [Ineq.Holds, Ineq.lhs_eq_sum, Fin.sum_univ_two] at h
    simp only [forbidIneq, Fin.sum_univ_two, Finsupp.add_apply, Finsupp.single_apply] at h
    have hcard : (univ.filter fun v : Fin 2 => v = 0).card = 1 := by decide
    simp only [decide_eq_true_eq, hcard] at h
    simp at h
  · rw [Ineq.Holds, Ineq.lhs_eq_sum, Fin.sum_univ_two]
    simp only [forbidIneq, Fin.sum_univ_two, Finsupp.add_apply, Finsupp.single_apply]
    have hcard : (univ.filter fun v : Fin 2 => v = 0).card = 1 := by decide
    simp only [decide_eq_true_eq, hcard]
    simp

example :
    let E₁ : Ineq (Fin 2) := ⟨Finsupp.single 0 3 + Finsupp.single 1 2, 4⟩
    let E₂ : Ineq (Fin 2) := ⟨Finsupp.single 0 (-5) + Finsupp.single 1 (-5), -4⟩
    InCGRound ({E₁, E₂} : Set (Ineq (Fin 2))) 2 Ineq.contra := by
  intro E₁ E₂
  have hunsat : ¬ ∃ σ : Fin 2 → Bool, ∀ E ∈ ({E₁, E₂} : Set (Ineq (Fin 2))), E.Holds σ := by
    rintro ⟨σ, hσ⟩
    have h1 := hσ E₁ (by simp)
    have h2 := hσ E₂ (by simp)
    rw [Ineq.Holds, Ineq.lhs_eq_sum, Fin.sum_univ_two] at h1 h2
    simp only [E₁, E₂, Finsupp.add_apply, Finsupp.single_apply] at h1 h2
    cases h0 : σ 0 <;> cases h1' : σ 1 <;> simp [h0, h1'] at h1 h2
  simpa only [Fintype.card_fin] using InCGRound.contra_of_unsat hunsat

example :
    (¬ ∃ σ : Fin 3 → Bool, ∀ E ∈ (halfCubeCornerSys 3 : Set (Ineq (Fin 3))), E.Holds σ) ∧
      InCGRound (halfCubeCornerSys 3 : Set (Ineq (Fin 3))) 3 Ineq.contra ∧
      ¬ InCGRound (halfCubeCornerSys 3 : Set (Ineq (Fin 3))) 2 Ineq.contra := by
  obtain ⟨hup, hunsat, hlb⟩ := extremal_unsat_cgRank_eq 3
  exact ⟨hunsat, hup _ hunsat, hlb 2 (by decide)⟩

example :
    let E : Ineq (Fin 3) := ⟨Finsupp.single 0 2 + Finsupp.single 1 1, 2⟩
    let c : Clause (Fin 3) := [(0, true), (1, true)]
    InCGRound ({E} : Set (Ineq (Fin 3))) 2 c.toIneq := by
  intro E c
  have hc : ∀ σ : Fin 3 → Bool, (∀ I ∈ ({E} : Set (Ineq (Fin 3))), I.Holds σ) →
      c.eval σ = true := by
    intro σ hσ
    have hE := hσ E rfl
    rw [Ineq.Holds, Ineq.lhs_eq_sum, Fin.sum_univ_three] at hE
    simp only [E, Finsupp.add_apply, Finsupp.single_apply] at hE
    rw [Clause.eval_eq_true_iff]
    cases h0 : σ 0
    · cases h1 : σ 1 <;> simp [h0, h1] at hE
    · exact ⟨(0, true), by simp [c], by simp [h0]⟩
  have hwid : c.width = 2 := by
    simp [Clause.width, c]
  have hder := InCGRound.clause_of_forall_holds hc
  simpa [Fintype.card_fin, hwid] using hder

/-! ### 2. `InCGRound.relabel`, Chvátal `K_n` clique rank, `PHP^5_4`, Blossom, and `Count₂` -/

example :
    InCGRound (edgeCliqueSys 0) 0 (cliqueIneq 0) :=
  inCGRound_cliqueIneq_iff.2 (by decide)

example :
    InCGRound (Ineq.relabel (fun i : Fin 3 => (i, (0 : Fin 2))) '' edgeCliqueSys 3) 1
      ((cliqueIneq 3).relabel fun i : Fin 3 => (i, (0 : Fin 2))) := by
  have h3 : InCGRound (edgeCliqueSys 3) 1 (cliqueIneq 3) :=
    inCGRound_cliqueIneq_iff.2 (by decide)
  exact h3.relabel fun i : Fin 3 => (i, (0 : Fin 2))

example :
    InCGRound (edgeCliqueSys 5) 2 (cliqueIneq 5) ∧
      ¬ InCGRound (edgeCliqueSys 5) 1 (cliqueIneq 5) ∧
      InCGRound (edgeCliqueSys 6) 3 (cliqueIneq 6) ∧
      ¬ InCGRound (edgeCliqueSys 6) 2 (cliqueIneq 6) := by
  obtain ⟨h5u, h5l⟩ := inCGRound_cliqueIneq_clog (n := 5) (by decide)
  obtain ⟨h6u, h6l⟩ := inCGRound_cliqueIneq_clog (n := 6) (by decide)
  have hc5 : Nat.clog 2 (5 - 1) = 2 := by decide
  have hc6 : Nat.clog 2 (6 - 1) = 3 := by decide
  rw [hc5] at h5u h5l
  rw [hc6] at h6u h6l
  exact ⟨h5u, h5l 1 (by decide), h6u, h6l 2 (by decide)⟩

example :
    InCGRound (CNF.pigeonhole 5 4).toIneqs 2 Ineq.contra ∧
      ¬ InCGRound (CNF.pigeonhole 5 4).toIneqs 0 Ineq.contra := by
  obtain ⟨hu, hl⟩ := inCGRound_pigeonhole_pincer (m := 5) (n := 4) (by decide)
  have hc : Nat.clog 2 (5 - 1) = 2 := by decide
  rw [hc] at hu
  exact ⟨hu, hl (by decide)⟩

example :
    InCGRound (degreeOneMatchingSys 3) 1 (blossomIneq 1) ∧
      ¬ InCGRound (degreeOneMatchingSys 3) 0 (blossomIneq 1) ∧
      InCGRound (degreeOneMatchingSys 5) 1 (blossomIneq 2) ∧
      ¬ InCGRound (degreeOneMatchingSys 5) 0 (blossomIneq 2) := by
  obtain ⟨h1u, h1l⟩ := edmonds_blossom_cgRank_exact_one (k := 1) (by decide)
  obtain ⟨h2u, h2l⟩ := edmonds_blossom_cgRank_exact_one (k := 2) (by decide)
  exact ⟨h1u, h1l, h2u, h2l⟩

example :
    RefutableInSize (CNF.countTwo 3).toIneqs 128 ∧
      InCGRound (CNF.countTwo 3).toIneqs 1 Ineq.contra ∧
      ¬ InCGRound (CNF.countTwo 3).toIneqs 0 Ineq.contra ∧
      RefutableInSize (CNF.countTwo 5).toIneqs 432 ∧
      InCGRound (CNF.countTwo 5).toIneqs 3 Ineq.contra ∧
      ¬ InCGRound (CNF.countTwo 5).toIneqs 0 Ineq.contra := by
  obtain ⟨hs1, hr1, hl1⟩ := refutableInSize_and_cgRank_countTwo 1
  obtain ⟨hs2, hr2, hl2⟩ := refutableInSize_and_cgRank_countTwo 2
  have hc1 : Nat.clog 2 (2 * 1 - 1) + 1 = 1 := by decide
  have hc2 : Nat.clog 2 (2 * 2 - 1) + 1 = 3 := by decide
  rw [hc1] at hr1
  rw [hc2] at hr2
  exact ⟨hs1, hr1, hl1 (by decide), hs2, hr2, hl2 (by decide)⟩

end CslibFrontierTests.CuttingPlanesChvatalRankCompleteness
