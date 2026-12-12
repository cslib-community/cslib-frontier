/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.GameTheory.Evolutionary.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Evolutionarily stable strategies: model-boundary and cited exercise witnesses

Ordinary `module` client of `CslibFrontier.GameTheory.Evolutionary.Basic` exercising:
* Boundary `hawkDove 0 0`: no ESS exists (`0 < V` is necessary).
* Prisoner's Dilemma ([Suri2007], Exercise 29.1): pure Defect `![0, 1]` is the unique ESS.
* Rock–Paper–Scissors (witness for [Suri2007], Exercise 29.4): symmetric Nash equilibrium
  `![1 / 3, 1 / 3, 1 / 3]` and no ESS.
* Model boundaries: asymmetric game (`G.B ≠ G.Aᵀ`) where `IsESS` holds while `¬ IsNash`,
  empty strategy set (`Empty`, no ESS), and singleton strategy set (`Fin 1`, unique ESS).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GameTheory.Evolutionary

open Cslib.GameTheory Cslib.GameTheory.BimatrixGame Matrix

private theorem isMixedStrategy_fin2 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 1) :
    IsMixedStrategy ![a, b] :=
  isMixedStrategy_iff.2 ⟨fun i => by fin_cases i <;> simpa, by simpa [Fin.sum_univ_two] using h⟩

private theorem isMixedStrategy_fin3 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a + b + c = 1) : IsMixedStrategy ![a, b, c] :=
  isMixedStrategy_iff.2 ⟨fun i => by fin_cases i <;> simpa,
    by simpa [Fin.sum_univ_three] using h⟩

/-- Boundary `V = C = 0`: `hawkDove 0 0` is the zero game and has no ESS (`0 < V` is necessary). -/
example : ¬ ∃ s, (hawkDove 0 0).IsESS s := by
  rw [exists_isESS_fin_two_iff]
  norm_num [hawkDove_A]

/-- Prisoner's Dilemma (Exercise 29.1): pure Defect `![0, 1]` is the unique ESS. -/
private def prisonersDilemma : BimatrixGame (Fin 2) (Fin 2) :=
  ⟨!![3, 0; 5, 1], !![3, 0; 5, 1]ᵀ⟩

example {s : Fin 2 → ℝ} : prisonersDilemma.IsESS s ↔ s = ![0, 1] := by
  rw [isESS_fin_two_iff]
  simp only [prisonersDilemma, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
  constructor
  · rintro ⟨hs, ⟨-, h | ⟨h, -⟩⟩ | ⟨h0, -⟩ | ⟨-, h, -⟩⟩
    · linarith
    · linarith
    · have hsum := hs.sum_eq_one
      rw [Fin.sum_univ_two, h0, zero_add] at hsum
      ext i
      fin_cases i
      · exact h0
      · exact hsum
    · linarith
  · rintro rfl
    refine ⟨isMixedStrategy_fin2 le_rfl zero_le_one (by norm_num),
      Or.inr (Or.inl ⟨rfl, Or.inl (by norm_num)⟩)⟩

/-- Rock–Paper–Scissors (Exercise 29.4): symmetric Nash equilibrium with no ESS. -/
private def rps : BimatrixGame (Fin 3) (Fin 3) :=
  ⟨!![0, -1, 1; 1, 0, -1; -1, 1, 0], !![0, -1, 1; 1, 0, -1; -1, 1, 0]ᵀ⟩

private theorem rps_payoff₁_skew (x y : Fin 3 → ℝ) :
    rps.payoff₁ x y + rps.payoff₁ y x = 0 := by
  simp only [payoff₁_eq_dotProduct, rps, dotProduct, mulVec, Fin.sum_univ_three, of_apply,
    cons_val', cons_val_zero, cons_val_one, cons_val_two, cons_val_fin_one, tail_cons, vecHead]
  ring

private theorem rps_payoff₁_uniform_left (s : Fin 3 → ℝ) :
    rps.payoff₁ ![1 / 3, 1 / 3, 1 / 3] s = 0 := by
  simp only [payoff₁_eq_dotProduct, rps, dotProduct, mulVec, Fin.sum_univ_three, of_apply,
    cons_val', cons_val_zero, cons_val_one, cons_val_two, cons_val_fin_one, tail_cons, vecHead]
  ring

example : rps.IsNash ![1 / 3, 1 / 3, 1 / 3] ![1 / 3, 1 / 3, 1 / 3] ∧ ∀ s, ¬ rps.IsESS s := by
  have hmix := isMixedStrategy_fin3 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num : (1 / 3 : ℝ) + 1 / 3 + 1 / 3 = 1)
  refine ⟨?_, ?_⟩
  · refine isNash_iff.2
      ⟨isBestResponse₁_iff.2 ⟨hmix, fun i _ => isPureBestResponse₁_iff.2 fun i' => ?_⟩,
        isBestResponse₂_iff.2 ⟨hmix, fun j _ => isPureBestResponse₂_iff.2 fun j' => ?_⟩⟩
    · fin_cases i <;> fin_cases i' <;> norm_num [rps, mulVec, dotProduct, Fin.sum_univ_three]
    · fin_cases j <;> fin_cases j' <;> norm_num [rps, vecMul, dotProduct, Fin.sum_univ_three]
  · intro s h
    have hcond := (isESS_iff_forall_lt_or.1 h).2
    have hself : rps.payoff₁ s s = 0 := by linarith [rps_payoff₁_skew s s]
    have hlt : ∀ t, IsMixedStrategy t → t ≠ s → rps.payoff₁ t s < 0 := fun t ht hne => by
      rcases hcond t ht hne with h1 | ⟨h1, h2⟩
      · linarith
      · have hskew := rps_payoff₁_skew t s
        have hself_t : rps.payoff₁ t t = 0 := by linarith [rps_payoff₁_skew t t]
        linarith
    by_cases hs : s = ![1 / 3, 1 / 3, 1 / 3]
    · subst hs
      have hmix1 : IsMixedStrategy ![1, 0, 0] :=
        isMixedStrategy_fin3 zero_le_one le_rfl le_rfl (by norm_num)
      have hne : (![1, 0, 0] : Fin 3 → ℝ) ≠ ![1 / 3, 1 / 3, 1 / 3] := fun heq => by
        have h0 := congrFun heq 0
        norm_num at h0
      have h0 := hlt ![1, 0, 0] hmix1 hne
      have hzero : rps.payoff₁ ![1, 0, 0] ![1 / 3, 1 / 3, 1 / 3] = 0 := by
        linarith [rps_payoff₁_skew ![1, 0, 0] ![1 / 3, 1 / 3, 1 / 3],
          rps_payoff₁_uniform_left ![1, 0, 0]]
      linarith
    · have h0 := hlt ![1 / 3, 1 / 3, 1 / 3] hmix (Ne.symm hs)
      linarith [rps_payoff₁_uniform_left s]

/-- Asymmetric boundary (`G.B ≠ G.Aᵀ`): `![1, 0]` is an ESS yet not a Nash equilibrium. -/
private def asymGame : BimatrixGame (Fin 2) (Fin 2) :=
  ⟨!![2, 0; 0, 2], !![0, 1; 0, 0]⟩

example : asymGame.IsESS ![1, 0] ∧ ¬ asymGame.IsNash ![1, 0] ![1, 0] := by
  refine ⟨?_, ?_⟩
  · rw [isESS_fin_two_iff]
    refine ⟨isMixedStrategy_fin2 zero_le_one le_rfl (by norm_num), Or.inl ⟨rfl, Or.inl ?_⟩⟩
    norm_num [asymGame]
  · intro h
    have hbr := (isBestResponse₂_iff.1 (isNash_iff.1 h).2).2 0 (by norm_num)
    have h1 := (isPureBestResponse₂_iff.1 hbr) 1
    norm_num [asymGame, vecMul, dotProduct, Fin.sum_univ_two] at h1

/-- Degenerate strategy-set boundaries: `Empty` has no ESS; `Fin 1` has a unique ESS. -/
example (G : BimatrixGame Empty Empty) (s : Empty → ℝ) : ¬ G.IsESS s :=
  fun h => Empty.elim h.isMixedStrategy.exists_pos.choose

example (G : BimatrixGame (Fin 1) (Fin 1)) : G.IsESS (fun _ => 1) := by
  rw [isESS_iff_forall_lt_or]
  refine ⟨isMixedStrategy_iff.2 ⟨fun _ => zero_le_one, by simp⟩, fun t ht hne => ?_⟩
  exfalso
  apply hne
  ext i
  fin_cases i
  simpa using ht.sum_eq_one

end CslibFrontierTests.GameTheory.Evolutionary
