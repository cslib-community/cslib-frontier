/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.LogSpaceDerandomization.RootMetric.Minkowski
import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.NoiseDecay
import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.OverflowBudget
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

/-!
# Tests for correlated overflow moment budgets and dyadic noise decay

Checks sharp fourth-moment Minkowski budgets, actual signed-increment compression runs, and
uniform dyadic propagation/decay budgets (including a slower-decay counterexample).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.OverflowMomentBudget

open Finset Cslib Cslib.RowCompression
open scoped BigOperators

private def active (σ : Bool) (_ : Fin 1) : Prop := σ = true

private instance (σ : Bool) (x : Fin 1) : Decidable (active σ x) :=
  inferInstanceAs (Decidable (σ = true))

private def initial : State (Fin 1) := { defaultValue := 0, row := 0 }

section MomentBudget

private def signal (i σ : Bool) (_ : Fin 1) : ℝ :=
  if σ then if i then 2 else 1 else -100

private def weight (i : Bool) : ℝ := if i then 5 else 3

private def budget (i : Bool) : ℝ := if i then 2 else 1

private theorem signal_moment (i : Bool) :
    vertexNormPow 4 1 (1 / 2) active (signal i) = budget i ^ 4 := by
  unfold vertexNormPow
  rw [Fintype.expect_bool]
  cases i <;> norm_num [active, signal, budget]

example : vertexNormPow 4 1 (1 / 2) active
    (fun σ x => ∑ i : Bool, weight i * signal i σ x) = 28561 := by
  unfold vertexNormPow
  rw [Fintype.expect_bool]
  norm_num [active, signal, weight, Fintype.sum_bool]

example : vertexNormPow 4 1 (1 / 2) active
    (fun σ x => ∑ i : Bool, weight i * signal i σ x) ≤ 28561 := by
  have h := vertexNormPow_sum_le_pow_sum (X := active) (N := 1) (u := 1 / 2)
    (by decide : 4 ≠ 0) (by norm_num) (univ : Finset Bool) signal weight budget
    (by intro i _; cases i <;> norm_num [weight])
    (by intro i _; cases i <;> norm_num [budget])
    (fun i _ => (signal_moment i).le)
  norm_num [weight, budget, Fintype.sum_bool] at h ⊢
  exact h

example : vertexNormPow 4 1 (1 / 2) active (fun σ x => -3 * signal false σ x) = 81 := by
  rw [vertexNormPow_const_mul, signal_moment]
  norm_num [budget]

example : vertexNormPow 4 1 (1 / 2) active
    (fun σ x => ∑ i ∈ (∅ : Finset Bool), signal i σ x) = 0 ∧
    vertexNormPow 4 1 1 (fun (_ : Empty) (_ : Fin 1) => True) (fun σ _ => nomatch σ) = 0 := by
  simp [vertexNormPow]

example : vertexNormPow 1 0 1 active
    (fun σ x => ∑ i : Bool, signal i σ x) ≤ (0 : ℝ) := by
  have h := vertexNormPow_sum_le_pow_sum (X := active) (N := 0) (u := 1)
    (by decide : 1 ≠ 0) (by norm_num) (univ : Finset Bool) signal (fun _ => 1) (fun _ => 0)
    (by intros; norm_num) (by intros; norm_num)
    (by intros; simp [vertexNormPow])
  simpa using h

private def increments1 (σ : Bool) (i : ℕ) (_ : Fin 1) : Fin 2 → ℝ :=
  if σ = true ∧ i = 1 then ![4, -2] else 0

private def noiseBudget (i : ℕ) : ℝ := if i = 0 then 4 else 3

private def noise1 (i : ℕ) (σ : Bool) (_ : Fin 1) : ℝ :=
  if σ then noiseBudget i else -100

private theorem first_overflow1 :
    IsFirstOverflow univ (fun _ => 1) (fun _ => 1) (fun _ => 1)
      (increments1 true) initial 1 := by
  constructor
  · intro i hi
    have hi0 : i = 0 := by omega
    subst i
    norm_num [stepThreshold, inputRow, iterate, initial, increments1,
      threshold, kthLargest, entrySize, Fin.univ_succ, filter_insert, filter_singleton]
  · norm_num [stepThreshold, inputRow, iterate, advance, initial, increments1,
      newDefault, threshold, kthLargest, entrySize, update, updateEntry, radius, defaultEntry,
      Fin.univ_succ, filter_insert, filter_singleton]

private theorem selected_tail1 :
    firstOverflowNoiseTail univ (fun _ => 1) (fun _ => 1) (fun _ => 1)
      (increments1 true) initial 2 (fun _ => 7) (fun i => noise1 i true 0) = 21 := by
  have hevent (j : ℕ) :
      IsFirstOverflow univ (fun _ => 1) (fun _ => 1) (fun _ => 1)
        (increments1 true) initial j ↔ j = 1 :=
    ⟨fun hj => hj.unique first_overflow1, fun h => h ▸ first_overflow1⟩
  unfold firstOverflowNoiseTail
  simp only [hevent]
  norm_num [sum_range_succ, noise1, noiseBudget, Finset.sum_Ico_succ_top]

private theorem noise1_moment (i : ℕ) :
    vertexNormPow 4 1 (1 / 2) active (noise1 i) = noiseBudget i ^ 4 := by
  unfold vertexNormPow
  rw [Fintype.expect_bool]
  by_cases hi : i = 0 <;> norm_num [active, noise1, noiseBudget, hi]

example : vertexNormPow 4 1 (1 / 2) active
    (fun σ _ => firstOverflowNoiseTail univ (fun _ => 1) (fun _ => 1) (fun _ => 1)
      (increments1 σ) initial 2 (fun _ => 7) (fun i => noise1 i σ 0)) ≤ 5764801 := by
  have h := vertexNormPow_firstOverflowNoiseTail_le_pow_sum
    (fun (_ : Bool) (_ : Fin 1) => (univ : Finset (Fin 1)))
    (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun σ _ => increments1 σ)
    (fun _ _ => initial) 2 (by decide : 4 ≠ 0) (N := 1) (u := 1 / 2) (by norm_num)
    active (fun _ => 7) noiseBudget noise1
    (by intros; norm_num)
    (by intro i _; simp only [noiseBudget]; split_ifs <;> norm_num)
    (by intro i _ σ x hx; change σ = true at hx; subst σ
        simp only [noise1, ↓reduceIte, noiseBudget]; split_ifs <;> norm_num)
    (fun i _ => (noise1_moment i).le)
  norm_num [sum_range_succ, noiseBudget] at h
  simpa [noise1] using h

example : vertexNormPow 4 1 (1 / 2) active
    (fun σ _ => firstOverflowNoiseTail univ (fun _ => 1) (fun _ => 1) (fun _ => 1)
      (increments1 σ) initial 2 (fun _ => 7) (fun i => noise1 i σ 0)) = 194481 := by
  unfold vertexNormPow
  rw [Fintype.expect_bool]
  dsimp only
  rw [selected_tail1]
  norm_num [active]

end MomentBudget

section NoiseDecay

example (m : ℕ) :
    ∑ i ∈ range m, (28 : ℝ) ^ (m - i) * (1 / 64) ^ dyadicSlack m i ≤ 7 / 9 := by
  have h := sum_propagation_mul_dyadic_decay_le (C := 28) (q := 1 / 64)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) m
  norm_num at h ⊢
  exact h

example : ∑ i ∈ range 2, (28 : ℝ) ^ (2 - i) * (1 / 64) ^ dyadicSlack 2 i = 161 / 256 := by
  norm_num [sum_range_succ, dyadicSlack]

-- Decay one half is too slow to absorb even one factor of 28.
example : 1 < ∑ i ∈ range 1, (28 : ℝ) ^ (1 - i) * (1 / 2) ^ dyadicSlack 1 i := by
  norm_num [sum_range_succ, dyadicSlack]

private def increments0 (σ : Bool) (i : ℕ) (_ : Fin 1) : Fin 2 → ℝ :=
  if σ = true ∧ i = 0 then ![4, -2] else 0

private noncomputable def noise0 (i : ℕ) (σ : Bool) (_ : Fin 1) : ℝ :=
  if σ then (1 / 64) ^ dyadicSlack 2 i else -100

private theorem first_overflow0 :
    IsFirstOverflow univ (fun _ => 1) (fun _ => 1) (fun _ => 1)
      (increments0 true) initial 0 := by
  constructor
  · intro i hi; omega
  · norm_num [stepThreshold, inputRow, initial, increments0,
      threshold, kthLargest, entrySize, Fin.univ_succ, filter_insert, filter_singleton]

private theorem selected_tail0 :
    firstOverflowNoiseTail {0} (fun _ => 1) (fun _ => 1) (fun _ => 1)
      (increments0 true) initial 2 (fun i => 28 ^ (2 - i)) (fun i => noise0 i true 0) =
        161 / 256 := by
  have hevent (j : ℕ) :
      IsFirstOverflow univ (fun _ => 1) (fun _ => 1) (fun _ => 1)
        (increments0 true) initial j ↔ j = 0 :=
    ⟨fun hj => hj.unique first_overflow0, fun h => h ▸ first_overflow0⟩
  rw [show ({0} : Finset (Fin 1)) = univ by decide]
  unfold firstOverflowNoiseTail
  simp only [hevent]
  norm_num [sum_range_succ, noise0, dyadicSlack, sum_Ico_succ_top]

private theorem noise0_moment (i : ℕ) :
    vertexNormPow 4 1 (1 / 2) active (noise0 i) =
      ((1 / 64 : ℝ) ^ dyadicSlack 2 i) ^ 4 := by
  unfold vertexNormPow
  rw [Fintype.expect_bool]
  norm_num [active, noise0, abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64) _)]
  ring

example : vertexNormPow 4 1 (1 / 2) active
    (fun σ _ => firstOverflowNoiseTail univ (fun _ => 1) (fun _ => 1) (fun _ => 1)
      (increments0 σ) initial 2 (fun i => 28 ^ (2 - i)) (fun i => noise0 i σ 0)) =
        (161 / 256 : ℝ) ^ 4 := by
  unfold vertexNormPow
  rw [Fintype.expect_bool]
  norm_num [active, selected_tail0]

example : vertexNormPow 4 1 (1 / 2) active
    (fun σ _ => firstOverflowNoiseTail univ (fun _ => 1) (fun _ => 1) (fun _ => 1)
      (increments0 σ) initial 2 (fun i => 28 ^ (2 - i)) (fun i => noise0 i σ 0)) ≤
        (7 / 9 : ℝ) ^ 4 := by
  have h := vertexNormPow_firstOverflowNoiseTail_le_dyadic_budget
    (fun (_ : Bool) (_ : Fin 1) => (univ : Finset (Fin 1)))
    (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun σ _ => increments0 σ)
    (fun _ _ => initial) 2 (by decide : 4 ≠ 0) (N := 1) (u := 1 / 2) (by norm_num)
    active (C := 28) (q := 1 / 64) (ε := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) noise0
    (by
      intro i _ σ x hx
      have hs : σ = true := hx
      subst σ
      change 0 ≤ (1 / 64 : ℝ) ^ dyadicSlack 2 i
      positivity)
    (fun i _ => by simpa using (noise0_moment i).le)
  norm_num at h ⊢
  exact h

end NoiseDecay

end CslibFrontierTests.OverflowMomentBudget
