/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.MachineLearning.OnlineLearning.SwapReduction
import CslibFrontier.MachineLearning.OnlineLearning.SwapRegret

/-!
# Tests for swap regret and the black-box external-to-swap reduction

Concrete separations and boundary checks:
- Zero external regret with positive swap regret (`3`)
- Unique stationary vector of a 2-state Markov chain (`1/3, 2/3`)
- Zero-loss uniform behavior for `blumMansourProb` and `swapMasterProb`
- Non-MW causality (`randGreedyProb`) and degenerate `T = 0`, `T = 1` capped, and `N = 1` regimes
-/

namespace CslibFrontierTests.SwapRegret

open Finset Matrix Real Cslib.MachineLearning.OnlineLearning.Experts

private noncomputable def sepLoss (t : ℕ) : Fin 3 → ℝ :=
  if t = 0 then ![1, 0, 2] else if t = 1 then ![2, 1, 0] else ![0, 2, 1]

private noncomputable def sepPlay (t : ℕ) : Fin 3 → ℝ :=
  if t = 0 then ![1, 0, 0] else if t = 1 then ![0, 1, 0] else ![0, 0, 1]

-- Zero external regret across all actions `k : Fin 3`, yet swap regret `3` under cyclic swap.
example (k : Fin 3) :
    (∑ t ∈ range 3, ∑ i, sepPlay t i * sepLoss t i ≤ ∑ t ∈ range 3, sepLoss t k) ∧
    (∑ t ∈ range 3, ∑ i, sepPlay t i * sepLoss t i =
      ∑ t ∈ range 3, ∑ i, sepPlay t i * sepLoss t (![1, 2, 0] i) + 3) := by
  refine ⟨by fin_cases k <;> norm_num [sepPlay, sepLoss, sum_range_succ, Fin.sum_univ_three],
    by norm_num [sepPlay, sepLoss, sum_range_succ, Fin.sum_univ_three]⟩

-- Unique stationary distribution `(1/3, 2/3)` of `chain`.
private noncomputable def chain : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 4, 3 / 4]

example : stationaryVec chain 0 = 1 / 3 := by
  have hM : chain ∈ rowStochastic ℝ (Fin 2) := by
    rw [mem_rowStochastic_iff_sum]
    exact ⟨fun i j => by fin_cases i <;> fin_cases j <;> norm_num [chain],
      fun i => by fin_cases i <;> norm_num [chain, Fin.sum_univ_two]⟩
  have h1 := sum_stationaryVec hM
  have h2 := congrFun (stationaryVec_vecMul hM) 0
  generalize stationaryVec chain = p at h1 h2 ⊢
  simp only [Fin.sum_univ_two] at h1
  simp [vecMul_apply_eq_sum, Fin.sum_univ_two, chain] at h2
  linarith

-- Against zero losses, both `blumMansourProb` and `swapMasterProb` play uniform `1 / N`.
example {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (η : ℝ) (t : ℕ) (i : ι) :
    blumMansourProb η (fun _ _ => 0) t i = 1 / Fintype.card ι := by
  have h := congrFun (blumMansourProb_vecMul η (fun _ (_ : ι) => 0) t) i
  have h1 := sum_blumMansourProb η (fun _ (_ : ι) => (0 : ℝ)) t
  simp only [vecMul_apply_eq_sum, blumMansourMatrix_eq_prob, prob, potential, weight,
    blumMansourLoss_apply, mul_zero, hedgeFactor_apply, neg_zero, exp_zero, prod_const_one,
    sum_const, card_univ, nsmul_eq_mul, mul_one, ← sum_mul, h1, one_mul] at h
  exact h.symm

example {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (t : ℕ) (i : ι) :
    swapMasterProb (fun _ => prob (mwFactor (1 / 2))) (fun _ _ => 0) t i =
      1 / Fintype.card ι := by
  have hA : ∀ _j : ι, IsOnlineAlgorithm (prob (mwFactor (1 / 2)) : (ℕ → ι → ℝ) → ℕ → ι → ℝ) :=
    fun _ => isOnlineAlgorithm_prob (φ := mwFactor (1 / 2)) fun x hx => by
      rw [mwFactor_apply]
      linarith [hx.2]
  have h0 : ∀ s < t, ∀ k : ι, (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun _ _ _ => ⟨le_rfl, zero_le_one⟩
  have hvec := congrFun (swapMasterProb_vecMul hA h0) i
  have hsum := (isOnlineAlgorithm_swapMasterProb hA).sum_eq_one h0
  simp only [vecMul_apply_eq_sum, swapMasterMatrix_apply, prob, potential, weight,
    swapMasterLoss_apply, mul_zero, mwFactor_apply, sub_zero, prod_const_one, sum_const,
    card_univ, nsmul_eq_mul, mul_one, ← sum_mul, hsum, one_mul] at hvec
  exact hvec.symm

-- Causality on non-MW learner `randGreedyProb`.
example (ℓ : ℕ → Fin 2 → ℝ) (hℓ : ∀ s < 2, ∀ i, ℓ s i ∈ Set.Icc (0 : ℝ) 1) :
    swapMasterProb (fun _ => randGreedyProb (ι := Fin 2)) ℓ 2 =
      swapMasterProb (fun _ => randGreedyProb (ι := Fin 2))
        (fun s i => if s < 2 then ℓ s i else 99) 2 :=
  (isOnlineAlgorithm_swapMasterProb (A := fun _ => randGreedyProb (ι := Fin 2))
    (fun _ => isOnlineAlgorithm_randGreedyProb)).congr hℓ fun s hs => by
      funext i
      simp only [hs, ↓reduceIte]

-- Capped `T = 1`, degenerate `T = 0`, and single-action `N = 1` boundaries.
example (ℓ₃ : ℕ → Fin 3 → ℝ) (hℓ₃ : ∀ s < 1, ∀ i, ℓ₃ s i ∈ Set.Icc (0 : ℝ) 1)
    (ℓ₁ : ℕ → Unit → ℝ) (hℓ₁ : ∀ s < 5, ∀ i, ℓ₁ s i ∈ Set.Icc (0 : ℝ) 1) :
    (let η := min √((Fintype.card (Fin 3) : ℝ) * log (Fintype.card (Fin 3)) / (1 : ℕ)) (1 / 2);
      modRegret Set.univ (swapMasterProb (fun _ => prob (mwFactor η)) ℓ₃) ℓ₃ 1 ≤
        2 * √((1 : ℕ) * (Fintype.card (Fin 3) * log (Fintype.card (Fin 3))))) ∧
    (let η := min √((Fintype.card (Fin 3) : ℝ) * log (Fintype.card (Fin 3)) / (0 : ℕ)) (1 / 2);
      modRegret Set.univ (swapMasterProb (fun _ => prob (mwFactor η)) ℓ₃) ℓ₃ 0 ≤ 0) ∧
    (let η := min √((Fintype.card Unit : ℝ) * log (Fintype.card Unit) / (5 : ℕ)) (1 / 2);
      modRegret Set.univ (swapMasterProb (fun _ => prob (mwFactor η)) ℓ₁) ℓ₁ 5 ≤ 0) := by
  refine ⟨swapMasterMW_swap_regret_le_sqrt hℓ₃, ?_, ?_⟩
  · simpa only [Nat.cast_zero, zero_mul, sqrt_zero, mul_zero] using
      swapMasterMW_swap_regret_le_sqrt (ℓ := ℓ₃) (T := 0)
        (fun s hs => absurd hs (Nat.not_lt_zero s))
  · simpa only [Fintype.card_unit, Nat.cast_one, log_one, mul_zero, sqrt_zero] using
      swapMasterMW_swap_regret_le_sqrt hℓ₁

end CslibFrontierTests.SwapRegret
