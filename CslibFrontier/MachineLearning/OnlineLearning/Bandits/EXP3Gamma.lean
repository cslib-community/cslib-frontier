/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.OnlineLearning.Bandits.ImportanceWeighted
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Reward-based `γ`-mixed `Exp3` for oblivious adversarial bandits

Formalizes the classical reward-based `γ`-mixed **Exp3** algorithm as a genuine partial-information
`RandomizedPolicy ι` ([AuerCesaBianchiFreundSchapire2002, §3, Theorem 3.1, Corollary 3.2],
locators not re-verified against primary PDF).

Given exploration parameter `γ ∈ (0, 1]` on `K = Fintype.card ι` arms, `Exp3` maintains exponential
weights `w_t(i) = exp ((γ / K) ∑_{s < t} ĝ_s(i))` using importance-weighted estimated rewards
`ĝ_s(i)` and plays the mixed distribution `(1 - γ) w_t(i) / ∑_k w_t(k) + γ / K`
(`exp3GammaMix`, `exp3GammaProb`). For `[0, 1]`-bounded oblivious rewards `g`, expected weak regret
satisfies:

* `G_max - 𝔼[G_Exp3] ≤ (e - 1) γ G_max + K ln K / γ` (`exp3Gamma_rewardRegret_le`),
* `G_max - 𝔼[G_Exp3] ≤ 2 √((e - 1) T K ln K)` under `γ = min 1 √(K ln K / ((e - 1) T))`
  (`exp3Gamma_rewardRegret_le_sqrt`).

## Main definitions

* `Cslib.MachineLearning.OnlineLearning.Bandits.exp3GammaWeight`: cumulative exponential weights of
  reward-based `Exp3`.
* `Cslib.MachineLearning.OnlineLearning.Bandits.exp3GammaProb`: `γ`-mixed arm-selection
  probabilities.
* `Cslib.MachineLearning.OnlineLearning.Bandits.exp3GammaPolicy`: `RandomizedPolicy ι` executing
  reward-based `Exp3`.
* `Cslib.MachineLearning.OnlineLearning.Bandits.exp3GammaRate`: tuned exploration parameter
  `min 1 √(K ln K / ((e - 1) T))`.

## Main results

* `Cslib.MachineLearning.OnlineLearning.Bandits.exp3Gamma_rewardRegret_le`: finite-time weak
  regret bound `(e - 1) γ G_max + K ln K / γ`.
* `Cslib.MachineLearning.OnlineLearning.Bandits.exp3Gamma_rewardRegret_le_sqrt`: tuned finite-time
  weak regret bound `2 √((e - 1) T K ln K)`.

## References

* [P. Auer, N. Cesa-Bianchi, Y. Freund, R. E. Schapire, *The Nonstochastic Multiarmed Bandit
  Problem*][AuerCesaBianchiFreundSchapire2002]
-/

public section

namespace Cslib.MachineLearning.OnlineLearning.Bandits

open Finset Real
open scoped BigOperators

section RewardEXP3

/-- Sharp scalar estimate `exp x ≤ 1 + x + (e - 2) x²` for `x ∈ [0, 1]`, obtained directly by
bounding `x ^ (n + 2) ≤ x ^ 2` termwise in the exponential power series. -/
private theorem exp_le_one_add_add_exp_one_sub_two_mul_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    exp x ≤ 1 + x + (exp 1 - 2) * x ^ 2 := by
  have hsum_x : HasSum (fun n : ℕ => x ^ n / n.factorial) (exp x) := by
    simpa only [Real.exp_eq_exp_ℝ, smul_eq_mul, inv_mul_eq_div] using
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x
  have hsum_1 : HasSum (fun n : ℕ => (1 : ℝ) ^ n / n.factorial) (exp 1) := by
    simpa only [Real.exp_eq_exp_ℝ, smul_eq_mul, inv_mul_eq_div] using
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (1 : ℝ)
  have htail_x := (hasSum_nat_add_iff' 2).mpr hsum_x
  have htail_1 := (hasSum_nat_add_iff' 2).mpr hsum_1
  have hinit_x : (∑ i ∈ range 2, x ^ i / (i.factorial : ℝ)) = 1 + x := by
    simp [sum_range_succ, Nat.factorial]
  have hinit_1 : (∑ i ∈ range 2, (1 : ℝ) ^ i / (i.factorial : ℝ)) = 2 := by
    norm_num [sum_range_succ, Nat.factorial]
  rw [hinit_x] at htail_x
  rw [hinit_1] at htail_1
  have hle : (∑' n : ℕ, x ^ (n + 2) / (n + 2).factorial) ≤
      x ^ 2 * ∑' n : ℕ, (1 : ℝ) ^ (n + 2) / (n + 2).factorial := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n => ?_) htail_x.summable (htail_1.summable.mul_left (x ^ 2))
    rw [one_pow, pow_add x n 2, mul_comm (x ^ n) (x ^ 2), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (pow_le_one₀ hx0 hx1) (Nat.cast_nonneg _)) (sq_nonneg x)
  rw [htail_x.tsum_eq, htail_1.tsum_eq] at hle
  linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Mixing distribution `(1 - γ) * (w_i / ∑_k w_k) + γ / K` of reward-based `Exp3`, clamped to
`[0, 1]` outside `γ ∈ [0, 1]` so `exp3GammaPolicy` is total without precondition proofs. -/
private noncomputable def exp3GammaMix (γ : ℝ) (w : ι → ℝ) (i : ι) : ℝ :=
  let γ' := max 0 (min 1 γ)
  (1 - γ') * (w i / ∑ k, w k) + γ' / Fintype.card ι

/-- One-round multiplicative weight update `w_i * exp ((γ / K) * ĝ_i)` of reward-based `Exp3`
([AuerCesaBianchiFreundSchapire2002, §3], locator not re-verified against primary PDF). -/
private noncomputable def exp3GammaStep (γ : ℝ) (w : ι → ℝ) (step : BanditStep ι) (i : ι) : ℝ :=
  let γ' := max 0 (min 1 γ)
  w i * exp ((γ' / Fintype.card ι) * importanceWeightedEst (exp3GammaMix γ w) step i)

/-- Cumulative weights of reward-based `Exp3` after observing `hist`. -/
noncomputable def exp3GammaWeight (γ : ℝ) (hist : List (BanditStep ι)) : ι → ℝ :=
  hist.foldl (exp3GammaStep γ) (fun _ => 1)

/-- Arm-selection probability distribution of reward-based `Exp3` after observing `hist`. -/
noncomputable def exp3GammaProb (γ : ℝ) (hist : List (BanditStep ι)) (i : ι) : ℝ :=
  exp3GammaMix γ (exp3GammaWeight γ hist) i

@[simp]
theorem exp3GammaWeight_nil (γ : ℝ) (i : ι) :
    exp3GammaWeight γ ([] : List (BanditStep ι)) i = 1 := by
  simp [exp3GammaWeight]

theorem exp3GammaWeight_append_singleton (γ : ℝ) (hist : List (BanditStep ι)) (step : BanditStep ι)
    (i : ι) :
    exp3GammaWeight γ (hist ++ [step]) i =
      exp3GammaWeight γ hist i *
        exp ((max 0 (min 1 γ) / Fintype.card ι) *
          importanceWeightedEst (exp3GammaProb γ hist) step i) := by
  simp [exp3GammaWeight, exp3GammaStep, exp3GammaProb]

theorem exp3GammaWeight_pos (γ : ℝ) (hist : List (BanditStep ι)) (i : ι) :
    0 < exp3GammaWeight γ hist i := by
  induction hist using List.reverseRecOn with
  | nil => simp
  | append_singleton hist step ih =>
    rw [exp3GammaWeight_append_singleton]
    exact mul_pos ih (exp_pos _)

theorem sum_exp3GammaWeight_pos [Nonempty ι] (γ : ℝ) (hist : List (BanditStep ι)) :
    0 < ∑ k, exp3GammaWeight γ hist k :=
  sum_pos (fun k _ => exp3GammaWeight_pos γ hist k) univ_nonempty

private theorem exp3GammaWeight_div_nonneg [Nonempty ι] (γ : ℝ) (hist : List (BanditStep ι))
    (i : ι) : 0 ≤ exp3GammaWeight γ hist i / ∑ k, exp3GammaWeight γ hist k :=
  div_nonneg (exp3GammaWeight_pos γ hist i).le (sum_exp3GammaWeight_pos γ hist).le

theorem exp3GammaProb_nonneg [Nonempty ι] (γ : ℝ) (hist : List (BanditStep ι)) (i : ι) :
    0 ≤ exp3GammaProb γ hist i := by
  rw [exp3GammaProb, exp3GammaMix]
  set γ' := max 0 (min 1 γ)
  have hγ0 : 0 ≤ γ' := le_max_left _ _
  have hγ1 : γ' ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hw0 := exp3GammaWeight_div_nonneg γ hist i
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hγ1) hw0) (div_nonneg hγ0 (Nat.cast_nonneg _))

theorem exp3GammaProb_pos_of_pos [Nonempty ι] {γ : ℝ} (hγ0 : 0 < γ)
    (hist : List (BanditStep ι)) (i : ι) :
    0 < exp3GammaProb γ hist i := by
  rw [exp3GammaProb, exp3GammaMix]
  set γ' := max 0 (min 1 γ)
  have hγ' : 0 < γ' := lt_max_of_lt_right (lt_min zero_lt_one hγ0)
  have hγ1 : γ' ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hw0 := exp3GammaWeight_div_nonneg γ hist i
  have hK : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hγ1) hw0) (div_pos hγ' hK)

theorem exp3GammaProb_ge_div_card [Nonempty ι] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hist : List (BanditStep ι)) (i : ι) :
    γ / Fintype.card ι ≤ exp3GammaProb γ hist i := by
  rw [exp3GammaProb, exp3GammaMix]
  have hclamp : max 0 (min 1 γ) = γ := by rw [min_eq_right hγ1, max_eq_right hγ0]
  rw [hclamp]
  have hw0 := exp3GammaWeight_div_nonneg γ hist i
  linarith [mul_nonneg (sub_nonneg.mpr hγ1) hw0]

@[simp]
theorem exp3GammaProb_nil [Nonempty ι] (γ : ℝ) (i : ι) :
    exp3GammaProb γ ([] : List (BanditStep ι)) i = 1 / Fintype.card ι := by
  rw [exp3GammaProb, exp3GammaMix]
  simp only [exp3GammaWeight_nil, sum_const, card_univ, nsmul_eq_mul, mul_one]
  set γ' := max 0 (min 1 γ)
  have hK : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp
  ring

theorem sum_exp3GammaProb [Nonempty ι] (γ : ℝ) (hist : List (BanditStep ι)) :
    ∑ i, exp3GammaProb γ hist i = 1 := by
  unfold exp3GammaProb exp3GammaMix
  set γ' := max 0 (min 1 γ)
  have hK : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hW : (∑ k, exp3GammaWeight γ hist k) ≠ 0 := (sum_exp3GammaWeight_pos γ hist).ne'
  simp only [sum_add_distrib, ← mul_sum, ← sum_div, div_self hW, mul_one, sum_const, card_univ,
    nsmul_eq_mul]
  field_simp
  ring

/-- Reward-based `γ`-mixed `Exp3` as a partial-information `RandomizedPolicy`
([AuerCesaBianchiFreundSchapire2002, §3], locator not re-verified against primary PDF). -/
noncomputable def exp3GammaPolicy [Nonempty ι] (γ : ℝ) : RandomizedPolicy ι :=
  policyOfProb (exp3GammaProb γ) (exp3GammaProb_nonneg γ) (sum_exp3GammaProb γ)

@[simp]
theorem toReal_exp3GammaPolicy_play [Nonempty ι] (γ : ℝ) (hist : List (BanditStep ι)) (i : ι) :
    ((exp3GammaPolicy γ).play hist i).toReal = exp3GammaProb γ hist i :=
  toReal_policyOfProb_play _ _ _ hist i

private theorem expected_sum_gammaEst_eq [Nonempty ι] {γ : ℝ} (hγ0 : 0 < γ)
    (g : ℕ → ι → ℝ) (T : ℕ) (i : ι) :
    (∑ traj : Fin T → ι, (trajectoryPMF (exp3GammaPolicy γ) g T traj).toReal *
      ∑ t : Fin T, importanceWeightedEst (exp3GammaProb γ (prefixHistory g traj t.val t.isLt.le))
        ⟨traj t, g t (traj t)⟩ i) =
      ∑ t ∈ range T, g t i :=
  expected_sum_importanceWeightedEst_eq (exp3GammaPolicy γ) (exp3GammaProb γ)
    (toReal_exp3GammaPolicy_play γ)
    (fun hist a => (exp3GammaProb_pos_of_pos hγ0 hist a).ne') g T i

private theorem expected_sum_sq_div_gammaProb_eq [Nonempty ι] {γ : ℝ} (hγ0 : 0 < γ)
    (g : ℕ → ι → ℝ) (T : ℕ) :
    (∑ traj : Fin T → ι, (trajectoryPMF (exp3GammaPolicy γ) g T traj).toReal *
      ∑ t : Fin T,
        g t (traj t) ^ 2 / exp3GammaProb γ (prefixHistory g traj t.val t.isLt.le) (traj t)) =
      ∑ t ∈ range T, ∑ a : ι, g t a ^ 2 :=
  expected_sum_sq_div_probFn_eq (exp3GammaPolicy γ) (exp3GammaProb γ)
    (toReal_exp3GammaPolicy_play γ)
    (fun hist a => (exp3GammaProb_pos_of_pos hγ0 hist a).ne') g T

private theorem exp3GammaWeight_div_le_prob_div [Nonempty ι] {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hist : List (BanditStep ι)) (j : ι) :
    exp3GammaWeight γ hist j / ∑ k, exp3GammaWeight γ hist k ≤
      exp3GammaProb γ hist j / (1 - γ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hK : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hclamp : max 0 (min 1 γ) = γ := by rw [min_eq_right hγ1.le, max_eq_right hγ0.le]
  rw [le_div_iff₀ h1γ, exp3GammaProb, exp3GammaMix, hclamp,
    mul_comm (exp3GammaWeight γ hist j / ∑ k, exp3GammaWeight γ hist k) (1 - γ)]
  linarith [div_nonneg hγ0.le hK.le]

private theorem exp3GammaWeight_append_div_le [Nonempty ι] {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hist : List (BanditStep ι)) {step : BanditStep ι} (hstep : step.value ∈ Set.Icc (0 : ℝ) 1)
    (j : ι) :
    exp3GammaWeight γ (hist ++ [step]) j / ∑ k, exp3GammaWeight γ hist k ≤
      exp3GammaWeight γ hist j / ∑ k, exp3GammaWeight γ hist k +
        (exp3GammaProb γ hist j / (1 - γ)) *
          ((γ / Fintype.card ι) * importanceWeightedEst (exp3GammaProb γ hist) step j +
            (exp 1 - 2) *
              ((γ / Fintype.card ι) *
                importanceWeightedEst (exp3GammaProb γ hist) step j) ^ 2) := by
  set K : ℝ := (Fintype.card ι : ℝ)
  set W := ∑ k, exp3GammaWeight γ hist k
  have hK : 0 < K := Nat.cast_pos.mpr Fintype.card_pos
  have hW : 0 < W := sum_exp3GammaWeight_pos γ hist
  have hclamp : max 0 (min 1 γ) = γ := by rw [min_eq_right hγ1.le, max_eq_right hγ0.le]
  rw [exp3GammaWeight_append_singleton, hclamp, mul_div_right_comm]
  set x := (γ / K) * importanceWeightedEst (exp3GammaProb γ hist) step j
  have hx0 : 0 ≤ x := mul_nonneg (div_nonneg hγ0.le hK.le)
    (importanceWeightedEst_nonneg (exp3GammaProb_nonneg γ hist _) hstep.1 j)
  have hx1 : x ≤ 1 := by
    dsimp only [x]
    rw [importanceWeightedEst_apply]
    split_ifs
    · have hp_ge := exp3GammaProb_ge_div_card hγ0.le hγ1.le hist step.arm
      have hv1 : step.value ≤ 1 := hstep.2
      calc (γ / K) * (step.value / exp3GammaProb γ hist step.arm)
          ≤ (γ / K) * (1 / (γ / K)) := by gcongr
        _ = 1 := by field_simp
    · simp
  have hexp := exp_le_one_add_add_exp_one_sub_two_mul_sq hx0 hx1
  have hw_le_p := exp3GammaWeight_div_le_prob_div hγ0 hγ1 hist j
  have he2 : 0 ≤ exp 1 - 2 := by linarith [add_one_le_exp (1 : ℝ)]
  have hnonneg_quad : 0 ≤ x + (exp 1 - 2) * x ^ 2 := by positivity
  have hw0 : 0 ≤ exp3GammaWeight γ hist j / W :=
    div_nonneg (exp3GammaWeight_pos γ hist j).le hW.le
  calc (exp3GammaWeight γ hist j / W) * exp x
      ≤ (exp3GammaWeight γ hist j / W) * (1 + (x + (exp 1 - 2) * x ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) hw0
    _ = (exp3GammaWeight γ hist j / W) +
          (exp3GammaWeight γ hist j / W) * (x + (exp 1 - 2) * x ^ 2) := by ring
    _ ≤ (exp3GammaWeight γ hist j / W) +
          (exp3GammaProb γ hist j / (1 - γ)) * (x + (exp 1 - 2) * x ^ 2) := by gcongr

private theorem exp3Gamma_log_sum_weight_step_le [Nonempty ι] {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {g : ℕ → ι → ℝ} {T : ℕ} (hg : ∀ s < T, ∀ a, g s a ∈ Set.Icc (0 : ℝ) 1)
    (traj : Fin T → ι) (t : Fin T) :
    log (∑ j, exp3GammaWeight γ (prefixHistory g traj (t.val + 1) t.isLt) j) -
      log (∑ j, exp3GammaWeight γ (prefixHistory g traj t.val t.isLt.le) j) ≤
      ((γ / Fintype.card ι) / (1 - γ)) * g t (traj t) +
        ((exp 1 - 2) * (γ / Fintype.card ι) ^ 2 / (1 - γ)) *
          (g t (traj t) ^ 2 /
            exp3GammaProb γ (prefixHistory g traj t.val t.isLt.le) (traj t)) := by
  set K : ℝ := (Fintype.card ι : ℝ)
  set hist := prefixHistory g traj t.val t.isLt.le
  set step : BanditStep ι := ⟨traj t, g t (traj t)⟩
  rw [prefixHistory_succ g traj t.isLt]
  change log (∑ j, exp3GammaWeight γ (hist ++ [step]) j) - log (∑ j, exp3GammaWeight γ hist j) ≤ _
  set W := ∑ k, exp3GammaWeight γ hist k
  have hW : 0 < W := sum_exp3GammaWeight_pos γ hist
  have hW1 : 0 < ∑ j, exp3GammaWeight γ (hist ++ [step]) j :=
    sum_exp3GammaWeight_pos γ (hist ++ [step])
  rw [← log_div hW1.ne' hW.ne']
  have hratio : (∑ j, exp3GammaWeight γ (hist ++ [step]) j) / W ≤
      1 + ((γ / K) / (1 - γ)) * g t (traj t) +
        ((exp 1 - 2) * (γ / K) ^ 2 / (1 - γ)) *
          (g t (traj t) ^ 2 / exp3GammaProb γ hist (traj t)) := by
    rw [sum_div]
    calc ∑ j, exp3GammaWeight γ (hist ++ [step]) j / W
        ≤ ∑ j, (exp3GammaWeight γ hist j / W +
            (exp3GammaProb γ hist j / (1 - γ)) *
              ((γ / K) * importanceWeightedEst (exp3GammaProb γ hist) step j +
                (exp 1 - 2) *
                  ((γ / K) * importanceWeightedEst (exp3GammaProb γ hist) step j) ^ 2)) :=
          sum_le_sum fun j _ =>
            exp3GammaWeight_append_div_le hγ0 hγ1 hist (hg t t.isLt (traj t)) j
      _ = 1 + ((γ / K) / (1 - γ)) * g t (traj t) +
            ((exp 1 - 2) * (γ / K) ^ 2 / (1 - γ)) *
              (g t (traj t) ^ 2 / exp3GammaProb γ hist (traj t)) := by
          simp only [sum_add_distrib, ← sum_div]
          have hWW : (∑ j, exp3GammaWeight γ hist j) / W = 1 := div_self hW.ne'
          have hp_ne : exp3GammaProb γ hist step.arm ≠ 0 :=
            (exp3GammaProb_pos_of_pos hγ0 hist step.arm).ne'
          have hlin : (∑ j, (exp3GammaProb γ hist j / (1 - γ)) *
              ((γ / K) * importanceWeightedEst (exp3GammaProb γ hist) step j +
                (exp 1 - 2) *
                  ((γ / K) * importanceWeightedEst (exp3GammaProb γ hist) step j) ^ 2)) =
              ((γ / K) / (1 - γ)) *
                (∑ j, exp3GammaProb γ hist j *
                  importanceWeightedEst (exp3GammaProb γ hist) step j) +
              ((exp 1 - 2) * (γ / K) ^ 2 / (1 - γ)) *
                (∑ j, exp3GammaProb γ hist j *
                  importanceWeightedEst (exp3GammaProb γ hist) step j ^ 2) := by
            rw [mul_sum, mul_sum, ← sum_add_distrib]
            exact sum_congr rfl fun j _ => by ring
          rw [hWW, hlin, sum_mul_importanceWeightedEst hp_ne,
            sum_mul_sq_importanceWeightedEst hp_ne]
          dsimp only [step]
          ring
  have hlog := (log_le_sub_one_of_pos (div_pos hW1 hW)).trans (sub_le_sub_right hratio 1)
  linarith

private theorem exp3Gamma_tel_log_sum_weight (γ : ℝ) (g : ℕ → ι → ℝ) (T : ℕ)
    (traj : Fin T → ι) :
    log (∑ j, exp3GammaWeight γ (prefixHistory g traj T le_rfl) j) - log (Fintype.card ι : ℝ) =
      ∑ t : Fin T, (log (∑ j, exp3GammaWeight γ (prefixHistory g traj (t.val + 1) t.isLt) j) -
        log (∑ j, exp3GammaWeight γ (prefixHistory g traj t.val t.isLt.le) j)) := by
  let pot (s : ℕ) : ℝ :=
    if hs : s ≤ T then log (∑ j, exp3GammaWeight γ (prefixHistory g traj s hs) j) else 0
  have hpot0 : pot 0 = log (Fintype.card ι : ℝ) := by simp [pot]
  have hpotT : pot T = log (∑ j, exp3GammaWeight γ (prefixHistory g traj T le_rfl) j) := by
    simp [pot]
  have hterm_eq : ∀ t : Fin T,
      log (∑ j, exp3GammaWeight γ (prefixHistory g traj (t.val + 1) t.isLt) j) -
        log (∑ j, exp3GammaWeight γ (prefixHistory g traj t.val t.isLt.le) j) =
        pot (t.val + 1) - pot t.val := fun t => by
    simp [pot, t.isLt, t.isLt.le]
  simp_rw [hterm_eq]
  rw [Fin.sum_univ_eq_sum_range (fun s => pot (s + 1) - pot s) T, sum_range_sub, hpotT, hpot0]

private theorem log_exp3GammaWeight_prefix_eq {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (g : ℕ → ι → ℝ) {T : ℕ} (traj : Fin T → ι) (i : ι) (s : ℕ) (hs : s ≤ T) :
    log (exp3GammaWeight γ (prefixHistory g traj s hs) i) =
      (γ / Fintype.card ι) * ∑ r : Fin s,
        importanceWeightedEst
          (exp3GammaProb γ (prefixHistory g traj r.val (r.isLt.le.trans hs)))
          ⟨traj ⟨r.val, r.isLt.trans_le hs⟩, g r.val (traj ⟨r.val, r.isLt.trans_le hs⟩)⟩ i := by
  have hclamp : max 0 (min 1 γ) = γ := by rw [min_eq_right hγ1, max_eq_right hγ0]
  induction s with
  | zero => simp
  | succ s ihs =>
    rw [prefixHistory_succ g traj hs, exp3GammaWeight_append_singleton, hclamp]
    rw [log_mul (exp3GammaWeight_pos γ _ i).ne' (exp_pos _).ne', log_exp,
      ihs (Nat.le_of_succ_le hs), Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    ring

private theorem exp3Gamma_pathwise_bound [Nonempty ι] {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {g : ℕ → ι → ℝ} {T : ℕ} (hg : ∀ s < T, ∀ a, g s a ∈ Set.Icc (0 : ℝ) 1)
    (traj : Fin T → ι) (i : ι) :
    (1 - γ) * (∑ t : Fin T,
      importanceWeightedEst (exp3GammaProb γ (prefixHistory g traj t.val t.isLt.le))
        ⟨traj t, g t (traj t)⟩ i) -
      (1 - γ) * Fintype.card ι * log (Fintype.card ι) / γ ≤
      (∑ t : Fin T, g t (traj t)) +
        (exp 1 - 2) * (γ / Fintype.card ι) *
          ∑ t : Fin T,
            g t (traj t) ^ 2 / exp3GammaProb γ (prefixHistory g traj t.val t.isLt.le) (traj t) := by
  set K : ℝ := (Fintype.card ι : ℝ)
  have hK : 0 < K := Nat.cast_pos.mpr Fintype.card_pos
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hsum_step := sum_le_sum (s := (univ : Finset (Fin T))) fun t _ =>
    exp3Gamma_log_sum_weight_step_le hγ0 hγ1 hg traj t
  simp only [sum_add_distrib, ← mul_sum, ← exp3Gamma_tel_log_sum_weight γ g T traj] at hsum_step
  have hle_sum : exp3GammaWeight γ (prefixHistory g traj T le_rfl) i ≤
      ∑ j, exp3GammaWeight γ (prefixHistory g traj T le_rfl) j :=
    single_le_sum (fun j _ => (exp3GammaWeight_pos γ _ j).le) (mem_univ i)
  have hlow := (log_exp3GammaWeight_prefix_eq hγ0.le hγ1.le g traj i T le_rfl).symm.trans_le
    (log_le_log (exp3GammaWeight_pos γ _ i) hle_sum)
  have hcomb : (γ / K) * (∑ t : Fin T,
      importanceWeightedEst (exp3GammaProb γ (prefixHistory g traj t.val t.isLt.le))
        ⟨traj t, g t (traj t)⟩ i) -
      log K ≤
      ((γ / K) / (1 - γ)) * (∑ t : Fin T, g t (traj t)) +
        ((exp 1 - 2) * (γ / K) ^ 2 / (1 - γ)) *
          ∑ t : Fin T,
            g t (traj t) ^ 2 / exp3GammaProb γ (prefixHistory g traj t.val t.isLt.le) (traj t) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb (div_pos (mul_pos hK h1γ) hγ0).le
  convert hmul using 1
  · field_simp
  · field_simp

private theorem exp3Gamma_expected_bound_lt_one [Nonempty ι] {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {g : ℕ → ι → ℝ} (T : ℕ) (hg : ∀ s < T, ∀ a, g s a ∈ Set.Icc (0 : ℝ) 1) (iStar : ι) :
    (1 - γ) * (∑ t ∈ range T, g t iStar) - (1 - γ) * Fintype.card ι * log (Fintype.card ι) / γ ≤
      expectedTotal (exp3GammaPolicy γ) g T +
        (exp 1 - 2) * (γ / Fintype.card ι) * ∑ t ∈ range T, ∑ a : ι, g t a ^ 2 := by
  set K : ℝ := (Fintype.card ι : ℝ)
  rw [expectedTotal_def]
  have hsum := sum_le_sum fun traj (_ : traj ∈ (univ : Finset (Fin T → ι))) =>
    mul_le_mul_of_nonneg_left (exp3Gamma_pathwise_bound hγ0 hγ1 hg traj iStar)
      (@ENNReal.toReal_nonneg (trajectoryPMF (exp3GammaPolicy γ) g T traj))
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, ← sum_mul,
    Cslib.Probability.PMF.sum_toReal, one_mul] at hsum
  have hest : (∑ x : Fin T → ι, (trajectoryPMF (exp3GammaPolicy γ) g T x).toReal *
      ((1 - γ) * ∑ t : Fin T,
        importanceWeightedEst (exp3GammaProb γ (prefixHistory g x t.val t.isLt.le))
          ⟨x t, g t (x t)⟩ iStar)) = (1 - γ) * ∑ t ∈ range T, g t iStar := by
    rw [← expected_sum_gammaEst_eq hγ0 g T iStar, mul_sum]
    exact sum_congr rfl fun x _ => by ring
  have hvar : (∑ x : Fin T → ι, (trajectoryPMF (exp3GammaPolicy γ) g T x).toReal *
      ((exp 1 - 2) * (γ / K) *
        ∑ t : Fin T,
          g t (x t) ^ 2 / exp3GammaProb γ (prefixHistory g x t.val t.isLt.le) (x t))) =
      (exp 1 - 2) * (γ / K) * ∑ t ∈ range T, ∑ a : ι, g t a ^ 2 := by
    rw [← expected_sum_sq_div_gammaProb_eq hγ0 g T, mul_sum]
    exact sum_congr rfl fun x _ => by ring
  rw [hest, hvar] at hsum
  exact hsum

omit [DecidableEq ι] in
private theorem exp3Gamma_sum_sq_le_card_mul_bestCumReward [Nonempty ι] {g : ℕ → ι → ℝ} (T : ℕ)
    (hg : ∀ s < T, ∀ a, g s a ∈ Set.Icc (0 : ℝ) 1) :
    ∑ t ∈ range T, ∑ a : ι, g t a ^ 2 ≤ Fintype.card ι * bestCumReward g T := by
  calc ∑ t ∈ range T, ∑ a : ι, g t a ^ 2
      ≤ ∑ t ∈ range T, ∑ a : ι, g t a := sum_le_sum fun t ht => sum_le_sum fun a _ => by
        have h01 := hg t (mem_range.mp ht) a
        nlinarith [h01.1, h01.2]
    _ = ∑ a : ι, ∑ t ∈ range T, g t a := sum_comm
    _ ≤ ∑ _a : ι, bestCumReward g T := sum_le_sum fun a _ => by
        rw [bestCumReward_def]
        exact le_sup' (fun i => ∑ t ∈ range T, g t i) (mem_univ a)
    _ = Fintype.card ι * bestCumReward g T := by simp

/-- **Expected weak regret of `Exp3`** ([AuerCesaBianchiFreundSchapire2002, Theorem 3.1], locator
not re-verified against primary PDF): for `γ ∈ (0, 1]` and `[0, 1]` rewards `g`,
`G_max - 𝔼[G_Exp3] ≤ (e - 1) γ G_max + K ln K / γ`. -/
theorem exp3Gamma_rewardRegret_le [Nonempty ι] {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {g : ℕ → ι → ℝ} (T : ℕ) (hg : ∀ s < T, ∀ a, g s a ∈ Set.Icc (0 : ℝ) 1) :
    obliviousRewardRegret (exp3GammaPolicy γ) g T ≤
      (exp 1 - 1) * γ * bestCumReward g T +
        Fintype.card ι * log (Fintype.card ι) / γ := by
  set K : ℝ := (Fintype.card ι : ℝ) with hKdef
  have hK : 0 < K := Nat.cast_pos.mpr Fintype.card_pos
  have hGmax_nonneg : 0 ≤ bestCumReward g T := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    rw [bestCumReward_def]
    refine le_trans ?_ (le_sup' (fun i => ∑ t ∈ range T, g t i) (mem_univ i₀))
    exact sum_nonneg fun t ht => (hg t (mem_range.mp ht) i₀).1
  have hlogK : 0 ≤ log K := by
    rw [hKdef]
    exact log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero)
  rcases eq_or_lt_of_le hγ1 with rfl | hγlt
  · rw [obliviousRewardRegret_def]
    have hexp_ge : (5 : ℝ) / 2 ≤ exp 1 := by
      have hq := quadratic_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1)
      linarith
    have hE0 : 0 ≤ expectedTotal (exp3GammaPolicy 1) g T :=
      expectedTotal_nonneg _ fun t ht a => (hg t ht a).1
    have hKL0 : 0 ≤ K * log K / 1 := by positivity
    nlinarith
  · obtain ⟨iStar, _, hiStar⟩ :=
      exists_mem_eq_sup' univ_nonempty (fun i : ι => ∑ t ∈ range T, g t i)
    rw [obliviousRewardRegret_def]
    have havg := exp3Gamma_expected_bound_lt_one hγ0 hγlt T hg iStar
    have he2 : 0 ≤ exp 1 - 2 := by linarith [add_one_le_exp (1 : ℝ)]
    have hvar_bound : (exp 1 - 2) * (γ / K) * ∑ t ∈ range T, ∑ a : ι, g t a ^ 2 ≤
        (exp 1 - 2) * γ * bestCumReward g T := by
      calc (exp 1 - 2) * (γ / K) * ∑ t ∈ range T, ∑ a : ι, g t a ^ 2
          ≤ (exp 1 - 2) * (γ / K) * (K * bestCumReward g T) :=
            mul_le_mul_of_nonneg_left (exp3Gamma_sum_sq_le_card_mul_bestCumReward T hg)
              (by positivity)
        _ = (exp 1 - 2) * γ * bestCumReward g T := by field_simp
    have hKL_le : (1 - γ) * K * log K / γ ≤ K * log K / γ :=
      div_le_div_of_nonneg_right (by nlinarith [mul_nonneg (mul_nonneg hγ0.le hK.le) hlogK])
        hγ0.le
    have hGstar : ∑ t ∈ range T, g t iStar = bestCumReward g T := by
      rw [bestCumReward_def]
      exact hiStar.symm
    rw [hGstar] at havg
    nlinarith

/-- Horizon-tuned exploration parameter `min 1 √(K ln K / ((e - 1) T))` of
[AuerCesaBianchiFreundSchapire2002, Corollary 3.2] (`1` in the trivial cases `K ≤ 1` or `T = 0`). -/
noncomputable def exp3GammaRate (K T : ℕ) : ℝ :=
  if K ≤ 1 ∨ T = 0 then 1 else min 1 √(K * log K / ((exp 1 - 1) * T))

private theorem exp3Gamma_rewardRegret_one_le_sqrt_of_lt [Nonempty ι] {g : ℕ → ι → ℝ} (T : ℕ)
    (hg : ∀ s < T, ∀ a, g s a ∈ Set.Icc (0 : ℝ) 1) (hT : 0 < T)
    (hGmax_le_T : bestCumReward g T ≤ T)
    (hgt1 : 1 < √((Fintype.card ι : ℝ) * log (Fintype.card ι) / ((exp 1 - 1) * T))) :
    obliviousRewardRegret (exp3GammaPolicy 1) g T ≤
      2 * √((exp 1 - 1) * T * Fintype.card ι * log (Fintype.card ι)) := by
  set K : ℕ := Fintype.card ι
  have he1 : 1 < exp 1 - 1 := by
    have hq := quadratic_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1)
    linarith
  have he0 : 0 < exp 1 - 1 := by linarith
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hK : 0 < (K : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlogK : 0 ≤ log (K : ℝ) :=
    log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero)
  have hKL_nonneg : 0 ≤ (K : ℝ) * log K := mul_nonneg hK.le hlogK
  set γ₀ := √((K : ℝ) * log K / ((exp 1 - 1) * T))
  have hγ₀_pos : 0 < γ₀ := lt_trans zero_lt_one hgt1
  have h1_lt_div : 1 < (K : ℝ) * log K / ((exp 1 - 1) * T) := by
    have hsq := mul_lt_mul_of_pos_left hgt1 hγ₀_pos
    have hself : γ₀ * γ₀ = (K : ℝ) * log K / ((exp 1 - 1) * T) :=
      mul_self_sqrt (div_nonneg hKL_nonneg (by positivity))
    linarith
  have heT_lt : (exp 1 - 1) * T < K * log K := by
    linarith [(lt_div_iff₀ (mul_pos he0 hTr)).mp h1_lt_div]
  have hreg_le_T : obliviousRewardRegret (exp3GammaPolicy 1) g T ≤ T := by
    rw [obliviousRewardRegret_def]
    have hE0 : 0 ≤ expectedTotal (exp3GammaPolicy 1) g T :=
      expectedTotal_nonneg _ fun t ht a => (hg t ht a).1
    linarith
  refine hreg_le_T.trans ?_
  have hT_sq : (T : ℝ) ^ 2 ≤ (2 * √((exp 1 - 1) * T * K * log K)) ^ 2 := by
    rw [mul_pow, sq_sqrt (by positivity), show (2 : ℝ) ^ 2 = 4 by norm_num]
    have h1 : (T : ℝ) ≤ (exp 1 - 1) * T := le_mul_of_one_le_left hTr.le he1.le
    have h1sq : (T : ℝ) ^ 2 ≤ ((exp 1 - 1) * T) ^ 2 := pow_le_pow_left₀ hTr.le h1 2
    have h2 : ((exp 1 - 1) * T) ^ 2 ≤ (exp 1 - 1) * T * K * log K := by
      calc ((exp 1 - 1) * T) ^ 2
          = ((exp 1 - 1) * T) * ((exp 1 - 1) * T) := sq _
        _ ≤ ((exp 1 - 1) * T) * (K * log K) :=
            mul_le_mul_of_nonneg_left heT_lt.le (mul_pos he0 hTr).le
        _ = (exp 1 - 1) * T * K * log K := by ring
    have hpos_prod : 0 ≤ (exp 1 - 1) * T * K * log K := by positivity
    linarith
  exact le_of_sq_le_sq hT_sq (by positivity)

/-- **Tuned expected weak regret of `Exp3`** ([AuerCesaBianchiFreundSchapire2002, Corollary 3.2],
locator not re-verified against primary PDF): for `[0, 1]` rewards `g` and any horizon `T : ℕ`,
`Exp3` with `γ = exp3GammaRate K T` satisfies
`obliviousRewardRegret ≤ 2 √((e - 1) T K ln K)`. -/
theorem exp3Gamma_rewardRegret_le_sqrt [Nonempty ι] {g : ℕ → ι → ℝ} (T : ℕ)
    (hg : ∀ s < T, ∀ a, g s a ∈ Set.Icc (0 : ℝ) 1) :
    obliviousRewardRegret (exp3GammaPolicy (exp3GammaRate (Fintype.card ι) T)) g T ≤
      2 * √((exp 1 - 1) * T * Fintype.card ι * log (Fintype.card ι)) := by
  set K := Fintype.card ι with hKdef
  have he0 : 0 < exp 1 - 1 := by
    have hq := quadratic_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1)
    linarith
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp [obliviousRewardRegret_def, bestCumReward_def]
  by_cases hK : K ≤ 1
  · have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hK
    refine le_trans ?_ (mul_nonneg zero_le_two (sqrt_nonneg _))
    rw [obliviousRewardRegret_def, bestCumReward_def, sub_nonpos, Finset.sup'_le_iff]
    intro i _
    rw [expectedTotal_eq_sum_of_subsingleton _ g T i]
  · have hK2 : 2 ≤ K := by omega
    have hKL : 0 < (K : ℝ) * log K := mul_pos (by positivity) (log_pos (by exact_mod_cast hK2))
    have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hGmax_le_T : bestCumReward g T ≤ T := by
      rw [bestCumReward_def, Finset.sup'_le_iff]
      intro i _
      calc ∑ t ∈ range T, g t i
          ≤ ∑ _t ∈ range T, (1 : ℝ) := sum_le_sum fun t ht => (hg t (mem_range.mp ht) i).2
        _ = T := by simp
    have hrate : exp3GammaRate K T = min 1 √((K : ℝ) * log K / ((exp 1 - 1) * T)) := by
      have hnot : ¬ (K ≤ 1 ∨ T = 0) := by omega
      simp [exp3GammaRate, hnot]
    rw [hrate]
    set γ₀ := √((K : ℝ) * log K / ((exp 1 - 1) * T)) with hγ₀def
    have hγ₀_pos : 0 < γ₀ := sqrt_pos.mpr (div_pos hKL (mul_pos he0 hTr))
    by_cases hle1 : γ₀ ≤ 1
    · rw [min_eq_right hle1]
      refine (exp3Gamma_rewardRegret_le hγ₀_pos hle1 T hg).trans ?_
      rw [← hKdef]
      have hGterm : (exp 1 - 1) * γ₀ * bestCumReward g T ≤ (exp 1 - 1) * γ₀ * T :=
        mul_le_mul_of_nonneg_left hGmax_le_T (by positivity)
      have hbal := mul_add_div_eq_two_mul_sqrt (mul_pos he0 hTr) hKL
      rw [show γ₀ * ((exp 1 - 1) * T) = (exp 1 - 1) * γ₀ * T by ring,
        show ((exp 1 - 1) * T) * (K * log K) = (exp 1 - 1) * T * K * log K by ring] at hbal
      linarith
    · push Not at hle1
      rw [min_eq_left hle1.le]
      exact exp3Gamma_rewardRegret_one_le_sqrt_of_lt T hg hT hGmax_le_T hle1

end RewardEXP3

end Cslib.MachineLearning.OnlineLearning.Bandits
