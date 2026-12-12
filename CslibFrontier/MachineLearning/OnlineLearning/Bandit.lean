/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.OnlineLearning.Bandit.BlockSchedule
public import CslibFrontier.MachineLearning.OnlineLearning.MultiplicativeWeights
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Partial-information (multi-armed bandit) block-exploration reduction

This module formalizes the generic block-exploration reduction from the adversarial
partial-information (multi-armed bandit, MAB) model to the full-information (experts) model of
[BlumMansour2007AGT, §4.6, Theorem 4.17, pp. 94–96], building on the block-average and
collision-free exploration infrastructure in `Bandit.BlockSchedule`:

* At exploration step `t = τ * m + time (ω τ) i`, `mabPlay` plays action `i` deterministically
  (`mabPlay_apply_explore`), observes *only* the loss `ℓ t i` of the played arm, and records
  `ĉ_i^τ := ℓ t i` (`exploredLoss`).
* At the remaining `m - N` exploitation steps of block `τ`, `mabPlay` plays the distribution
  `H (exploredLoss sched ω ℓ) τ` (`mabPlay_apply_exploit`), which depends *only* on the single-arm
  losses observed during the earlier blocks' exploration rounds (`mabPlay_bandit_congr`).
* On any leftover tail rounds `t ∈ [K * m, T)` (`T - K * m < K` when `m = T / K`), `mabPlay` plays
  the uniform distribution on `ι`, avoiding any divisibility assumption `K ∣ T`.
* **Theorem 4.17 and Polynomial Weights instantiation** (`mabBlockCount`, `mabBlockLen`,
  `mabPlay_expected_loss_le_two_thirds`, `mabMW_expected_loss_le`): setting `K = ⌊(T / N)^{2/3}⌋`
  and `m = ⌊T / K⌋` for `T ≥ N` converts any `C * √(K * ln N)` full-information learner into a
  bandit learner with expected regret at most `(3 + 2 * C) * T^{2/3} * N^{1/3} * ln N`, and
  instantiating with capped Polynomial Weights (`prob (mwFactor (min √(ln N / K) (1 / 2)))`,
  `C = 2` via `mw_regret_le_sqrt_of_mem_Icc`) yields `7 * T^{2/3} * N^{1/3} * ln N`.

## Main definitions

* `Cslib.MachineLearning.OnlineLearning.Experts.mabPlay`: partial-information block-exploration
  learner (`MAB`).
* `Cslib.MachineLearning.OnlineLearning.Experts.mabBlockCount`,
  `Cslib.MachineLearning.OnlineLearning.Experts.mabBlockLen`: block count `⌊(T / N)^{2/3}⌋` and
  block length `⌊T / K⌋` of [BlumMansour2007AGT, p. 96].

## Main results

* `Cslib.MachineLearning.OnlineLearning.Experts.mabPlay_bandit_congr`: bandit-feedback causality of
  `mabPlay`.
* `Cslib.MachineLearning.OnlineLearning.Experts.mabPlay_expected_loss_le`: generic `(K, m)`
  block-reduction expected-loss bound ([BlumMansour2007AGT, §4.6, p. 95]).
* `Cslib.MachineLearning.OnlineLearning.Experts.mabPlay_expected_loss_le_two_thirds`: black-box
  `O(T^{2/3} N^{1/3} log N)` bandit reduction ([BlumMansour2007AGT, Theorem 4.17, pp. 94–96]).
* `Cslib.MachineLearning.OnlineLearning.Experts.mabMW_expected_loss_le`: explicit Polynomial Weights
  (`mwFactor`) instantiation achieving `7 * T^{2/3} * N^{1/3} * ln N` expected regret for `T ≥ N`
  ([BlumMansour2007AGT, Theorem 4.17, pp. 94–96]).

## References

* [A. Blum and Y. Mansour, *Learning, Regret Minimization, and Equilibria*][BlumMansour2007AGT]
-/

public section

namespace Cslib.MachineLearning.OnlineLearning.Experts

open Finset Real
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-! ### The partial-information block-exploration learner (`mabPlay`) -/

/-- The partial-information (multi-armed bandit) block-exploration algorithm of
[BlumMansour2007AGT, §4.6, pp. 94–96].

Inside each full block `τ = t / m < K` of length `m > 0`:
* if the in-block offset `r = t % m` equals `sched.time (ω τ) i` for some (unique) action `i : ι`,
  `mabPlay` explores by placing probability `1` on `i`;
* otherwise (`r` is not an exploration time in block `τ`), `mabPlay` exploits by playing
  `H (exploredLoss sched ω ℓ) τ`.

On any leftover tail round `t ≥ K * m`, `mabPlay` plays the uniform distribution on `ι`. -/
noncomputable def mabPlay [DecidableEq ι] {m K : ℕ} {Ω : Type*} [Fintype Ω]
    (hm : 0 < m) (sched : ExplorationSchedule ι m Ω)
    (H : (ℕ → ι → ℝ) → ℕ → ι → ℝ) (ω : Fin K → Ω) (ℓ : ℕ → ι → ℝ) (t : ℕ) (j : ι) : ℝ :=
  if hτ : t / m < K then
    if h : ∃ i : ι, sched.time (ω ⟨t / m, hτ⟩) i = ⟨t % m, Nat.mod_lt t hm⟩ then
      if j = h.choose then 1 else 0
    else
      H (exploredLoss sched ω ℓ) (t / m) j
  else
    1 / Fintype.card ι

theorem mabPlay_nonneg [DecidableEq ι] {m K : ℕ} {Ω : Type*} [Fintype Ω]
    (hm : 0 < m) (sched : ExplorationSchedule ι m Ω)
    {H : (ℕ → ι → ℝ) → ℕ → ι → ℝ} (hH : IsOnlineAlgorithm H) (ω : Fin K → Ω)
    {ℓ : ℕ → ι → ℝ} {t : ℕ} (hℓ : ∀ s < t, ∀ i, ℓ s i ∈ Set.Icc (0 : ℝ) 1) (j : ι) :
    0 ≤ mabPlay hm sched H ω ℓ t j := by
  unfold mabPlay
  split_ifs with hτ h
  · exact zero_le_one
  · exact le_rfl
  · exact hH.nonneg
      (exploredLoss_mem_Icc_of_obs sched ω fun _ hσ i => hℓ _ (blockIdx_lt_of_lt_div hσ _) i) j
  · positivity

theorem sum_mabPlay_eq_one [DecidableEq ι] [Nonempty ι] {m K : ℕ} {Ω : Type*} [Fintype Ω]
    (hm : 0 < m) (sched : ExplorationSchedule ι m Ω)
    {H : (ℕ → ι → ℝ) → ℕ → ι → ℝ} (hH : IsOnlineAlgorithm H) (ω : Fin K → Ω)
    {ℓ : ℕ → ι → ℝ} {t : ℕ} (hℓ : ∀ s < t, ∀ i, ℓ s i ∈ Set.Icc (0 : ℝ) 1) :
    ∑ j : ι, mabPlay hm sched H ω ℓ t j = 1 := by
  unfold mabPlay
  split_ifs with hτ h
  · simp only [sum_ite_eq', mem_univ, ↓reduceIte]
  · exact hH.sum_eq_one
      (exploredLoss_mem_Icc_of_obs sched ω fun _ hσ i => hℓ _ (blockIdx_lt_of_lt_div hσ _) i)
  · have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one_div, div_self hN]

/-- **Partial-information (bandit) feedback causality**: in round `t`, `mabPlay` depends *only* on
the single-arm losses observed during the earlier blocks' exploration rounds
`(σ * m + time (ω σ) i, i)` for `σ < min (t / m) K` (at each of which `mabPlay` deterministically
played action `i`, by `mabPlay_apply_explore`). Changing losses of any unplayed action, any
exploitation round, or any current/future round leaves `mabPlay`'s output unchanged. -/
theorem mabPlay_bandit_congr [DecidableEq ι] {m K : ℕ} {Ω : Type*} [Fintype Ω]
    (hm : 0 < m) (sched : ExplorationSchedule ι m Ω)
    {H : (ℕ → ι → ℝ) → ℕ → ι → ℝ} (hH : IsOnlineAlgorithm H) (ω : Fin K → Ω)
    {ℓ ℓ' : ℕ → ι → ℝ} {t : ℕ}
    (hobs : ∀ σ : Fin K, σ.val < t / m → ∀ i : ι,
      ℓ (σ.val * m + (sched.time (ω σ) i).val) i ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ σ : Fin K, σ.val < t / m → ∀ i : ι,
      ℓ (σ.val * m + (sched.time (ω σ) i).val) i =
        ℓ' (σ.val * m + (sched.time (ω σ) i).val) i) :
    mabPlay hm sched H ω ℓ t = mabPlay hm sched H ω ℓ' t := by
  funext j
  unfold mabPlay
  split_ifs with hτ _ _ <;> try rfl
  exact congrFun (hH.congr (exploredLoss_mem_Icc_of_obs sched ω hobs) fun σ hσ =>
    funext fun i => by
      simp only [exploredLoss_of_lt sched ω _ (hσ.trans hτ) i, h ⟨σ, hσ.trans hτ⟩ hσ i]) j

/-- For every fixed exploration seed sequence `ω : Fin K → Ω`, `mabPlay` is a causal online
algorithm (`IsOnlineAlgorithm`). -/
theorem isOnlineAlgorithm_mabPlay [DecidableEq ι] [Nonempty ι] {m K : ℕ} {Ω : Type*} [Fintype Ω]
    (hm : 0 < m) (sched : ExplorationSchedule ι m Ω)
    {H : (ℕ → ι → ℝ) → ℕ → ι → ℝ} (hH : IsOnlineAlgorithm H) (ω : Fin K → Ω) :
    IsOnlineAlgorithm (mabPlay hm sched H ω) where
  nonneg hℓ := mabPlay_nonneg hm sched hH ω hℓ
  sum_eq_one hℓ := sum_mabPlay_eq_one hm sched hH ω hℓ
  congr {_ _ _} hℓ h := mabPlay_bandit_congr hm sched hH ω
    (fun _ hσ i => hℓ _ (blockIdx_lt_of_lt_div hσ _) i)
    (fun _ hσ i => congrFun (h _ (blockIdx_lt_of_lt_div hσ _)) i)

/-- At the unique exploration offset assigned to action `i` in block `τ`, `mabPlay` puts mass `1`
on `i` and `0` on every other action. -/
theorem mabPlay_apply_explore [DecidableEq ι] {m K : ℕ} {Ω : Type*} [Fintype Ω]
    (hm : 0 < m) (sched : ExplorationSchedule ι m Ω)
    (H : (ℕ → ι → ℝ) → ℕ → ι → ℝ) (ω : Fin K → Ω) (ℓ : ℕ → ι → ℝ)
    (τ : Fin K) (i j : ι) :
    mabPlay hm sched H ω ℓ (τ.val * m + (sched.time (ω τ) i).val) j =
      if j = i then 1 else 0 := by
  simp only [mabPlay, blockIdx_div hm, Nat.mul_add_mod_of_lt (sched.time (ω τ) i).isLt, τ.isLt,
    ↓reduceDIte, Fin.eta]
  have hex : ∃ i' : ι, sched.time (ω τ) i' = sched.time (ω τ) i := ⟨i, rfl⟩
  simp only [hex, ↓reduceDIte, (sched.time (ω τ)).injective hex.choose_spec]

/-- On any non-exploration offset `r` in block `τ`, `mabPlay` plays the base algorithm's
distribution `H (exploredLoss sched ω ℓ) τ`. -/
theorem mabPlay_apply_exploit [DecidableEq ι] {m K : ℕ} {Ω : Type*} [Fintype Ω]
    (hm : 0 < m) (sched : ExplorationSchedule ι m Ω)
    (H : (ℕ → ι → ℝ) → ℕ → ι → ℝ) (ω : Fin K → Ω) (ℓ : ℕ → ι → ℝ)
    (τ : Fin K) {r : Fin m} (hr : ∀ i : ι, sched.time (ω τ) i ≠ r) (j : ι) :
    mabPlay hm sched H ω ℓ (τ.val * m + r.val) j = H (exploredLoss sched ω ℓ) τ.val j := by
  simp only [mabPlay, blockIdx_div hm, Nat.mul_add_mod_of_lt r.isLt, τ.isLt, ↓reduceDIte,
    Fin.eta, hr, exists_false]

private theorem mabPlay_round_loss_le_one [DecidableEq ι] [Nonempty ι] {m K : ℕ} {Ω : Type*}
    [Fintype Ω] (hm : 0 < m) (sched : ExplorationSchedule ι m Ω)
    {H : (ℕ → ι → ℝ) → ℕ → ι → ℝ} (hH : IsOnlineAlgorithm H) (ω : Fin K → Ω)
    {ℓ : ℕ → ι → ℝ} {t : ℕ} (hℓ : ∀ s ≤ t, ∀ i, ℓ s i ∈ Set.Icc (0 : ℝ) 1) :
    ∑ j, mabPlay hm sched H ω ℓ t j * ℓ t j ≤ 1 := by
  have hprev : ∀ s < t, ∀ i, ℓ s i ∈ Set.Icc (0 : ℝ) 1 := fun s hs => hℓ s hs.le
  calc
    ∑ j, mabPlay hm sched H ω ℓ t j * ℓ t j
      ≤ ∑ j, mabPlay hm sched H ω ℓ t j * 1 :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hℓ t le_rfl j).2
          (mabPlay_nonneg hm sched hH ω hprev j)
    _ = 1 := by simp [sum_mabPlay_eq_one hm sched hH ω hprev]

private theorem mabPlay_block_loss_le [DecidableEq ι] [Nonempty ι] {m K : ℕ} {Ω : Type*}
    [Fintype Ω] (hm : 0 < m) (sched : ExplorationSchedule ι m Ω)
    {H : (ℕ → ι → ℝ) → ℕ → ι → ℝ} (hH : IsOnlineAlgorithm H) (ω : Fin K → Ω)
    {ℓ : ℕ → ι → ℝ} (hℓ : ∀ t < K * m, ∀ i, ℓ t i ∈ Set.Icc (0 : ℝ) 1) (τ : Fin K) :
    ∑ r : Fin m, ∑ j, mabPlay hm sched H ω ℓ (τ.val * m + r.val) j * ℓ (τ.val * m + r.val) j ≤
      (Fintype.card ι : ℝ) +
        (m : ℝ) * ∑ j, H (exploredLoss sched ω ℓ) τ.val j * blockAvgLoss m ℓ τ.val j := by
  classical
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  set E : Finset (Fin m) := univ.image (sched.time (ω τ))
  have hE_le : ∑ r ∈ E,
      ∑ j, mabPlay hm sched H ω ℓ (τ.val * m + r.val) j * ℓ (τ.val * m + r.val) j ≤
      (Fintype.card ι : ℝ) := by
    calc
      ∑ r ∈ E, ∑ j, mabPlay hm sched H ω ℓ (τ.val * m + r.val) j * ℓ (τ.val * m + r.val) j
        ≤ ∑ _r ∈ E, (1 : ℝ) := sum_le_sum fun r _ => mabPlay_round_loss_le_one hm sched hH ω
            fun s hs => hℓ s (hs.trans_lt (blockIdx_lt τ.isLt r))
      _ = (Fintype.card ι : ℝ) := by
          simp [E, card_image_of_injective _ (sched.time (ω τ)).injective]
  have hEc_le : ∑ r ∈ univ \ E,
      ∑ j, mabPlay hm sched H ω ℓ (τ.val * m + r.val) j * ℓ (τ.val * m + r.val) j ≤
      (m : ℝ) * ∑ j, H (exploredLoss sched ω ℓ) τ.val j * blockAvgLoss m ℓ τ.val j := by
    have hrew : ∀ r ∈ univ \ E, ∀ j,
        mabPlay hm sched H ω ℓ (τ.val * m + r.val) j = H (exploredLoss sched ω ℓ) τ.val j :=
      fun r hr => mabPlay_apply_exploit hm sched H ω ℓ τ fun i hi =>
        (mem_sdiff.mp hr).2 (mem_image.mpr ⟨i, mem_univ i, hi⟩)
    have hH_nn : ∀ j, 0 ≤ H (exploredLoss sched ω ℓ) τ.val j :=
      hH.nonneg fun _ hσ i => exploredLoss_mem_Icc sched ω hℓ (lt_trans hσ τ.isLt) i
    calc ∑ r ∈ univ \ E,
          ∑ j, mabPlay hm sched H ω ℓ (τ.val * m + r.val) j * ℓ (τ.val * m + r.val) j
        = ∑ r ∈ univ \ E, ∑ j, H (exploredLoss sched ω ℓ) τ.val j * ℓ (τ.val * m + r.val) j :=
          sum_congr rfl fun r hr => sum_congr rfl fun j _ => by rw [hrew r hr j]
      _ ≤ ∑ r : Fin m, ∑ j, H (exploredLoss sched ω ℓ) τ.val j * ℓ (τ.val * m + r.val) j :=
          sum_le_sum_of_subset_of_nonneg sdiff_subset fun r _ _ =>
            sum_nonneg fun j _ => mul_nonneg (hH_nn j) (hℓ _ (blockIdx_lt τ.isLt r) j).1
      _ = (m : ℝ) * ∑ j, H (exploredLoss sched ω ℓ) τ.val j * blockAvgLoss m ℓ τ.val j := by
          rw [sum_comm, mul_sum]
          refine sum_congr rfl fun j _ => ?_
          rw [← mul_sum, blockAvgLoss_apply, mul_left_comm, mul_div_cancel₀ _ hm_ne]
  calc ∑ r : Fin m, ∑ j, mabPlay hm sched H ω ℓ (τ.val * m + r.val) j * ℓ (τ.val * m + r.val) j
      = (∑ r ∈ univ \ E,
          ∑ j, mabPlay hm sched H ω ℓ (τ.val * m + r.val) j * ℓ (τ.val * m + r.val) j) +
        (∑ r ∈ E,
          ∑ j, mabPlay hm sched H ω ℓ (τ.val * m + r.val) j * ℓ (τ.val * m + r.val) j) :=
        (sum_sdiff (subset_univ E)).symm
    _ ≤ (Fintype.card ι : ℝ) +
          (m : ℝ) * ∑ j, H (exploredLoss sched ω ℓ) τ.val j * blockAvgLoss m ℓ τ.val j := by
        linarith

private theorem mabPlay_expected_loss_le_mul [DecidableEq ι] [Nonempty ι] {m K : ℕ} {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] (hm : 0 < m) (sched : ExplorationSchedule ι m Ω)
    {H : (ℕ → ι → ℝ) → ℕ → ι → ℝ} (hH : IsOnlineAlgorithm H)
    {ℓ : ℕ → ι → ℝ} (hℓ : ∀ t < K * m, ∀ i, ℓ t i ∈ Set.Icc (0 : ℝ) 1) {R : ℝ}
    (hreg : ∀ c : ℕ → ι → ℝ, (∀ τ < K, ∀ i, c τ i ∈ Set.Icc (0 : ℝ) 1) →
      ∀ k : ι, ∑ τ ∈ range K, ∑ i, H c τ i * c τ i ≤ ∑ τ ∈ range K, c τ k + R) :
    (𝔼 ω : Fin K → Ω,
        ∑ t ∈ range (K * m), ∑ j, mabPlay hm sched H ω ℓ t j * ℓ t j) ≤
      minCumLoss ℓ (K * m) + (Fintype.card ι : ℝ) * K + (m : ℝ) * R := by
  have hpt : ∀ ω : Fin K → Ω,
      ∑ t ∈ range (K * m), ∑ j, mabPlay hm sched H ω ℓ t j * ℓ t j ≤
        (Fintype.card ι : ℝ) * K +
          (m : ℝ) * ∑ τ ∈ range K,
            ∑ j, H (exploredLoss sched ω ℓ) τ j * blockAvgLoss m ℓ τ j := fun ω => by
    rw [Finset.sum_range_mul_blocks _ K m, ← Fin.sum_univ_eq_sum_range]
    refine (sum_le_sum fun τ _ => mabPlay_block_loss_le hm sched hH ω hℓ τ).trans_eq ?_
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun τ =>
      ∑ j, H (exploredLoss sched ω ℓ) τ j * blockAvgLoss m ℓ τ j) K, mul_comm (K : ℝ)]
  have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hexp := expect_sum_online_mul_blockAvgLoss_le sched hH hℓ hreg
  calc (𝔼 ω : Fin K → Ω,
          ∑ t ∈ range (K * m), ∑ j, mabPlay hm sched H ω ℓ t j * ℓ t j)
      ≤ 𝔼 ω : Fin K → Ω, ((Fintype.card ι : ℝ) * K +
          (m : ℝ) * ∑ τ ∈ range K,
            ∑ j, H (exploredLoss sched ω ℓ) τ j * blockAvgLoss m ℓ τ j) :=
        expect_le_expect fun ω _ => hpt ω
    _ = (Fintype.card ι : ℝ) * K + (m : ℝ) * 𝔼 ω : Fin K → Ω,
          ∑ τ ∈ range K, ∑ j, H (exploredLoss sched ω ℓ) τ j * blockAvgLoss m ℓ τ j := by
        rw [expect_add_distrib, Fintype.expect_const, ← mul_expect]
    _ ≤ (Fintype.card ι : ℝ) * K + (m : ℝ) * (minCumLoss (blockAvgLoss m ℓ) K + R) := by
        gcongr
    _ = minCumLoss ℓ (K * m) + (Fintype.card ι : ℝ) * K + (m : ℝ) * R := by
        rw [mul_add, mul_minCumLoss_blockAvgLoss hm ℓ K]
        ring

/-- **Generic block-reduction regret bound** [BlumMansour2007AGT, §4.6, p. 95]:
for any block length `m > 0`, block count `K` with `K * m ≤ T`, collision-free schedule
`sched : ExplorationSchedule ι m Ω`, and causal full-information algorithm `H` achieving external
regret at most `R` over `K` rounds on `[0, 1]` losses, `mabPlay` has expected total loss at most
`minCumLoss ℓ T + N * K + (T - K * m) + m * R` (removing the divisibility hypothesis `K ∣ T`). -/
theorem mabPlay_expected_loss_le [DecidableEq ι] [Nonempty ι] {m K T : ℕ} {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] (hm : 0 < m) (hKm : K * m ≤ T)
    (sched : ExplorationSchedule ι m Ω)
    {H : (ℕ → ι → ℝ) → ℕ → ι → ℝ} (hH : IsOnlineAlgorithm H)
    {ℓ : ℕ → ι → ℝ} (hℓ : ∀ t < T, ∀ i, ℓ t i ∈ Set.Icc (0 : ℝ) 1) {R : ℝ}
    (hreg : ∀ c : ℕ → ι → ℝ, (∀ τ < K, ∀ i, c τ i ∈ Set.Icc (0 : ℝ) 1) →
      ∀ k : ι, ∑ τ ∈ range K, ∑ i, H c τ i * c τ i ≤ ∑ τ ∈ range K, c τ k + R) :
    (𝔼 ω : Fin K → Ω,
        ∑ t ∈ range T, ∑ j, mabPlay hm sched H ω ℓ t j * ℓ t j) ≤
      minCumLoss ℓ T + (Fintype.card ι : ℝ) * K + ((T - K * m : ℕ) : ℝ) + (m : ℝ) * R := by
  have hhead_ℓ : ∀ t < K * m, ∀ i, ℓ t i ∈ Set.Icc (0 : ℝ) 1 := fun t ht i =>
    hℓ t (lt_of_lt_of_le ht hKm) i
  have htail : ∀ ω : Fin K → Ω,
      ∑ r ∈ range (T - K * m),
        ∑ j, mabPlay hm sched H ω ℓ (K * m + r) j * ℓ (K * m + r) j ≤
        ((T - K * m : ℕ) : ℝ) := fun ω => by
    calc
      ∑ r ∈ range (T - K * m), ∑ j, mabPlay hm sched H ω ℓ (K * m + r) j * ℓ (K * m + r) j
        ≤ ∑ _r ∈ range (T - K * m), (1 : ℝ) := sum_le_sum fun r hr =>
            mabPlay_round_loss_le_one hm sched hH ω fun s hs => hℓ s <|
              calc s ≤ K * m + r := hs
                _ < K * m + (T - K * m) := Nat.add_lt_add_left (mem_range.mp hr) _
                _ = T := Nat.add_sub_of_le hKm
      _ = ((T - K * m : ℕ) : ℝ) := by simp
  have hmin_mono : minCumLoss ℓ (K * m) ≤ minCumLoss ℓ T := by
    obtain ⟨k₀, hk₀⟩ := exists_sum_eq_minCumLoss ℓ T
    exact hk₀ ▸ (minCumLoss_le ℓ (K * m) k₀).trans
      (sum_le_sum_of_subset_of_nonneg (range_mono hKm) fun t ht _ => (hℓ t (mem_range.mp ht) k₀).1)
  have hmain := mabPlay_expected_loss_le_mul hm sched hH hhead_ℓ hreg
  have hsplit : ∀ ω : Fin K → Ω,
      ∑ t ∈ range T, ∑ j, mabPlay hm sched H ω ℓ t j * ℓ t j =
        (∑ t ∈ range (K * m), ∑ j, mabPlay hm sched H ω ℓ t j * ℓ t j) +
        (∑ r ∈ range (T - K * m),
          ∑ j, mabPlay hm sched H ω ℓ (K * m + r) j * ℓ (K * m + r) j) := fun ω => by
    conv_lhs => rw [← Nat.add_sub_of_le hKm]
    exact sum_range_add _ _ _
  calc
    (𝔼 ω : Fin K → Ω, ∑ t ∈ range T, ∑ j, mabPlay hm sched H ω ℓ t j * ℓ t j)
      = (𝔼 ω : Fin K → Ω,
          ∑ t ∈ range (K * m), ∑ j, mabPlay hm sched H ω ℓ t j * ℓ t j) +
        (𝔼 ω : Fin K → Ω, ∑ r ∈ range (T - K * m),
          ∑ j, mabPlay hm sched H ω ℓ (K * m + r) j * ℓ (K * m + r) j) := by
        rw [expect_congr rfl fun ω _ => hsplit ω, expect_add_distrib]
    _ ≤ (minCumLoss ℓ (K * m) + (Fintype.card ι : ℝ) * K + (m : ℝ) * R) +
        ((T - K * m : ℕ) : ℝ) := by
        refine add_le_add hmain ?_
        calc (𝔼 ω : Fin K → Ω, ∑ r ∈ range (T - K * m),
                ∑ j, mabPlay hm sched H ω ℓ (K * m + r) j * ℓ (K * m + r) j)
            ≤ 𝔼 _ω : Fin K → Ω, ((T - K * m : ℕ) : ℝ) :=
              expect_le_expect fun ω _ => htail ω
          _ = ((T - K * m : ℕ) : ℝ) := Fintype.expect_const _
    _ ≤ minCumLoss ℓ T + (Fintype.card ι : ℝ) * K + ((T - K * m : ℕ) : ℝ) + (m : ℝ) * R := by
        linarith

/-! ### Block-count choice and Theorem 4.17 -/

private theorem rpow_two_thirds_cube {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((2 : ℝ) / 3)) ^ 3 = x ^ 2 := by
  rw [← rpow_natCast, ← rpow_mul hx]
  norm_num

private theorem rpow_one_third_cube {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
  rw [← rpow_natCast, ← rpow_mul hx]
  norm_num

/-- Block count `K = ⌊(T / N)^{2/3}⌋` of [BlumMansour2007AGT, §4.6, p. 96]. -/
noncomputable def mabBlockCount (N T : ℕ) : ℕ :=
  ⌊((T : ℝ) / N) ^ ((2 : ℝ) / 3)⌋₊

/-- Unfolding equation for `mabBlockCount`. -/
theorem mabBlockCount_def (N T : ℕ) :
    mabBlockCount N T = ⌊((T : ℝ) / N) ^ ((2 : ℝ) / 3)⌋₊ := by
  rw [mabBlockCount]

/-- Block length `m = T / mabBlockCount N T` paired with `mabBlockCount N T`. -/
noncomputable def mabBlockLen (N T : ℕ) : ℕ :=
  T / mabBlockCount N T

/-- Unfolding equation for `mabBlockLen`. -/
theorem mabBlockLen_def (N T : ℕ) :
    mabBlockLen N T = T / mabBlockCount N T := by
  rw [mabBlockLen]

theorem mabBlockCount_pos {N T : ℕ} (hN : 0 < N) (hT : N ≤ T) : 0 < mabBlockCount N T :=
  Nat.floor_pos.mpr <| one_le_rpow
    ((one_le_div (Nat.cast_pos.mpr hN)).mpr (Nat.cast_le.mpr hT)) (by norm_num)

theorem mabBlockCount_mul_mabBlockLen_le (N T : ℕ) :
    mabBlockCount N T * mabBlockLen N T ≤ T :=
  Nat.mul_div_le T (mabBlockCount N T)

theorem le_mabBlockLen {N T : ℕ} (hN : 0 < N) (hT : N ≤ T) : N ≤ mabBlockLen N T := by
  rw [mabBlockLen_def, Nat.le_div_iff_mul_le (mabBlockCount_pos hN hT)]
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hTr : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  set x : ℝ := ((T : ℝ) / N) ^ ((2 : ℝ) / 3)
  have hK_le : (mabBlockCount N T : ℝ) ≤ x := Nat.floor_le (by positivity)
  have hNx_le : (N : ℝ) * x ≤ T := by
    have hfield : (N : ℝ) ^ 3 * ((T : ℝ) / N) ^ 2 = (T : ℝ) ^ 2 * N := by field_simp
    rw [← pow_le_pow_iff_left₀ (by positivity) hTr (Nat.succ_ne_zero 2), mul_pow,
      rpow_two_thirds_cube (by positivity), hfield]
    nlinarith [sq_nonneg (T : ℝ), (by exact_mod_cast hT : (N : ℝ) ≤ T)]
  exact_mod_cast (mul_le_mul_of_nonneg_left hK_le hNr.le).trans hNx_le

theorem mabBlockLen_pos {N T : ℕ} (hN : 0 < N) (hT : N ≤ T) : 0 < mabBlockLen N T :=
  lt_of_lt_of_le hN (le_mabBlockLen hN hT)

private theorem mabPlay_rpow_identities {N T : ℝ} (hNpos : 0 < N) (hTpos : 0 < T) :
    let x : ℝ := (T / N) ^ ((2 : ℝ) / 3)
    let B : ℝ := T ^ ((2 : ℝ) / 3) * N ^ ((1 : ℝ) / 3)
    N * x = B ∧ T / √x = B := by
  intro x B
  have hB_nn : 0 ≤ B := by positivity
  have hx_pos : 0 < x := rpow_pos_of_pos (div_pos hTpos hNpos) _
  have hB_cube : B ^ 3 = T ^ 2 * N := by
    dsimp only [B]
    rw [mul_pow, rpow_two_thirds_cube hTpos.le, rpow_one_third_cube hNpos.le]
  refine ⟨?_, ?_⟩
  · refine (pow_left_inj₀ (by positivity) hB_nn (by decide : 3 ≠ 0)).mp ?_
    rw [mul_pow, rpow_two_thirds_cube (div_nonneg hTpos.le hNpos.le), hB_cube]
    field_simp
  · have hx6 : (√x) ^ 6 = x ^ 3 := (pow_mul (√x) 2 3).trans (by rw [sq_sqrt hx_pos.le])
    refine (pow_left_inj₀ (by positivity) hB_nn (by decide : 6 ≠ 0)).mp ?_
    rw [div_pow, hx6, rpow_two_thirds_cube (div_nonneg hTpos.le hNpos.le), pow_mul B 3 2, hB_cube]
    field_simp

private theorem mabPlay_two_thirds_exploit_le {N T : ℕ} (hN : 2 ≤ N) (hT : N ≤ T) {C : ℝ}
    (hC : 0 ≤ C) :
    let K := mabBlockCount N T
    let m := mabBlockLen N T
    let B : ℝ := (T : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3)
    (m : ℝ) * (C * √((K : ℝ) * log N)) ≤ C * √2 * √(log N) * B := by
  intro K m B
  have hN_pos : 0 < N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hK_pos : 0 < K := mabBlockCount_pos hN_pos hT
  have hKr_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
  have hKm : K * m ≤ T := mabBlockCount_mul_mabBlockLen_le N T
  set x : ℝ := ((T : ℝ) / N) ^ ((2 : ℝ) / 3)
  have hx_pos : 0 < x := rpow_pos_of_pos (div_pos hTpos hNpos) _
  have hx_half_le_K : x / 2 ≤ (K : ℝ) := by
    have h1 : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK_pos
    have hlt : x < (K : ℝ) + 1 := Nat.lt_floor_add_one x
    rcases lt_or_ge x 2 with hx2 | hx2 <;> linarith
  have hm_le : (m : ℝ) ≤ (T : ℝ) / K :=
    (le_div_iff₀ hKr_pos).mpr (by exact_mod_cast mul_comm K m ▸ hKm)
  have hsqrtK : 0 < √(K : ℝ) := sqrt_pos.mpr hKr_pos
  have hinv : 1 / √(K : ℝ) ≤ √2 / √x := by
    rw [div_le_div_iff₀ hsqrtK (sqrt_pos.mpr hx_pos), one_mul]
    calc √x = √(2 * (x / 2)) := congrArg Real.sqrt (by ring)
      _ = √2 * √(x / 2) := sqrt_mul (by norm_num) _
      _ ≤ √2 * √(K : ℝ) := mul_le_mul_of_nonneg_left (sqrt_le_sqrt hx_half_le_K) (sqrt_nonneg _)
  have hT_div_eq := (mabPlay_rpow_identities hNpos hTpos).2
  have hcore : (m : ℝ) * √((K : ℝ) * log N) ≤ √2 * √(log N) * B := by
    calc (m : ℝ) * √((K : ℝ) * log N)
        ≤ ((T : ℝ) / K) * (√(K : ℝ) * √(log N)) := by
          rw [← sqrt_mul hKr_pos.le]
          gcongr
      _ = (T : ℝ) * √(log N) * (1 / √(K : ℝ)) := by
          field_simp [hsqrtK.ne']
          rw [sq_sqrt hKr_pos.le]
      _ ≤ (T : ℝ) * √(log N) * (√2 / √x) := by gcongr
      _ = √2 * √(log N) * B := by
          dsimp only [x, B]
          rw [← hT_div_eq]
          ring
  calc (m : ℝ) * (C * √((K : ℝ) * log N))
      = C * ((m : ℝ) * √((K : ℝ) * log N)) := by ring
    _ ≤ C * (√2 * √(log N) * B) := mul_le_mul_of_nonneg_left hcore hC
    _ = C * √2 * √(log N) * B := by ring

private theorem mabPlay_two_thirds_arith_le {N T : ℕ} (hN : 2 ≤ N) (hT : N ≤ T) {C : ℝ}
    (hC : 0 ≤ C) :
    let K := mabBlockCount N T
    let m := mabBlockLen N T
    (N : ℝ) * K + ((T - K * m : ℕ) : ℝ) + (m : ℝ) * (C * √((K : ℝ) * log N)) ≤
      (3 + 2 * C) * (T : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3) * log N := by
  intro K m
  have hN_pos : 0 < N := by omega
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hL : 0 < log (N : ℝ) := log_pos (by linarith)
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hK_pos : 0 < K := mabBlockCount_pos hN_pos hT
  set x : ℝ := ((T : ℝ) / N) ^ ((2 : ℝ) / 3)
  set B : ℝ := (T : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3)
  have hB_nn : 0 ≤ B := by positivity
  have hx_pos : 0 < x := rpow_pos_of_pos (div_pos hTpos hNpos) _
  have hK_le_x : (K : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hNx_eq_B := (mabPlay_rpow_identities hNpos hTpos).1
  have hterm1 : (N : ℝ) * K ≤ B :=
    (mul_le_mul_of_nonneg_left hK_le_x hNpos.le).trans_eq hNx_eq_B
  have hterm2 : ((T - K * m : ℕ) : ℝ) ≤ (1 / 2) * B := by
    have hrem_nat : T - K * m < K := (Nat.mod_def T K).symm ▸ Nat.mod_lt T hK_pos
    calc ((T - K * m : ℕ) : ℝ) ≤ x := (Nat.cast_le.mpr hrem_nat.le).trans hK_le_x
      _ = (1 / N) * B := by
          dsimp only [x, B]
          rw [← hNx_eq_B]
          field_simp
      _ ≤ (1 / 2) * B :=
          mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) hNr) hB_nn
  have hterm3 := mabPlay_two_thirds_exploit_le hN hT hC
  have hL_gt : (1 / 2 : ℝ) ≤ log (N : ℝ) := by
    linarith [log_two_gt_d9, log_le_log zero_lt_two hNr]
  have hcoef2 : √2 * √(log (N : ℝ)) ≤ 2 * log (N : ℝ) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, sq_sqrt (by norm_num), sq_sqrt hL.le]
    nlinarith
  have hfactor : 3 / 2 + C * √2 * √(log (N : ℝ)) ≤ (3 + 2 * C) * log (N : ℝ) := by
    calc 3 / 2 + C * √2 * √(log (N : ℝ))
        ≤ 3 * log (N : ℝ) + C * (2 * log (N : ℝ)) := by
          linarith [mul_le_mul_of_nonneg_left hcoef2 hC]
      _ = (3 + 2 * C) * log (N : ℝ) := by ring
  have hmul := mul_le_mul_of_nonneg_right hfactor hB_nn
  dsimp only [B] at hterm1 hterm2 hterm3 hmul
  rw [mul_right_comm, ← mul_assoc] at hmul
  linarith

private theorem mabPlay_expected_loss_le_of_card_eq_one [DecidableEq ι] [Nonempty ι]
    {T : ℕ} (hN1 : Fintype.card ι = 1) (hT : Fintype.card ι ≤ T)
    {H : ℕ → (ℕ → ι → ℝ) → ℕ → ι → ℝ} (hH : ∀ K, IsOnlineAlgorithm (H K))
    {C : ℝ} {ℓ : ℕ → ι → ℝ} (hℓ : ∀ t < T, ∀ i, ℓ t i ∈ Set.Icc (0 : ℝ) 1) :
    let N := Fintype.card ι
    let K := mabBlockCount N T
    let m := mabBlockLen N T
    let sched := uniformInjExplorationSchedule (ι := ι)
      (mabBlockLen_pos Fintype.card_pos hT) (le_mabBlockLen Fintype.card_pos hT)
    (𝔼 ω : Fin K → (ι ↪ Fin m),
        ∑ t ∈ range T, ∑ j, mabPlay (mabBlockLen_pos Fintype.card_pos hT) sched (H K)
          ω ℓ t j * ℓ t j) ≤
      minCumLoss ℓ T +
        (3 + 2 * C) * (T : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3) * log N := by
  intro N K m sched
  have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hN1.le
  have : Nonempty (ι ↪ Fin m) :=
    ⟨(Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb (le_mabBlockLen Fintype.card_pos hT))⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  dsimp only [N]
  simp only [hN1, Nat.cast_one, log_one, mul_zero, add_zero]
  have hpt : ∀ ω : Fin K → (ι ↪ Fin m),
      ∑ t ∈ range T, ∑ j,
          mabPlay (mabBlockLen_pos Fintype.card_pos hT) sched (H K) ω ℓ t j * ℓ t j =
        ∑ t ∈ range T, ℓ t i₀ := fun ω =>
    sum_congr rfl fun t ht => by
      have hs := sum_mabPlay_eq_one (mabBlockLen_pos Fintype.card_pos hT) sched (hH K) ω
        fun s hs i => hℓ s (lt_trans hs (mem_range.mp ht)) i
      rw [Fintype.sum_subsingleton _ i₀] at hs ⊢
      rw [hs, one_mul]
  have hmin_eq : minCumLoss ℓ T = ∑ t ∈ range T, ℓ t i₀ :=
    le_antisymm (minCumLoss_le ℓ T i₀)
      (le_minCumLoss_iff.mpr fun j => by rw [Subsingleton.elim j i₀])
  rw [hmin_eq]
  calc (𝔼 ω : Fin K → (ι ↪ Fin m),
          ∑ t ∈ range T, ∑ j,
            mabPlay (mabBlockLen_pos Fintype.card_pos hT) sched (H K) ω ℓ t j * ℓ t j)
      = 𝔼 _ω : Fin K → (ι ↪ Fin m), ∑ t ∈ range T, ℓ t i₀ := expect_congr rfl fun ω _ => hpt ω
    _ ≤ ∑ t ∈ range T, ℓ t i₀ := (Fintype.expect_const _).le

/-- **Partial-information block-exploration reduction** [BlumMansour2007AGT, Theorem 4.17,
pp. 94–96]: for `N = Fintype.card ι ≥ 1` actions, any horizon `T ≥ N`, and any family `H K` of
causal full-information algorithms achieving external regret at most `C * √(K * ln N)` over `K`
rounds on `[0, 1]` losses (`C ≥ 0`), running `mabPlay` over `K = mabBlockCount N T =
⌊(T / N)^{2/3}⌋` blocks of length `m = mabBlockLen N T = ⌊T / K⌋` under the uniform collision-free
schedule `uniformInjExplorationSchedule` achieves expected cumulative loss at most
`minCumLoss ℓ T + (3 + 2 * C) * T^{2/3} * N^{1/3} * ln N` on every `[0, 1]`-valued loss sequence.

For `N ≥ 2` the proof first establishes the sharper `(3 / 2 + C * √2 * √(ln N)) * T^{2/3} * N^{1/3}`
bound and uses `ln N ≥ ln 2 > 1 / 2` to absorb the constant into `ln N`; for `N = 1` both sides
equal `minCumLoss ℓ T` since a single-action distribution incurs zero regret. -/
theorem mabPlay_expected_loss_le_two_thirds [DecidableEq ι] [Nonempty ι] {T : ℕ}
    (hT : Fintype.card ι ≤ T)
    {H : ℕ → (ℕ → ι → ℝ) → ℕ → ι → ℝ} (hH : ∀ K, IsOnlineAlgorithm (H K))
    {C : ℝ} (hC : 0 ≤ C)
    (hreg : ∀ K (c : ℕ → ι → ℝ), (∀ τ < K, ∀ i, c τ i ∈ Set.Icc (0 : ℝ) 1) →
      ∀ k : ι, ∑ τ ∈ range K, ∑ i, H K c τ i * c τ i ≤
        ∑ τ ∈ range K, c τ k + C * √((K : ℝ) * log (Fintype.card ι)))
    {ℓ : ℕ → ι → ℝ} (hℓ : ∀ t < T, ∀ i, ℓ t i ∈ Set.Icc (0 : ℝ) 1) :
    let N := Fintype.card ι
    let K := mabBlockCount N T
    let m := mabBlockLen N T
    let sched := uniformInjExplorationSchedule (ι := ι)
      (mabBlockLen_pos Fintype.card_pos hT) (le_mabBlockLen Fintype.card_pos hT)
    (𝔼 ω : Fin K → (ι ↪ Fin m),
        ∑ t ∈ range T, ∑ j, mabPlay (mabBlockLen_pos Fintype.card_pos hT) sched (H K)
          ω ℓ t j * ℓ t j) ≤
      minCumLoss ℓ T +
        (3 + 2 * C) * (T : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3) * log N := by
  intro N K m sched
  have hN_pos : 0 < N := Fintype.card_pos
  have hm_pos : 0 < m := mabBlockLen_pos hN_pos hT
  have hcard_m : N ≤ m := le_mabBlockLen hN_pos hT
  have : Nonempty (ι ↪ Fin m) :=
    ⟨(Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb hcard_m)⟩
  by_cases hn : 2 ≤ N
  · have hKm : K * m ≤ T := mabBlockCount_mul_mabBlockLen_le N T
    have hbase := mabPlay_expected_loss_le hm_pos hKm sched (hH K) hℓ (hreg K)
    have harith := mabPlay_two_thirds_arith_le hn hT hC
    linarith
  · have hN1 : Fintype.card ι = 1 := le_antisymm (by omega) hN_pos
    exact mabPlay_expected_loss_le_of_card_eq_one hN1 hT hH hℓ

/-- **Explicit Polynomial Weights instantiation of Theorem 4.17** [BlumMansour2007AGT, Theorem 4.17,
pp. 94–96]: instantiating `mabPlay_expected_loss_le_two_thirds` with capped Polynomial Weights
`prob (mwFactor (min √(ln N / K) (1 / 2)))` (`C = 2` via `mw_regret_le_sqrt_of_mem_Icc` and
`isOnlineAlgorithm_prob`) achieves expected cumulative loss at most
`minCumLoss ℓ T + 7 * T^{2/3} * N^{1/3} * ln N` for every `T ≥ N` and every `[0, 1]` loss
sequence. -/
theorem mabMW_expected_loss_le [DecidableEq ι] [Nonempty ι] {T : ℕ}
    (hT : Fintype.card ι ≤ T)
    {ℓ : ℕ → ι → ℝ} (hℓ : ∀ t < T, ∀ i, ℓ t i ∈ Set.Icc (0 : ℝ) 1) :
    let N := Fintype.card ι
    let K := mabBlockCount N T
    let m := mabBlockLen N T
    let sched := uniformInjExplorationSchedule (ι := ι)
      (mabBlockLen_pos Fintype.card_pos hT) (le_mabBlockLen Fintype.card_pos hT)
    let H := prob (mwFactor (min √(log N / K) (1 / 2)))
    (𝔼 ω : Fin K → (ι ↪ Fin m),
        ∑ t ∈ range T, ∑ j, mabPlay (mabBlockLen_pos Fintype.card_pos hT) sched H
          ω ℓ t j * ℓ t j) ≤
      minCumLoss ℓ T +
        7 * (T : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3) * log N := by
  let Hfam : ℕ → (ℕ → ι → ℝ) → ℕ → ι → ℝ := fun K' =>
    prob (mwFactor (min √(log (Fintype.card ι) / K') (1 / 2)))
  have halg : ∀ K', IsOnlineAlgorithm (Hfam K') := fun K' =>
    isOnlineAlgorithm_prob fun x hx => by
      have hmul := mul_le_mul (min_le_right √(log (Fintype.card ι) / K') (1 / 2))
        hx.2 hx.1 (by positivity)
      rw [mwFactor_apply]
      linarith
  have h7 : (3 : ℝ) + 2 * 2 = 7 := by norm_num
  simpa only [Hfam, h7] using mabPlay_expected_loss_le_two_thirds hT halg zero_le_two
    (fun _ _ hc => mw_regret_le_sqrt_of_mem_Icc hc) hℓ

end Cslib.MachineLearning.OnlineLearning.Experts
