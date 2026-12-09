/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.BooleanAnalysis.MajorityFourier
import CslibFrontier.Foundations.BooleanAnalysis.MajorityIsStablest
import CslibFrontier.Foundations.Probability.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Concrete Non-Vacuity Tests for `MajorityIsStablest`

Instantiates the definitions and theorems of
`CslibFrontier.Foundations.BooleanAnalysis.MajorityIsStablest` at `ρ = 1/2` and `ρ = 1`, and
verifies non-vacuity of the low-stable-influence hypotheses on concrete Boolean families:

1. positivity of `majorityIsStablestDelta` and `majorityIsStablestTau` at `ρ = 1/2`, `ε = 1/4`,
   applied to the `[0, 1]` constant-half function on `Fin 2 → Bool`;
2. `parityOn univ` on `Fin N → Bool`: every coordinate has ordinary influence `1`, yet for `N`
   above an explicit threshold all `(1 - δ)`-stable influences are at most `τ`, witnessing all
   hypotheses of `majorityIsStablest_signVal` on a non-constant balanced Boolean function;
3. `majority (2 * m + 1)`: balanced odd majority functions for `m ≥ ⌈τ⁻²⌉` satisfy
   `Infᵢ^{(1-δ)}[Maj_{2m+1}] ≤ C(2m, m) / 4^m ≤ (2m + 1)^(-1/2) ≤ τ`, yielding
   `Stab_{1/2}[Maj_{2m+1}] ≤ 1/3 + 1/4`;
4. `ρ = 1` endpoint witnesses on `majority 3` and `parityOn univ`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.BooleanAnalysis.MajorityIsStablest

open Cslib Cslib.BitString Finset ProbabilityTheory Real
open scoped BigOperators

theorem arccos_one_half : arccos (1 / 2) = π / 3 := by
  rw [← cos_pi_div_three, arccos_cos (by positivity) (by linarith [pi_pos])]

theorem one_sub_two_div_pi_arccos_half : 1 - 2 / π * arccos (1 / 2) = 1 / 3 := by
  rw [arccos_one_half]
  field_simp
  ring

theorem gaussianQuadrant_half : gaussianQuadrant (1 / 2) (1 / 2) (1 / 2) = 1 / 3 := by
  rw [gaussianQuadrant_half_half (by norm_num [abs_of_pos]), arccos_one_half]
  field_simp
  ring

theorem delta_half_quarter_pos : 0 < majorityIsStablestDelta (1 / 2) (1 / 4) :=
  majorityIsStablestDelta_pos (by norm_num) (by norm_num)

theorem tau_half_quarter_pos : 0 < majorityIsStablestTau (1 / 2) (1 / 4) :=
  majorityIsStablestTau_pos (1 / 2) (by norm_num)

/-- Concrete `[0, 1]` constant-half witness on `Fin 2 → Bool` at `ρ = 1/2`, `ε = 1/4`. -/
theorem const_half_stability_bound :
    noiseStability (1 / 2) (fun _ : Fin 2 → Bool => (1 / 2 : ℝ)) ≤ 1 / 3 + 1 / 4 := by
  have h := majorityIsStablest_of_delta_tau (ι := Fin 2) (ρ := 1 / 2) (ε := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num)
    (f := fun _ => (1 / 2 : ℝ)) (fun _ => ⟨by norm_num, by norm_num⟩) (fun i => by
      simp only [stableInfluence_eq_sum]
      have hcoeff : ∀ S : Finset (Fin 2), i ∈ S →
          fourierCoeff (fun _ : Fin 2 → Bool => (1 / 2 : ℝ)) S = 0 := by
        intro S hiS
        have hne : S ≠ ∅ := by rintro rfl; simp at hiS
        simp [fourierCoeff_const, hne]
      rw [sum_eq_zero]
      · exact tau_half_quarter_pos.le
      · intro S hS
        rw [hcoeff S (mem_filter.1 hS).2, zero_pow two_ne_zero, mul_zero])
  simpa only [Fintype.expect_const, gaussianQuadrant_half] using h

/-- For `0 < δ ≤ 1` and `0 < τ`, `parityOn univ` on `N = ⌈1 / (δ · τ)⌉ + 2` bits is balanced,
has ordinary influence `1` on every bit, yet has `(1 - δ)`-stable influence at most `τ`. -/
theorem parity_satisfies_mis_hypotheses {δ τ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hτ : 0 < τ) :
    let N := Nat.ceil (1 / (δ * τ)) + 2
    ((𝔼 x : Fin N → Bool, signVal (parityOn univ x)) = 0) ∧
      (∀ i : Fin N, influence i (fun x => signVal (parityOn univ x)) = 1) ∧
      (∀ i : Fin N, stableInfluence (1 - δ) i (fun x => signVal (parityOn univ x)) ≤ τ) := by
  intro N
  have hNpos : 0 < N := by omega
  have hχ : (fun x : Fin N → Bool => signVal (parityOn univ x)) =
      chi ℝ (univ : Finset (Fin N)) := by
    funext x
    rw [chi_eq_neg_one_pow_parityOn]
    cases parityOn univ x <;> norm_num [signVal]
  have hcoeff (S : Finset (Fin N)) :
      fourierCoeff (fun x : Fin N → Bool => signVal (parityOn univ x)) S =
        if S = univ then 1 else 0 := by
    rw [hχ, fourierCoeff_chi]
    by_cases hS : S = univ <;> simp [hS, eq_comm]
  refine ⟨?_, ?_, ?_⟩
  · have hne : (∅ : Finset (Fin N)) ≠ univ := by
      intro heq
      have h0 : (⟨0, hNpos⟩ : Fin N) ∈ (∅ : Finset (Fin N)) :=
        heq.symm ▸ Finset.mem_univ (⟨0, hNpos⟩ : Fin N)
      simp at h0
    rw [← fourierCoeff_empty, hcoeff]
    simp [hne]
  · intro i
    rw [influence_eq_sum_fourierCoeff_sq]
    simp only [hcoeff]
    rw [sum_eq_single univ (fun S _ hne => by simp [hne]) (by simp)]
    norm_num
  · intro i
    rw [stableInfluence_eq_sum]
    simp only [hcoeff]
    rw [sum_eq_single univ (fun S _ hne => by simp [hne]) (by simp)]
    simp only [↓reduceIte, one_pow, mul_one, Finset.card_univ, Fintype.card_fin]
    have h1 : 1 + ((N - 1 : ℕ) : ℝ) * δ ≤ (1 + δ) ^ (N - 1) := by
      simpa using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ δ) (N - 1)
    have hprod : (1 - δ) ^ (N - 1) * (1 + δ) ^ (N - 1) ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith [sq_nonneg δ])
    have hge : 1 / τ ≤ ((N - 1 : ℕ) : ℝ) * δ := by
      have hceil : 1 / (δ * τ) ≤ ((N - 1 : ℕ) : ℝ) := by
        have : Nat.ceil (1 / (δ * τ)) ≤ N - 1 := by omega
        exact (Nat.le_ceil _).trans (by exact_mod_cast this)
      calc 1 / τ = (1 / (δ * τ)) * δ := by field_simp
        _ ≤ ((N - 1 : ℕ) : ℝ) * δ := mul_le_mul_of_nonneg_right hceil hδ0.le
    have hmul : (1 - δ) ^ (N - 1) * (1 / τ) ≤ 1 := by
      calc (1 - δ) ^ (N - 1) * (1 / τ)
          ≤ (1 - δ) ^ (N - 1) * (((N - 1 : ℕ) : ℝ) * δ) :=
            mul_le_mul_of_nonneg_left hge (pow_nonneg (by linarith) _)
        _ ≤ (1 - δ) ^ (N - 1) * (1 + ((N - 1 : ℕ) : ℝ) * δ) :=
            mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith) _)
        _ ≤ (1 - δ) ^ (N - 1) * (1 + δ) ^ (N - 1) :=
            mul_le_mul_of_nonneg_left h1 (pow_nonneg (by linarith) _)
        _ ≤ 1 := hprod
    calc (1 - δ) ^ (N - 1) = ((1 - δ) ^ (N - 1) * (1 / τ)) * τ := by field_simp
      _ ≤ 1 * τ := mul_le_mul_of_nonneg_right hmul hτ.le
      _ = τ := one_mul τ

/-- Application of `majorityIsStablest_signVal` to the non-vacuous balanced parity family at
`ρ = 1/2`, `ε = 1/4`. -/
theorem parity_witness_majorityIsStablest :
    ∃ N : ℕ, 0 < N ∧
      (∀ i : Fin N, influence i (fun x => signVal (parityOn univ x)) = 1) ∧
      noiseStability (1 / 2) (fun x : Fin N → Bool => signVal (parityOn univ x)) ≤
        1 / 3 + 1 / 4 := by
  obtain ⟨δ, hδ0, hδ1, τ, hτ0, hmis⟩ :=
    majorityIsStablest_signVal (ρ := 1 / 2) (ε := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨Nat.ceil (1 / (δ * τ)) + 2, by omega, ?_⟩
  obtain ⟨hmean, hinf1, hst⟩ := parity_satisfies_mis_hypotheses hδ0 hδ1.le hτ0
  refine ⟨hinf1, ?_⟩
  have h := hmis (fun x => parityOn univ x) hmean hst
  rwa [one_sub_two_div_pi_arccos_half] at h

/-- Wallis-type bound on the central binomial probability: `(C(2m, m) / 4^m)² ≤ 1 / (2m + 1)`. -/
theorem sq_choose_two_mul_div_le (m : ℕ) :
    (((2 * m).choose m : ℝ) / 4 ^ m) ^ 2 ≤ 1 / (2 * m + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hbinom : (m + 1) * (2 * (m + 1)).choose (m + 1) =
        2 * (2 * m + 1) * (2 * m).choose m := by
      have h1 : (2 * (m + 1)).choose (m + 1) =
          (2 * m + 1).choose m + (2 * m + 1).choose (m + 1) := by
        rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Nat.choose_succ_succ]
      have h2 : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
        rw [← Nat.choose_symm (by omega : m ≤ 2 * m + 1), show 2 * m + 1 - m = m + 1 by omega]
      have h3 : (2 * m + 1) * (2 * m).choose m = (2 * m + 1).choose (m + 1) * (m + 1) :=
        Nat.add_one_mul_choose_eq (2 * m) m
      calc (m + 1) * (2 * (m + 1)).choose (m + 1)
          = (m + 1) * ((2 * m + 1).choose m + (2 * m + 1).choose m) := by rw [h1, h2]
        _ = 2 * ((2 * m + 1).choose (m + 1) * (m + 1)) := by rw [h2]; ring
        _ = 2 * (2 * m + 1) * (2 * m).choose m := by rw [← h3]; ring
    have hstep : (((2 * (m + 1)).choose (m + 1) : ℝ) / 4 ^ (m + 1)) =
        ((2 * (m : ℝ) + 1) / (2 * (m + 1))) * (((2 * m).choose m : ℝ) / 4 ^ m) := by
      have hbc : ((m + 1 : ℕ) : ℝ) * ((2 * (m + 1)).choose (m + 1) : ℝ) =
          2 * (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) := by
        exact_mod_cast hbinom
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have h4m : (4 : ℝ) ^ m ≠ 0 := by positivity
      rw [pow_succ]
      field_simp
      push_cast at hbc
      linarith
    rw [hstep, mul_pow]
    have h1 : 0 < (2 * (m : ℝ) + 1) := by positivity
    have h2 : 0 < (2 * ((m : ℝ) + 1)) ^ 2 := by positivity
    have h3 : (((2 * (m : ℝ) + 1) / (2 * (m + 1))) ^ 2 *
        (((2 * m).choose m : ℝ) / 4 ^ m) ^ 2) ≤
        ((2 * (m : ℝ) + 1) / (2 * (m + 1))) ^ 2 * (1 / (2 * m + 1)) :=
      mul_le_mul_of_nonneg_left ih (sq_nonneg _)
    refine h3.trans ?_
    have h4 : 0 ≤ (2 * (m : ℝ) + 1) := by positivity
    rw [div_pow, div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith

/-- Odd majority `majority (2 * m + 1)` with `m ≥ ⌈τ⁻²⌉` satisfies the low-stable-influence
hypothesis of `majorityIsStablest_signVal`, giving `Stab_{1/2}[Maj_{2m+1}] ≤ 1/3 + 1/4`. -/
theorem majority_witness_majorityIsStablest :
    ∃ m : ℕ, noiseStability (1 / 2)
      (fun x : Fin (2 * m + 1) → Bool => signVal (majority (2 * m + 1) x)) ≤ 1 / 3 + 1 / 4 := by
  obtain ⟨δ, hδ0, hδ1, τ, hτ0, hmis⟩ :=
    majorityIsStablest_signVal (ρ := 1 / 2) (ε := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  set m := Nat.ceil (1 / τ ^ 2)
  refine ⟨m, ?_⟩
  have hmean : (𝔼 x : Fin (2 * m + 1) → Bool, signVal (majority (2 * m + 1) x)) = 0 := by
    rw [← fourierCoeff_empty]
    exact fourierCoeff_signVal_majority_of_even m (by simp)
  have hst (i : Fin (2 * m + 1)) :
      stableInfluence (1 - δ) i (fun x => signVal (majority (2 * m + 1) x)) ≤ τ := by
    have hmono : stableInfluence (1 - δ) i (fun x => signVal (majority (2 * m + 1) x)) ≤
        influence i (fun x => signVal (majority (2 * m + 1) x)) := by
      rw [← stableInfluence_one]
      exact stableInfluence_mono (by linarith) (by linarith) i _
    have hinf : influence i (fun x => signVal (majority (2 * m + 1) x)) =
        ((2 * m).choose m : ℝ) / 4 ^ m := by
      rw [influence]
      have hsq : ∀ x : Fin (2 * m + 1) → Bool,
          derivative i (fun y => signVal (majority (2 * m + 1) y)) x ^ 2 =
            derivative i (fun y => signVal (majority (2 * m + 1) y)) x := fun x => by
        rw [derivative_signVal_majority]
        split_ifs <;> norm_num
      simp_rw [hsq]
      rw [← fourierCoeff_empty, fourierCoeff_derivative]
      simp [notMem_empty, insert_empty_eq, fourierCoeff_signVal_majority_singleton]
    have hceil : 1 / τ ^ 2 ≤ 2 * (m : ℝ) + 1 := by
      have := Nat.le_ceil (1 / τ ^ 2)
      linarith
    have hsq_le : (((2 * m).choose m : ℝ) / 4 ^ m) ^ 2 ≤ τ ^ 2 := by
      refine (sq_choose_two_mul_div_le m).trans ?_
      rw [div_le_iff₀ (by positivity)]
      have h := mul_le_mul_of_nonneg_right hceil (sq_nonneg τ)
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 hτ0.ne')] at h
      linarith
    have hle : ((2 * m).choose m : ℝ) / 4 ^ m ≤ τ := by
      refine (pow_le_pow_iff_left₀ (by positivity) hτ0.le two_ne_zero).1 hsq_le
    exact hmono.trans (hinf ▸ hle)
  have h := hmis (majority (2 * m + 1)) hmean hst
  rwa [one_sub_two_div_pi_arccos_half] at h

/-- Exact `ρ = 1` sanity check: `Stab_1[Maj_3] ≤ 1`. -/
theorem majority_three_stability_one :
    noiseStability 1 (fun x : Fin 3 → Bool => signVal (majority 3 x)) ≤ 1 := by
  rw [noiseStability_one]
  refine (Finset.expect_le_expect fun x _ => ?_).trans_eq (Fintype.expect_const 1)
  cases majority 3 x <;> norm_num [signVal]

/-- Endpoint witness instantiating `majorityIsStablest_signVal` at `ρ = 1`, `ε = 1/4` on the
non-vacuous balanced parity family. -/
theorem parity_witness_majorityIsStablest_one :
    ∃ N : ℕ, 0 < N ∧
      noiseStability 1 (fun x : Fin N → Bool => signVal (parityOn univ x)) ≤ 1 + 1 / 4 := by
  obtain ⟨δ, hδ0, hδ1, τ, hτ0, hmis⟩ :=
    majorityIsStablest_signVal (ρ := 1) (ε := 1 / 4) (by norm_num) le_rfl (by norm_num)
  refine ⟨Nat.ceil (1 / (δ * τ)) + 2, by omega, ?_⟩
  obtain ⟨hmean, _, hst⟩ := parity_satisfies_mis_hypotheses hδ0 hδ1.le hτ0
  have h := hmis (fun x => parityOn univ x) hmean hst
  simpa [arccos_one] using h

end CslibFrontierTests.Foundations.BooleanAnalysis.MajorityIsStablest
