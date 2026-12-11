/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.BooleanAnalysis.KhintchineKahane
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.Extractor.RTBounds.Basic
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Tactic.NormNum

/-!
# Tests for Layer-1 RT lower-bound helpers

Concrete sanity and boundary witnesses exercising the shared probability helpers
(`Cslib.Probability.PMF.kl_change_of_measure_lower`,
`Cslib.BitString.sum_sq_le_two_mul_expect_abs_sum_mul_signVal_sq`) and all public lemmas in
`Cslib.Probability.RTBounds`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Probability.Extractor.RTBoundsBasic

open Cslib.BitString Cslib.Probability Cslib.Probability.PMF Cslib.Probability.RTBounds
open scoped BigOperators

/-- `choose_div_choose_le_exp` holds at the `t = 0` boundary even with `M = 0`, as well as for
positive `t`. -/
example :
    (Nat.choose 0 0 : ℝ) / (Nat.choose (0 - 0) 0 : ℝ) ≤
      Real.exp (16 * (0 : ℕ) * (0 : ℕ) / (0 : ℕ)) ∧
    (4 : ℝ) / 3 ≤ Real.exp 4 := by
  have h1 := choose_div_choose_le_exp (M := 4) (D := 1) (t := 1) (by norm_num) (by norm_num)
  norm_num at h1
  exact ⟨choose_div_choose_le_exp (M := 0) (D := 0) (t := 0) (by norm_num) (by norm_num), h1⟩

/-- Concrete `c = 1 / 3` change-of-measure lower bound via `kl_change_of_measure_lower`. -/
example :
    let q : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
    let p : unitInterval := ⟨1 / 6, by norm_num, by norm_num⟩
    Real.exp (-((∑ a : Bool, (PMF.coin q a).toReal *
      Real.log ((PMF.coin q a).toReal / (PMF.coin p a).toReal)) + Real.log 2) / (1 / 3)) ≤
      (1 / 6 : ℝ) := by
  intro q p
  have hsupp : (PMF.coin q).support ⊆ (PMF.coin p).support := fun b _ => by
    rw [PMF.mem_support_iff]
    cases b
    · simp [PMF.coin_apply, p]
      norm_num
    · simp [PMF.coin_apply, p]
  have hQE : (1 / 3 : ℝ) ≤ ∑ a ∈ ({true} : Finset Bool), (PMF.coin q a).toReal := by
    simp [PMF.coin_apply_toReal, q]
  simpa [PMF.coin_apply_toReal, p] using kl_change_of_measure_lower (PMF.coin q) (PMF.coin p) hsupp
    {true} (c := 1 / 3) (by norm_num) hQE

/-- Concrete evaluation of product-Bernoulli mean and variance, plus scalar
Khintchine–Kahane. -/
example :
    let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    (∑ x : Fin 2 → Bool, ((PMF.pi fun _ : Fin 2 => PMF.coin q) x).toReal *
      (∑ i : Fin 2, bitVal ℝ (x i)) = 1) ∧
    (∑ x : Fin 2 → Bool, ((PMF.pi fun _ : Fin 2 => PMF.coin q) x).toReal *
      (∑ i : Fin 2, (bitVal ℝ (x i) - 1 / 2)) ^ 2 = 1 / 2) ∧
    (5 : ℝ) ≤
      2 * (𝔼 x : Fin 2 → Bool, |∑ i : Fin 2, (![1, 2] : Fin 2 → ℝ) i * signVal (x i)|) ^ 2 := by
  intro q
  have hmean : ∑ x : Fin 2 → Bool, ((PMF.pi fun _ : Fin 2 => PMF.coin q) x).toReal *
      (∑ i : Fin 2, bitVal ℝ (x i)) = 1 := by
    simpa [q] using sum_pi_coin_bitVal_mean q (fun _ : Fin 2 => (1 : ℝ))
  have hvar : ∑ x : Fin 2 → Bool, ((PMF.pi fun _ : Fin 2 => PMF.coin q) x).toReal *
      (∑ i : Fin 2, (bitVal ℝ (x i) - 1 / 2)) ^ 2 = 1 / 2 := by
    simpa [q] using (sum_pi_coin_bitVal_var q (fun _ : Fin 2 => (1 : ℝ))).trans (by norm_num [q])
  have hkk : (5 : ℝ) ≤
      2 * (𝔼 x : Fin 2 → Bool, |∑ i : Fin 2, (![1, 2] : Fin 2 → ℝ) i * signVal (x i)|) ^ 2 := by
    refine le_trans ?_ (sum_sq_le_two_mul_expect_abs_sum_mul_signVal_sq (![1, 2] : Fin 2 → ℝ))
    norm_num [Fin.sum_univ_two]
  exact ⟨hmean, hvar, hkk⟩

/-- Non-trivial interior and `±1/2` boundary checks for `kl_pi_coin_uniform`, plus a concrete
`heavy_light_sqrt_lower` bound at `q = 1 / 4`. -/
example :
    let tilt (δ : ℝ) (hδ : |δ| ≤ 1 / 2) : Fin 2 → unitInterval := fun i =>
      ⟨if i ∈ ({0} : Finset (Fin 2)) then 1 / 2 - δ else 1 / 2, by
        have ⟨_, _⟩ := abs_le.mp hδ
        split_ifs <;> constructor <;> linarith⟩
    (∑ r : Fin 2 → Bool, ((PMF.pi fun i => PMF.coin (tilt (1 / 4) (by norm_num) i)) r).toReal *
        Real.log (((PMF.pi fun i => PMF.coin (tilt (1 / 4) (by norm_num) i)) r).toReal /
          ((PMF.uniformOfFintype (Fin 2 → Bool)) r).toReal) ≤ 1 / 4) ∧
    (∑ r : Fin 2 → Bool, ((PMF.pi fun i => PMF.coin (tilt (1 / 2) (by norm_num) i)) r).toReal *
        Real.log (((PMF.pi fun i => PMF.coin (tilt (1 / 2) (by norm_num) i)) r).toReal /
          ((PMF.uniformOfFintype (Fin 2 → Bool)) r).toReal) ≤ 1) ∧
    (∑ r : Fin 2 → Bool, ((PMF.pi fun i => PMF.coin (tilt (-1 / 2) (by norm_num) i)) r).toReal *
        Real.log (((PMF.pi fun i => PMF.coin (tilt (-1 / 2) (by norm_num) i)) r).toReal /
          ((PMF.uniformOfFintype (Fin 2 → Bool)) r).toReal) ≤ 1) ∧
    (let r : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩;
      (1 / 4 : ℝ) ≤
        ∑ z : Fin 2 → Bool, ((PMF.pi fun _ : Fin 2 => PMF.coin r) z).toReal *
          Real.sqrt (∑ i : Fin 2, (2 : ℝ) ^ 2 * bitVal ℝ (z i))) := by
  intro tilt
  have hkl14 : ∑ r : Fin 2 → Bool,
        ((PMF.pi fun i => PMF.coin (tilt (1 / 4) (by norm_num) i)) r).toReal *
        Real.log (((PMF.pi fun i => PMF.coin (tilt (1 / 4) (by norm_num) i)) r).toReal /
          ((PMF.uniformOfFintype (Fin 2 → Bool)) r).toReal) ≤ 1 / 4 :=
    le_trans (kl_pi_coin_uniform ({0} : Finset (Fin 2)) (δ := (1 / 4 : ℝ)) (by norm_num))
      (by norm_num [Finset.card_singleton])
  have hkl_pos : ∑ r : Fin 2 → Bool,
        ((PMF.pi fun i => PMF.coin (tilt (1 / 2) (by norm_num) i)) r).toReal *
        Real.log (((PMF.pi fun i => PMF.coin (tilt (1 / 2) (by norm_num) i)) r).toReal /
          ((PMF.uniformOfFintype (Fin 2 → Bool)) r).toReal) ≤ 1 :=
    le_trans (kl_pi_coin_uniform ({0} : Finset (Fin 2)) (δ := (1 / 2 : ℝ)) (by norm_num))
      (by norm_num [Finset.card_singleton])
  have hkl_neg : ∑ r : Fin 2 → Bool,
        ((PMF.pi fun i => PMF.coin (tilt (-1 / 2) (by norm_num) i)) r).toReal *
        Real.log (((PMF.pi fun i => PMF.coin (tilt (-1 / 2) (by norm_num) i)) r).toReal /
          ((PMF.uniformOfFintype (Fin 2 → Bool)) r).toReal) ≤ 1 :=
    le_trans (kl_pi_coin_uniform ({0} : Finset (Fin 2)) (δ := (-1 / 2 : ℝ)) (by norm_num))
      (by norm_num [Finset.card_singleton])
  let r : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  have hhl : (1 / 4 : ℝ) ≤ ∑ z : Fin 2 → Bool, ((PMF.pi fun _ : Fin 2 => PMF.coin r) z).toReal *
      Real.sqrt (∑ i : Fin 2, (2 : ℝ) ^ 2 * bitVal ℝ (z i)) := by
    have h := heavy_light_sqrt_lower r (fun _ : Fin 2 => 2)
    have hs : min (∑ _ : Fin 2, (r : ℝ) * ((2 : ℕ) : ℝ))
        (Real.sqrt (∑ _ : Fin 2, (r : ℝ) * ((2 : ℕ) : ℝ))) = 1 := by norm_num [r]
    rw [hs, mul_one] at h
    exact h
  exact ⟨hkl14, hkl_pos, hkl_neg, hhl⟩

end CslibFrontierTests.Probability.Extractor.RTBoundsBasic
