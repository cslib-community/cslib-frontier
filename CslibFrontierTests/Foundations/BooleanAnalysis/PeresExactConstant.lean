/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.BooleanAnalysis.PeresExactConstant
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Tests for exact asymptotic constant `2 / π` in Peres's theorem for LTFs

Concrete quantitatively non-trivial witnesses exercising the public API of
`CslibFrontier.Foundations.BooleanAnalysis.PeresExactConstant`:

* `noiseSensitivity_inv_le_of_regular`: instantiated on the tie-free `(1 / 10^5)`-regular LTF
  `majority (2 * 5000000000 + 1)` at `m = 10^10`, `bmax = 10^6`, `lam = 1 / 10`, proving the
  concrete bound `NS_{10⁻¹⁰} ≤ (7 / 10) * √(10⁻¹⁰)` (strictly beating `PeresSharpGlobal`'s
  `(5 √7 / 16) * √δ` and the global dictator constant `(√2)⁻¹`).
* `noiseSensitivity_le_criticalIndex_dichotomy`: composed directly with
  `noiseSensitivity_inv_le_of_regular` at `δ = 10⁻⁸`, `η = 1 / 10`, `t = 4`, `s = 160000`,
  `K = 160001`, `R = 1 / 50`, proving both `max` branches are `< 1 / 25`
  (`NS_{10⁻⁸}[Maj_3] ≤ 1 / 25`).
* `IsPTF.noiseSensitivity_le_two_div_pi_mul_sqrt_add`: evaluated at `δ = 2 ^ (-120)` for every
  LTF `f`, proving `NS_δ[f] ≤ (7 / 10) * √δ` (strictly below `1 / √2` and `5 √7 / 16`).
* `IsPTF.eventually_noiseSensitivity_le_two_div_pi_add`: unpacked with the full uniform quantifier
  `∀ (n : ℕ) (f : BooleanFunction n), IsPTF 1 f → NS_δ[f] ≤ (7 / 10) * √δ`.
* `two_div_pi_le_sSup_isPTF_one_noiseSensitivity_div_sqrt` and
  `tendsto_sSup_isPTF_one_noiseSensitivity_div_sqrt`: two-sided sandwich at `δ = 1 / 4` and
  `δ = 1 / 2`, plus separation between the `δ = 1 / 2` dictator regime (`sSup > 7 / 10`) and the
  `δ → 0⁺` asymptotic limit `2 / π < 7 / 10`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.BooleanAnalysis.PeresExactConstant

open Cslib Cslib.BitString Finset
open scoped BigOperators

/-! ### Shared arithmetic helpers -/

private theorem majority_odd_tieFree_linear (k : ℕ) (x : BitString (2 * k + 1)) :
    0 < signVal (majority (2 * k + 1) x) *
      (∑ i : Fin (2 * k + 1), (1 : ℝ) * signVal (x i) - 0) := by
  have hsum : ∑ i : Fin (2 * k + 1), (1 : ℝ) * signVal (x i) - 0 =
      (2 * k + 1 : ℕ) - 2 * (weight x : ℝ) := by
    have hpt (i : Fin (2 * k + 1)) :
        (1 : ℝ) * signVal (x i) = 1 - 2 * (if x i = true then (1 : ℝ) else 0) := by
      cases x i <;> norm_num
    simp only [sub_zero, hpt, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, ← mul_sum, sum_boole]
    rfl
  rw [hsum]
  by_cases hm : k + 1 ≤ weight x
  · have hmaj : majority (2 * k + 1) x = true := majority_eq_true_iff.2 (by omega)
    have hw : (k + 1 : ℝ) ≤ weight x := by exact_mod_cast hm
    rw [hmaj, signVal_true]; push_cast; linarith
  · have hmaj : majority (2 * k + 1) x = false :=
      Bool.eq_false_iff.2 (mt majority_eq_true_iff.1 (by omega))
    have hw : (weight x : ℝ) ≤ k := by exact_mod_cast (show weight x ≤ k by omega)
    rw [hmaj, signVal_false]; push_cast; linarith

private theorem six_div_sqrt_pi_mul_sqrt_pi {v : ℝ} :
    6 * (1 / √(Real.pi * v)) / √Real.pi = 6 / (Real.pi * √v) := by
  rw [mul_one_div, div_div, Real.sqrt_mul Real.pi_pos.le, mul_right_comm,
    Real.mul_self_sqrt Real.pi_pos.le]

private theorem rpow_three_halves {v : ℝ} (hv : 0 < v) :
    v ^ (3 / 2 : ℝ) = v * √v := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hv, Real.rpow_one,
    ← Real.sqrt_eq_rpow]

private theorem centralBinom_div_four_pow_le_of_eq {m : ℕ} (hm : m = 10 ^ 8) :
    ((2 * (m / 2)).choose (m / 2) : ℝ) / 4 ^ (m / 2) ≤ 1 / 10000 := by
  have hm2 : 2 ≤ m := by omega
  rw [← binomWeight_mid_eq_centralBinom (by omega : 1 ≤ m)]
  refine (binomWeight_mid_lt_sqrt hm2).le.trans ?_
  rw [show (1 / 10000 : ℝ) = √((1 / 10000) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  refine Real.sqrt_le_sqrt ?_
  have hmR : (m : ℝ) = 10 ^ 8 := by exact_mod_cast hm
  rw [hmR, div_le_iff₀ (by positivity)]
  linarith [Real.pi_gt_three]

private theorem bernoulli_eta_one_tenth {s : ℕ} (hs_eq : s = 160000) :
    (4 : ℝ) ^ 2 ≤ (1 / 10 : ℝ) ^ 2 * (1 - (1 / 10 : ℝ) ^ 2) ^ (-(s + 1 : ℤ)) := by
  rw [show -(s + 1 : ℤ) = -((s + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
    ← inv_pow, show (1 - (1 / 10 : ℝ) ^ 2)⁻¹ = 1 + (1 / 99 : ℝ) by norm_num]
  have hbern : 1 + ((s + 1 : ℕ) : ℝ) * (1 / 99 : ℝ) ≤ (1 + 1 / 99 : ℝ) ^ (s + 1) :=
    one_add_mul_le_pow (by norm_num) (s + 1)
  have hsR : ((s + 1 : ℕ) : ℝ) = 160001 := by exact_mod_cast (show s + 1 = 160001 by omega)
  rw [hsR] at hbern
  linarith

/-! ### Quantitatively non-trivial regularity bound (Theorem 4.6) -/

/-- Helper bounding the Theorem 4.6 RHS at `m = 10^10`, `bmax = 10^6`, `lam = 1 / 10`,
`η = 1 / 10^5` by `(7 / 10) * √(m⁻¹)`. -/
private theorem regular_bound_le_seven_tenths {m bmax : ℕ} (hm : m = 10 ^ 10) (hb : bmax = 10 ^ 6)
    {g : BitString (2 * 5000000000 + 1) → Bool}
    (hg : ∀ x, 0 < signVal (g x) * (∑ i : Fin (2 * 5000000000 + 1), (1 : ℝ) * signVal (x i) - 0))
    (ha_pos : 0 < ∑ _i : Fin (2 * 5000000000 + 1), (1 : ℝ) ^ 2)
    (hreg : ∀ _i : Fin (2 * 5000000000 + 1),
      |(1 : ℝ)| ≤ (1 / 10 ^ 5 : ℝ) * √(∑ _j : Fin (2 * 5000000000 + 1), (1 : ℝ) ^ 2)) :
    noiseSensitivity (m : ℝ)⁻¹ g ≤ (7 / 10 : ℝ) * √((m : ℝ)⁻¹) := by
  have hmain := noiseSensitivity_inv_le_of_regular hg ha_pos (by norm_num) (by norm_num) hreg
    (m := m) (bmax := bmax) (by omega) (by omega) (by omega)
    (lam := 1 / 10) (by norm_num) (by norm_num)
  dsimp only at hmain
  set v0 : ℝ := (1 - 1 / 10) * (1 - 2 / Real.pi) * ((m : ℝ) - (bmax : ℝ))
  have hmR : (m : ℝ) = 10 ^ 10 := by exact_mod_cast hm
  have hbR : (bmax : ℝ) = 10 ^ 6 := by exact_mod_cast hb
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have h1sub : (1 / 3 : ℝ) < 1 - 2 / Real.pi := by
    have : 2 / Real.pi < 2 / 3.14 := div_lt_div_of_pos_left two_pos (by norm_num) hpi
    linarith
  have hv0_ge : (2 * 10 ^ 9 : ℝ) ≤ v0 := by dsimp only [v0]; rw [hmR, hbR]; nlinarith
  have hsqv0 : (40000 : ℝ) ≤ √v0 :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 40000)).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
  have ht1 : 1 / √(1 + Real.pi * v0 / (2 * (m : ℝ))) ≤ 82 / 100 := by
    have hmul : Real.pi * (1 - 2 / Real.pi) = Real.pi - 2 := by
      rw [mul_sub, mul_one, mul_div_cancel₀ _ Real.pi_pos.ne']
    have hpiv : (51 / 100 : ℝ) ≤ Real.pi * v0 / (2 * (m : ℝ)) := by
      have heq : Real.pi * v0 / (2 * (m : ℝ)) = (9 / 20 : ℝ) * (Real.pi - 2) * (1 - 1 / 10000) := by
        dsimp only [v0]; rw [hmR, hbR, show Real.pi * ((1 - 1 / 10) * (1 - 2 / Real.pi) *
          (10 ^ 10 - 10 ^ 6)) = (1 - 1 / 10) * (Real.pi * (1 - 2 / Real.pi)) *
          (10 ^ 10 - 10 ^ 6) by ring, hmul]
        ring
      rw [heq]; linarith
    have hsq : (100 / 82 : ℝ) ≤ √(1 + Real.pi * v0 / (2 * (m : ℝ))) :=
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 100 / 82)).symm.trans_le
        (Real.sqrt_le_sqrt (by linarith))
    rw [div_le_iff₀ (Real.sqrt_pos.2 (by positivity))]; linarith
  have ht2 : 6 * (1 / √(Real.pi * v0)) / √Real.pi ≤ 1 / 1000 := by
    rw [six_div_sqrt_pi_mul_sqrt_pi, div_le_iff₀ (by positivity)]; nlinarith
  have ht3 : Real.exp (-(((bmax : ℝ) - 1) ^ 2 / (2 * (m : ℝ)))) ≤ 2 / 100 := by
    rw [Real.exp_neg]
    refine (inv_anti₀ (by positivity) (Real.add_one_le_exp _)).trans ?_
    rw [inv_le_comm₀ (by positivity) (by norm_num), hmR, hbR]; norm_num
  have ht4 : (48 * (m : ℝ) + 2 * (1 / 10 ^ 5 : ℝ) ^ 2 * (bmax : ℝ) * (m : ℝ)) /
      ((1 / 10 : ℝ) ^ 2 * (1 - 2 / Real.pi) ^ 2 * ((m : ℝ) - (bmax : ℝ)) ^ 2) ≤ 1 / 1000 := by
    rw [div_le_iff₀ (by rw [hmR, hbR]; positivity), hmR, hbR]
    have hsq : (1 / 9 : ℝ) ≤ (1 - 2 / Real.pi) ^ 2 := by nlinarith
    nlinarith
  have ht5 :
      60 * (m : ℝ) * √(3 + (1 / 10 ^ 5 : ℝ) ^ 2 * (m : ℝ)) / v0 ^ (3 / 2 : ℝ) ≤ 15 / 1000 := by
    have hnum : √(3 + (1 / 10 ^ 5 : ℝ) ^ 2 * (m : ℝ)) = 2 := by
      rw [hmR, show (3 : ℝ) + (1 / 10 ^ 5 : ℝ) ^ 2 * 10 ^ 10 = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [rpow_three_halves (by linarith), hnum, div_le_iff₀ (by positivity), hmR]; nlinarith
  have hbw : binomWeight m ((m - 1) / 2 + 1) ≤ (81 / 100 : ℝ) * √((m : ℝ)⁻¹) := by
    refine (binomWeight_mid_lt_sqrt (by omega)).le.trans ?_
    rw [show (81 / 100 : ℝ) * √((m : ℝ)⁻¹) = √((81 / 100) ^ 2 * (m : ℝ)⁻¹) by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
    refine Real.sqrt_le_sqrt ?_
    rw [hmR, div_le_iff₀ (by positivity)]; nlinarith
  have hbw_nn : 0 ≤ binomWeight m ((m - 1) / 2 + 1) := by
    rw [binomWeight_mid_eq_centralBinom (by omega)]
    exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)
  calc noiseSensitivity (m : ℝ)⁻¹ g
      ≤ binomWeight m ((m - 1) / 2 + 1) * (86 / 100) :=
        hmain.trans (mul_le_mul_of_nonneg_left (by linarith) hbw_nn)
    _ ≤ ((81 / 100 : ℝ) * √((m : ℝ)⁻¹)) * (86 / 100) := mul_le_mul_of_nonneg_right hbw (by norm_num)
    _ ≤ (7 / 10 : ℝ) * √((m : ℝ)⁻¹) := by nlinarith [Real.sqrt_nonneg (m : ℝ)⁻¹]

/-- Quantitatively non-trivial instantiation of `noiseSensitivity_inv_le_of_regular`:
on the tie-free `(1 / 10^5)`-regular LTF `majority (2 * 5000000000 + 1)` at `m = 10^10`,
`bmax = 10^6`, `lam = 1 / 10`, Theorem 4.6 yields
`NS_{10⁻¹⁰} ≤ (7 / 10) * √(10⁻¹⁰)` (`= 7e-6 << 1 / 2`), strictly beating both
`PeresSharpGlobal`'s `(5 √7 / 16) * √δ` and the global dictator constant `(√2)⁻¹`. -/
example :
    noiseSensitivity ((10 ^ 10 : ℕ) : ℝ)⁻¹ (majority (2 * 5000000000 + 1)) ≤
      (7 / 10 : ℝ) * √(((10 ^ 10 : ℕ) : ℝ)⁻¹) := by
  let N : ℕ := 2 * 5000000000 + 1
  have ha_sq : ∑ _i : Fin N, (1 : ℝ) ^ 2 = (N : ℝ) := by simp
  have hreg : ∀ i : Fin N, |(1 : ℝ)| ≤ (1 / 10 ^ 5 : ℝ) * √(∑ _j : Fin N, (1 : ℝ) ^ 2) :=
    fun _ => by
      rw [ha_sq, abs_one]
      have hsq : (1 : ℝ) ^ 2 ≤ ((1 / 10 ^ 5 : ℝ) * √(N : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]; dsimp only [N]; norm_num
      exact (pow_le_pow_iff_left₀ zero_le_one (by positivity) two_ne_zero).1 hsq
  exact regular_bound_le_seven_tenths rfl rfl (majority_odd_tieFree_linear 5000000000)
    (by rw [ha_sq]; positivity) hreg

/-! ### Critical-index dichotomy composed with Theorem 4.6 (Lemma 4.7) -/

/-- Discharges the regular-tail hypothesis `hR` of `noiseSensitivity_le_criticalIndex_dichotomy`
at `m = 10^8`, `η = 1 / 10` directly from `noiseSensitivity_inv_le_of_regular` with `R = 1 / 50`. -/
private theorem regular_tail_le_one_div_fifty {m bmax k : ℕ} (hm : m = 10 ^ 8) (hb : bmax = 10 ^ 5)
    {g : BooleanFunction k} {a : Fin k → ℝ} {θ : ℝ}
    (hg : ∀ x, 0 < signVal (g x) * (∑ i, a i * signVal (x i) - θ))
    (ha_pos : 0 < ∑ i, a i ^ 2) (hreg : ∀ i, |a i| ≤ (1 / 10 : ℝ) * √(∑ j, a j ^ 2)) :
    noiseSensitivity (m : ℝ)⁻¹ g ≤ 1 / 50 := by
  have hmain := noiseSensitivity_inv_le_of_regular hg ha_pos (by norm_num) (by norm_num) hreg
    (m := m) (bmax := bmax) (by omega) (by omega) (by omega)
    (lam := 1 / 4) (by norm_num) (by norm_num)
  dsimp only at hmain
  set v0 : ℝ := (1 - 1 / 4) * (1 - 2 / Real.pi) * ((m : ℝ) - (bmax : ℝ))
  have hmR : (m : ℝ) = 10 ^ 8 := by exact_mod_cast hm
  have hbR : (bmax : ℝ) = 10 ^ 5 := by exact_mod_cast hb
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h1sub : (1 / 3 : ℝ) < 1 - 2 / Real.pi := by
    have : 2 / Real.pi < 2 / 3 := div_lt_div_of_pos_left two_pos (by norm_num) hpi
    linarith
  have hv0_ge : (2 * 10 ^ 7 : ℝ) ≤ v0 := by dsimp only [v0]; rw [hmR, hbR]; nlinarith
  have hsqv0 : (4000 : ℝ) ≤ √v0 :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4000)).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
  have ht1 : 1 / √(1 + Real.pi * v0 / (2 * (m : ℝ))) ≤ 1 :=
    div_le_one_of_le₀
      (Real.one_le_sqrt.2 (by linarith [show 0 ≤ Real.pi * v0 / (2 * (m : ℝ)) by positivity]))
      (Real.sqrt_nonneg _)
  have ht2 : 6 * (1 / √(Real.pi * v0)) / √Real.pi ≤ 1 := by
    rw [six_div_sqrt_pi_mul_sqrt_pi, div_le_one (by positivity)]; nlinarith
  have ht3 : Real.exp (-(((bmax : ℝ) - 1) ^ 2 / (2 * (m : ℝ)))) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have ht4 : (48 * (m : ℝ) + 2 * (1 / 10 : ℝ) ^ 2 * (bmax : ℝ) * (m : ℝ)) /
      ((1 / 4 : ℝ) ^ 2 * (1 - 2 / Real.pi) ^ 2 * ((m : ℝ) - (bmax : ℝ)) ^ 2) ≤ 1 := by
    rw [div_le_one (by rw [hmR, hbR]; positivity), hmR, hbR]
    have hsq : (1 / 9 : ℝ) ≤ (1 - 2 / Real.pi) ^ 2 := by nlinarith
    nlinarith
  have ht5 : 60 * (m : ℝ) * √(3 + (1 / 10 : ℝ) ^ 2 * (m : ℝ)) / v0 ^ (3 / 2 : ℝ) ≤ 150 := by
    have hnum : √(3 + (1 / 10 : ℝ) ^ 2 * (m : ℝ)) ≤ 2000 :=
      (Real.sqrt_le_sqrt
        (by rw [hmR]; norm_num : 3 + (1 / 10 : ℝ) ^ 2 * (m : ℝ) ≤ 2000 ^ 2)).trans_eq
        (Real.sqrt_sq (by norm_num))
    rw [rpow_three_halves (by linarith), div_le_iff₀ (by positivity), hmR]
    rw [hmR] at hnum
    nlinarith
  have hbw : binomWeight m ((m - 1) / 2 + 1) ≤ 1 / 10000 := by
    rw [binomWeight_mid_eq_centralBinom (by omega)]
    exact centralBinom_div_four_pow_le_of_eq hm
  have hbw_nn : 0 ≤ binomWeight m ((m - 1) / 2 + 1) := by
    rw [binomWeight_mid_eq_centralBinom (by omega)]
    exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)
  calc noiseSensitivity (m : ℝ)⁻¹ g
      ≤ binomWeight m ((m - 1) / 2 + 1) * 154 :=
        hmain.trans (mul_le_mul_of_nonneg_left (by linarith) hbw_nn)
    _ ≤ (1 / 10000 : ℝ) * 154 := mul_le_mul_of_nonneg_right hbw (by norm_num)
    _ ≤ 1 / 50 := by norm_num

/-- Non-trivial composition of Lemma 4.7 (`noiseSensitivity_le_criticalIndex_dichotomy`) and
Theorem 4.6 (`noiseSensitivity_inv_le_of_regular`): at `δ = 10⁻⁸`, `η = 1 / 10`, `t = 4`,
`s = 160000`, `K = 160001`, `R = 1 / 50`, both branches of `max` are strictly below `1 / 25`
(`≪ 1 / 2`), yielding `NS_{10⁻⁸}[Maj_3] ≤ 1 / 25`. -/
example : noiseSensitivity ((10 ^ 8 : ℕ) : ℝ)⁻¹ (majority 3) ≤ 1 / 25 := by
  have hfl : ⌊((((10 ^ 8 : ℕ) : ℝ)⁻¹)⁻¹)⌋₊ = 10 ^ 8 := by rw [inv_inv, Nat.floor_natCast]
  have h := noiseSensitivity_le_criticalIndex_dichotomy
    (f := majority 3) (isPTF_one_threshold 3 2)
    (δ := ((10 ^ 8 : ℕ) : ℝ)⁻¹) (η := 1 / 10) (t := 4)
    (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (s := 160000) (K := 160001) (bernoulli_eta_one_tenth rfl) (by norm_num) (R := 1 / 50)
    (fun _ _ _ _ hg ha hreg => regular_tail_le_one_div_fifty hfl rfl hg ha hreg)
  have hkδ : (160001 : ℕ) * ((10 ^ 8 : ℕ) : ℝ)⁻¹ ≤ 1 / 500 := by norm_num
  have hexp8 : 4 * Real.exp (-((4 : ℝ) ^ 2 / 2)) ≤ 1 / 64 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow : (2 : ℝ) ^ (8 : ℕ) ≤ Real.exp 8 := by
      rw [show (8 : ℝ) = (8 : ℕ) * (1 : ℝ) by norm_num, Real.exp_natCast_mul]
      exact pow_le_pow_left₀ zero_le_two h2 8
    rw [show -((4 : ℝ) ^ 2 / 2) = -(8 : ℝ) by norm_num, Real.exp_neg]
    have hinv : (Real.exp 8)⁻¹ ≤ ((2 : ℝ) ^ (8 : ℕ))⁻¹ := inv_anti₀ (by positivity) hpow
    have h256 : ((2 : ℝ) ^ (8 : ℕ))⁻¹ = 1 / 256 := by norm_num
    linarith
  have hcb := centralBinom_div_four_pow_le_of_eq hfl
  have hcb_nn :
      0 ≤ ((2 * (⌊((((10 ^ 8 : ℕ) : ℝ)⁻¹)⁻¹)⌋₊ / 2)).choose
        (⌊((((10 ^ 8 : ℕ) : ℝ)⁻¹)⁻¹)⌋₊ / 2) : ℝ) / 4 ^ (⌊((((10 ^ 8 : ℕ) : ℝ)⁻¹)⁻¹)⌋₊ / 2) :=
    div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)
  have hroot : √(2 / (Real.pi * ((160001 - 160000 : ℕ) : ℝ))) ≤ 1 := by
    rw [Real.sqrt_le_one, div_le_one (by positivity)]
    push_cast; linarith [Real.pi_gt_three]
  have hprod : √(2 / (Real.pi * ((160001 - 160000 : ℕ) : ℝ))) *
      (((2 * (⌊((((10 ^ 8 : ℕ) : ℝ)⁻¹)⁻¹)⌋₊ / 2)).choose
        (⌊((((10 ^ 8 : ℕ) : ℝ)⁻¹)⁻¹)⌋₊ / 2) : ℝ) / 4 ^ (⌊((((10 ^ 8 : ℕ) : ℝ)⁻¹)⁻¹)⌋₊ / 2)) ≤
      1 / 10000 :=
    (mul_le_mul hroot hcb hcb_nn zero_le_one).trans (by norm_num)
  exact h.trans (max_le (by linarith) (by linarith))

/-! ### Explicit quantitative bound and uniform asymptotic upper bound -/

/-- Quantitatively non-trivial instantiation of `IsPTF.noiseSensitivity_le_two_div_pi_mul_sqrt_add`
at the dyadic noise rate `δ = 2 ^ (-120)`: proves `NS_δ[f] ≤ (7 / 10) * √δ` for every LTF `f`
(strictly beating both `PeresSharpGlobal`'s `5 √7 / 16` and the global `(√2)⁻¹` dictator bound). -/
example {n : ℕ} (f : BooleanFunction n) (hf : IsPTF 1 f) :
    noiseSensitivity ((2 : ℝ) ^ (-120 : ℤ)) f ≤ (7 / 10 : ℝ) * √((2 : ℝ) ^ (-120 : ℤ)) := by
  set δ : ℝ := (2 : ℝ) ^ (-120 : ℤ)
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := by dsimp only [δ]; norm_num
  have h := hf.noiseSensitivity_le_two_div_pi_mul_sqrt_add hδ0 hδ1
  have hsqrt : √δ = (2 : ℝ) ^ (-60 : ℤ) := by
    rw [show δ = ((2 : ℝ) ^ (-60 : ℤ)) ^ 2 by dsimp only [δ]; norm_num,
      Real.sqrt_sq (by positivity)]
  have h23 : δ ^ (2 / 3 : ℝ) = (2 : ℝ) ^ (-80 : ℤ) := by
    dsimp only [δ]
    rw [← Real.rpow_intCast, ← Real.rpow_mul zero_le_two,
      show ((-120 : ℤ) : ℝ) * (2 / 3 : ℝ) = ((-80 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
  have hlog : Real.log (Real.exp 1 / δ) ≤ 5 ^ (3 : ℕ) := by
    rw [Real.log_div (Real.exp_pos 1).ne' hδ0.ne', Real.log_exp]
    dsimp only [δ]
    rw [Real.log_zpow]
    have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    push_cast; nlinarith
  have hlog13 : (Real.log (Real.exp 1 / δ)) ^ (1 / 3 : ℝ) ≤ 5 := by
    have hnn : 0 ≤ Real.log (Real.exp 1 / δ) :=
      Real.log_nonneg ((one_le_div hδ0).2 (hδ1.trans (by linarith [Real.add_one_le_exp (1 : ℝ)])))
    calc (Real.log (Real.exp 1 / δ)) ^ (1 / 3 : ℝ)
        ≤ ((5 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow hnn hlog (by norm_num)
      _ = 5 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have herr : 4000 * δ ^ (2 / 3 : ℝ) * (Real.log (Real.exp 1 / δ)) ^ (1 / 3 : ℝ) ≤
      (1 / 50 : ℝ) * √δ := by
    calc 4000 * δ ^ (2 / 3 : ℝ) * (Real.log (Real.exp 1 / δ)) ^ (1 / 3 : ℝ)
        ≤ 4000 * (2 : ℝ) ^ (-80 : ℤ) * 5 := by
          rw [h23]; exact mul_le_mul_of_nonneg_left hlog13 (by positivity)
      _ ≤ (1 / 50 : ℝ) * (2 : ℝ) ^ (-60 : ℤ) := by norm_num
      _ = (1 / 50 : ℝ) * √δ := by rw [hsqrt]
  have hpi : 2 / Real.pi < 2 / 3 := div_lt_div_of_pos_left two_pos (by norm_num) Real.pi_gt_three
  have hlead : 2 / Real.pi * √δ ≤ (2 / 3 : ℝ) * √δ :=
    mul_le_mul_of_nonneg_right hpi.le (Real.sqrt_nonneg δ)
  exact h.trans ((add_le_add hlead herr).trans
    (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg δ)))

/-- Unpacking `IsPTF.eventually_noiseSensitivity_le_two_div_pi_add` while retaining the full
uniform quantifier over all dimensions `n` and all LTFs `f : BooleanFunction n`, beating the
global dictator constant `(√2)⁻¹ ≈ 0.707` with `7 / 10`. -/
example :
    ∃ δ ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∀ (n : ℕ) (f : BooleanFunction n), IsPTF 1 f → noiseSensitivity δ f ≤ (7 / 10 : ℝ) * √δ := by
  obtain ⟨δ₀, hδ₀, hbound⟩ :=
    IsPTF.eventually_noiseSensitivity_le_two_div_pi_add (ε := 1 / 30) (by norm_num)
  let δ : ℝ := min (δ₀ / 2) (1 / 4)
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  refine ⟨δ, ⟨hδ0, (min_le_right _ _).trans_lt (by norm_num)⟩, fun n f hf => ?_⟩
  have h := hbound δ ⟨hδ0, (min_le_left _ _).trans_lt (by linarith)⟩ n f hf
  have hpi : 2 / Real.pi + 1 / 30 ≤ 7 / 10 := by
    have : 2 / Real.pi < 2 / 3 := div_lt_div_of_pos_left two_pos (by norm_num) Real.pi_gt_three
    linarith
  exact h.trans (mul_le_mul_of_nonneg_right hpi (Real.sqrt_nonneg δ))

/-! ### Supremum lower bound and exact `2 / π` asymptotic limit -/

private noncomputable def ltfSup (δ : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (n : ℕ) (f : BooleanFunction n), IsPTF 1 f ∧ r = noiseSensitivity δ f / √δ}

/-- Two-sided sandwich on `ltfSup` at `δ = 1 / 4` and at the boundary `δ = 1 / 2`, combining the
matching lower bound `2 / π` with the sharp global upper bound `5 √7 / 16`. -/
example :
    (2 / Real.pi ≤ ltfSup (1 / 4) ∧ ltfSup (1 / 4) ≤ 5 * √7 / 16) ∧
    (2 / Real.pi ≤ ltfSup (1 / 2) ∧ ltfSup (1 / 2) ≤ 5 * √7 / 16) := by
  have hup (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) : ltfSup δ ≤ 5 * √7 / 16 := by
    refine csSup_le ⟨_, 1, majority 1, isPTF_one_threshold 1 1, rfl⟩ ?_
    rintro r ⟨_, f, hf, rfl⟩
    rw [div_le_iff₀ (Real.sqrt_pos.2 hδ0)]
    exact hf.noiseSensitivity_le_five_sqrt_seven_div_sixteen_mul hδ0.le hδ1
  exact ⟨⟨two_div_pi_le_sSup_isPTF_one_noiseSensitivity_div_sqrt (by norm_num) (by norm_num),
      hup (1 / 4) (by norm_num) (by norm_num)⟩,
    ⟨two_div_pi_le_sSup_isPTF_one_noiseSensitivity_div_sqrt (by norm_num) le_rfl,
      hup (1 / 2) (by norm_num) le_rfl⟩⟩

/-- Separation between the `δ = 1 / 2` dictator regime and the `δ → 0⁺` asymptotic constant
`2 / π`: at `δ = 1 / 2`, the 1-bit dictator already pushes `ltfSup (1 / 2)` strictly above
`7 / 10` (since `1 / √2 > 7 / 10`), whereas `tendsto_sSup_isPTF_one_noiseSensitivity_div_sqrt`
forces `ltfSup δ < 7 / 10` for sufficiently small `δ > 0` (since `2 / π < 2 / 3 < 7 / 10`). -/
example :
    (7 / 10 : ℝ) < ltfSup (1 / 2) ∧
    ∃ δ ∈ Set.Ioo (0 : ℝ) (1 / 2), ltfSup δ < 7 / 10 := by
  constructor
  · have hbdd : BddAbove {r : ℝ | ∃ (n : ℕ) (f : BooleanFunction n),
        IsPTF 1 f ∧ r = noiseSensitivity (1 / 2) f / √(1 / 2)} :=
      ⟨5 * √7 / 16, by
        rintro r ⟨_, f, hf, rfl⟩
        rw [div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))]
        exact hf.noiseSensitivity_le_five_sqrt_seven_div_sixteen_mul (by norm_num) le_rfl⟩
    have hd_ns : noiseSensitivity (1 / 2) (fun x : BitString 1 => x 0) = 1 / 2 := by
      have heq : (fun x : BitString 1 => x 0) = fun x => false ^^ x 0 :=
        funext fun _ => (Bool.false_xor _).symm
      rw [heq, noiseSensitivity_eq_noiseStability, show (1 : ℝ) - 2 * (1 / 2) = 0 by ring,
        noiseStability_zero, ← fourierCoeff_empty, fourierCoeff_signVal_xor]
      simp
    have hmem : (1 / 2 : ℝ) / √(1 / 2) ≤ ltfSup (1 / 2) := by
      have hdict_ptf : IsPTF 1 (fun x : BitString 1 => x 0) := by
        simpa only [Bool.false_xor] using isPTF_one_xor (ι := Fin 1) false 0
      exact le_csSup hbdd ⟨1, fun x => x 0, hdict_ptf, by rw [hd_ns]⟩
    have hlt : (7 / 10 : ℝ) < (1 / 2 : ℝ) / √(1 / 2) := by
      rw [lt_div_iff₀ (Real.sqrt_pos.2 (by norm_num))]
      have hsq : ((7 / 10 : ℝ) * √(1 / 2)) ^ 2 < (1 / 2 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      exact (pow_lt_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero).1 hsq
    exact hlt.trans_le hmem
  · have hpi : 2 / Real.pi < 7 / 10 := by
      have h1 : 2 / Real.pi < 2 / 3 :=
        div_lt_div_of_pos_left two_pos (by norm_num) Real.pi_gt_three
      linarith
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ :=
      Metric.tendsto_nhdsWithin_nhds.1 tendsto_sSup_isPTF_one_noiseSensitivity_div_sqrt
        (7 / 10 - 2 / Real.pi) (by linarith)
    let δ : ℝ := min (δ₀ / 2) (1 / 4)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ_lt_half : δ < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
    have hδ_dist : dist δ 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      exact (min_le_left _ _).trans_lt (by linarith)
    have hclose := hδ₀ hδ_pos hδ_dist
    rw [Real.dist_eq] at hclose
    change |ltfSup δ - 2 / Real.pi| < 7 / 10 - 2 / Real.pi at hclose
    exact ⟨δ, ⟨hδ_pos, hδ_lt_half⟩, by linarith [(abs_lt.1 hclose).2]⟩

end CslibFrontierTests.Foundations.BooleanAnalysis.PeresExactConstant
