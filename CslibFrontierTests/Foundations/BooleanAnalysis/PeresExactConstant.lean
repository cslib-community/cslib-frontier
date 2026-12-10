/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.BooleanAnalysis.PeresExactConstant
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Tests for exact asymptotic constant `2 / π` in Peres's theorem for LTFs

Concrete non-vacuity, boundary, and asymptotic-separation witnesses exercising the public API of
`CslibFrontier.Foundations.BooleanAnalysis.PeresExactConstant`:

* `noiseSensitivity_inv_le_of_regular`: instantiated on the tie-free `(1 / 2)`-regular LTF
  `majority 5` at `m = 16`, `bmax = 2`, `lam = 1 / 2`.
* `noiseSensitivity_le_criticalIndex_dichotomy`: instantiated on `majority 3` at `δ = 1 / 4`,
  `η = 1 / 4`, `t = 1 / 4`, `s = 0`, `K = 1`, with the regular-tail bound supplied by
  `PeresSharpGlobal`'s central-binomial bound (`R = 3 / 8`).
* `IsPTF.noiseSensitivity_le_two_div_pi_mul_sqrt_add` and
  `IsPTF.eventually_noiseSensitivity_le_two_div_pi_add`: instantiated on concrete LTFs
  (`majority 1`, `majority 3`, `weightedMajorityCounterexample 1`) at concrete noise rates
  (`δ = 1 / 4`, `δ = 1 / 2`, and an explicit midpoint in `(0, δ₀)`).
* `two_div_pi_le_sSup_isPTF_one_noiseSensitivity_div_sqrt` and
  `tendsto_sSup_isPTF_one_noiseSensitivity_div_sqrt`: two-sided sandwich at `δ = 1 / 4` and
  `δ = 1 / 2`, plus separation between the `δ = 1 / 2` dictator regime (`sSup > 7 / 10`) and the
  `δ → 0⁺` asymptotic limit `2 / π < 7 / 10`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.BooleanAnalysis.PeresExactConstant

open Cslib Cslib.BitString Finset
open scoped BigOperators

/-! ### Non-vacuity of the regularity bound (Theorem 4.6) -/

private theorem majority5_tieFree_linear (x : BitString 5) :
    0 < signVal (majority 5 x) * (∑ i : Fin 5, (1 : ℝ) * signVal (x i) - 0) := by
  have hsum : ∑ i : Fin 5, (1 : ℝ) * signVal (x i) - 0 = 5 - 2 * (weight x : ℝ) := by
    have hpt (i : Fin 5) :
        (1 : ℝ) * signVal (x i) = 1 - 2 * (if x i = true then (1 : ℝ) else 0) := by
      cases x i <;> norm_num
    simp only [sub_zero, hpt, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, ← mul_sum, sum_boole]
    rfl
  rw [hsum]
  by_cases hm : 3 ≤ weight x
  · have hmaj : majority 5 x = true := majority_eq_true_iff.2 hm
    have hw : (3 : ℝ) ≤ weight x := by exact_mod_cast hm
    rw [hmaj, signVal_true]
    linarith
  · have hmaj : majority 5 x = false :=
      Bool.eq_false_iff.2 (mt majority_eq_true_iff.1 hm)
    have hw : (weight x : ℝ) ≤ 2 := by exact_mod_cast (show weight x ≤ 2 by omega)
    rw [hmaj, signVal_false]
    linarith

/-- Non-vacuity of `noiseSensitivity_inv_le_of_regular`: `majority 5` with unit weights is
tie-free and `(1 / 2)`-regular (`1 ≤ √5 / 2`), yielding an explicit bound at `m = 16`,
`bmax = 2`, `lam = 1 / 2`. -/
example :
    let v0 : ℝ := (1 - 1 / 2) * (1 - 2 / Real.pi) * (16 - 2)
    let gam : ℝ := 1 / √(Real.pi * v0)
    noiseSensitivity (16 : ℝ)⁻¹ (majority 5) ≤
      binomWeight 16 8 *
        (1 / √(1 + Real.pi * v0 / 32) +
          6 * gam / √Real.pi +
          Real.exp (-(1 / 32)) +
          (48 * 16 + 2 * (1 / 2) ^ 2 * 2 * 16) /
            ((1 / 2) ^ 2 * (1 - 2 / Real.pi) ^ 2 * (16 - 2) ^ 2) +
          60 * 16 * √(3 + (1 / 2) ^ 2 * 16) / v0 ^ (3 / 2 : ℝ)) := by
  have ha_sq : ∑ _i : Fin 5, (1 : ℝ) ^ 2 = 5 := by norm_num
  have hreg : ∀ i : Fin 5, |(1 : ℝ)| ≤ (1 / 2) * √(∑ _j : Fin 5, (1 : ℝ) ^ 2) := fun _ => by
    rw [ha_sq, abs_one]
    have hsq : (1 : ℝ) ^ 2 ≤ ((1 / 2) * √5) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    exact (pow_le_pow_iff_left₀ zero_le_one (by positivity) two_ne_zero).1 hsq
  have h := noiseSensitivity_inv_le_of_regular
    (g := majority 5) (a := fun _ : Fin 5 => (1 : ℝ)) (θ := 0) (η := 1 / 2)
    majority5_tieFree_linear (by rw [ha_sq]; norm_num)
    (by norm_num) (by norm_num) hreg
    (m := 16) (bmax := 2) le_rfl le_rfl (by decide)
    (lam := 1 / 2) (by norm_num) (by norm_num)
  dsimp only at h ⊢
  norm_num at h ⊢
  exact h

/-! ### Non-vacuity of the critical-index dichotomy (Lemma 4.7) -/

private theorem isPTF_one_of_linear_test {k : ℕ} {g : BooleanFunction k} {a : Fin k → ℝ} {θ : ℝ}
    (hg : ∀ x, 0 < signVal (g x) * (∑ i, a i * signVal (x i) - θ)) :
    IsPTF 1 g := by
  rw [isPTF_iff]
  refine ⟨fun x => ∑ i, a i * signVal (x i) - θ, fun S hS => ?_, hg⟩
  have h1 : (fun x : BitString k => ∑ i, a i * signVal (x i) - θ) =
      fun x => (∑ i, a i * chi ℝ {i} x) - θ :=
    funext fun _ => by simp only [chi_singleton]
  rw [h1, fourierCoeff_sub, fourierCoeff_sum_mul, fourierCoeff_const]
  have hne : S ≠ ∅ := by
    intro h
    subst h
    simp only [card_empty] at hS
    omega
  rw [ite_eq_right hne, sub_zero]
  refine sum_eq_zero fun i _ => ?_
  have hne' : ({i} : Finset (Fin k)) ≠ S := by
    intro h
    rw [← h, card_singleton] at hS
    omega
  rw [fourierCoeff_chi, ite_eq_right hne', mul_zero]

/-- Non-vacuity of `noiseSensitivity_le_criticalIndex_dichotomy`: instantiated on `majority 3`
at `δ = 1 / 4`, `η = 1 / 4`, `t = 1 / 4`, `s = 0`, `K = 1`, with regular-tail bound `R = 3 / 8`
from the central-binomial Peres bound at `m = ⌊4⌋ = 4`. -/
example :
    noiseSensitivity (1 / 4) (majority 3) ≤
      max (5 / 8) (1 / 4 + 4 * Real.exp (-(1 / 32)) + √(2 / Real.pi) * (3 / 8)) := by
  have hfl : ⌊((1 / 4 : ℝ)⁻¹)⌋₊ = 4 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  have h := noiseSensitivity_le_criticalIndex_dichotomy
    (f := majority 3) (isPTF_one_threshold 3 2)
    (δ := 1 / 4) (η := 1 / 4) (t := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (s := 0) (K := 1) (by norm_num) (by decide)
    (R := 3 / 8) (fun _ _ _ _ hg _ _ => by
      rw [hfl]
      have hcb := (isPTF_one_of_linear_test hg).noiseSensitivity_inv_le_centralBinom
        (m := 4) (by decide)
      norm_num [Nat.choose] at hcb ⊢
      exact hcb)
  rw [hfl] at h
  norm_num [Nat.choose, mul_one] at h ⊢
  exact h

/-! ### Explicit quantitative bound and uniform asymptotic upper bound -/

/-- Explicit quantitative bound instantiated on `majority 3` at `δ = 1 / 4` and on the boundary
`δ = 1 / 2` for `majority 1`. -/
example :
    noiseSensitivity (1 / 4) (majority 3) ≤
      1 / Real.pi + 4000 * (1 / 4 : ℝ) ^ (2 / 3 : ℝ) * (Real.log (4 * Real.exp 1)) ^ (1 / 3 : ℝ) ∧
    noiseSensitivity (1 / 2) (majority 1) ≤
      2 / Real.pi * √(1 / 2) +
        4000 * (1 / 2 : ℝ) ^ (2 / 3 : ℝ) * (Real.log (2 * Real.exp 1)) ^ (1 / 3 : ℝ) := by
  refine ⟨?_, ?_⟩
  · have h := (isPTF_one_threshold 3 2).noiseSensitivity_le_two_div_pi_mul_sqrt_add
      (δ := 1 / 4) (by norm_num) (by norm_num)
    have hsq : √(1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq, show Real.exp 1 / (1 / 4 : ℝ) = 4 * Real.exp 1 by ring,
      show 2 / Real.pi * (1 / 2) = 1 / Real.pi by ring] at h
    exact h
  · have h := (isPTF_one_threshold 1 1).noiseSensitivity_le_two_div_pi_mul_sqrt_add
      (δ := 1 / 2) (by norm_num) le_rfl
    rw [show Real.exp 1 / (1 / 2 : ℝ) = 2 * Real.exp 1 by ring] at h
    exact h

/-- Unpacking the uniform `ε`–`δ` bound at `ε = 1 / 10` and instantiating on
`weightedMajorityCounterexample 1` at the midpoint `δ = δ₀ / 2`. -/
example :
    ∃ δ > 0,
      noiseSensitivity δ (weightedMajorityCounterexample 1) ≤ (2 / Real.pi + 1 / 10) * √δ := by
  obtain ⟨δ₀, hδ₀, hbound⟩ :=
    IsPTF.eventually_noiseSensitivity_le_two_div_pi_add (ε := 1 / 10) (by norm_num)
  refine ⟨δ₀ / 2, by linarith, ?_⟩
  exact hbound (δ₀ / 2) ⟨by linarith, by linarith⟩ 5 (weightedMajorityCounterexample 1)
    (isPTF_one_weightedMajorityCounterexample 1)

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
