/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.TwoAdicFourierInversion
public import Mathlib.Data.Nat.Factorization.Basic

import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier `2`-Adic Collision Lower Bound on `ℤ`

Establishes the polynomial-in-`W` Fourier collision probability lower bound for signed sums of
independent integer draws from `{-W, …, W}` when their heavy modes satisfy a `2`-adic valuation
separation or match condition (`twoAdicCollisionProb_ge`).

## Main results

* `Cslib.Combinatorics.twoAdicM_size_bounds`: explicit bounds
  `2400 ≤ twoAdicM W` and `twoAdicM W ≤ 601 * W³ * log (100 * W)` for `1 ≤ W`.
* `Cslib.Combinatorics.twoAdicCollisionProb_ge`: for `W ≥ 1`, `M = twoAdicM W`,
  `δ = twoAdicDelta W`, and `m₂ ∈ {2 * M, 2 * M + 1}`, heavy `2`-adic separation/matching
  (`v₂(a₁) > v₂(a₂)` at `m₂ = 2 * M`, or `v₂(a₁) = v₂(a₂)` at `m₂ = 2 * M + 1`) yields
  `1 / (12 * π * W * √M) ≤ twoAdicCollisionProb μ₁ μ₂ W (2 * M + 1) m₂`.
-/

public section

namespace Cslib.Combinatorics

open Finset Real
open scoped BigOperators

section TrigContradiction

private theorem cos_ge_phase_near_zero {x ε : ℝ} (hcos : 1 - ε ≤ Real.cos x) :
    ∃ (k : ℤ) (η : ℝ), x = (2 * k : ℝ) * Real.pi + η ∧ |η| ≤ Real.pi * Real.sqrt (ε / 2) := by
  let k : ℤ := round (x / (2 * Real.pi))
  let η : ℝ := x - (2 * (k : ℝ)) * Real.pi
  have hpi : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hη_abs : |η| ≤ Real.pi := by
    have hmul := mul_le_mul_of_nonneg_right (abs_sub_round (x / (2 * Real.pi))) hpi.le
    have heq : |x / (2 * Real.pi) - (k : ℝ)| * (2 * Real.pi) = |η| := by
      rw [← abs_of_pos hpi, ← abs_mul]; congr 1; simp [η, k]; field_simp [hpi.ne']
    rw [heq] at hmul; linarith
  have hcos_eq : Real.cos x = Real.cos η := by
    dsimp only [η]
    rw [show (2 * (k : ℝ)) * Real.pi = (k : ℝ) * (2 * Real.pi) by ring, Real.cos_sub_int_mul_two_pi]
  have hsq : η ^ 2 ≤ Real.pi ^ 2 * (ε / 2) := by
    have hbd := Real.cos_le_one_sub_mul_cos_sq hη_abs; rw [← hcos_eq] at hbd
    have h1 : 2 / Real.pi ^ 2 * η ^ 2 ≤ ε := by linarith
    have hpi2 : (0 : ℝ) < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    calc η ^ 2 = (Real.pi ^ 2 / 2) * (2 / Real.pi ^ 2 * η ^ 2) := by field_simp [hpi2.ne']
      _ ≤ (Real.pi ^ 2 / 2) * ε := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = Real.pi ^ 2 * (ε / 2) := by ring
  have hη_le : |η| ≤ Real.pi * Real.sqrt (ε / 2) := by
    rw [← Real.sqrt_sq (abs_nonneg η), ← Real.sqrt_sq Real.pi_pos.le,
      ← Real.sqrt_mul (sq_nonneg Real.pi)]
    exact Real.sqrt_le_sqrt (by simpa [sq_abs] using hsq)
  exact ⟨k, η, by dsimp [η]; ring, hη_le⟩

private theorem cos_le_phase_near_pi {x ε : ℝ} (hcos : Real.cos x ≤ -(1 - ε)) :
    ∃ (k : ℤ) (η : ℝ), x = (2 * (k : ℝ) + 1) * Real.pi + η ∧
      |η| ≤ Real.pi * Real.sqrt (ε / 2) := by
  obtain ⟨k, η, hx, hη⟩ := cos_ge_phase_near_zero (by rw [Real.cos_sub_pi]; linarith)
  exact ⟨k, η, by linarith, hη⟩

private theorem abs_cos_ge_phase {x ε : ℝ} (hcos : 1 - ε ≤ |Real.cos x|) :
    ∃ (k : ℤ) (η : ℝ), x = (k : ℝ) * Real.pi + η ∧ |η| ≤ Real.pi * Real.sqrt (ε / 2) := by
  rcases le_total 0 (Real.cos x) with hnn | hnp
  · obtain ⟨k, η, hx, hη⟩ := cos_ge_phase_near_zero (x := x) (ε := ε)
      (by rwa [abs_of_nonneg hnn] at hcos)
    exact ⟨2 * k, η, by push_cast; linarith, hη⟩
  · obtain ⟨k, η, hx, hη⟩ := cos_le_phase_near_pi (x := x) (ε := ε)
      (by rw [abs_of_nonpos hnp] at hcos; linarith)
    exact ⟨2 * k + 1, η, by push_cast; linarith, hη⟩

private theorem phase_parity_contradiction {W : ℕ} (hW : 1 ≤ W) {δ ε₀ θ : ℝ}
    (hδ : 0 < δ) (hε₀ : ε₀ = δ / (4 * (W : ℝ) ^ 2)) {q₁ q₂ a₁ a₂ : ℤ}
    (hq₁ : |q₁| ≤ (W : ℤ)) (hq₂ : |q₂| ≤ (W : ℤ)) (hqa : q₂ * a₁ = q₁ * a₂)
    {k₁ k₂ : ℤ} (hodd : Odd (q₂ * k₁ - q₁ * k₂)) {η₁ η₂ : ℝ}
    (hθ₁ : (a₁ : ℝ) * θ = (k₁ : ℝ) * Real.pi + η₁)
    (hθ₂ : (a₂ : ℝ) * θ = (k₂ : ℝ) * Real.pi + η₂)
    (hη₁ : |η₁| ≤ Real.pi * Real.sqrt (ε₀ / (2 * δ)))
    (hη₂ : |η₂| ≤ Real.pi * Real.sqrt (ε₀ / (2 * δ))) : False := by
  let m : ℤ := q₂ * k₁ - q₁ * k₂
  have hm_ne : m ≠ 0 := fun hm0 => Int.not_odd_zero (hm0 ▸ hodd)
  have hpi_le : Real.pi ≤ |(m : ℝ) * Real.pi| := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    exact le_mul_of_one_le_left Real.pi_pos.le (by exact_mod_cast Int.one_le_abs hm_ne)
  have hcomb : (m : ℝ) * Real.pi = (q₁ : ℝ) * η₂ - (q₂ : ℝ) * η₁ := by
    have hqaR : (q₂ : ℝ) * (a₁ : ℝ) = (q₁ : ℝ) * (a₂ : ℝ) := by exact_mod_cast hqa
    have h1 : (q₂ : ℝ) * ((a₁ : ℝ) * θ) = (q₁ : ℝ) * ((a₂ : ℝ) * θ) := by
      calc (q₂ : ℝ) * ((a₁ : ℝ) * θ) = ((q₂ : ℝ) * (a₁ : ℝ)) * θ := by ring
        _ = ((q₁ : ℝ) * (a₂ : ℝ)) * θ := by rw [hqaR]
        _ = _ := by ring
    rw [hθ₁, hθ₂] at h1; push_cast [m]; linarith
  have hq₁R : |(q₁ : ℝ)| ≤ W := by exact_mod_cast hq₁
  have hq₂R : |(q₂ : ℝ)| ≤ W := by exact_mod_cast hq₂
  have hup : |(q₁ : ℝ) * η₂ - (q₂ : ℝ) * η₁| ≤ Real.pi / Real.sqrt 2 := by
    have hW0 : (0 : ℝ) < W := Nat.cast_pos.mpr hW
    have hrad : Real.sqrt (ε₀ / (2 * δ)) = 1 / (2 * Real.sqrt 2 * (W : ℝ)) := by
      rw [hε₀, show δ / (4 * (W : ℝ) ^ 2) / (2 * δ) = 1 / ((2 * Real.sqrt 2 * (W : ℝ)) ^ 2) by
        rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two]; field_simp [hδ.ne', hW0.ne']; ring,
        Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by positivity)]
    calc |(q₁ : ℝ) * η₂ - (q₂ : ℝ) * η₁|
        ≤ |(q₁ : ℝ) * η₂| + |(q₂ : ℝ) * η₁| := abs_sub _ _
      _ = |(q₁ : ℝ)| * |η₂| + |(q₂ : ℝ)| * |η₁| := by rw [abs_mul, abs_mul]
      _ ≤ (W : ℝ) * (Real.pi * Real.sqrt (ε₀ / (2 * δ))) +
            (W : ℝ) * (Real.pi * Real.sqrt (ε₀ / (2 * δ))) := by gcongr
      _ = Real.pi / Real.sqrt 2 := by rw [hrad]; field_simp [hW0.ne']; ring
  linarith [hpi_le, hcomb ▸ hup,
    div_lt_self Real.pi_pos (by rw [Real.lt_sqrt zero_le_one]; norm_num : 1 < Real.sqrt 2)]

private lemma sign_abs_and_sq {a : ℤ} (ha : a ≠ 0) :
    |a.sign| = 1 ∧ a.sign * a.sign = 1 := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · simp [Int.sign_eq_neg_one_of_neg h]
  · exact absurd rfl ha
  · simp [Int.sign_eq_one_of_pos h]

private theorem twoAdic_factor_id {a₁ a₂ : ℤ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (d : ℕ)
    (hd : d ≤ a₁.natAbs.factorization 2) :
    let v₁ := a₁.natAbs.factorization 2; let v₂ := a₂.natAbs.factorization 2
    let u₁ := ordCompl[2] a₁.natAbs; let u₂ := ordCompl[2] a₂.natAbs
    let q₁ : ℤ := a₂.sign * ((2 ^ (v₁ - d) * u₁ : ℕ) : ℤ)
    let q₂ : ℤ := a₁.sign * ((2 ^ (v₂ - d) * u₂ : ℕ) : ℤ)
    Odd u₁ ∧ Odd u₂ ∧ (a₂.natAbs.factorization 2 = d →
      |q₁| ≤ |a₁| ∧ |q₂| ≤ |a₂| ∧ q₂ * a₁ = q₁ * a₂ ∧ Odd q₂) := by
  intro v₁ v₂ u₁ u₂ q₁ q₂
  have hm₁ : 2 ^ v₁ * u₁ = a₁.natAbs := Nat.ordProj_mul_ordCompl_eq_self a₁.natAbs 2
  have hm₂ : 2 ^ v₂ * u₂ = a₂.natAbs := Nat.ordProj_mul_ordCompl_eq_self a₂.natAbs 2
  have ho₁ : Odd u₁ := Nat.not_even_iff_odd.mp fun he =>
    Nat.not_dvd_ordCompl Nat.prime_two (Int.natAbs_ne_zero.mpr ha₁) (even_iff_two_dvd.mp he)
  have ho₂ : Odd u₂ := Nat.not_even_iff_odd.mp fun he =>
    Nat.not_dvd_ordCompl Nat.prime_two (Int.natAbs_ne_zero.mpr ha₂) (even_iff_two_dvd.mp he)
  refine ⟨ho₁, ho₂, fun hv₂ => ?_⟩
  obtain ⟨hs₁_abs, hs₁_sq⟩ := sign_abs_and_sq ha₁
  obtain ⟨hs₂_abs, hs₂_sq⟩ := sign_abs_and_sq ha₂
  have hq₁ : |q₁| ≤ |a₁| := by
    rw [show |a₁| = (a₁.natAbs : ℤ) from (Int.natCast_natAbs a₁).symm, abs_mul, hs₂_abs,
      one_mul, abs_of_nonneg (Nat.cast_nonneg _), ← hm₁]
    exact Int.ofNat_le.mpr (Nat.mul_le_mul_right u₁ (Nat.pow_le_pow_right two_pos (Nat.sub_le _ _)))
  have hq₂ : |q₂| ≤ |a₂| := by
    rw [show |a₂| = (a₂.natAbs : ℤ) from (Int.natCast_natAbs a₂).symm, abs_mul, hs₁_abs,
      one_mul, abs_of_nonneg (Nat.cast_nonneg _), ← hm₂]
    exact Int.ofNat_le.mpr (Nat.mul_le_mul_right u₂ (Nat.pow_le_pow_right two_pos (Nat.sub_le _ _)))
  have hq₂_eq : q₂ = a₁.sign * (u₂ : ℤ) := by
    dsimp only [q₂, v₂]; rw [hv₂, Nat.sub_self, pow_zero, one_mul]
  have hqa : q₂ * a₁ = q₁ * a₂ := by
    have ha₁_eq : a₁ = a₁.sign * ((2 ^ v₁ * u₁ : ℕ) : ℤ) := by rw [hm₁, Int.sign_mul_natAbs]
    have ha₂_eq : a₂ = a₂.sign * ((2 ^ d * u₂ : ℕ) : ℤ) := by
      have hm₂' : 2 ^ d * u₂ = a₂.natAbs := by dsimp [v₂] at hm₂; rw [← hv₂]; exact hm₂
      rw [hm₂', Int.sign_mul_natAbs]
    have hp : 2 ^ (v₁ - d) * 2 ^ d = 2 ^ v₁ := by rw [← pow_add, Nat.sub_add_cancel hd]
    rw [hq₂_eq]
    conv_lhs => arg 2; rw [ha₁_eq]
    conv_rhs => arg 2; rw [ha₂_eq]
    have hl : a₁.sign * (u₂ : ℤ) * (a₁.sign * ((2 ^ v₁ * u₁ : ℕ) : ℤ)) =
        (a₁.sign * a₁.sign) * (((2 ^ (v₁ - d) * 2 ^ d : ℕ) : ℤ) * u₁ * u₂) := by
      rw [hp]; push_cast; ring
    have hr : q₁ * (a₂.sign * ((2 ^ d * u₂ : ℕ) : ℤ)) =
        (a₂.sign * a₂.sign) * (((2 ^ (v₁ - d) * 2 ^ d : ℕ) : ℤ) * u₁ * u₂) := by
      dsimp only [q₁]; push_cast; ring
    rw [hl, hr, hs₁_sq, hs₂_sq]
  have hq₂_odd : Odd q₂ := by
    rw [hq₂_eq]
    have ho : u₂ % 2 = 1 := Nat.odd_iff.mp ho₂
    rcases lt_trichotomy a₁ 0 with h | rfl | h
    · simp only [Int.sign_eq_neg_one_of_neg h, neg_one_mul]
      exact (Int.odd_iff.mpr (by omega)).neg
    · exact absurd rfl ha₁
    · simp only [Int.sign_eq_one_of_pos h, one_mul]
      exact Int.odd_iff.mpr (by omega)
  exact ⟨hq₁, hq₂, hqa, hq₂_odd⟩

private theorem ftilde_near_one_imp {W : ℕ} {μ : ℤ → ℝ} {δ ε₀ θ : ℝ}
    (hμ_nn : ∀ a, 0 ≤ μ a) (hμ_sum : ∑ a ∈ Icc (-(W : ℤ)) W, μ a = 1)
    {a : ℤ} (ha_mem : a ∈ Icc (-(W : ℤ)) W) (ha_ge : δ ≤ μ a)
    (hft : 1 - ε₀ ≤ |∑ b ∈ Icc (-(W : ℤ)) W, μ b * Real.cos (θ * (b : ℝ))|) :
    δ * (1 - |Real.cos (θ * (a : ℝ))|) ≤ ε₀ := by
  have htri : |∑ b ∈ Icc (-(W : ℤ)) W, μ b * Real.cos (θ * (b : ℝ))| ≤
      ∑ b ∈ Icc (-(W : ℤ)) W, μ b * |Real.cos (θ * (b : ℝ))| :=
    (abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun b _ => by
      rw [abs_mul, abs_of_nonneg (hμ_nn b)])
  have hdiff : ∑ b ∈ Icc (-(W : ℤ)) W, μ b * (1 - |Real.cos (θ * (b : ℝ))|) ≤ ε₀ := by
    rw [Finset.sum_congr rfl fun b _ => mul_sub (μ b) 1 _, Finset.sum_sub_distrib]
    simp only [mul_one, hμ_sum]; linarith
  have hpt : μ a * (1 - |Real.cos (θ * (a : ℝ))|) ≤
      ∑ b ∈ Icc (-(W : ℤ)) W, μ b * (1 - |Real.cos (θ * (b : ℝ))|) :=
    Finset.single_le_sum (f := fun b => μ b * (1 - |Real.cos (θ * (b : ℝ))|))
      (fun b _ => mul_nonneg (hμ_nn b) (sub_nonneg.mpr (Real.abs_cos_le_one _))) ha_mem
  exact (mul_le_mul_of_nonneg_right ha_ge (sub_nonneg.mpr (Real.abs_cos_le_one _))).trans
    (hpt.trans hdiff)

private theorem ftilde_near_neg_one_imp {W : ℕ} {μ : ℤ → ℝ} {δ ε₀ θ : ℝ}
    (hμ_nn : ∀ a, 0 ≤ μ a) (hμ_sum : ∑ a ∈ Icc (-(W : ℤ)) W, μ a = 1)
    {a : ℤ} (ha_mem : a ∈ Icc (-(W : ℤ)) W) (ha_ge : δ ≤ μ a)
    (hft : ∑ b ∈ Icc (-(W : ℤ)) W, μ b * Real.cos (θ * (b : ℝ)) ≤ -(1 - ε₀)) :
    δ * (1 + Real.cos (θ * (a : ℝ))) ≤ ε₀ := by
  have hdiff : ∑ b ∈ Icc (-(W : ℤ)) W, μ b * (1 + Real.cos (θ * (b : ℝ))) ≤ ε₀ := by
    rw [Finset.sum_congr rfl fun b _ => mul_add (μ b) 1 _, Finset.sum_add_distrib]
    simp only [mul_one, hμ_sum]; linarith
  have hcos_nn (b : ℤ) : 0 ≤ 1 + Real.cos (θ * (b : ℝ)) := by
    linarith [Real.neg_one_le_cos (θ * (b : ℝ))]
  have hpt : μ a * (1 + Real.cos (θ * (a : ℝ))) ≤
      ∑ b ∈ Icc (-(W : ℤ)) W, μ b * (1 + Real.cos (θ * (b : ℝ))) :=
    Finset.single_le_sum (f := fun b => μ b * (1 + Real.cos (θ * (b : ℝ))))
      (fun b _ => mul_nonneg (hμ_nn b) (hcos_nn b)) ha_mem
  exact (mul_le_mul_of_nonneg_right ha_ge (hcos_nn a)).trans (hpt.trans hdiff)

private theorem case1_min_lt {W M : ℕ} (hW : 1 ≤ W) {μ₁ μ₂ : ℤ → ℝ}
    (hμ₁_nn : ∀ a, 0 ≤ μ₁ a) (hμ₂_nn : ∀ b, 0 ≤ μ₂ b)
    (hμ₁_sum : ∑ a ∈ Icc (-(W : ℤ)) W, μ₁ a = 1)
    (hμ₂_sum : ∑ b ∈ Icc (-(W : ℤ)) W, μ₂ b = 1)
    {a₁ a₂ : ℤ} (ha₁_mem : a₁ ∈ Icc (-(W : ℤ)) W) (ha₂_mem : a₂ ∈ Icc (-(W : ℤ)) W)
    (ha₁_ne : a₁ ≠ 0) (ha₂_ne : a₂ ≠ 0)
    (ha₁_ge : twoAdicDelta W ≤ μ₁ a₁) (ha₂_ge : twoAdicDelta W ≤ μ₂ a₂)
    (hv : a₂.natAbs.factorization 2 < a₁.natAbs.factorization 2) (θ : ℝ)
    (hneg : (∑ a ∈ Icc (-(W : ℤ)) W, μ₁ a * Real.cos (θ * (a : ℝ))) ^ (2 * M + 1) *
      (∑ b ∈ Icc (-(W : ℤ)) W, μ₂ b * Real.cos (θ * (b : ℝ))) ^ (2 * M) < 0) :
    min |∑ a ∈ Icc (-(W : ℤ)) W, μ₁ a * Real.cos (θ * (a : ℝ))|
        |∑ b ∈ Icc (-(W : ℤ)) W, μ₂ b * Real.cos (θ * (b : ℝ))| <
      1 - twoAdicDelta W / (4 * (W : ℝ) ^ 2) := by
  let δ := twoAdicDelta W; let ε₀ := δ / (4 * (W : ℝ) ^ 2)
  have hδ : 0 < δ := by unfold δ twoAdicDelta; positivity
  by_contra hge; push Not at hge
  have hf₁ := (le_min_iff.mp hge).1; have hf₂ := (le_min_iff.mp hge).2
  have hf₁_neg : ∑ a ∈ Icc (-(W : ℤ)) W, μ₁ a * Real.cos (θ * (a : ℝ)) < 0 := by
    by_contra hp; push Not at hp
    have hsq : 0 ≤ (∑ b ∈ Icc (-(W : ℤ)) W, μ₂ b * Real.cos (θ * (b : ℝ))) ^ (2 * M) := by
      rw [pow_mul (∑ b ∈ Icc (-(W : ℤ)) W, μ₂ b * Real.cos (θ * (b : ℝ))) 2 M]
      exact pow_nonneg (sq_nonneg _) M
    exact absurd (mul_nonneg (pow_nonneg hp _) hsq) (not_le.mpr hneg)
  rw [abs_of_neg hf₁_neg] at hf₁
  have hc₁ : Real.cos (θ * (a₁ : ℝ)) ≤ -(1 - ε₀ / δ) := by
    have h1 := ftilde_near_neg_one_imp hμ₁_nn hμ₁_sum ha₁_mem ha₁_ge (ε₀ := ε₀) (by linarith)
    have h2 : 1 + Real.cos (θ * (a₁ : ℝ)) ≤ ε₀ / δ :=
      (le_div_iff₀ hδ).mpr (by rw [mul_comm]; exact h1)
    linarith
  have hc₂ : 1 - ε₀ / δ ≤ |Real.cos (θ * (a₂ : ℝ))| := by
    have h1 := ftilde_near_one_imp hμ₂_nn hμ₂_sum ha₂_mem ha₂_ge hf₂
    have h2 : 1 - |Real.cos (θ * (a₂ : ℝ))| ≤ ε₀ / δ :=
      (le_div_iff₀ hδ).mpr (by rw [mul_comm]; exact h1)
    linarith
  obtain ⟨k₁, η₁, hx₁, hη₁⟩ := cos_le_phase_near_pi hc₁
  obtain ⟨k₂, η₂, hx₂, hη₂⟩ := abs_cos_ge_phase hc₂
  obtain ⟨_, _, hfact⟩ := twoAdic_factor_id ha₁_ne ha₂_ne (a₂.natAbs.factorization 2) hv.le
  obtain ⟨hq₁, hq₂, hqa, hq₂_odd⟩ := hfact rfl
  have hq₁_bd := hq₁.trans (abs_le.mpr (mem_Icc.mp ha₁_mem))
  have hq₂_bd := hq₂.trans (abs_le.mpr (mem_Icc.mp ha₂_mem))
  have hq₁_even : Even (a₂.sign * ((2 ^ (a₁.natAbs.factorization 2 -
      a₂.natAbs.factorization 2) * ordCompl[2] a₁.natAbs : ℕ) : ℤ)) := by
    have hv0 : a₁.natAbs.factorization 2 - a₂.natAbs.factorization 2 ≠ 0 :=
      (Nat.sub_pos_of_lt hv).ne'
    obtain ⟨t, ht⟩ := even_iff_two_dvd.mpr (dvd_mul_of_dvd_left (dvd_pow_self 2 hv0)
      (ordCompl[2] a₁.natAbs))
    have ht' : ((2 ^ (a₁.natAbs.factorization 2 - a₂.natAbs.factorization 2) *
        ordCompl[2] a₁.natAbs : ℕ) : ℤ) = (t : ℤ) + (t : ℤ) := by exact_mod_cast ht
    exact ⟨a₂.sign * (t : ℤ), by rw [ht']; ring⟩
  exact phase_parity_contradiction hW hδ (ε₀ := ε₀) rfl hq₁_bd hq₂_bd hqa
    (k₁ := 2 * k₁ + 1) (k₂ := k₂) (η₁ := η₁) (η₂ := η₂)
    ((hq₂_odd.mul (odd_two_mul_add_one k₁)).sub_even (hq₁_even.mul_right k₂))
    (by rw [mul_comm (a₁ : ℝ), hx₁]; push_cast; ring) (by rw [mul_comm (a₂ : ℝ), hx₂])
    (hη₁.trans_eq (by rw [div_div, mul_comm δ 2]))
    (hη₂.trans_eq (by rw [div_div, mul_comm δ 2]))

private theorem case2_min_lt_ordered {W : ℕ} (hW : 1 ≤ W) {μ₁ μ₂ : ℤ → ℝ}
    (hμ₁_nn : ∀ a, 0 ≤ μ₁ a) (hμ₂_nn : ∀ b, 0 ≤ μ₂ b)
    (hμ₁_sum : ∑ a ∈ Icc (-(W : ℤ)) W, μ₁ a = 1)
    (hμ₂_sum : ∑ b ∈ Icc (-(W : ℤ)) W, μ₂ b = 1)
    {a₁ a₂ : ℤ} (ha₁_mem : a₁ ∈ Icc (-(W : ℤ)) W) (ha₂_mem : a₂ ∈ Icc (-(W : ℤ)) W)
    (ha₁_ne : a₁ ≠ 0) (ha₂_ne : a₂ ≠ 0)
    (ha₁_ge : twoAdicDelta W ≤ μ₁ a₁) (ha₂_ge : twoAdicDelta W ≤ μ₂ a₂)
    (hv : a₁.natAbs.factorization 2 = a₂.natAbs.factorization 2) (θ : ℝ)
    (h1p : 1 - twoAdicDelta W / (4 * (W : ℝ) ^ 2) ≤
      ∑ a ∈ Icc (-(W : ℤ)) W, μ₁ a * Real.cos (θ * (a : ℝ)))
    (h2n : ∑ b ∈ Icc (-(W : ℤ)) W, μ₂ b * Real.cos (θ * (b : ℝ)) ≤
      -(1 - twoAdicDelta W / (4 * (W : ℝ) ^ 2))) : False := by
  let δ := twoAdicDelta W; let ε₀ := δ / (4 * (W : ℝ) ^ 2)
  have hδ : 0 < δ := by unfold δ twoAdicDelta; positivity
  have hc₁ : 1 - ε₀ / δ ≤ Real.cos (θ * (a₁ : ℝ)) := by
    have hdiff : ∑ b ∈ Icc (-(W : ℤ)) W, μ₁ b * (1 - Real.cos (θ * (b : ℝ))) ≤ ε₀ := by
      rw [Finset.sum_congr rfl fun b _ => mul_sub (μ₁ b) 1 _, Finset.sum_sub_distrib]
      simp only [mul_one, hμ₁_sum]; linarith
    have hcos_nn (b : ℤ) : 0 ≤ 1 - Real.cos (θ * (b : ℝ)) := sub_nonneg.mpr (Real.cos_le_one _)
    have hpt : δ * (1 - Real.cos (θ * (a₁ : ℝ))) ≤ ε₀ :=
      (mul_le_mul_of_nonneg_right ha₁_ge (hcos_nn a₁)).trans
        ((Finset.single_le_sum (f := fun b => μ₁ b * (1 - Real.cos (θ * (b : ℝ))))
          (fun b _ => mul_nonneg (hμ₁_nn b) (hcos_nn b)) ha₁_mem).trans hdiff)
    have h2 : 1 - Real.cos (θ * (a₁ : ℝ)) ≤ ε₀ / δ :=
      (le_div_iff₀ hδ).mpr (by rw [mul_comm]; exact hpt)
    linarith
  have hc₂ : Real.cos (θ * (a₂ : ℝ)) ≤ -(1 - ε₀ / δ) := by
    have h1 := ftilde_near_neg_one_imp hμ₂_nn hμ₂_sum ha₂_mem ha₂_ge h2n
    have h2 : 1 + Real.cos (θ * (a₂ : ℝ)) ≤ ε₀ / δ :=
      (le_div_iff₀ hδ).mpr (by rw [mul_comm]; exact h1)
    linarith
  obtain ⟨k₁, η₁, hx₁, hη₁⟩ := cos_ge_phase_near_zero hc₁
  obtain ⟨k₂, η₂, hx₂, hη₂⟩ := cos_le_phase_near_pi hc₂
  obtain ⟨ho₁, _, hfact⟩ := twoAdic_factor_id ha₁_ne ha₂_ne (a₂.natAbs.factorization 2) hv.symm.le
  obtain ⟨hq₁, hq₂, hqa, hq₂_odd⟩ := hfact rfl
  have hq₁_bd := hq₁.trans (abs_le.mpr (mem_Icc.mp ha₁_mem))
  have hq₂_bd := hq₂.trans (abs_le.mpr (mem_Icc.mp ha₂_mem))
  have hq₁_odd : Odd (a₂.sign * ((2 ^ (a₁.natAbs.factorization 2 -
      a₂.natAbs.factorization 2) * ordCompl[2] a₁.natAbs : ℕ) : ℤ)) := by
    simp only [hv, Nat.sub_self, pow_zero, one_mul]
    have ho : ((ordCompl[2] a₁.natAbs : ℕ) : ℤ) % 2 = 1 := by exact_mod_cast Nat.odd_iff.mp ho₁
    rw [← hv]
    rcases lt_trichotomy a₂ 0 with h | rfl | h
    · simp only [Int.sign_eq_neg_one_of_neg h, neg_one_mul]
      exact (Int.odd_iff.mpr ho).neg
    · exact absurd rfl ha₂_ne
    · simp only [Int.sign_eq_one_of_pos h, one_mul]
      exact Int.odd_iff.mpr ho
  let q₂ : ℤ := a₁.sign * ((2 ^ (a₂.natAbs.factorization 2 -
      a₂.natAbs.factorization 2) * ordCompl[2] a₂.natAbs : ℕ) : ℤ)
  have hodd : Odd (q₂ * (2 * k₁) - (a₂.sign * ((2 ^ (a₁.natAbs.factorization 2 -
      a₂.natAbs.factorization 2) * ordCompl[2] a₁.natAbs : ℕ) : ℤ)) * (2 * k₂ + 1)) :=
    (even_two.mul_right k₁ |>.mul_left q₂).sub_odd (hq₁_odd.mul (odd_two_mul_add_one k₂))
  exact phase_parity_contradiction hW hδ (ε₀ := ε₀) rfl hq₁_bd hq₂_bd hqa hodd
    (k₁ := 2 * k₁) (k₂ := 2 * k₂ + 1) (η₁ := η₁) (η₂ := η₂)
    (by rw [mul_comm (a₁ : ℝ), hx₁]; push_cast; ring)
    (by rw [mul_comm (a₂ : ℝ), hx₂]; push_cast; ring)
    (hη₁.trans_eq (by rw [div_div, mul_comm δ 2]))
    (hη₂.trans_eq (by rw [div_div, mul_comm δ 2]))

private theorem case2_min_lt {W M : ℕ} (hW : 1 ≤ W) {μ₁ μ₂ : ℤ → ℝ}
    (hμ₁_nn : ∀ a, 0 ≤ μ₁ a) (hμ₂_nn : ∀ b, 0 ≤ μ₂ b)
    (hμ₁_sum : ∑ a ∈ Icc (-(W : ℤ)) W, μ₁ a = 1)
    (hμ₂_sum : ∑ b ∈ Icc (-(W : ℤ)) W, μ₂ b = 1)
    {a₁ a₂ : ℤ} (ha₁_mem : a₁ ∈ Icc (-(W : ℤ)) W) (ha₂_mem : a₂ ∈ Icc (-(W : ℤ)) W)
    (ha₁_ne : a₁ ≠ 0) (ha₂_ne : a₂ ≠ 0)
    (ha₁_ge : twoAdicDelta W ≤ μ₁ a₁) (ha₂_ge : twoAdicDelta W ≤ μ₂ a₂)
    (hv : a₁.natAbs.factorization 2 = a₂.natAbs.factorization 2) (θ : ℝ)
    (hneg : (∑ a ∈ Icc (-(W : ℤ)) W, μ₁ a * Real.cos (θ * (a : ℝ))) ^ (2 * M + 1) *
      (∑ b ∈ Icc (-(W : ℤ)) W, μ₂ b * Real.cos (θ * (b : ℝ))) ^ (2 * M + 1) < 0) :
    min |∑ a ∈ Icc (-(W : ℤ)) W, μ₁ a * Real.cos (θ * (a : ℝ))|
        |∑ b ∈ Icc (-(W : ℤ)) W, μ₂ b * Real.cos (θ * (b : ℝ))| <
      1 - twoAdicDelta W / (4 * (W : ℝ) ^ 2) := by
  by_contra hge; push Not at hge
  have hf₁ := (le_min_iff.mp hge).1; have hf₂ := (le_min_iff.mp hge).2
  set f₁ := ∑ a ∈ Icc (-(W : ℤ)) W, μ₁ a * Real.cos (θ * (a : ℝ))
  set f₂ := ∑ b ∈ Icc (-(W : ℤ)) W, μ₂ b * Real.cos (θ * (b : ℝ))
  have hsigns : (f₁ < 0 ∧ 0 < f₂) ∨ (0 < f₁ ∧ f₂ < 0) := by
    rcases lt_trichotomy f₁ 0 with h1 | h1 | h1
    · rcases lt_trichotomy f₂ 0 with h2 | h2 | h2
      · linarith [mul_pos_of_neg_of_neg (Odd.pow_neg ⟨M, rfl⟩ h1) (Odd.pow_neg ⟨M, rfl⟩ h2)]
      · simp [h2] at hneg
      · exact Or.inl ⟨h1, h2⟩
    · simp [h1] at hneg
    · rcases lt_trichotomy f₂ 0 with h2 | h2 | h2
      · exact Or.inr ⟨h1, h2⟩
      · simp [h2] at hneg
      · linarith [mul_pos (pow_pos h1 (2 * M + 1)) (pow_pos h2 (2 * M + 1))]
  rcases hsigns with ⟨h1n, h2p⟩ | ⟨h1p, h2n⟩
  · exact case2_min_lt_ordered hW hμ₂_nn hμ₁_nn hμ₂_sum hμ₁_sum ha₂_mem ha₁_mem ha₂_ne ha₁_ne
      ha₂_ge ha₁_ge hv.symm θ (by rwa [abs_of_pos h2p] at hf₂)
      (by rw [abs_of_neg h1n] at hf₁; linarith)
  · exact case2_min_lt_ordered hW hμ₁_nn hμ₂_nn hμ₁_sum hμ₂_sum ha₁_mem ha₂_mem ha₁_ne ha₂_ne
      ha₁_ge ha₂_ge hv θ (by rwa [abs_of_pos h1p] at hf₁)
      (by rw [abs_of_neg h2n] at hf₂; linarith)

end TrigContradiction

section MainLowerBound

/-- Explicit polynomial upper and `2400`-lower bounds on `twoAdicM W` for `1 ≤ W`. -/
theorem twoAdicM_size_bounds {W : ℕ} (hW : 1 ≤ W) :
    2400 ≤ twoAdicM W ∧ (twoAdicM W : ℝ) ≤ 601 * (W : ℝ) ^ 3 * Real.log (100 * (W : ℝ)) := by
  have hW_r : (1 : ℝ) ≤ W := Nat.one_le_cast.mpr hW
  have hexp4 : Real.exp 4 < 100 := by
    calc Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_natCast_mul]; norm_num
      _ < (3 : ℝ) ^ 4 := pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9])
          (Real.exp_pos 1).le (by norm_num)
      _ < 100 := by norm_num
  have hlog4 : 4 < Real.log (100 * (W : ℝ)) := by
    rw [← Real.log_exp 4]; exact Real.log_lt_log (Real.exp_pos 4) (hexp4.trans_le (by nlinarith))
  have hM_ge : (2400 : ℝ) ≤ 600 * (W : ℝ) ^ 3 * Real.log (100 * (W : ℝ)) := by
    nlinarith [show (1 : ℝ) ≤ (W : ℝ) ^ 3 from one_le_pow₀ hW_r]
  have hM2400 : 2400 ≤ twoAdicM W := by
    unfold twoAdicM
    exact_mod_cast hM_ge.trans (Nat.le_ceil _)
  have hM_le : (twoAdicM W : ℝ) ≤ 601 * (W : ℝ) ^ 3 * Real.log (100 * (W : ℝ)) := by
    have hceil := Nat.ceil_lt_add_one
      (by positivity : 0 ≤ 600 * (W : ℝ) ^ 3 * Real.log (100 * (W : ℝ)))
    have h1 : 1 ≤ (W : ℝ) ^ 3 * Real.log (100 * (W : ℝ)) := by
      have : 1 ≤ (W : ℝ) ^ 3 := one_le_pow₀ hW_r; nlinarith
    change (Nat.ceil (600 * (W : ℝ) ^ 3 * Real.log (100 * (W : ℝ))) : ℝ) ≤ _
    linarith
  exact ⟨hM2400, hM_le⟩

private theorem twoAdicM_tail_lt {W : ℕ} (hW : 1 ≤ W) :
    let M := twoAdicM W
    Real.exp (-2 * (M : ℝ) * (twoAdicDelta W / (4 * (W : ℝ) ^ 2))) <
      1 / (12 * Real.pi * (W : ℝ) * Real.sqrt M) := by
  intro M
  have hW1 : (1 : ℝ) ≤ W := Nat.one_le_cast.mpr hW
  have hW_pos : (0 : ℝ) < W := Nat.cast_pos.mpr hW
  have hM2400 : 2400 ≤ M := (twoAdicM_size_bounds hW).1
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast Nat.lt_of_lt_of_le (by omega) hM2400
  have hM_le : (M : ℝ) ≤ 601 * (W : ℝ) ^ 3 * Real.log (100 * (W : ℝ)) :=
    (twoAdicM_size_bounds hW).2
  have hM_poly : (M : ℝ) ≤ 60100 * (W : ℝ) ^ 4 := by
    have hlog_ub : Real.log (100 * (W : ℝ)) ≤ 100 * (W : ℝ) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    calc (M : ℝ) ≤ 601 * (W : ℝ) ^ 3 * Real.log (100 * (W : ℝ)) := hM_le
      _ ≤ 601 * (W : ℝ) ^ 3 * (100 * (W : ℝ)) := by gcongr
      _ = 60100 * (W : ℝ) ^ 4 := by ring
  have hsq : 12 * Real.pi * (W : ℝ) * Real.sqrt M < (100 * (W : ℝ)) ^ 3 := by
    have hpi4 := Real.pi_lt_four
    have hsq_lt : (12 * Real.pi * (W : ℝ) * Real.sqrt M) ^ 2 < ((100 * (W : ℝ)) ^ 3) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
      calc (12 * Real.pi * (W : ℝ)) ^ 2 * (M : ℝ)
          ≤ (48 * (W : ℝ)) ^ 2 * (60100 * (W : ℝ) ^ 4) := by gcongr; nlinarith [Real.pi_pos]
        _ = 138470400 * (W : ℝ) ^ 6 := by ring
        _ < 1000000000000 * (W : ℝ) ^ 6 := by gcongr; norm_num
        _ = ((100 * (W : ℝ)) ^ 3) ^ 2 := by ring
    exact (sq_lt_sq₀ (by positivity) (by positivity)).mp hsq_lt
  have hδ_lb : 1 / (24 * (W : ℝ)) ≤ twoAdicDelta W := by
    rw [twoAdicDelta, one_div_le_one_div (by positivity) (by positivity)]; linarith
  have hexp_ge : 3 * Real.log (100 * (W : ℝ)) ≤
      2 * (M : ℝ) * (twoAdicDelta W / (4 * (W : ℝ) ^ 2)) := by
    have hM_lb : 600 * (W : ℝ) ^ 3 * Real.log (100 * (W : ℝ)) ≤ M := Nat.le_ceil _
    calc 3 * Real.log (100 * (W : ℝ)) ≤ (25 / 2 : ℝ) * Real.log (100 * (W : ℝ)) := by
          have : 0 ≤ Real.log (100 * (W : ℝ)) := Real.log_nonneg (by nlinarith)
          linarith
      _ = 2 * (600 * (W : ℝ) ^ 3 * Real.log (100 * (W : ℝ))) *
            (1 / (24 * (W : ℝ)) / (4 * (W : ℝ) ^ 2)) := by field_simp [hW_pos.ne']; ring
      _ ≤ 2 * (M : ℝ) * (twoAdicDelta W / (4 * (W : ℝ) ^ 2)) := by gcongr
  have hlog_inv : Real.exp (-2 * (M : ℝ) * (twoAdicDelta W / (4 * (W : ℝ) ^ 2))) ≤
      1 / (100 * (W : ℝ)) ^ 3 := by
    rw [show -2 * (M : ℝ) * (twoAdicDelta W / (4 * (W : ℝ) ^ 2)) =
        -(2 * (M : ℝ) * (twoAdicDelta W / (4 * (W : ℝ) ^ 2))) by ring,
      one_div, ← Real.exp_log (pow_pos (by positivity : 0 < 100 * (W : ℝ)) 3),
      ← Real.exp_neg, Real.exp_le_exp, Real.log_pow]
    linarith
  exact hlog_inv.trans_lt (one_div_lt_one_div_of_lt (by positivity) hsq)

private theorem bernoulli_central_lower {M : ℕ} (hM : 2 ≤ M) :
    (1 / 3 : ℝ) ≤ (1 - 1 / (8 * (M : ℝ))) ^ (4 * M + 2) := by
  have hM0 : (0 : ℝ) < M := by positivity
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have ha : -2 ≤ -(1 / (8 * (M : ℝ))) := by
    rw [neg_le_neg_iff, div_le_iff₀ (by positivity)]; linarith
  have hb := one_add_mul_le_pow ha (4 * M + 2)
  rw [← sub_eq_add_neg] at hb
  have hlin : (1 / 3 : ℝ) ≤ 1 + ((4 * M + 2 : ℕ) : ℝ) * -(1 / (8 * (M : ℝ))) := by
    push_cast
    have hcalc : 1 + (4 * (M : ℝ) + 2) * -(1 / (8 * (M : ℝ))) = 1 / 2 - 1 / (4 * (M : ℝ)) := by
      field_simp [hM0.ne']; ring
    have h14 : 1 / (4 * (M : ℝ)) ≤ 1 / 8 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  exact hlin.trans hb

private theorem neg_tail_ge_of_min_lt {M m₂ : ℕ} {f₁ f₂ ε₀ : ℝ}
    (hf₁ : |f₁| ≤ 1) (hf₂ : |f₂| ≤ 1) (hm₂ : 2 * M ≤ m₂) (hε₀ : ε₀ ≤ 1)
    (hmin : min |f₁| |f₂| < 1 - ε₀) :
    -Real.exp (-2 * (M : ℝ) * ε₀) ≤ f₁ ^ (2 * M + 1) * f₂ ^ m₂ := by
  have hprod : |f₁ ^ (2 * M + 1) * f₂ ^ m₂| ≤ (1 - ε₀) ^ (2 * M) := by
    rw [abs_mul, abs_pow, abs_pow]
    rcases min_cases |f₁| |f₂| with ⟨h1, _⟩ | ⟨h2, _⟩
    · calc |f₁| ^ (2 * M + 1) * |f₂| ^ m₂
          ≤ (1 - ε₀) ^ (2 * M) * 1 := mul_le_mul
            ((pow_le_pow_of_le_one (abs_nonneg _) hf₁ (by omega : 2 * M ≤ 2 * M + 1)).trans
              (pow_le_pow_left₀ (abs_nonneg _) (by linarith) _))
            (pow_le_one₀ (abs_nonneg _) hf₂) (by positivity) (by positivity)
        _ = (1 - ε₀) ^ (2 * M) := mul_one _
    · calc |f₁| ^ (2 * M + 1) * |f₂| ^ m₂
          ≤ 1 * (1 - ε₀) ^ (2 * M) := mul_le_mul (pow_le_one₀ (abs_nonneg _) hf₁)
            ((pow_le_pow_of_le_one (abs_nonneg _) hf₂ hm₂).trans
              (pow_le_pow_left₀ (abs_nonneg _) (by linarith) _))
            (by positivity) zero_le_one
        _ = (1 - ε₀) ^ (2 * M) := one_mul _
  have hexp := Real.one_sub_pow_le_exp (R := 2 * M) (c := 2 * (M : ℝ) * ε₀) hε₀
    (by push_cast; exact le_rfl)
  rw [show -(2 * (M : ℝ) * ε₀) = -2 * (M : ℝ) * ε₀ by ring] at hexp
  linarith [neg_abs_le (f₁ ^ (2 * M + 1) * f₂ ^ m₂), hprod.trans hexp]

private theorem central_pos_ge {W M m₂ : ℕ} (hW : 1 ≤ W) (hM : 2 ≤ M) (hm₂ : m₂ ≤ 2 * M + 1)
    {μ₁ μ₂ : ℤ → ℝ} (hμ₁_nn : ∀ a, 0 ≤ μ₁ a) (hμ₂_nn : ∀ b, 0 ≤ μ₂ b)
    (hμ₁_sum : ∑ a ∈ Icc (-(W : ℤ)) W, μ₁ a = 1)
    (hμ₂_sum : ∑ b ∈ Icc (-(W : ℤ)) W, μ₂ b = 1) {θ : ℝ}
    (hθ : |θ| ≤ 1 / (2 * (W : ℝ) * Real.sqrt M)) :
    (1 / 3 : ℝ) ≤ (∑ a ∈ Icc (-(W : ℤ)) W, μ₁ a * Real.cos (θ * (a : ℝ))) ^ (2 * M + 1) *
      (∑ b ∈ Icc (-(W : ℤ)) W, μ₂ b * Real.cos (θ * (b : ℝ))) ^ m₂ := by
  have hM_pos : (0 : ℝ) < M := by positivity
  have hW_pos : (0 : ℝ) < W := Nat.cast_pos.mpr hW
  let θ₀ := 1 / (2 * (W : ℝ) * Real.sqrt M)
  have hcos_pt {c : ℤ} (hc : c ∈ Icc (-(W : ℤ)) W) :
      1 - 1 / (8 * (M : ℝ)) ≤ Real.cos (θ * (c : ℝ)) := by
    have hc_abs : |(c : ℝ)| ≤ W := by rw [mem_Icc] at hc; exact_mod_cast abs_le.mpr hc
    have hsq : (θ * (c : ℝ)) ^ 2 / 2 ≤ 1 / (8 * (M : ℝ)) := by
      calc (θ * (c : ℝ)) ^ 2 / 2 = |θ * (c : ℝ)| ^ 2 / 2 := by rw [sq_abs]
        _ ≤ (θ₀ * (W : ℝ)) ^ 2 / 2 := by
            gcongr; rw [abs_mul]; exact mul_le_mul hθ hc_abs (abs_nonneg _) (by positivity)
        _ = 1 / (8 * (M : ℝ)) := by
            dsimp [θ₀]; rw [mul_pow, div_pow, mul_pow, mul_pow, one_pow, Real.sq_sqrt hM_pos.le]
            field_simp [hW_pos.ne', hM_pos.ne']; ring
    linarith [Real.one_sub_sq_div_two_le_cos (x := θ * (c : ℝ))]
  have hfb {μ : ℤ → ℝ} (hnn : ∀ c, 0 ≤ μ c) (hs : ∑ c ∈ Icc (-(W : ℤ)) W, μ c = 1) :
      1 - 1 / (8 * (M : ℝ)) ≤ ∑ c ∈ Icc (-(W : ℤ)) W, μ c * Real.cos (θ * (c : ℝ)) :=
    (by rw [← Finset.sum_mul, hs, one_mul] :
      1 - 1 / (8 * (M : ℝ)) = ∑ c ∈ Icc (-(W : ℤ)) W, μ c * (1 - 1 / (8 * (M : ℝ)))).trans_le
      (Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left (hcos_pt hc) (hnn c))
  have hbase_nn : 0 ≤ 1 - 1 / (8 * (M : ℝ)) := by
    rw [sub_nonneg, one_div]; exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ 8 * M))
  have hfb1 := hfb hμ₁_nn hμ₁_sum; have hfb2 := hfb hμ₂_nn hμ₂_sum
  have he1 := pow_le_pow_left₀ hbase_nn hfb1 (2 * M + 1)
  have he2 : (1 - 1 / (8 * (M : ℝ))) ^ (2 * M + 1) ≤
      (∑ b ∈ Icc (-(W : ℤ)) W, μ₂ b * Real.cos (θ * (b : ℝ))) ^ m₂ := by
    have hlt1 : 1 - 1 / (8 * (M : ℝ)) ≤ 1 := by linarith [show 0 < 1 / (8 * (M : ℝ)) by positivity]
    exact (pow_le_pow_of_le_one hbase_nn hlt1 hm₂).trans (pow_le_pow_left₀ hbase_nn hfb2 m₂)
  refine (bernoulli_central_lower hM).trans ?_
  rw [show 4 * M + 2 = (2 * M + 1) + (2 * M + 1) by omega, pow_add]
  exact mul_le_mul he1 he2 (by positivity) (pow_nonneg (hbase_nn.trans hfb1) _)

private theorem step_integral_eval {θ₀ E : ℝ} (hθ₀ : 0 < θ₀) (hθ₀_lt : θ₀ < Real.pi) :
    let g : ℝ → ℝ := fun θ => if |θ| < θ₀ then (1 / 3 : ℝ) else -E
    IntervalIntegrable g MeasureTheory.volume (-Real.pi) Real.pi ∧
      ∫ θ in (-Real.pi)..Real.pi, g θ = (2 * θ₀) / 3 - 2 * (Real.pi - θ₀) * E := by
  intro g
  have hL : Set.EqOn g (fun _ => -E) (Set.Ioo (-Real.pi) (-θ₀)) := fun θ hθ =>
    ite_eq_right_iff.mpr fun h => by linarith [neg_le_abs θ, hθ.2]
  have hM : Set.EqOn g (fun _ => (1 / 3 : ℝ)) (Set.Ioo (-θ₀) θ₀) := fun θ hθ =>
    ite_eq_left_iff.mpr fun h => absurd (abs_lt.mpr hθ) h
  have hR : Set.EqOn g (fun _ => -E) (Set.Ioo θ₀ Real.pi) := fun θ hθ =>
    ite_eq_right_iff.mpr fun h => by linarith [le_abs_self θ, hθ.1]
  have hiL : IntervalIntegrable g MeasureTheory.volume (-Real.pi) (-θ₀) :=
    (intervalIntegrable_const (c := -E)).congr_uIoo
      (by rw [Set.uIoo_of_le (by linarith)]; exact hL.symm)
  have hiM : IntervalIntegrable g MeasureTheory.volume (-θ₀) θ₀ :=
    (intervalIntegrable_const (c := (1 / 3 : ℝ))).congr_uIoo
      (by rw [Set.uIoo_of_le (by linarith)]; exact hM.symm)
  have hiR : IntervalIntegrable g MeasureTheory.volume θ₀ Real.pi :=
    (intervalIntegrable_const (c := -E)).congr_uIoo
      (by rw [Set.uIoo_of_le hθ₀_lt.le]; exact hR.symm)
  refine ⟨(hiL.trans hiM).trans hiR, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (hiL.trans hiM) hiR,
    ← intervalIntegral.integral_add_adjacent_intervals hiL hiM,
    intervalIntegral.integral_congr_Ioo_of_le (by linarith) hL,
    intervalIntegral.integral_congr_Ioo_of_le (by linarith) hM,
    intervalIntegral.integral_congr_Ioo_of_le hθ₀_lt.le hR]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring

private theorem step_combine_lower {W M : ℕ} (hW : 1 ≤ W) (hM : 2400 ≤ M) {E : ℝ}
    (hE_nonneg : 0 ≤ E) (hE_le : E ≤ 1 / (12 * Real.pi * (W : ℝ) * Real.sqrt M)) :
    let θ₀ : ℝ := 1 / (2 * (W : ℝ) * Real.sqrt M)
    θ₀ < Real.pi ∧
      1 / (12 * Real.pi * (W : ℝ) * Real.sqrt M) ≤
        (1 / (2 * Real.pi)) * ((2 * θ₀) / 3 - 2 * (Real.pi - θ₀) * E) := by
  intro θ₀
  have hM_pos : (0 : ℝ) < M := by positivity
  have hW_pos : (0 : ℝ) < W := Nat.cast_pos.mpr hW
  have hθ₀_pos : 0 < θ₀ := by positivity
  have hθ₀_lt : θ₀ < Real.pi := by
    have h1 : θ₀ ≤ 1 / 2 := by
      rw [one_div_le_one_div (by positivity) two_pos]
      have : (1 : ℝ) ≤ Real.sqrt M := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ M))
      nlinarith [show (1 : ℝ) ≤ W by exact_mod_cast hW]
    linarith [Real.two_le_pi]
  have hpi_sub : 2 * (Real.pi - θ₀) * E ≤ 2 * Real.pi * E := by gcongr; linarith
  have halg : (1 / (2 * Real.pi)) * ((2 * θ₀) / 3 - 2 * Real.pi * E) =
      1 / (6 * Real.pi * (W : ℝ) * Real.sqrt M) - E := by
    dsimp [θ₀]; field_simp [Real.pi_ne_zero, hW_pos.ne', hM_pos.ne']; ring
  have hsub : 1 / (12 * Real.pi * (W : ℝ) * Real.sqrt M) ≤
      1 / (6 * Real.pi * (W : ℝ) * Real.sqrt M) - E := by
    have : 1 / (12 * Real.pi * (W : ℝ) * Real.sqrt M) + E ≤
        1 / (6 * Real.pi * (W : ℝ) * Real.sqrt M) := by
      calc 1 / (12 * Real.pi * (W : ℝ) * Real.sqrt M) + E
          ≤ 1 / (12 * Real.pi * (W : ℝ) * Real.sqrt M) +
              1 / (12 * Real.pi * (W : ℝ) * Real.sqrt M) := by linarith
        _ = 1 / (6 * Real.pi * (W : ℝ) * Real.sqrt M) := by ring
    linarith
  refine ⟨hθ₀_lt, ?_⟩
  linarith [hsub, halg, show (1 / (2 * Real.pi)) * ((2 * θ₀) / 3 - 2 * Real.pi * E) ≤
    (1 / (2 * Real.pi)) * ((2 * θ₀) / 3 - 2 * (Real.pi - θ₀) * E) by gcongr]

/-- **Fourier `2`-adic collision lower bound**: for `W ≥ 1` and `m₂ ∈ {2M, 2M + 1}`, heavy
`2`-adic separation/matching at density `δ = 1 / (8 * (2 * W + 1))` yields
`Pr[Z = 0] ≥ 1 / (12 * π * W * √M)`. -/
theorem twoAdicCollisionProb_ge {W m₂ : ℕ} (hW : 1 ≤ W) {μ₁ μ₂ : ℤ → ℝ}
    (hμ₁_nn : ∀ a, 0 ≤ μ₁ a) (hμ₂_nn : ∀ b, 0 ≤ μ₂ b)
    (hμ₁_sum : ∑ a ∈ Icc (-(W : ℤ)) W, μ₁ a = 1)
    (hμ₂_sum : ∑ b ∈ Icc (-(W : ℤ)) W, μ₂ b = 1)
    (h2adic : ∃ a₁ ∈ Icc (-(W : ℤ)) W, ∃ a₂ ∈ Icc (-(W : ℤ)) W, a₁ ≠ 0 ∧ a₂ ≠ 0 ∧
      twoAdicDelta W ≤ μ₁ a₁ ∧ twoAdicDelta W ≤ μ₂ a₂ ∧
      ((m₂ = 2 * twoAdicM W ∧ a₂.natAbs.factorization 2 < a₁.natAbs.factorization 2) ∨
       (m₂ = 2 * twoAdicM W + 1 ∧ a₁.natAbs.factorization 2 = a₂.natAbs.factorization 2))) :
    1 / (12 * Real.pi * (W : ℝ) * Real.sqrt (twoAdicM W)) ≤
      twoAdicCollisionProb μ₁ μ₂ W (2 * twoAdicM W + 1) m₂ := by
  let M := twoAdicM W; let δ := twoAdicDelta W; let ε₀ := δ / (4 * (W : ℝ) ^ 2)
  have hM2400 := (twoAdicM_size_bounds hW).1
  have htail_lt := twoAdicM_tail_lt hW
  obtain ⟨a₁, ha₁_mem, a₂, ha₂_mem, ha₁_ne, ha₂_ne, ha₁_ge, ha₂_ge, hcond⟩ := h2adic
  let θ₀ : ℝ := 1 / (2 * (W : ℝ) * Real.sqrt M)
  let E : ℝ := Real.exp (-2 * (M : ℝ) * ε₀)
  obtain ⟨hθ₀_lt, hlow⟩ := step_combine_lower hW hM2400 (Real.exp_pos _).le htail_lt.le
  let f₁ (θ : ℝ) : ℝ := ∑ a ∈ Icc (-(W : ℤ)) W, μ₁ a * Real.cos (θ * (a : ℝ))
  let f₂ (θ : ℝ) : ℝ := ∑ b ∈ Icc (-(W : ℤ)) W, μ₂ b * Real.cos (θ * (b : ℝ))
  let I (θ : ℝ) : ℝ := f₁ θ ^ (2 * M + 1) * f₂ θ ^ m₂
  let g (θ : ℝ) : ℝ := if |θ| < θ₀ then (1 / 3 : ℝ) else -E
  have hf_le (θ : ℝ) : |f₁ θ| ≤ 1 ∧ |f₂ θ| ≤ 1 := by
    refine ⟨(abs_sum_le_sum_abs _ _).trans ?_, (abs_sum_le_sum_abs _ _).trans ?_⟩
    · exact (Finset.sum_le_sum fun a _ => by
        rw [abs_mul, abs_of_nonneg (hμ₁_nn a)]
        exact mul_le_of_le_one_right (hμ₁_nn a) (Real.abs_cos_le_one _)).trans_eq hμ₁_sum
    · exact (Finset.sum_le_sum fun b _ => by
        rw [abs_mul, abs_of_nonneg (hμ₂_nn b)]
        exact mul_le_of_le_one_right (hμ₂_nn b) (Real.abs_cos_le_one _)).trans_eq hμ₂_sum
  have hm₂_ge : 2 * M ≤ m₂ := by rcases hcond with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hm₂_le : m₂ ≤ 2 * M + 1 := by rcases hcond with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hε₀_le : ε₀ ≤ 1 := by
    have hW1 : (1 : ℝ) ≤ W := Nat.one_le_cast.mpr hW
    rw [show ε₀ = 1 / (32 * (W : ℝ) ^ 2 * (2 * W + 1)) by
      unfold ε₀ δ twoAdicDelta; field_simp; ring]
    exact div_le_one_of_le₀ (by nlinarith) (by positivity)
  have hg_le (θ : ℝ) : g θ ≤ I θ := by
    dsimp only [g]; split_ifs with h
    · exact central_pos_ge hW (by omega) hm₂_le hμ₁_nn hμ₂_nn hμ₁_sum hμ₂_sum h.le
    · by_cases hn : I θ < 0
      · have hmin : min |f₁ θ| |f₂ θ| < 1 - ε₀ := by
          rcases hcond with ⟨rfl, hv⟩ | ⟨rfl, hv⟩
          · exact case1_min_lt hW hμ₁_nn hμ₂_nn hμ₁_sum hμ₂_sum ha₁_mem ha₂_mem ha₁_ne ha₂_ne
              ha₁_ge ha₂_ge hv θ hn
          · exact case2_min_lt hW hμ₁_nn hμ₂_nn hμ₁_sum hμ₂_sum ha₁_mem ha₂_mem ha₁_ne ha₂_ne
              ha₁_ge ha₂_ge hv θ hn
        exact neg_tail_ge_of_min_lt (hf_le θ).1 (hf_le θ).2 hm₂_ge hε₀_le hmin
      · exact (neg_nonpos.mpr (Real.exp_pos _).le).trans (not_lt.mp hn)
  obtain ⟨hint_g, heval_g⟩ := step_integral_eval (by positivity) hθ₀_lt (E := E)
  have hint_I : IntervalIntegrable I MeasureTheory.volume (-Real.pi) Real.pi :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hmono := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) hint_g hint_I
    fun θ _ => hg_le θ
  rw [heval_g] at hmono; rw [twoAdicCollisionProb_eq_integral]
  exact hlow.trans (mul_le_mul_of_nonneg_left hmono (by positivity))

end MainLowerBound

end Cslib.Combinatorics
