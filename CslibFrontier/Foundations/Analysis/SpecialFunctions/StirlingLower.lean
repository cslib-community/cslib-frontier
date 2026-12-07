/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Continuous Robbins-Stirling and Riemann Zeta-Gamma Lower Bounds

This module establishes the continuous Robbins-Stirling lower bound for the real Gamma function
together with a companion lower bound for the product of the Riemann zeta function and Gamma
function on the real half-line `[1, ∞)`.

## Main declarations

* `Cslib.Analysis.SpecialFunctions.real_Gamma_stirling_lower`:
  `√(2π x) * (x / e)^x * exp(1 / (12 x + 1)) ≤ Γ(x + 1)` for all real `x ≥ 1`.
* `Cslib.Analysis.SpecialFunctions.zeta_gamma_factor_ge_one`:
  `2 * (p / e)^p ≤ Re(ζ(1 + p)) * (2 - 2^{-p}) * Γ(p + 1) / π` for all real `p ≥ 1`.

## Provenance and Scope

Follows Robbins (1955), equations (1)–(2) (H. Robbins, "A Remark on Stirling's Formula",
*Amer. Math. Monthly* 62(1), 1955, pp. 26–29), which prove the positive-integer factorial
estimate with the `exp(1 / (12 n + 1))` lower-bound factor. `real_Gamma_stirling_lower` is a
real-argument extension proved by applying the one-step inequality at `x + N` and passing to
the limit via the integer Stirling asymptotic. `zeta_gamma_factor_ge_one` is an original
auxiliary real-argument lower bound combining `real_Gamma_stirling_lower` with the odd-integer
Dirichlet series identity `Re(ζ(1 + p)) * (2 - 2^{-p}) = 2 ∑' k, (2k + 1)^{-(1 + p)}`.
-/

public section

namespace Cslib.Analysis.SpecialFunctions

open scoped BigOperators Real Topology
open Complex Filter Set

/-! ### 1. Continuous Stirling Lower Bound -/

/-- The ratio `Γ(x + 1) / (√(2π x) * (x / e)^x)` for real `x`. -/
private noncomputable def realStirlingRatio (x : ℝ) : ℝ :=
  Real.Gamma (x + 1) / (Real.sqrt (2 * π * x) * (x / Real.exp 1) ^ x)

private lemma realStirlingRatio_pos {x : ℝ} (hx : 0 < x) : 0 < realStirlingRatio x :=
  div_pos (Real.Gamma_pos_of_pos (by linarith)) (by positivity)

private lemma log_realStirlingRatio {x : ℝ} (hx : 0 < x) :
    Real.log (realStirlingRatio x) =
      Real.log (Real.Gamma (x + 1)) - Real.log (2 * π) / 2 - (x + 1 / 2) * Real.log x + x := by
  rw [realStirlingRatio, Real.log_div (Real.Gamma_pos_of_pos (by linarith)).ne' (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_sqrt (by positivity),
    Real.log_mul (by positivity) hx.ne', Real.log_rpow (by positivity),
    Real.log_div hx.ne' (Real.exp_pos 1).ne', Real.log_exp]
  ring

private lemma log_realStirlingRatio_step_diff {x : ℝ} (hx : 1 ≤ x) :
    1 / (12 * x + 1) - 1 / (12 * (x + 1) + 1) ≤
      Real.log (realStirlingRatio x) - Real.log (realStirlingRatio (x + 1)) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x + 1 := by linarith
  rw [log_realStirlingRatio hx0, log_realStirlingRatio hx1,
    Real.Gamma_add_one hx1.ne', Real.log_mul hx1.ne' (Real.Gamma_pos_of_pos hx1).ne']
  have hlog_eq : Real.log (Real.Gamma (x + 1)) - Real.log (2 * π) / 2 - (x + 1 / 2) * Real.log x +
      x - (Real.log (x + 1) + Real.log (Real.Gamma (x + 1)) - Real.log (2 * π) / 2 -
        (x + 1 + 1 / 2) * Real.log (x + 1) + (x + 1)) =
      (x + 1 / 2) * Real.log ((x + 1) / x) - 1 := by
    rw [Real.log_div hx1.ne' hx0.ne']
    ring
  rw [hlog_eq]
  let u : ℝ := 1 / (2 * x + 1)
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hlog_u : 2 * u + 2 / 3 * u ^ 3 ≤ Real.log ((x + 1) / x) := by
    have h := Real.sum_range_le_log_div hu0 hu1 2
    have hratio : (1 + u) / (1 - u) = (x + 1) / x := by
      dsimp [u]
      field_simp
      ring
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hratio] at h
    norm_num at h
    linarith
  have hstep1 : 1 / (3 * (2 * x + 1) ^ 2) ≤ (x + 1 / 2) * Real.log ((x + 1) / x) - 1 := by
    have hmul := mul_le_mul_of_nonneg_left hlog_u (by positivity : 0 ≤ x + 1 / 2)
    have hsimp : (x + 1 / 2) * (2 * u + 2 / 3 * u ^ 3) = 1 + 1 / (3 * (2 * x + 1) ^ 2) := by
      dsimp [u]
      field_simp
    linarith
  have hstep2 : 1 / (12 * x + 1) - 1 / (12 * (x + 1) + 1) ≤ 1 / (3 * (2 * x + 1) ^ 2) := by
    rw [div_sub_div _ _ (by linarith) (by linarith),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hx]
  exact hstep2.trans hstep1

private lemma log_realStirlingRatio_tail_ge {x : ℝ} (hx : 1 ≤ x) (N : ℕ) (hN : 2 ≤ N) :
    -(2 : ℝ) / ((⌊x⌋₊ + N : ℕ) : ℝ) ≤ Real.log (realStirlingRatio (x + N)) := by
  let M : ℕ := ⌊x⌋₊ + N
  let r : ℝ := x - (⌊x⌋₊ : ℝ)
  have hr0 : 0 ≤ r := sub_nonneg.mpr (Nat.floor_le (by linarith))
  have hr1 : r < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one x)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hy_eq : x + N = (M : ℝ) + r := by
    dsimp [M, r]
    push_cast
    ring
  have hy_pos : 0 < x + N := by linarith
  have hM_log_nn : 0 ≤ Real.log (realStirlingRatio M) := by
    refine Real.log_nonneg ?_
    rw [realStirlingRatio, one_le_div (by positivity), Real.Gamma_nat_eq_factorial,
      Real.rpow_natCast]
    exact Stirling.le_factorial_stirling M
  have hGamma_ge : Real.log (Real.Gamma (M + 1)) + r * Real.log (M : ℝ) ≤
      Real.log (Real.Gamma (x + N + 1)) := by
    rw [hy_eq]
    rcases hr0.eq_or_lt with hr_zero | hr_pos
    · rw [← hr_zero]; simp
    · have hfeq : ∀ {y : ℝ}, 0 < y → (Real.log ∘ Real.Gamma) (y + 1) =
          (Real.log ∘ Real.Gamma) y + Real.log y := fun {y} hy => by
        simp only [Function.comp_apply, Real.Gamma_add_one hy.ne',
          Real.log_mul hy.ne' (Real.Gamma_pos_of_pos hy).ne']
        ring
      have hconv := Real.BohrMollerup.f_add_nat_ge Real.convexOn_log_Gamma hfeq
        (by omega : 2 ≤ M + 1) hr_pos
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hconv
      simpa only [add_right_comm] using hconv
  have hlog_div : Real.log ((x + N) / M) ≤ r / M := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < (x + N) / M)
    have h2 : (x + N) / M - 1 = r / M := by
      rw [hy_eq]
      field_simp
      ring
    linarith
  have hdiff : Real.log (realStirlingRatio (x + N)) - Real.log (realStirlingRatio M) ≥
      r - (x + N + 1 / 2) * Real.log ((x + N) / M) := by
    rw [log_realStirlingRatio hy_pos, log_realStirlingRatio hM_pos,
      Real.log_div hy_pos.ne' hM_pos.ne', hy_eq]
    rw [hy_eq] at hGamma_ge
    linear_combination hGamma_ge
  have hmul : (x + N + 1 / 2) * Real.log ((x + N) / M) ≤ (x + N + 1 / 2) * (r / M) :=
    mul_le_mul_of_nonneg_left hlog_div (by positivity)
  have hrem : r - (x + N + 1 / 2) * (r / M) = -(r * (r + 1 / 2)) / M := by
    rw [hy_eq]
    field_simp
    ring
  have hdiv : -(2 : ℝ) / M ≤ -(r * (r + 1 / 2)) / M :=
    div_le_div_of_nonneg_right (by nlinarith only [hr0, hr1]) hM_pos.le
  linarith only [hM_log_nn, hdiff, hmul, hrem, hdiv]

/-- Continuous Stirling lower bound: for all real `x ≥ 1`,
`√(2π x) * (x / e)^x * exp(1 / (12x + 1)) ≤ Γ(x + 1)`. -/
theorem real_Gamma_stirling_lower {x : ℝ} (hx : 1 ≤ x) :
    Real.sqrt (2 * π * x) * (x / Real.exp 1) ^ x * Real.exp (1 / (12 * x + 1)) ≤
      Real.Gamma (x + 1) := by
  have hx0 : 0 < x := by linarith
  suffices hlog : 1 / (12 * x + 1) ≤ Real.log (realStirlingRatio x) by
    have hexp := (Real.le_log_iff_exp_le (realStirlingRatio_pos hx0)).mp hlog
    rw [realStirlingRatio, le_div_iff₀ (by positivity)] at hexp
    linarith
  have hanti : Antitone (fun N : ℕ =>
      Real.log (realStirlingRatio (x + N)) - 1 / (12 * (x + N) + 1)) :=
    antitone_nat_of_succ_le fun N => by
      have hstep := log_realStirlingRatio_step_diff (x := x + N) (by linarith)
      rw [Nat.cast_succ, ← add_assoc]
      linarith
  have htend : Tendsto (fun N : ℕ => -(2 : ℝ) / ((⌊x⌋₊ + N : ℕ) : ℝ) - 1 / (12 * (x + N) + 1))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => -(2 : ℝ) / ((⌊x⌋₊ + N : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop <| tendsto_natCast_atTop_atTop.comp
        ((tendsto_add_atTop_nat ⌊x⌋₊).congr fun _ => add_comm _ _)
    have h2 : Tendsto (fun N : ℕ => 1 / (12 * (x + (N : ℝ)) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop <|
        (((tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop).const_mul_atTop
          (by positivity : (0 : ℝ) < 12)).atTop_add tendsto_const_nhds)
    simpa only [sub_zero] using h1.sub h2
  have hle_event : ∀ᶠ N : ℕ in atTop,
      -(2 : ℝ) / ((⌊x⌋₊ + N : ℕ) : ℝ) - 1 / (12 * (x + N) + 1) ≤
        Real.log (realStirlingRatio x) - 1 / (12 * x + 1) :=
    eventually_atTop.mpr ⟨2, fun N hN =>
      (sub_le_sub_right (log_realStirlingRatio_tail_ge hx N hN) _).trans
        (by simpa only [Nat.cast_zero, add_zero] using hanti (Nat.zero_le N))⟩
  linarith [le_of_tendsto htend hle_event]

/-! ### 2. Lower Bound on `ζ(1 + p) * (2 - 2^{-p}) * Γ(p + 1) / π` -/

private lemma summable_nat_add_one_rpow_neg {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-s)) := by
  simpa using (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-s)) 1).mpr
    (Real.summable_nat_rpow.mpr (by linarith))

private lemma riemannZeta_re_of_one_lt {s : ℝ} (hs : 1 < s) :
    (riemannZeta (s : ℂ)).re = ∑' n : ℕ, ((n : ℝ) + 1) ^ (-s) := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hs)]
  have hterm (n : ℕ) :
      (1 : ℂ) / ((n : ℂ) + 1) ^ (s : ℂ) = ((((n : ℝ) + 1) ^ (-s) : ℝ) : ℂ) := by
    rw [one_div, ← Complex.cpow_neg, ← Complex.ofReal_natCast, ← Complex.ofReal_one,
      ← Complex.ofReal_add, ← Complex.ofReal_neg, Complex.ofReal_cpow (by positivity)]
  simp_rw [hterm, ← Complex.ofReal_tsum, Complex.ofReal_re]

/-- Euler 2-factor identity: `Re(ζ(1 + p)) * (2 - 2^{-p}) = 2 ∑' k, (2k + 1)^{-(1 + p)}`. -/
private lemma riemannZeta_re_mul_two_sub_rpow {p : ℝ} (hp : 0 < p) :
    (riemannZeta ((1 + p : ℝ) : ℂ)).re * (2 - (2 : ℝ) ^ (-p)) =
      2 * ∑' k : ℕ, (2 * (k : ℝ) + 1) ^ (-(1 + p)) := by
  have h1p : 1 < 1 + p := by linarith
  rw [riemannZeta_re_of_one_lt h1p]
  let f : ℕ → ℝ := fun n => ((n : ℝ) + 1) ^ (-(1 + p))
  have hf : Summable f := summable_nat_add_one_rpow_neg h1p
  have he : Summable (fun k => f (2 * k)) := hf.comp_injective fun _ _ h => by omega
  have ho : Summable (fun k => f (2 * k + 1)) := hf.comp_injective fun _ _ h => by omega
  have hsplit := tsum_even_add_odd he ho
  have hodd_terms : (∑' k : ℕ, f (2 * k + 1)) = (2 : ℝ) ^ (-(1 + p)) * ∑' k : ℕ, f k := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    dsimp [f]
    rw [show (((2 * k + 1 : ℕ) : ℝ) + 1) = 2 * ((k : ℝ) + 1) by push_cast; ring,
      Real.mul_rpow (by positivity) (by positivity)]
  have h2pow : (2 : ℝ) * (2 : ℝ) ^ (-(1 + p)) = (2 : ℝ) ^ (-p) := by
    rw [mul_comm, ← Real.rpow_add_one two_pos.ne']
    congr 1
    ring
  have heven_eq : (∑' k : ℕ, f (2 * k)) = ∑' k : ℕ, (2 * (k : ℝ) + 1) ^ (-(1 + p)) := by
    refine tsum_congr fun k => ?_
    simp only [f, Nat.cast_mul, Nat.cast_ofNat]
  rw [hodd_terms, heven_eq] at hsplit
  have hsub : (∑' n : ℕ, f n) - (2 : ℝ) ^ (-(1 + p)) * ∑' n : ℕ, f n =
      ∑' k : ℕ, (2 * (k : ℝ) + 1) ^ (-(1 + p)) := sub_eq_of_eq_add hsplit.symm
  change (∑' n : ℕ, f n) * (2 - (2 : ℝ) ^ (-p)) = _
  rw [← h2pow, ← hsub]
  ring

private lemma zeta_gamma_factor_ge_one_of_sq {p : ℝ} (hp : 1 ≤ p)
    (hZ_nn : 0 ≤ (riemannZeta ((1 + p : ℝ) : ℂ)).re * (2 - (2 : ℝ) ^ (-p)))
    (hsq : 2 * π ≤ p * ((riemannZeta ((1 + p : ℝ) : ℂ)).re * (2 - (2 : ℝ) ^ (-p)) *
      Real.exp (1 / (12 * p + 1))) ^ 2) :
    2 * (p / Real.exp 1) ^ p ≤
      (riemannZeta ((1 + p : ℝ) : ℂ)).re * (2 - (2 : ℝ) ^ (-p)) * Real.Gamma (p + 1) / π := by
  set Z := (riemannZeta ((1 + p : ℝ) : ℂ)).re * (2 - (2 : ℝ) ^ (-p))
  set E := Real.exp (1 / (12 * p + 1))
  have h2pi_le : 2 * π ≤ Z * Real.sqrt (2 * π * p) * E := by
    have hsq' : (2 * π) ^ 2 ≤ (Z * Real.sqrt (2 * π * p) * E) ^ 2 := by
      simp only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * π * p)]
      nlinarith only [hsq, Real.pi_pos]
    have hnn : 0 ≤ Z * Real.sqrt (2 * π * p) * E := by positivity
    nlinarith only [hsq', hnn, Real.pi_pos]
  rw [le_div_iff₀ Real.pi_pos]
  calc 2 * (p / Real.exp 1) ^ p * π
      = (2 * π) * (p / Real.exp 1) ^ p := by ring
    _ ≤ (Z * Real.sqrt (2 * π * p) * E) * (p / Real.exp 1) ^ p := by gcongr
    _ = Z * (Real.sqrt (2 * π * p) * (p / Real.exp 1) ^ p * E) := by ring
    _ ≤ Z * Real.Gamma (p + 1) := by
      gcongr
      exact real_Gamma_stirling_lower hp

/-- For every real `p ≥ 1`,
`2 * (p / e)^p ≤ Re(ζ(1 + p)) * (2 - 2^{-p}) * Γ(p + 1) / π`. -/
theorem zeta_gamma_factor_ge_one {p : ℝ} (hp : 1 ≤ p) :
    2 * (p / Real.exp 1) ^ p ≤
      (riemannZeta ((1 + p : ℝ) : ℂ)).re * (2 - 2 ^ (-p)) * Real.Gamma (p + 1) / π := by
  set Z := (riemannZeta ((1 + p : ℝ) : ℂ)).re * (2 - (2 : ℝ) ^ (-p))
  set E := Real.exp (1 / (12 * p + 1))
  have h1p : 1 < 1 + p := by linarith
  have hZ_eq : Z = 2 * ∑' k : ℕ, (2 * (k : ℝ) + 1) ^ (-(1 + p)) :=
    riemannZeta_re_mul_two_sub_rpow (by linarith)
  have hsumm_odd : Summable (fun k : ℕ => (2 * (k : ℝ) + 1) ^ (-(1 + p))) := by
    simpa only [Function.comp_def, Nat.cast_mul, Nat.cast_ofNat] using
      (summable_nat_add_one_rpow_neg h1p).comp_injective (mul_right_injective₀ two_ne_zero)
  have hodd_nn : ∀ k : ℕ, 0 ≤ (2 * (k : ℝ) + 1) ^ (-(1 + p)) := fun _ => by positivity
  have hZ_ge2 : 2 ≤ Z := by
    have h0 := hsumm_odd.le_tsum 0 (fun k _ => hodd_nn k)
    simp only [Nat.cast_zero, mul_zero, zero_add, Real.one_rpow] at h0
    linarith only [hZ_eq, h0]
  refine zeta_gamma_factor_ge_one_of_sq hp (by linarith only [hZ_ge2]) ?_
  refine (show 2 * π ≤ 2 * (3.1416 : ℝ) by linarith only [Real.pi_lt_d4]).trans ?_
  by_cases h11 : p ≤ 11 / 7
  · set t : ℝ := p - 1
    have ht0 : 0 ≤ t := by linarith only [hp]
    have ht1 : t ≤ 4 / 7 := by linarith only [h11]
    have hsum4 : 2 * (1 + (3 : ℝ) ^ (-(1 + p)) + (5 : ℝ) ^ (-(1 + p)) + (7 : ℝ) ^ (-(1 + p))) ≤
        Z := by
      have h := hsumm_odd.sum_le_tsum (Finset.range 4) (fun k _ => hodd_nn k)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
        Nat.cast_one, Nat.cast_ofNat, mul_zero, mul_one, Real.one_rpow] at h
      rw [show (2 : ℝ) + 1 = 3 by norm_num, show (2 : ℝ) * 2 + 1 = 5 by norm_num,
        show (2 : ℝ) * 3 + 1 = 7 by norm_num] at h
      linarith only [hZ_eq, h]
    have h7_exp : (7 : ℝ) ≤ Real.exp 2 := by
      have h := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 2) 5
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial] at h
      norm_num at h
      exact h
    have hrpow_lb : ∀ {a : ℝ}, 0 < a → a ≤ 7 → (1 - 2 * t) / a ^ 2 ≤ a ^ (-(1 + p)) := by
      intro a ha ha7
      have hlog : Real.log a ≤ 2 := (Real.log_le_iff_le_exp ha).mpr (ha7.trans h7_exp)
      have h1 : 1 - 2 * t ≤ a ^ (-t) := by
        have hlt : Real.log a * t ≤ 2 * t := mul_le_mul_of_nonneg_right hlog ht0
        rw [Real.rpow_def_of_pos ha]
        calc 1 - 2 * t ≤ -(Real.log a * t) + 1 := by linarith only [hlt]
          _ ≤ Real.exp (-(Real.log a * t)) := Real.add_one_le_exp _
          _ = Real.exp (Real.log a * -t) := by ring_nf
      have hsplit : a ^ (-(1 + p)) = a ^ (-t) / a ^ 2 := by
        rw [div_eq_mul_inv, ← Real.rpow_natCast, ← Real.rpow_neg ha.le, ← Real.rpow_add ha]
        congr 1
        dsimp [t]
        ring
      rw [hsplit]
      exact div_le_div_of_nonneg_right h1 (by positivity)
    have hZ_lin : 2 * (1 + (1 / 9 + 1 / 25 + 1 / 49) * (1 - 2 * t)) ≤ Z := by
      have h3 := hrpow_lb (a := 3) (by positivity) (by norm_num)
      have h5 := hrpow_lb (a := 5) (by positivity) (by norm_num)
      have h7 := hrpow_lb (a := 7) (by positivity) le_rfl
      linarith only [hsum4, h3, h5, h7]
    have hE_lin : (182 - 12 * t) / 169 ≤ E := by
      have hfrac : (13 - 12 * t) / 169 ≤ 1 / (12 * p + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by linarith only [hp])]
        have hid : (13 - 12 * t) * (12 * p + 1) = 169 - 144 * t ^ 2 := by
          dsimp [t]
          ring
        linarith only [hid, sq_nonneg t]
      linarith only [hfrac, Real.add_one_le_exp (1 / (12 * p + 1))]
    have hZE : 63 / 25 - 91 / 100 * t ≤ Z * E := by
      have hpoly : 63 / 25 - 91 / 100 * t ≤
          2 * (1 + (1 / 9 + 1 / 25 + 1 / 49) * (1 - 2 * t)) * ((182 - 12 * t) / 169) := by
        nlinarith only [ht0, sq_nonneg t]
      exact hpoly.trans
        (mul_le_mul hZ_lin hE_lin (by linarith only [ht1]) (by linarith only [hZ_ge2]))
    have hcub : 2 * (3.1416 : ℝ) ≤ p * (63 / 25 - 91 / 100 * t) ^ 2 := by
      have hrem : 0 ≤ t * (4 / 7 - t) *
          (2 * (63 / 25) * (91 / 100) - (91 / 100) ^ 2 * (11 / 7 + t)) :=
        mul_nonneg (mul_nonneg ht0 (by linarith only [ht1])) (by linarith only [ht1])
      have hid : p * (63 / 25 - 91 / 100 * t) ^ 2 =
          (1 - 7 / 4 * t) * (63 / 25) ^ 2 + (7 / 4 * t) * (44 / 7) +
            t * (4 / 7 - t) *
              (2 * (63 / 25) * (91 / 100) - (91 / 100) ^ 2 * (11 / 7 + t)) := by
        dsimp [t]
        ring
      linarith only [ht0, ht1, hrem, hid]
    exact hcub.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith only [ht1]) hZE 2) (by linarith only [hp]))
  · have hZE : 2 ≤ Z * E :=
      (mul_one (2 : ℝ)).symm.le.trans (mul_le_mul hZ_ge2
        (Real.one_le_exp (by positivity)) zero_le_one (by linarith only [hZ_ge2]))
    have hsq : 4 ≤ (Z * E) ^ 2 :=
      (by norm_num : (4 : ℝ) = 2 ^ 2).le.trans (pow_le_pow_left₀ zero_le_two hZE 2)
    exact (by norm_num : 2 * (3.1416 : ℝ) ≤ 11 / 7 * 4).trans
      (mul_le_mul (le_of_not_ge h11) hsq (by positivity) (by linarith only [hp]))

end Cslib.Analysis.SpecialFunctions
