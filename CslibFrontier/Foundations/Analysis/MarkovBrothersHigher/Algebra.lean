/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Higher-order Markov brothers' inequality: interior algebraic estimate

This module proves the elementary calculus, Stirling, and factorial inequality used in the
interior region of the higher-order Markov brothers' inequality: for all `d ≥ 5` and
`2 ≤ k ≤ d - 3`, the discrete Cauchy bound on the Bernstein ellipse `R = √((d + k) / (d - k))`
combined with the Sturm lower bound on `√(1 - γ_{max}²)` is bounded above by `T_d^{(k)}(1)`.

## Main results

* `Cslib.Analysis.MarkovBrothersHigher.interior_markov_algebra_bound`
-/

public section

namespace Cslib.Analysis.MarkovBrothersHigher

open Finset Polynomial Real

/-! ### Elementary logarithm, Stirling, and concavity bounds -/

/-- `log (1 + t) ≤ t - t² / 2 + t³ / 3` for all `0 ≤ t`. -/
private theorem log_one_add_le_cubic {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t) ≤ t - t ^ 2 / 2 + t ^ 3 / 3 := by
  let g : ℝ → ℝ := fun u ↦ u - u ^ 2 / 2 + u ^ 3 / 3 - Real.log (1 + u)
  have hg_deriv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt g (u ^ 3 / (1 + u)) u := by
    intro u hu
    have h1u : 0 < 1 + u := by linarith [Set.mem_Ici.mp hu]
    have hpoly : HasDerivAt (fun x ↦ x - x ^ 2 / 2 + x ^ 3 / 3) (1 - u + u ^ 2) u := by
      have h1 := hasDerivAt_id' u
      have h2 := (hasDerivAt_pow 2 u).div_const 2
      have h3 := (hasDerivAt_pow 3 u).div_const 3
      convert (h1.fun_sub h2).fun_add h3 using 1
      norm_num
    have hlog : HasDerivAt (fun x ↦ Real.log (1 + x)) (1 / (1 + u)) u := by
      simpa using ((hasDerivAt_id' u).const_add 1).log h1u.ne'
    convert hpoly.fun_sub hlog using 1
    field_simp [h1u.ne']
    ring
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun u hu ↦ (hg_deriv u hu).continuousAt.continuousWithinAt
    · exact fun u hu ↦ (hg_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu0 : 0 ≤ u := interior_subset hu
      rw [(hg_deriv u hu0).deriv]
      exact div_nonneg (pow_nonneg hu0 3) (by linarith)
  have hge := hg_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have hg0 : g 0 = 0 := by norm_num [g]
  rw [hg0] at hge
  dsimp only [g] at hge
  linarith

/-- `log (1 + t) ≥ t - t² / 2` for all `0 ≤ t`. -/
private theorem sub_sq_div_two_le_log_one_add {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 2 / 2 ≤ Real.log (1 + t) := by
  let g : ℝ → ℝ := fun u ↦ Real.log (1 + u) - (u - u ^ 2 / 2)
  have hg_deriv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt g (u ^ 2 / (1 + u)) u := by
    intro u hu
    have h1u : 0 < 1 + u := by linarith [Set.mem_Ici.mp hu]
    have hlog : HasDerivAt (fun x ↦ Real.log (1 + x)) (1 / (1 + u)) u := by
      simpa using ((hasDerivAt_id' u).const_add 1).log h1u.ne'
    have hpoly : HasDerivAt (fun x ↦ x - x ^ 2 / 2) (1 - u) u := by
      convert (hasDerivAt_id' u).fun_sub ((hasDerivAt_pow 2 u).div_const 2) using 1
      norm_num
    convert hlog.fun_sub hpoly using 1
    field_simp [h1u.ne']
    ring
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun u hu ↦ (hg_deriv u hu).continuousAt.continuousWithinAt
    · exact fun u hu ↦ (hg_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu0 : 0 ≤ u := interior_subset hu
      rw [(hg_deriv u hu0).deriv]
      exact div_nonneg (sq_nonneg u) (by linarith)
  have hge := hg_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have hg0 : g 0 = 0 := by norm_num [g]
  rw [hg0] at hge
  dsimp only [g] at hge
  linarith

/-- `1 / (n + 1/2) ≤ log ((n + 1) / n)` for `1 ≤ n`. -/
private theorem inv_add_half_le_log_succ_div {n : ℕ} (hn : 1 ≤ n) :
    1 / ((n : ℝ) + 1 / 2) ≤ Real.log (((n : ℝ) + 1) / (n : ℝ)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set u : ℝ := 1 / (2 * (n : ℝ) + 1)
  have hu0 : 0 < u := by positivity
  have hu1 : u < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hratio : ((n : ℝ) + 1) / (n : ℝ) = (1 + u) / (1 - u) := by
    simp only [u]; field_simp [hnR.ne', (by positivity : (2 * (n : ℝ) + 1) ≠ 0)]; ring
  have h1 : 2 * u ≤ Real.log ((1 + u) / (1 - u)) := by
    let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - Real.log (1 - t) - 2 * t
    have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt g (2 * t ^ 2 / (1 - t ^ 2)) t := by
      intro t ht
      have h1t : 0 < 1 + t := by linarith [ht.1]
      have h2t : 0 < 1 - t := by linarith [ht.2]
      have hd1 : HasDerivAt (fun x ↦ Real.log (1 + x)) (1 / (1 + t)) t := by
        simpa using ((hasDerivAt_id' t).const_add 1).log h1t.ne'
      have hd2 : HasDerivAt (fun x ↦ Real.log (1 - x)) (-1 / (1 - t)) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).log h2t.ne'
      have hd3 : HasDerivAt (fun x ↦ 2 * x) 2 t := by simpa using (hasDerivAt_id' t).const_mul 2
      convert (hd1.fun_sub hd2).fun_sub hd3 using 1
      have h1t2 : 1 - t ^ 2 ≠ 0 := by nlinarith
      field_simp [h1t.ne', h2t.ne', h1t2]
      ring
    have hg_mono : MonotoneOn g (Set.Icc 0 u) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      · exact fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt
      · exact fun t ht ↦ (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' := interior_subset ht
        rw [(hg_deriv t ht').deriv]
        exact div_nonneg (by positivity) (by nlinarith [ht'.1, ht'.2])
    have hge := hg_mono ⟨le_rfl, hu0.le⟩ ⟨hu0.le, le_rfl⟩ hu0.le
    have hg0 : g 0 = 0 := by norm_num [g]
    rw [hg0] at hge
    dsimp only [g] at hge
    rw [Real.log_div (by linarith) (by linarith)]
    linarith
  rw [hratio]
  have h2u : 1 / ((n : ℝ) + 1 / 2) = 2 * u := by
    simp only [u]; field_simp [(by positivity : (n : ℝ) + 1 / 2 ≠ 0)]
  linarith

/-- Upper Stirling bound for `n ≥ 4`:
`log (n!) ≤ log (3 e⁴ / 64) + (n + 1/2) log n - n`. -/
private theorem log_factorial_le_stirling {n : ℕ} (hn : 4 ≤ n) :
    Real.log (n.factorial : ℝ) ≤
      Real.log (3 * Real.exp 4 / 64) + ((n : ℝ) + 1 / 2) * Real.log (n : ℝ) - (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h24 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [h24, Real.log_div (by positivity) (by norm_num),
      Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have h64 : Real.log (64 : ℝ) = 6 * Real.log 2 := by
      rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]; norm_num
    have h24_log : Real.log (24 : ℝ) = Real.log 3 + 3 * Real.log 2 := by
      rw [show (24 : ℝ) = 3 * 2 ^ 3 by norm_num, Real.log_mul (by norm_num) (by positivity),
        Real.log_pow]; norm_num
    push_cast
    rw [h24_log, h64, h4]
    linarith
  | succ m hm ih =>
    have hm1 : 1 ≤ m := by omega
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm1
    have hfac : (((m + 1).factorial : ℕ) : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hstep := inv_add_half_le_log_succ_div hm1
    have hmul : (1 : ℝ) ≤ ((m : ℝ) + 1 / 2) * Real.log (((m : ℝ) + 1) / (m : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hstep (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1 / 2)
      rwa [mul_one_div_cancel (by positivity : (m : ℝ) + 1 / 2 ≠ 0)] at this
    rw [Real.log_div (by positivity) hmR.ne'] at hmul
    rw [hfac, Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]
    push_cast
    linarith

/-- Half-shift lower bound on factorial ratios for `3 ≤ a ≤ b`:
`log (b! / a!) ≥ (1/2) log ((b + 1/2) / (a + 1/2)) + b log b - a log a - (b - a)`. -/
private theorem log_factorial_div_ge_halfShift {a b : ℕ} (ha : 3 ≤ a) (hab : a ≤ b) :
    (1 / 2 : ℝ) * Real.log (((b : ℝ) + 1 / 2) / ((a : ℝ) + 1 / 2)) +
      (b : ℝ) * Real.log (b : ℝ) - (a : ℝ) * Real.log (a : ℝ) - ((b : ℝ) - (a : ℝ)) ≤
      Real.log ((b.factorial : ℝ) / (a.factorial : ℝ)) := by
  induction b, hab using Nat.le_induction with
  | base =>
    have ha_fac : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    rw [div_self (by positivity : (a : ℝ) + 1 / 2 ≠ 0), div_self ha_fac, Real.log_one]
    linarith
  | succ n hna ih =>
    have hn3 : 3 ≤ n := ha.trans hna
    have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have hn_pos : (0 : ℝ) < n := by linarith
    have hlog1 : Real.log (1 + 1 / (n : ℝ)) ≤ 1 / (n : ℝ) - (1 / (n : ℝ)) ^ 2 / 2 +
        (1 / (n : ℝ)) ^ 3 / 3 := log_one_add_le_cubic (by positivity)
    have hlog2 : Real.log (1 + 2 / (2 * (n : ℝ) + 1)) ≤
        2 / (2 * (n : ℝ) + 1) - (2 / (2 * (n : ℝ) + 1)) ^ 2 / 2 +
        (2 / (2 * (n : ℝ) + 1)) ^ 3 / 3 := log_one_add_le_cubic (by positivity)
    have hstep_alg : (n : ℝ) * (1 / (n : ℝ) - (1 / (n : ℝ)) ^ 2 / 2 + (1 / (n : ℝ)) ^ 3 / 3) +
        (1 / 2 : ℝ) * (2 / (2 * (n : ℝ) + 1) - (2 / (2 * (n : ℝ) + 1)) ^ 2 / 2 +
          (2 / (2 * (n : ℝ) + 1)) ^ 3 / 3) ≤ 1 := by
      have hdiff : 1 - ((n : ℝ) * (1 / (n : ℝ) - (1 / (n : ℝ)) ^ 2 / 2 + (1 / (n : ℝ)) ^ 3 / 3) +
          (1 / 2 : ℝ) * (2 / (2 * (n : ℝ) + 1) - (2 / (2 * (n : ℝ) + 1)) ^ 2 / 2 +
            (2 / (2 * (n : ℝ) + 1)) ^ 3 / 3)) =
          (((n : ℝ) - 3) * (8 * (n : ℝ) ^ 2 + 10 * (n : ℝ) + 21) + 61) /
            (6 * (n : ℝ) ^ 2 * (2 * (n : ℝ) + 1) ^ 3) := by
        field_simp [hn_pos.ne', (by positivity : 2 * (n : ℝ) + 1 ≠ 0)]
        ring
      have hnum_nn : 0 ≤ ((n : ℝ) - 3) * (8 * (n : ℝ) ^ 2 + 10 * (n : ℝ) + 21) + 61 := by
        have h1 : 0 ≤ (n : ℝ) - 3 := by linarith
        have h2 : 0 ≤ 8 * (n : ℝ) ^ 2 + 10 * (n : ℝ) + 21 := by positivity
        nlinarith
      have hge0 : 0 ≤ 1 - ((n : ℝ) * (1 / (n : ℝ) - (1 / (n : ℝ)) ^ 2 / 2 + (1 / (n : ℝ)) ^ 3 / 3) +
          (1 / 2 : ℝ) * (2 / (2 * (n : ℝ) + 1) - (2 / (2 * (n : ℝ) + 1)) ^ 2 / 2 +
            (2 / (2 * (n : ℝ) + 1)) ^ 3 / 3)) := by
        rw [hdiff]
        exact div_nonneg hnum_nn (by positivity)
      linarith
    have hstep : (n : ℝ) * Real.log (((n : ℝ) + 1) / (n : ℝ)) +
        (1 / 2 : ℝ) * Real.log (((n : ℝ) + 1 + 1 / 2) / ((n : ℝ) + 1 / 2)) ≤ 1 := by
      have heq1 : ((n : ℝ) + 1) / (n : ℝ) = 1 + 1 / (n : ℝ) := by field_simp [hn_pos.ne']
      have heq2 : ((n : ℝ) + 1 + 1 / 2) / ((n : ℝ) + 1 / 2) = 1 + 2 / (2 * (n : ℝ) + 1) := by
        field_simp [(by positivity : (n : ℝ) + 1 / 2 ≠ 0), (by positivity : 2 * (n : ℝ) + 1 ≠ 0)]
        ring
      rw [heq1, heq2]
      nlinarith
    have hfac : (((n + 1).factorial : ℕ) : ℝ) / (a.factorial : ℝ) =
        ((n : ℝ) + 1) * ((n.factorial : ℝ) / (a.factorial : ℝ)) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have ha_fac : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    have hn_fac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [hfac, Real.log_mul (by positivity) (div_ne_zero hn_fac ha_fac)]
    have hlog_split1 : Real.log (((n : ℝ) + 1 + 1 / 2) / ((a : ℝ) + 1 / 2)) =
        Real.log (((n : ℝ) + 1 + 1 / 2) / ((n : ℝ) + 1 / 2)) +
        Real.log (((n : ℝ) + 1 / 2) / ((a : ℝ) + 1 / 2)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      field_simp [(by positivity : (n : ℝ) + 1 / 2 ≠ 0), (by positivity : (a : ℝ) + 1 / 2 ≠ 0)]
    have hlog_split2 : Real.log (((n : ℝ) + 1) / (n : ℝ)) =
        Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) := Real.log_div (by positivity) hn_pos.ne'
    push_cast
    rw [hlog_split1]
    rw [hlog_split2] at hstep
    linarith

/-- `(1 - t) * log (1 - t) ≥ -t` for `t ∈ [0, 1)`. -/
private theorem neg_le_one_sub_mul_log_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    -t ≤ (1 - t) * Real.log (1 - t) := by
  let g : ℝ → ℝ := fun u ↦ (1 - u) * Real.log (1 - u) + u
  have hg_deriv : ∀ u ∈ Set.Icc (0 : ℝ) t, HasDerivAt g (-Real.log (1 - u)) u := by
    intro u hu
    have h1u : 0 < 1 - u := by linarith [hu.2]
    have hd1 : HasDerivAt (fun x ↦ 1 - x) (-1) u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)
    have hd2 : HasDerivAt (fun x ↦ Real.log (1 - x)) (-1 / (1 - u)) u := by
      simpa using hd1.log h1u.ne'
    have hprod := hd1.fun_mul hd2
    have hadd := hprod.fun_add (hasDerivAt_id' u)
    convert hadd using 1
    field_simp [h1u.ne']
    ring
  have hg_mono : MonotoneOn g (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · exact fun u hu ↦ (hg_deriv u hu).continuousAt.continuousWithinAt
    · exact fun u hu ↦ (hg_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu' := interior_subset hu
      rw [(hg_deriv u hu').deriv]
      have hle1 : 1 - u ≤ 1 := by linarith [hu'.1]
      have hpos : 0 < 1 - u := by linarith [hu'.2]
      linarith [Real.log_nonpos hpos.le hle1]
  have hge := hg_mono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  have hg0 : g 0 = 0 := by norm_num [g]
  rw [hg0] at hge
  dsimp only [g] at hge
  linarith

/-- Concavity secant lower bound for `φ(u) = (1 + u) log (1 + u) - (1 - u) log (1 - u) - 2 u log 2`
on `[0, u₀]` for any `0 < u₀ < 1`: `φ(u) ≥ (φ(u₀) / u₀) * u`. -/
private theorem phi_ge_secant {u u₀ : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ u₀) (hu₀_pos : 0 < u₀)
    (hu₀_lt : u₀ < 1) :
    (((1 + u₀) * Real.log (1 + u₀) - (1 - u₀) * Real.log (1 - u₀) - 2 * u₀ * Real.log 2) / u₀) *
        u ≤
      (1 + u) * Real.log (1 + u) - (1 - u) * Real.log (1 - u) - 2 * u * Real.log 2 := by
  let φ : ℝ → ℝ :=
    fun t ↦ (1 + t) * Real.log (1 + t) - (1 - t) * Real.log (1 - t) - 2 * t * Real.log 2
  let φ' : ℝ → ℝ := fun t ↦ Real.log (1 + t) + Real.log (1 - t) + 2 - 2 * Real.log 2
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) u₀, HasDerivAt φ (φ' t) t := by
    intro t ht
    have h1t : 0 < 1 + t := by linarith [ht.1]
    have h2t : 0 < 1 - t := by linarith [ht.2]
    have hd1 : HasDerivAt (fun x ↦ (1 + x) * Real.log (1 + x)) (Real.log (1 + t) + 1) t := by
      have hlin : HasDerivAt (fun x ↦ 1 + x) 1 t := by simpa using (hasDerivAt_id' t).const_add 1
      have hlog : HasDerivAt (fun x ↦ Real.log (1 + x)) (1 / (1 + t)) t := by
        simpa using hlin.log h1t.ne'
      convert hlin.fun_mul hlog using 1
      field_simp [h1t.ne']
    have hd2 : HasDerivAt (fun x ↦ (1 - x) * Real.log (1 - x)) (-Real.log (1 - t) - 1) t := by
      have hlin : HasDerivAt (fun x ↦ 1 - x) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
      have hlog : HasDerivAt (fun x ↦ Real.log (1 - x)) (-1 / (1 - t)) t := by
        simpa using hlin.log h2t.ne'
      convert hlin.fun_mul hlog using 1
      field_simp [h2t.ne']
      ring
    have hd3 : HasDerivAt (fun x ↦ 2 * x * Real.log 2) (2 * Real.log 2) t := by
      have := ((hasDerivAt_id' t).const_mul (2 : ℝ)).mul_const (Real.log 2)
      simpa using this
    convert (hd1.fun_sub hd2).fun_sub hd3 using 1
    simp only [φ']; ring
  have hφ'_anti : AntitoneOn φ' (Set.Icc 0 u₀) := by
    intro a ha b hb hab
    have h1a : 0 < 1 + a := by linarith [ha.1]
    have h2a : 0 < 1 - a := by linarith [ha.2]
    have h1b : 0 < 1 + b := by linarith [hb.1]
    have h2b : 0 < 1 - b := by linarith [hb.2]
    have heq_a : Real.log (1 + a) + Real.log (1 - a) = Real.log (1 - a ^ 2) := by
      rw [← Real.log_mul h1a.ne' h2a.ne']; congr 1; ring
    have heq_b : Real.log (1 + b) + Real.log (1 - b) = Real.log (1 - b ^ 2) := by
      rw [← Real.log_mul h1b.ne' h2b.ne']; congr 1; ring
    simp only [φ']
    rw [heq_a, heq_b]
    have hlog_le : Real.log (1 - b ^ 2) ≤ Real.log (1 - a ^ 2) :=
      Real.log_le_log (by nlinarith [hb.1, hb.2]) (by nlinarith [ha.1, hb.1])
    linarith
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · simp
  rcases eq_or_lt_of_le hu with rfl | hu_lt
  · rw [div_mul_cancel₀ _ hu₀_pos.ne']
  obtain ⟨ξ₁, hξ₁, hsl1⟩ := exists_hasDerivAt_eq_slope φ φ' hu_pos
    (fun t ht ↦ (hφ_deriv t ⟨ht.1, ht.2.trans hu⟩).continuousAt.continuousWithinAt)
    fun t ht ↦ hφ_deriv t ⟨ht.1.le, ht.2.le.trans hu⟩
  obtain ⟨ξ₂, hξ₂, hsl2⟩ := exists_hasDerivAt_eq_slope φ φ' hu_lt
    (fun t ht ↦ (hφ_deriv t ⟨hu0.trans ht.1, ht.2⟩).continuousAt.continuousWithinAt)
    fun t ht ↦ hφ_deriv t ⟨hu0.trans ht.1.le, ht.2.le⟩
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hcomp : φ' ξ₂ ≤ φ' ξ₁ :=
    hφ'_anti ⟨hξ₁.1.le, hξ₁.2.le.trans hu⟩ ⟨hu0.trans hξ₂.1.le, hξ₂.2.le⟩ (hξ₁.2.trans hξ₂.1).le
  rw [hsl1, hsl2, hφ0, sub_zero, sub_zero] at hcomp
  have hmul : (φ u₀ - φ u) * u ≤ φ u * (u₀ - u) := by
    have := (div_le_div_iff₀ (sub_pos.mpr hu_lt) hu_pos).mp hcomp
    linarith
  have hfinal : φ u₀ * u ≤ φ u * u₀ := by linarith
  change φ u₀ / u₀ * u ≤ φ u
  rw [div_mul_eq_mul_div, div_le_iff₀ hu₀_pos]
  exact hfinal

/-! ### Factored numerical bounds and Case 1 / Case 2 inequalities -/

/-- Rational enclosures for `log 2`, `log 3`, and `log (3 e⁴ / 64)`. -/
private theorem log_numeric_bounds :
    (0.693147 : ℝ) < Real.log 2 ∧ Real.log 2 < 0.693148 ∧
    (1.0983 : ℝ) < Real.log 3 ∧ Real.log 3 < 1.09865 ∧
    Real.log (3 * Real.exp 4 / 64) < 0.94 := by
  have hlog2_lo : (0.693147 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 < 0.693148 := by linarith [Real.log_two_lt_d9]
  have hrel : 2 * Real.log 3 = 3 * Real.log 2 + Real.log (9 / 8 : ℝ) := by
    rw [show (9 / 8 : ℝ) = 3 ^ 2 / 2 ^ 3 by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have h98_hi : Real.log (9 / 8 : ℝ) ≤ 1 / 8 - (1 / 8 : ℝ) ^ 2 / 2 + (1 / 8 : ℝ) ^ 3 / 3 := by
    have h := log_one_add_le_cubic (t := 1 / 8) (by norm_num)
    rwa [show (1 : ℝ) + 1 / 8 = 9 / 8 by norm_num] at h
  have h98_lo : 1 / 8 - (1 / 8 : ℝ) ^ 2 / 2 ≤ Real.log (9 / 8 : ℝ) := by
    have h := sub_sq_div_two_le_log_one_add (t := 1 / 8) (by norm_num)
    rwa [show (1 : ℝ) + 1 / 8 = 9 / 8 by norm_num] at h
  have hlog3_hi : Real.log 3 < 1.09865 := by linarith only [hlog2_hi, h98_hi, hrel]
  have hlog3_lo : (1.0983 : ℝ) < Real.log 3 := by linarith only [hlog2_lo, h98_lo, hrel]
  have hlogC0 : Real.log (3 * Real.exp 4 / 64) < 0.94 := by
    rw [Real.log_div (by positivity) (by norm_num),
      Real.log_mul (by norm_num) (Real.exp_pos 4).ne', Real.log_exp]
    have h64 : Real.log (64 : ℝ) = 6 * Real.log 2 := by
      rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]; norm_num
    rw [h64]
    linarith only [hlog2_lo, hlog3_hi]
  exact ⟨hlog2_lo, hlog2_hi, hlog3_lo, hlog3_hi, hlogC0⟩

/-- Case 1 (`3 * k ≤ 2 * d`): upper-bound expression is nonpositive. -/
private theorem interior_markov_case1 {d k : ℕ} (hk2 : 2 ≤ k) (hk3 : k + 3 ≤ d)
    (hcase : 3 * k ≤ 2 * d) :
    let s : ℝ := √((k : ℝ) * ((k : ℝ) + 1)) / (d : ℝ)
    let sin_lb : ℝ := s * (1 - 5 / (4 * (d : ℝ) ^ 2)) + √(1 - s ^ 2) * (3 / (2 * (d : ℝ)))
    let u : ℝ := (k : ℝ) / (d : ℝ)
    let φu : ℝ := (1 + u) * Real.log (1 + u) - (1 - u) * Real.log (1 - u) - 2 * u * Real.log 2
    Real.log (3 * Real.exp 4 / 64) +
      (1 / 2 : ℝ) * Real.log (2 * (k : ℝ) * (((d : ℝ) + k) / (d : ℝ)) ^ 2 *
        (((d : ℝ) - k + 1 / 2) / ((d : ℝ) + k + 1 / 2))) -
      (k : ℝ) * Real.log (sin_lb / u) - ((d : ℝ) / 2) * φu ≤ 0 := by
  intro s sin_lb u φu
  obtain ⟨hlog2_lo, hlog2_hi, hlog3_lo, hlog3_hi, hlogC0⟩ := log_numeric_bounds
  have hd5 : 5 ≤ d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hkR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hdk_pos : (0 : ℝ) < (d : ℝ) - k := by
    have : (k : ℝ) < d := by exact_mod_cast (by omega : k < d)
    linarith
  have h1d2_pos : 0 < 1 - 5 / (4 * (d : ℝ) ^ 2) := by
    have : (5 : ℝ) ≤ d := by exact_mod_cast hd5
    rw [sub_pos, div_lt_one (by positivity)]; nlinarith
  have hu_pos : 0 < u := div_pos hkR hdR
  have hu_le23 : u ≤ 2 / 3 := by
    rw [div_le_iff₀ hdR]
    have : (3 : ℝ) * k ≤ 2 * d := by exact_mod_cast hcase
    linarith
  have hfac_le1 : (((d : ℝ) + k) / (d : ℝ)) ^ 2 *
      (((d : ℝ) - k + 1 / 2) / ((d : ℝ) + k + 1 / 2)) ≤ 1 := by
    rw [div_pow, div_mul_div_comm, div_le_one (by positivity)]
    have hk2R : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have hdiff : (d : ℝ) ^ 2 * ((d : ℝ) + k + 1 / 2) -
        ((d : ℝ) + k) ^ 2 * ((d : ℝ) - k + 1 / 2) =
        (k : ℝ) * ((d : ℝ) * ((k : ℝ) - 1) + (k : ℝ) * ((k : ℝ) - 1 / 2)) := by ring
    have hnn : 0 ≤ (k : ℝ) * ((d : ℝ) * ((k : ℝ) - 1) + (k : ℝ) * ((k : ℝ) - 1 / 2)) :=
      mul_nonneg hkR.le (add_nonneg (mul_nonneg hdR.le (by linarith only [hk2R]))
        (mul_nonneg hkR.le (by linarith only [hk2R])))
    linarith only [hdiff, hnn]
  have hlog_fac_le : (1 / 2 : ℝ) * Real.log (2 * (k : ℝ) * (((d : ℝ) + k) / (d : ℝ)) ^ 2 *
      (((d : ℝ) - k + 1 / 2) / ((d : ℝ) + k + 1 / 2))) ≤ (1 / 2 : ℝ) * Real.log (2 * (k : ℝ)) := by
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by norm_num)
    calc 2 * (k : ℝ) * (((d : ℝ) + k) / (d : ℝ)) ^ 2 *
          (((d : ℝ) - k + 1 / 2) / ((d : ℝ) + k + 1 / 2))
        = (2 * (k : ℝ)) * ((((d : ℝ) + k) / (d : ℝ)) ^ 2 *
            (((d : ℝ) - k + 1 / 2) / ((d : ℝ) + k + 1 / 2))) := by ring
      _ ≤ (2 * (k : ℝ)) * 1 := mul_le_mul_of_nonneg_left hfac_le1 (by positivity)
      _ = 2 * (k : ℝ) := mul_one _
  have h1ms2 : (4 / 9 : ℝ) ≤ 1 - s ^ 2 := by
    simp only [s, div_pow, sq_sqrt (by positivity : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1))]
    rw [le_sub_comm, div_le_iff₀ (sq_pos_of_pos hdR)]
    have h3k : 3 * (k : ℝ) ≤ 2 * d := by exact_mod_cast hcase
    by_cases hd6 : 6 ≤ d
    · have hd6R : (6 : ℝ) ≤ d := by exact_mod_cast hd6
      nlinarith only [h3k, hd6R, hkR, hdR]
    · have hd5' : d = 5 := by omega
      have hk2' : k = 2 := by omega
      subst hd5'; subst hk2'; norm_num
  have hsqrt_1ms2 : (2 / 3 : ℝ) ≤ √(1 - s ^ 2) := by
    rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    exact sqrt_le_sqrt (by linarith only [h1ms2])
  have hsu_ge : 1 + 1 / (2 * (k : ℝ) + 1) ≤ s / u := by
    have hsu : s / u = √((k : ℝ) * ((k : ℝ) + 1)) / (k : ℝ) := by
      simp only [s, u]; field_simp [hdR.ne', hkR.ne']
    rw [hsu, le_div_iff₀ hkR]
    have hpos : 0 ≤ (1 + 1 / (2 * (k : ℝ) + 1)) * (k : ℝ) := by positivity
    rw [← sqrt_sq hpos]
    refine sqrt_le_sqrt ?_
    have hne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have hdiff : (k : ℝ) * ((k : ℝ) + 1) - ((1 + 1 / (2 * (k : ℝ) + 1)) * (k : ℝ)) ^ 2 =
        (k : ℝ) * ((k : ℝ) + 1) / (2 * (k : ℝ) + 1) ^ 2 := by
      field_simp [hne]; ring
    have hnn : 0 ≤ (k : ℝ) * ((k : ℝ) + 1) / (2 * (k : ℝ) + 1) ^ 2 := by positivity
    linarith only [hdiff, hnn]
  have hsin_div_u : sin_lb / u = (s / u) * (1 - 5 / (4 * (d : ℝ) ^ 2)) +
      √(1 - s ^ 2) * (3 / (2 * (k : ℝ))) := by
    simp only [sin_lb, u]; field_simp [hdR.ne', hkR.ne']
  have hphi23_ge : (0.2932 : ℝ) ≤
      (1 + 2 / 3) * Real.log (1 + 2 / 3) - (1 - 2 / 3) * Real.log (1 - 2 / 3) -
        2 * (2 / 3) * Real.log 2 := by
    have h1615 : Real.log (16 / 15 : ℝ) ≤
        1 / 15 - (1 / 15 : ℝ) ^ 2 / 2 + (1 / 15 : ℝ) ^ 3 / 3 := by
      have h := log_one_add_le_cubic (t := 1 / 15) (by norm_num)
      rwa [show (1 : ℝ) + 1 / 15 = 16 / 15 by norm_num] at h
    have hid : (1 + (2 : ℝ) / 3) * Real.log (1 + 2 / 3) -
        (1 - 2 / 3) * Real.log (1 - 2 / 3) - 2 * (2 / 3) * Real.log 2 =
        (16 / 3 : ℝ) * Real.log 2 - 3 * Real.log 3 - (5 / 3 : ℝ) * Real.log (16 / 15 : ℝ) := by
      rw [show (1 : ℝ) + 2 / 3 = 5 / 3 by norm_num, show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num,
        Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
        Real.log_one, zero_sub,
        show (16 / 15 : ℝ) = 2 ^ 4 / (3 * 5) by norm_num,
        Real.log_div (by positivity) (by positivity), Real.log_pow,
        Real.log_mul (by norm_num) (by norm_num)]
      push_cast; ring
    rw [hid]
    linarith only [hlog2_lo, hlog3_hi, h1615]
  have hphi_u : 0.2199 * (k : ℝ) ≤ ((d : ℝ) / 2) * φu := by
    have hsec := phi_ge_secant hu_pos.le hu_le23 (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num)
    have hslope : 0.4398 ≤
        ((1 + (2 : ℝ) / 3) * Real.log (1 + 2 / 3) - (1 - 2 / 3) * Real.log (1 - 2 / 3) -
          2 * (2 / 3) * Real.log 2) / (2 / 3) := by linarith only [hphi23_ge]
    have hphi_ge : 0.4398 * u ≤ φu := (mul_le_mul_of_nonneg_right hslope hu_pos.le).trans hsec
    have hdu : (d : ℝ) * u = k := by simp only [u]; field_simp [hdR.ne']
    calc 0.2199 * (k : ℝ) = ((d : ℝ) / 2) * (0.4398 * u) := by rw [← hdu]; ring
      _ ≤ ((d : ℝ) / 2) * φu := mul_le_mul_of_nonneg_left hphi_ge (by positivity)
  by_cases hk5 : 5 ≤ k
  · have hk5R : (5 : ℝ) ≤ k := by exact_mod_cast hk5
    have hsin_lb_c1 : 1 + 5 / (4 * (k : ℝ)) ≤ sin_lb / u := by
      rw [hsin_div_u]
      have h1 : (1 + 1 / (2 * (k : ℝ) + 1)) * (1 - 5 / (4 * (d : ℝ) ^ 2)) + 1 / (k : ℝ) ≤
          (s / u) * (1 - 5 / (4 * (d : ℝ) ^ 2)) + √(1 - s ^ 2) * (3 / (2 * (k : ℝ))) := by
        refine add_le_add (mul_le_mul_of_nonneg_right hsu_ge h1d2_pos.le) ?_
        calc 1 / (k : ℝ) = (2 / 3 : ℝ) * (3 / (2 * (k : ℝ))) := by ring
          _ ≤ √(1 - s ^ 2) * (3 / (2 * (k : ℝ))) :=
            mul_le_mul_of_nonneg_right hsqrt_1ms2 (by positivity)
      refine le_trans ?_ h1
      have hd_ge_k : (3 / 2 : ℝ) * k ≤ d := by
        have : (3 : ℝ) * k ≤ 2 * d := by exact_mod_cast hcase
        linarith
      have h54 : 5 / (4 * (d : ℝ) ^ 2) ≤ 5 / (9 * (k : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [hd_ge_k, hkR, hdR]
      have h12 : (1 + 1 / (2 * (k : ℝ) + 1)) * (1 - 5 / (9 * (k : ℝ) ^ 2)) ≤
          (1 + 1 / (2 * (k : ℝ) + 1)) * (1 - 5 / (4 * (d : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith only [h54]) (by positivity)
      refine le_trans ?_ (add_le_add h12 le_rfl)
      rw [show 1 + 5 / (4 * (k : ℝ)) = 1 + 1 / (k : ℝ) + 1 / (4 * (k : ℝ)) by ring]
      have hdiff : (1 + 1 / (2 * (k : ℝ) + 1)) * (1 - 5 / (9 * (k : ℝ) ^ 2)) -
          (1 + 1 / (4 * (k : ℝ))) =
          ((k : ℝ) * (18 * (k : ℝ) - 49) - 40) / (36 * (k : ℝ) ^ 2 * (2 * (k : ℝ) + 1)) := by
        field_simp [hkR.ne', (by positivity : 2 * (k : ℝ) + 1 ≠ 0)]
        ring
      have hnn : 0 ≤ ((k : ℝ) * (18 * (k : ℝ) - 49) - 40) /
          (36 * (k : ℝ) ^ 2 * (2 * (k : ℝ) + 1)) :=
        div_nonneg (by nlinarith only [hk5R]) (by positivity)
      linarith only [hdiff, hnn]
    have hklog_sin : (35 / 32 : ℝ) ≤ (k : ℝ) * Real.log (sin_lb / u) := by
      have h1 := sub_sq_div_two_le_log_one_add (t := 5 / (4 * (k : ℝ))) (by positivity)
      have h2 : Real.log (1 + 5 / (4 * (k : ℝ))) ≤ Real.log (sin_lb / u) :=
        Real.log_le_log (by positivity) hsin_lb_c1
      have h3 : (k : ℝ) * (5 / (4 * (k : ℝ)) - (5 / (4 * (k : ℝ))) ^ 2 / 2) =
          5 / 4 - 25 / (32 * (k : ℝ)) := by field_simp [hkR.ne']; ring
      have h4 : 25 / (32 * (k : ℝ)) ≤ 5 / 32 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have h5 := mul_le_mul_of_nonneg_left (h1.trans h2) hkR.le
      rw [h3] at h5
      linarith only [h4, h5]
    have hlog_2k : (1 / 2 : ℝ) * Real.log (2 * (k : ℝ)) ≤ 1.152 + ((k : ℝ) - 5) / 10 := by
      have h10 : Real.log (10 : ℝ) < 2.304 := by
        have h54 : Real.log (5 / 4 : ℝ) ≤ 1 / 4 - (1 / 4 : ℝ) ^ 2 / 2 + (1 / 4 : ℝ) ^ 3 / 3 := by
          have h := log_one_add_le_cubic (t := 1 / 4) (by norm_num)
          rwa [show (1 : ℝ) + 1 / 4 = 5 / 4 by norm_num] at h
        have hrel : Real.log (10 : ℝ) = 3 * Real.log 2 + Real.log (5 / 4 : ℝ) := by
          rw [show (10 : ℝ) = 2 ^ 3 * (5 / 4) by norm_num,
            Real.log_mul (by positivity) (by norm_num), Real.log_pow]
          push_cast; ring
        linarith only [hlog2_hi, h54, hrel]
      have hsplit : Real.log (2 * (k : ℝ)) = Real.log 10 + Real.log ((k : ℝ) / 5) := by
        rw [← Real.log_mul (by norm_num) (by positivity)]
        congr 1; ring
      have hle : Real.log ((k : ℝ) / 5) ≤ (k : ℝ) / 5 - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [hsplit]; linarith only [h10, hle]
    linarith only [hlogC0, hlog_fac_le, hlog_2k, hklog_sin, hphi_u, hk5R]
  · have hk_cases : k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · -- `k = 2`, `d ≥ 5`
      have hd5R : (5 : ℝ) ≤ d := by exact_mod_cast hd5
      have h1ms2_2 : (19 / 25 : ℝ) ≤ 1 - s ^ 2 := by
        simp only [s, div_pow]
        rw [sq_sqrt (by positivity), le_sub_comm, div_le_iff₀ (sq_pos_of_pos hdR)]
        push_cast
        nlinarith only [hd5R]
      have hsq1_2 : (0.87 : ℝ) ≤ √(1 - s ^ 2) := by
        rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.87)]
        exact sqrt_le_sqrt (by linarith only [h1ms2_2])
      have hsu_2 : (1.224 : ℝ) ≤ s / u := by
        have hsu : s / u = √(6 : ℝ) / 2 := by
          simp only [s, u]; push_cast; field_simp [hdR.ne']; norm_num
        rw [hsu, le_div_iff₀ (by norm_num : (0 : ℝ) < 2),
          ← sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.224 * 2)]
        exact sqrt_le_sqrt (by norm_num)
      have hsin_2 : (1.81 : ℝ) ≤ sin_lb / u := by
        rw [hsin_div_u]
        have h1d : (0.95 : ℝ) ≤ 1 - 5 / (4 * (d : ℝ) ^ 2) := by
          rw [le_sub_comm, div_le_iff₀ (by positivity)]; nlinarith only [hd5R]
        have h1 : (1.224 : ℝ) * 0.95 ≤ (s / u) * (1 - 5 / (4 * (d : ℝ) ^ 2)) :=
          mul_le_mul hsu_2 h1d (by norm_num) (by positivity)
        have h2 : (0.87 : ℝ) * (3 / 4) ≤ √(1 - s ^ 2) * (3 / (2 * (2 : ℝ))) := by
          nlinarith only [hsq1_2]
        push_cast
        linarith only [h1, h2]
      have hlog_sin2 : (0.593 : ℝ) ≤ Real.log (sin_lb / u) := by
        have h1 : Real.log (2 / 1.81 : ℝ) ≤
            (19 / 181 : ℝ) - (19 / 181 : ℝ) ^ 2 / 2 + (19 / 181 : ℝ) ^ 3 / 3 := by
          have h := log_one_add_le_cubic (t := 19 / 181) (by norm_num)
          rwa [show (1 : ℝ) + 19 / 181 = 2 / 1.81 by norm_num] at h
        have h2 : Real.log (1.81 : ℝ) = Real.log 2 - Real.log (2 / 1.81 : ℝ) := by
          rw [Real.log_div (by norm_num) (by norm_num)]; ring
        exact (by linarith only [hlog2_lo, h1, h2] : (0.593 : ℝ) ≤ Real.log (1.81 : ℝ)).trans
          (Real.log_le_log (by norm_num) hsin_2)
      have hu_le25 : u ≤ 2 / 5 := by
        simp only [u]; push_cast; rw [div_le_iff₀ hdR]; linarith only [hd5R]
      have hphi25 : (0.215 : ℝ) ≤
          (1 + (2 : ℝ) / 5) * Real.log (1 + 2 / 5) - (1 - 2 / 5) * Real.log (1 - 2 / 5) -
            2 * (2 / 5) * Real.log 2 := by
        have h76 : (1 / 6 : ℝ) - (1 / 6 : ℝ) ^ 2 / 2 ≤ Real.log (7 / 6 : ℝ) := by
          have h := sub_sq_div_two_le_log_one_add (t := 1 / 6) (by norm_num)
          rwa [show (1 : ℝ) + 1 / 6 = 7 / 6 by norm_num] at h
        have h65_lo : (1 / 5 : ℝ) - (1 / 5 : ℝ) ^ 2 / 2 ≤ Real.log (6 / 5 : ℝ) := by
          have h := sub_sq_div_two_le_log_one_add (t := 1 / 5) (by norm_num)
          rwa [show (1 : ℝ) + 1 / 5 = 6 / 5 by norm_num] at h
        have h65_hi : Real.log (6 / 5 : ℝ) ≤
            (1 / 5 : ℝ) - (1 / 5 : ℝ) ^ 2 / 2 + (1 / 5 : ℝ) ^ 3 / 3 := by
          have h := log_one_add_le_cubic (t := 1 / 5) (by norm_num)
          rwa [show (1 : ℝ) + 1 / 5 = 6 / 5 by norm_num] at h
        have h75 : Real.log (7 / 5 : ℝ) = Real.log (7 / 6 : ℝ) + Real.log (6 / 5 : ℝ) := by
          rw [← Real.log_mul (by norm_num) (by norm_num)]; congr 1; norm_num
        have h53 : Real.log (3 / 5 : ℝ) = Real.log (6 / 5 : ℝ) - Real.log 2 := by
          rw [← Real.log_div (by norm_num) (by norm_num)]; congr 1; norm_num
        rw [show (1 : ℝ) + 2 / 5 = 7 / 5 by norm_num, show (1 : ℝ) - 2 / 5 = 3 / 5 by norm_num,
          h75, h53]
        linarith only [h76, h65_lo, h65_hi, hlog2_lo, hlog2_hi]
      have hphi_2 : (0.5375 : ℝ) ≤ ((d : ℝ) / 2) * φu := by
        have hsec := phi_ge_secant hu_pos.le hu_le25 (by norm_num : (0 : ℝ) < 2 / 5) (by norm_num)
        have hdu : (d : ℝ) * u = 2 := by simp only [u]; push_cast; field_simp [hdR.ne']
        calc (0.5375 : ℝ) = ((d : ℝ) / 2) * ((0.215 / (2 / 5)) * u) := by
              rw [show ((d : ℝ) / 2) * ((0.215 / (2 / 5)) * u) =
                  (0.215 / (4 / 5)) * ((d : ℝ) * u) by ring, hdu]; norm_num
          _ ≤ ((d : ℝ) / 2) * φu := mul_le_mul_of_nonneg_left
              ((mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hphi25 (by norm_num))
                hu_pos.le).trans hsec) (by positivity)
      have hlog4 : (1 / 2 : ℝ) * Real.log (2 * (2 : ℝ)) = Real.log 2 := by
        rw [show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
      push_cast at hlog_fac_le ⊢
      linarith only [hlogC0, hlog_fac_le, hlog4, hlog2_hi, hlog_sin2, hphi_2]
    · -- `k = 3`, `d ≥ 6`
      have hd6R : (6 : ℝ) ≤ d := by exact_mod_cast (by omega : 6 ≤ d)
      have h1ms2_3 : (24 / 36 : ℝ) ≤ 1 - s ^ 2 := by
        simp only [s, div_pow]
        rw [sq_sqrt (by positivity), le_sub_comm, div_le_iff₀ (sq_pos_of_pos hdR)]
        push_cast
        nlinarith only [hd6R]
      have hsq1_3 : (0.81 : ℝ) ≤ √(1 - s ^ 2) := by
        rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.81)]
        exact sqrt_le_sqrt (by linarith only [h1ms2_3])
      have hsu_3 : (1.154 : ℝ) ≤ s / u := by
        have hsu : s / u = √(12 : ℝ) / 3 := by
          simp only [s, u]; push_cast; field_simp [hdR.ne']; norm_num
        rw [hsu, le_div_iff₀ (by norm_num : (0 : ℝ) < 3),
          ← sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.154 * 3)]
        exact sqrt_le_sqrt (by norm_num)
      have hsin_3 : (1.51 : ℝ) ≤ sin_lb / u := by
        rw [hsin_div_u]
        have h1d : (1 - 5 / 144 : ℝ) ≤ 1 - 5 / (4 * (d : ℝ) ^ 2) := by
          rw [sub_le_sub_iff_left, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith only [hd6R]
        have h1 : (1.154 : ℝ) * (1 - 5 / 144) ≤ (s / u) * (1 - 5 / (4 * (d : ℝ) ^ 2)) :=
          mul_le_mul hsu_3 h1d (by norm_num) (by positivity)
        have h2 : (0.81 : ℝ) * (1 / 2) ≤ √(1 - s ^ 2) * (3 / (2 * (3 : ℝ))) := by
          nlinarith only [hsq1_3]
        push_cast
        linarith only [h1, h2]
      have hlog_sin3 : (0.41 : ℝ) ≤ Real.log (sin_lb / u) := by
        have h1 : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 :=
          Real.log_div (by norm_num) (by norm_num)
        have h2 : (1 / 150 : ℝ) - (1 / 150 : ℝ) ^ 2 / 2 ≤ Real.log (151 / 150 : ℝ) := by
          have h := sub_sq_div_two_le_log_one_add (t := 1 / 150) (by norm_num)
          rwa [show (1 : ℝ) + 1 / 150 = 151 / 150 by norm_num] at h
        have h3 : Real.log (1.51 : ℝ) = Real.log (3 / 2 : ℝ) + Real.log (151 / 150 : ℝ) := by
          rw [← Real.log_mul (by norm_num) (by norm_num)]; congr 1; norm_num
        have h041 : (0.41 : ℝ) ≤ Real.log (1.51 : ℝ) := by
          linarith only [hlog3_lo, hlog2_hi, h1, h2, h3]
        exact h041.trans (Real.log_le_log (by norm_num) hsin_3)
      have hlog6 : Real.log (2 * (3 : ℝ)) = Real.log 2 + Real.log 3 := by
        rw [Real.log_mul (by norm_num) (by norm_num)]
      push_cast at hlog_fac_le hphi_u ⊢
      rw [hlog6] at hlog_fac_le
      norm_num at hphi_u
      linarith only [hlogC0, hlog_fac_le, hlog2_hi, hlog3_hi, hlog_sin3, hphi_u]
    · -- `k = 4`, `d ≥ 7`
      have hd7R : (7 : ℝ) ≤ d := by exact_mod_cast (by omega : 7 ≤ d)
      have h1ms2_4 : (29 / 49 : ℝ) ≤ 1 - s ^ 2 := by
        simp only [s, div_pow]
        rw [sq_sqrt (by positivity), le_sub_comm, div_le_iff₀ (sq_pos_of_pos hdR)]
        push_cast
        nlinarith only [hd7R]
      have hsq1_4 : (0.76 : ℝ) ≤ √(1 - s ^ 2) := by
        rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.76)]
        exact sqrt_le_sqrt (by linarith only [h1ms2_4])
      have hsu_4 : (1.118 : ℝ) ≤ s / u := by
        have hsu : s / u = √(20 : ℝ) / 4 := by
          simp only [s, u]; push_cast; field_simp [hdR.ne']; norm_num
        rw [hsu, le_div_iff₀ (by norm_num : (0 : ℝ) < 4),
          ← sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.118 * 4)]
        exact sqrt_le_sqrt (by norm_num)
      have hsin_4 : (1.37 : ℝ) ≤ sin_lb / u := by
        rw [hsin_div_u]
        have h1d : (1 - 5 / 196 : ℝ) ≤ 1 - 5 / (4 * (d : ℝ) ^ 2) := by
          rw [sub_le_sub_iff_left, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith only [hd7R]
        have h1 : (1.118 : ℝ) * (1 - 5 / 196) ≤ (s / u) * (1 - 5 / (4 * (d : ℝ) ^ 2)) :=
          mul_le_mul hsu_4 h1d (by norm_num) (by positivity)
        have h2 : (0.76 : ℝ) * (3 / 8) ≤ √(1 - s ^ 2) * (3 / (2 * (4 : ℝ))) := by
          nlinarith only [hsq1_4]
        push_cast
        linarith only [h1, h2]
      have hlog_sin4 : (0.31 : ℝ) ≤ Real.log (sin_lb / u) := by
        have h43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
          rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.log_pow]; norm_num
        have h11 : (11 / 400 : ℝ) - (11 / 400 : ℝ) ^ 2 / 2 ≤ Real.log (411 / 400 : ℝ) := by
          have h := sub_sq_div_two_le_log_one_add (t := 11 / 400) (by norm_num)
          rwa [show (1 : ℝ) + 11 / 400 = 411 / 400 by norm_num] at h
        have hprod : Real.log (1.37 : ℝ) = Real.log (4 / 3 : ℝ) + Real.log (411 / 400 : ℝ) := by
          rw [← Real.log_mul (by norm_num) (by norm_num)]; congr 1; norm_num
        exact (by linarith only [hlog2_lo, hlog3_hi, h43, h11, hprod] :
            (0.31 : ℝ) ≤ Real.log (1.37 : ℝ)).trans (Real.log_le_log (by norm_num) hsin_4)
      have hlog8 : Real.log (2 * (4 : ℝ)) = 3 * Real.log 2 := by
        rw [show (2 : ℝ) * 4 = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
      push_cast at hlog_fac_le hphi_u ⊢
      rw [hlog8] at hlog_fac_le
      norm_num at hphi_u
      linarith only [hlogC0, hlog_fac_le, hlog2_hi, hlog_sin4, hphi_u]

/-- Case 2 (`2 * d < 3 * k`): upper-bound expression is nonpositive. -/
private theorem interior_markov_case2 {d k : ℕ} (hk3 : k + 3 ≤ d) (hcase : 2 * d < 3 * k) :
    let s : ℝ := √((k : ℝ) * ((k : ℝ) + 1)) / (d : ℝ)
    let sin_lb : ℝ := s * (1 - 5 / (4 * (d : ℝ) ^ 2)) + √(1 - s ^ 2) * (3 / (2 * (d : ℝ)))
    let u : ℝ := (k : ℝ) / (d : ℝ)
    let φu : ℝ := (1 + u) * Real.log (1 + u) - (1 - u) * Real.log (1 - u) - 2 * u * Real.log 2
    Real.log (3 * Real.exp 4 / 64) +
      (1 / 2 : ℝ) * Real.log (2 * (k : ℝ) * (((d : ℝ) + k) / (d : ℝ)) ^ 2 *
        (((d : ℝ) - k + 1 / 2) / ((d : ℝ) + k + 1 / 2))) -
      (k : ℝ) * Real.log (sin_lb / u) - ((d : ℝ) / 2) * φu ≤ 0 := by
  intro s sin_lb u φu
  obtain ⟨hlog2_lo, hlog2_hi, hlog3_lo, _, hlogC0⟩ := log_numeric_bounds
  set m : ℕ := d - k
  have hm3 : 3 ≤ m := by omega
  have hd10 : 10 ≤ d := by omega
  have hk7 : 7 ≤ k := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hkR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hmR : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hd10R : (10 : ℝ) ≤ d := by exact_mod_cast hd10
  have hk7R : (7 : ℝ) ≤ k := by exact_mod_cast hk7
  have hm3R : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  have hm_eq : (m : ℝ) = (d : ℝ) - (k : ℝ) := by
    simp only [m]; rw [Nat.cast_sub (by omega : k ≤ d)]
  have hdk_pos : (0 : ℝ) < (d : ℝ) - k := by
    have : (k : ℝ) < d := by exact_mod_cast (by omega : k < d)
    linarith
  set t : ℝ := (m : ℝ) / (d : ℝ)
  have ht_pos : 0 < t := div_pos hmR hdR
  have ht_lt13 : t < 1 / 3 := by
    rw [div_lt_iff₀ hdR]
    have : (2 : ℝ) * d < 3 * k := by exact_mod_cast hcase
    linarith
  have hu_eq : u = 1 - t := by simp only [u, t, hm_eq]; field_simp [hdR.ne']; ring
  have hlog_c2 : (1 / 2 : ℝ) * Real.log (2 * (k : ℝ) * (((d : ℝ) + k) / (d : ℝ)) ^ 2 *
      (((d : ℝ) - k + 1 / 2) / ((d : ℝ) + k + 1 / 2))) ≤
      Real.log 2 + (1 / 2 : ℝ) * Real.log ((m : ℝ) + 1 / 2) := by
    have harg_le : 2 * (k : ℝ) * (((d : ℝ) + k) / (d : ℝ)) ^ 2 *
        (((d : ℝ) - k + 1 / 2) / ((d : ℝ) + k + 1 / 2)) ≤ 4 * ((m : ℝ) + 1 / 2) := by
      rw [← hm_eq]
      have h1 : 2 * (k : ℝ) / ((d : ℝ) + k + 1 / 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have h2 : (((d : ℝ) + k) / (d : ℝ)) ^ 2 ≤ 4 := by
        rw [div_pow, div_le_iff₀ (sq_pos_of_pos hdR)]; nlinarith
      have hrew : 2 * (k : ℝ) * (((d : ℝ) + k) / (d : ℝ)) ^ 2 *
          (((m : ℝ) + 1 / 2) / ((d : ℝ) + k + 1 / 2)) =
          (2 * (k : ℝ) / ((d : ℝ) + k + 1 / 2)) * (((d : ℝ) + k) / (d : ℝ)) ^ 2 *
            ((m : ℝ) + 1 / 2) := by ring
      rw [hrew]
      have hprod : (2 * (k : ℝ) / ((d : ℝ) + k + 1 / 2)) * (((d : ℝ) + k) / (d : ℝ)) ^ 2 ≤ 4 := by
        calc _ ≤ 1 * 4 := mul_le_mul h1 h2 (by positivity) zero_le_one
          _ = 4 := one_mul 4
      exact mul_le_mul_of_nonneg_right hprod (by positivity)
    have hlog4 : (1 / 2 : ℝ) * Real.log (4 * ((m : ℝ) + 1 / 2)) =
        Real.log 2 + (1 / 2 : ℝ) * Real.log ((m : ℝ) + 1 / 2) := by
      rw [Real.log_mul (by norm_num) (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.log_pow]; norm_num; ring
    rw [← hlog4]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) harg_le) (by norm_num)
  have hphi_c2 : ((m : ℝ) / 2) * (Real.log (2 / t) - 1) ≤ ((d : ℝ) / 2) * φu := by
    have h1mt : (2 - t) * Real.log (1 - t / 2) ≥ -t := by
      have := neg_le_one_sub_mul_log_one_sub (t := t / 2) (by positivity) (by linarith)
      linarith
    have hφ_eq : φu = t * Real.log (2 / t) + (2 - t) * Real.log (1 - t / 2) := by
      simp only [φu, hu_eq]
      have h2mt : 1 + (1 - t) = 2 * (1 - t / 2) := by ring
      have h1m : 1 - (1 - t) = t := by ring
      rw [h2mt, h1m, Real.log_mul (by norm_num) (by linarith),
        Real.log_div (by norm_num) ht_pos.ne']
      ring
    have hφ_ge : t * (Real.log (2 / t) - 1) ≤ φu := by rw [hφ_eq]; linarith only [h1mt]
    have hdt : (d : ℝ) * t = m := by simp only [t]; field_simp [hdR.ne']
    calc ((m : ℝ) / 2) * (Real.log (2 / t) - 1) =
          ((d : ℝ) / 2) * (t * (Real.log (2 / t) - 1)) := by rw [← hdt]; ring
      _ ≤ ((d : ℝ) / 2) * φu := mul_le_mul_of_nonneg_left hφ_ge (by positivity)
  have h1ms2_c2 : (4 / 3 : ℝ) * t ≤ 1 - s ^ 2 := by
    simp only [s, t, div_pow, sq_sqrt (by positivity : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1))]
    rw [le_sub_iff_add_le]
    have hdiff : 1 - (k : ℝ) * ((k : ℝ) + 1) / (d : ℝ) ^ 2 - (4 / 3 : ℝ) * ((m : ℝ) / (d : ℝ)) =
        ((d : ℝ) * (2 * (m : ℝ) - 3) - 3 * (m : ℝ) * ((m : ℝ) - 1)) / (3 * (d : ℝ) ^ 2) := by
      have hkd : (k : ℝ) = (d : ℝ) - m := by linarith
      rw [hkd]
      field_simp [hdR.ne']
      ring
    have hnum : 0 ≤ (d : ℝ) * (2 * (m : ℝ) - 3) - 3 * (m : ℝ) * ((m : ℝ) - 1) := by
      have h3m : 3 * (m : ℝ) < d := by linarith [(div_lt_iff₀ hdR).mp ht_lt13]
      nlinarith
    have hge0 :
        0 ≤ 1 - (k : ℝ) * ((k : ℝ) + 1) / (d : ℝ) ^ 2 - (4 / 3 : ℝ) * ((m : ℝ) / (d : ℝ)) := by
      rw [hdiff]; exact div_nonneg hnum (by positivity)
    linarith
  have hsqrt_c2 : √(3 * t) / (k : ℝ) ≤ √(1 - s ^ 2) * (3 / (2 * (k : ℝ))) := by
    have h1 : √((4 / 3 : ℝ) * t) ≤ √(1 - s ^ 2) := sqrt_le_sqrt h1ms2_c2
    have h2 : √((4 / 3 : ℝ) * t) * (3 / (2 * (k : ℝ))) = √(3 * t) / (k : ℝ) := by
      rw [show (4 / 3 : ℝ) * t = (4 / 9 : ℝ) * (3 * t) by ring,
        sqrt_mul (by norm_num : (0 : ℝ) ≤ 4 / 9),
        show √(4 / 9 : ℝ) = 2 / 3 by
          rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 3)]; norm_num]
      ring
    rw [← h2]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hsu_ge : 1 + 1 / (2 * (k : ℝ) + 1) ≤ s / u := by
    have hsu : s / u = √((k : ℝ) * ((k : ℝ) + 1)) / (k : ℝ) := by
      simp only [s, u]; field_simp [hdR.ne', hkR.ne']
    rw [hsu, le_div_iff₀ hkR]
    rw [← sqrt_sq (by positivity : 0 ≤ (1 + 1 / (2 * (k : ℝ) + 1)) * (k : ℝ))]
    refine sqrt_le_sqrt ?_
    have hdiff : (k : ℝ) * ((k : ℝ) + 1) - ((1 + 1 / (2 * (k : ℝ) + 1)) * (k : ℝ)) ^ 2 =
        (k : ℝ) * ((k : ℝ) + 1) / (2 * (k : ℝ) + 1) ^ 2 := by
      field_simp [(by positivity : 2 * (k : ℝ) + 1 ≠ 0)]; ring
    have hnn : 0 ≤ (k : ℝ) * ((k : ℝ) + 1) / (2 * (k : ℝ) + 1) ^ 2 := by positivity
    linarith only [hdiff, hnn]
  have hs_part : 1 + 0.32 / (k : ℝ) ≤ (s / u) * (1 - 5 / (4 * (d : ℝ) ^ 2)) := by
    have hd_ge_k : (k : ℝ) ≤ d := by exact_mod_cast (by omega : k ≤ d)
    have h1d : 1 - 1 / (8 * (k : ℝ)) ≤ 1 - 5 / (4 * (d : ℝ) ^ 2) := by
      rw [sub_le_sub_iff_left, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h1 : (1 + 1 / (2 * (k : ℝ) + 1)) * (1 - 1 / (8 * (k : ℝ))) ≤
        (s / u) * (1 - 5 / (4 * (d : ℝ) ^ 2)) :=
      mul_le_mul hsu_ge h1d (by rw [sub_nonneg, div_le_one (by positivity)]; linarith)
        (by positivity)
    refine le_trans ?_ h1
    have hdiff : (1 + 1 / (2 * (k : ℝ) + 1)) * (1 - 1 / (8 * (k : ℝ))) - (1 + 0.32 / (k : ℝ)) =
        (0.88 * (k : ℝ) - 4.56) / (8 * (k : ℝ) * (2 * (k : ℝ) + 1)) := by
      field_simp [hkR.ne', (by positivity : 2 * (k : ℝ) + 1 ≠ 0)]; ring
    have hnn : 0 ≤ (0.88 * (k : ℝ) - 4.56) / (8 * (k : ℝ) * (2 * (k : ℝ) + 1)) :=
      div_nonneg (by linarith) (by positivity)
    linarith
  set x : ℝ := (0.32 + √(3 * t)) / (k : ℝ)
  have hx_nn : 0 ≤ x := by positivity
  have hx_le : x ≤ 0.2 := by
    have hsq : √(3 * t) ≤ 1 := by
      rw [← sqrt_one]; exact sqrt_le_sqrt (by linarith)
    rw [div_le_iff₀ hkR]; linarith
  have hsin_c2 : 1 + x ≤ sin_lb / u := by
    have hsin_div_u : sin_lb / u = (s / u) * (1 - 5 / (4 * (d : ℝ) ^ 2)) +
        √(1 - s ^ 2) * (3 / (2 * (k : ℝ))) := by
      simp only [sin_lb, u]; field_simp [hdR.ne', hkR.ne']
    rw [hsin_div_u]
    have hsum := add_le_add hs_part hsqrt_c2
    convert hsum using 1; simp only [x]; ring
  have hklog_c2 : 0.288 + 0.9 * √(3 * t) ≤ (k : ℝ) * Real.log (sin_lb / u) := by
    have h1 := sub_sq_div_two_le_log_one_add hx_nn
    have h2 : Real.log (1 + x) ≤ Real.log (sin_lb / u) :=
      Real.log_le_log (by positivity) hsin_c2
    have h3 : 0.9 * x ≤ x - x ^ 2 / 2 := by nlinarith
    have hkx : (k : ℝ) * x = 0.32 + √(3 * t) := by simp only [x]; field_simp [hkR.ne']
    calc 0.288 + 0.9 * √(3 * t) = (k : ℝ) * (0.9 * x) := by
          rw [← mul_comm x, ← mul_assoc, mul_comm (0.9 : ℝ), hkx]; ring
      _ ≤ (k : ℝ) * Real.log (sin_lb / u) :=
          mul_le_mul_of_nonneg_left (h3.trans (h1.trans h2)) hkR.le
  have hlog_m : (1 / 2 : ℝ) * Real.log ((m : ℝ) + 1 / 2) - ((m : ℝ) / 2) * (Real.log (2 / t) - 1) ≤
      (1 / 2 : ℝ) * Real.log 3.5 - (3 / 2 : ℝ) * (Real.log (2 / t) - 1) := by
    have h1 : Real.log (((m : ℝ) + 1 / 2) / 3.5) ≤ ((m : ℝ) + 1 / 2) / 3.5 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (by positivity) (by norm_num)] at h1
    have h1_rhs : ((m : ℝ) + 1 / 2) / 3.5 - 1 = (2 / 7 : ℝ) * ((m : ℝ) - 3) := by
      rw [show (3.5 : ℝ) = 7 / 2 by norm_num]; ring
    rw [h1_rhs] at h1
    have hlog2t : 1.79 < Real.log (2 / t) := by
      have h6le : (6 : ℝ) ≤ 2 / t := by rw [le_div_iff₀ ht_pos]; linarith
      have hlog6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
        rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      have : Real.log 6 ≤ Real.log (2 / t) := Real.log_le_log (by norm_num) h6le
      linarith only [hlog2_lo, hlog3_lo, hlog6, this]
    have h3 : (79 / 200 : ℝ) * ((m : ℝ) - 3) ≤ ((m : ℝ) - 3) / 2 * (Real.log (2 / t) - 1) := by
      nlinarith only [hlog2t, hm3R]
    have hdist : ((m : ℝ) - 3) / 2 * (Real.log (2 / t) - 1) =
        ((m : ℝ) / 2) * (Real.log (2 / t) - 1) - (3 / 2 : ℝ) * (Real.log (2 / t) - 1) := by ring
    rw [hdist] at h3
    linarith only [h1, h3, hm3R]
  have hfunc_t : (3 / 2 : ℝ) * Real.log t - 0.9 * √(3 * t) ≤
      (3 / 2 : ℝ) * Real.log (1 / 3) - 0.9 := by
    have hsq_pos : 0 < √(3 * t) := sqrt_pos.mpr (by positivity)
    have hsq_le1 : √(3 * t) ≤ 1 := by
      rw [← sqrt_one]; exact sqrt_le_sqrt (by linarith)
    have hlog_sq : Real.log (√(3 * t)) ≤ √(3 * t) - 1 := Real.log_le_sub_one_of_pos hsq_pos
    have hlog_3t : Real.log (3 * t) = 2 * Real.log (√(3 * t)) := by
      rw [Real.log_sqrt (by positivity)]; ring
    have hsplit : Real.log t - Real.log (1 / 3 : ℝ) = Real.log (3 * t) := by
      rw [← Real.log_div ht_pos.ne' (by norm_num)]; congr 1; ring
    nlinarith only [hsq_le1, hlog_sq, hlog_3t, hsplit]
  have hlog35 : Real.log (3.5 : ℝ) < 1.26 := by
    have h87 : (1 / 7 : ℝ) - (1 / 7 : ℝ) ^ 2 / 2 ≤ Real.log (8 / 7 : ℝ) := by
      have h := sub_sq_div_two_le_log_one_add (t := 1 / 7) (by norm_num)
      rwa [show (1 : ℝ) + 1 / 7 = 8 / 7 by norm_num] at h
    have hrel : Real.log (3.5 : ℝ) = 2 * Real.log 2 - Real.log (8 / 7 : ℝ) := by
      rw [show (3.5 : ℝ) = 2 ^ 2 / (8 / 7) by norm_num,
        Real.log_div (by positivity) (by norm_num), Real.log_pow]
      push_cast; ring
    linarith only [hlog2_hi, h87, hrel]
  have hlog2t_eq : Real.log (2 / t) = Real.log 2 - Real.log t :=
    Real.log_div (by norm_num) ht_pos.ne'
  have hlog13 : Real.log (1 / 3 : ℝ) = -Real.log 3 := by
    rw [one_div, Real.log_inv]
  rw [hlog2t_eq] at hlog_m hphi_c2
  rw [hlog13] at hfunc_t
  linarith only [hlogC0, hlog_c2, hphi_c2, hklog_c2, hlog_m, hfunc_t, hlog35,
    hlog2_lo, hlog2_hi, hlog3_lo]

/-! ### Step 4b: Master interior algebraic inequality -/

/-- **Step 4b algebraic inequality**: for all `d ≥ 5` and `2 ≤ k ≤ d - 3`, the discrete Cauchy bound
on the Bernstein ellipse `R = √((d+k)/(d-k))` with the Sturm lower bound `sin_lb` is at most
`T_d^{(k)}(1)`. -/
theorem interior_markov_algebra_bound {d k : ℕ} (hk2 : 2 ≤ k) (hk3 : k + 3 ≤ d) :
    let R : ℝ := √(((d : ℝ) + k) / ((d : ℝ) - k))
    let b : ℝ := (k : ℝ) / √((d : ℝ) ^ 2 - (k : ℝ) ^ 2)
    let s : ℝ := √((k : ℝ) * ((k : ℝ) + 1)) / (d : ℝ)
    let sin_lb : ℝ := s * (1 - 5 / (4 * (d : ℝ) ^ 2)) + √(1 - s ^ 2) * (3 / (2 * (d : ℝ)))
    (k.factorial : ℝ) * R ^ d / (b * sin_lb) ^ k ≤
      (derivative^[k] (Chebyshev.T ℝ d)).eval 1 := by
  intro R b s sin_lb
  set m : ℕ := d - k
  have hm3 : 3 ≤ m := by omega
  have hd5 : 5 ≤ d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hkR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hm_eq : (m : ℝ) = (d : ℝ) - (k : ℝ) := by
    simp only [m]; rw [Nat.cast_sub (by omega : k ≤ d)]
  have hdk_pos : (0 : ℝ) < (d : ℝ) - k := by
    have : (k : ℝ) < d := by exact_mod_cast (by omega : k < d)
    linarith
  have hdpk_pos : (0 : ℝ) < (d : ℝ) + k := by positivity
  have hdk2_pos : (0 : ℝ) < (d : ℝ) ^ 2 - (k : ℝ) ^ 2 := by nlinarith
  have hR_pos : 0 < R := sqrt_pos.mpr (div_pos hdpk_pos hdk_pos)
  have hb_pos : 0 < b := div_pos hkR (sqrt_pos.mpr hdk2_pos)
  have hs_pos : 0 < s := by positivity
  have h1d2_pos : 0 < 1 - 5 / (4 * (d : ℝ) ^ 2) := by
    have : (5 : ℝ) ≤ d := by exact_mod_cast hd5
    rw [sub_pos, div_lt_one (by positivity)]; nlinarith
  have hsin_pos : 0 < sin_lb :=
    add_pos_of_pos_of_nonneg (mul_pos hs_pos h1d2_pos) (by positivity)
  have hTd_pos : 0 < (derivative^[k] (Chebyshev.T ℝ d)).eval 1 := by
    rw [Chebyshev.iterate_derivative_T_eval_one_eq_div]
    push_cast
    refine div_pos (Finset.prod_pos fun l hl ↦ ?_) (Finset.prod_pos fun _ _ ↦ by positivity)
    have hlt : (l : ℝ) < d := by exact_mod_cast ((mem_range.mp hl).trans (by omega : k < d))
    nlinarith [Nat.cast_nonneg (α := ℝ) l]
  have hTd_fac : (derivative^[k] (Chebyshev.T ℝ d)).eval 1 =
      ((d : ℝ) / ((d : ℝ) + k)) * (((d + k).factorial : ℝ) / (m.factorial : ℝ)) *
        ((2 : ℝ) ^ k * (k.factorial : ℝ) / ((2 * k).factorial : ℝ)) := by
    rw [Chebyshev.iterate_derivative_T_eval_one_eq_div]
    push_cast
    have hnum : (∏ l ∈ range k, ((d : ℝ) ^ 2 - (l : ℝ) ^ 2)) =
        ((d : ℝ) / ((d : ℝ) + k)) * (((d + k).factorial : ℝ) / (m.factorial : ℝ)) := by
      have hnat : ∀ r : ℕ, r ≤ d →
          (∏ l ∈ range r, ((d : ℝ) ^ 2 - (l : ℝ) ^ 2)) * ((d - r).factorial : ℝ) * ((d : ℝ) + r) =
            (d : ℝ) * ((d + r).factorial : ℝ) := by
        intro r hr
        induction r with
        | zero => simp; ring
        | succ r ihr =>
          rw [Finset.prod_range_succ]
          have hsub : ((d - r).factorial : ℝ) =
              ((d : ℝ) - r) * ((d - (r + 1)).factorial : ℝ) := by
            have h1 : d - r = (d - (r + 1)) + 1 := by omega
            rw [h1, Nat.factorial_succ]; push_cast
            have hcast : ((d - (r + 1) : ℕ) : ℝ) + 1 = (d : ℝ) - r := by
              have : (d - (r + 1) + 1 : ℕ) = d - r := by omega
              have h2 : ((d - r : ℕ) : ℝ) = (d : ℝ) - r := by rw [Nat.cast_sub (by omega)]
              rw [← h2, ← this]; push_cast; ring
            rw [hcast]
          have hadd : ((d + (r + 1)).factorial : ℝ) =
              ((d : ℝ) + r + 1) * ((d + r).factorial : ℝ) := by
            rw [show d + (r + 1) = (d + r) + 1 by omega, Nat.factorial_succ]; push_cast; ring
          have hih := ihr (Nat.le_of_succ_le hr)
          rw [hadd]
          push_cast
          have hsq : (d : ℝ) ^ 2 - (r : ℝ) ^ 2 = ((d : ℝ) - r) * ((d : ℝ) + r) := by ring
          calc (∏ l ∈ range r, ((d : ℝ) ^ 2 - (l : ℝ) ^ 2)) * ((d : ℝ) ^ 2 - (r : ℝ) ^ 2) *
                ((d - (r + 1)).factorial : ℝ) * ((d : ℝ) + (r + 1))
              = ((∏ l ∈ range r, ((d : ℝ) ^ 2 - (l : ℝ) ^ 2)) *
                  (((d : ℝ) - r) * ((d - (r + 1)).factorial : ℝ)) * ((d : ℝ) + r)) *
                  ((d : ℝ) + r + 1) := by rw [hsq]; ring
            _ = ((∏ l ∈ range r, ((d : ℝ) ^ 2 - (l : ℝ) ^ 2)) * ((d - r).factorial : ℝ) *
                  ((d : ℝ) + r)) * ((d : ℝ) + r + 1) := by rw [← hsub]
            _ = (d : ℝ) * ((d + r).factorial : ℝ) * ((d : ℝ) + r + 1) := by rw [hih]
            _ = (d : ℝ) * (((d : ℝ) + r + 1) * ((d + r).factorial : ℝ)) := by ring
      have h1 := hnat k (by omega)
      have hm_fac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      field_simp [hdpk_pos.ne', hm_fac]
      linarith
    have hden : (∏ l ∈ range k, (2 * (l : ℝ) + 1)) =
        ((2 * k).factorial : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ)) := by
      have hnat : ∀ r : ℕ, (∏ l ∈ range r, (2 * (l : ℝ) + 1)) * (2 : ℝ) ^ r * (r.factorial : ℝ) =
          ((2 * r).factorial : ℝ) := by
        intro r
        induction r with
        | zero => simp
        | succ r ihr =>
          rw [Finset.prod_range_succ, pow_succ, Nat.factorial_succ,
            show 2 * (r + 1) = (2 * r + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
          push_cast
          linear_combination (2 * (r : ℝ) + 1) * (2 * (r : ℝ) + 2) * ihr
      have h1 := hnat k
      have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [h2k, hfac]
      linarith
    rw [hnum, hden]
    have h2kf : ((2 * k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [h2kf, hkf, hdpk_pos.ne', hmf]
  have hLHS_pos : 0 < (k.factorial : ℝ) * R ^ d / (b * sin_lb) ^ k := by positivity
  rw [← Real.log_le_log_iff hLHS_pos hTd_pos]
  have hlog_R :
      Real.log (R ^ d) = ((d : ℝ) / 2) * (Real.log ((d : ℝ) + k) - Real.log ((d : ℝ) - k)) := by
    rw [Real.log_pow, Real.log_sqrt (div_pos hdpk_pos hdk_pos).le,
      Real.log_div hdpk_pos.ne' hdk_pos.ne']
    ring
  have hlog_b : Real.log (b ^ k) =
      (k : ℝ) * Real.log (k : ℝ) -
        ((k : ℝ) / 2) * (Real.log ((d : ℝ) + k) + Real.log ((d : ℝ) - k)) := by
    have hfac : (d : ℝ) ^ 2 - (k : ℝ) ^ 2 = ((d : ℝ) + k) * ((d : ℝ) - k) := by ring
    rw [Real.log_pow, Real.log_div hkR.ne' (sqrt_pos.mpr hdk2_pos).ne',
      Real.log_sqrt hdk2_pos.le, hfac, Real.log_mul hdpk_pos.ne' hdk_pos.ne']
    ring
  have hlog_diff : Real.log ((k.factorial : ℝ) * R ^ d / (b * sin_lb) ^ k) -
      Real.log ((derivative^[k] (Chebyshev.T ℝ d)).eval 1) =
      Real.log (((d : ℝ) + k) / (d : ℝ)) + Real.log ((2 * k).factorial : ℝ) -
        (k : ℝ) * Real.log (2 * (k : ℝ)) +
        (((d : ℝ) + k) / 2) * Real.log ((d : ℝ) + k) -
        (((d : ℝ) - k) / 2) * Real.log ((d : ℝ) - k) -
        Real.log (((d + k).factorial : ℝ) / (m.factorial : ℝ)) -
        (k : ℝ) * Real.log sin_lb := by
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have h2kf : ((2 * k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hdkf : ((d + k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [hTd_fac,
      Real.log_div (by positivity) (by positivity),
      Real.log_mul hkf (pow_pos hR_pos d).ne',
      mul_pow, Real.log_mul (pow_pos hb_pos k).ne' (pow_pos hsin_pos k).ne',
      Real.log_pow sin_lb k, hlog_R, hlog_b,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (div_ne_zero hdkf hmf),
      Real.log_div (by positivity) h2kf,
      Real.log_mul (by positivity) hkf, Real.log_pow 2 k,
      Real.log_mul (by norm_num) hkR.ne',
      Real.log_div hdR.ne' hdpk_pos.ne',
      Real.log_div hdpk_pos.ne' hdR.ne']
    ring
  have hst := log_factorial_le_stirling (n := 2 * k) (by omega)
  have hhs := log_factorial_div_ge_halfShift (a := m) (b := d + k) hm3 (by omega)
  have h2k_cast : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
  have hdpk_cast : ((d + k : ℕ) : ℝ) = (d : ℝ) + k := by push_cast; ring
  rw [h2k_cast] at hst
  rw [hdpk_cast, hm_eq] at hhs
  set u : ℝ := (k : ℝ) / (d : ℝ)
  have hu_pos : 0 < u := div_pos hkR hdR
  have hu_lt1 : u < 1 := (div_lt_one hdR).mpr (by exact_mod_cast (by omega : k < d))
  set φu : ℝ := (1 + u) * Real.log (1 + u) - (1 - u) * Real.log (1 - u) - 2 * u * Real.log 2
  have hlog_rewrite :
      (k : ℝ) * Real.log (2 * (k : ℝ)) - (((d : ℝ) + k) / 2) * Real.log ((d : ℝ) + k) +
        (((d : ℝ) - k) / 2) * Real.log ((d : ℝ) - k) - (k : ℝ) * Real.log sin_lb =
      (k : ℝ) * Real.log (u / sin_lb) - ((d : ℝ) / 2) * φu := by
    have h1 : (d : ℝ) + k = (d : ℝ) * (1 + u) := by simp only [u]; field_simp [hdR.ne']
    have h2 : (d : ℝ) - k = (d : ℝ) * (1 - u) := by simp only [u]; field_simp [hdR.ne']
    have h3 : (k : ℝ) = (d : ℝ) * u := by simp only [u]; field_simp [hdR.ne']
    rw [Real.log_mul (by norm_num) hkR.ne', Real.log_div hu_pos.ne' hsin_pos.ne',
      h1, h2, Real.log_mul hdR.ne' (by linarith), Real.log_mul hdR.ne' (by linarith),
      show Real.log (k : ℝ) = Real.log (d : ℝ) + Real.log u by
        rw [h3, Real.log_mul hdR.ne' hu_pos.ne']]
    simp only [φu]
    rw [h3]
    ring
  have hU_bound : Real.log ((k.factorial : ℝ) * R ^ d / (b * sin_lb) ^ k) -
      Real.log ((derivative^[k] (Chebyshev.T ℝ d)).eval 1) ≤
      Real.log (3 * Real.exp 4 / 64) +
        (1 / 2 : ℝ) * Real.log (2 * (k : ℝ) * (((d : ℝ) + k) / (d : ℝ)) ^ 2 *
          (((d : ℝ) - k + 1 / 2) / ((d : ℝ) + k + 1 / 2))) -
        (k : ℝ) * Real.log (sin_lb / u) - ((d : ℝ) / 2) * φu := by
    have hlog_comb :
        Real.log (((d : ℝ) + k) / (d : ℝ)) + (1 / 2 : ℝ) * Real.log (2 * (k : ℝ)) -
          (1 / 2 : ℝ) * Real.log (((d : ℝ) + k + 1 / 2) / ((d : ℝ) - k + 1 / 2)) =
        (1 / 2 : ℝ) * Real.log (2 * (k : ℝ) * (((d : ℝ) + k) / (d : ℝ)) ^ 2 *
          (((d : ℝ) - k + 1 / 2) / ((d : ℝ) + k + 1 / 2))) := by
      conv_rhs =>
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_div (by positivity) (by positivity),
          Real.log_div (by positivity) (by positivity)]
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity)]
      push_cast
      ring
    have hlog_inv : Real.log (u / sin_lb) = -Real.log (sin_lb / u) := by
      rw [Real.log_div hu_pos.ne' hsin_pos.ne', Real.log_div hsin_pos.ne' hu_pos.ne']; ring
    rw [hlog_diff]
    have h1 : Real.log (((d : ℝ) + k) / (d : ℝ)) + Real.log ((2 * k).factorial : ℝ) -
        (k : ℝ) * Real.log (2 * (k : ℝ)) +
        (((d : ℝ) + k) / 2) * Real.log ((d : ℝ) + k) -
        (((d : ℝ) - k) / 2) * Real.log ((d : ℝ) - k) -
        Real.log (((d + k).factorial : ℝ) / (m.factorial : ℝ)) -
        (k : ℝ) * Real.log sin_lb ≤
        Real.log (3 * Real.exp 4 / 64) +
        (Real.log (((d : ℝ) + k) / (d : ℝ)) + (1 / 2 : ℝ) * Real.log (2 * (k : ℝ)) -
          (1 / 2 : ℝ) * Real.log (((d : ℝ) + k + 1 / 2) / ((d : ℝ) - k + 1 / 2))) +
        ((k : ℝ) * Real.log (2 * (k : ℝ)) - (((d : ℝ) + k) / 2) * Real.log ((d : ℝ) + k) +
          (((d : ℝ) - k) / 2) * Real.log ((d : ℝ) - k) - (k : ℝ) * Real.log sin_lb) := by
      linarith only [hst, hhs]
    rw [hlog_comb, hlog_rewrite, hlog_inv] at h1
    linarith only [h1]
  suffices hneg : Real.log ((k.factorial : ℝ) * R ^ d / (b * sin_lb) ^ k) -
      Real.log ((derivative^[k] (Chebyshev.T ℝ d)).eval 1) ≤ 0 by linarith only [hneg]
  refine hU_bound.trans ?_
  by_cases hcase : 3 * k ≤ 2 * d
  · exact interior_markov_case1 hk2 hk3 hcase
  · exact interior_markov_case2 hk3 (by omega)

end Cslib.Analysis.MarkovBrothersHigher
