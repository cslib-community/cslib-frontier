/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazParams
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Asymptotic Fan-In-`k` and Fan-In-`2` Harnik–Raz Lower Bounds

Derives explicit asymptotic lower bounds for `δ · 4^{hrEll k N}` as `N → ∞` from the
transcendental-free integer parameter schedule of
`CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazDefs` and
`CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazParams`
[HarnikRaz2000], [CavalarKumarRossman2022].

## Main results

* `Cslib.Circuits.Monotone.RealWPluck.eventually_hrN_upper`: eventual asymptotic upper bound
  `hrN k m ≤ 192 k · 2^{k(k-1)/2} (1 + α)^2 m^2 (log_2 m)^2`.
* `Cslib.Circuits.Monotone.RealWPluck.eventually_hrEll_ge`: `hrEll k N → ∞` as `N → ∞`.
* `Cslib.Circuits.Monotone.RealWPluck.harnikRaz_asymptotic_logb2_lb`: base-2 asymptotic bound for
  general `k ≥ 2` and `δ, ε > 0`.
* `Cslib.Circuits.Monotone.RealWPluck.harnikRaz_asymptotic_kary_lb`: combined base-2 and base-`e`
  asymptotic bounds for general `k ≥ 2` and the simplified fan-in-2 constants `1 / (4√3)`,
  `(ln 2)^2 / (4√3)`, and `1 / (8√3)` for exponentially weak advantage `δ = 2^{-hrEll 2 N}`.

## References

* [B. P. Cavalar, M. Kumar, and B. Rossman, *Monotone circuit lower bounds from robust
  sunflowers*][CavalarKumarRossman2022]
* [D. Harnik and R. Raz, *Higher lower bounds on monotone size*][HarnikRaz2000]
-/

public section

namespace Cslib.Circuits.Monotone.RealWPluck

private theorem real_log_eq_two_mul_log_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x = 2 * Real.log (Real.sqrt x) := by
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt (le_of_lt hx)
  rw [← hsq, Real.log_pow]; norm_num

private theorem real_log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h1 := real_log_eq_two_mul_log_sqrt hx
  have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  linarith

private theorem real_log_le_four_fourth_root {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by
  have h1 := real_log_eq_two_mul_log_sqrt hx
  have h2 := real_log_le_two_sqrt (Real.sqrt_pos.mpr hx)
  linarith

private theorem nat_le_real_logb2_of_pow_le {n m : ℕ} (h : 2 ^ n ≤ m) :
    (n : ℝ) ≤ Real.logb 2 (m : ℝ) := by
  have hpow : (2 : ℝ) ^ n ≤ (m : ℝ) := by exact_mod_cast h
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  unfold Real.logb
  rw [le_div_iff₀ hlog2]
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  linarith

private theorem eventually_hrL_hrB_le_logb2 (k : ℕ) (A α : ℝ) (hα : 0 < α) :
    ∃ M₀ : ℕ, ∀ m ≥ M₀,
      (hrL m : ℝ) + (hrB k m : ℝ) + A ≤ (1 + α) * Real.logb 2 (m : ℝ) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  let C1 : ℝ := (k : ℝ) + 12
  let C2 : ℝ := max 1 (2 * |A| / α)
  let C3 : ℝ := (4 * Real.sqrt 2 / (α * Real.log 2)) ^ 2
  let T : ℕ := Nat.ceil (max C1 (max C2 C3))
  refine ⟨max 2 (2 ^ T), fun m hm => ?_⟩
  have hm2 : 2 ≤ m := le_trans (le_max_left _ _) hm
  set x := Real.logb 2 (m : ℝ)
  have hx_ge_T : (T : ℝ) ≤ x := nat_le_real_logb2_of_pow_le (le_trans (le_max_right _ _) hm)
  have hx_ge_C1 : C1 ≤ x :=
    le_trans (le_trans (le_max_left _ _) (Nat.le_ceil _)) hx_ge_T
  have hx_ge_C2 : C2 ≤ x :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (Nat.le_ceil _)) hx_ge_T
  have hx_ge_C3 : C3 ≤ x :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (Nat.le_ceil _)) hx_ge_T
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hx_ge_C2)
  have hL_le : (hrL m : ℝ) ≤ x :=
    nat_le_real_logb2_of_pow_le (Nat.pow_log_le_self 2 (by omega))
  have hM_pos : (0 : ℝ) < (hrM k m : ℝ) := by unfold hrM; positivity
  have hM_le : (hrM k m : ℝ) ≤ 2 * x := by
    unfold hrM
    cast_linarith [hL_le, hx_ge_C1]
  have hB_le : (hrB k m : ℝ) ≤ 2 * Real.sqrt (2 * x) / Real.log 2 := by
    have h1 : (hrB k m : ℝ) ≤ Real.logb 2 (hrM k m : ℝ) :=
      nat_le_real_logb2_of_pow_le (Nat.pow_log_le_self 2 (by unfold hrM; omega))
    have h2 : Real.logb 2 (hrM k m : ℝ) ≤ 2 * Real.sqrt (hrM k m : ℝ) / Real.log 2 :=
      div_le_div_of_nonneg_right (real_log_le_two_sqrt hM_pos) (le_of_lt hlog2)
    have h3 : Real.sqrt (hrM k m : ℝ) ≤ Real.sqrt (2 * x) := Real.sqrt_le_sqrt hM_le
    calc (hrB k m : ℝ) ≤ 2 * Real.sqrt (hrM k m : ℝ) / Real.log 2 := le_trans h1 h2
      _ ≤ 2 * Real.sqrt (2 * x) / Real.log 2 :=
          div_le_div_of_nonneg_right (by linarith only [h3]) (le_of_lt hlog2)
  have hA_le : A ≤ (α / 2) * x := by
    have h2 : 2 * |A| ≤ x * α := (div_le_iff₀ hα).mp (le_trans (le_max_right _ _) hx_ge_C2)
    have h3 : A ≤ |A| := le_abs_self A
    linarith only [h2, h3]
  have hB_half : 2 * Real.sqrt (2 * x) / Real.log 2 ≤ (α / 2) * x := by
    have hsqrt_ge : 4 * Real.sqrt 2 / (α * Real.log 2) ≤ Real.sqrt x :=
      calc 4 * Real.sqrt 2 / (α * Real.log 2)
          = Real.sqrt ((4 * Real.sqrt 2 / (α * Real.log 2)) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx_ge_C3
    have hmul : 4 * Real.sqrt 2 ≤ Real.sqrt x * (α * Real.log 2) :=
      (div_le_iff₀ (mul_pos hα hlog2)).mp hsqrt_ge
    have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (le_of_lt hx_pos)
    rw [div_le_iff₀ hlog2, Real.sqrt_mul (by norm_num) x]
    have h4 : 4 * Real.sqrt 2 * Real.sqrt x ≤ (α * Real.log 2) * (Real.sqrt x * Real.sqrt x) :=
      calc 4 * Real.sqrt 2 * Real.sqrt x
          ≤ Real.sqrt x * (α * Real.log 2) * Real.sqrt x :=
            mul_le_mul_of_nonneg_right hmul (le_of_lt hsqrt_pos)
        _ = (α * Real.log 2) * (Real.sqrt x * Real.sqrt x) := by ring
    rw [hsq] at h4
    linarith only [h4]
  linarith only [hL_le, hB_le, hA_le, hB_half]

private theorem hrQ_lt_eight_mul {k m : ℕ} (hm : 1 ≤ m) :
    hrQ k m < 8 * 2 ^ (k * (k - 1) / 2) * hrR k m := by
  have hR_ge2 : 2 ≤ hrR k m := by unfold hrR hrM; nlinarith only [hm]
  have hclog_pos : 1 ≤ Nat.clog 2 (hrR k m) :=
    (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr (by rw [pow_zero]; omega)
  have hpow_lt : 2 ^ (Nat.clog 2 (hrR k m) - 1) < hrR k m :=
    (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega)
  have hpow_2r : 2 ^ Nat.clog 2 (hrR k m) < 2 * hrR k m := by
    have heq : Nat.clog 2 (hrR k m) = (Nat.clog 2 (hrR k m) - 1) + 1 := by omega
    conv_lhs => rw [heq, pow_succ]
    omega
  unfold hrQ hrBits
  calc 2 ^ (k * (k - 1) / 2 + 2 + Nat.clog 2 (hrR k m))
      = 4 * 2 ^ (k * (k - 1) / 2) * 2 ^ Nat.clog 2 (hrR k m) := by rw [pow_add, pow_add]; ring
    _ < 4 * 2 ^ (k * (k - 1) / 2) * (2 * hrR k m) :=
        Nat.mul_lt_mul_of_pos_left hpow_2r (by positivity)
    _ = 8 * 2 ^ (k * (k - 1) / 2) * hrR k m := by ring

/-- Eventual asymptotic upper bound on `hrN k m` in terms of `m^2 (log_2 m)^2`. -/
theorem eventually_hrN_upper {k : ℕ} (hk : 2 ≤ k) {α : ℝ} (hα : 0 < α) :
    ∃ M₀ : ℕ, ∀ m ≥ M₀,
      (hrN k m : ℝ) ≤
        192 * (k : ℝ) * (2 : ℝ) ^ (k * (k - 1) / 2) * (1 + α) ^ 2 *
          (m : ℝ) ^ 2 * (Real.logb 2 (m : ℝ)) ^ 2 := by
  set c := k * (k - 1) / 2
  obtain ⟨M₁, hM₁⟩ := eventually_hrL_hrB_le_logb2 k ((c : ℝ) + 9) α hα
  obtain ⟨M₂, hM₂⟩ := eventually_hrL_hrB_le_logb2 k ((k : ℝ) + 12) α hα
  refine ⟨max (max 10 k) (max M₁ M₂), fun m hm => ?_⟩
  have hm_ge : max 10 k ≤ m := le_trans (le_max_left _ _) hm
  have hm1 : M₁ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have hm2 : M₂ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
  have h10 : 10 ≤ m := le_trans (le_max_left 10 k) hm_ge
  have hb_le : (hrBits k m : ℝ) ≤ (1 + α) * Real.logb 2 (m : ℝ) := by
    have hnat : hrBits k m ≤ c + hrL m + hrB k m + 9 := hrBits_le_bound hk hm_ge
    exact le_trans (by cast_linarith [hnat]) (hM₁ m hm1)
  have hMB_le : (hrM k m : ℝ) + (hrB k m : ℝ) ≤ (1 + α) * Real.logb 2 (m : ℝ) := by
    rw [show (hrM k m : ℝ) + (hrB k m : ℝ) = (hrL m : ℝ) + (hrB k m : ℝ) + ((k : ℝ) + 12) by
      unfold hrM
      push_cast
      ring]
    exact hM₂ m hm2
  have hQ_lt : (hrQ k m : ℝ) ≤ 192 * (2 : ℝ) ^ c * (m : ℝ) * ((hrM k m : ℝ) + (hrB k m : ℝ)) := by
    have hnat : hrQ k m ≤ 8 * 2 ^ c * hrR k m :=
      le_of_lt (hrQ_lt_eight_mul (k := k) (by omega : 1 ≤ m))
    unfold hrR at hnat
    cast_linarith [hnat]
  have hlog_nonneg : 0 ≤ Real.logb 2 (m : ℝ) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m)))
      (le_of_lt (Real.log_pos (by norm_num)))
  rw [show (hrN k m : ℝ) = (k : ℝ) * (m : ℝ) * (hrBits k m : ℝ) * (hrQ k m : ℝ) by
    unfold hrN hrCol; push_cast; rfl]
  calc (k : ℝ) * (m : ℝ) * (hrBits k m : ℝ) * (hrQ k m : ℝ)
      ≤ (k : ℝ) * (m : ℝ) * ((1 + α) * Real.logb 2 (m : ℝ)) *
          (192 * (2 : ℝ) ^ c * (m : ℝ) * ((1 + α) * Real.logb 2 (m : ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hb_le (by positivity))
          (le_trans hQ_lt (mul_le_mul_of_nonneg_left hMB_le (by positivity)))
          (by positivity) (by positivity)
    _ = 192 * (k : ℝ) * (2 : ℝ) ^ c * (1 + α) ^ 2 * (m : ℝ) ^ 2 * (Real.logb 2 (m : ℝ)) ^ 2 := by
        ring

/-- For fixed `k ≥ 2`, `hrEll k N` eventually exceeds any threshold `M₀`. -/
theorem eventually_hrEll_ge {k : ℕ} (hk : 2 ≤ k) (M₀ : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, M₀ ≤ hrEll k N := by
  let M₁ := max M₀ (max 10 k)
  refine ⟨hrN k M₁, fun N hN => ?_⟩
  have hN_base : hrN k (max 10 k) ≤ N :=
    le_trans (hrN_mono_from hk le_rfl (le_max_right _ _)) hN
  have hmem : M₁ ∈ (Finset.Icc (max 10 k) N).filter (fun ℓ => hrN k ℓ ≤ N) :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨le_max_right _ _, le_trans (hrN_ge_self hk (by omega)) hN⟩, hN⟩
  have hEq : hrEll k N = ((Finset.Icc (max 10 k) N).filter (fun ℓ => hrN k ℓ ≤ N)).sup id := by
    unfold hrEll; simp only [hk, hN_base, and_self, ↓reduceIte]
  exact le_trans (le_max_left _ _) (hEq ▸ Finset.le_sup (f := id) hmem)

private theorem eventually_sqrt_div_logb2_ge (B : ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, B ≤ Real.sqrt (N : ℝ) / Real.logb 2 (N : ℝ) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  let K : ℕ := Nat.ceil (max 2 (4 * max 1 B / Real.log 2))
  refine ⟨max 2 (K ^ 4), fun N hN => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have hNK : K ^ 4 ≤ N := le_trans (le_max_right _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hfourth_ge : (K : ℝ) ≤ Real.sqrt (Real.sqrt (N : ℝ)) := by
    have h1 : ((K : ℝ) ^ 2) ^ 2 ≤ (N : ℝ) := by
      have hsq : ((K : ℝ) ^ 2) ^ 2 = (K ^ 4 : ℝ) := by ring
      rw [hsq]
      exact_mod_cast hNK
    have h2 : (K : ℝ) ^ 2 ≤ Real.sqrt (N : ℝ) :=
      calc (K : ℝ) ^ 2 = Real.sqrt (((K : ℝ) ^ 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt h1
    calc (K : ℝ) = Real.sqrt ((K : ℝ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (Real.sqrt (N : ℝ)) := Real.sqrt_le_sqrt h2
  have hs4_pos : 0 < Real.sqrt (Real.sqrt (N : ℝ)) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hN_pos)
  have hsq4 : Real.sqrt (Real.sqrt (N : ℝ)) * Real.sqrt (Real.sqrt (N : ℝ)) = Real.sqrt (N : ℝ) :=
    Real.mul_self_sqrt (le_of_lt (Real.sqrt_pos.mpr hN_pos))
  have hratio : Real.sqrt (Real.sqrt (N : ℝ)) / 4 ≤ Real.sqrt (N : ℝ) / Real.log (N : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hlogN_pos]
    calc Real.sqrt (Real.sqrt (N : ℝ)) * Real.log (N : ℝ)
        ≤ Real.sqrt (Real.sqrt (N : ℝ)) * (4 * Real.sqrt (Real.sqrt (N : ℝ))) :=
          mul_le_mul_of_nonneg_left (real_log_le_four_fourth_root hN_pos) (le_of_lt hs4_pos)
      _ = 4 * (Real.sqrt (Real.sqrt (N : ℝ)) * Real.sqrt (Real.sqrt (N : ℝ))) := by ring
      _ = Real.sqrt (N : ℝ) * 4 := by rw [hsq4]; ring
  have hB_le_K : B ≤ Real.log 2 * ((K : ℝ) / 4) := by
    have h1 : 4 * max 1 B ≤ (K : ℝ) * Real.log 2 :=
      (div_le_iff₀ hlog2).mp (le_trans (le_max_right _ _) (Nat.le_ceil _))
    have h2 : B ≤ max 1 B := le_max_right _ _
    linarith only [h1, h2]
  have hlogb_eq : Real.sqrt (N : ℝ) / Real.logb 2 (N : ℝ) =
      Real.log 2 * (Real.sqrt (N : ℝ) / Real.log (N : ℝ)) := by
    unfold Real.logb; rw [div_div_eq_mul_div, mul_comm]; ring
  rw [hlogb_eq]
  calc B ≤ Real.log 2 * ((K : ℝ) / 4) := hB_le_K
    _ ≤ Real.log 2 * (Real.sqrt (Real.sqrt (N : ℝ)) / 4) :=
        mul_le_mul_of_nonneg_left (by linarith only [hfourth_ge]) (le_of_lt hlog2)
    _ ≤ Real.log 2 * (Real.sqrt (N : ℝ) / Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hratio (le_of_lt hlog2)

private theorem sqrt_hrK_eq {k : ℕ} (hk : 2 ≤ k) :
    Real.sqrt (48 * (k : ℝ) * (2 : ℝ) ^ (k * (k - 1) / 2)) =
      4 * Real.sqrt (3 * (k : ℝ)) * (2 : ℝ) ^ ((k * (k - 1) : ℝ) / 4) := by
  have heven : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
    have h2 : 2 ∣ k * (k - 1) := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (m + m - 1), by ring⟩
      · exact ⟨(2 * m + 1) * m, by rw [Nat.add_sub_cancel]; ring⟩
    exact Nat.mul_div_cancel' h2
  have hpow_sq : ((2 : ℝ) ^ ((k * (k - 1) : ℝ) / 4)) ^ 2 = (2 : ℝ) ^ (k * (k - 1) / 2) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_natCast (2 : ℝ) (k * (k - 1) / 2)]
    congr 1
    have hnat : ((2 * (k * (k - 1) / 2) : ℕ) : ℝ) = ((k * (k - 1) : ℕ) : ℝ) := by
      exact_mod_cast heven
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k),
      Nat.cast_one] at hnat
    linarith only [hnat]
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
  calc 48 * (k : ℝ) * (2 : ℝ) ^ (k * (k - 1) / 2)
      = 16 * (3 * (k : ℝ)) * ((2 : ℝ) ^ ((k * (k - 1) : ℝ) / 4)) ^ 2 := by rw [hpow_sq]; ring
    _ = 16 * (Real.sqrt (3 * (k : ℝ))) ^ 2 * ((2 : ℝ) ^ ((k * (k - 1) : ℝ) / 4)) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
    _ = (4 * Real.sqrt (3 * (k : ℝ)) * (2 : ℝ) ^ ((k * (k - 1) : ℝ) / 4)) ^ 2 := by ring

/-- From the asymptotic upper bound on `hrN k (ℓ + 1)`, derive the linear lower bound
`(C_k / (1 + α)) · (√N / log_2 N) ≤ 2 ℓ + 2`. -/
private theorem harnikRaz_two_ell_lower_bound {k N : ℕ} (hk : 2 ≤ k) (hN2 : 2 ≤ N)
    (hN_base : hrN k (max 10 k) ≤ N) {α : ℝ} (hα : 0 < α)
    (hN_succ_ub : (hrN k (hrEll k N + 1) : ℝ) ≤
      192 * (k : ℝ) * (2 : ℝ) ^ (k * (k - 1) / 2) * (1 + α) ^ 2 *
        ((hrEll k N + 1 : ℕ) : ℝ) ^ 2 * (Real.logb 2 ((hrEll k N + 1 : ℕ) : ℝ)) ^ 2) :
    let C_k : ℝ := 1 / (2 * Real.sqrt (3 * (k : ℝ)) * (2 : ℝ) ^ ((k * (k - 1) : ℝ) / 4))
    (C_k / (1 + α)) * (Real.sqrt (N : ℝ) / Real.logb 2 (N : ℝ)) ≤ 2 * (hrEll k N : ℝ) + 2 := by
  intro C_k
  set ℓ := hrEll k N
  obtain ⟨hℓ_ge, hN_ℓ_le, hN_lt_succ⟩ := hrEll_spec hk hN_base
  have hsq_le_N : ((ℓ + 1 : ℕ) : ℝ) ^ 2 ≤ (N : ℝ) := by
    exact_mod_cast le_trans (hrN_ge_sq_succ hk (by omega)) hN_ℓ_le
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_cmp : 2 * Real.logb 2 ((ℓ + 1 : ℕ) : ℝ) ≤ Real.logb 2 (N : ℝ) := by
    unfold Real.logb
    have h1 := Real.log_le_log (by positivity) hsq_le_N
    rw [Real.log_pow, Nat.cast_ofNat] at h1
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h1 (le_of_lt hlog2)
  have hlog_ell_nonneg : 0 ≤ Real.logb 2 ((ℓ + 1 : ℕ) : ℝ) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ ℓ + 1))) (le_of_lt hlog2)
  have hlog_sq :
      (Real.logb 2 ((ℓ + 1 : ℕ) : ℝ)) ^ 2 ≤ (1 / 4 : ℝ) * (Real.logb 2 (N : ℝ)) ^ 2 := by
    have hsq := mul_self_le_mul_self (by linarith only [hlog_ell_nonneg]) hlog_cmp
    nlinarith only [hsq]
  set K := 48 * (k : ℝ) * (2 : ℝ) ^ (k * (k - 1) / 2)
  have hK_pos : 0 < K := by positivity
  have hN_ub : (N : ℝ) ≤ K * (1 + α) ^ 2 * ((ℓ + 1 : ℕ) : ℝ) ^ 2 * (Real.logb 2 (N : ℝ)) ^ 2 := by
    have h1 : (N : ℝ) ≤ (hrN k (ℓ + 1) : ℝ) := by exact_mod_cast le_of_lt hN_lt_succ
    calc (N : ℝ)
        ≤ 192 * (k : ℝ) * (2 : ℝ) ^ (k * (k - 1) / 2) * (1 + α) ^ 2 *
            ((ℓ + 1 : ℕ) : ℝ) ^ 2 * (Real.logb 2 ((ℓ + 1 : ℕ) : ℝ)) ^ 2 :=
          le_trans h1 hN_succ_ub
      _ ≤ 192 * (k : ℝ) * (2 : ℝ) ^ (k * (k - 1) / 2) * (1 + α) ^ 2 *
            ((ℓ + 1 : ℕ) : ℝ) ^ 2 * ((1 / 4 : ℝ) * (Real.logb 2 (N : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hlog_sq (by positivity)
      _ = K * (1 + α) ^ 2 * ((ℓ + 1 : ℕ) : ℝ) ^ 2 * (Real.logb 2 (N : ℝ)) ^ 2 := by
          dsimp only [K]
          ring
  have hlogN_pos : 0 < Real.logb 2 (N : ℝ) :=
    div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < N))) hlog2
  have hsqrtN :
      Real.sqrt (N : ℝ) ≤ Real.sqrt K * (1 + α) * ((ℓ + 1 : ℕ) : ℝ) * Real.logb 2 (N : ℝ) := by
    calc Real.sqrt (N : ℝ)
        ≤ Real.sqrt ((Real.sqrt K * (1 + α) * ((ℓ + 1 : ℕ) : ℝ) * Real.logb 2 (N : ℝ)) ^ 2) := by
          apply Real.sqrt_le_sqrt
          have hsqK : (Real.sqrt K) ^ 2 = K := Real.sq_sqrt (le_of_lt hK_pos)
          calc (N : ℝ) ≤ K * (1 + α) ^ 2 * ((ℓ + 1 : ℕ) : ℝ) ^ 2 * (Real.logb 2 (N : ℝ)) ^ 2 :=
                hN_ub
            _ = (Real.sqrt K * (1 + α) * ((ℓ + 1 : ℕ) : ℝ) * Real.logb 2 (N : ℝ)) ^ 2 := by
                rw [mul_pow, mul_pow, mul_pow, hsqK]
      _ = Real.sqrt K * (1 + α) * ((ℓ + 1 : ℕ) : ℝ) * Real.logb 2 (N : ℝ) :=
          Real.sqrt_sq (by positivity)
  have h2_div_sqrtK : 2 / Real.sqrt K = C_k := by
    rw [sqrt_hrK_eq hk]
    dsimp only [C_k]
    have hpos1 : (2 * Real.sqrt (3 * (k : ℝ)) * (2 : ℝ) ^ ((k * (k - 1) : ℝ) / 4)) ≠ 0 := by
      positivity
    field_simp [hpos1]
    ring
  have h1 := (div_le_iff₀ hlogN_pos).mpr hsqrtN
  have h2 : (C_k / (1 + α)) * (Real.sqrt K * (1 + α)) = 2 := by
    rw [← h2_div_sqrtK]
    have hK_ne : Real.sqrt K ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hK_pos)
    have hα_ne : 1 + α ≠ 0 := by positivity
    field_simp [hK_ne, hα_ne]
  calc (C_k / (1 + α)) * (Real.sqrt (N : ℝ) / Real.logb 2 (N : ℝ))
      ≤ (C_k / (1 + α)) * (Real.sqrt K * (1 + α) * ((ℓ + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ((C_k / (1 + α)) * (Real.sqrt K * (1 + α))) * ((ℓ + 1 : ℕ) : ℝ) := by ring
    _ = 2 * (ℓ : ℝ) + 2 := by
        rw [h2]
        push_cast
        ring

/-- Base-2 asymptotic lower bound on `log_2 (δ · 4^{hrEll k N})` for fixed `k ≥ 2`, `δ > 0`,
and `ε > 0` [HarnikRaz2000], [CavalarKumarRossman2022]. -/
theorem harnikRaz_asymptotic_logb2_lb {k : ℕ} (hk : 2 ≤ k) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (1 / (2 * Real.sqrt (3 * (k : ℝ)) * (2 : ℝ) ^ ((k * (k - 1) : ℝ) / 4)) - ε) *
          (Real.sqrt (N : ℝ) / Real.logb 2 (N : ℝ)) ≤
        Real.logb 2 (δ * (4 : ℝ) ^ (hrEll k N)) := by
  let C_k : ℝ := 1 / (2 * Real.sqrt (3 * (k : ℝ)) * (2 : ℝ) ^ ((k * (k - 1) : ℝ) / 4))
  have hCk_pos : 0 < C_k := by positivity
  let α : ℝ := ε / (2 * C_k)
  have hα_pos : 0 < α := by positivity
  obtain ⟨M₀, hM₀⟩ := eventually_hrN_upper hk hα_pos
  obtain ⟨N₁, hN₁⟩ := eventually_hrEll_ge hk M₀
  let B : ℝ := (2 + |Real.logb 2 δ|) / (ε / 2)
  obtain ⟨N₂, hN₂⟩ := eventually_sqrt_div_logb2_ge B
  rw [Filter.eventually_atTop]
  refine ⟨max (max 2 (hrN k (max 10 k))) (max N₁ N₂), fun N hN => ?_⟩
  have hN2_ge : 2 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN_base : hrN k (max 10 k) ≤ N :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN_N1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN_N2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  set ℓ := hrEll k N
  have hℓ_M0 : M₀ ≤ ℓ + 1 := le_trans (hN₁ N hN_N1) (Nat.le_succ ℓ)
  have h2ℓ_lb := harnikRaz_two_ell_lower_bound hk hN2_ge hN_base hα_pos (hM₀ (ℓ + 1) hℓ_M0)
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hgap_α : C_k - ε / 2 ≤ C_k / (1 + α) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + α)]
    have hCα : C_k * α = ε / 2 := by
      dsimp only [α]
      field_simp [ne_of_gt hCk_pos]
    nlinarith only [hCα, hε, hα_pos]
  have htail : 2 + |Real.logb 2 δ| ≤ (ε / 2) * (Real.sqrt (N : ℝ) / Real.logb 2 (N : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left (hN₂ N hN_N2) (by linarith only [hε] : 0 ≤ ε / 2)
    have h2 : (ε / 2) * B = 2 + |Real.logb 2 δ| := by
      dsimp only [B]
      field_simp [show ε / 2 ≠ 0 by linarith only [hε]]
    linarith only [h1, h2]
  have hlogb_val : Real.logb 2 (δ * (4 : ℝ) ^ ℓ) = Real.logb 2 δ + 2 * (ℓ : ℝ) := by
    unfold Real.logb
    rw [Real.log_mul (ne_of_gt hδ) (by positivity), Real.log_pow, add_div, Real.log_four_eq]
    congr 1
    field_simp [ne_of_gt hlog2]
  have habs_δ : -Real.logb 2 δ ≤ |Real.logb 2 δ| := neg_le_abs _
  have hlogN_pos : 0 < Real.logb 2 (N : ℝ) :=
    div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < N))) hlog2
  have hstep1 := mul_le_mul_of_nonneg_right hgap_α
    (by positivity : 0 ≤ Real.sqrt (N : ℝ) / Real.logb 2 (N : ℝ))
  rw [hlogb_val]
  linarith only [hstep1, h2ℓ_lb, htail, habs_δ]

private theorem harnikRaz_asymptotic_kary_pair {k : ℕ} (hk : 2 ≤ k) {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (1 / (2 * Real.sqrt (3 * (k : ℝ)) * (2 : ℝ) ^ ((k * (k - 1) : ℝ) / 4)) - ε) *
          (Real.sqrt (N : ℝ) / Real.logb 2 (N : ℝ)) ≤
        Real.logb 2 (δ * (4 : ℝ) ^ (hrEll k N)) ∧
      ((Real.log 2) ^ 2 /
            (2 * Real.sqrt (3 * (k : ℝ)) * (2 : ℝ) ^ ((k * (k - 1) : ℝ) / 4)) - ε) *
          (Real.sqrt (N : ℝ) / Real.log (N : ℝ)) ≤
        Real.log (δ * (4 : ℝ) ^ (hrEll k N)) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h1 := harnikRaz_asymptotic_logb2_lb hk hδ hε
  have h2 := harnikRaz_asymptotic_logb2_lb hk hδ (div_pos hε (pow_pos hlog2 2))
  filter_upwards [h1, h2] with N hN1 hN2
  refine ⟨hN1, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hN2 (le_of_lt hlog2)
  have hlog_eq : Real.log 2 * Real.logb 2 (δ * (4 : ℝ) ^ hrEll k N) =
      Real.log (δ * (4 : ℝ) ^ hrEll k N) := by
    unfold Real.logb
    exact mul_div_cancel₀ _ (ne_of_gt hlog2)
  have hlhs_eq :
      Real.log 2 *
        ((1 / (2 * Real.sqrt (3 * (k : ℝ)) * (2 : ℝ) ^ ((k * (k - 1) : ℝ) / 4)) -
          ε / Real.log 2 ^ 2) * (Real.sqrt (N : ℝ) / Real.logb 2 (N : ℝ))) =
      ((Real.log 2) ^ 2 /
            (2 * Real.sqrt (3 * (k : ℝ)) * (2 : ℝ) ^ ((k * (k - 1) : ℝ) / 4)) - ε) *
        (Real.sqrt (N : ℝ) / Real.log (N : ℝ)) := by
    unfold Real.logb
    field_simp [ne_of_gt hlog2]
  rwa [hlog_eq, hlhs_eq] at hmul

/-- **Explicit Asymptotic Fan-In-`k` and Fan-In-`2` Lower Bounds**
[HarnikRaz2000], [CavalarKumarRossman2022].
For every fixed `k ≥ 2`, fixed `δ > 0`, and `ε > 0`, eventually as `N → ∞`:
`log_2(δ · 4^{ℓ_k(N)}) ≥ (1 / (2 √(3k) · 2^{k(k-1)/4}) - ε) · √N / log_2 N` and
`ln(δ · 4^{ℓ_k(N)}) ≥ ((ln 2)^2 / (2 √(3k) · 2^{k(k-1)/4}) - ε) · √N / ln N`;
at `k = 2` the constants simplify to `1 / (4√3)` (base 2), `(ln 2)^2 / (4√3)` (base `e`),
and `1 / (8√3)` for exponentially weak advantage `δ = 2^{-ℓ_2(N)}`. -/
theorem harnikRaz_asymptotic_kary_lb :
    (∀ (k : ℕ), 2 ≤ k → ∀ (δ ε : ℝ), 0 < δ → 0 < ε →
      ∀ᶠ N : ℕ in Filter.atTop,
        (1 / (2 * Real.sqrt (3 * (k : ℝ)) * (2 : ℝ) ^ ((k * (k - 1) : ℝ) / 4)) - ε) *
            (Real.sqrt (N : ℝ) / Real.logb 2 (N : ℝ)) ≤
          Real.logb 2 (δ * (4 : ℝ) ^ (hrEll k N)) ∧
        ((Real.log 2) ^ 2 /
              (2 * Real.sqrt (3 * (k : ℝ)) * (2 : ℝ) ^ ((k * (k - 1) : ℝ) / 4)) - ε) *
            (Real.sqrt (N : ℝ) / Real.log (N : ℝ)) ≤
          Real.log (δ * (4 : ℝ) ^ (hrEll k N))) ∧
    (∀ (δ ε : ℝ), 0 < δ → 0 < ε →
      ∀ᶠ N : ℕ in Filter.atTop,
        (1 / (4 * Real.sqrt 3) - ε) * (Real.sqrt (N : ℝ) / Real.logb 2 (N : ℝ)) ≤
          Real.logb 2 (δ * (4 : ℝ) ^ (hrEll 2 N)) ∧
        ((Real.log 2) ^ 2 / (4 * Real.sqrt 3) - ε) * (Real.sqrt (N : ℝ) / Real.log (N : ℝ)) ≤
          Real.log (δ * (4 : ℝ) ^ (hrEll 2 N)) ∧
        (1 / (8 * Real.sqrt 3) - ε) * (Real.sqrt (N : ℝ) / Real.logb 2 (N : ℝ)) ≤
          Real.logb 2 ((2 : ℝ) ^ (hrEll 2 N))) := by
  refine ⟨fun _ hk _ _ hδ hε => harnikRaz_asymptotic_kary_pair hk hδ hε, fun δ ε hδ hε => ?_⟩
  have hconst2 :
      2 * Real.sqrt (3 * ((2 : ℕ) : ℝ)) * (2 : ℝ) ^ ((((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1)) / 4) =
        4 * Real.sqrt 3 := by
    rw [show ((((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1)) / 4) = (1 : ℝ) / 2 by norm_num,
      ← Real.sqrt_eq_rpow]
    have h2 : Real.sqrt (3 * ((2 : ℕ) : ℝ)) = Real.sqrt 3 * Real.sqrt 2 := by
      rw [← Real.sqrt_mul (by norm_num)]
      norm_num
    rw [h2]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc 2 * (Real.sqrt 3 * Real.sqrt 2) * Real.sqrt 2
        = 2 * Real.sqrt 3 * (Real.sqrt 2 * Real.sqrt 2) := by ring
      _ = 4 * Real.sqrt 3 := by
          rw [hsq]
          ring
  have h2a := harnikRaz_asymptotic_kary_pair (k := 2) le_rfl hδ hε
  have h2b := harnikRaz_asymptotic_kary_pair (k := 2) le_rfl (δ := 1) (ε := 2 * ε)
    (by norm_num) (by linarith)
  filter_upwards [h2a, h2b] with N hNa hNb
  rw [hconst2] at hNa hNb
  refine ⟨hNa.left, hNa.right, ?_⟩
  have hlog_half : Real.logb 2 ((2 : ℝ) ^ hrEll 2 N) =
      (1 / 2 : ℝ) * Real.logb 2 (1 * (4 : ℝ) ^ hrEll 2 N) := by
    unfold Real.logb
    rw [one_mul, Real.log_pow, Real.log_pow, Real.log_four_eq]
    ring
  rw [hlog_half]
  have hmul := mul_le_mul_of_nonneg_left hNb.left (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hlhs :
      (1 / 2 : ℝ) * ((1 / (4 * Real.sqrt 3) - 2 * ε) * (Real.sqrt (N : ℝ) / Real.logb 2 (N : ℝ))) =
      (1 / (8 * Real.sqrt 3) - ε) * (Real.sqrt (N : ℝ) / Real.logb 2 (N : ℝ)) := by ring
  rwa [hlhs] at hmul

end Cslib.Circuits.Monotone.RealWPluck
