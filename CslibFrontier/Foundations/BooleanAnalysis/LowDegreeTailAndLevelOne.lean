/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.LevelK
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegreeMoments
import CslibFrontier.Foundations.BooleanAnalysis.Hypercontractivity
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tight `(q - 1)` Low-Degree Tail, Sharp `[-1, 1]` Level-1 Inequality, and Non-Vacuity Thresholds

This module strengthens the low-degree tail and Level-`k` / Level-1 inequalities on the Boolean
cube `ι → Bool` beyond the indicator-only bounds in
`CslibFrontier.Foundations.BooleanAnalysis.LevelK`, the constant-16 `[-1, 1]` bound in
`CslibFrontier.Foundations.BooleanAnalysis.LevelOneInequality`, and the `√(2 e) ^ k`-threshold
tail bound in `CslibFrontier.Foundations.BooleanAnalysis.LowDegreeMoments`:

1. **Tight `(q - 1)` Bonami tail**: choosing `q = 1 + t ^ (2 / k) / e` instead of
   `q = t ^ (2 / k) / e` avoids the `log (q - 1) ≤ log q` loss in `LowDegreeMoments`, gaining an
   exact factor `e ^ (-k / 2)` and widening the valid threshold from `√(2 e) ^ k` to `e ^ (k / 2)`.
2. **Exact optimal-`q` Bonami-vs-Chebyshev threshold**: for `k ≥ 1` and `t > 0`, the direct
   Bonami–Markov tail `(√(q - 1) ^ k / t) ^ q` beats Chebyshev `t ^ (-2)` for some `q ≥ 2` if and
   only if `t ^ (2 / k) > e ^ 2`.
3. **`[-1, 1]`-valued Level-`k` and sharp Level-1 inequalities**: Small-Set Expansion and the
   Level-`k` inequalities extend from `{0, 1}`-indicators to all `[-1, 1]`-valued functions with
   `α = 𝔼 |f|`. The sharp `2 α² ln (1 / α)` Level-1 bound extends to `[0, 1]`-valued functions,
   while a literal `2 α² ln (1 / α)` extension to `[-1, 1]` fails on `Fin 3 → Bool`
   (`α = 1/4`, `W¹ = 3/16`); decomposing `f = f⁺ - f⁻` and applying binary-entropy concavity gives
   the sharp `[-1, 1]`-valued Level-1 bound `W¹[f] ≤ 2 α² ln (2 / α)` (cf.
   [ImpagliazzoMooreRussell2014] for the entropic proof of the Level-1 / Chang inequality)
   together with its variance-guarded form.
4. **Exact optimal-`ρ` Level-`k` non-vacuity threshold**: for `k ≥ 1` and `0 < α < 1`,
   `inf_{ρ ∈ (0, 1]} α ^ (2 / (1 + ρ)) / ρ ^ k < α` holds if and only if `α < e ^ (-2 k)`.

## Main results

* `Cslib.BitString.dens_le_rpow_of_lowDegree`: direct Bonami–Markov tail `(√(q - 1) ^ k / t) ^ q`
  for `q ≥ 2`.
* `Cslib.BitString.dens_le_exp_neg_half_mul_exp_neg_mul_rpow`: tight `(q - 1)` Bonami low-degree
  tail bound `e ^ (-k / 2) exp (-(k / (2 e)) t ^ (2 / k))` for `t ≥ e ^ (k / 2)`.
* `Cslib.BitString.exists_bonami_tail_lt_chebyshev_iff`: exact Bonami-vs-Chebyshev threshold
  `t ^ (2 / k) > e ^ 2`.
* `Cslib.BitString.noiseStability_le_expect_abs_rpow_of_abs_le_one`: `[-1, 1]`-valued Small-Set
  Expansion `Stab_ρ[f] ≤ (𝔼 |f|) ^ (2 / (1 + ρ))`.
* `Cslib.BitString.sum_filter_card_le_fourierCoeff_sq_le_log_pow_of_abs_le_one`: Level-`k`
  inequalities for `[-1, 1]`-valued functions.
* `Cslib.BitString.levelWeight_one_le_of_mem_Icc`: sharp Level-1 inequality
  `W¹[g] ≤ 2 (𝔼 g)² ln (1 / 𝔼 g)` for `[0, 1]`-valued functions.
* `Cslib.BitString.levelWeight_one_le_two_mul_sq_mul_log_two_div`: sharp `[-1, 1]`-valued Level-1
  inequality `W¹[f] ≤ 2 (𝔼 |f|)² ln (2 / 𝔼 |f|)`.
* `Cslib.BitString.levelWeight_one_le_min_variance_and_imr14`: variance-guarded `[-1, 1]`-valued
  Level-1 inequality `W¹[f] ≤ min (Var[f]) (2 (𝔼 |f|)² ln (2 / 𝔼 |f|))`.
* `Cslib.BitString.exists_abs_le_one_levelWeight_one_gt_two_mul_sq_mul_log_inv_fin3`:
  counterexample on `Fin 3 → Bool` refuting a literal `2 (𝔼 |f|)² ln (1 / 𝔼 |f|)` Level-1 bound
  on `[-1, 1]`.
* `Cslib.BitString.exists_levelK_rpow_lt_self_iff`: exact optimal-`ρ` Level-`k` non-vacuity
  threshold `α < e ^ (-2 k)`.

## References

* [R. Impagliazzo, C. Moore, A. Russell, *An Entropic Proof of Chang's
  Inequality*][ImpagliazzoMooreRussell2014]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset Real Filter
open scoped BigOperators Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Direct Bonami–Markov tail and tight `(q - 1)` tail bound -/

/-- **Direct Bonami–Markov tail bound**: for any `f ∈ lowDegree ℝ ι k` with `‖f‖_2 > 0`,
every `q ≥ 2`, and every `t > 0`, `Pr[|f| ≥ t ‖f‖_2] ≤ (√(q - 1) ^ k / t) ^ q`. -/
theorem dens_le_rpow_of_lowDegree {k : ℕ} {f : (ι → Bool) → ℝ} (hf : f ∈ lowDegree ℝ ι k)
    (hf0 : 0 < lpNorm 2 f) {q t : ℝ} (hq : 2 ≤ q) (ht : 0 < t) :
    (dens {x | t * lpNorm 2 f ≤ |f x|} : ℝ) ≤ (√(q - 1) ^ k / t) ^ q := by
  classical
  set N := lpNorm 2 f with hN
  have hqpos : 0 < q := by linarith
  have hbon := lpNorm_le_sqrt_pow_mul_lpNorm_two hq hf
  rw [← hN] at hbon
  have hsub : ({x | t * N ≤ |f x|} : Finset (ι → Bool)) ⊆
      ({x | (t * N) ^ q ≤ |f x| ^ q} : Finset (ι → Bool)) := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact Real.rpow_le_rpow (by positivity) hx hqpos.le
  have hmain : (t * N) ^ q * (dens ({x | t * N ≤ |f x|} : Finset (ι → Bool)) : ℝ) ≤
      (√(q - 1) ^ k * N) ^ q := by
    have hd : (dens ({x | t * N ≤ |f x|} : Finset (ι → Bool)) : ℝ) ≤
        (dens ({x | (t * N) ^ q ≤ |f x| ^ q} : Finset (ι → Bool)) : ℝ) :=
      mod_cast dens_le_dens hsub
    have hmark := Fintype.mul_dens_filter_le_expect (fun x : ι → Bool => by positivity)
      ((t * N) ^ q) (f := fun x => |f x| ^ q)
    have hlp : 𝔼 x, |f x| ^ q = lpNorm q f ^ q := (lpNorm_rpow hqpos.ne' f).symm
    have hpow := Real.rpow_le_rpow (lpNorm_nonneg _ _) hbon hqpos.le
    calc (t * N) ^ q * (dens ({x | t * N ≤ |f x|} : Finset (ι → Bool)) : ℝ)
        ≤ (t * N) ^ q * (dens ({x | (t * N) ^ q ≤ |f x| ^ q} : Finset (ι → Bool)) : ℝ) :=
          mul_le_mul_of_nonneg_left hd (by positivity)
      _ ≤ 𝔼 x, |f x| ^ q := hmark
      _ = lpNorm q f ^ q := hlp
      _ ≤ (√(q - 1) ^ k * N) ^ q := hpow
  rw [Real.mul_rpow ht.le hf0.le, Real.mul_rpow (by positivity) hf0.le] at hmain
  have hNq : 0 < N ^ q := Real.rpow_pos_of_pos hf0 q
  have htq : 0 < t ^ q := Real.rpow_pos_of_pos ht q
  rw [Real.div_rpow (by positivity) ht.le, le_div_iff₀ htq]
  nlinarith [hmain, hNq]

/-- **Tight `(q - 1)` Bonami low-degree tail bound**: for `f ∈ lowDegree ℝ ι k` with `‖f‖_2 > 0`
and `t ≥ e ^ (k / 2)`, `Pr[|f| ≥ t ‖f‖_2] ≤ e ^ (-k / 2) exp (-(k / (2 e)) t ^ (2 / k))`.
Upgrades `dens_le_exp_neg_mul_rpow` by the factor `e ^ (-k / 2)` and widens the threshold from
`√(2 e) ^ k` to `e ^ (k / 2)`. -/
theorem dens_le_exp_neg_half_mul_exp_neg_mul_rpow {k : ℕ} {f : (ι → Bool) → ℝ}
    (hf : f ∈ lowDegree ℝ ι k) (hf0 : 0 < lpNorm 2 f) {t : ℝ} (ht : Real.exp (k / 2 : ℝ) ≤ t) :
    (dens {x | t * lpNorm 2 f ≤ |f x|} : ℝ) ≤
      Real.exp (-(k / 2 : ℝ)) * Real.exp (-(k / (2 * Real.exp 1) * t ^ (2 / k : ℝ))) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.cast_zero, zero_div, neg_zero, Real.exp_zero, zero_mul, one_mul]
    exact_mod_cast dens_le_one
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have ht0 : 0 < t := lt_of_lt_of_le (Real.exp_pos _) ht
  set s := t ^ (2 / k : ℝ)
  have hspos : 0 < s := Real.rpow_pos_of_pos ht0 _
  have hlogs : Real.log s = 2 / k * Real.log t := Real.log_rpow ht0 _
  have hlogt : (k : ℝ) / 2 ≤ Real.log t := by
    have h := Real.log_le_log (Real.exp_pos _) ht
    rwa [Real.log_exp] at h
  set q := 1 + s / Real.exp 1 with hq
  have hq1_pos : 0 < s / Real.exp 1 := div_pos hspos he
  have hs_ge_e : Real.exp 1 ≤ s := by
    rw [← Real.log_le_log_iff he hspos, Real.log_exp, hlogs, div_mul_eq_mul_div,
      le_div_iff₀ hkpos]
    linarith
  have hq2 : 2 ≤ q := by
    have : 1 ≤ s / Real.exp 1 := (one_le_div he).2 hs_ge_e
    rw [hq]
    linarith
  have hqsub : q - 1 = s / Real.exp 1 := by
    rw [hq]
    ring
  have hmarkov := dens_le_rpow_of_lowDegree hf hf0 hq2 ht0
  refine hmarkov.trans ?_
  have hbase : 0 < √(q - 1) ^ k / t := div_pos (pow_pos (Real.sqrt_pos.2 (by linarith)) _) ht0
  rw [Real.rpow_def_of_pos hbase, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  rw [Real.log_div (pow_pos (Real.sqrt_pos.2 (by linarith)) _).ne' ht0.ne', Real.log_pow,
    Real.log_sqrt (by linarith), hqsub, Real.log_div hspos.ne' he.ne', hlogs, Real.log_exp]
  have hsimp : (k : ℝ) * ((2 / k * Real.log t - 1) / 2) - Real.log t = -(k / 2) := by
    field_simp
    ring
  rw [hsimp, hq]
  have hlin : -(k / 2 : ℝ) * (1 + s / Real.exp 1) =
      -(k / 2 : ℝ) + -(k / (2 * Real.exp 1) * s) := by
    field_simp
    ring
  exact hlin.le

/-! ### Exact optimal-`q` Bonami-vs-Chebyshev threshold -/

/-- For all `u > 0`, `2 u < (2 + u) log (1 + u)`. -/
private theorem two_mul_lt_two_add_mul_log_one_add {u : ℝ} (hu : 0 < u) :
    2 * u < (2 + u) * Real.log (1 + u) := by
  let g : ℝ → ℝ := fun x => (2 + x) * Real.log (1 + x) - 2 * x
  have hstrict : StrictMonoOn g (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ fun x hx => ?_
    · refine ((continuousOn_const.add continuousOn_id).mul ?_).sub
        (continuousOn_const.mul continuousOn_id)
      exact Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id) fun x hx => by
        have hx0 : 0 ≤ x := Set.mem_Ici.1 hx
        change 1 + x ≠ 0
        linarith
    · rw [interior_Ici] at hx
      have hx0 : 0 < x := Set.mem_Ioi.1 hx
      have hx1 : 0 < 1 + x := by linarith
      have hd1 : HasDerivAt (fun x : ℝ => 2 + x) 1 x := by
        simpa using (hasDerivAt_id x).const_add 2
      have hd2 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + x)) x := by
        simpa [one_div] using ((hasDerivAt_id x).const_add 1).log hx1.ne'
      have hd3 : HasDerivAt (fun x : ℝ => 2 * x) 2 x := by
        simpa using (hasDerivAt_id x).const_mul 2
      have hd : HasDerivAt g (Real.log (1 + x) - x / (1 + x)) x := by
        convert (hd1.mul hd2).sub hd3 using 1
        field_simp
        ring
      rw [hd.deriv]
      have hlog_inv : Real.log (1 + x)⁻¹ < (1 + x)⁻¹ - 1 :=
        Real.log_lt_sub_one_of_pos (inv_pos.2 hx1) fun h => by
          have : 1 + x = 1 := inv_eq_one.1 h
          linarith
      rw [Real.log_inv] at hlog_inv
      have heq : 1 - (1 + x)⁻¹ = x / (1 + x) := by
        field_simp
        ring
      linarith
  have h0 := hstrict (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (le_of_lt hu)) hu
  simp only [g, add_zero, Real.log_one, mul_zero, sub_zero] at h0
  linarith

/-- **Exact Bonami-vs-Chebyshev threshold**: for `k ≥ 1` and `t > 0`, the optimal-`q` Bonami–Markov
tail `(√(q - 1) ^ k / t) ^ q` beats Chebyshev `t ^ (-2)` for some `q ≥ 2` if and only if
`t ^ (2 / k) > e ^ 2`. -/
theorem exists_bonami_tail_lt_chebyshev_iff {k : ℕ} (hk : 0 < k) {t : ℝ} (ht : 0 < t) :
    (∃ q : ℝ, 2 ≤ q ∧ (√(q - 1) ^ k / t) ^ q < t ^ (-2 : ℝ)) ↔
      Real.exp 2 < t ^ (2 / k : ℝ) := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  set v := t ^ (2 / k : ℝ)
  have hvpos : 0 < v := Real.rpow_pos_of_pos ht _
  have hlogv : Real.log v = 2 / k * Real.log t := Real.log_rpow ht _
  have hiff (q : ℝ) (hq : 2 ≤ q) :
      (√(q - 1) ^ k / t) ^ q < t ^ (-2 : ℝ) ↔
        q * Real.log (q - 1) < (q - 2) * Real.log v := by
    have hq1 : 0 < q - 1 := by linarith
    have hb : 0 < √(q - 1) ^ k / t := div_pos (pow_pos (Real.sqrt_pos.2 hq1) _) ht
    rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos hb q) (Real.rpow_pos_of_pos ht _),
      Real.log_rpow hb, Real.log_rpow ht,
      Real.log_div (pow_pos (Real.sqrt_pos.2 hq1) _).ne' ht.ne',
      Real.log_pow, Real.log_sqrt hq1.le, hlogv]
    have hscale : q * ((k : ℝ) * (Real.log (q - 1) / 2) - Real.log t) - (-2 * Real.log t) =
        (k / 2 : ℝ) * (q * Real.log (q - 1) - (q - 2) * (2 / k * Real.log t)) := by
      field_simp
      ring
    constructor <;> intro h <;> nlinarith [hscale, div_pos hkpos two_pos]
  constructor
  · rintro ⟨q, hq, hlt⟩
    rw [hiff q hq] at hlt
    rcases hq.eq_or_lt with rfl | hqgt
    · norm_num at hlt
    · set u := q - 2
      have hu : 0 < u := by linarith
      have h2u := two_mul_lt_two_add_mul_log_one_add hu
      have hqeq : q = 2 + u := by ring
      rw [hqeq, show 2 + u - 1 = 1 + u by ring] at hlt
      have h2lt : 2 < Real.log v := by nlinarith
      rw [← Real.log_lt_log_iff (Real.exp_pos 2) hvpos, Real.log_exp]
      exact h2lt
  · intro hv
    have h2lt : 2 < Real.log v := by
      have h := Real.log_lt_log (Real.exp_pos 2) hv
      rwa [Real.log_exp] at h
    set u := (Real.log v - 2) / 2 with hu_def
    have hu : 0 < u := div_pos (by linarith) two_pos
    have huv : 2 + u < Real.log v := by
      rw [hu_def]
      linarith
    refine ⟨2 + u, by linarith, (hiff (2 + u) (by linarith)).2 ?_⟩
    have hlog_le : Real.log (1 + u) ≤ u := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)]
    rw [show 2 + u - 1 = 1 + u by ring, show 2 + u - 2 = u by ring]
    nlinarith [hlog_le, huv, hu]

/-! ### `[-1, 1]`-valued Level-`k` and sharp Level-1 inequalities -/

/-- For any `[-1, 1]`-valued function `f` and `0 ≤ ρ ≤ 1`,
`Stab_ρ[f] ≤ (𝔼 |f|) ^ (2 / (1 + ρ))`. -/
theorem noiseStability_le_expect_abs_rpow_of_abs_le_one {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    {f : (ι → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    noiseStability ρ f ≤ (𝔼 x, |f x|) ^ (2 / (1 + ρ)) := by
  have h1ρ : 0 < 1 + ρ := by linarith
  have hlp : lpNorm (1 + ρ) f ^ 2 ≤ (𝔼 x, |f x|) ^ (2 / (1 + ρ)) := by
    rw [lpNorm, ← Real.rpow_two, ← Real.rpow_mul (expect_abs_rpow_nonneg _ _), inv_mul_eq_div]
    refine Real.rpow_le_rpow (expect_abs_rpow_nonneg _ _) ?_ (by positivity)
    refine expect_le_expect fun x _ => ?_
    rcases (abs_nonneg (f x)).eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow h1ρ.ne']
    · exact (Real.rpow_le_rpow_of_exponent_ge hpos (hf x) (by linarith)).trans_eq (Real.rpow_one _)
  exact (noiseStability_le_lpNorm_sq hρ hρ' f).trans hlp

/-- Analytic step for Level-`k` inequalities: at `ρ = k / (2 log α⁻¹) > 0`,
`α ^ (2 / (1 + ρ)) / ρ ^ k ≤ (2 e / k · log α⁻¹) ^ k α²`. -/
private theorem rpow_two_div_one_add_div_pow_le {k : ℕ} {α : ℝ} (hk : 0 < k)
    (hα₀ : 0 < α) (hα₁ : α < 1) :
    let ρ := (k : ℝ) / (2 * Real.log α⁻¹)
    α ^ (2 / (1 + ρ)) / ρ ^ k ≤ (2 * Real.exp 1 / k * Real.log α⁻¹) ^ k * α ^ 2 := by
  intro ρ
  have hkr : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hL : 0 < Real.log α⁻¹ := Real.log_pos ((one_lt_inv₀ hα₀).2 hα₁)
  have hρ₀ : 0 < ρ := div_pos hkr (mul_pos two_pos hL)
  have hge : 2 * (1 - ρ) ≤ 2 / (1 + ρ) := (le_div_iff₀ (by linarith)).2 (by nlinarith)
  have hexp : α ^ (2 / (1 + ρ)) ≤ α ^ 2 * Real.exp k := by
    refine (Real.rpow_le_rpow_of_exponent_ge hα₀ hα₁.le hge).trans_eq ?_
    rw [show 2 * (1 - ρ) = (2 : ℝ) + -(2 * ρ) by ring, Real.rpow_add hα₀, Real.rpow_two,
      Real.rpow_def_of_pos hα₀]
    congr 2
    rw [show Real.log α = -Real.log α⁻¹ by simp]
    dsimp only [ρ]
    field_simp
    exact div_self (by simpa only [one_div] using hL.ne')
  refine (div_le_div_of_nonneg_right hexp (pow_nonneg hρ₀.le k)).trans_eq ?_
  have hbase : 2 * Real.exp 1 / k * Real.log α⁻¹ = Real.exp 1 / ρ := by
    dsimp only [ρ]
    field_simp
  rw [hbase, div_pow (Real.exp 1) ρ k, ← Real.exp_natCast_mul, mul_one]
  ring

/-- **Level-`k` Inequalities for `[-1, 1]`-valued functions**: if `|f x| ≤ 1` everywhere and
`1 ≤ k ≤ 2 ln (1 / 𝔼 |f|)`, then `W^{≤k}[f] ≤ (2 e / k · ln (1 / 𝔼 |f|)) ^ k (𝔼 |f|)²`
[ODonnell2014]. -/
theorem sum_filter_card_le_fourierCoeff_sq_le_log_pow_of_abs_le_one {k : ℕ} (hk : 0 < k)
    {f : (ι → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (hkα : (k : ℝ) ≤ 2 * Real.log (𝔼 x, |f x|)⁻¹) :
    ∑ S with #S ≤ k, fourierCoeff f S ^ 2 ≤
      (2 * Real.exp 1 / k * Real.log (𝔼 x, |f x|)⁻¹) ^ k * (𝔼 x, |f x|) ^ 2 := by
  set α := 𝔼 x, |f x|
  have hkr : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hL : 0 < Real.log α⁻¹ := by linarith
  have hα₀ : 0 < α := (expect_nonneg fun x _ => abs_nonneg (f x)).lt_of_ne' fun h => by
    rw [show α = 0 from h, inv_zero, Real.log_zero] at hL
    exact lt_irrefl 0 hL
  have hα₁ : α < 1 := (Real.log_neg_iff hα₀).1 (by rw [Real.log_inv] at hL; linarith)
  set ρ := (k : ℝ) / (2 * Real.log α⁻¹)
  have hρ₀ : 0 < ρ := div_pos hkr (mul_pos two_pos hL)
  have hρ₁ : ρ ≤ 1 := (div_le_one (mul_pos two_pos hL)).2 hkα
  have hW := (pow_mul_sum_filter_card_le_le_noiseStability hρ₀.le hρ₁ k f).trans
    (noiseStability_le_expect_abs_rpow_of_abs_le_one hρ₀.le hρ₁ hf)
  have hdiv : ∑ S with #S ≤ k, fourierCoeff f S ^ 2 ≤ α ^ (2 / (1 + ρ)) / ρ ^ k :=
    (le_div_iff₀ (pow_pos hρ₀ k)).2 ((mul_comm _ _).trans_le hW)
  exact hdiv.trans (rpow_two_div_one_add_div_pow_le hk hα₀ hα₁)

/-- Helper bound for `[0, 1]`-valued functions: `W¹[g] ≤ (α ^ (2 / (1 + ρ)) - α²) / ρ`. -/
private theorem levelWeight_one_le_rpow_of_mem_Icc {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    {g : (ι → Bool) → ℝ} (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) :
    levelWeight 1 g ≤ ((𝔼 x, g x) ^ (2 / (1 + ρ)) - (𝔼 x, g x) ^ 2) / ρ := by
  have hW : (𝔼 x, g x) ^ 2 + ρ * levelWeight 1 g ≤ noiseStability ρ g := by
    rcases (Fintype.card ι).eq_zero_or_pos with hι | hι
    · rw [levelWeight_eq_zero_of_card_lt (by omega), mul_zero, add_zero]
      exact sq_expect_le_noiseStability hρ.le g
    · rw [noiseStability_eq_sum_levelWeight, ← levelWeight_zero g]
      have h01 := add_le_sum (s := range (Fintype.card ι + 1))
        (f := fun k => ρ ^ k * levelWeight k g)
        (fun k _ => mul_nonneg (pow_nonneg hρ.le k) (levelWeight_nonneg k g))
        (mem_range.2 (by omega)) (mem_range.2 (by omega)) zero_ne_one
      simpa only [pow_zero, one_mul, pow_one] using h01
  have habs : ∀ x, |g x| ≤ 1 := fun x => (abs_of_nonneg (hg0 x)).trans_le (hg1 x)
  have hstab := noiseStability_le_expect_abs_rpow_of_abs_le_one hρ.le hρ' habs
  have hge : (𝔼 x, |g x|) = 𝔼 x, g x := expect_congr rfl fun x _ => abs_of_nonneg (hg0 x)
  rw [hge] at hstab
  rw [le_div_iff₀ hρ, mul_comm]
  linarith

/-- Derivative of `ρ ↦ α ^ (2 / (1 + ρ))` at `0` is `2 α² ln (1 / α)`. -/
private theorem hasDerivAt_rpow_two_div_one_add {α : ℝ} (hα : 0 < α) :
    HasDerivAt (fun ρ : ℝ => α ^ (2 / (1 + ρ))) (2 * α ^ 2 * Real.log α⁻¹) 0 := by
  have hdiv : HasDerivAt (fun ρ : ℝ => 2 / (1 + ρ)) (-2) 0 := by
    simpa [div_eq_mul_inv] using
      (((hasDerivAt_id (0 : ℝ)).const_add 1).inv (by norm_num)).const_mul 2
  convert hdiv.const_rpow hα using 1
  rw [Real.log_inv]
  norm_num
  ring

/-- **Sharp Level-1 Inequality for `[0, 1]`-valued functions**: if `0 ≤ g x ≤ 1` everywhere, then
`W¹[g] ≤ 2 (𝔼 g)² ln (1 / 𝔼 g)` [ODonnell2014]. -/
theorem levelWeight_one_le_of_mem_Icc {g : (ι → Bool) → ℝ} (hg0 : ∀ x, 0 ≤ g x)
    (hg1 : ∀ x, g x ≤ 1) :
    levelWeight 1 g ≤ 2 * (𝔼 x, g x) ^ 2 * Real.log (𝔼 x, g x)⁻¹ := by
  set α := 𝔼 x, g x
  rcases (expect_nonneg fun x _ => hg0 x : (0 : ℝ) ≤ α).eq_or_lt with hα | hα
  · have h := levelWeight_one_le_rpow_of_mem_Icc zero_lt_one le_rfl hg0 hg1
    rw [show (𝔼 x, g x) = 0 from hα.symm] at h
    rw [show α = 0 from hα.symm]
    simpa using h
  have hlim := (hasDerivAt_rpow_two_div_one_add hα).tendsto_slope_zero_right
  simp only [zero_add, add_zero, smul_eq_mul, div_one, Real.rpow_two] at hlim
  exact ge_of_tendsto hlim <|
    Filter.eventually_of_mem (Ioc_mem_nhdsGT zero_lt_one) fun ρ hρ => by
      simpa only [div_eq_inv_mul] using levelWeight_one_le_rpow_of_mem_Icc hρ.1 hρ.2 hg0 hg1

/-- Binary-entropy inequality: for `a, b > 0`,
`a ln(1/a) + b ln(1/b) ≤ (a + b) ln(2 / (a + b))`. -/
private theorem mul_log_inv_add_mul_log_inv_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * Real.log a⁻¹ + b * Real.log b⁻¹ ≤ (a + b) * Real.log (2 / (a + b)) := by
  have hab : 0 < a + b := by linarith
  have hstep (x : ℝ) (hx : 0 < x) :
      x * (Real.log x⁻¹ - Real.log (2 / (a + b))) ≤ (a + b) / 2 - x := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos hab (mul_pos two_pos hx))
    have hl : Real.log ((a + b) / (2 * x)) = Real.log x⁻¹ - Real.log (2 / (a + b)) := by
      rw [Real.log_div hab.ne' (mul_pos two_pos hx).ne', Real.log_mul two_ne_zero hx.ne',
        Real.log_inv, Real.log_div two_ne_zero hab.ne']
      ring
    rw [hl] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hx.le
    have he : x * ((a + b) / (2 * x) - 1) = (a + b) / 2 - x := by field_simp
    linarith
  linarith [hstep a ha, hstep b hb]

/-- Triangle inequality for the `L²` norm of degree-one Fourier coefficients:
`W¹[g - h] ≤ (√W¹[g] + √W¹[h])²`. -/
private theorem levelWeight_one_sub_le_sq_sqrt_add (g h : (ι → Bool) → ℝ) :
    levelWeight 1 (fun x => g x - h x) ≤ (√(levelWeight 1 g) + √(levelWeight 1 h)) ^ 2 := by
  rw [levelWeight_one, levelWeight_one, levelWeight_one]
  have hfc (i : ι) : fourierCoeff (fun x => g x - h x) {i} =
      fourierCoeff g {i} - fourierCoeff h {i} := by
    simp only [fourierCoeff, sub_mul, expect_sub_distrib]
  simp_rw [hfc]
  have hexp : ∑ i : ι, (fourierCoeff g {i} - fourierCoeff h {i}) ^ 2 =
      (∑ i, fourierCoeff g {i} ^ 2) + (∑ i, fourierCoeff h {i} ^ 2) -
        2 * ∑ i, fourierCoeff g {i} * fourierCoeff h {i} := by
    simp only [sub_sq, sum_sub_distrib, sum_add_distrib, ← mul_sum, mul_assoc]
    ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun i : ι => fourierCoeff g {i})
    (fun i : ι => fourierCoeff h {i})
  have hSg : 0 ≤ ∑ i : ι, fourierCoeff g {i} ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hSh : 0 ≤ ∑ i : ι, fourierCoeff h {i} ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hprod : -(∑ i : ι, fourierCoeff g {i} * fourierCoeff h {i}) ≤
      √(∑ i, fourierCoeff g {i} ^ 2) * √(∑ i, fourierCoeff h {i} ^ 2) := by
    have hsq : (-(∑ i : ι, fourierCoeff g {i} * fourierCoeff h {i})) ^ 2 ≤
        (√(∑ i, fourierCoeff g {i} ^ 2) * √(∑ i, fourierCoeff h {i} ^ 2)) ^ 2 := by
      rw [neg_sq, mul_pow, Real.sq_sqrt hSg, Real.sq_sqrt hSh]
      exact hcs
    nlinarith [sq_nonneg (-(∑ i : ι, fourierCoeff g {i} * fourierCoeff h {i}) -
      √(∑ i, fourierCoeff g {i} ^ 2) * √(∑ i, fourierCoeff h {i} ^ 2)),
      mul_nonneg (Real.sqrt_nonneg (∑ i, fourierCoeff g {i} ^ 2))
        (Real.sqrt_nonneg (∑ i, fourierCoeff h {i} ^ 2))]
  rw [hexp, add_sq, Real.sq_sqrt hSg, Real.sq_sqrt hSh]
  linarith

/-- Degenerate helper: a `[0, 1]`-valued function with zero expectation has zero degree-one weight,
so if `W¹[f] ≤ (√W¹[z] + √W¹[u])²` with `𝔼 z = 0`, then `W¹[f] ≤ 2 (𝔼 u)² ln (2 / 𝔼 u)`. -/
private theorem levelWeight_one_le_imr14_of_zero_side {f z u : (ι → Bool) → ℝ}
    (hz0 : ∀ x, 0 ≤ z x) (hz1 : ∀ x, z x ≤ 1) (hEz : (𝔼 x, z x) = 0)
    (hu0 : ∀ x, 0 ≤ u x) (hu1 : ∀ x, u x ≤ 1)
    (htri : levelWeight 1 f ≤ (√(levelWeight 1 z) + √(levelWeight 1 u)) ^ 2) :
    levelWeight 1 f ≤ 2 * (𝔼 x, u x) ^ 2 * Real.log (2 / 𝔼 x, u x) := by
  have hWz : levelWeight 1 z = 0 := by
    have h := levelWeight_one_le_of_mem_Icc hz0 hz1
    rw [hEz] at h
    exact le_antisymm (by simpa using h) (levelWeight_nonneg 1 z)
  rw [hWz, Real.sqrt_zero, zero_add, Real.sq_sqrt (levelWeight_nonneg 1 u)] at htri
  have hWu := levelWeight_one_le_of_mem_Icc hu0 hu1
  rcases (expect_nonneg fun x _ => hu0 x : (0 : ℝ) ≤ 𝔼 x, u x).eq_or_lt with h0 | hpos
  · rw [← h0] at hWu ⊢
    simpa using htri.trans hWu
  · refine (htri.trans hWu).trans ?_
    have hlog : Real.log (𝔼 x, u x)⁻¹ ≤ Real.log (2 / 𝔼 x, u x) :=
      Real.log_le_log (inv_pos.2 hpos)
        (by rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right one_le_two hpos.le)
    nlinarith [sq_nonneg (𝔼 x, u x)]

/-- Two-sided Cauchy–Schwarz and binary-entropy step for
`levelWeight_one_le_two_mul_sq_mul_log_two_div`. -/
private theorem levelWeight_one_le_imr14_of_pos_sides {f fp fm : (ι → Bool) → ℝ}
    (hfp0 : ∀ x, 0 ≤ fp x) (hfp1 : ∀ x, fp x ≤ 1)
    (hfm0 : ∀ x, 0 ≤ fm x) (hfm1 : ∀ x, fm x ≤ 1)
    (ha_pos : 0 < 𝔼 x, fp x) (hb_pos : 0 < 𝔼 x, fm x)
    (htri : levelWeight 1 f ≤ (√(levelWeight 1 fp) + √(levelWeight 1 fm)) ^ 2) :
    levelWeight 1 f ≤
      2 * ((𝔼 x, fp x) + 𝔼 x, fm x) ^ 2 * Real.log (2 / ((𝔼 x, fp x) + 𝔼 x, fm x)) := by
  set a := 𝔼 x, fp x
  set b := 𝔼 x, fm x
  have ha1 : a ≤ 1 := (expect_le_expect fun x _ => hfp1 x).trans_eq (Fintype.expect_const 1)
  have hb1 : b ≤ 1 := (expect_le_expect fun x _ => hfm1 x).trans_eq (Fintype.expect_const 1)
  have hLa : 0 ≤ Real.log a⁻¹ := by
    rw [Real.log_inv]
    linarith [Real.log_nonpos ha_pos.le ha1]
  have hLb : 0 ≤ Real.log b⁻¹ := by
    rw [Real.log_inv]
    linarith [Real.log_nonpos hb_pos.le hb1]
  have hsqrt_bound (u : (ι → Bool) → ℝ) (hu : 0 < 𝔼 x, u x)
      (hW : levelWeight 1 u ≤ 2 * (𝔼 x, u x) ^ 2 * Real.log (𝔼 x, u x)⁻¹) :
      √(levelWeight 1 u) ≤ √2 * ((𝔼 x, u x) * √(Real.log (𝔼 x, u x)⁻¹)) := by
    refine (Real.sqrt_le_sqrt hW).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul two_pos.le, Real.sqrt_sq hu.le, mul_assoc]
  have hsqrt_le : √(levelWeight 1 fp) + √(levelWeight 1 fm) ≤
      √2 * (a * √(Real.log a⁻¹) + b * √(Real.log b⁻¹)) := by
    linarith [hsqrt_bound fp ha_pos (levelWeight_one_le_of_mem_Icc hfp0 hfp1),
      hsqrt_bound fm hb_pos (levelWeight_one_le_of_mem_Icc hfm0 hfm1)]
  have hcs : (a * √(Real.log a⁻¹) + b * √(Real.log b⁻¹)) ^ 2 ≤
      (a + b) * (a * Real.log a⁻¹ + b * Real.log b⁻¹) := by
    have hdiff : (a + b) * (a * Real.log a⁻¹ + b * Real.log b⁻¹) -
        (a * √(Real.log a⁻¹) + b * √(Real.log b⁻¹)) ^ 2 =
        a * b * (√(Real.log a⁻¹) - √(Real.log b⁻¹)) ^ 2 := by
      ring_nf
      rw [Real.sq_sqrt hLa, Real.sq_sqrt hLb]
      ring
    linarith [hdiff, mul_nonneg (mul_nonneg ha_pos.le hb_pos.le)
      (sq_nonneg (√(Real.log a⁻¹) - √(Real.log b⁻¹)))]
  calc levelWeight 1 f ≤ (√(levelWeight 1 fp) + √(levelWeight 1 fm)) ^ 2 := htri
    _ ≤ (√2 * (a * √(Real.log a⁻¹) + b * √(Real.log b⁻¹))) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsqrt_le 2
    _ = 2 * (a * √(Real.log a⁻¹) + b * √(Real.log b⁻¹)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt two_pos.le]
    _ ≤ 2 * ((a + b) * (a * Real.log a⁻¹ + b * Real.log b⁻¹)) := by nlinarith
    _ ≤ 2 * ((a + b) * ((a + b) * Real.log (2 / (a + b)))) := by
        nlinarith [mul_le_mul_of_nonneg_left (mul_log_inv_add_mul_log_inv_le ha_pos hb_pos)
          (add_nonneg ha_pos.le hb_pos.le)]
    _ = 2 * (a + b) ^ 2 * Real.log (2 / (a + b)) := by ring

/-- **Sharp Level-1 Inequality for `[-1, 1]`-valued functions**: for every
`f : (ι → Bool) → ℝ` with `|f x| ≤ 1` everywhere, `W¹[f] ≤ 2 (𝔼 |f|)² ln (2 / 𝔼 |f|)`
([ODonnell2014]; cf. [ImpagliazzoMooreRussell2014]). Refines the `{0, 1}`-indicator bound by
replacing `ln (1 / α)` (which fails on `[-1, 1]`, see
`exists_abs_le_one_levelWeight_one_gt_two_mul_sq_mul_log_inv_fin3`) with the sharp `ln (2 / α)`
via `f = f⁺ - f⁻` and binary-entropy concavity. -/
theorem levelWeight_one_le_two_mul_sq_mul_log_two_div {f : (ι → Bool) → ℝ}
    (hf : ∀ x, |f x| ≤ 1) :
    levelWeight 1 f ≤ 2 * (𝔼 x, |f x|) ^ 2 * Real.log (2 / 𝔼 x, |f x|) := by
  let fp : (ι → Bool) → ℝ := fun x => max (f x) 0
  let fm : (ι → Bool) → ℝ := fun x => max (-f x) 0
  have hfp0 : ∀ x, 0 ≤ fp x := fun x => le_max_right _ _
  have hfm0 : ∀ x, 0 ≤ fm x := fun x => le_max_right _ _
  have hfp1 : ∀ x, fp x ≤ 1 := fun x => max_le ((le_abs_self _).trans (hf x)) zero_le_one
  have hfm1 : ∀ x, fm x ≤ 1 := fun x => max_le ((neg_le_abs _).trans (hf x)) zero_le_one
  have hsub : f = fun x => fp x - fm x := funext fun x => by
    dsimp only [fp, fm]
    rcases le_total 0 (f x) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]
      ring
    · rw [max_eq_right h, max_eq_left (by linarith)]
      ring
  have habs : (fun x => |f x|) = fun x => fp x + fm x := funext fun x => by
    dsimp only [fp, fm]
    rcases le_total 0 (f x) with h | h
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]
      ring
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]
      ring
  have hα : (𝔼 x, |f x|) = (𝔼 x, fp x) + 𝔼 x, fm x := by
    rw [habs, expect_add_distrib]
  have htri : levelWeight 1 f ≤ (√(levelWeight 1 fp) + √(levelWeight 1 fm)) ^ 2 := by
    conv_lhs => rw [hsub]
    exact levelWeight_one_sub_le_sq_sqrt_add fp fm
  rw [hα]
  rcases (expect_nonneg fun x _ => hfp0 x).eq_or_lt with ha_zero | ha_pos
  · rw [← ha_zero, zero_add]
    exact levelWeight_one_le_imr14_of_zero_side hfp0 hfp1 ha_zero.symm hfm0 hfm1 htri
  · rcases (expect_nonneg fun x _ => hfm0 x).eq_or_lt with hb_zero | hb_pos
    · rw [← hb_zero, add_zero]
      exact levelWeight_one_le_imr14_of_zero_side hfm0 hfm1 hb_zero.symm hfp0 hfp1
        (by rwa [add_comm] at htri)
    · exact levelWeight_one_le_imr14_of_pos_sides hfp0 hfp1 hfm0 hfm1 ha_pos hb_pos htri

/-- **Variance-guarded sharp Level-1 bound**: for every `[-1, 1]`-valued `f`,
`W¹[f] ≤ min (Var[f]) (2 (𝔼 |f|)² ln (2 / 𝔼 |f|))`. Avoids looseness on small fractional functions
such as `f = (1/10) x₀`. -/
theorem levelWeight_one_le_min_variance_and_imr14 {f : (ι → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    levelWeight 1 f ≤
      min (𝔼 x, (f x - 𝔼 y, f y) ^ 2)
        (2 * (𝔼 x, |f x|) ^ 2 * Real.log (2 / 𝔼 x, |f x|)) := by
  refine le_min ?_ (levelWeight_one_le_two_mul_sq_mul_log_two_div hf)
  rw [levelWeight, expect_sub_expect_sq_eq_sum_fourierCoeff_sq]
  refine sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) (fun _ _ _ => sq_nonneg _)
  rw [mem_filter] at hS ⊢
  exact ⟨mem_univ S, (card_pos.1 (by omega)).ne_empty⟩

/-- **Refutation of a literal `2 α² ln (1 / α)` Level-1 bound on `[-1, 1]`**: refutes extending
the `{0, 1}`-indicator bound `2 α² ln (1 / α)` [ODonnell2014] verbatim to `[-1, 1]`-valued
functions on `Fin 3 → Bool`. The antipodal indicator of `{000, 111}` satisfies `|f x| ≤ 1`,
`α = 𝔼 |f| = 1/4`, and `W¹[f] = 3/16 > 2 α² ln (1 / α)`. -/
theorem exists_abs_le_one_levelWeight_one_gt_two_mul_sq_mul_log_inv_fin3 :
    ∃ f : (Fin 3 → Bool) → ℝ, (∀ x, |f x| ≤ 1) ∧
      (𝔼 x, |f x|) = 1 / 4 ∧
      2 * (𝔼 x, |f x|) ^ 2 * Real.log (𝔼 x, |f x|)⁻¹ < levelWeight 1 f := by
  let f : (Fin 3 → Bool) → ℝ := fun x =>
    if x = fun _ => false then 1 else if x = fun _ => true then -1 else 0
  have hne : (fun _ : Fin 3 => false) ≠ fun _ => true := fun h =>
    Bool.false_ne_true (congrFun h 0)
  have hexpect_two (g : (Fin 3 → Bool) → ℝ)
      (h0 : g (fun _ => false) = 1) (h1 : g (fun _ => true) = 1)
      (hrest : ∀ x, x ≠ (fun _ => false) → x ≠ (fun _ => true) → g x = 0) :
      (𝔼 x, g x) = 1 / 4 := by
    rw [Fintype.expect_eq_sum_div_card]
    have hcard : (Fintype.card (Fin 3 → Bool) : ℝ) = 8 := by norm_num
    have hsum : (∑ x : Fin 3 → Bool, g x) = 2 := by
      have heq : (∑ x : Fin 3 → Bool, g x) = ∑ x : Fin 3 → Bool,
          ((if x = fun _ => false then (1 : ℝ) else 0) +
            (if x = fun _ => true then (1 : ℝ) else 0)) := by
        refine sum_congr rfl fun x _ => ?_
        by_cases hx0 : x = fun _ => false
        · subst hx0
          simp only [ite_true, hne, ite_false, add_zero, h0]
        · by_cases hx1 : x = fun _ => true
          · subst hx1
            simp only [hx0, ite_false, ite_true, zero_add, h1]
          · simp only [hx0, hx1, ite_false, add_zero, hrest x hx0 hx1]
      rw [heq, sum_add_distrib, sum_ite_eq', sum_ite_eq']
      simp only [mem_univ, ite_true]
      norm_num
    rw [hcard, hsum]
    norm_num
  have hbd : ∀ x, |f x| ≤ 1 := fun x => by
    dsimp only [f]
    split_ifs <;> norm_num
  have hα : (𝔼 x, |f x|) = 1 / 4 :=
    hexpect_two (fun x => |f x|) (by simp [f]) (by simp [f, hne.symm])
      (fun x hx0 hx1 => by simp [f, hx0, hx1])
  have hfc (i : Fin 3) : fourierCoeff f {i} = 1 / 4 :=
    hexpect_two (fun x => f x * chi ℝ {i} x)
      (by simp [f, chi_singleton, signVal])
      (by simp [f, hne.symm, chi_singleton, signVal])
      (fun x hx0 hx1 => by simp [f, hx0, hx1])
  have hw1 : levelWeight 1 f = 3 / 16 := by
    rw [levelWeight_one]
    simp only [hfc, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  refine ⟨f, hbd, hα, ?_⟩
  rw [hα, hw1, show (1 / 4 : ℝ)⁻¹ = 2 ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
  have hlog2 : Real.log 2 < 3 / 4 := by linarith [Real.log_two_lt_d9]
  linarith

/-! ### Exact optimal-`ρ` Level-`k` non-vacuity threshold -/

/-- For all `t > 1`, `2 (t - 1) / (t + 1) < log t`. -/
private theorem two_mul_sub_div_add_lt_log {t : ℝ} (ht : 1 < t) :
    2 * (t - 1) / (t + 1) < Real.log t := by
  let g : ℝ → ℝ := fun x => Real.log x - 2 * (x - 1) / (x + 1)
  have hstrict : StrictMonoOn g (Set.Ici 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 1) ?_ fun x hx => ?_
    · refine (Real.continuousOn_log.mono fun x hx => ?_).sub ?_
      · have hx1 : 1 ≤ x := Set.mem_Ici.1 hx
        change x ≠ 0
        linarith
      · exact (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).div
          (continuousOn_id.add continuousOn_const) fun x hx => by
            have hx1 : 1 ≤ x := Set.mem_Ici.1 hx
            linarith
    · rw [interior_Ici] at hx
      have hxgt : 1 < x := Set.mem_Ioi.1 hx
      have hx0 : 0 < x := by linarith
      have hx1 : 0 < x + 1 := by linarith
      have hd1 : HasDerivAt Real.log (1 / x) x := by
        simpa [one_div] using Real.hasDerivAt_log hx0.ne'
      have hd2 : HasDerivAt (fun x : ℝ => 2 * (x - 1) / (x + 1)) (4 / (x + 1) ^ 2) x := by
        have hnum : HasDerivAt (fun x : ℝ => 2 * (x - 1)) 2 x := by
          simpa using ((hasDerivAt_id x).sub_const 1).const_mul 2
        have hden : HasDerivAt (fun x : ℝ => x + 1) 1 x := by
          simpa using (hasDerivAt_id x).add_const 1
        convert hnum.div hden hx1.ne' using 1
        ring
      have hd : HasDerivAt g ((x - 1) ^ 2 / (x * (x + 1) ^ 2)) x := by
        convert hd1.sub hd2 using 1
        field_simp
        ring
      rw [hd.deriv]
      exact div_pos (sq_pos_of_pos (by linarith)) (mul_pos hx0 (sq_pos_of_pos hx1))
  have h0 := hstrict (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (le_of_lt ht)) ht
  simp only [g, Real.log_one, sub_self, mul_zero, zero_div] at h0
  linarith

/-- Logarithmic reformulation of `α ^ (2 / (1 + ρ)) / ρ ^ k < α`. -/
private theorem levelK_rpow_div_lt_self_iff_log (k : ℕ) {α ρ : ℝ} (hα0 : 0 < α) (hρ0 : 0 < ρ) :
    α ^ (2 / (1 + ρ)) / ρ ^ k < α ↔
      (k : ℝ) * (-Real.log ρ) < (1 - ρ) / (1 + ρ) * Real.log α⁻¹ := by
  have h1ρ : 0 < 1 + ρ := by linarith
  rw [← Real.log_lt_log_iff (div_pos (Real.rpow_pos_of_pos hα0 _) (pow_pos hρ0 k)) hα0,
    Real.log_div (Real.rpow_pos_of_pos hα0 _).ne' (pow_pos hρ0 k).ne',
    Real.log_rpow hα0, Real.log_pow]
  have hlogα : Real.log α = -Real.log α⁻¹ := by simp
  rw [hlogα]
  have hrew : 2 / (1 + ρ) * -Real.log α⁻¹ - (k : ℝ) * Real.log ρ - -Real.log α⁻¹ =
      (k : ℝ) * (-Real.log ρ) - (1 - ρ) / (1 + ρ) * Real.log α⁻¹ := by
    field_simp
    ring
  constructor <;> intro h <;> linarith

/-- **Exact optimal-`ρ` Level-`k` non-vacuity threshold**: for `k ≥ 1` and `0 < α < 1`,
`inf_{ρ ∈ (0, 1]} α ^ (2 / (1 + ρ)) / ρ ^ k < α` holds if and only if `α < e ^ (-2 k)`. -/
theorem exists_levelK_rpow_lt_self_iff {k : ℕ} (hk : 0 < k) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ α ^ (2 / (1 + ρ)) / ρ ^ k < α) ↔
      α < Real.exp (-(2 * k : ℝ)) := by
  set L := Real.log α⁻¹
  have hL : 0 < L := Real.log_pos (one_lt_inv₀ hα0 |>.2 hα1)
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  constructor
  · rintro ⟨ρ, hρ0, hρ1, hlt⟩
    rw [levelK_rpow_div_lt_self_iff_log k hα0 hρ0] at hlt
    rcases hρ1.eq_or_lt with rfl | hρlt
    · simp only [Real.log_one, neg_zero, mul_zero, sub_self, zero_div, zero_mul,
        lt_self_iff_false] at hlt
    · have hlog := two_mul_sub_div_add_lt_log (one_lt_inv₀ hρ0 |>.2 hρlt)
      rw [Real.log_inv] at hlog
      have hfrac : 2 * (ρ⁻¹ - 1) / (ρ⁻¹ + 1) = 2 * ((1 - ρ) / (1 + ρ)) := by
        have h1ρ : 1 + ρ ≠ 0 := by linarith
        have h1ρi : ρ⁻¹ + 1 ≠ 0 := by positivity
        field_simp [hρ0.ne', h1ρ, h1ρi]
      rw [hfrac] at hlog
      have hpos : 0 < (1 - ρ) / (1 + ρ) := div_pos (by linarith) (by linarith)
      have h2kL : 2 * (k : ℝ) < L := by nlinarith
      rw [← Real.log_lt_log_iff hα0 (Real.exp_pos _), Real.log_exp]
      have : Real.log α = -L := by simp [L]
      linarith
  · intro hlt
    have h2kL : 2 * (k : ℝ) < L := by
      have h := Real.log_lt_log hα0 hlt
      rw [Real.log_exp, show Real.log α = -L by simp [L]] at h
      linarith
    set ρ := (1 + (k : ℝ) / (L - k)) / 2 with hρ_def
    have hLk : 0 < L - k := by linarith
    have hrat : (k : ℝ) / (L - k) < 1 := (div_lt_one hLk).2 (by linarith)
    have hρ0 : 0 < ρ := by positivity
    have hρ1 : ρ < 1 := by
      rw [hρ_def]
      linarith
    refine ⟨ρ, hρ0, hρ1.le, (levelK_rpow_div_lt_self_iff_log k hα0 hρ0).2 ?_⟩
    have hlog_le : -Real.log ρ ≤ (1 - ρ) / ρ := by
      have h := Real.log_le_sub_one_of_pos (inv_pos.2 hρ0)
      rw [Real.log_inv] at h
      have : ρ⁻¹ - 1 = (1 - ρ) / ρ := by field_simp [hρ0.ne']
      linarith
    have hstrict : (k : ℝ) * (1 + ρ) < ρ * L := by
      have h := (div_lt_iff₀ hLk).1 (by rw [hρ_def]; linarith : (k : ℝ) / (L - k) < ρ)
      linarith
    have hmul : (k : ℝ) * ((1 - ρ) / ρ) < (1 - ρ) / (1 + ρ) * L := by
      rw [show (k : ℝ) * ((1 - ρ) / ρ) = (1 - ρ) * ((k : ℝ) / ρ) by ring,
        show (1 - ρ) / (1 + ρ) * L = (1 - ρ) * (L / (1 + ρ)) by ring]
      refine mul_lt_mul_of_pos_left ?_ (by linarith)
      rw [div_lt_div_iff₀ hρ0 (by linarith)]
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hlog_le hkpos.le]

end Cslib.BitString
