/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/
module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.ArithmeticGeometricMean
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Gauss's integral for the arithmetic-geometric mean

For `a, b > 0` let

  `agmIntegral a b = integral over ℝ of 1 / sqrt ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2))`.

Both forms of [DLMF, eq. 19.8.4][DLMF] are versions of it: on `(0, ∞)` the substitution
`t = b tan theta` gives the integral over `[0, pi / 2]` of
`1 / sqrt (a ^ 2 cos ^ 2 theta + b ^ 2 sin ^ 2 theta)`, which is half of `agmIntegral a b`, and
`t = s ^ 2` turns the second form into `agmIntegral a b / pi`. Gauss's theorem is

  `agmIntegral a b = pi / agm a b`.

The proof is the classical one: the substitution `t ↦ (t - a b / t) / 2`, a bijection of
`(0, ∞)` onto `ℝ`, shows that the integral is unchanged by one AGM step
`(a, b) ↦ ((a + b) / 2, sqrt (a b))`; the integral is antitone in each parameter and equals
`pi / a` when `a = b`, so along the AGM sequences it is squeezed between `pi / a_n` and `pi / g_n`,
which both tend to `pi / agm a b`.

The file also bounds the integral for `a = 1` and `b = y > 0`:

  `log (1 / y) - log 2 ≤ pi / (2 agm 1 y)`   for `0 < y`,
  `pi / (2 agm 1 y) ≤ log (1 / y) + log 3 + 2 pi`   for `0 < y ≤ 1`,

from `(1 + t ^ 2) (t ^ 2 + y ^ 2) ≤ (1 + t) ^ 2 (t + y) ^ 2` on `(0, 1]` (lower bound for
`y < 1`, while for `1 ≤ y` the left-hand side is negative and the right-hand side is positive) and
`1 / sqrt (t ^ 2 + y ^ 2)`, with antiderivative `arsinh (t / y)`, on `(0, 1]` (upper bound). The
constants are not sharp; they suffice for the asymptotics of `agm 1 y` as `y → 0`
(`CslibFrontier.Foundations.Analysis.SpecialFunctions.AGMAsymptotics`).

## Main definitions

* `Real.agmIntegral a b`: the integral above.

## Main results

* `Real.agmIntegral_agm_step`: invariance under one AGM step.
* `Real.agmIntegral_self`: `agmIntegral a a = pi / a`.
* `Real.agmIntegral_eq_pi_div_agm`: Gauss's theorem `agmIntegral a b = pi / agm a b`.
* `Real.log_one_div_sub_log_two_le`, `Real.pi_div_two_agm_le`: lower and upper bounds on
  `pi / (2 agm 1 y)`.

## References

* [DLMF, section 19.8][DLMF]
-/

@[expose] public section

open MeasureTheory Set Filter Topology NNReal

namespace Real

/-- The integrand `1 / sqrt ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2))` of `agmIntegral`. -/
noncomputable def agmIntegrand (a b t : ℝ) : ℝ := (√((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2)))⁻¹

/-- Gauss's integral of `1 / sqrt ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2))` over `ℝ`; twice the integral
of [DLMF, eq. 19.8.4][DLMF] after `t = b tan theta`. It equals `pi / agm a b` for `a, b > 0`
(`agmIntegral_eq_pi_div_agm`). -/
noncomputable def agmIntegral (a b : ℝ) : ℝ := ∫ t, agmIntegrand a b t

variable {a b : ℝ}

/-- The integrand of `agmIntegral` is nonnegative. -/
lemma agmIntegrand_nonneg (a b t : ℝ) : 0 ≤ agmIntegrand a b t :=
  inv_nonneg.mpr (sqrt_nonneg _)

/-- The integrand of `agmIntegral` is symmetric in the two parameters. -/
lemma agmIntegrand_comm (a b t : ℝ) : agmIntegrand a b t = agmIntegrand b a t := by
  rw [agmIntegrand, agmIntegrand, mul_comm]

/-- The Cauchy kernel `1 / (t ^ 2 + m ^ 2)` is `m⁻² / (1 + (m⁻¹ t) ^ 2)`, the normalization of
Mathlib's `integrable_inv_one_add_mul_sq` and `integral_univ_inv_one_add_mul_sq`. -/
private lemma inv_sq_add_sq_eq {m : ℝ} (hm : m ≠ 0) :
    (fun t : ℝ => (t ^ 2 + m ^ 2)⁻¹) = fun t => (m ^ 2)⁻¹ * (1 + (m⁻¹ * t) ^ 2)⁻¹ := by
  funext t
  field_simp
  ring

/-- `t ↦ 1 / (t ^ 2 + m ^ 2)` is integrable for `m ≠ 0`. -/
private lemma integrable_inv_sq_add_sq {m : ℝ} (hm : m ≠ 0) :
    Integrable fun t : ℝ => (t ^ 2 + m ^ 2)⁻¹ := by
  rw [inv_sq_add_sq_eq hm]
  exact (integrable_inv_one_add_mul_sq (inv_ne_zero hm)).const_mul _

/-- The integral of `1 / (t ^ 2 + m ^ 2)` over `ℝ` is `pi / m` for `m > 0`. -/
private lemma integral_inv_sq_add_sq {m : ℝ} (hm : 0 < m) :
    ∫ t : ℝ, (t ^ 2 + m ^ 2)⁻¹ = π / m := by
  rw [inv_sq_add_sq_eq hm.ne', integral_const_mul, integral_univ_inv_one_add_mul_sq, abs_inv,
    abs_of_pos hm]
  field_simp

/-- For `0 < m ≤ a, b` the integrand is at most `1 / (t ^ 2 + m ^ 2)`. -/
private lemma agmIntegrand_le {m : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) (t : ℝ) :
    agmIntegrand a b t ≤ (t ^ 2 + m ^ 2)⁻¹ := by
  have h : t ^ 2 + m ^ 2 ≤ √((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2)) := by
    rw [← sqrt_sq (by positivity : 0 ≤ t ^ 2 + m ^ 2), sq]
    gcongr
  exact inv_anti₀ (by positivity) h

/-- For `a, b > 0` the integrand of `agmIntegral` is integrable on `ℝ`. -/
lemma integrable_agmIntegrand (ha : 0 < a) (hb : 0 < b) : Integrable (agmIntegrand a b) := by
  have hm := lt_min ha hb
  refine (integrable_inv_sq_add_sq hm.ne').mono' (by unfold agmIntegrand; fun_prop)
    (ae_of_all _ fun t => ?_)
  rw [norm_of_nonneg (agmIntegrand_nonneg a b t)]
  exact agmIntegrand_le hm (min_le_left _ _) (min_le_right _ _) t

/-- `agmIntegral a a = pi / a` for `a > 0`. -/
theorem agmIntegral_self (ha : 0 < a) : agmIntegral a a = π / a := by
  have e : agmIntegrand a a = fun t => (t ^ 2 + a ^ 2)⁻¹ := by
    funext t
    rw [agmIntegrand, ← sq, sqrt_sq (by positivity)]
  rw [agmIntegral, e, integral_inv_sq_add_sq ha]

/-- `agmIntegral` is antitone in each parameter on `(0, ∞)`. -/
private lemma agmIntegral_anti {a' b' : ℝ} (ha : 0 < a) (hb : 0 < b) (haa : a ≤ a')
    (hbb : b ≤ b') : agmIntegral a' b' ≤ agmIntegral a b := by
  refine integral_mono (integrable_agmIntegrand (ha.trans_le haa) (hb.trans_le hbb))
    (integrable_agmIntegrand ha hb) fun t => ?_
  refine inv_anti₀ (sqrt_pos.mpr (by positivity)) (sqrt_le_sqrt ?_)
  gcongr

/-- The integrand is even, so `agmIntegral a b` is twice the integral over `(0, ∞)`. -/
private lemma agmIntegral_eq_two_mul (a b : ℝ) :
    agmIntegral a b = 2 * ∫ t in Ioi 0, agmIntegrand a b t := by
  rw [← integral_comp_abs, agmIntegral]
  congr 1
  funext t
  simp only [agmIntegrand, sq_abs]

/-- The substitution `phi t = (t - c / t) / 2` maps `(0, ∞)` onto `ℝ`. -/
private lemma image_Ioi_sub_div {c : ℝ} (hc : 0 < c) :
    (fun t : ℝ => (t - c / t) / 2) '' Ioi 0 = univ := by
  refine eq_univ_of_forall fun u => ?_
  have h1 : |u| < √(u ^ 2 + c) := by
    rw [← sqrt_sq_eq_abs]
    exact sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have hpos : 0 < u + √(u ^ 2 + c) := by linarith [neg_abs_le u]
  refine ⟨u + √(u ^ 2 + c), hpos, ?_⟩
  have hs := sq_sqrt (by positivity : 0 ≤ u ^ 2 + c)
  field_simp
  nlinarith

/-- **Invariance under one AGM step:** `agmIntegral ((a + b) / 2) (sqrt (a b)) = agmIntegral a b`.
The substitution `t ↦ (t - a b / t) / 2` maps `(0, ∞)` onto `ℝ` and carries the integrand for
`((a + b) / 2, sqrt (a b))` to twice the integrand for `(a, b)`. -/
theorem agmIntegral_agm_step (ha : 0 < a) (hb : 0 < b) :
    agmIntegral ((a + b) / 2) √(a * b) = agmIntegral a b := by
  set c := a * b with hc_def
  have hc : 0 < c := mul_pos ha hb
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun t : ℝ => (t - c / t) / 2)
      ((1 + c / t ^ 2) / 2) (Ioi 0) t := by
    intro t ht
    have ht' : t ≠ 0 := (mem_Ioi.mp ht).ne'
    have h := ((hasDerivAt_id t).sub ((hasDerivAt_inv ht').const_mul c)).div_const 2
    have h' : HasDerivAt (fun t : ℝ => (t - c / t) / 2) ((1 + c / t ^ 2) / 2) t := by
      convert h using 1
      · funext x
        simp [div_eq_mul_inv]
      · field_simp
        ring
    exact h'.hasDerivWithinAt
  have hinj : InjOn (fun t : ℝ => (t - c / t) / 2) (Ioi 0) := by
    refine StrictMonoOn.injOn fun s hs t ht hst => ?_
    have : c / t < c / s := div_lt_div_of_pos_left hc hs hst
    change (s - c / s) / 2 < (t - c / t) / 2
    linarith
  have key : EqOn (fun t => |(1 + c / t ^ 2) / 2| • agmIntegrand ((a + b) / 2) √c ((t - c / t) / 2))
      (fun t => 2 * agmIntegrand a b t) (Ioi 0) := by
    intro t ht
    have ht : 0 < t := ht
    have hP : 0 ≤ (t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2) := by positivity
    have e : ((t - c / t) / 2) ^ 2 + ((a + b) / 2) ^ 2 =
        (t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2) / (4 * t ^ 2) := by
      rw [hc_def]; field_simp; ring
    have e' : ((t - c / t) / 2) ^ 2 + √c ^ 2 = ((t ^ 2 + c) / (2 * t)) ^ 2 := by
      rw [sq_sqrt hc.le]; field_simp; ring
    have hs : √((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2) / (4 * t ^ 2) * ((t ^ 2 + c) / (2 * t)) ^ 2) =
        √((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2)) * ((t ^ 2 + c) / (4 * t ^ 2)) := by
      rw [sqrt_mul (by positivity), sqrt_sq (by positivity), sqrt_div hP,
        sqrt_mul' _ (sq_nonneg _), sqrt_sq ht.le,
        show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
      field_simp
      ring
    have hQ : 0 < √((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2)) := sqrt_pos.mpr (by positivity)
    simp only [agmIntegrand, smul_eq_mul]
    rw [e, e', hs, abs_of_pos (by positivity)]
    field_simp
    ring
  rw [agmIntegral_eq_two_mul a b]
  conv_lhs => rw [agmIntegral, ← setIntegral_univ, ← image_Ioi_sub_div hc]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj,
    setIntegral_congr_fun measurableSet_Ioi key, integral_const_mul]

/-- **Gauss's theorem** [DLMF, eq. 19.8.4][DLMF]: for `a, b > 0`,
`agmIntegral a b = pi / agm a b`. -/
theorem agmIntegral_eq_pi_div_agm {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) :
    agmIntegral a b = π / agm a b := by
  have step : ∀ x y : ℝ≥0, 0 < x → 0 < y →
      agmIntegral (NNReal.sqrt (x * y)) ((x + y) / 2) = agmIntegral x y := by
    intro x y hx hy
    simp only [agmIntegral, agmIntegrand_comm (NNReal.sqrt (x * y) : ℝ)]
    rw [← agmIntegral, ← agmIntegral]
    push_cast [coe_sqrt]
    exact agmIntegral_agm_step hx hy
  have pos : ∀ x y : ℝ≥0, 0 < x → 0 < y → 0 < NNReal.sqrt (x * y) ∧ 0 < (x + y) / 2 :=
    fun x y hx hy => ⟨NNReal.sqrt_pos.mpr (mul_pos hx hy), by positivity⟩
  have inv : ∀ n : ℕ, ∀ x y : ℝ≥0, 0 < x → 0 < y →
      0 < (agmSequences x y n).1 ∧ 0 < (agmSequences x y n).2 ∧
      agmIntegral (agmSequences x y n).1 (agmSequences x y n).2 = agmIntegral x y := by
    intro n
    induction n with
    | zero => intro x y hx hy; exact ⟨(pos x y hx hy).1, (pos x y hx hy).2, step x y hx hy⟩
    | succ n ih =>
      intro x y hx hy
      obtain ⟨h1, h2, h3⟩ := ih _ _ (pos x y hx hy).1 (pos x y hx hy).2
      rw [agmSequences_succ]
      exact ⟨h1, h2, h3.trans (step x y hx hy)⟩
  have hM : 0 < agm a b := agm_pos ha hb
  have hlo : ∀ n, π / ((agmSequences a b n).2 : ℝ) ≤ agmIntegral a b := fun n => by
    obtain ⟨h1, h2, h3⟩ := inv n a b ha hb
    rw [← h3, ← agmIntegral_self (NNReal.coe_pos.mpr h2)]
    exact agmIntegral_anti (NNReal.coe_pos.mpr h1) (NNReal.coe_pos.mpr h2)
      (by exact_mod_cast agmSequences_fst_le_snd n n) le_rfl
  have hhi : ∀ n, agmIntegral a b ≤ π / ((agmSequences a b n).1 : ℝ) := fun n => by
    obtain ⟨h1, h2, h3⟩ := inv n a b ha hb
    rw [← h3, ← agmIntegral_self (NNReal.coe_pos.mpr h1)]
    exact agmIntegral_anti (NNReal.coe_pos.mpr h1) (NNReal.coe_pos.mpr h1) le_rfl
      (by exact_mod_cast agmSequences_fst_le_snd n n)
  have lim : ∀ u : ℕ → ℝ≥0, Tendsto u atTop (𝓝 (agm a b)) →
      Tendsto (fun n => π / (u n : ℝ)) atTop (𝓝 (π / agm a b)) := fun u hu =>
    tendsto_const_nhds.div (NNReal.tendsto_coe.mpr hu) (NNReal.coe_pos.mpr hM).ne'
  exact le_antisymm (ge_of_tendsto' (lim _ tendsto_agmSequences_fst_agm) hhi)
    (le_of_tendsto' (lim _ tendsto_agmSequences_snd_agm) hlo)

/-- Half of `agmIntegral 1 y`, as an integral over `(0, ∞)`, is `pi / (2 agm 1 y)`. -/
private lemma setIntegral_Ioi_agmIntegrand {y : ℝ≥0} (hy : 0 < y) :
    ∫ t in Ioi 0, agmIntegrand 1 y t = π / (2 * agm 1 y) := by
  have h := agmIntegral_eq_pi_div_agm one_pos hy
  rw [agmIntegral_eq_two_mul, NNReal.coe_one] at h
  rw [mul_comm (2 : ℝ), ← div_div, ← h]
  ring

/-- **Lower bound:** `log (1 / y) - log 2 ≤ pi / (2 agm 1 y)` for all `0 < y`.
For `y < 1`, on `(0, 1]` the integrand is at least `1 / ((1 + t) (t + y))`, whose integral over
`(0, 1]` is `log ((1 + y) / (2 y)) / (1 - y)`. For `1 ≤ y`, the left-hand side is negative while
the right-hand side is positive. -/
theorem log_one_div_sub_log_two_le {y : ℝ≥0} (hy0 : 0 < y) :
    log (1 / y) - log 2 ≤ π / (2 * agm 1 y) := by
  by_cases hy1 : y < 1
  · rw [← setIntegral_Ioi_agmIntegrand hy0]
    have hy0' : (0 : ℝ) < y := hy0
    have hy1' : (y : ℝ) < 1 := hy1
    have hd : (1 - y : ℝ) ≠ 0 := by linarith
    set g : ℝ → ℝ := fun t => ((t + y)⁻¹ - (t + 1)⁻¹) / (1 - y)
    have hF : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t => (log (t + y) - log (t + 1)) / (1 - y)) (g t) t := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have h1 := ((hasDerivAt_id t).add_const (y : ℝ)).log (by simp only [id_eq]; linarith [ht.1])
      have h2 := ((hasDerivAt_id t).add_const (1 : ℝ)).log (by simp only [id_eq]; linarith [ht.1])
      convert (h1.sub h2).div_const (1 - (y : ℝ)) using 1
      · rfl
      · exact show ((t + y)⁻¹ - (t + 1)⁻¹) / (1 - y) = (1 / (id t + y) - 1 / (id t + 1)) / (1 - y)
          by simp only [id, one_div]
    have hgc : ContinuousOn g (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      refine ((ContinuousOn.inv₀ (by fun_prop) fun t ht => ?_).sub
        (ContinuousOn.inv₀ (by fun_prop) fun t ht => ?_)).div_const _ <;> linarith [ht.1]
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hgc.intervalIntegrable
    have hfi := integrable_agmIntegrand (a := 1) (b := y) one_pos hy0'
    have hle : ∫ t in (0 : ℝ)..1, g t ≤ ∫ t in (0 : ℝ)..1, agmIntegrand 1 y t := by
      refine intervalIntegral.integral_mono_on zero_le_one hgc.intervalIntegrable
        hfi.intervalIntegrable fun t ht => ?_
      have ht0 := ht.1
      have hg : g t = ((1 + t) * (t + y))⁻¹ := by
        simp only [g]
        field_simp
        ring
      rw [hg, agmIntegrand]
      refine inv_anti₀ (sqrt_pos.mpr (by positivity)) ?_
      rw [← sqrt_sq (by positivity : 0 ≤ (1 + t) * (t + y))]
      exact sqrt_le_sqrt (by rw [mul_pow]; gcongr <;> nlinarith)
    have hsub : ∫ t in (0 : ℝ)..1, agmIntegrand 1 y t ≤ ∫ t in Ioi 0, agmIntegrand 1 y t := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_mono_set hfi.integrableOn (ae_of_all _ fun t => agmIntegrand_nonneg _ _ t)
        Ioc_subset_Ioi_self.eventuallySubset
    rw [hint] at hle
    simp only [zero_add, log_one, sub_zero] at hle
    have hX : 0 ≤ log (1 + y) - log 2 - log y := by
      have : log 2 + log y ≤ log (1 + y) := by
        rw [← log_mul two_ne_zero hy0'.ne']
        exact log_le_log (by positivity) (by linarith)
      linarith [log_nonneg (by linarith : (1 : ℝ) ≤ 1 + y)]
    have hdiv : log (1 + y) - log 2 - log y ≤ (log (1 + y) - log 2 - log y) / (1 - y) :=
      le_div_self hX (by linarith) (by linarith)
    have hX' : (log (1 + y) - log (1 + 1)) / (1 - y) - log y / (1 - y) =
        (log (1 + y) - log 2 - log y) / (1 - y) := by
      norm_num
      ring
    rw [one_div, log_inv]
    linarith [log_nonneg (by linarith : (1 : ℝ) ≤ 1 + y)]
  · have hy0' : (0 : ℝ) < y := hy0
    have hy1' : (1 : ℝ) ≤ y := by exact_mod_cast le_of_not_gt hy1
    have hlog : log (1 / (y : ℝ)) ≤ 0 :=
      log_nonpos (by positivity) (div_le_one_of_le₀ hy1' hy0'.le)
    have hlog2 : 0 < log 2 := log_pos one_lt_two
    have hA : (0 : ℝ) < agm 1 y := NNReal.coe_pos.mpr (agm_pos one_pos hy0)
    have hrhs : 0 < π / (2 * agm 1 y) := div_pos pi_pos (mul_pos two_pos hA)
    linarith

/-- **Upper bound for small `y`:** `pi / (2 agm 1 y) ≤ log (1 / y) + log 3 + 2 pi` for
`0 < y ≤ 1`. On `(0, 1]` the integrand is at most `1 / sqrt (t ^ 2 + y ^ 2)`, with antiderivative
`arsinh (t / y)`; on `(1, ∞)` it is at most `2 / (1 + t ^ 2)`. -/
theorem pi_div_two_agm_le {y : ℝ≥0} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    π / (2 * agm 1 y) ≤ log (1 / y) + log 3 + 2 * π := by
  rw [← setIntegral_Ioi_agmIntegrand hy0]
  have hy0' : (0 : ℝ) < y := hy0
  have hy1' : (y : ℝ) ≤ 1 := hy1
  have hfi := integrable_agmIntegrand (a := 1) (b := y) one_pos hy0'
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union Ioc_disjoint_Ioi_same
    measurableSet_Ioi hfi.integrableOn hfi.integrableOn]
  set g : ℝ → ℝ := fun t => (√(1 + (t / y) ^ 2))⁻¹ * (1 / y)
  have hF : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => arsinh (t / y)) (g t) t := fun t _ =>
    (hasDerivAt_arsinh _).comp t ((hasDerivAt_id t).div_const _) |>.congr_deriv (by simp [g])
  have hgc : ContinuousOn g (uIcc 0 1) :=
    (ContinuousOn.inv₀ (by fun_prop) fun t _ => (sqrt_pos.mpr (by positivity)).ne').mul
      continuousOn_const
  have h1 : ∫ t in Ioc 0 1, agmIntegrand 1 y t ≤ log (1 / y) + log 3 := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    refine (intervalIntegral.integral_mono_on zero_le_one hfi.intervalIntegrable
      hgc.intervalIntegrable fun t _ => ?_).trans ?_
    · have hg : g t = (√(t ^ 2 + y ^ 2))⁻¹ := by
        have : √(1 + (t / y) ^ 2) * y = √(t ^ 2 + y ^ 2) := by
          rw [← sqrt_sq hy0'.le, ← sqrt_mul (by positivity), sqrt_sq hy0'.le]
          congr 1
          field_simp
          ring
        simp only [g, ← this]
        field_simp
      rw [hg, agmIntegrand]
      refine inv_anti₀ (sqrt_pos.mpr (by positivity)) (sqrt_le_sqrt ?_)
      nlinarith [sq_nonneg t, sq_nonneg (y : ℝ)]
    · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hgc.intervalIntegrable]
      rw [zero_div, arsinh_zero, sub_zero, arsinh]
      have hx : (1 : ℝ) ≤ 1 / y := by rw [le_div_iff₀ hy0']; linarith
      rw [← log_mul (one_div_pos.mpr hy0').ne' (by norm_num)]
      refine log_le_log (by positivity) ?_
      have : √(1 + (1 / y) ^ 2) ≤ 2 * (1 / y) := by
        rw [show 2 * (1 / (y : ℝ)) = √((2 * (1 / y)) ^ 2) from (sqrt_sq (by positivity)).symm]
        exact sqrt_le_sqrt (by nlinarith)
      linarith
  have h2 : ∫ t in Ioi 1, agmIntegrand 1 y t ≤ 2 * π := by
    have hi : Integrable fun t : ℝ => 2 * (1 + t ^ 2)⁻¹ := integrable_inv_one_add_sq.const_mul 2
    calc ∫ t in Ioi 1, agmIntegrand 1 y t ≤ ∫ t in Ioi 1, 2 * (1 + t ^ 2)⁻¹ := by
          refine setIntegral_mono_on hfi.integrableOn hi.integrableOn measurableSet_Ioi
            fun t ht => ?_
          have ht : (1 : ℝ) < t := ht
          rw [agmIntegrand, ← inv_inv (2 : ℝ), ← mul_inv]
          refine inv_anti₀ (by positivity) ?_
          rw [← sqrt_sq (by positivity : 0 ≤ 2⁻¹ * (1 + t ^ 2))]
          exact sqrt_le_sqrt (by nlinarith [sq_nonneg (y : ℝ)])
      _ ≤ ∫ t, 2 * (1 + t ^ 2)⁻¹ :=
          setIntegral_le_integral hi (ae_of_all _ fun t => by positivity)
      _ = 2 * π := by rw [integral_const_mul, integral_univ_inv_one_add_sq]
  linarith

end Real
