/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.BinaryKL
public import CslibFrontier.Probability.MartonTransportation
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product.Reindex
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Marton–Samson–Dembo conditional $T_2$ transportation-entropy inequalities

Builds atop `CslibFrontier.Probability.MartonTransportation` to formalize the coordinate-ordered
sequential conditional transport-entropy hierarchy on finite product spaces `∀ i : ι, α i`
relative to any product reference law `PMF.pi p` with `P.support ⊆ (PMF.pi p).support`:

1. **1D conditional $T_2$ functionals and Marton–Dembo bounds** (`oneDimT2`):
   For `μ, ν : PMF α` with `μ.support ⊆ ν.support`,
   `oneDimT2 μ ν := ∑ a, (μ a).toReal * max 0 (1 - (ν a).toReal / (μ a).toReal) ^ 2`
   satisfies the joint Marton–Samson inequality
   `oneDimT2 μ ν + oneDimT2 ν μ ≤ 2 * klSum μ ν` (`oneDimT2_add_swap_le_two_mul_klSum`),
   Dembo's sharp support-floor refinements
   `oneDimT2 μ ν ≤ 2 * (1 - θ) * klSum μ ν` (`oneDimT2_le_dembo_klSum`) and
   `oneDimT2 ν μ ≤ 2 * (1 - θ) * klSum μ ν` (`oneDimT2_swap_le_dembo_klSum`) whenever
   `∀ a ∈ ν.support, θ ≤ (ν a).toReal`, and the sharp uniform-Boolean sandwich
   `dist μ U ^ 2 ≤ oneDimT2 μ U ≤ 2 * dist μ U ^ 2 = oneDimT2 U μ ≤ klSum μ U`
   (`oneDimT2_uniformBool_sandwich`).
2. **Exact optimal-coupling diagonal identity** (`optimal_coupling_diag_eq_min`,
   `optimal_coupling_condDisagreeSq_left`, `optimal_coupling_condDisagreeSq_right`):
   every TV-optimal coupling `ω` of `(μ, ν)` has diagonal mass `ω (a, a) = min (μ a) (ν a)`, so
   its `X`- and `Y`-conditioned squared disagreement probabilities equal `oneDimT2 μ ν` and
   `oneDimT2 ν μ` independently of off-diagonal tie-breaking.

## Main definitions

* `Cslib.Probability.PMF.oneDimT2`: 1D conditional squared disagreement functional `τ_X(μ, ν)`.
* `Cslib.Probability.PMF.condDisagreeSqLeft`, `Cslib.Probability.PMF.condDisagreeSqRight`:
  coupling-level `X`- and `Y`-conditioned quadratic disagreement expectations.
* `Cslib.Probability.PMF.finPrefix`, `Cslib.Probability.PMF.condCoordPMF`: coordinate prefix
  projections and conditional coordinate laws.
* `Cslib.Probability.PMF.expectedCondTVSq`, `Cslib.Probability.PMF.seqCondT2Left`,
  `Cslib.Probability.PMF.seqCondT2RightUpper`: coordinate-ordered sequential `TV²`, `T_2^{σ, X}`,
  and `T̃_2^{σ, Y}` functionals along any `σ : Fin n ≃ ι`.

## Main results

* `Cslib.Probability.PMF.dist_sq_le_oneDimT2`: Cauchy–Schwarz lower bound
  `dist μ ν ^ 2 ≤ oneDimT2 μ ν`.
* `Cslib.Probability.PMF.oneDimT2_add_swap_le_two_mul_klSum`: Marton–Samson 1D joint $T_2$ bound.
* `Cslib.Probability.PMF.oneDimT2_le_dembo_klSum`,
  `Cslib.Probability.PMF.oneDimT2_swap_le_dembo_klSum`: Dembo's sharp `2 * (1 - θ)` 1D bounds.
* `Cslib.Probability.PMF.oneDimT2_uniformBool_sandwich`: sharp factor-1 sandwich on `Bool`.
* `Cslib.Probability.PMF.optimal_coupling_diag_eq_min`,
  `Cslib.Probability.PMF.optimal_coupling_condDisagreeSq_left`,
  `Cslib.Probability.PMF.optimal_coupling_condDisagreeSq_right`: exact diagonal characterization
  of TV-optimal couplings.
* `Cslib.Probability.PMF.expectedCondTVSq_le_half_klSum`,
  `Cslib.Probability.PMF.seqCondT2Left_add_rightUpper_le_two_mul_klSum`,
  `Cslib.Probability.PMF.seqCondT2Left_le_dembo_klSum`,
  `Cslib.Probability.PMF.seqCondT2RightUpper_le_dembo_klSum`: tensorized Marton–Samson–Dembo
  bounds along any ordering `σ : Fin n ≃ ι`.
* `Cslib.Probability.PMF.exists_martonSeqCoupling_along`,
  `Cslib.Probability.PMF.exists_isCoupling_condDisagreeSq_le_dembo`: universal sequential optimal
  coupling along `σ : Fin n ≃ ι` witnessing the full `T_1`/`T_2` chain simultaneously.
* `Cslib.Probability.PMF.sq_weightedWasserstein1_pi_le_expectedCondTVSq`: sharp intermediate
  weighted `W_{1, w}²` bound via `expectedCondTVSq`.
* `Cslib.Probability.PMF.uniformBool_marton_sandwich`: sharp factor-1 hypercube sandwich on
  `ι → Bool`.

## References

* [T. M. Cover and J. A. Thomas, *Elements of Information Theory*][CoverThomas2006]
* [S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities*,
  2013][BoucheronLugosiMassart2013]
* [A. Dembo, *Information Inequalities and Concentration of Measure*, 1997][Dembo1997]
* [K. Marton, *Bounding $\bar{d}$-Distance by Informational Divergence: A Method to Prove Measure
  Concentration*, 1996][Marton1996]
* [P.-M. Samson, *Concentration of Measure Inequalities for Markov Chains and $\Phi$-Mixing
  Processes*, 2000][Samson2000]
-/

public section

namespace Cslib.Probability.PMF

open Finset Set InformationTheory Cslib.Probability
open scoped BigOperators ENNReal Cslib.Probability.PMF

/-! ### Section 1: Scalar calculus lemmas and 1D Marton–Dembo conditional $T_2$ bounds -/

section ScalarInequalities

private theorem monotoneOn_Icc_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hnn : ∀ t ∈ Ioo a b, 0 ≤ f' t) : MonotoneOn f (Icc a b) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hc
    (fun t ht => (hd t (by rwa [interior_Icc] at ht)).hasDerivWithinAt)
    (fun t ht => hnn t (by rwa [interior_Icc] at ht))

private theorem le_of_deriv_nonpos {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hnp : ∀ t ∈ Ioo a b, f' t ≤ 0) : f b ≤ f a :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hc
    (fun t ht => (hd t (by rwa [interior_Icc] at ht)).hasDerivWithinAt)
    (fun t ht => hnp t (by rwa [interior_Icc] at ht)) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

private theorem hasDerivAt_two_mul_klFun {x : ℝ} (hx0 : 0 < x) :
    HasDerivAt (fun y => 2 * (y * Real.log y + 1 - y)) (2 * Real.log x) x := by
  have hd1 := (hasDerivAt_id x).mul (Real.hasDerivAt_log hx0.ne')
  refine (((hd1.add_const 1).sub (hasDerivAt_id x)).const_mul 2).congr_deriv ?_
  simp only [id_eq]; field_simp [hx0.ne']; ring

private theorem one_sub_sq_le_two_mul_klFun {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) ^ 2 ≤ 2 * klFun t := by
  rcases ht0.eq_or_lt with rfl | htpos
  · simp [klFun_apply]
  let g : ℝ → ℝ := fun x => 2 * (x * Real.log x + 1 - x) - (1 - x) ^ 2
  have hc : ContinuousOn g (Icc t 1) := by
    refine ContinuousOn.sub ?_ (by fun_prop)
    refine ContinuousOn.const_mul (ContinuousOn.sub (ContinuousOn.add ?_ continuousOn_const)
      continuousOn_id) 2
    exact continuousOn_id.mul (Real.continuousOn_log.mono fun x hx => (htpos.trans_le hx.1).ne')
  have hd : ∀ x ∈ Ioo t 1, HasDerivAt g (2 * (Real.log x - (x - 1))) x := fun x hx => by
    have hd3 : HasDerivAt (fun y => (1 - y) ^ 2) (-2 * (1 - x)) x := by
      refine (((hasDerivAt_id x).const_sub 1).pow 2).congr_deriv ?_
      simp only [id_eq]; ring
    exact ((hasDerivAt_two_mul_klFun (htpos.trans hx.1)).sub hd3).congr_deriv (by ring)
  have hle : g 1 ≤ g t := le_of_deriv_nonpos ht1 hc hd fun x hx => by
    linarith [Real.log_le_sub_one_of_pos (htpos.trans hx.1)]
  have hg1 : g 1 = 0 := by norm_num [g]
  rw [klFun_apply]
  linarith

private theorem sub_one_sq_div_le_two_mul_klFun {t : ℝ} (ht1 : 1 ≤ t) :
    (t - 1) ^ 2 / t ≤ 2 * klFun t := by
  let h : ℝ → ℝ := fun x => 2 * (x * Real.log x + 1 - x) - (x - 1) ^ 2 / x
  have hc : ContinuousOn h (Icc 1 t) := by
    have hne : ∀ x ∈ Icc (1 : ℝ) t, x ≠ 0 := fun x hx => (zero_lt_one.trans_le hx.1).ne'
    refine ContinuousOn.sub ?_ (ContinuousOn.div (by fun_prop) continuousOn_id hne)
    refine ContinuousOn.const_mul (ContinuousOn.sub (ContinuousOn.add ?_ continuousOn_const)
      continuousOn_id) 2
    exact continuousOn_id.mul (Real.continuousOn_log.mono hne)
  have hd : ∀ x ∈ Ioo 1 t, HasDerivAt h (2 * Real.log x - 1 + 1 / x ^ 2) x := fun x hx => by
    have hx0 : 0 < x := zero_lt_one.trans hx.1
    have hd3 : HasDerivAt (fun y => (y - 1) ^ 2 / y) (1 - 1 / x ^ 2) x := by
      refine ((((hasDerivAt_id x).sub_const 1).pow 2).div (hasDerivAt_id x) hx0.ne').congr_deriv ?_
      simp only [id_eq, Pi.pow_apply]; field_simp [hx0.ne']; ring
    exact ((hasDerivAt_two_mul_klFun hx0).sub hd3).congr_deriv (by ring)
  have hle : h 1 ≤ h t := monotoneOn_Icc_of_hasDerivAt_nonneg hc hd (fun x hx => by
    have hx0 : 0 < x := zero_lt_one.trans hx.1
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hx0)
    rw [Real.log_inv] at hlog
    have hsq : 0 ≤ (1 - x⁻¹) ^ 2 := sq_nonneg _
    have hdiv : 1 / x ^ 2 = x⁻¹ ^ 2 := by rw [one_div, inv_pow]
    rw [hdiv]; nlinarith) ⟨le_rfl, ht1⟩ ⟨ht1, le_rfl⟩ ht1
  have hh1 : h 1 = 0 := by norm_num [h]
  rw [klFun_apply]
  linarith

private theorem dembo_binary_zero_le {q : ℝ} (hq0 : 0 < q) (hqhalf : q ≤ 1 / 2) :
    q / (2 * (1 - q)) ≤ -Real.log (1 - q) := by
  let φ : ℝ → ℝ := fun t => -Real.log (1 - t) - t / (2 * (1 - t))
  have h1sub : ∀ t ∈ Icc (0 : ℝ) q, 0 < 1 - t := fun t ht => by linarith [ht.2]
  have hc : ContinuousOn φ (Icc 0 q) := by
    refine ContinuousOn.sub ?_ ?_
    · exact (Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id)
        fun t ht => (h1sub t ht).ne').neg
    · exact continuousOn_id.div (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
        fun t ht => mul_ne_zero two_ne_zero (h1sub t ht).ne'
  have hd : ∀ t ∈ Ioo 0 q, HasDerivAt φ ((1 - 2 * t) / (2 * (1 - t) ^ 2)) t := fun t ht => by
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have hd1 : HasDerivAt (fun y => -Real.log (1 - y)) (1 / (1 - t)) t := by
      refine ((((hasDerivAt_id t).const_sub 1).log h1t.ne').neg).congr_deriv ?_
      simp only [id_eq]; field_simp [h1t.ne']
    have hd2 : HasDerivAt (fun y => y / (2 * (1 - y))) (1 / (2 * (1 - t) ^ 2)) t := by
      refine ((hasDerivAt_id t).div (((hasDerivAt_id t).const_sub 1).const_mul 2)
        (mul_ne_zero two_ne_zero h1t.ne')).congr_deriv ?_
      simp only [id_eq]; field_simp [h1t.ne']; ring
    refine (hd1.sub hd2).congr_deriv ?_
    field_simp [h1t.ne']; ring
  have hle : φ 0 ≤ φ q := monotoneOn_Icc_of_hasDerivAt_nonneg hc hd
    (fun t ht => div_nonneg (by linarith [ht.2]) (by positivity))
    ⟨le_rfl, hq0.le⟩ ⟨hq0.le, le_rfl⟩ hq0.le
  have hφ0 : φ 0 = 0 := by norm_num [φ]
  linarith

private theorem hasDerivAt_binaryKL_left {t q : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    HasDerivAt (fun y => binaryKL y q) (Real.log (t / q) - Real.log ((1 - t) / (1 - q))) t := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have heq : (fun y => binaryKL y q) =ᶠ[nhds t]
      fun y => y * Real.log (y / q) + (1 - y) * Real.log ((1 - y) / (1 - q)) :=
    Filter.Eventually.of_forall fun _ => binaryKL_eq_mul_log hq0 hq1
  have ha : HasDerivAt (fun y => y * Real.log (y / q)) (Real.log (t / q) + 1) t := by
    have hdiv := ((hasDerivAt_id t).div_const q).log (div_pos ht0 hq0).ne'
    refine ((hasDerivAt_id t).mul hdiv).congr_deriv ?_
    simp only [id_eq]; field_simp [ht0.ne', hq0.ne']
  have hb : HasDerivAt (fun y => (1 - y) * Real.log ((1 - y) / (1 - q)))
      (-Real.log ((1 - t) / (1 - q)) - 1) t := by
    have hdiv := (((hasDerivAt_id t).const_sub 1).div_const (1 - q)).log (div_pos h1t h1q).ne'
    refine (((hasDerivAt_id t).const_sub 1).mul hdiv).congr_deriv ?_
    simp only [id_eq]; field_simp [h1t.ne', h1q.ne']; ring
  exact ((ha.add hb).congr_deriv (by ring)).congr_of_eventuallyEq heq

private theorem dembo_binary_deriv_nonpos {t q : ℝ} (ht0 : 0 < t) (htq : t ≤ q)
    (hqhalf : q ≤ 1 / 2) :
    Real.log (t / q) - Real.log ((1 - t) / (1 - q)) + (q - t) / (q * (1 - q)) ≤ 0 := by
  have hq0 : 0 < q := ht0.trans_le htq
  have h1q : 0 < 1 - q := by linarith
  let F' : ℝ → ℝ := fun y =>
    Real.log (y / q) - Real.log ((1 - y) / (1 - q)) + (q - y) / (q * (1 - q))
  have hc' : ContinuousOn F' (Icc t q) := by
    refine ContinuousOn.add (ContinuousOn.sub ?_ ?_) (by fun_prop)
    · exact Real.continuousOn_log.comp (continuousOn_id.div_const q)
        fun y hy => (div_pos (ht0.trans_le hy.1) hq0).ne'
    · exact Real.continuousOn_log.comp ((continuousOn_const.sub continuousOn_id).div_const (1 - q))
        fun y hy => (div_pos (by linarith [hy.2]) h1q).ne'
  have hd' : ∀ y ∈ Ioo t q, HasDerivAt F' (1 / y + 1 / (1 - y) - 1 / (q * (1 - q))) y :=
    fun y hy => by
      have hy0 : 0 < y := ht0.trans hy.1
      have h1y : 0 < 1 - y := by linarith [hy.2]
      have h1 := ((hasDerivAt_id y).div_const q).log (div_pos hy0 hq0).ne'
      have h2 := (((hasDerivAt_id y).const_sub 1).div_const (1 - q)).log (div_pos h1y h1q).ne'
      have h3 := ((hasDerivAt_id y).const_sub q).div_const (q * (1 - q))
      refine ((h1.sub h2).add h3).congr_deriv ?_
      simp only [id_eq]; field_simp [hy0.ne', h1y.ne', hq0.ne', h1q.ne']; ring
  have hmono : F' t ≤ F' q := monotoneOn_Icc_of_hasDerivAt_nonneg hc' hd' (fun y hy => by
    have hy0 : 0 < y := ht0.trans hy.1
    have h1y : 0 < 1 - y := by linarith [hy.2]
    have hdiff : 0 ≤ q * (1 - q) - y * (1 - y) := by
      have : q * (1 - q) - y * (1 - y) = (q - y) * (1 - q - y) := by ring
      rw [this]
      exact mul_nonneg (by linarith [hy.2]) (by linarith [hy.2])
    rw [show 1 / y + 1 / (1 - y) - 1 / (q * (1 - q)) =
      (q * (1 - q) - y * (1 - y)) / (y * (1 - y) * (q * (1 - q))) by
      field_simp [hy0.ne', h1y.ne', hq0.ne', h1q.ne']; ring]
    exact div_nonneg hdiff (by positivity)) ⟨le_rfl, htq⟩ ⟨htq, le_rfl⟩ htq
  have hF'q : F' q = 0 := by simp [F', div_self hq0.ne', div_self h1q.ne']
  linarith

private theorem dembo_binary_le_binaryKL {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q)
    (hq0 : 0 < q) (hqhalf : q ≤ 1 / 2) :
    (q - p) ^ 2 / (2 * q * (1 - q)) ≤ binaryKL p q := by
  have hq1 : q < 1 := by linarith
  rcases hp0.eq_or_lt with rfl | hppos
  · rw [binaryKL_eq_mul_log hq0 hq1]
    simp only [zero_mul, zero_add, sub_zero, one_mul, one_div, Real.log_inv]
    have hrew : q ^ 2 / (2 * q * (1 - q)) = q / (2 * (1 - q)) := by
      field_simp [hq0.ne', (sub_pos.mpr hq1).ne']
    rw [hrew]
    exact dembo_binary_zero_le hq0 hqhalf
  let F : ℝ → ℝ := fun t => binaryKL t q - (q - t) ^ 2 / (2 * q * (1 - q))
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hdF : ∀ t ∈ Ioo p q, HasDerivAt F
      (Real.log (t / q) - Real.log ((1 - t) / (1 - q)) + (q - t) / (q * (1 - q))) t := by
    intro t ht
    have hkl := hasDerivAt_binaryKL_left (hppos.trans ht.1) (ht.2.trans hq1) hq0 hq1
    have hquad : HasDerivAt (fun y => (q - y) ^ 2 / (2 * q * (1 - q)))
        (-(q - t) / (q * (1 - q))) t := by
      refine ((((hasDerivAt_id t).const_sub q).pow 2).div_const (2 * q * (1 - q))).congr_deriv ?_
      simp only [id_eq]; field_simp [hq0.ne', h1q.ne']; ring
    exact (hkl.sub hquad).congr_deriv (by ring)
  have hcF : ContinuousOn F (Icc p q) :=
    (continuous_binaryKL_left q).continuousOn.sub (by fun_prop)
  have hFq : F q = 0 := by simp [F]
  have hle := le_of_deriv_nonpos hpq hcF hdF fun t ht =>
    dembo_binary_deriv_nonpos (hppos.trans ht.1) ht.2.le hqhalf
  linarith

private noncomputable def klExcess (x t : ℝ) : ℝ :=
  x * klFun ((x + t) / x)

private theorem klExcess_eq {x t : ℝ} (hx : 0 < x) :
    klExcess x t = (x + t) * Real.log ((x + t) / x) - t := by
  unfold klExcess
  rw [klFun_apply]
  field_simp [hx.ne']; ring

private theorem klExcess_zero (x : ℝ) : klExcess x 0 = 0 := by
  by_cases hx : x = 0 <;> simp [klExcess, hx, klFun_one]

private theorem klExcess_superadd {x a b : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    klExcess x a + klExcess x b ≤ klExcess x (a + b) := by
  let f : ℝ → ℝ := fun t => klExcess x (a + t) - klExcess x a - klExcess x t
  have hderiv : ∀ t ∈ Ioo 0 b,
      HasDerivAt f (Real.log ((x + a + t) / x) - Real.log ((x + t) / x)) t := fun t ht => by
    have hd (c : ℝ) (hc : 0 < x + c + t) :
        HasDerivAt (fun y => klExcess x (c + y)) (Real.log ((x + c + t) / x)) t := by
      have heq : (fun y => klExcess x (c + y)) =ᶠ[nhds t]
          fun y => (x + (c + y)) * Real.log ((x + (c + y)) / x) - (c + y) :=
        Filter.Eventually.of_forall fun _ => klExcess_eq hx
      have hlin : HasDerivAt (fun y => x + (c + y)) 1 t := by
        simpa using ((hasDerivAt_id t).const_add c).const_add x
      have hlog := (hlin.div_const x).log (div_pos (by linarith) hx).ne'
      have hsub := (hasDerivAt_id t).const_add c
      refine (((hlin.mul hlog).sub hsub).congr_deriv ?_).congr_of_eventuallyEq heq
      have hne : x + (c + t) ≠ 0 := by linarith
      rw [show x + c + t = x + (c + t) by ring]
      field_simp [hx.ne', hne]; ring
    have ha' := hd a (by linarith [ht.1])
    have h0' := hd 0 (by linarith [ht.1])
    simp only [zero_add, add_zero] at h0'
    exact ((ha'.sub_const _).sub h0').congr_deriv (by ring)
  have hc : ContinuousOn f (Icc 0 b) := by
    have hce (c : ℝ) (hc0 : 0 ≤ c) : ContinuousOn (fun y => klExcess x (c + y)) (Icc 0 b) := by
      refine ContinuousOn.congr
        (f := fun y => (x + (c + y)) * Real.log ((x + (c + y)) / x) - (c + y))
        ?_ (fun _ _ => klExcess_eq hx)
      refine ContinuousOn.sub (ContinuousOn.mul (by fun_prop) ?_) (by fun_prop)
      exact Real.continuousOn_log.comp
        ((continuousOn_const.add (continuousOn_const.add continuousOn_id)).div_const x)
        fun y hy => (div_pos (by linarith [hy.1]) hx).ne'
    have h0 := hce 0 le_rfl
    simp only [zero_add] at h0
    exact ((hce a ha).sub continuousOn_const).sub h0
  have hle : f 0 ≤ f b := monotoneOn_Icc_of_hasDerivAt_nonneg hc hderiv (fun t ht => by
    have h1 : 0 < (x + t) / x := div_pos (by linarith [ht.1]) hx
    have h2 : (x + t) / x ≤ (x + a + t) / x := by gcongr; linarith
    linarith [Real.log_le_log h1 h2]) ⟨le_rfl, hb⟩ ⟨hb, le_rfl⟩ hb
  have hf0 : f 0 = 0 := by simp [f, klExcess_zero]
  linarith

private theorem klExcess_antitone_left {x y t : ℝ} (hx : 0 < x) (hxy : x ≤ y) (ht : 0 ≤ t) :
    klExcess y t ≤ klExcess x t := by
  let g : ℝ → ℝ := fun u => (u + t) * Real.log ((u + t) / u) - t
  have hpos : ∀ u ∈ Icc x y, 0 < u := fun u hu => hx.trans_le hu.1
  have hc : ContinuousOn g (Icc x y) := by
    refine ContinuousOn.sub (ContinuousOn.mul (by fun_prop) ?_) continuousOn_const
    exact Real.continuousOn_log.comp
      ((continuousOn_id.add continuousOn_const).div continuousOn_id fun u hu => (hpos u hu).ne')
      fun u hu => (div_pos (by linarith [hpos u hu]) (hpos u hu)).ne'
  have hd : ∀ u ∈ Ioo x y, HasDerivAt g (Real.log ((u + t) / u) - t / u) u := fun u hu => by
    have hu0 : 0 < u := hx.trans hu.1
    have hut : 0 < u + t := by linarith
    have hlin : HasDerivAt (fun v => v + t) 1 u := (hasDerivAt_id u).add_const t
    have hdiv := hlin.div (hasDerivAt_id u) hu0.ne'
    have hlog := hdiv.log (div_pos hut hu0).ne'
    refine ((hlin.mul hlog).sub_const t).congr_deriv ?_
    simp only [id_eq, Pi.div_apply]; field_simp [hu0.ne', hut.ne']; ring
  have hle : g y ≤ g x := le_of_deriv_nonpos hxy hc hd fun u hu => by
    have hu0 : 0 < u := hx.trans hu.1
    have hlog := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < u + t) hu0)
    have hrew : (u + t) / u - 1 = t / u := by field_simp [hu0.ne']; ring
    linarith
  rw [klExcess_eq hx, klExcess_eq (hx.trans_le hxy)]
  exact hle

private theorem klExcess_sum_le {ι : Type*} (s : Finset ι) {x : ℝ} (hx : 0 < x)
    {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, klExcess x (f i) ≤ klExcess x (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [klExcess_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_nn : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hfs
    exact (add_le_add le_rfl (ih hfs)).trans (klExcess_superadd hx hfa hsum_nn)

private theorem sum_mul_klFun_div_ge {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (habs : ∀ i ∈ s, b i = 0 → a i = 0) (hB : 0 < ∑ i ∈ s, b i) :
    (∑ i ∈ s, b i) * klFun ((∑ i ∈ s, a i) / (∑ i ∈ s, b i)) ≤
      ∑ i ∈ s, b i * klFun (a i / b i) := by
  set A := ∑ i ∈ s, a i
  set B := ∑ i ∈ s, b i
  set r := A / B
  have hA_nn : 0 ≤ A := Finset.sum_nonneg ha
  rcases hA_nn.eq_or_lt with hA0 | hApos
  · have hai0 : ∀ i ∈ s, a i = 0 := fun i hi =>
      (Finset.sum_eq_zero_iff_of_nonneg ha).mp hA0.symm i hi
    have hterm : ∀ i ∈ s, b i * klFun (a i / b i) = b i := fun i hi => by
      rw [hai0 i hi, zero_div, klFun_zero, mul_one]
    rw [Finset.sum_congr rfl hterm]
    simp only [r, ← hA0, zero_div, klFun_zero, mul_one]
    exact le_rfl
  have hrpos : 0 < r := div_pos hApos hB
  have hpt : ∀ i ∈ s, b i * klFun r + Real.log r * (a i - b i * r) ≤ b i * klFun (a i / b i) := by
    intro i hi
    rcases (hb i hi).eq_or_lt with hb0 | hbpos
    · rw [← hb0, habs i hi hb0.symm]; simp
    rcases (ha i hi).eq_or_lt with ha0 | hapos
    · rw [← ha0, zero_div, klFun_zero, klFun_apply]
      have : b i * (r * Real.log r + 1 - r) + Real.log r * (0 - b i * r) = b i * (1 - r) := by
        ring
      rw [this]; nlinarith
    · have hu := Real.log_le_sub_one_of_pos (div_pos (mul_pos hbpos hrpos) hapos)
      have hlog : Real.log (b i * r / a i) = Real.log r - Real.log (a i / b i) := by
        rw [Real.log_div (mul_pos hbpos hrpos).ne' hapos.ne', Real.log_mul hbpos.ne' hrpos.ne',
          Real.log_div hapos.ne' hbpos.ne']
        ring
      rw [hlog] at hu
      have hmul := mul_le_mul_of_nonneg_left hu hapos.le
      rw [klFun_apply, klFun_apply]
      have hcancel : a i * (b i * r / a i - 1) = b i * r - a i := by field_simp [hapos.ne']
      have hsimp : b i * (a i / b i * Real.log (a i / b i) + 1 - a i / b i) =
          a i * Real.log (a i / b i) + b i - a i := by field_simp [hbpos.ne']
      rw [hcancel] at hmul; rw [hsimp]; linarith
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.sum_mul] at hsum
  have hzero : A - B * r = 0 := by simp only [r, mul_div_cancel₀ _ hB.ne', sub_self]
  rw [hzero, mul_zero, add_zero] at hsum
  exact hsum

end ScalarInequalities

section OneDimT2

variable {α : Type*} [Fintype α]

/-- 1D conditional squared disagreement functional
`τ_X(μ, ν) = ∑ a, μ(a) * max(0, 1 - ν(a) / μ(a))²`. Under any TV-optimal coupling of `(μ, ν)`,
this equals `E_{X ~ μ}[Pr[X ≠ Y | X]²]`. Swapping the arguments gives `τ_Y(μ, ν) = oneDimT2 ν μ`. -/
@[expose] noncomputable def oneDimT2 (μ ν : PMF α) : ℝ :=
  ∑ a, (μ a).toReal * max 0 (1 - (ν a).toReal / (μ a).toReal) ^ 2

theorem oneDimT2_nonneg (μ ν : PMF α) : 0 ≤ oneDimT2 μ ν :=
  Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

@[simp] theorem oneDimT2_self (μ : PMF α) : oneDimT2 μ μ = 0 := by
  unfold oneDimT2
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases ha : (μ a).toReal = 0
  · simp [ha]
  · simp [div_self ha]

private theorem oneDimT2_term_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * max 0 (1 - y / x) ^ 2 = if y < x then (x - y) ^ 2 / x else 0 := by
  by_cases h : y < x
  · have hxpos : 0 < x := lt_of_le_of_lt hy h
    rw [ite_eq_left h]
    have hnn : 0 ≤ 1 - y / x := by
      rw [sub_nonneg, div_le_one hxpos]; exact h.le
    rw [max_eq_right hnn]
    field_simp [hxpos.ne']
  · rw [ite_eq_right h]
    rcases hx.eq_or_lt with rfl | hxpos
    · simp
    · have hnp : 1 - y / x ≤ 0 := by
        rw [sub_nonpos, one_le_div hxpos]; exact not_lt.mp h
      rw [max_eq_left hnp]; ring

private theorem oneDimT2_eq_sum_filter (μ ν : PMF α) :
    oneDimT2 μ ν =
      ∑ a ∈ Finset.univ.filter (fun a => (ν a).toReal < (μ a).toReal),
        ((μ a).toReal - (ν a).toReal) ^ 2 / (μ a).toReal := by
  classical
  unfold oneDimT2
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun _ _ =>
    oneDimT2_term_eq ENNReal.toReal_nonneg ENNReal.toReal_nonneg

private theorem klSum_eq_sum_mul_klFun {μ ν : PMF α} (hsupp : μ.support ⊆ ν.support) :
    klSum μ ν = ∑ a, (ν a).toReal * klFun ((μ a).toReal / (ν a).toReal) := by
  unfold klSum
  have hterm (a : α) : (ν a).toReal * klFun ((μ a).toReal / (ν a).toReal) =
      (μ a).toReal * Real.log ((μ a).toReal / (ν a).toReal) + (ν a).toReal - (μ a).toReal := by
    by_cases hν : ν a = 0
    · have hμ : μ a = 0 :=
        (PMF.apply_eq_zero_iff μ a).mpr fun hma => (PMF.apply_eq_zero_iff ν a).mp hν (hsupp hma)
      simp [hν, hμ]
    · have hνpos : 0 < (ν a).toReal := ENNReal.toReal_pos hν (PMF.apply_ne_top _ _)
      rw [klFun_apply]
      field_simp [hνpos.ne']
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_toReal, add_sub_cancel_right]

private theorem exists_gt_of_exists_lt_pmf {μ ν : PMF α}
    (hne : (Finset.univ.filter (fun a : α => (μ a).toReal < (ν a).toReal)).Nonempty) :
    (Finset.univ.filter (fun a : α => (ν a).toReal < (μ a).toReal)).Nonempty := by
  classical
  by_contra h
  have hall : ∀ a, (μ a).toReal ≤ (ν a).toReal := fun a =>
    not_lt.mp fun hlt => h ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hlt⟩⟩
  obtain ⟨b, hb⟩ := hne
  have hsum_lt : ∑ a, (μ a).toReal < ∑ a, (ν a).toReal :=
    Finset.sum_lt_sum (fun a _ => hall a) ⟨b, Finset.mem_univ b, (Finset.mem_filter.mp hb).2⟩
  rw [sum_toReal, sum_toReal] at hsum_lt
  exact lt_irrefl 1 hsum_lt

private theorem dist_sq_le_filter_mass_mul_oneDimT2 (μ ν : PMF α) :
    dist μ ν ^ 2 ≤
      (∑ a ∈ Finset.univ.filter (fun a : α => (ν a).toReal < (μ a).toReal), (μ a).toReal) *
        oneDimT2 μ ν := by
  classical
  let s := Finset.univ.filter (fun a : α => (ν a).toReal < (μ a).toReal)
  have hdist : dist μ ν = ∑ a ∈ s, ((μ a).toReal - (ν a).toReal) := dist_eq_sum_filter_lt μ ν
  have hrew : ∀ a ∈ s, (μ a).toReal - (ν a).toReal =
      Real.sqrt (μ a).toReal * (((μ a).toReal - (ν a).toReal) / Real.sqrt (μ a).toReal) := by
    intro a ha
    have hμpos : 0 < (μ a).toReal :=
      lt_of_le_of_lt ENNReal.toReal_nonneg (Finset.mem_filter.mp ha).2
    rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr hμpos).ne']
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun a => Real.sqrt (μ a).toReal)
    (fun a => ((μ a).toReal - (ν a).toReal) / Real.sqrt (μ a).toReal)
  rw [← Finset.sum_congr rfl hrew, ← hdist] at hcs
  have hleft : ∑ a ∈ s, Real.sqrt (μ a).toReal ^ 2 = ∑ a ∈ s, (μ a).toReal := by
    simp_rw [Real.sq_sqrt ENNReal.toReal_nonneg]
  have hright : ∑ a ∈ s, (((μ a).toReal - (ν a).toReal) / Real.sqrt (μ a).toReal) ^ 2 =
      oneDimT2 μ ν := by
    rw [oneDimT2_eq_sum_filter]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [div_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  rwa [hleft, hright] at hcs

/-- Cauchy–Schwarz lower bound: `dist μ ν ^ 2 ≤ oneDimT2 μ ν` for finite distributions `μ, ν`. -/
theorem dist_sq_le_oneDimT2 (μ ν : PMF α) : dist μ ν ^ 2 ≤ oneDimT2 μ ν := by
  classical
  have hmass :
      ∑ a ∈ Finset.univ.filter (fun a : α => (ν a).toReal < (μ a).toReal), (μ a).toReal ≤ 1 :=
    (Finset.sum_le_univ_sum_of_nonneg (f := fun a => (μ a).toReal)
      fun _ => ENNReal.toReal_nonneg).trans_eq (sum_toReal μ)
  exact (dist_sq_le_filter_mass_mul_oneDimT2 μ ν).trans
    (by nlinarith [oneDimT2_nonneg μ ν])

/-- Symmetric Cauchy–Schwarz lower bound: `dist μ ν ^ 2 ≤ oneDimT2 ν μ`. -/
theorem dist_sq_le_oneDimT2_swap (μ ν : PMF α) : dist μ ν ^ 2 ≤ oneDimT2 ν μ := by
  rw [dist_comm]
  exact dist_sq_le_oneDimT2 ν μ

/-- **1D Marton–Samson joint conditional $T_2$ inequality** [Marton1996,
BoucheronLugosiMassart2013]: `oneDimT2 μ ν + oneDimT2 ν μ ≤ 2 * klSum μ ν` whenever
`μ.support ⊆ ν.support`. -/
theorem oneDimT2_add_swap_le_two_mul_klSum {μ ν : PMF α} (hsupp : μ.support ⊆ ν.support) :
    oneDimT2 μ ν + oneDimT2 ν μ ≤ 2 * klSum μ ν := by
  rw [klSum_eq_sum_mul_klFun hsupp, Finset.mul_sum]
  unfold oneDimT2
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [oneDimT2_term_eq ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    oneDimT2_term_eq ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
  by_cases hν : ν a = 0
  · have hμ : μ a = 0 :=
      (PMF.apply_eq_zero_iff μ a).mpr fun hma => (PMF.apply_eq_zero_iff ν a).mp hν (hsupp hma)
    simp [hν, hμ]
  have hνpos : 0 < (ν a).toReal := ENNReal.toReal_pos hν (PMF.apply_ne_top _ _)
  set t := (μ a).toReal / (ν a).toReal
  have ht0 : 0 ≤ t := div_nonneg ENNReal.toReal_nonneg hνpos.le
  rcases lt_trichotomy (ν a).toReal (μ a).toReal with hlt | heq | hgt
  · have ht1 : 1 ≤ t := (one_le_div hνpos).mpr hlt.le
    rw [ite_eq_left hlt, ite_eq_right (not_lt.mpr hlt.le), add_zero]
    have hrew : ((μ a).toReal - (ν a).toReal) ^ 2 / (μ a).toReal =
        (ν a).toReal * ((t - 1) ^ 2 / t) := by
      have hμpos : 0 < (μ a).toReal := hνpos.trans hlt
      simp only [t]; field_simp [hνpos.ne', hμpos.ne']
    rw [hrew]
    nlinarith [sub_one_sq_div_le_two_mul_klFun ht1]
  · rw [heq, ite_eq_right (lt_irrefl _), add_zero]
    simp only [t, heq, div_self (heq ▸ hνpos.ne'), klFun_one, mul_zero, le_rfl]
  · have ht1 : t ≤ 1 := (div_le_one hνpos).mpr hgt.le
    rw [ite_eq_right (not_lt.mpr hgt.le), ite_eq_left hgt, zero_add]
    have hrew : ((ν a).toReal - (μ a).toReal) ^ 2 / (ν a).toReal =
        (ν a).toReal * (1 - t) ^ 2 := by
      simp only [t]; field_simp [hνpos.ne']
    rw [hrew]
    nlinarith [one_sub_sq_le_two_mul_klFun ht0 ht1]

private theorem dist_sq_le_one_sub_mul_oneDimT2_swap {μ ν : PMF α} {θ : ℝ}
    {a₀ : α} (ha₀_lt : (ν a₀).toReal < (μ a₀).toReal) (hθa₀ : θ ≤ (ν a₀).toReal) :
    dist μ ν ^ 2 ≤ (1 - θ) * oneDimT2 ν μ := by
  classical
  let sNeg := Finset.univ.filter (fun a : α => (μ a).toReal < (ν a).toReal)
  have hqNeg : ∑ a ∈ sNeg, (ν a).toReal ≤ 1 - θ := by
    have hnotmem : a₀ ∉ sNeg := fun h => by linarith [(Finset.mem_filter.mp h).2]
    have hsub : sNeg ⊆ Finset.univ.erase a₀ := fun a ha =>
      Finset.mem_erase.mpr ⟨fun heq => hnotmem (heq ▸ ha), Finset.mem_univ a⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun a => (ν a).toReal) hsub
      (fun _ _ _ => ENNReal.toReal_nonneg)
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ a₀), sum_toReal] at hle
    linarith
  rw [dist_comm]
  exact (dist_sq_le_filter_mass_mul_oneDimT2 ν μ).trans
    (mul_le_mul_of_nonneg_right hqNeg (oneDimT2_nonneg ν μ))

private theorem dembo_empty_filter_le {μ ν ρ σ : PMF α} (hsupp : μ.support ⊆ ν.support)
    {θ : ℝ} (hθ : ∀ a ∈ ν.support, θ ≤ (ν a).toReal)
    (hne : ¬(Finset.univ.filter (fun a : α => (σ a).toReal < (ρ a).toReal)).Nonempty) :
    oneDimT2 ρ σ ≤ 2 * (1 - θ) * klSum μ ν := by
  classical
  rw [oneDimT2_eq_sum_filter, Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
  obtain ⟨a₀, ha₀⟩ := ν.support_nonempty
  have hθ_le_1 : θ ≤ 1 := (hθ a₀ ha₀).trans (toReal_apply_le_one ν a₀)
  exact mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hθ_le_1)) (klSum_nonneg hsupp)

/-- **Dembo's sharp `2 * (1 - θ)` 1D conditional $T_2$ inequality ($X$-side)** [Dembo1997]:
if `θ` lower-bounds `(ν a).toReal` on `ν.support`, then
`oneDimT2 μ ν ≤ 2 * (1 - θ) * klSum μ ν`. -/
theorem oneDimT2_le_dembo_klSum {μ ν : PMF α} (hsupp : μ.support ⊆ ν.support)
    {θ : ℝ} (hθ : ∀ a ∈ ν.support, θ ≤ (ν a).toReal) :
    oneDimT2 μ ν ≤ 2 * (1 - θ) * klSum μ ν := by
  classical
  set sPos := Finset.univ.filter (fun a : α => (ν a).toReal < (μ a).toReal)
  by_cases hne : sPos.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hne
    have ha₀_lt : (ν a₀).toReal < (μ a₀).toReal := (Finset.mem_filter.mp ha₀).2
    have ha₀_supp : a₀ ∈ ν.support := hsupp ((PMF.mem_support_iff μ a₀).mpr fun hz => by
      rw [hz, ENNReal.toReal_zero] at ha₀_lt
      linarith [(ENNReal.toReal_nonneg : 0 ≤ (ν a₀).toReal)])
    have hθX : θ * oneDimT2 μ ν ≤ dist μ ν ^ 2 := by
      rw [oneDimT2_eq_sum_filter, Finset.mul_sum, dist_eq_sum_filter_lt]
      have hterm : ∀ a ∈ sPos, θ * (((μ a).toReal - (ν a).toReal) ^ 2 / (μ a).toReal) ≤
          ((μ a).toReal - (ν a).toReal) ^ 2 := fun a ha => by
        have hlt : (ν a).toReal < (μ a).toReal := (Finset.mem_filter.mp ha).2
        have hμpos : 0 < (μ a).toReal := lt_of_le_of_lt ENNReal.toReal_nonneg hlt
        have hasupp : a ∈ ν.support := hsupp ((PMF.mem_support_iff μ a).mpr fun hz => by
          rw [hz, ENNReal.toReal_zero] at hlt
          linarith [(ENNReal.toReal_nonneg : 0 ≤ (ν a).toReal)])
        have hθ_le_μ : θ ≤ (μ a).toReal := (hθ a hasupp).trans hlt.le
        rw [mul_div_assoc', div_le_iff₀ hμpos]
        nlinarith [sq_nonneg ((μ a).toReal - (ν a).toReal)]
      exact (Finset.sum_le_sum hterm).trans (Finset.sum_sq_le_sq_sum_of_nonneg fun a ha =>
        sub_nonneg.mpr (Finset.mem_filter.mp ha).2.le)
    have hθ_le_1 : θ ≤ 1 := (hθ a₀ ha₀_supp).trans (toReal_apply_le_one ν a₀)
    have hdistY := dist_sq_le_one_sub_mul_oneDimT2_swap ha₀_lt (hθ a₀ ha₀_supp)
    have hjoint := oneDimT2_add_swap_le_two_mul_klSum hsupp
    nlinarith [oneDimT2_nonneg μ ν, oneDimT2_nonneg ν μ]
  · exact dembo_empty_filter_le hsupp hθ hne

private theorem sum_binaryKL_filter_lt_le_klSum {μ ν : PMF α} (hsupp : μ.support ⊆ ν.support) :
    ∑ b ∈ Finset.univ.filter (fun a => (μ a).toReal < (ν a).toReal),
        binaryKL (μ b).toReal (ν b).toReal ≤ klSum μ ν := by
  classical
  set sPos := Finset.univ.filter (fun a : α => (ν a).toReal < (μ a).toReal)
  set sNeg := Finset.univ.filter (fun a : α => (μ a).toReal < (ν a).toReal)
  by_cases hne : sNeg.Nonempty
  · obtain ⟨a₀, ha₀⟩ := exists_gt_of_exists_lt_pmf hne
    set x := ∑ a ∈ sPos, (ν a).toReal
    have hxpos : 0 < x := by
      have hμ0 : μ a₀ ≠ 0 := fun hz => by
        linarith [(Finset.mem_filter.mp ha₀).2, hz ▸ (ENNReal.toReal_zero : (0 : ℝ≥0∞).toReal = 0),
          (ENNReal.toReal_nonneg : 0 ≤ (ν a₀).toReal)]
      have hν0 : ν a₀ ≠ 0 :=
        (PMF.mem_support_iff ν a₀).mp (hsupp ((PMF.mem_support_iff μ a₀).mpr hμ0))
      exact lt_of_lt_of_le (ENNReal.toReal_pos hν0 (PMF.apply_ne_top _ _))
        (Finset.single_le_sum (fun _ _ => ENNReal.toReal_nonneg) ha₀)
    have hdelta : ∑ b ∈ sNeg, ((ν b).toReal - (μ b).toReal) =
        ∑ a ∈ sPos, ((μ a).toReal - (ν a).toReal) := by
      rw [← dist_eq_sum_filter_lt μ ν, dist_comm, dist_eq_sum_filter_lt ν μ]
    have hstep1 : ∑ b ∈ sNeg, binaryKL (μ b).toReal (ν b).toReal ≤
        ∑ b ∈ sNeg, (ν b).toReal * klFun ((μ b).toReal / (ν b).toReal) +
          ∑ b ∈ sNeg, klExcess x ((ν b).toReal - (μ b).toReal) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun b hb => ?_
      rw [binaryKL_def]
      have hxle : x ≤ 1 - (ν b).toReal := by
        have hsub : sPos ⊆ Finset.univ.erase b := fun a ha => Finset.mem_erase.mpr
          ⟨fun h => by linarith [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp (h ▸ hb)).2],
            Finset.mem_univ a⟩
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun a => (ν a).toReal) hsub
          (fun _ _ _ => ENNReal.toReal_nonneg)
        rwa [Finset.sum_erase_eq_sub (Finset.mem_univ b), sum_toReal] at hle
      rw [show (1 - (ν b).toReal) * klFun ((1 - (μ b).toReal) / (1 - (ν b).toReal)) =
          klExcess (1 - (ν b).toReal) ((ν b).toReal - (μ b).toReal) by
            unfold klExcess; congr 2; ring]
      exact add_le_add le_rfl
        (klExcess_antitone_left hxpos hxle (sub_nonneg.mpr (Finset.mem_filter.mp hb).2.le))
    have hstep2 : ∑ b ∈ sNeg, klExcess x ((ν b).toReal - (μ b).toReal) ≤
        ∑ a ∈ sPos, (ν a).toReal * klFun ((μ a).toReal / (ν a).toReal) := by
      calc _ ≤ klExcess x (∑ b ∈ sNeg, ((ν b).toReal - (μ b).toReal)) :=
            klExcess_sum_le sNeg hxpos fun b hb => sub_nonneg.mpr (Finset.mem_filter.mp hb).2.le
        _ = x * klFun ((∑ a ∈ sPos, (μ a).toReal) / x) := by
            rw [hdelta, Finset.sum_sub_distrib]; unfold klExcess; congr 2; ring
        _ ≤ _ := sum_mul_klFun_div_ge sPos (fun _ _ => ENNReal.toReal_nonneg)
            (fun _ _ => ENNReal.toReal_nonneg) (fun a _ hν0 => by
              have hνz : ν a = 0 :=
                ((ENNReal.toReal_eq_zero_iff _).mp hν0).resolve_right (PMF.apply_ne_top _ _)
              have hμz : μ a = 0 := (PMF.apply_eq_zero_iff μ a).mpr fun hma =>
                (PMF.apply_eq_zero_iff ν a).mp hνz (hsupp hma)
              simp [hμz]) hxpos
    have hdisj : Disjoint sNeg sPos := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
    calc _ ≤ ∑ a ∈ sNeg ∪ sPos, (ν a).toReal * klFun ((μ a).toReal / (ν a).toReal) := by
          rw [Finset.sum_union hdisj]; exact hstep1.trans (add_le_add le_rfl hstep2)
      _ ≤ ∑ a, (ν a).toReal * klFun ((μ a).toReal / (ν a).toReal) :=
          Finset.sum_le_univ_sum_of_nonneg fun a => mul_nonneg ENNReal.toReal_nonneg
            (klFun_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
      _ = klSum μ ν := (klSum_eq_sum_mul_klFun hsupp).symm
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact klSum_nonneg hsupp

private theorem dembo_binary_term_le {p q θ : ℝ} (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q < 1)
    (hθ_le_q : θ ≤ q) (hθ_half : θ ≤ 1 / 2) :
    (q - p) ^ 2 / q ≤ 2 * (1 - θ) * binaryKL p q := by
  have hq0 : 0 < q := lt_of_le_of_lt hp0 hpq
  have hp1 : p ≤ 1 := hpq.le.trans hq1.le
  have hkl_nn : 0 ≤ binaryKL p q := binaryKL_nonneg ⟨hp0, hp1⟩ ⟨hq0.le, hq1.le⟩
  rcases le_total q (1 / 2) with hle_half | hge_half
  · have hdembo := dembo_binary_le_binaryKL hp0 hpq.le hq0 hle_half
    have h1 : (q - p) ^ 2 / q ≤ 2 * (1 - q) * binaryKL p q := by
      have h1q : 0 < 1 - q := sub_pos.mpr hq1
      rw [div_le_iff₀ hq0]
      rw [div_le_iff₀ (by positivity : 0 < 2 * q * (1 - q))] at hdembo
      nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) hkl_nn)
  · have hpinsk := two_mul_sq_le_binaryKL ⟨hp0, hp1⟩ hq0 hq1
    have h1 : (q - p) ^ 2 / q ≤ 2 * (p - q) ^ 2 := by
      rw [div_le_iff₀ hq0, show (q - p) ^ 2 = (p - q) ^ 2 by ring]
      nlinarith [sq_nonneg (p - q)]
    have h2 : binaryKL p q ≤ 2 * (1 - θ) * binaryKL p q := by nlinarith
    exact (h1.trans hpinsk).trans h2

/-- **Dembo's sharp `2 * (1 - θ)` 1D conditional $T_2$ inequality ($Y$-side)** [Dembo1997]:
if `θ` lower-bounds `(ν a).toReal` on `ν.support`, then
`oneDimT2 ν μ ≤ 2 * (1 - θ) * klSum μ ν`. -/
theorem oneDimT2_swap_le_dembo_klSum {μ ν : PMF α} (hsupp : μ.support ⊆ ν.support)
    {θ : ℝ} (hθ : ∀ a ∈ ν.support, θ ≤ (ν a).toReal) :
    oneDimT2 ν μ ≤ 2 * (1 - θ) * klSum μ ν := by
  classical
  set sNeg := Finset.univ.filter (fun a : α => (μ a).toReal < (ν a).toReal)
  by_cases hne : sNeg.Nonempty
  · obtain ⟨a₀, ha₀⟩ := exists_gt_of_exists_lt_pmf hne
    have ha₀_lt : (ν a₀).toReal < (μ a₀).toReal := (Finset.mem_filter.mp ha₀).2
    have ha₀_supp : a₀ ∈ ν.support := hsupp ((PMF.mem_support_iff μ a₀).mpr fun hz => by
      rw [hz, ENNReal.toReal_zero] at ha₀_lt
      linarith [(ENNReal.toReal_nonneg : 0 ≤ (ν a₀).toReal)])
    have ha₀_pos : 0 < (ν a₀).toReal := ENNReal.toReal_pos ha₀_supp (PMF.apply_ne_top _ _)
    have hpair_le : ∀ b ∈ sNeg, (ν a₀).toReal + (ν b).toReal ≤ 1 := fun b hb => by
      have hneab : a₀ ≠ b := fun heq => by linarith [(Finset.mem_filter.mp (heq ▸ hb)).2]
      have h := Finset.sum_le_univ_sum_of_nonneg (s := ({a₀, b} : Finset α))
        (f := fun a => (ν a).toReal) (fun _ => ENNReal.toReal_nonneg)
      rwa [Finset.sum_pair hneab, sum_toReal] at h
    have hθ_half : θ ≤ 1 / 2 := by
      obtain ⟨b₀, hb₀⟩ := hne
      have hb₀_supp : b₀ ∈ ν.support := (PMF.mem_support_iff ν b₀).mpr fun hz => by
        have hlt := (Finset.mem_filter.mp hb₀).2
        rw [hz, ENNReal.toReal_zero] at hlt
        linarith [(ENNReal.toReal_nonneg : 0 ≤ (μ b₀).toReal)]
      linarith [hθ a₀ ha₀_supp, hθ b₀ hb₀_supp, hpair_le b₀ hb₀]
    have hterm : ∀ b ∈ sNeg, ((ν b).toReal - (μ b).toReal) ^ 2 / (ν b).toReal ≤
        2 * (1 - θ) * binaryKL (μ b).toReal (ν b).toReal := fun b hb => by
      have hlt : (μ b).toReal < (ν b).toReal := (Finset.mem_filter.mp hb).2
      have hb_supp : b ∈ ν.support := (PMF.mem_support_iff ν b).mpr fun hz => by
        rw [hz, ENNReal.toReal_zero] at hlt
        linarith [(ENNReal.toReal_nonneg : 0 ≤ (μ b).toReal)]
      exact dembo_binary_term_le ENNReal.toReal_nonneg hlt (by linarith [hpair_le b hb])
        (hθ b hb_supp) hθ_half
    calc oneDimT2 ν μ
        = ∑ b ∈ sNeg, ((ν b).toReal - (μ b).toReal) ^ 2 / (ν b).toReal :=
          oneDimT2_eq_sum_filter ν μ
      _ ≤ ∑ b ∈ sNeg, 2 * (1 - θ) * binaryKL (μ b).toReal (ν b).toReal :=
          Finset.sum_le_sum hterm
      _ = 2 * (1 - θ) * ∑ b ∈ sNeg, binaryKL (μ b).toReal (ν b).toReal := by
          rw [← Finset.mul_sum]
      _ ≤ 2 * (1 - θ) * klSum μ ν :=
          mul_le_mul_of_nonneg_left (sum_binaryKL_filter_lt_le_klSum hsupp) (by linarith)
  · exact dembo_empty_filter_le hsupp hθ hne

/-- **Sharp uniform-Boolean 1D sandwich**: for `μ : PMF Bool` and `U = PMF.uniformOfFintype Bool`,
`dist μ U ^ 2 ≤ oneDimT2 μ U ≤ 2 * dist μ U ^ 2 = oneDimT2 U μ ≤ klSum μ U`. -/
theorem oneDimT2_uniformBool_sandwich (μ : PMF Bool) :
    dist μ (PMF.uniformOfFintype Bool) ^ 2 ≤ oneDimT2 μ (PMF.uniformOfFintype Bool) ∧
      oneDimT2 μ (PMF.uniformOfFintype Bool) ≤ 2 * dist μ (PMF.uniformOfFintype Bool) ^ 2 ∧
      2 * dist μ (PMF.uniformOfFintype Bool) ^ 2 = oneDimT2 (PMF.uniformOfFintype Bool) μ ∧
      oneDimT2 (PMF.uniformOfFintype Bool) μ ≤ klSum μ (PMF.uniformOfFintype Bool) := by
  let U := PMF.uniformOfFintype Bool
  have hU (b : Bool) : (U b).toReal = 1 / 2 := by simp [U, PMF.uniformOfFintype_apply]
  have hsum : (μ true).toReal + (μ false).toReal = 1 := by
    have h := sum_toReal μ; rwa [Fintype.sum_bool] at h
  have hdist : dist μ U = |(μ true).toReal - 1 / 2| := dist_uniformOfFintype_bool μ
  have hsupp : μ.support ⊆ U.support := fun _ _ => by simp [U, PMF.mem_support_iff]
  have hT2Y : 2 * dist μ U ^ 2 = oneDimT2 U μ := by
    unfold oneDimT2
    rw [Fintype.sum_bool, oneDimT2_term_eq ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      oneDimT2_term_eq ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      hU true, hU false, hdist, sq_abs]
    rcases lt_trichotomy (μ true).toReal (1 / 2) with hlt | heq | hgt
    · rw [ite_eq_left hlt, ite_eq_right (by linarith)]; ring
    · rw [ite_eq_right (by linarith), ite_eq_right (by linarith), heq]; norm_num
    · rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]; nlinarith [hsum]
  have hT2X_le : oneDimT2 μ U ≤ 2 * dist μ U ^ 2 := by
    unfold oneDimT2
    rw [Fintype.sum_bool, oneDimT2_term_eq ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      oneDimT2_term_eq ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      hU true, hU false, hdist, sq_abs]
    rcases lt_trichotomy (1 / 2 : ℝ) (μ true).toReal with hlt | heq | hgt
    · rw [ite_eq_left hlt, ite_eq_right (by linarith), add_zero]
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < (μ true).toReal)]
      nlinarith [sq_nonneg ((μ true).toReal - 1 / 2)]
    · rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ← heq]; norm_num
    · rw [ite_eq_right (by linarith), ite_eq_left (by linarith), zero_add]
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < (μ false).toReal)]
      have hsq : ((μ false).toReal - 1 / 2) ^ 2 = ((μ true).toReal - 1 / 2) ^ 2 := by
        nlinarith [hsum]
      rw [hsq]
      nlinarith [sq_nonneg ((μ true).toReal - 1 / 2)]
  refine ⟨dist_sq_le_oneDimT2 μ U, hT2X_le, hT2Y, ?_⟩
  rw [← hT2Y]
  exact two_mul_dist_sq_le_klSum hsupp

omit [Fintype α] in
private theorem min_pmf_toReal (μ ν : PMF α) (a : α) :
    (min (μ a) (ν a)).toReal = min (μ a).toReal (ν a).toReal := by
  rcases le_total (μ a) (ν a) with h | h
  · rw [min_eq_left h, min_eq_left (ENNReal.toReal_mono (PMF.apply_ne_top _ _) h)]
  · rw [min_eq_right h, min_eq_right (ENNReal.toReal_mono (PMF.apply_ne_top _ _) h)]

/-- Every TV-optimal coupling `ω` of `(μ, ν)` places exact mass `min (μ a) (ν a)` on every
diagonal pair `(a, a)`. -/
theorem optimal_coupling_diag_eq_min {μ ν : PMF α} {ω : PMF (α × α)}
    (hω : IsCoupling ω μ ν)
    (hdis : (ω.toOuterMeasure {ab | ab.1 ≠ ab.2}).toReal = dist μ ν) (a : α) :
    ω (a, a) = min (μ a) (ν a) := by
  classical
  have hle : ∀ x : α, (ω (x, x)).toReal ≤ min (μ x).toReal (ν x).toReal := fun x => by
    have h1 : ω (x, x) ≤ μ x := by rw [← hω.1]; exact apply_le_map_fst ω x x
    have h2 : ω (x, x) ≤ ν x := by rw [← hω.2]; exact le_map_apply ω Prod.snd (x, x)
    exact le_min (ENNReal.toReal_mono (PMF.apply_ne_top _ _) h1)
      (ENNReal.toReal_mono (PMF.apply_ne_top _ _) h2)
  have hdiag_sum : ∑ x : α, (ω (x, x)).toReal = 1 - dist μ ν := by
    have htot : ∑ ab : α × α, (ω ab).toReal = 1 := sum_toReal ω
    rw [Fintype.sum_prod_type] at htot
    have hdis_sum : (ω.toOuterMeasure {ab | ab.1 ≠ ab.2}).toReal =
        ∑ x : α, ∑ y : α, if x ≠ y then (ω (x, y)).toReal else 0 := by
      rw [toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by simp
    have hsplit : ∀ x : α, ∑ y : α, (ω (x, y)).toReal =
        (ω (x, x)).toReal + ∑ y : α, if x ≠ y then (ω (x, y)).toReal else 0 := fun x => by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
      congr 1
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext y; simp [ne_comm]
    simp_rw [hsplit, Finset.sum_add_distrib] at htot
    linarith [hdis_sum]
  have hsum_eq : ∑ x : α, (ω (x, x)).toReal = ∑ x : α, min (μ x).toReal (ν x).toReal := by
    rw [hdiag_sum, sum_min_toReal]
  have hreal : (ω (a, a)).toReal = min (μ a).toReal (ν a).toReal := by
    by_contra hne
    have hsum_lt := Finset.sum_lt_sum (fun x _ => hle x)
      ⟨a, Finset.mem_univ a, lt_of_le_of_ne (hle a) hne⟩
    linarith
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _)
    (ne_top_of_le_ne_top (PMF.apply_ne_top _ _) (min_le_left _ _))).mp
    (hreal.trans (min_pmf_toReal μ ν a).symm)

/-- Under any TV-optimal coupling `ω` of `(μ, ν)`, the `X`-conditioned disagreement probability
equals `max 0 (1 - ν(a) / μ(a))` for every `a ∈ μ.support`. -/
theorem optimal_coupling_condDisagree_left {μ ν : PMF α} {ω : PMF (α × α)}
    (hω : IsCoupling ω μ ν)
    (hdis : (ω.toOuterMeasure {ab | ab.1 ≠ ab.2}).toReal = dist μ ν)
    {a : α} (ha : a ∈ μ.support) :
    ((conditionalSnd ω a).toOuterMeasure {b | a ≠ b}).toReal =
      max 0 (1 - (ν a).toReal / (μ a).toReal) := by
  classical
  have hcomp : ((conditionalSnd ω a).toOuterMeasure {b | a ≠ b}).toReal =
      1 - ((conditionalSnd ω a) a).toReal := by
    rw [toOuterMeasure_apply_toReal, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    have htot : ∑ b : α, ((conditionalSnd ω a) b).toReal = 1 := sum_toReal _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at htot
    rw [ite_eq_right (show a ∉ {b : α | a ≠ b} from fun h => h rfl), zero_add]
    trans (∑ x ∈ Finset.univ.erase a, ((conditionalSnd ω a) x).toReal)
    · exact Finset.sum_congr rfl fun b hb =>
        ite_eq_left (show b ∈ {b : α | a ≠ b} from (Finset.ne_of_mem_erase hb).symm)
    · linarith
  rw [hcomp, conditionalSnd_apply ω a (hω.1.symm ▸ ha), hω.1,
    optimal_coupling_diag_eq_min hω hdis a, ENNReal.toReal_div, min_pmf_toReal]
  have hμpos : 0 < (μ a).toReal := ENNReal.toReal_pos ha (PMF.apply_ne_top _ _)
  rcases le_total (μ a).toReal (ν a).toReal with h | h
  · rw [min_eq_left h, div_self hμpos.ne', sub_self,
      max_eq_left (by rw [sub_nonpos, one_le_div hμpos]; exact h)]
  · rw [min_eq_right h, max_eq_right (by rw [sub_nonneg, div_le_one hμpos]; exact h)]

/-- Under any TV-optimal coupling `ω` of `(μ, ν)`, the `X`-conditioned squared disagreement
expectation equals `oneDimT2 μ ν`. -/
theorem optimal_coupling_condDisagreeSq_left {μ ν : PMF α} {ω : PMF (α × α)}
    (hω : IsCoupling ω μ ν)
    (hdis : (ω.toOuterMeasure {ab | ab.1 ≠ ab.2}).toReal = dist μ ν) :
    ∑ a, (μ a).toReal * ((conditionalSnd ω a).toOuterMeasure {b | a ≠ b}).toReal ^ 2 =
      oneDimT2 μ ν := by
  unfold oneDimT2
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a ∈ μ.support
  · rw [optimal_coupling_condDisagree_left hω hdis ha]
  · rw [PMF.mem_support_iff, Classical.not_not] at ha
    simp [ha]

/-- Under any TV-optimal coupling `ω` of `(μ, ν)`, the `Y`-conditioned squared disagreement
expectation equals `oneDimT2 ν μ`. -/
theorem optimal_coupling_condDisagreeSq_right {μ ν : PMF α} {ω : PMF (α × α)}
    (hω : IsCoupling ω μ ν)
    (hdis : (ω.toOuterMeasure {ab | ab.1 ≠ ab.2}).toReal = dist μ ν) :
    ∑ b, (ν b).toReal *
        ((conditionalSnd (ω.map Prod.swap) b).toOuterMeasure {a | a ≠ b}).toReal ^ 2 =
      oneDimT2 ν μ := by
  have hdis_swap : ((ω.map Prod.swap).toOuterMeasure {ba | ba.1 ≠ ba.2}).toReal = dist ν μ := by
    rw [PMF.toOuterMeasure_map_apply, dist_comm, ← hdis]
    congr 2; ext ⟨a, b⟩; exact ne_comm
  have h := optimal_coupling_condDisagreeSq_left hω.symm hdis_swap
  refine (Finset.sum_congr rfl fun b _ => ?_).trans h
  have hset : {a : α | a ≠ b} = {a : α | b ≠ a} := by ext a; exact ne_comm
  rw [hset]

end OneDimT2

/-! ### Section 2: Coordinate-ordered prefix conditioning and sequential $T_1$/$T_2$ bounds -/

section SequentialTensorization

/-- `X`-conditioned quadratic disagreement `E_{X ~ P}[∑ i, Pr_ω[X i ≠ Y i | X]²]` of a joint
coupling `ω` on a finite product space. -/
@[expose] noncomputable def condDisagreeSqLeft {ι : Type*} [DecidableEq ι] [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (ω : PMF ((∀ i, α i) × (∀ i, α i))) : ℝ :=
  ∑ u, ((ω.map Prod.fst) u).toReal *
    ∑ i : ι, ((conditionalSnd ω u).toOuterMeasure {v | u i ≠ v i}).toReal ^ 2

/-- `Y`-conditioned quadratic disagreement `E_{Y ~ Q}[∑ i, Pr_ω[X i ≠ Y i | Y]²]` of a joint
coupling `ω` on a finite product space. -/
@[expose] noncomputable def condDisagreeSqRight {ι : Type*} [DecidableEq ι] [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (ω : PMF ((∀ i, α i) × (∀ i, α i))) : ℝ :=
  condDisagreeSqLeft (ω.map Prod.swap)

theorem condDisagreeSqLeft_nonneg {ι : Type*} [DecidableEq ι] [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (ω : PMF ((∀ i, α i) × (∀ i, α i))) :
    0 ≤ condDisagreeSqLeft ω :=
  Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem condDisagreeSqRight_nonneg {ι : Type*} [DecidableEq ι] [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (ω : PMF ((∀ i, α i) × (∀ i, α i))) :
    0 ≤ condDisagreeSqRight ω :=
  condDisagreeSqLeft_nonneg _

/-- Prefix projection of a `Fin n`-indexed tuple onto coordinates `< k`. -/
@[expose] def finPrefix {n : ℕ} {δ : Fin n → Type*} (k : Fin n) (u : ∀ i : Fin n, δ i) :
    ∀ j : Fin k.val, δ ⟨j.val, lt_trans j.isLt k.isLt⟩ :=
  fun j => u ⟨j.val, lt_trans j.isLt k.isLt⟩

/-- Conditional law of coordinate `k` given the prefix `finPrefix k u = pref`. -/
@[expose] noncomputable def condCoordPMF {n : ℕ} {δ : Fin n → Type*} (P : PMF (∀ i : Fin n, δ i))
    (k : Fin n) (pref : ∀ j : Fin k.val, δ ⟨j.val, lt_trans j.isLt k.isLt⟩) : PMF (δ k) :=
  conditionalSnd (P.map fun u => (finPrefix k u, u k)) pref

private noncomputable def seqCondSumFin {n : ℕ} {δ : Fin n → Type*} [∀ i, Fintype (δ i)]
    (F : ∀ k : Fin n, PMF (δ k) → PMF (δ k) → ℝ)
    (P : PMF (∀ i : Fin n, δ i)) (p : ∀ i : Fin n, PMF (δ i)) : ℝ :=
  ∑ k : Fin n, ∑ pref, ((P.map (finPrefix k)) pref).toReal *
    F k (condCoordPMF P k pref) (p k)

/-- Expected squared conditional statistical distance `∑ k, E_{X_{<k}^σ}[dist(P_{k | <k}, p_k)²]`
along an explicit coordinate ordering `σ : Fin n ≃ ι`. -/
noncomputable def expectedCondTVSq {n : ℕ} {ι : Type*} {α : ι → Type*}
    [∀ i, Fintype (α i)] (σ : Fin n ≃ ι) (P : PMF (∀ i, α i)) (p : ∀ i, PMF (α i)) : ℝ :=
  seqCondSumFin (fun _ μ ν => dist μ ν ^ 2)
    (P.map (Equiv.piCongrLeft α σ).symm) (fun k => p (σ k))

theorem expectedCondTVSq_eq {n : ℕ} {ι : Type*} {α : ι → Type*}
    [∀ i, Fintype (α i)] (σ : Fin n ≃ ι) (P : PMF (∀ i, α i)) (p : ∀ i, PMF (α i)) :
    expectedCondTVSq σ P p =
      ∑ k : Fin n, ∑ pref,
        (((P.map (Equiv.piCongrLeft α σ).symm).map (finPrefix k)) pref).toReal *
          dist (condCoordPMF (P.map (Equiv.piCongrLeft α σ).symm) k pref) (p (σ k)) ^ 2 := by
  rw [expectedCondTVSq, seqCondSumFin]

/-- Sequential `X`-conditioned $T_2$ functional
`T_2^{σ, X}(P ‖ pi p) = ∑ k, E_{X_{<k}^σ}[oneDimT2 P_{k | <k} p_k]` along `σ : Fin n ≃ ι`. -/
noncomputable def seqCondT2Left {n : ℕ} {ι : Type*} {α : ι → Type*}
    [∀ i, Fintype (α i)] (σ : Fin n ≃ ι) (P : PMF (∀ i, α i)) (p : ∀ i, PMF (α i)) : ℝ :=
  seqCondSumFin (fun _ μ ν => oneDimT2 μ ν)
    (P.map (Equiv.piCongrLeft α σ).symm) (fun k => p (σ k))

theorem seqCondT2Left_eq {n : ℕ} {ι : Type*} {α : ι → Type*}
    [∀ i, Fintype (α i)] (σ : Fin n ≃ ι) (P : PMF (∀ i, α i)) (p : ∀ i, PMF (α i)) :
    seqCondT2Left σ P p =
      ∑ k : Fin n, ∑ pref,
        (((P.map (Equiv.piCongrLeft α σ).symm).map (finPrefix k)) pref).toReal *
          oneDimT2 (condCoordPMF (P.map (Equiv.piCongrLeft α σ).symm) k pref) (p (σ k)) := by
  rw [seqCondT2Left, seqCondSumFin]

/-- Sequential upper `Y`-conditioned $T_2$ functional
`T̃_2^{σ, Y}(P ‖ pi p) = ∑ k, E_{X_{<k}^σ}[oneDimT2 p_k P_{k | <k}]` along `σ : Fin n ≃ ι`. -/
noncomputable def seqCondT2RightUpper {n : ℕ} {ι : Type*} {α : ι → Type*}
    [∀ i, Fintype (α i)] (σ : Fin n ≃ ι) (P : PMF (∀ i, α i)) (p : ∀ i, PMF (α i)) : ℝ :=
  seqCondSumFin (fun _ μ ν => oneDimT2 ν μ)
    (P.map (Equiv.piCongrLeft α σ).symm) (fun k => p (σ k))

theorem seqCondT2RightUpper_eq {n : ℕ} {ι : Type*} {α : ι → Type*}
    [∀ i, Fintype (α i)] (σ : Fin n ≃ ι) (P : PMF (∀ i, α i)) (p : ∀ i, PMF (α i)) :
    seqCondT2RightUpper σ P p =
      ∑ k : Fin n, ∑ pref,
        (((P.map (Equiv.piCongrLeft α σ).symm).map (finPrefix k)) pref).toReal *
          oneDimT2 (p (σ k)) (condCoordPMF (P.map (Equiv.piCongrLeft α σ).symm) k pref) := by
  rw [seqCondT2RightUpper, seqCondSumFin]

private def splitPrefixSucc {n : ℕ} (δ : Fin (n + 1) → Type*) (j : Fin n) :
    (∀ m : Fin j.succ.val, δ ⟨m.val, lt_trans m.isLt j.succ.isLt⟩) ≃
      δ 0 × (∀ m : Fin j.val, δ (⟨m.val, lt_trans m.isLt j.isLt⟩ : Fin n).succ) where
  toFun pref := (pref ⟨0, Nat.succ_pos j.val⟩, fun m => pref m.succ)
  invFun pair m := Fin.cases pair.1 pair.2 m
  left_inv _ := funext fun m => Fin.cases rfl (fun _ => rfl) m
  right_inv _ := rfl

private theorem splitPrefixSucc_finPrefix_symm {n : ℕ} {δ : Fin (n + 1) → Type*} (j : Fin n)
    (x₀ : δ 0) (ut : ∀ k : Fin n, δ k.succ) :
    splitPrefixSucc δ j (finPrefix j.succ ((splitFinSucc δ).symm (x₀, ut))) =
      (x₀, finPrefix j ut) :=
  Prod.ext rfl (funext fun _ => rfl)

private theorem condCoordPMF_zero {n : ℕ} {δ : Fin (n + 1) → Type*}
    (P : PMF (∀ i : Fin (n + 1), δ i))
    (pref : ∀ j : Fin (0 : Fin (n + 1)).val,
      δ ⟨j.val, lt_trans j.isLt (0 : Fin (n + 1)).isLt⟩) :
    condCoordPMF P 0 pref = (P.map (splitFinSucc δ)).map Prod.fst := by
  classical
  have hsub : Subsingleton
      (∀ j : Fin (0 : Fin (n + 1)).val,
        δ ⟨j.val, lt_trans j.isLt (0 : Fin (n + 1)).isLt⟩) :=
    ⟨fun _ _ => funext fun j => j.elim0⟩
  have hmarg : ((P.map fun u => (finPrefix 0 u, u 0)).map Prod.fst) pref = 1 := by
    rw [PMF.map_comp]
    have hconst : (Prod.fst ∘ fun u => (finPrefix 0 u, u 0)) = Function.const _ pref :=
      funext fun _ => Subsingleton.elim _ _
    rw [hconst, PMF.map_const, PMF.pure_apply_self]
  have hsupp : pref ∈ ((P.map fun u => (finPrefix 0 u, u 0)).map Prod.fst).support :=
    (PMF.mem_support_iff _ _).mpr (by rw [hmarg]; exact one_ne_zero)
  ext a
  rw [condCoordPMF, conditionalSnd_apply _ pref hsupp, hmarg, div_one, PMF.map_comp, PMF.map_apply,
    PMF.map_apply]
  refine tsum_congr fun u => ?_
  have h0 : (Prod.fst ∘ (splitFinSucc δ)) u = u 0 := rfl
  rw [h0]
  by_cases h : a = u 0
  · have h1 : (pref, a) = (finPrefix 0 u, u 0) := Prod.ext (Subsingleton.elim _ _) h
    rw [ite_eq_left h1, ite_eq_left h]
  · have h1 : (pref, a) ≠ (finPrefix 0 u, u 0) := fun he => h (congrArg Prod.snd he)
    rw [ite_eq_right h1, ite_eq_right h]

private theorem map_finPrefix_succ {n : ℕ} {δ : Fin (n + 1) → Type*}
    (P : PMF (∀ i : Fin (n + 1), δ i)) (j : Fin n)
    (a₀ : δ 0) (pt : ∀ m : Fin j.val, δ (⟨m.val, lt_trans m.isLt j.isLt⟩ : Fin n).succ) :
    (P.map (finPrefix j.succ)) ((splitPrefixSucc δ j).symm (a₀, pt)) =
      ((P.map (splitFinSucc δ)).map Prod.fst) a₀ *
        ((conditionalSnd (P.map (splitFinSucc δ)) a₀).map (finPrefix j)) pt := by
  set P' := P.map (splitFinSucc δ)
  have hP : P = P'.map (splitFinSucc δ).symm := by
    rw [PMF.map_comp, Equiv.symm_comp_self, PMF.map_id]
  have hmap : (P.map (finPrefix j.succ)).map (splitPrefixSucc δ j) =
      (P'.map Prod.fst).bind fun x₀ =>
        ((conditionalSnd P' x₀).map (finPrefix j)).map (x₀, ·) := by
    conv_lhs => rw [hP, ← bind_conditionalSnd P']
    simp only [PMF.map_bind, PMF.map_comp]
    refine congrArg _ (funext fun x₀ => ?_)
    refine congrArg (fun f => (conditionalSnd P' x₀).map f) (funext fun ut => ?_)
    exact splitPrefixSucc_finPrefix_symm j x₀ ut
  have heval := congrArg (fun μ : PMF _ => μ (a₀, pt)) hmap
  rw [map_equiv_apply, bind_map_prodMk_apply] at heval
  exact heval

private theorem map_pair_finPrefix_succ {n : ℕ} {δ : Fin (n + 1) → Type*}
    (P : PMF (∀ i : Fin (n + 1), δ i)) (j : Fin n) (a₀ : δ 0)
    (pt : ∀ m : Fin j.val, δ (⟨m.val, lt_trans m.isLt j.isLt⟩ : Fin n).succ) (b : δ j.succ) :
    (P.map fun u => (finPrefix j.succ u, u j.succ)) ((splitPrefixSucc δ j).symm (a₀, pt), b) =
      ((P.map (splitFinSucc δ)).map Prod.fst) a₀ *
        ((conditionalSnd (P.map (splitFinSucc δ)) a₀).map fun ut => (finPrefix j ut, ut j))
          (pt, b) := by
  classical
  set P' := P.map (splitFinSucc δ)
  have hP : P = P'.map (splitFinSucc δ).symm := by
    rw [PMF.map_comp, Equiv.symm_comp_self, PMF.map_id]
  let e := Equiv.prodCongr (splitPrefixSucc δ j) (Equiv.refl (δ j.succ))
  have hmap : (P.map fun u => (finPrefix j.succ u, u j.succ)).map e =
      (P'.map Prod.fst).bind fun x₀ =>
        ((conditionalSnd P' x₀).map fun ut => (finPrefix j ut, ut j)).map
          (fun pb => ((x₀, pb.1), pb.2)) := by
    conv_lhs => rw [hP, ← bind_conditionalSnd P']
    simp only [PMF.map_bind, PMF.map_comp]
    refine congrArg _ (funext fun x₀ => ?_)
    refine congrArg (fun f => (conditionalSnd P' x₀).map f) (funext fun ut => ?_)
    exact Prod.ext (splitPrefixSucc_finPrefix_symm j x₀ ut) rfl
  have he := congrArg (fun μ : PMF _ => μ ((a₀, pt), b)) hmap
  rw [map_equiv_apply] at he
  change (P.map fun u => (finPrefix j.succ u, u j.succ))
      ((splitPrefixSucc δ j).symm (a₀, pt), b) = _ at he
  rw [he, PMF.bind_apply, tsum_eq_single a₀]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single (pt, b)]
    · simp
    · intro pb hpb
      have hne : ((a₀, pt), b) ≠ ((a₀, pb.1), pb.2) := fun h => hpb (by cases h; rfl)
      simp [hne]
  · intro x₀ hx₀
    have h0 : (((conditionalSnd P' x₀).map fun ut => (finPrefix j ut, ut j)).map
        (fun pb => ((x₀, pb.1), pb.2))) ((a₀, pt), b) = 0 := by
      rw [PMF.map_apply]
      refine tsum_eq_zero_iff.mpr fun pb => ?_
      have hne : ((a₀, pt), b) ≠ ((x₀, pb.1), pb.2) := fun h => hx₀ (by cases h; rfl)
      simp [hne]
    rw [h0, mul_zero]

private theorem condCoordPMF_succ {n : ℕ} {δ : Fin (n + 1) → Type*}
    (P : PMF (∀ i : Fin (n + 1), δ i)) (j : Fin n) (a₀ : δ 0)
    (pt : ∀ m : Fin j.val, δ (⟨m.val, lt_trans m.isLt j.isLt⟩ : Fin n).succ)
    (ha₀ : a₀ ∈ ((P.map (splitFinSucc δ)).map Prod.fst).support)
    (hpt : pt ∈ ((conditionalSnd (P.map (splitFinSucc δ)) a₀).map (finPrefix j)).support) :
    condCoordPMF P j.succ ((splitPrefixSucc δ j).symm (a₀, pt)) =
      condCoordPMF (conditionalSnd (P.map (splitFinSucc δ)) a₀) j pt := by
  set P' := P.map (splitFinSucc δ)
  set pref := (splitPrefixSucc δ j).symm (a₀, pt)
  have hfst1 : (P.map fun u => (finPrefix j.succ u, u j.succ)).map Prod.fst =
      P.map (finPrefix j.succ) := by rw [PMF.map_comp]; rfl
  have hfst2 : ((conditionalSnd P' a₀).map fun ut => (finPrefix j ut, ut j)).map Prod.fst =
      (conditionalSnd P' a₀).map (finPrefix j) := by rw [PMF.map_comp]; rfl
  have hpref_supp :
      pref ∈ ((P.map fun u => (finPrefix j.succ u, u j.succ)).map Prod.fst).support := by
    rw [hfst1, PMF.mem_support_iff, map_finPrefix_succ]
    exact mul_ne_zero ((PMF.mem_support_iff _ _).mp ha₀) ((PMF.mem_support_iff _ _).mp hpt)
  have hpt_supp : pt ∈
      (((conditionalSnd P' a₀).map fun ut => (finPrefix j ut, ut j)).map Prod.fst).support := by
    rwa [hfst2]
  ext b
  rw [condCoordPMF, condCoordPMF, conditionalSnd_apply _ pref hpref_supp,
    conditionalSnd_apply _ pt hpt_supp, hfst1, hfst2, map_pair_finPrefix_succ, map_finPrefix_succ,
    ENNReal.mul_div_mul_left _ _ ((PMF.mem_support_iff _ _).mp ha₀) (PMF.apply_ne_top _ _)]

private theorem seqCondSumFin_succ {n : ℕ} {δ : Fin (n + 1) → Type*} [∀ i, Fintype (δ i)]
    (F : ∀ k : Fin (n + 1), PMF (δ k) → PMF (δ k) → ℝ)
    (P : PMF (∀ i : Fin (n + 1), δ i)) (p : ∀ i : Fin (n + 1), PMF (δ i)) :
    seqCondSumFin F P p =
      F 0 ((P.map (splitFinSucc δ)).map Prod.fst) (p 0) +
        ∑ a₀, (((P.map (splitFinSucc δ)).map Prod.fst) a₀).toReal *
          seqCondSumFin (fun j => F j.succ) (conditionalSnd (P.map (splitFinSucc δ)) a₀)
            (fun j => p j.succ) := by
  set P' := P.map (splitFinSucc δ)
  set P₀ := P'.map Prod.fst
  unfold seqCondSumFin
  rw [Fin.sum_univ_succ]
  congr 1
  · have huniq : Unique
        (∀ j : Fin (0 : Fin (n + 1)).val,
          δ ⟨j.val, lt_trans j.isLt (0 : Fin (n + 1)).isLt⟩) :=
      ⟨⟨fun j => j.elim0⟩, fun _ => funext fun j => j.elim0⟩
    rw [Fintype.sum_unique, condCoordPMF_zero]
    have h1 : ((P.map (finPrefix 0)) default).toReal = 1 := by
      have h := sum_toReal (P.map (finPrefix 0))
      rwa [Fintype.sum_unique] at h
    rw [h1, one_mul]
  · have hstep (j : Fin n) :
        ∑ pref, ((P.map (finPrefix j.succ)) pref).toReal * F j.succ (condCoordPMF P j.succ pref)
            (p j.succ) =
          ∑ a₀, (P₀ a₀).toReal *
            ∑ pt, (((conditionalSnd P' a₀).map (finPrefix j)) pt).toReal *
              F j.succ (condCoordPMF (conditionalSnd P' a₀) j pt) (p j.succ) := by
      rw [← (splitPrefixSucc δ j).symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a₀ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun pt _ => ?_
      rw [map_finPrefix_succ, ENNReal.toReal_mul, mul_assoc]
      by_cases ha₀ : a₀ ∈ P₀.support
      · by_cases hpt : pt ∈ ((conditionalSnd P' a₀).map (finPrefix j)).support
        · rw [condCoordPMF_succ P j a₀ pt ha₀ hpt]
        · have hz : ((conditionalSnd P' a₀).map (finPrefix j)) pt = 0 :=
            (PMF.mem_support_iff _ _).not.mp hpt |> Classical.not_not.mp
          rw [hz, ENNReal.toReal_zero]; ring
      · have hz : P₀ a₀ = 0 := (PMF.mem_support_iff _ _).not.mp ha₀ |> Classical.not_not.mp
        change (P₀ a₀).toReal * _ = (P₀ a₀).toReal * _
        rw [hz, ENNReal.toReal_zero, zero_mul, zero_mul]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₀ _ => ?_
    rw [Finset.mul_sum]

private theorem support_condCoordPMF_subset {n : ℕ} {δ : Fin n → Type*} [∀ i, Finite (δ i)]
    {P : PMF (∀ i : Fin n, δ i)} {p : ∀ i : Fin n, PMF (δ i)}
    (hsupp : P.support ⊆ (pi p).support) (k : Fin n)
    {pref : ∀ j : Fin k.val, δ ⟨j.val, lt_trans j.isLt k.isLt⟩}
    (hpref : pref ∈ (P.map (finPrefix k)).support) :
    (condCoordPMF P k pref).support ⊆ (p k).support := by
  intro a ha
  have hmem : (pref, a) ∈ (P.map fun u => (finPrefix k u, u k)).support :=
    (mem_support_conditionalSnd_iff _ pref (by rwa [PMF.map_comp]) a).mp ha
  obtain ⟨u, hu, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
  have huk : u k = a := congrArg Prod.snd heq
  rw [← huk]
  exact (mem_support_pi_iff p u).mp (hsupp hu) k

private theorem eq_of_subsingleton {β : Type*} [Finite β] [Subsingleton β] (P Q : PMF β) :
    P = Q := by
  let _ := Fintype.ofFinite β
  ext u
  have hP1 := sum_toReal P
  have hQ1 := sum_toReal Q
  rw [Finset.sum_eq_single u (fun v _ hv => (hv (Subsingleton.elim v u)).elim)
    (fun h => (h (Finset.mem_univ u)).elim)] at hP1 hQ1
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
    (hP1.trans hQ1.symm)

private theorem support_map_splitFinSucc_subset {n : ℕ} {δ : Fin (n + 1) → Type*}
    [∀ i, Finite (δ i)] {P : PMF (∀ i : Fin (n + 1), δ i)} {p : ∀ i : Fin (n + 1), PMF (δ i)}
    (hsupp : P.support ⊆ (pi p).support) :
    (P.map (splitFinSucc δ)).support ⊆
      ((p 0).bind fun a₀ => (pi fun j : Fin n => p j.succ).map (a₀, ·)).support := by
  let _ (i : Fin (n + 1)) := Fintype.ofFinite (δ i)
  rw [← pi_map_splitFinSucc p, PMF.support_map, PMF.support_map]
  exact Set.image_mono hsupp

private theorem klSum_pi_eq_seqCondSumFin :
    ∀ {n : ℕ} {δ : Fin n → Type*} [∀ i, Fintype (δ i)]
      (P : PMF (∀ i : Fin n, δ i)) (p : ∀ i : Fin n, PMF (δ i)),
      P.support ⊆ (pi p).support →
      klSum P (pi p) = seqCondSumFin (fun _ => klSum) P p
  | 0, δ, _, P, p, _ => by
      have : Subsingleton (∀ i : Fin 0, δ i) := ⟨fun _ _ => funext fun i => i.elim0⟩
      rw [eq_of_subsingleton P (pi p), klSum_self]
      simp [seqCondSumFin]
  | n + 1, δ, _, P, p, hsupp => by
      set P' := P.map (splitFinSucc δ)
      set P₀ := P'.map Prod.fst
      set pt : ∀ j : Fin n, PMF (δ j.succ) := fun j => p j.succ
      have hsupp' := support_map_splitFinSucc_subset hsupp
      obtain ⟨_, hsuppt⟩ := support_fst_and_conditionalSnd_of_pair_bind hsupp'
      rw [seqCondSumFin_succ, ← klSum_map_equiv P (pi p) (splitFinSucc δ), pi_map_splitFinSucc,
        klSum_pair_bind_eq P' (p 0) (fun _ => pi pt) hsupp']
      congr 1
      refine Finset.sum_congr rfl fun a₀ _ => ?_
      by_cases ha₀ : a₀ ∈ P₀.support
      · rw [klSum_pi_eq_seqCondSumFin (conditionalSnd P' a₀) pt (hsuppt a₀ ha₀)]
      · have hz : P₀ a₀ = 0 := (PMF.mem_support_iff _ _).not.mp ha₀ |> Classical.not_not.mp
        change (P₀ a₀).toReal * _ = (P₀ a₀).toReal * _
        rw [hz, ENNReal.toReal_zero, zero_mul, zero_mul]

private theorem seqCondSumFin_mono_on_support {n : ℕ} {δ : Fin n → Type*} [∀ i, Fintype (δ i)]
    {F G : ∀ k : Fin n, PMF (δ k) → PMF (δ k) → ℝ}
    {P : PMF (∀ i : Fin n, δ i)} {p : ∀ i : Fin n, PMF (δ i)}
    (hsupp : P.support ⊆ (pi p).support)
    (hle : ∀ k (μ : PMF (δ k)), μ.support ⊆ (p k).support → F k μ (p k) ≤ G k μ (p k)) :
    seqCondSumFin F P p ≤ seqCondSumFin G P p := by
  unfold seqCondSumFin
  refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun pref _ => ?_
  by_cases hpref : pref ∈ (P.map (finPrefix k)).support
  · exact mul_le_mul_of_nonneg_left
      (hle k (condCoordPMF P k pref) (support_condCoordPMF_subset hsupp k hpref))
      ENNReal.toReal_nonneg
  · rw [PMF.mem_support_iff, Classical.not_not] at hpref
    simp [hpref]

private theorem seqCondSumFin_add {n : ℕ} {δ : Fin n → Type*} [∀ i, Fintype (δ i)]
    (F G : ∀ k : Fin n, PMF (δ k) → PMF (δ k) → ℝ)
    (P : PMF (∀ i : Fin n, δ i)) (p : ∀ i : Fin n, PMF (δ i)) :
    seqCondSumFin F P p + seqCondSumFin G P p =
      seqCondSumFin (fun k μ ν => F k μ ν + G k μ ν) P p := by
  unfold seqCondSumFin
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun pref _ => by ring

private theorem seqCondSumFin_const_mul {n : ℕ} {δ : Fin n → Type*} [∀ i, Fintype (δ i)]
    (c : ℝ) (F : ∀ k : Fin n, PMF (δ k) → PMF (δ k) → ℝ)
    (P : PMF (∀ i : Fin n, δ i)) (p : ∀ i : Fin n, PMF (δ i)) :
    c * seqCondSumFin F P p = seqCondSumFin (fun k μ ν => c * F k μ ν) P p := by
  unfold seqCondSumFin
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun pref _ => by ring

/-! ### Section 3: Sequential optimal coupling and conditional $T_1$/$T_2$ tensorization -/

private theorem map_swap_apply {β γ : Type*} (μ : PMF (β × γ)) (y : γ) (x : β) :
    (μ.map Prod.swap) (y, x) = μ (x, y) :=
  map_equiv_apply μ (Equiv.prodComm β γ) (y, x)

private theorem seqCouplingFinSucc_apply {n : ℕ} {δ : Fin (n + 1) → Type*}
    (ω₀ : PMF (δ 0 × δ 0))
    (ωt : δ 0 → PMF ((∀ j : Fin n, δ j.succ) × (∀ j : Fin n, δ j.succ)))
    (u v : ∀ i : Fin (n + 1), δ i) :
    seqCouplingFinSucc ω₀ ωt (u, v) =
      ω₀ (u 0, v 0) * (ωt (u 0)) (fun j => u j.succ, fun j => v j.succ) := by
  classical
  let e := Equiv.prodCongr (splitFinSucc δ).symm (splitFinSucc δ).symm
  change ((ω₀.bind fun ab₀ => (ωt ab₀.1).map fun uvt => ((ab₀.1, uvt.1), (ab₀.2, uvt.2))).map e)
      (u, v) = _
  rw [map_equiv_apply, PMF.bind_apply, tsum_eq_single (u 0, v 0)]
  · congr 1
    rw [PMF.map_apply]
    refine (tsum_eq_single (fun j : Fin n => u j.succ, fun j : Fin n => v j.succ) ?_).trans ?_
    · intro uvt huvt
      have hne : e.symm (u, v) ≠ ((u 0, uvt.1), (v 0, uvt.2)) := fun h => by
        apply huvt
        have h1 : uvt.1 = fun j : Fin n => u j.succ := (congrArg (fun x => x.1.2) h).symm
        have h2 : uvt.2 = fun j : Fin n => v j.succ := (congrArg (fun x => x.2.2) h).symm
        exact Prod.ext h1 h2
      exact ite_eq_right hne
    · exact ite_eq_left rfl
  · intro ab₀ hab₀
    have h0 : ((ωt ab₀.1).map fun uvt => ((ab₀.1, uvt.1), (ab₀.2, uvt.2))) (e.symm (u, v)) = 0 := by
      rw [PMF.map_apply]
      refine tsum_eq_zero_iff.mpr fun uvt => ?_
      have hne : e.symm (u, v) ≠ ((ab₀.1, uvt.1), (ab₀.2, uvt.2)) := fun h => by
        apply hab₀
        have h1 : (e.symm (u, v)).1.1 = ab₀.1 := congrArg (fun x => x.1.1) h
        have h2 : (e.symm (u, v)).2.1 = ab₀.2 := congrArg (fun x => x.2.1) h
        exact Prod.ext h1.symm h2.symm
      simp [hne]
    rw [h0, mul_zero]

private theorem conditionalSnd_seqCouplingFinSucc_apply {n : ℕ} {δ : Fin (n + 1) → Type*}
    [∀ i, Finite (δ i)] {P : PMF (∀ i, δ i)} {p : ∀ i, PMF (δ i)}
    {ω₀ : PMF (δ 0 × δ 0)}
    {ωt : δ 0 → PMF ((∀ j : Fin n, δ j.succ) × (∀ j : Fin n, δ j.succ))}
    (hω₀ : IsCoupling ω₀ ((P.map (splitFinSucc δ)).map Prod.fst) (p 0))
    (hωt : ∀ a₀, IsCoupling (ωt a₀) (conditionalSnd (P.map (splitFinSucc δ)) a₀)
      (pi fun j : Fin n => p j.succ))
    {u : ∀ i, δ i} (hu : u ∈ P.support) (v : ∀ i, δ i) :
    conditionalSnd (seqCouplingFinSucc ω₀ ωt) u v =
      conditionalSnd ω₀ (u 0) (v 0) *
        conditionalSnd (ωt (u 0)) (fun j => u j.succ) (fun j => v j.succ) := by
  set P' := P.map (splitFinSucc δ)
  have hc := isCoupling_seqCouplingFinSucc hω₀ hωt
  have hPu : P u = (P'.map Prod.fst) (u 0) * conditionalSnd P' (u 0) (fun j => u j.succ) := by
    rw [marginal_mul_conditionalSnd]
    have heq := map_equiv_apply P (splitFinSucc δ) (u 0, fun j => u j.succ)
    have hinv : (splitFinSucc δ).symm (u 0, fun j => u j.succ) = u := (splitFinSucc δ).left_inv u
    rw [hinv] at heq
    exact heq.symm
  have hPu0 : P u ≠ 0 := (PMF.mem_support_iff P u).mp hu
  have hm0 : (P'.map Prod.fst) (u 0) ≠ 0 := by rw [hPu, mul_ne_zero_iff] at hPu0; exact hPu0.1
  have hct0 : conditionalSnd P' (u 0) (fun j => u j.succ) ≠ 0 := by
    rw [hPu, mul_ne_zero_iff] at hPu0; exact hPu0.2
  rw [conditionalSnd_apply _ u (hc.1.symm ▸ hu), hc.1, seqCouplingFinSucc_apply, hPu,
    conditionalSnd_apply ω₀ (u 0) (hω₀.1.symm ▸ (PMF.mem_support_iff _ _).mpr hm0), hω₀.1,
    conditionalSnd_apply (ωt (u 0)) (fun j => u j.succ)
      ((hωt (u 0)).1.symm ▸ (PMF.mem_support_iff _ _).mpr hct0), (hωt (u 0)).1,
    ENNReal.mul_div_mul_comm (Or.inr (PMF.apply_ne_top _ _)) (Or.inl (PMF.apply_ne_top _ _))]

private theorem condDisagree_zero_left {n : ℕ} {δ : Fin (n + 1) → Type*} [∀ i, Finite (δ i)]
    {P : PMF (∀ i, δ i)} {p : ∀ i, PMF (δ i)} {ω₀ : PMF (δ 0 × δ 0)}
    {ωt : δ 0 → PMF ((∀ j : Fin n, δ j.succ) × (∀ j : Fin n, δ j.succ))}
    (hω₀ : IsCoupling ω₀ ((P.map (splitFinSucc δ)).map Prod.fst) (p 0))
    (hωt : ∀ a₀, IsCoupling (ωt a₀) (conditionalSnd (P.map (splitFinSucc δ)) a₀)
      (pi fun j : Fin n => p j.succ))
    {u : ∀ i, δ i} (hu : u ∈ P.support) :
    ((conditionalSnd (seqCouplingFinSucc ω₀ ωt) u).toOuterMeasure {v | u 0 ≠ v 0}).toReal =
      ((conditionalSnd ω₀ (u 0)).toOuterMeasure {b₀ | u 0 ≠ b₀}).toReal := by
  classical
  let (i : Fin (n + 1)) := Fintype.ofFinite (δ i)
  rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, ← (splitFinSucc δ).symm.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b₀ _ => ?_
  by_cases hb : u 0 ≠ b₀
  · rw [ite_eq_left (show b₀ ∈ {b₀ : δ 0 | u 0 ≠ b₀} from hb)]
    trans ∑ vt : ∀ j : Fin n, δ j.succ,
        (conditionalSnd ω₀ (u 0) b₀).toReal *
          (conditionalSnd (ωt (u 0)) (fun j => u j.succ) vt).toReal
    · refine Finset.sum_congr rfl fun vt _ => ?_
      rw [ite_eq_left
            (show (splitFinSucc δ).symm (b₀, vt) ∈ {v : ∀ i, δ i | u 0 ≠ v 0} from hb),
        conditionalSnd_seqCouplingFinSucc_apply hω₀ hωt hu, ENNReal.toReal_mul]; rfl
    · rw [← Finset.mul_sum, sum_toReal, mul_one]
  · rw [ite_eq_right (show b₀ ∉ {b₀ : δ 0 | u 0 ≠ b₀} from hb)]
    exact Finset.sum_eq_zero fun vt _ =>
      ite_eq_right (show (splitFinSucc δ).symm (b₀, vt) ∉ {v : ∀ i, δ i | u 0 ≠ v 0} from hb)

private theorem condDisagree_succ_left {n : ℕ} {δ : Fin (n + 1) → Type*} [∀ i, Finite (δ i)]
    {P : PMF (∀ i, δ i)} {p : ∀ i, PMF (δ i)} {ω₀ : PMF (δ 0 × δ 0)}
    {ωt : δ 0 → PMF ((∀ j : Fin n, δ j.succ) × (∀ j : Fin n, δ j.succ))}
    (hω₀ : IsCoupling ω₀ ((P.map (splitFinSucc δ)).map Prod.fst) (p 0))
    (hωt : ∀ a₀, IsCoupling (ωt a₀) (conditionalSnd (P.map (splitFinSucc δ)) a₀)
      (pi fun j : Fin n => p j.succ))
    {u : ∀ i, δ i} (hu : u ∈ P.support) (j : Fin n) :
    ((conditionalSnd (seqCouplingFinSucc ω₀ ωt) u).toOuterMeasure
        {v | u j.succ ≠ v j.succ}).toReal =
      ((conditionalSnd (ωt (u 0)) (fun m => u m.succ)).toOuterMeasure
        {vt | u j.succ ≠ vt j}).toReal := by
  classical
  let (i : Fin (n + 1)) := Fintype.ofFinite (δ i)
  rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, ← (splitFinSucc δ).symm.sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun vt _ => ?_
  by_cases hvt : u j.succ ≠ vt j
  · rw [ite_eq_left (show vt ∈ {vt : ∀ m : Fin n, δ m.succ | u j.succ ≠ vt j} from hvt)]
    trans ∑ b₀ : δ 0, (conditionalSnd ω₀ (u 0) b₀).toReal *
        (conditionalSnd (ωt (u 0)) (fun m => u m.succ) vt).toReal
    · refine Finset.sum_congr rfl fun b₀ _ => ?_
      rw [ite_eq_left
            (show (splitFinSucc δ).symm (b₀, vt) ∈ {v : ∀ i, δ i | u j.succ ≠ v j.succ} from hvt),
        conditionalSnd_seqCouplingFinSucc_apply hω₀ hωt hu, ENNReal.toReal_mul]; rfl
    · rw [← Finset.sum_mul, sum_toReal, one_mul]
  · rw [ite_eq_right (show vt ∉ {vt : ∀ m : Fin n, δ m.succ | u j.succ ≠ vt j} from hvt)]
    exact Finset.sum_eq_zero fun b₀ _ =>
      ite_eq_right
        (show (splitFinSucc δ).symm (b₀, vt) ∉ {v : ∀ i, δ i | u j.succ ≠ v j.succ} from hvt)

private theorem condDisagreeSqLeft_seqCouplingFinSucc {n : ℕ} {δ : Fin (n + 1) → Type*}
    [∀ i, Fintype (δ i)] {P : PMF (∀ i, δ i)} {p : ∀ i, PMF (δ i)}
    {ω₀ : PMF (δ 0 × δ 0)}
    {ωt : δ 0 → PMF ((∀ j : Fin n, δ j.succ) × (∀ j : Fin n, δ j.succ))}
    (hω₀ : IsCoupling ω₀ ((P.map (splitFinSucc δ)).map Prod.fst) (p 0))
    (hdis₀ : (ω₀.toOuterMeasure {ab₀ | ab₀.1 ≠ ab₀.2}).toReal =
      dist ((P.map (splitFinSucc δ)).map Prod.fst) (p 0))
    (hωt : ∀ a₀, IsCoupling (ωt a₀) (conditionalSnd (P.map (splitFinSucc δ)) a₀)
      (pi fun j : Fin n => p j.succ)) :
    condDisagreeSqLeft (seqCouplingFinSucc ω₀ ωt) =
      oneDimT2 ((P.map (splitFinSucc δ)).map Prod.fst) (p 0) +
        ∑ a₀, (((P.map (splitFinSucc δ)).map Prod.fst) a₀).toReal *
          condDisagreeSqLeft (ωt a₀) := by
  set P' := P.map (splitFinSucc δ)
  set P₀ := P'.map Prod.fst
  have hc := isCoupling_seqCouplingFinSucc hω₀ hωt
  unfold condDisagreeSqLeft
  rw [hc.1]
  simp_rw [Fin.sum_univ_succ, mul_add]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [← optimal_coupling_condDisagreeSq_left hω₀ hdis₀, ← (splitFinSucc δ).symm.sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a₀ _ => ?_
    have hrow : ∀ ut : ∀ j : Fin n, δ j.succ,
        (P ((splitFinSucc δ).symm (a₀, ut))).toReal *
          ((conditionalSnd (seqCouplingFinSucc ω₀ ωt)
            ((splitFinSucc δ).symm (a₀, ut))).toOuterMeasure
              {v | (splitFinSucc δ).symm (a₀, ut) 0 ≠ v 0}).toReal ^ 2 =
        (P₀ a₀).toReal * (conditionalSnd P' a₀ ut).toReal *
          ((conditionalSnd ω₀ a₀).toOuterMeasure {b₀ | a₀ ≠ b₀}).toReal ^ 2 := fun ut => by
      have hPeq : P ((splitFinSucc δ).symm (a₀, ut)) = P₀ a₀ * conditionalSnd P' a₀ ut := by
        rw [marginal_mul_conditionalSnd]; exact (map_equiv_apply P (splitFinSucc δ) (a₀, ut)).symm
      by_cases hu : (splitFinSucc δ).symm (a₀, ut) ∈ P.support
      · rw [condDisagree_zero_left hω₀ hωt hu, hPeq, ENNReal.toReal_mul]; rfl
      · rw [PMF.mem_support_iff, Classical.not_not] at hu
        rw [hu, ENNReal.toReal_zero, zero_mul, ← ENNReal.toReal_mul, ← hPeq, hu,
          ENNReal.toReal_zero, zero_mul]
    simp_rw [hrow, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sum_toReal, one_mul]
  · rw [← (splitFinSucc δ).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a₀ _ => ?_
    rw [(hωt a₀).1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ut _ => ?_
    have hPeq : P ((splitFinSucc δ).symm (a₀, ut)) = P₀ a₀ * conditionalSnd P' a₀ ut := by
      rw [marginal_mul_conditionalSnd]; exact (map_equiv_apply P (splitFinSucc δ) (a₀, ut)).symm
    by_cases hu : (splitFinSucc δ).symm (a₀, ut) ∈ P.support
    · rw [hPeq, ENNReal.toReal_mul, mul_assoc]
      congr 2
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [condDisagree_succ_left hω₀ hωt hu j]; rfl
    · rw [PMF.mem_support_iff, Classical.not_not] at hu
      rw [hu, ENNReal.toReal_zero, zero_mul, ← mul_assoc, ← ENNReal.toReal_mul, ← hPeq, hu,
        ENNReal.toReal_zero, zero_mul]

private theorem conditionalSnd_swap_seqCouplingFinSucc_apply {n : ℕ} {δ : Fin (n + 1) → Type*}
    [∀ i, Finite (δ i)] {P : PMF (∀ i, δ i)} {p : ∀ i, PMF (δ i)}
    {ω₀ : PMF (δ 0 × δ 0)}
    {ωt : δ 0 → PMF ((∀ j : Fin n, δ j.succ) × (∀ j : Fin n, δ j.succ))}
    (hω₀ : IsCoupling ω₀ ((P.map (splitFinSucc δ)).map Prod.fst) (p 0))
    (hωt : ∀ a₀, IsCoupling (ωt a₀) (conditionalSnd (P.map (splitFinSucc δ)) a₀)
      (pi fun j : Fin n => p j.succ))
    {v : ∀ i, δ i} (hv : v ∈ (pi p).support) (u : ∀ i, δ i) :
    conditionalSnd ((seqCouplingFinSucc ω₀ ωt).map Prod.swap) v u =
      conditionalSnd (ω₀.map Prod.swap) (v 0) (u 0) *
        conditionalSnd ((ωt (u 0)).map Prod.swap) (fun j => v j.succ) (fun j => u j.succ) := by
  have hc := isCoupling_seqCouplingFinSucc hω₀ hωt
  have hQv : pi p v = p 0 (v 0) * (pi fun j : Fin n => p j.succ) (fun j => v j.succ) := by
    rw [pi_apply, pi_apply, Fin.prod_univ_succ]
  have hQv0 : pi p v ≠ 0 := (PMF.mem_support_iff _ v).mp hv
  have hq0 : p 0 (v 0) ≠ 0 := by rw [hQv, mul_ne_zero_iff] at hQv0; exact hQv0.1
  have hqt : (pi fun j : Fin n => p j.succ) (fun j => v j.succ) ≠ 0 := by
    rw [hQv, mul_ne_zero_iff] at hQv0; exact hQv0.2
  rw [conditionalSnd_apply _ v (hc.symm.1.symm ▸ hv), hc.symm.1, map_swap_apply,
    seqCouplingFinSucc_apply, hQv,
    conditionalSnd_apply (ω₀.map Prod.swap) (v 0)
      (hω₀.symm.1.symm ▸ (PMF.mem_support_iff _ _).mpr hq0),
    hω₀.symm.1, map_swap_apply,
    conditionalSnd_apply ((ωt (u 0)).map Prod.swap) (fun j => v j.succ)
      ((hωt (u 0)).symm.1.symm ▸ (PMF.mem_support_iff _ _).mpr hqt),
    (hωt (u 0)).symm.1, map_swap_apply,
    ENNReal.mul_div_mul_comm (Or.inr (PMF.apply_ne_top _ _)) (Or.inl (PMF.apply_ne_top _ _))]

private theorem condDisagree_zero_right {n : ℕ} {δ : Fin (n + 1) → Type*} [∀ i, Finite (δ i)]
    {P : PMF (∀ i, δ i)} {p : ∀ i, PMF (δ i)} {ω₀ : PMF (δ 0 × δ 0)}
    {ωt : δ 0 → PMF ((∀ j : Fin n, δ j.succ) × (∀ j : Fin n, δ j.succ))}
    (hω₀ : IsCoupling ω₀ ((P.map (splitFinSucc δ)).map Prod.fst) (p 0))
    (hωt : ∀ a₀, IsCoupling (ωt a₀) (conditionalSnd (P.map (splitFinSucc δ)) a₀)
      (pi fun j : Fin n => p j.succ))
    {v : ∀ i, δ i} (hv : v ∈ (pi p).support) :
    ((conditionalSnd ((seqCouplingFinSucc ω₀ ωt).map Prod.swap) v).toOuterMeasure
        {u | v 0 ≠ u 0}).toReal =
      ((conditionalSnd (ω₀.map Prod.swap) (v 0)).toOuterMeasure {a₀ | a₀ ≠ v 0}).toReal := by
  classical
  let (i : Fin (n + 1)) := Fintype.ofFinite (δ i)
  rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal,
    ← (splitFinSucc δ).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a₀ _ => ?_
  by_cases ha : a₀ ≠ v 0
  · rw [ite_eq_left (show a₀ ∈ {a₀ : δ 0 | a₀ ≠ v 0} from ha)]
    trans ∑ ut : ∀ j : Fin n, δ j.succ,
        (conditionalSnd (ω₀.map Prod.swap) (v 0) a₀).toReal *
          (conditionalSnd ((ωt a₀).map Prod.swap) (fun j => v j.succ) ut).toReal
    · refine Finset.sum_congr rfl fun ut _ => ?_
      rw [ite_eq_left
            (show (splitFinSucc δ).symm (a₀, ut) ∈ {u : ∀ i, δ i | v 0 ≠ u 0} from ha.symm),
        conditionalSnd_swap_seqCouplingFinSucc_apply hω₀ hωt hv, ENNReal.toReal_mul]; rfl
    · rw [← Finset.mul_sum, sum_toReal, mul_one]
  · rw [ite_eq_right (show a₀ ∉ {a₀ : δ 0 | a₀ ≠ v 0} from ha)]
    exact Finset.sum_eq_zero fun ut _ =>
      ite_eq_right (show (splitFinSucc δ).symm (a₀, ut) ∉ {u : ∀ i, δ i | v 0 ≠ u 0} from
        fun h : v 0 ≠ a₀ => ha h.symm)

private theorem condDisagree_succ_right {n : ℕ} {δ : Fin (n + 1) → Type*} [∀ i, Fintype (δ i)]
    {P : PMF (∀ i, δ i)} {p : ∀ i, PMF (δ i)} {ω₀ : PMF (δ 0 × δ 0)}
    {ωt : δ 0 → PMF ((∀ j : Fin n, δ j.succ) × (∀ j : Fin n, δ j.succ))}
    (hω₀ : IsCoupling ω₀ ((P.map (splitFinSucc δ)).map Prod.fst) (p 0))
    (hωt : ∀ a₀, IsCoupling (ωt a₀) (conditionalSnd (P.map (splitFinSucc δ)) a₀)
      (pi fun j : Fin n => p j.succ))
    {v : ∀ i, δ i} (hv : v ∈ (pi p).support) (j : Fin n) :
    ((conditionalSnd ((seqCouplingFinSucc ω₀ ωt).map Prod.swap) v).toOuterMeasure
        {u | v j.succ ≠ u j.succ}).toReal =
      ∑ a₀, (conditionalSnd (ω₀.map Prod.swap) (v 0) a₀).toReal *
        ((conditionalSnd ((ωt a₀).map Prod.swap) (fun m => v m.succ)).toOuterMeasure
          {ut | v j.succ ≠ ut j}).toReal := by
  classical
  rw [toOuterMeasure_apply_toReal, ← (splitFinSucc δ).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a₀ _ => ?_
  rw [toOuterMeasure_apply_toReal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ut _ => ?_
  by_cases hut : v j.succ ≠ ut j
  · rw [ite_eq_left
        (show (splitFinSucc δ).symm (a₀, ut) ∈ {u : ∀ i, δ i | v j.succ ≠ u j.succ} from hut),
      ite_eq_left (show ut ∈ {ut : ∀ m : Fin n, δ m.succ | v j.succ ≠ ut j} from hut),
      conditionalSnd_swap_seqCouplingFinSucc_apply hω₀ hωt hv, ENNReal.toReal_mul]; rfl
  · rw [ite_eq_right
        (show (splitFinSucc δ).symm (a₀, ut) ∉ {u : ∀ i, δ i | v j.succ ≠ u j.succ} from hut),
      ite_eq_right (show ut ∉ {ut : ∀ m : Fin n, δ m.succ | v j.succ ≠ ut j} from hut), mul_zero]

private theorem condDisagreeSqRight_tail_le {n : ℕ} {δ : Fin (n + 1) → Type*} [∀ i, Fintype (δ i)]
    {P : PMF (∀ i, δ i)} {p : ∀ i, PMF (δ i)} {ω₀ : PMF (δ 0 × δ 0)}
    {ωt : δ 0 → PMF ((∀ j : Fin n, δ j.succ) × (∀ j : Fin n, δ j.succ))}
    (hω₀ : IsCoupling ω₀ ((P.map (splitFinSucc δ)).map Prod.fst) (p 0))
    (hωt : ∀ a₀, IsCoupling (ωt a₀) (conditionalSnd (P.map (splitFinSucc δ)) a₀)
      (pi fun j : Fin n => p j.succ)) :
    ∑ v, (pi p v).toReal *
        ∑ j : Fin n, ((conditionalSnd ((seqCouplingFinSucc ω₀ ωt).map Prod.swap) v).toOuterMeasure
          {u | v j.succ ≠ u j.succ}).toReal ^ 2 ≤
      ∑ a₀, (((P.map (splitFinSucc δ)).map Prod.fst) a₀).toReal *
        condDisagreeSqRight (ωt a₀) := by
  set P₀ := (P.map (splitFinSucc δ)).map Prod.fst
  set pt : ∀ j : Fin n, PMF (δ j.succ) := fun j => p j.succ
  let g (a₀ : δ 0) (vt : ∀ j : Fin n, δ j.succ) (j : Fin n) : ℝ :=
    ((conditionalSnd ((ωt a₀).map Prod.swap) vt).toOuterMeasure {ut | vt j ≠ ut j}).toReal
  let f (v : ∀ i, δ i) (j : Fin n) : ℝ :=
    ((conditionalSnd ((seqCouplingFinSucc ω₀ ωt).map Prod.swap) v).toOuterMeasure
      {u | v j.succ ≠ u j.succ}).toReal
  change ∑ v, (pi p v).toReal * ∑ j : Fin n, f v j ^ 2 ≤ _
  rw [← (splitFinSucc δ).symm.sum_comp, Fintype.sum_prod_type]
  have hterm (b₀ : δ 0) (vt : ∀ j : Fin n, δ j.succ) :
      (pi p ((splitFinSucc δ).symm (b₀, vt))).toReal *
        ∑ j : Fin n, f ((splitFinSucc δ).symm (b₀, vt)) j ^ 2 ≤
      ∑ a₀, (ω₀ (a₀, b₀)).toReal * ((pi pt vt).toReal * ∑ j : Fin n, g a₀ vt j ^ 2) := by
    have hQeq : pi p ((splitFinSucc δ).symm (b₀, vt)) = p 0 b₀ * pi pt vt := by
      rw [pi_apply, pi_apply, Fin.prod_univ_succ]; rfl
    by_cases hv : (splitFinSucc δ).symm (b₀, vt) ∈ (pi p).support
    · have hsum_le : ∑ j : Fin n, f ((splitFinSucc δ).symm (b₀, vt)) j ^ 2 ≤
          ∑ a₀, (conditionalSnd (ω₀.map Prod.swap) b₀ a₀).toReal * ∑ j : Fin n, g a₀ vt j ^ 2 := by
        have hrew : ∀ j : Fin n, f ((splitFinSucc δ).symm (b₀, vt)) j =
            ∑ a₀, (conditionalSnd (ω₀.map Prod.swap) b₀ a₀).toReal * g a₀ vt j := fun j =>
          condDisagree_succ_right hω₀ hωt hv j
        simp_rw [hrew]
        exact sum_sq_sum_toReal_mul_le (conditionalSnd (ω₀.map Prod.swap) b₀)
          (fun a₀ j => g a₀ vt j)
      refine (mul_le_mul_of_nonneg_left hsum_le ENNReal.toReal_nonneg).trans_eq ?_
      rw [hQeq, ENNReal.toReal_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₀ _ => ?_
      have hmarg : (p 0 b₀).toReal * (conditionalSnd (ω₀.map Prod.swap) b₀ a₀).toReal =
          (ω₀ (a₀, b₀)).toReal := by
        rw [← ENNReal.toReal_mul, ← hω₀.symm.1, marginal_mul_conditionalSnd, map_swap_apply]
      rw [← mul_assoc, mul_comm ((p 0 b₀).toReal * (pi pt vt).toReal), ← mul_assoc,
        mul_comm _ (p 0 b₀).toReal, hmarg, mul_assoc]
    · rw [PMF.mem_support_iff, Classical.not_not] at hv
      rw [hv, ENNReal.toReal_zero, zero_mul]
      exact Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
        (mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  calc _ ≤ ∑ b₀, ∑ vt, ∑ a₀, (ω₀ (a₀, b₀)).toReal *
            ((pi pt vt).toReal * ∑ j : Fin n, g a₀ vt j ^ 2) :=
          Finset.sum_le_sum fun b₀ _ => Finset.sum_le_sum fun vt _ => hterm b₀ vt
    _ = ∑ a₀, (∑ b₀, (ω₀ (a₀, b₀)).toReal) *
          ∑ vt, (pi pt vt).toReal * ∑ j : Fin n, g a₀ vt j ^ 2 := by
          rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₀ _ => by simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = ∑ a₀, (P₀ a₀).toReal * condDisagreeSqRight (ωt a₀) := by
          refine Finset.sum_congr rfl fun a₀ _ => ?_
          have hrow : ∑ b₀, (ω₀ (a₀, b₀)).toReal = (P₀ a₀).toReal := by
            rw [← hω₀.1, map_fst_apply, tsum_fintype,
              ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)]
          unfold condDisagreeSqRight condDisagreeSqLeft
          rw [hrow, (hωt a₀).symm.1]

private theorem condDisagreeSqRight_seqCouplingFinSucc {n : ℕ} {δ : Fin (n + 1) → Type*}
    [∀ i, Fintype (δ i)] {P : PMF (∀ i, δ i)} {p : ∀ i, PMF (δ i)}
    {ω₀ : PMF (δ 0 × δ 0)}
    {ωt : δ 0 → PMF ((∀ j : Fin n, δ j.succ) × (∀ j : Fin n, δ j.succ))}
    (hω₀ : IsCoupling ω₀ ((P.map (splitFinSucc δ)).map Prod.fst) (p 0))
    (hdis₀ : (ω₀.toOuterMeasure {ab₀ | ab₀.1 ≠ ab₀.2}).toReal =
      dist ((P.map (splitFinSucc δ)).map Prod.fst) (p 0))
    (hωt : ∀ a₀, IsCoupling (ωt a₀) (conditionalSnd (P.map (splitFinSucc δ)) a₀)
      (pi fun j : Fin n => p j.succ)) :
    condDisagreeSqRight (seqCouplingFinSucc ω₀ ωt) ≤
      oneDimT2 (p 0) ((P.map (splitFinSucc δ)).map Prod.fst) +
        ∑ a₀, (((P.map (splitFinSucc δ)).map Prod.fst) a₀).toReal *
          condDisagreeSqRight (ωt a₀) := by
  set pt : ∀ j : Fin n, PMF (δ j.succ) := fun j => p j.succ
  have hc := isCoupling_seqCouplingFinSucc hω₀ hωt
  unfold condDisagreeSqRight condDisagreeSqLeft
  rw [hc.symm.1]
  simp_rw [Fin.sum_univ_succ, mul_add]
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ (condDisagreeSqRight_tail_le hω₀ hωt)
  rw [← optimal_coupling_condDisagreeSq_right hω₀ hdis₀, ← (splitFinSucc δ).symm.sum_comp,
    Fintype.sum_prod_type]
  refine le_of_eq (Finset.sum_congr rfl fun b₀ _ => ?_)
  have hrow : ∀ vt : ∀ j : Fin n, δ j.succ,
      (pi p ((splitFinSucc δ).symm (b₀, vt))).toReal *
        ((conditionalSnd ((seqCouplingFinSucc ω₀ ωt).map Prod.swap)
          ((splitFinSucc δ).symm (b₀, vt))).toOuterMeasure
            {u | (splitFinSucc δ).symm (b₀, vt) 0 ≠ u 0}).toReal ^ 2 =
      (p 0 b₀).toReal * (pi pt vt).toReal *
        ((conditionalSnd (ω₀.map Prod.swap) b₀).toOuterMeasure {a₀ | a₀ ≠ b₀}).toReal ^ 2 :=
    fun vt => by
      have hQeq : pi p ((splitFinSucc δ).symm (b₀, vt)) = p 0 b₀ * pi pt vt := by
        rw [pi_apply, pi_apply, Fin.prod_univ_succ]; rfl
      by_cases hv : (splitFinSucc δ).symm (b₀, vt) ∈ (pi p).support
      · rw [condDisagree_zero_right hω₀ hωt hv, hQeq, ENNReal.toReal_mul]; rfl
      · rw [PMF.mem_support_iff, Classical.not_not] at hv
        rw [hv, ENNReal.toReal_zero, zero_mul, ← ENNReal.toReal_mul, ← hQeq, hv,
          ENNReal.toReal_zero, zero_mul]
  simp_rw [hrow, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sum_toReal, one_mul]

private theorem seqCouplingFinSucc_sum_sq_disagree_le_etv {n : ℕ} {δ : Fin (n + 1) → Type*}
    [∀ i, Fintype (δ i)] {P : PMF (∀ i, δ i)} {p : ∀ i, PMF (δ i)}
    {ω₀ : PMF (δ 0 × δ 0)}
    (hω₀_fst : ω₀.map Prod.fst = (P.map (splitFinSucc δ)).map Prod.fst)
    (hω₀_dis : (ω₀.toOuterMeasure {ab₀ | ab₀.1 ≠ ab₀.2}).toReal =
      dist ((P.map (splitFinSucc δ)).map Prod.fst) (p 0))
    {ωt : δ 0 → PMF ((∀ j : Fin n, δ j.succ) × (∀ j : Fin n, δ j.succ))}
    (hωt_etv : ∀ a₀ ∈ ((P.map (splitFinSucc δ)).map Prod.fst).support,
      ∑ j : Fin n, ((ωt a₀).toOuterMeasure {uvt | uvt.1 j ≠ uvt.2 j}).toReal ^ 2 ≤
        seqCondSumFin (fun _ μ ν => dist μ ν ^ 2)
          (conditionalSnd (P.map (splitFinSucc δ)) a₀) (fun j => p j.succ)) :
    ∑ i : Fin (n + 1),
        ((seqCouplingFinSucc ω₀ ωt).toOuterMeasure {uv | uv.1 i ≠ uv.2 i}).toReal ^ 2 ≤
      seqCondSumFin (fun _ μ ν => dist μ ν ^ 2) P p := by
  set P' := P.map (splitFinSucc δ)
  set P₀ := P'.map Prod.fst
  rw [Fin.sum_univ_succ, disagree_zero_seqCouplingFinSucc, hω₀_dis, seqCondSumFin_succ]
  simp_rw [disagree_succ_seqCouplingFinSucc, hω₀_fst]
  refine add_le_add le_rfl
    ((sum_sq_sum_toReal_mul_le P₀ _).trans (Finset.sum_le_sum fun a₀ _ => ?_))
  by_cases ha₀ : a₀ ∈ P₀.support
  · exact mul_le_mul_of_nonneg_left (hωt_etv a₀ ha₀) ENNReal.toReal_nonneg
  · have hz : P₀ a₀ = 0 := (PMF.mem_support_iff _ _).not.mp ha₀ |> Classical.not_not.mp
    rw [hz, ENNReal.toReal_zero, zero_mul, zero_mul]

private theorem exists_martonSeqCoupling_fin :
    ∀ (n : ℕ) {δ : Fin n → Type*} [∀ i, Fintype (δ i)]
      (P : PMF (∀ i : Fin n, δ i)) (p : ∀ i : Fin n, PMF (δ i)),
      P.support ⊆ (pi p).support →
      ∃ ω, IsCoupling ω P (pi p) ∧
        ∑ i : Fin n, (ω.toOuterMeasure {uv | uv.1 i ≠ uv.2 i}).toReal ^ 2 ≤
          seqCondSumFin (fun _ μ ν => dist μ ν ^ 2) P p ∧
        condDisagreeSqLeft ω = seqCondSumFin (fun _ μ ν => oneDimT2 μ ν) P p ∧
        condDisagreeSqRight ω ≤ seqCondSumFin (fun _ μ ν => oneDimT2 ν μ) P p
  | 0, δ, _, P, p, _ => by
      have : Subsingleton (∀ i : Fin 0, δ i) := ⟨fun _ _ => funext fun i => i.elim0⟩
      refine ⟨P.map fun u => (u, u),
        by simpa only [← eq_of_subsingleton P (pi p)] using IsCoupling.refl P, ?_, ?_, ?_⟩
      · simp [seqCondSumFin]
      · simp [condDisagreeSqLeft, seqCondSumFin]
      · simp [condDisagreeSqRight, condDisagreeSqLeft, seqCondSumFin]
  | n + 1, δ, _, P, p, hsupp => by
      classical
      set P' := P.map (splitFinSucc δ)
      set P₀ := P'.map Prod.fst
      set pt : ∀ j : Fin n, PMF (δ j.succ) := fun j => p j.succ
      obtain ⟨_, hsuppt⟩ :=
        support_fst_and_conditionalSnd_of_pair_bind (support_map_splitFinSucc_subset hsupp)
      obtain ⟨ω₀, hω₀_fst, hω₀_snd, hω₀_dis⟩ := exists_coupling_toReal_eq_dist P₀ (p 0)
      have hrec : ∀ a₀, ∃ ωt, IsCoupling ωt (conditionalSnd P' a₀) (pi pt) ∧
          (a₀ ∈ P₀.support →
            ∑ j : Fin n, (ωt.toOuterMeasure {uv | uv.1 j ≠ uv.2 j}).toReal ^ 2 ≤
              seqCondSumFin (fun _ μ ν => dist μ ν ^ 2) (conditionalSnd P' a₀) pt ∧
            condDisagreeSqLeft ωt =
              seqCondSumFin (fun _ μ ν => oneDimT2 μ ν) (conditionalSnd P' a₀) pt ∧
            condDisagreeSqRight ωt ≤
              seqCondSumFin (fun _ μ ν => oneDimT2 ν μ) (conditionalSnd P' a₀) pt) := fun a₀ => by
        by_cases ha₀ : a₀ ∈ P₀.support
        · obtain ⟨ωt, h1, h2, h3, h4⟩ :=
            exists_martonSeqCoupling_fin n (conditionalSnd P' a₀) pt (hsuppt a₀ ha₀)
          exact ⟨ωt, h1, fun _ => ⟨h2, h3, h4⟩⟩
        · exact ⟨indepCoupling (conditionalSnd P' a₀) (pi pt),
            isCoupling_indepCoupling _ _, fun h => (ha₀ h).elim⟩
      choose ωt hωt_coup hωt_spec using hrec
      refine ⟨seqCouplingFinSucc ω₀ ωt, isCoupling_seqCouplingFinSucc ⟨hω₀_fst, hω₀_snd⟩ hωt_coup,
        seqCouplingFinSucc_sum_sq_disagree_le_etv hω₀_fst hω₀_dis fun a₀ ha₀ =>
          (hωt_spec a₀ ha₀).1, ?_, ?_⟩
      · rw [condDisagreeSqLeft_seqCouplingFinSucc ⟨hω₀_fst, hω₀_snd⟩ hω₀_dis hωt_coup,
          seqCondSumFin_succ]
        congr 1
        refine Finset.sum_congr rfl fun a₀ _ => ?_
        by_cases ha₀ : a₀ ∈ P₀.support
        · rw [(hωt_spec a₀ ha₀).2.1]
        · have hz : P₀ a₀ = 0 := (PMF.mem_support_iff _ _).not.mp ha₀ |> Classical.not_not.mp
          change (P₀ a₀).toReal * _ = (P₀ a₀).toReal * _
          rw [hz, ENNReal.toReal_zero, zero_mul, zero_mul]
      · refine (condDisagreeSqRight_seqCouplingFinSucc
            ⟨hω₀_fst, hω₀_snd⟩ hω₀_dis hωt_coup).trans ?_
        rw [seqCondSumFin_succ]
        refine add_le_add le_rfl (Finset.sum_le_sum fun a₀ _ => ?_)
        by_cases ha₀ : a₀ ∈ P₀.support
        · exact mul_le_mul_of_nonneg_left (hωt_spec a₀ ha₀).2.2 ENNReal.toReal_nonneg
        · have hz : P₀ a₀ = 0 := (PMF.mem_support_iff _ _).not.mp ha₀ |> Classical.not_not.mp
          change (P₀ a₀).toReal * _ ≤ (P₀ a₀).toReal * _
          rw [hz, ENNReal.toReal_zero, zero_mul, zero_mul]

private theorem condDisagreeSqLeft_map_piCongrLeft {n : ℕ} {ι : Type*} [DecidableEq ι] [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (σ : Fin n ≃ ι)
    (ωf : PMF ((∀ k : Fin n, α (σ k)) × (∀ k : Fin n, α (σ k)))) :
    condDisagreeSqLeft
        (ωf.map (Prod.map (Equiv.piCongrLeft α σ) (Equiv.piCongrLeft α σ))) =
      condDisagreeSqLeft ωf := by
  classical
  let ePi := Equiv.piCongrLeft α σ
  let ω := ωf.map (Prod.map ePi ePi)
  have hfst : ω.map Prod.fst = (ωf.map Prod.fst).map ePi := by
    rw [PMF.map_comp, PMF.map_comp]; rfl
  have hcond : ∀ u ∈ (ωf.map Prod.fst).support,
      conditionalSnd ω (ePi u) = (conditionalSnd ωf u).map ePi := fun u hu => by
    have heu : ePi u ∈ (ω.map Prod.fst).support := by
      rw [hfst, PMF.support_map]; exact ⟨u, hu, rfl⟩
    ext v
    rw [conditionalSnd_apply ω (ePi u) heu, hfst, map_equiv_apply (ωf.map Prod.fst) ePi,
      Equiv.symm_apply_apply]
    have hω_eval : ω (ePi u, v) = ωf (u, ePi.symm v) := by
      have h := map_equiv_apply ωf (Equiv.prodCongr ePi ePi) (ePi u, v)
      change ω (ePi u, v) = ωf (ePi.symm (ePi u), ePi.symm v) at h
      rwa [Equiv.symm_apply_apply] at h
    rw [hω_eval, map_equiv_apply (conditionalSnd ωf u) ePi, conditionalSnd_apply ωf u hu]
  unfold condDisagreeSqLeft
  rw [← ePi.sum_comp]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [hfst, map_equiv_apply (ωf.map Prod.fst) ePi, Equiv.symm_apply_apply]
  by_cases hu : u ∈ (ωf.map Prod.fst).support
  · rw [hcond u hu]
    congr 1
    symm
    refine Fintype.sum_equiv σ _ _ fun k => ?_
    congr 2
    rw [PMF.toOuterMeasure_map_apply]
    congr 1; ext v
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, ePi, Equiv.piCongrLeft_apply_apply]
  · rw [PMF.mem_support_iff, Classical.not_not] at hu
    simp [hu]

private theorem support_map_piCongrLeft_symm_subset {n : ℕ} {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Finite (α i)] (σ : Fin n ≃ ι)
    {P : PMF (∀ i, α i)} {p : ∀ i, PMF (α i)} (h : P.support ⊆ (pi p).support) :
    (P.map (Equiv.piCongrLeft α σ).symm).support ⊆ (pi fun k => p (σ k)).support := by
  let _ (i : ι) := Fintype.ofFinite (α i)
  rw [← pi_map_piCongrLeft_symm p σ, PMF.support_map, PMF.support_map]
  exact Set.image_mono h

private theorem seqCondSumFin_le_const_mul_klSum_along {n : ℕ} {ι : Type*} [DecidableEq ι]
    [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)] (σ : Fin n ≃ ι)
    (F : ∀ k : Fin n, PMF (α (σ k)) → PMF (α (σ k)) → ℝ) (c : ℝ)
    {P : PMF (∀ i, α i)} {p : ∀ i, PMF (α i)} (h : P.support ⊆ (pi p).support)
    (hF : ∀ k μ, μ.support ⊆ (p (σ k)).support → F k μ (p (σ k)) ≤ c * klSum μ (p (σ k))) :
    seqCondSumFin F (P.map (Equiv.piCongrLeft α σ).symm) (fun k => p (σ k)) ≤
      c * klSum P (pi p) := by
  let ePi := (Equiv.piCongrLeft α σ).symm
  have hsupp := support_map_piCongrLeft_symm_subset σ h
  rw [← klSum_map_equiv P (pi p) ePi, pi_map_piCongrLeft_symm p σ,
    klSum_pi_eq_seqCondSumFin _ _ hsupp, seqCondSumFin_const_mul]
  exact seqCondSumFin_mono_on_support hsupp hF

section PublicTheorems

variable {n : ℕ} {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]

/-- **Expected conditional squared TV bound**: along any ordering `σ : Fin n ≃ ι`,
`expectedCondTVSq σ P p ≤ klSum P (pi p) / 2`. -/
theorem expectedCondTVSq_le_half_klSum [DecidableEq ι] (σ : Fin n ≃ ι)
    (P : PMF (∀ i, α i)) (p : ∀ i, PMF (α i)) (h : P.support ⊆ (pi p).support) :
    expectedCondTVSq σ P p ≤ klSum P (pi p) / 2 := by
  rw [expectedCondTVSq]
  have hle := seqCondSumFin_le_const_mul_klSum_along σ (fun _ μ ν => dist μ ν ^ 2) (1 / 2) h
    fun _ _ hsub => by linarith [two_mul_dist_sq_le_klSum hsub]
  linarith [hle]

/-- `expectedCondTVSq σ P p ≤ seqCondT2Left σ P p` along any coordinate ordering `σ`. -/
theorem expectedCondTVSq_le_seqCondT2Left (σ : Fin n ≃ ι)
    (P : PMF (∀ i, α i)) (p : ∀ i, PMF (α i)) (h : P.support ⊆ (pi p).support) :
    expectedCondTVSq σ P p ≤ seqCondT2Left σ P p :=
  seqCondSumFin_mono_on_support (support_map_piCongrLeft_symm_subset σ h) fun _ μ _ =>
    dist_sq_le_oneDimT2 μ _

/-- `expectedCondTVSq σ P p ≤ seqCondT2RightUpper σ P p` along any coordinate ordering `σ`. -/
theorem expectedCondTVSq_le_seqCondT2RightUpper (σ : Fin n ≃ ι)
    (P : PMF (∀ i, α i)) (p : ∀ i, PMF (α i)) (h : P.support ⊆ (pi p).support) :
    expectedCondTVSq σ P p ≤ seqCondT2RightUpper σ P p :=
  seqCondSumFin_mono_on_support (support_map_piCongrLeft_symm_subset σ h) fun _ μ _ =>
    dist_sq_le_oneDimT2_swap μ _

/-- **Marton–Samson joint conditional $T_2$ tensorization** [Marton1996, Samson2000,
BoucheronLugosiMassart2013]: along any coordinate ordering `σ : Fin n ≃ ι`,
`seqCondT2Left σ P p + seqCondT2RightUpper σ P p ≤ 2 * klSum P (pi p)`. -/
theorem seqCondT2Left_add_rightUpper_le_two_mul_klSum [DecidableEq ι] (σ : Fin n ≃ ι)
    (P : PMF (∀ i, α i)) (p : ∀ i, PMF (α i)) (h : P.support ⊆ (pi p).support) :
    seqCondT2Left σ P p + seqCondT2RightUpper σ P p ≤ 2 * klSum P (pi p) := by
  rw [seqCondT2Left, seqCondT2RightUpper, seqCondSumFin_add]
  exact seqCondSumFin_le_const_mul_klSum_along σ (fun _ μ ν => oneDimT2 μ ν + oneDimT2 ν μ) 2 h
    fun _ _ hsub => oneDimT2_add_swap_le_two_mul_klSum hsub

/-- **Dembo's `2 * (1 - θ)` tensorized $X$-conditioned $T_2$ inequality** [Dembo1997]:
if `θ` lower-bounds `(p i a).toReal` on `(p i).support` for every `i`, then
`seqCondT2Left σ P p ≤ 2 * (1 - θ) * klSum P (pi p)`. -/
theorem seqCondT2Left_le_dembo_klSum [DecidableEq ι] (σ : Fin n ≃ ι)
    (P : PMF (∀ i, α i)) (p : ∀ i, PMF (α i)) (h : P.support ⊆ (pi p).support)
    {θ : ℝ} (hθ : ∀ i, ∀ a ∈ (p i).support, θ ≤ (p i a).toReal) :
    seqCondT2Left σ P p ≤ 2 * (1 - θ) * klSum P (pi p) :=
  seqCondSumFin_le_const_mul_klSum_along σ (fun _ μ ν => oneDimT2 μ ν) (2 * (1 - θ)) h
    fun k _ hsub => oneDimT2_le_dembo_klSum hsub (hθ (σ k))

/-- **Dembo's `2 * (1 - θ)` tensorized $Y$-conditioned $T_2$ inequality** [Dembo1997]:
if `θ` lower-bounds `(p i a).toReal` on `(p i).support` for every `i`, then
`seqCondT2RightUpper σ P p ≤ 2 * (1 - θ) * klSum P (pi p)`. -/
theorem seqCondT2RightUpper_le_dembo_klSum [DecidableEq ι] (σ : Fin n ≃ ι)
    (P : PMF (∀ i, α i)) (p : ∀ i, PMF (α i)) (h : P.support ⊆ (pi p).support)
    {θ : ℝ} (hθ : ∀ i, ∀ a ∈ (p i).support, θ ≤ (p i a).toReal) :
    seqCondT2RightUpper σ P p ≤ 2 * (1 - θ) * klSum P (pi p) :=
  seqCondSumFin_le_const_mul_klSum_along σ (fun _ μ ν => oneDimT2 ν μ) (2 * (1 - θ)) h
    fun k _ hsub => oneDimT2_swap_le_dembo_klSum hsub (hθ (σ k))

/-- **Full Marton–Samson sequential coupling theorem along an arbitrary ordering `σ : Fin n ≃ ι`**:
constructs a single joint coupling `ω` of `P` and `pi p` witnessing simultaneously:
1. `∑ i, dist (P.map (· i)) (p i) ^ 2 ≤ ∑ i, Pr_ω[u i ≠ v i] ^ 2 ≤ expectedCondTVSq σ P p`,
2. `condDisagreeSqLeft ω = seqCondT2Left σ P p`,
3. `condDisagreeSqRight ω ≤ seqCondT2RightUpper σ P p`, and
4. `condDisagreeSqLeft ω + condDisagreeSqRight ω ≤ 2 * klSum P (pi p)`. -/
theorem exists_martonSeqCoupling_along [DecidableEq ι] (σ : Fin n ≃ ι)
    (P : PMF (∀ i, α i)) (p : ∀ i, PMF (α i)) (h : P.support ⊆ (pi p).support) :
    ∃ ω, IsCoupling ω P (pi p) ∧
      ∑ i : ι, dist (P.map fun u => u i) (p i) ^ 2 ≤
        ∑ i : ι, (ω.toOuterMeasure {uv | uv.1 i ≠ uv.2 i}).toReal ^ 2 ∧
      ∑ i : ι, (ω.toOuterMeasure {uv | uv.1 i ≠ uv.2 i}).toReal ^ 2 ≤
        expectedCondTVSq σ P p ∧
      condDisagreeSqLeft ω = seqCondT2Left σ P p ∧
      condDisagreeSqRight ω ≤ seqCondT2RightUpper σ P p ∧
      condDisagreeSqLeft ω + condDisagreeSqRight ω ≤ 2 * klSum P (pi p) := by
  let ePi := (Equiv.piCongrLeft α σ).symm
  obtain ⟨ωf, hωf_coup, hωf_etv, hωf_left, hωf_right⟩ :=
    exists_martonSeqCoupling_fin n (P.map ePi) (fun k => p (σ k))
      (support_map_piCongrLeft_symm_subset σ h)
  let ω := ωf.map (Prod.map ePi.symm ePi.symm)
  have hω_coup : IsCoupling ω P (pi p) := ⟨by
    calc ω.map Prod.fst = (P.map ePi).map ePi.symm := by
          rw [PMF.map_comp, ← hωf_coup.1, PMF.map_comp]; rfl
      _ = P := by rw [PMF.map_comp, Equiv.symm_comp_self, PMF.map_id], by
    calc ω.map Prod.snd = (pi fun k => p (σ k)).map ePi.symm := by
          rw [PMF.map_comp, ← hωf_coup.2, PMF.map_comp]; rfl
      _ = ((pi p).map ePi).map ePi.symm := by rw [pi_map_piCongrLeft_symm p σ]
      _ = pi p := by rw [PMF.map_comp, Equiv.symm_comp_self, PMF.map_id]⟩
  have hdis_sum : ∑ i : ι, (ω.toOuterMeasure {uv | uv.1 i ≠ uv.2 i}).toReal ^ 2 =
      ∑ k : Fin n, (ωf.toOuterMeasure {uv | uv.1 k ≠ uv.2 k}).toReal ^ 2 := by
    symm
    refine Fintype.sum_equiv σ _ _ fun k => ?_
    congr 2
    rw [PMF.toOuterMeasure_map_apply]
    congr 1; ext ⟨u, v⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Prod.map_fst, Prod.map_snd, ePi,
      Equiv.symm_symm, Equiv.piCongrLeft_apply_apply]
  have hmarg_le : ∑ i : ι, dist (P.map fun u => u i) (p i) ^ 2 ≤
      ∑ i : ι, (ω.toOuterMeasure {uv | uv.1 i ≠ uv.2 i}).toReal ^ 2 :=
    Finset.sum_le_sum fun i _ => by
      have hdi := dist_map_eval_le_disagree i hω_coup
      rw [pi_map_eval] at hdi
      exact pow_le_pow_left₀ dist_nonneg hdi 2
  have hleft_eq : condDisagreeSqLeft ω = seqCondT2Left σ P p :=
    (condDisagreeSqLeft_map_piCongrLeft σ ωf).trans hωf_left
  have hright_le : condDisagreeSqRight ω ≤ seqCondT2RightUpper σ P p := by
    have hswap : ω.map Prod.swap =
        (ωf.map Prod.swap).map (Prod.map (Equiv.piCongrLeft α σ) (Equiv.piCongrLeft α σ)) := by
      rw [PMF.map_comp, PMF.map_comp]; rfl
    have hmap : condDisagreeSqRight ω = condDisagreeSqRight ωf := by
      unfold condDisagreeSqRight
      rw [hswap]
      exact condDisagreeSqLeft_map_piCongrLeft σ (ωf.map Prod.swap)
    exact hmap ▸ hωf_right
  have hsum_le : condDisagreeSqLeft ω + condDisagreeSqRight ω ≤ 2 * klSum P (pi p) := by
    rw [hleft_eq]
    exact (add_le_add le_rfl hright_le).trans
      (seqCondT2Left_add_rightUpper_le_two_mul_klSum σ P p h)
  exact ⟨ω, hω_coup, hmarg_le, hdis_sum ▸ hωf_etv, hleft_eq, hright_le, hsum_le⟩

/-- **Dembo conditional $T_2$ coupling existence**: under a uniform coordinate support floor
`θ ≤ p i a` on `(p i).support`, there exists a single coupling `ω` of `P` and `pi p` with
`condDisagreeSqLeft ω ≤ 2 * (1 - θ) * klSum P (pi p)`,
`condDisagreeSqRight ω ≤ 2 * (1 - θ) * klSum P (pi p)`, and
`condDisagreeSqLeft ω + condDisagreeSqRight ω ≤ 2 * klSum P (pi p)`. -/
theorem exists_isCoupling_condDisagreeSq_le_dembo [DecidableEq ι]
    (P : PMF (∀ i, α i)) (p : ∀ i, PMF (α i))
    (h : P.support ⊆ (pi p).support) {θ : ℝ}
    (hθ : ∀ i, ∀ a ∈ (p i).support, θ ≤ (p i a).toReal) :
    ∃ ω, IsCoupling ω P (pi p) ∧
      condDisagreeSqLeft ω ≤ 2 * (1 - θ) * klSum P (pi p) ∧
      condDisagreeSqRight ω ≤ 2 * (1 - θ) * klSum P (pi p) ∧
      condDisagreeSqLeft ω + condDisagreeSqRight ω ≤ 2 * klSum P (pi p) := by
  let σ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  obtain ⟨ω, hω, _, _, hL, hR, hLR⟩ := exists_martonSeqCoupling_along σ P p h
  refine ⟨ω, hω, ?_, ?_, hLR⟩
  · rw [hL]; exact seqCondT2Left_le_dembo_klSum σ P p h hθ
  · exact hR.trans (seqCondT2RightUpper_le_dembo_klSum σ P p h hθ)

/-- **Weighted $W_{1, w}$ bound via `expectedCondTVSq`**: refines `sq_weightedWasserstein1_pi_le`
through the intermediate coordinate-ordered expected squared conditional TV
`W_{1, w}(P, pi p)² ≤ (∑ i, w i²) * expectedCondTVSq σ P p`. -/
theorem sq_weightedWasserstein1_pi_le_expectedCondTVSq [DecidableEq ι] (σ : Fin n ≃ ι)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (P : PMF (∀ i, α i)) (p : ∀ i, PMF (α i))
    (h : P.support ⊆ (pi p).support) :
    weightedWasserstein1 w P (pi p) ^ 2 ≤ (∑ i, w i ^ 2) * expectedCondTVSq σ P p := by
  obtain ⟨ω, hω_coup, _, hω_etv, _, _, _⟩ := exists_martonSeqCoupling_along σ P p h
  have hw2 : 0 ≤ ∑ i, w i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (w i)
  exact (sq_weightedWasserstein1_le_of_isCoupling hw hω_coup).trans
    (mul_le_mul_of_nonneg_left hω_etv hw2)

/-- **Sharp uniform Boolean hypercube sandwich**: on `ι → Bool` relative to the uniform product
`pi (fun _ => PMF.uniformOfFintype Bool)`, along any ordering `σ : Fin n ≃ ι`,
`expectedCondTVSq ≤ seqCondT2Left ≤ 2 * expectedCondTVSq = seqCondT2RightUpper ≤ klSum` (factor 1
in place of 2 for both `T_2^{σ, X}` and `T̃_2^{σ, Y}`). -/
theorem uniformBool_marton_sandwich [DecidableEq ι] (σ : Fin n ≃ ι) (P : PMF (ι → Bool)) :
    let U : ι → PMF Bool := fun _ => PMF.uniformOfFintype Bool
    expectedCondTVSq σ P U ≤ seqCondT2Left σ P U ∧
      seqCondT2Left σ P U ≤ 2 * expectedCondTVSq σ P U ∧
      2 * expectedCondTVSq σ P U = seqCondT2RightUpper σ P U ∧
      seqCondT2RightUpper σ P U ≤ klSum P (pi U) := by
  intro U
  let ePi := (Equiv.piCongrLeft (fun _ : ι => Bool) σ).symm
  have hsupp : P.support ⊆ (pi U).support := fun u _ => by
    rw [mem_support_pi_iff]; intro i; simp [U, PMF.mem_support_iff]
  have hsupp' := support_map_piCongrLeft_symm_subset σ hsupp
  refine ⟨expectedCondTVSq_le_seqCondT2Left σ P U hsupp, ?_, ?_, ?_⟩
  · rw [seqCondT2Left, expectedCondTVSq, seqCondSumFin_const_mul]
    exact seqCondSumFin_mono_on_support hsupp' fun _ μ _ => (oneDimT2_uniformBool_sandwich μ).2.1
  · rw [expectedCondTVSq, seqCondT2RightUpper, seqCondSumFin_const_mul]
    unfold seqCondSumFin
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun pref _ => ?_
    dsimp only
    rw [(oneDimT2_uniformBool_sandwich (condCoordPMF (P.map ePi) k pref)).2.2.1]
  · rw [seqCondT2RightUpper]
    simpa only [one_mul] using
      seqCondSumFin_le_const_mul_klSum_along σ (fun _ μ ν => oneDimT2 ν μ) 1 hsupp
        fun _ μ _ => by simpa only [one_mul] using (oneDimT2_uniformBool_sandwich μ).2.2.2

end PublicTheorems

end SequentialTensorization

end Cslib.Probability.PMF
