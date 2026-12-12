/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.UniformSpace.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Projected-drift Lyapunov, Barbalat, and Cesàro-average analysis tools

This module provides the domain-independent real-analysis and Carathéodory integral-trajectory
infrastructure shared by wireline and wireless dual congestion control ([OzdaglarSrikant2007],
§22.1, pp. 575–578):

* Uniform inverse continuity of any strictly antitone map on `[0, X]` without assuming continuity
  (`uniform_modulus_of_strictAntiOn`).
* Projected drift `projDrift` and quadratic Lyapunov function `lyapunov`, together with their
  Carathéodory integral differentiation identity (`lyapunov_sub_eq_integral`), monotonicity
  (`antitoneOn_lyapunov_of_pointwise_nonpos`), and integral Barbalat convergence criterion
  (`tendsto_zero_of_lyapunov_pointwise_le_neg`).
* Continuous-time Cesàro integral averaging (`tendsto_cesaro_integral`) and pointwise-sum
  interval integrability (`intervalIntegrable_fun_sum`).

## Main definitions

* `Cslib.GameTheory.projDrift`: projected price drift `(a)^+_b = max a 0` when `b ≤ 0` and `a`
  when `b > 0` ([OzdaglarSrikant2007], Eq. (22.13)).
* `Cslib.GameTheory.lyapunov`: quadratic Lyapunov function `V(p) = (1 / 2) ∑_l (p_l - p*_l)^2`.

## References

* [OzdaglarSrikant2007]
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Cslib.GameTheory

/-! ### Uniform inverse modulus, interval-integrable sums, and Cesàro averages -/

/-- Uniform continuity of the inverse of any strictly antitone function on a bounded interval
`[0, X]`: small changes in `f a` force small changes in `a` (without assuming continuity of `f`). -/
theorem uniform_modulus_of_strictAntiOn {f : ℝ → ℝ} (hf : StrictAntiOn f (Ici 0))
    {X : ℝ} (hX : 0 ≤ X) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ a ∈ Icc 0 X, ∀ b ∈ Icc 0 X, |f a - f b| < η → |a - b| < ε := by
  rcases eq_or_lt_of_le hX with rfl | _
  · refine ⟨1, zero_lt_one, fun a ha b hb _ => ?_⟩
    have ha0 : a = 0 := le_antisymm ha.2 ha.1
    have hb0 : b = 0 := le_antisymm hb.2 hb.1
    simp [ha0, hb0, hε]
  by_contra hnot
  push Not at hnot
  have hpair : ∀ n : ℕ, ∃ p : ℝ × ℝ, p ∈ Icc 0 X ×ˢ Icc 0 X ∧
      |f p.1 - f p.2| < 1 / ((n : ℝ) + 1) ∧ ε ≤ |p.1 - p.2| := fun n => by
    obtain ⟨a, ha, b, hb, hfab, hab⟩ := hnot (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨(a, b), ⟨ha, hb⟩, hfab, hab⟩
  choose p hp_mem hp_f hp_d using hpair
  obtain ⟨⟨a₀, b₀⟩, ⟨ha₀, hb₀⟩, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hp_mem
  have ha_lim : Tendsto (fun n => (p (φ n)).1) atTop (𝓝 a₀) :=
    (continuous_fst.tendsto _).comp hφ_lim
  have hb_lim : Tendsto (fun n => (p (φ n)).2) atTop (𝓝 b₀) :=
    (continuous_snd.tendsto _).comp hφ_lim
  have hdist_ge : ε ≤ |a₀ - b₀| :=
    ge_of_tendsto (ha_lim.sub hb_lim).abs (Eventually.of_forall fun n => hp_d (φ n))
  have hcontra : ∀ {x y : ℝ}, x ∈ Icc 0 X → y ∈ Icc 0 X → x < y →
      ∀ {u v : ℕ → ℝ}, (∀ n, u n ∈ Icc 0 X) → (∀ n, v n ∈ Icc 0 X) →
      Tendsto u atTop (𝓝 x) → Tendsto v atTop (𝓝 y) →
      (∀ n, |f (u n) - f (v n)| < 1 / ((φ n : ℝ) + 1)) → False := by
    intro x y hx hy hxy u v hu hv hu_lim hv_lim hgap
    set c₁ := (2 * x + y) / 3
    set c₂ := (x + 2 * y) / 3
    have hc₁0 : 0 ≤ c₁ := by dsimp only [c₁]; linarith [hx.1, hy.1]
    have hc₂0 : 0 ≤ c₂ := by dsimp only [c₂]; linarith [hx.1, hy.1]
    have hδ : 0 < f c₁ - f c₂ := sub_pos.mpr (hf hc₁0 hc₂0 (by dsimp only [c₁, c₂]; linarith))
    have hev_u : ∀ᶠ n in atTop, u n < c₁ :=
      hu_lim.eventually (Iio_mem_nhds (by dsimp only [c₁]; linarith))
    have hev_v : ∀ᶠ n in atTop, c₂ < v n :=
      hv_lim.eventually (Ioi_mem_nhds (by dsimp only [c₂]; linarith))
    have hev_inv : ∀ᶠ n in atTop, 1 / ((φ n : ℝ) + 1) < f c₁ - f c₂ :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop).eventually
        (Iio_mem_nhds hδ)
    obtain ⟨n, hnu, hnv, hninv⟩ := (hev_u.and (hev_v.and hev_inv)).exists
    have hf1 : f c₁ < f (u n) := hf (hu n).1 hc₁0 hnu
    have hf2 : f (v n) < f c₂ := hf hc₂0 (hv n).1 hnv
    linarith [(abs_lt.mp (hgap n)).2]
  rcases lt_or_gt_of_ne (sub_ne_zero.mp (abs_pos.mp (hε.trans_le hdist_ge))) with hlt | hgt
  · exact hcontra ha₀ hb₀ hlt (fun n => (hp_mem (φ n)).1) (fun n => (hp_mem (φ n)).2)
      ha_lim hb_lim fun n => hp_f (φ n)
  · exact hcontra hb₀ ha₀ hgt (fun n => (hp_mem (φ n)).2) (fun n => (hp_mem (φ n)).1)
      hb_lim ha_lim fun n => by
        rw [abs_sub_comm]
        exact hp_f (φ n)

/-- Pointwise finite sums of interval-integrable functions are interval-integrable. -/
theorem intervalIntegrable_fun_sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℝ}
    {μ : Measure ℝ} {a b : ℝ} (h : ∀ i ∈ s, IntervalIntegrable (f i) μ a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) μ a b := by
  have hfun : (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, f i := by
    ext t
    simp only [Finset.sum_apply]
  rw [hfun]
  exact IntervalIntegrable.sum s h

/-- Integral Barbalat lemma: if `V ≥ 0` on `[0, ∞)` satisfies `V b - V a ≤ ∫ s in a..b, -φ s`
for all `0 ≤ a ≤ b` with `φ ≥ 0` uniformly continuous on `[0, ∞)`, then `φ t → 0` as `t → ∞`. -/
private theorem tendsto_zero_of_integral_le_neg {V φ : ℝ → ℝ}
    (hV0 : ∀ t ∈ Ici (0 : ℝ), 0 ≤ V t)
    (hφ0 : ∀ t ∈ Ici (0 : ℝ), 0 ≤ φ t)
    (hdecay : ∀ a ∈ Ici (0 : ℝ), ∀ b ∈ Ici (0 : ℝ), a ≤ b →
      V b - V a ≤ ∫ s in a..b, -φ s)
    (huc : UniformContinuousOn φ (Ici 0)) :
    Tendsto φ atTop (𝓝 0) := by
  have hφ_cont : ContinuousOn φ (Ici 0) := huc.continuousOn
  have hanti : AntitoneOn V (Ici 0) := fun a ha b hb hab => by
    have hneg_cont : ContinuousOn (fun s => -φ s) (uIcc a b) :=
      (hφ_cont.mono fun s (hs : s ∈ uIcc a b) => (le_min ha hb).trans hs.1).neg
    have hle0 : ∫ s in a..b, -φ s ≤ ∫ _s in a..b, (0 : ℝ) :=
      intervalIntegral.integral_mono_on hab hneg_cont.intervalIntegrable
        intervalIntegrable_const fun s hs => neg_nonpos.mpr (hφ0 s (ha.trans hs.1))
    rw [intervalIntegral.integral_zero] at hle0
    linarith [hdecay a ha b hb hab]
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hnot
  push Not at hnot
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff_le.mp huc (ε / 2) (half_pos hε)
  have hdrop : ∀ u : ℝ, 0 ≤ u → ε ≤ φ u → V (u + δ) ≤ V u - (ε / 2) * δ := fun u hu hφu => by
    have hneg_cont : ContinuousOn (fun s => -φ s) (uIcc u (u + δ)) :=
      (hφ_cont.mono fun s (hs : s ∈ uIcc u (u + δ)) =>
        (le_min hu (by linarith)).trans hs.1).neg
    have hint_le : ∫ s in u..(u + δ), -φ s ≤ ∫ _s in u..(u + δ), -(ε / 2) :=
      intervalIntegral.integral_mono_on (by linarith) hneg_cont.intervalIntegrable
        intervalIntegrable_const fun s hs => by
          have h1 := hδ_uc s (hu.trans hs.1) u hu (by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
            linarith [hs.2])
          rw [Real.dist_eq, abs_le] at h1
          linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
    have hmul : (u + δ - u) * -(ε / 2) = -((ε / 2) * δ) := by ring
    linarith [hdecay u hu (u + δ) (mem_Ici.mpr (by linarith)) (by linarith)]
  have hstep_exists : ∀ T : ℝ, 0 ≤ T → ∃ t ≥ T, ε ≤ φ t := fun T hT => by
    obtain ⟨t, htT, hdist⟩ := hnot T
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hφ0 t (hT.trans htT))] at hdist
    exact ⟨t, htT, hdist⟩
  have hseq : ∀ n : ℕ, ∃ t : ℝ, 0 ≤ t ∧ V (t + δ) ≤ V 0 - ((n + 1 : ℕ) : ℝ) * ((ε / 2) * δ) := by
    intro n
    induction n with
    | zero =>
      obtain ⟨t₀, ht₀, hφ₀⟩ := hstep_exists 0 le_rfl
      refine ⟨t₀, ht₀, ?_⟩
      have h1 := hdrop t₀ ht₀ hφ₀
      have h2 := hanti le_rfl ht₀ ht₀
      push_cast
      linarith
    | succ n ih =>
      obtain ⟨tn, htn0, hVn⟩ := ih
      obtain ⟨t', ht', hφ'⟩ := hstep_exists (tn + δ) (by linarith)
      refine ⟨t', by linarith, ?_⟩
      have h1 := hdrop t' (by linarith) hφ'
      have h2 := hanti (by linarith : (0 : ℝ) ≤ tn + δ) (by linarith : (0 : ℝ) ≤ t') ht'
      push_cast at hVn ⊢
      linarith
  have hstep_pos : 0 < (ε / 2) * δ := mul_pos (half_pos hε) hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (V 0 / ((ε / 2) * δ))
  obtain ⟨tN, htN0, hVN⟩ := hseq N
  have hVN_nonneg : 0 ≤ V (tN + δ) := hV0 (tN + δ) (mem_Ici.mpr (by linarith))
  have hN_mul : V 0 < (N : ℝ) * ((ε / 2) * δ) := (div_lt_iff₀ hstep_pos).mp hN
  push_cast at hVN
  linarith

/-- Continuous-time Cesàro average of a function tending to `c` tends to `c`. -/
theorem tendsto_cesaro_integral {φ : ℝ → ℝ} {c : ℝ}
    (hlim : Tendsto φ atTop (𝓝 c))
    (hint : ∀ T ∈ Ici (0 : ℝ), IntervalIntegrable φ volume 0 T) :
    Tendsto (fun T => (1 / T) * ∫ t in (0 : ℝ)..T, φ t) atTop (𝓝 c) := by
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  obtain ⟨M, hM⟩ := hlim (ε / 2) (half_pos hε)
  let M₀ : ℝ := max M 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right M 0
  have hM_le : M ≤ M₀ := le_max_left M 0
  let C : ℝ := |∫ t in (0 : ℝ)..M₀, (φ t - c)|
  have hC0 : 0 ≤ C := abs_nonneg _
  refine ⟨max (M₀ + 1) (2 * C / ε + 1), fun T hT => ?_⟩
  have hT_gt : M₀ < T := lt_of_lt_of_le (by linarith) (le_trans (le_max_left _ _) hT)
  have hT_pos : 0 < T := lt_of_le_of_lt hM₀_nn hT_gt
  have hsub_int_0T : IntervalIntegrable (fun t => φ t - c) volume 0 T :=
    (hint T hT_pos.le).sub intervalIntegrable_const
  have hsub_int_0M : IntervalIntegrable (fun t => φ t - c) volume 0 M₀ :=
    (hint M₀ hM₀_nn).sub intervalIntegrable_const
  have hsub_int_MT : IntervalIntegrable (fun t => φ t - c) volume M₀ T :=
    hsub_int_0M.symm.trans hsub_int_0T
  have hsplit : (1 / T) * (∫ t in (0 : ℝ)..T, φ t) - c =
      (1 / T) * ((∫ t in (0 : ℝ)..M₀, (φ t - c)) + ∫ t in M₀..T, (φ t - c)) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hsub_int_0M hsub_int_MT,
      intervalIntegral.integral_sub (hint T hT_pos.le) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [hT_pos.ne']
  have htail : |∫ t in M₀..T, (φ t - c)| ≤ (ε / 2) * (T - M₀) := by
    rw [← Real.norm_eq_abs]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2)
      (a := M₀) (b := T) (f := fun t => φ t - c) fun t ht => by
        rw [uIoc_of_le hT_gt.le] at ht
        have hlt := hM t (hM_le.trans ht.1.le)
        rw [Real.dist_eq] at hlt
        simpa only [Real.norm_eq_abs] using hlt.le
    rwa [abs_of_nonneg (sub_nonneg.mpr hT_gt.le)] at h1
  rw [Real.dist_eq, hsplit, abs_mul, abs_of_pos (one_div_pos.mpr hT_pos)]
  have htri : |(∫ t in (0 : ℝ)..M₀, (φ t - c)) + ∫ t in M₀..T, (φ t - c)| ≤
      C + (ε / 2) * (T - M₀) :=
    (abs_add_le _ _).trans (add_le_add le_rfl htail)
  have hC_small : (1 / T) * C < ε / 2 := by
    have h1 : 2 * C / ε < T := lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) hT)
    have h2 : 2 * C < T * ε := (div_lt_iff₀ hε).mp h1
    rw [one_div, inv_mul_eq_div, div_lt_iff₀ hT_pos]
    linarith
  have htail_small : (1 / T) * ((ε / 2) * (T - M₀)) ≤ ε / 2 := by
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hT_pos]
    nlinarith [hM₀_nn, hε]
  have hmul := mul_le_mul_of_nonneg_left htri (one_div_pos.mpr hT_pos).le
  rw [mul_add] at hmul
  linarith

/-! ### Projected drift and quadratic Lyapunov machinery -/

/-- Projected price drift `(a)^+_b = max a 0` when `b ≤ 0` and `a` when `b > 0`
([OzdaglarSrikant2007], §22.1, Eq. (22.13), p. 575). -/
@[expose] noncomputable def projDrift (a b : ℝ) : ℝ :=
  if b ≤ 0 then max a 0 else a

/-- Quadratic Lyapunov function `V(p) = (1 / 2) ∑_l (p_l - p*_l)^2`
([OzdaglarSrikant2007], §22.1, p. 575). -/
@[expose] noncomputable def lyapunov {L : Type*} [Fintype L] (pStar p : L → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ l, (p l - pStar l) ^ 2

theorem lyapunov_nonneg {L : Type*} [Fintype L] (pStar p : L → ℝ) :
    0 ≤ lyapunov pStar p :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem lyapunov_eq_zero_iff {L : Type*} [Fintype L] {pStar p : L → ℝ} :
    lyapunov pStar p = 0 ↔ p = pStar := by
  constructor
  · intro h
    have hsum : ∑ l, (p l - pStar l) ^ 2 = 0 := by
      unfold lyapunov at h
      linarith
    funext l
    have hl := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (p i - pStar i)).mp
      hsum l (Finset.mem_univ l)
    linarith [sq_eq_zero_iff.mp hl]
  · rintro rfl
    simp [lyapunov]

theorem mul_projDrift_le {a p pStar : ℝ} (hp : 0 ≤ p) (hpStar : 0 ≤ pStar) :
    (p - pStar) * projDrift a p ≤ (p - pStar) * a := by
  unfold projDrift
  split_ifs with hp0
  · have hpeq : p = 0 := le_antisymm hp0 hp
    rw [hpeq, zero_sub]
    rcases le_total a 0 with ha | ha
    · rw [max_eq_right ha, mul_zero]
      nlinarith
    · rw [max_eq_left ha]
  · exact le_rfl

theorem le_projDrift (a b : ℝ) : a ≤ projDrift a b := by
  unfold projDrift
  split_ifs
  · exact le_max_left a 0
  · exact le_rfl

theorem abs_projDrift_le (a b : ℝ) : |projDrift a b| ≤ |a| := by
  unfold projDrift
  split_ifs
  · rcases le_total a 0 with ha | ha
    · rw [max_eq_right ha, abs_zero]
      exact abs_nonneg a
    · rw [max_eq_left ha]
  · exact le_rfl

theorem integral_traj_sub {p d : ℝ → ℝ}
    (hp : ∀ t ∈ Ici (0 : ℝ), IntervalIntegrable d volume 0 t ∧ p t = p 0 + ∫ s in (0 : ℝ)..t, d s)
    {a b : ℝ} (ha : a ∈ Ici (0 : ℝ)) (hb : b ∈ Ici (0 : ℝ)) :
    IntervalIntegrable d volume a b ∧ p b - p a = ∫ s in a..b, d s := by
  have hd_ab : IntervalIntegrable d volume a b := (hp a ha).1.symm.trans (hp b hb).1
  refine ⟨hd_ab, ?_⟩
  have hadd := intervalIntegral.integral_add_adjacent_intervals (hp a ha).1 hd_ab
  linarith [(hp a ha).2, (hp b hb).2]

theorem continuousOn_of_integral_traj {p d : ℝ → ℝ}
    (hp : ∀ t ∈ Ici (0 : ℝ), IntervalIntegrable d volume 0 t ∧ p t = p 0 + ∫ s in (0 : ℝ)..t, d s)
    {a b : ℝ} (ha : a ∈ Ici (0 : ℝ)) (hb : b ∈ Ici (0 : ℝ)) :
    ContinuousOn p (uIcc a b) := by
  have hsub := integral_traj_sub hp ha hb
  have hcont : ContinuousOn (fun t => p a + ∫ s in a..t, d s) (uIcc a b) :=
    continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval' hsub.1 left_mem_uIcc)
  refine hcont.congr fun t ht => ?_
  have ht0 : t ∈ Ici (0 : ℝ) := (le_min ha hb).trans ht.1
  linarith [(integral_traj_sub hp ha ht0).2]

theorem lyapunov_sub_eq_integral {L : Type*} [Fintype L]
    {p d : ℝ → L → ℝ} {pStar : L → ℝ}
    (hp : ∀ l, ∀ t ∈ Ici (0 : ℝ),
      IntervalIntegrable (fun s => d s l) volume 0 t ∧
        p t l = p 0 l + ∫ s in (0 : ℝ)..t, d s l)
    {a b : ℝ} (ha : a ∈ Ici (0 : ℝ)) (hb : b ∈ Ici (0 : ℝ)) :
    IntervalIntegrable (fun s => ∑ l, (p s l - pStar l) * d s l) volume a b ∧
      lyapunov pStar (p b) - lyapunov pStar (p a) =
        ∫ s in a..b, ∑ l, (p s l - pStar l) * d s l := by
  have hcoord : ∀ l : L,
      IntervalIntegrable (fun s => (p s l - pStar l) * d s l) volume a b ∧
        (p b l - pStar l) ^ 2 - (p a l - pStar l) ^ 2 =
          2 * ∫ s in a..b, (p s l - pStar l) * d s l := by
    intro l
    have hsub := integral_traj_sub (hp l) ha hb
    have hcont : ContinuousOn (fun s => p s l - pStar l) (uIcc a b) :=
      (continuousOn_of_integral_traj (hp l) ha hb).sub continuousOn_const
    have hint : IntervalIntegrable (fun s => (p s l - pStar l) * d s l) volume a b :=
      hsub.1.continuousOn_mul hcont
    refine ⟨hint, ?_⟩
    let q : ℝ → ℝ := fun s => (p a l - pStar l) + ∫ v in a..s, d v l
    have hq_eq : EqOn q (fun s => p s l - pStar l) (uIcc a b) := fun s hs => by
      have hs0 : s ∈ Ici (0 : ℝ) := (le_min ha hb).trans hs.1
      dsimp only [q]
      linarith [(integral_traj_sub (hp l) ha hs0).2]
    have hq_ac : AbsolutelyContinuousOnInterval q a b :=
      (contDiffOn_const.absolutelyContinuousOnInterval).fun_add
        (hsub.1.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
    have hq_ae_deriv : ∀ᵐ s, s ∈ uIcc a b → deriv q s = d s l := by
      filter_upwards [hsub.1.ae_hasDerivAt_integral] with s hs hs_mem
      exact ((hs hs_mem a left_mem_uIcc).const_add (p a l - pStar l)).deriv
    have hprod := hq_ac.integral_deriv_mul_eq_sub hq_ac
    have hcongr : ∫ s in a..b, (deriv q s * q s + q s * deriv q s) =
        ∫ s in a..b, 2 * ((p s l - pStar l) * d s l) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hq_ae_deriv] with s hs hs_uIoc
      have hs_uIcc : s ∈ uIcc a b := uIoc_subset_uIcc hs_uIoc
      rw [hs hs_uIcc, hq_eq hs_uIcc]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul] at hprod
    rw [hq_eq right_mem_uIcc, hq_eq left_mem_uIcc] at hprod
    linarith [sq (p b l - pStar l), sq (p a l - pStar l)]
  have hint_sum : IntervalIntegrable (fun s => ∑ l, (p s l - pStar l) * d s l) volume a b :=
    intervalIntegrable_fun_sum fun l _ => (hcoord l).1
  refine ⟨hint_sum, ?_⟩
  rw [intervalIntegral.integral_finsetSum fun l _ => (hcoord l).1]
  unfold lyapunov
  have hsum : ∑ l, ((p b l - pStar l) ^ 2 - (p a l - pStar l) ^ 2) =
      2 * ∑ l, ∫ s in a..b, (p s l - pStar l) * d s l := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => (hcoord l).2
  rw [Finset.sum_sub_distrib] at hsum
  linarith

/-- Nonincreasing quadratic Lyapunov function from a pointwise nonpositive drift inner product. -/
theorem antitoneOn_lyapunov_of_pointwise_nonpos {L : Type*} [Fintype L]
    {p d : ℝ → L → ℝ} {pStar : L → ℝ}
    (hp : ∀ l, ∀ t ∈ Ici (0 : ℝ),
      IntervalIntegrable (fun s => d s l) volume 0 t ∧
        p t l = p 0 l + ∫ s in (0 : ℝ)..t, d s l)
    (hnonpos : ∀ s ∈ Ici (0 : ℝ), ∑ l, (p s l - pStar l) * d s l ≤ 0) :
    AntitoneOn (fun t => lyapunov pStar (p t)) (Ici 0) := by
  intro a ha b hb hab
  obtain ⟨hint, heq⟩ := lyapunov_sub_eq_integral (pStar := pStar) hp ha hb
  have hle : ∫ s in a..b, ∑ l, (p s l - pStar l) * d s l ≤ ∫ _s in a..b, (0 : ℝ) :=
    intervalIntegral.integral_mono_on hab hint intervalIntegrable_const fun s hs =>
      hnonpos s (ha.trans hs.1)
  rw [intervalIntegral.integral_zero] at hle
  linarith

/-- Integral Barbalat convergence for a nonnegative uniformly continuous dissipation term `φ`
dominated by the pointwise quadratic Lyapunov drift. -/
theorem tendsto_zero_of_lyapunov_pointwise_le_neg {L : Type*} [Fintype L]
    {p d : ℝ → L → ℝ} {pStar : L → ℝ} {φ : ℝ → ℝ}
    (hp : ∀ l, ∀ t ∈ Ici (0 : ℝ),
      IntervalIntegrable (fun s => d s l) volume 0 t ∧
        p t l = p 0 l + ∫ s in (0 : ℝ)..t, d s l)
    (hφ0 : ∀ t ∈ Ici (0 : ℝ), 0 ≤ φ t)
    (hdecay : ∀ s ∈ Ici (0 : ℝ), ∑ l, (p s l - pStar l) * d s l ≤ -φ s)
    (huc : UniformContinuousOn φ (Ici 0)) :
    Tendsto φ atTop (𝓝 0) := by
  have hφ_cont : ContinuousOn φ (Ici 0) := huc.continuousOn
  refine tendsto_zero_of_integral_le_neg (fun t _ => lyapunov_nonneg pStar (p t)) hφ0 ?_ huc
  intro a ha b hb hab
  obtain ⟨hint, heq⟩ := lyapunov_sub_eq_integral (pStar := pStar) hp ha hb
  rw [heq]
  have hneg_int : IntervalIntegrable (fun s => -φ s) volume a b :=
    (hφ_cont.mono fun s (hs : s ∈ uIcc a b) => (le_min ha hb).trans hs.1).neg.intervalIntegrable
  exact intervalIntegral.integral_mono_on hab hint hneg_int fun s hs => hdecay s (ha.trans hs.1)

/-- Uniform continuity on `s` of a map into a product follows from that of each coordinate. -/
theorem uniformContinuousOn_pi {ι α : Type*} {β : ι → Type*} [UniformSpace α]
    [∀ i, UniformSpace (β i)] {f : α → ∀ i, β i} {s : Set α}
    (h : ∀ i, UniformContinuousOn (fun a => f a i) s) : UniformContinuousOn f s := by
  simp only [uniformContinuousOn_iff_restrict] at h ⊢
  exact uniformContinuous_pi.mpr h

/-- If `f` eventually stays in a compact set `K` on which `Φ` is continuous and vanishes only at
`a`, then `Φ ∘ f → 0` forces `f → a`. -/
theorem tendsto_of_tendsto_comp_zero {ι E : Type*} [TopologicalSpace E] {l : Filter ι}
    {f : ι → E} {Φ : E → ℝ} {K : Set E} {a : E} (hK : IsCompact K) (hΦ : ContinuousOn Φ K)
    (hzero : ∀ y ∈ K, Φ y = 0 → y = a) (hf : ∀ᶠ t in l, f t ∈ K)
    (hlim : Tendsto (fun t => Φ (f t)) l (𝓝 0)) : Tendsto f l (𝓝 a) :=
  hK.tendsto_nhds_of_unique_mapClusterPt hf fun y hy hclus => hzero y hy <| eq_of_nhds_neBot <|
    (hclus.tendsto_comp' ((hΦ y hy).mono_left
      (inf_le_inf_left _ (tendsto_principal.mpr hf)))).clusterPt.mono hlim

end Cslib.GameTheory
