/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Geometry.CAT0.Geodesic
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Angles at a point of a complete CAT(0) space

For points `y, z` of a complete CAT(0) space other than `o`, the *comparison cosine*
`Cslib.CAT0.cosRay o y z r s = ⟨ray o y r, ray o z s⟩_o / (r s)` of the rays at distances `r` and
`s` lies in `[-1, 1]` and does not decrease as `r` or `s` decreases
(`Cslib.CAT0.cosRay_anti_left`, `Cslib.CAT0.cosRay_anti_right`), by the CN inequality. Its
supremum `Cslib.CAT0.cos₀ o y z` is the cosine of the Alexandrov angle at `o`, and it is the limit
of the comparison cosines as both distances tend to zero in any way
(`Cslib.CAT0.tendsto_cosRay`).

The **first variation** (`Cslib.CAT0.tendsto_cosRay_dist`): the comparison cosine of the ray at
distance `t` towards `y` and the point `z` itself also tends to `cos₀ o y z` as `t → 0`. The
lower bound compares `z` with the ray at distance `s = t / ε` towards `z` by the triangle
inequality, and lets `s` and then `ε` tend to zero.

## Main definitions

* `Cslib.CAT0.cosRay`: the comparison cosine of two rays.
* `Cslib.CAT0.cos₀`: the cosine of the angle at `o`.

## References

* [M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, I.1.12, II.3.1 and
  II.3.5][BridsonHaefliger1999]
* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 7.4][OpenAI2026HamiltonianPermanent]
-/

public section

open Filter Topology Set

namespace Cslib

namespace CAT0

variable {Y : Type*} [MetricSpace Y] [CompleteCAT0Space Y]

/-- The *comparison cosine* of the rays at distances `r` and `s` from `o` towards `y` and `z`. -/
@[expose] noncomputable def cosRay (o y z : Y) (r s : ℝ) : ℝ :=
  pairing o (ray o y r) (ray o z s) / (r * s)

theorem cosRay_comm (o y z : Y) (r s : ℝ) : cosRay o y z r s = cosRay o z y s r := by
  rw [cosRay, cosRay, pairing_comm, mul_comm]

theorem ray_dist (o z : Y) : ray o z (dist o z) = z := by
  rcases (dist_nonneg (x := o) (y := z)).lt_or_eq with hpos | h0
  · rw [ray, div_self hpos.ne', min_self, geod_one]
  · rw [ray, ← h0, div_zero, min_eq_right zero_le_one, geod_zero]
    exact (dist_eq_zero.1 h0.symm)

/-- The distance of two rays through their comparison cosine. -/
theorem dist_ray_ray_sq (o y z : Y) {r s : ℝ} (hr : 0 < r) (hry : r ≤ dist o y) (hs : 0 < s)
    (hsz : s ≤ dist o z) :
    dist (ray o y r) (ray o z s) ^ 2 = r ^ 2 + s ^ 2 - 2 * r * s * cosRay o y z r s := by
  have h1 := dist_ray o y hr.le hry
  have h2 := dist_ray o z hs.le hsz
  rw [cosRay, pairing, h1, h2]
  field_simp
  ring

/-- **The comparison cosine does not decrease as the first distance decreases.** -/
theorem cosRay_anti_left (o y z : Y) {r r₂ s : ℝ} (hr : 0 < r) (hrr : r ≤ r₂)
    (hr₂ : r₂ ≤ dist o y) (hs : 0 < s) : cosRay o y z r₂ s ≤ cosRay o y z r s := by
  have hr₂0 : 0 < r₂ := hr.trans_le hrr
  have h := mul_pairing_ray_le o y (ray o z s) hr₂0.le hr₂ (l := r / r₂)
    (div_nonneg hr.le hr₂0.le) ((div_le_one hr₂0).2 hrr)
  rw [div_mul_cancel₀ _ hr₂0.ne'] at h
  rw [cosRay, cosRay, div_le_div_iff₀ (mul_pos hr₂0 hs) (mul_pos hr hs)]
  have : pairing o (ray o y r₂) (ray o z s) * r ≤ pairing o (ray o y r) (ray o z s) * r₂ := by
    have := mul_le_mul_of_nonneg_right h hr₂0.le
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hr₂0.ne'] at this
    linarith
  nlinarith

/-- **The comparison cosine does not decrease as the second distance decreases.** -/
theorem cosRay_anti_right (o y z : Y) {r s s₂ : ℝ} (hr : 0 < r) (hs : 0 < s) (hss : s ≤ s₂)
    (hs₂ : s₂ ≤ dist o z) : cosRay o y z r s₂ ≤ cosRay o y z r s := by
  rw [cosRay_comm o y z r s₂, cosRay_comm o y z r s]
  exact cosRay_anti_left o z y hs hss hs₂ hr

theorem abs_cosRay_le_one (o y z : Y) {r s : ℝ} (hr : 0 < r) (hry : r ≤ dist o y) (hs : 0 < s)
    (hsz : s ≤ dist o z) : |cosRay o y z r s| ≤ 1 := by
  have h := abs_pairing_le o (ray o y r) (ray o z s)
  rw [dist_ray o y hr.le hry, dist_ray o z hs.le hsz] at h
  rw [cosRay, abs_div, abs_of_pos (mul_pos hr hs), div_le_one (mul_pos hr hs)]
  exact h

/-! ### The angle -/

/-- The cosine of the angle at `o` between the directions of `y` and `z`: the supremum of the
comparison cosines (`0` if `y` or `z` is `o`). -/
@[expose] noncomputable def cos₀ (o y z : Y) : ℝ :=
  sSup (image2 (cosRay o y z) (Ioc 0 (dist o y)) (Ioc 0 (dist o z)))

theorem bddAbove_cosRay (o y z : Y) :
    BddAbove (image2 (cosRay o y z) (Ioc 0 (dist o y)) (Ioc 0 (dist o z))) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨r, ⟨hr, hry⟩, s, ⟨hs, hsz⟩, rfl⟩
  exact (le_abs_self _).trans (abs_cosRay_le_one o y z hr hry hs hsz)

theorem cosRay_le_cos₀ (o y z : Y) {r s : ℝ} (hr : 0 < r) (hry : r ≤ dist o y) (hs : 0 < s)
    (hsz : s ≤ dist o z) : cosRay o y z r s ≤ cos₀ o y z :=
  le_csSup (bddAbove_cosRay o y z) ⟨r, ⟨hr, hry⟩, s, ⟨hs, hsz⟩, rfl⟩

theorem cos₀_le_one (o y z : Y) : cos₀ o y z ≤ 1 := by
  by_cases h : (image2 (cosRay o y z) (Ioc 0 (dist o y)) (Ioc 0 (dist o z))).Nonempty
  · refine csSup_le h ?_
    rintro _ ⟨r, ⟨hr, hry⟩, s, ⟨hs, hsz⟩, rfl⟩
    exact (le_abs_self _).trans (abs_cosRay_le_one o y z hr hry hs hsz)
  · rw [cos₀, not_nonempty_iff_eq_empty.1 h, Real.sSup_empty]
    exact zero_le_one

theorem cos₀_comm (o y z : Y) : cos₀ o y z = cos₀ o z y := by
  rw [cos₀, cos₀, image2_swap]
  simp_rw [cosRay_comm o y z]

/-- **The comparison cosines tend to the angle** as both distances tend to zero. -/
theorem tendsto_cosRay {α : Type*} {l : Filter α} {o y z : Y} (hy : y ≠ o) (hz : z ≠ o)
    {r s : α → ℝ} (hr : Tendsto r l (𝓝[>] 0)) (hs : Tendsto s l (𝓝[>] 0)) :
    Tendsto (fun a => cosRay o y z (r a) (s a)) l (𝓝 (cos₀ o y z)) := by
  have hdy : 0 < dist o y := dist_pos.2 hy.symm
  have hdz : 0 < dist o z := dist_pos.2 hz.symm
  have hr' : ∀ᶠ a in l, r a ∈ Ioo 0 (dist o y) := hr (Ioo_mem_nhdsGT hdy)
  have hs' : ∀ᶠ a in l, s a ∈ Ioo 0 (dist o z) := hs (Ioo_mem_nhdsGT hdz)
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · have hne : (image2 (cosRay o y z) (Ioc 0 (dist o y)) (Ioc 0 (dist o z))).Nonempty :=
      ⟨_, dist o y, ⟨hdy, le_rfl⟩, dist o z, ⟨hdz, le_rfl⟩, rfl⟩
    obtain ⟨_, ⟨r₀, ⟨hr₀, hr₀y⟩, s₀, ⟨hs₀, hs₀z⟩, rfl⟩, hb₀⟩ := exists_lt_of_lt_csSup hne hb
    have hr₀' : ∀ᶠ a in l, r a < r₀ := by
      have h1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioo 0 r₀ := Ioo_mem_nhdsGT hr₀
      exact (hr.eventually h1).mono fun a ha => ha.2
    have hs₀' : ∀ᶠ a in l, s a < s₀ := by
      have h1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioo 0 s₀ := Ioo_mem_nhdsGT hs₀
      exact (hs.eventually h1).mono fun a ha => ha.2
    filter_upwards [hr', hs', hr₀', hs₀'] with a ha1 ha2 ha3 ha4
    calc b < cosRay o y z r₀ s₀ := hb₀
      _ ≤ cosRay o y z r₀ (s a) := cosRay_anti_right o y z hr₀ ha2.1 ha4.le hs₀z
      _ ≤ cosRay o y z (r a) (s a) := cosRay_anti_left o y z ha1.1 ha3.le hr₀y ha2.1
  · filter_upwards [hr', hs'] with a ha1 ha2
    exact (cosRay_le_cos₀ o y z ha1.1 ha1.2.le ha2.1 ha2.2.le).trans_lt hb

/-! ### First variation -/

/-- The comparison cosine of a ray and a point is at most the angle. -/
theorem cosRay_dist_le_cos₀ (o y z : Y) {t : ℝ} (ht : 0 < t) (hty : t ≤ dist o y)
    (hz : z ≠ o) : cosRay o y z t (dist o z) ≤ cos₀ o y z :=
  cosRay_le_cos₀ o y z ht hty (dist_pos.2 hz.symm) le_rfl

/-- **First variation**: the comparison cosine of the ray at distance `t` towards `y` and the
point `z` tends to the angle as `t → 0`. -/
theorem tendsto_cosRay_dist {o y z : Y} (hy : y ≠ o) (hz : z ≠ o) :
    Tendsto (fun t => cosRay o y z t (dist o z)) (𝓝[>] 0) (𝓝 (cos₀ o y z)) := by
  have hdy : 0 < dist o y := dist_pos.2 hy.symm
  set b := dist o z with hb
  have hdz : 0 < b := dist_pos.2 hz.symm
  have hty : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 (min (dist o y) b) :=
    Ioo_mem_nhdsGT (lt_min hdy hdz)
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · -- The lower bound. Choose `a < a₁ < c' < cos₀`.
    set c := cos₀ o y z
    obtain ⟨a₁, haa₁, ha₁c⟩ := exists_between ha
    obtain ⟨c', ha₁c', hc'c⟩ := exists_between ha₁c
    have hc1 : c ≤ 1 := cos₀_le_one o y z
    -- A small `ε` with `ε (1 - a₁²) < 2 (c' - a₁)`, `a₁ ε < 1` and `ε ≤ 1`.
    obtain ⟨ε, hε0, hε1, hεa, hεb⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ a₁ * ε < 1 ∧
        ε * (1 + a₁ ^ 2) < 2 * (c' - a₁) := by
      refine ⟨min 1 ((c' - a₁) / (2 * (1 + |a₁| + a₁ ^ 2))), lt_min one_pos (by
        have := abs_nonneg a₁; positivity), min_le_left _ _, ?_, ?_⟩
      · have hm : min 1 ((c' - a₁) / (2 * (1 + |a₁| + a₁ ^ 2))) ≤
            (c' - a₁) / (2 * (1 + |a₁| + a₁ ^ 2)) := min_le_right _ _
        have hpos : 0 < 2 * (1 + |a₁| + a₁ ^ 2) := by have := abs_nonneg a₁; positivity
        have hca : c' - a₁ ≤ 1 + |a₁| := by linarith [neg_abs_le a₁]
        have hle : (c' - a₁) / (2 * (1 + |a₁| + a₁ ^ 2)) * |a₁| < 1 := by
          rw [div_mul_eq_mul_div, div_lt_one hpos]
          nlinarith [mul_le_mul_of_nonneg_right hca (abs_nonneg a₁), sq_abs a₁, abs_nonneg a₁]
        have hm0 : 0 ≤ min 1 ((c' - a₁) / (2 * (1 + |a₁| + a₁ ^ 2))) :=
          le_min zero_le_one (by positivity)
        calc a₁ * min 1 ((c' - a₁) / (2 * (1 + |a₁| + a₁ ^ 2)))
            ≤ |a₁| * min 1 ((c' - a₁) / (2 * (1 + |a₁| + a₁ ^ 2))) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) hm0
          _ ≤ |a₁| * ((c' - a₁) / (2 * (1 + |a₁| + a₁ ^ 2))) :=
              mul_le_mul_of_nonneg_left hm (abs_nonneg _)
          _ < 1 := by rw [mul_comm]; exact hle
      · have hm : min 1 ((c' - a₁) / (2 * (1 + |a₁| + a₁ ^ 2))) ≤
            (c' - a₁) / (2 * (1 + |a₁| + a₁ ^ 2)) := min_le_right _ _
        have hpos : 0 < 2 * (1 + |a₁| + a₁ ^ 2) := by have := abs_nonneg a₁; positivity
        have h1 : (c' - a₁) / (2 * (1 + |a₁| + a₁ ^ 2)) * (1 + a₁ ^ 2) < 2 * (c' - a₁) := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
          nlinarith [abs_nonneg a₁, sq_nonneg a₁]
        calc min 1 ((c' - a₁) / (2 * (1 + |a₁| + a₁ ^ 2))) * (1 + a₁ ^ 2)
            ≤ (c' - a₁) / (2 * (1 + |a₁| + a₁ ^ 2)) * (1 + a₁ ^ 2) :=
              mul_le_mul_of_nonneg_right hm (by positivity)
          _ < 2 * (c' - a₁) := h1
    -- Along `s = t / ε`, the comparison cosine of `t` and `s` is eventually above `c'`.
    have hst : Tendsto (fun t : ℝ => t / ε) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using ((continuous_id.div_const ε).tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact div_pos ht hε0
    have hcos := (tendsto_cosRay hy hz (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds) self_mem_nhdsWithin) hst)
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), c' < cosRay o y z t (t / ε) :=
      hcos.eventually (lt_mem_nhds hc'c)
    have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t / ε < min (dist o y) b := by
      have h1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioo 0 (min (dist o y) b) :=
        Ioo_mem_nhdsGT (lt_min hdy hdz)
      exact (hst.eventually h1).mono fun t ht => ht.2
    have htb : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < b * (a₁ - a) / 2 := by
      have hpos : 0 < b * (a₁ - a) / 2 := by have := sub_pos.2 haa₁; positivity
      have h1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioo 0 (b * (a₁ - a) / 2) := Ioo_mem_nhdsGT hpos
      exact h1.mono fun t ht => ht.2
    filter_upwards [hty, hev, hsmall, htb] with t ht hct hts htb
    have ht0 : 0 < t := ht.1
    set s := t / ε with hsdef
    have hs0 : 0 < s := div_pos ht0 hε0
    have hts' : t ≤ s := by rw [hsdef, le_div_iff₀ hε0]; nlinarith
    have hsz : s ≤ b := (hts.trans_le (min_le_right _ _)).le
    have hty' : t ≤ dist o y := ht.2.le.trans (min_le_left _ _)
    have hsy : s ≤ dist o y := (hts.trans_le (min_le_left _ _)).le
    -- `D = |ray y t, ray z s| < s (1 - a₁ ε)`.
    set D := dist (ray o y t) (ray o z s)
    have hD2 := dist_ray_ray_sq o y z ht0 hty' hs0 hsz
    have hts_eq : t = ε * s := by rw [hsdef]; field_simp
    have hD : D < s * (1 - a₁ * ε) := by
      have hpos : 0 < s * (1 - a₁ * ε) := mul_pos hs0 (by linarith)
      refine (pow_lt_pow_iff_left₀ dist_nonneg hpos.le two_ne_zero).1 ?_
      rw [hD2, hts_eq]
      have h1 : ε * (1 - a₁ ^ 2 * 1) < 2 * (c' - a₁) := by nlinarith [sq_nonneg a₁]
      have key : ε ^ 2 - 2 * ε * c' < -2 * a₁ * ε + a₁ ^ 2 * ε ^ 2 := by nlinarith
      have hcs : 2 * (ε * s) * s * c' < 2 * (ε * s) * s * cosRay o y z (ε * s) s := by
        rw [← hts_eq]
        have : 0 < 2 * t * s := by positivity
        nlinarith
      nlinarith [sq_nonneg s]
    -- The triangle inequality through `ray z s`.
    have htri : dist (ray o y t) z ≤ D + (b - s) := by
      have h := dist_triangle (ray o y t) (ray o z s) z
      have hzz : dist (ray o z s) z = b - s := by
        have := dist_ray_ray_self o z hs0.le hsz le_rfl
        rwa [ray_dist] at this
      linarith
    have hdt : dist o (ray o y t) = t := dist_ray o y ht0.le hty'
    -- `g = (b - |ray y t, z|) / t > a₁`, and the cosine is within `t / b` of `g`.
    have hg : a₁ * t < b - dist (ray o y t) z := by
      have : a₁ * t = a₁ * ε * s := by rw [hts_eq]; ring
      nlinarith
    have hdist_le : dist (ray o y t) z ≤ b + t := by
      have := dist_triangle (ray o y t) o z
      rw [dist_comm (ray o y t) o, hdt] at this
      linarith
    have hdist_ge : b - t ≤ dist (ray o y t) z := by
      have := dist_triangle o (ray o y t) z
      rw [hdt] at this
      linarith
    rw [cosRay, ray_dist, pairing, hdt, lt_div_iff₀ (mul_pos ht0 hdz)]
    set d := dist (ray o y t) z
    -- `2 ⟨ray y t, z⟩ = t² + (b - d)(b + d) > t² + a₁ t (b + d) ≥ 2 a t b`.
    have hbd : 0 ≤ b + d := by positivity
    have h2 : a₁ * t * (b + d) ≤ (b - d) * (b + d) := mul_le_mul_of_nonneg_right hg.le hbd
    rcases le_total 0 a₁ with ha₁0 | ha₁0
    · nlinarith [mul_nonneg ha₁0 ht0.le]
    · -- for negative `a₁`, use `d ≤ b + t`.
      nlinarith [mul_nonneg (neg_nonneg.2 ha₁0) ht0.le]
  · have hdz' : 0 < b := hdz
    filter_upwards [hty] with t ht
    exact (cosRay_dist_le_cos₀ o y z ht.1 (ht.2.le.trans (min_le_left _ _)) hz).trans_lt ha

end CAT0

end Cslib
