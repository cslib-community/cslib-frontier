/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Geometry.CAT0.Toolkit
public import CslibFrontier.Foundations.Geometry.CAT0.Cone

/-!
# Geodesics from a point of a complete CAT(0) space

For points `o, y` of a complete CAT(0) space, `Cslib.CAT0.geod o y t` is the point at fraction
`t ∈ [0, 1]` of the geodesic from `o` to `y`, and `Cslib.CAT0.ray o y r` the point at distance
`r` from `o` towards `y` (stopping at `y`). Everything follows from the CN inequality of the point
at fraction `t`:

* **convexity at a common point** (`Cslib.CAT0.dist_geod_geod_le`):
  `|geod o y t, geod o y' t| ≤ t |y y'|`, so contracting towards `o` by `t` is `t`-Lipschitz;
* points of one geodesic are at the distance of their fractions
  (`Cslib.CAT0.dist_geod_geod_self`), and a point of the geodesic to a point of a geodesic is a
  point of that geodesic (`Cslib.CAT0.geod_geod`);
* **monotone comparison angles** (`Cslib.CAT0.mul_pairing_ray_le`): for `0 < λ ≤ 1`, the pairing
  at `o` of `ray o y (λ r)` with a point `z` is at least `λ` times that of `ray o y r`, so the
  comparison cosine `⟨ray o y r, ray o y' r'⟩ / (r r')` does not decrease as `r, r'` decrease;

These are the facts about CAT(0) spaces that the tangent cones of
[OpenAI2026HamiltonianPermanent, Section 7.4] use.

## Main definitions

* `Cslib.CAT0.geod`: the point at a fraction of a geodesic.
* `Cslib.CAT0.ray`: the point at a distance along a geodesic.

## References

* [M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, II.2.2 and
  II.3.1][BridsonHaefliger1999]
* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 7.4][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib

namespace CAT0

variable {Y : Type*} [MetricSpace Y] [CompleteCAT0Space Y]

/-! ### Points at a fraction -/

/-- The point at fraction `t` of the geodesic from `o` to `y`, for `t` clamped to `[0, 1]`. -/
@[expose] noncomputable def geod (o y : Y) (t : ℝ) : Y :=
  Classical.choose (exists_isPointAt o y (t := max 0 (min t 1)) (le_max_left _ _)
    (max_le zero_le_one (min_le_right _ _)))

theorem isPointAt_geod (o y : Y) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    IsPointAt o y t (geod o y t) := by
  have key : ∀ (T : ℝ) (h0' : 0 ≤ T) (h1' : T ≤ 1), T = t →
      IsPointAt o y t (Classical.choose (exists_isPointAt o y h0' h1')) := by
    intro T h0' h1' hT
    subst hT
    exact Classical.choose_spec (exists_isPointAt o y h0' h1')
  exact key _ (le_max_left _ _) (max_le zero_le_one (min_le_right _ _))
    (by rw [min_eq_left h1, max_eq_right h0])

theorem dist_geod_left (o y : Y) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    dist o (geod o y t) = t * dist o y :=
  (isPointAt_geod o y h0 h1).dist_left h0 h1

theorem dist_geod_right (o y : Y) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    dist (geod o y t) y = (1 - t) * dist o y :=
  (isPointAt_geod o y h0 h1).dist_right h0 h1

/-- A point with the distances of the point at fraction `t` is that point. -/
theorem eq_geod_of_dist {o y p : Y} {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hl : dist o p = t * dist o y) (hr : dist p y = (1 - t) * dist o y) : p = geod o y t :=
  (isPointAt_geod o y h0 h1).eq_of_dist hl hr

theorem geod_zero (o y : Y) : geod o y 0 = o := by
  have h := dist_geod_left o y le_rfl zero_le_one
  rw [zero_mul] at h
  exact (dist_eq_zero.1 h).symm

theorem geod_one (o y : Y) : geod o y 1 = y := by
  have h := dist_geod_right o y zero_le_one le_rfl
  rw [sub_self, zero_mul] at h
  exact dist_eq_zero.1 h

theorem geod_self (o : Y) (t : ℝ) : geod o o t = o := by
  have h0 : 0 ≤ max 0 (min t 1) := le_max_left _ _
  have h1 : max 0 (min t 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
  have h : IsPointAt o o (max 0 (min t 1)) (geod o o t) :=
    Classical.choose_spec (exists_isPointAt o o h0 h1)
  exact dist_eq_zero.mp (by simpa using h.dist_right h0 h1)

/-- **Convexity of the distance at a common point**: the points at fraction `t` of the geodesics
from `o` to `y` and to `y'` are at distance at most `t |y y'|`. -/
theorem dist_geod_geod_le (o y y' : Y) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    dist (geod o y t) (geod o y' t) ≤ t * dist y y' := by
  have hp := isPointAt_geod o y h0 h1 (geod o y' t)
  have hp' := isPointAt_geod o y' h0 h1 y
  have hl := dist_geod_left o y' h0 h1
  rw [dist_comm (geod o y' t) o, hl, dist_comm (geod o y' t) (geod o y t)] at hp
  rw [dist_comm y (geod o y' t), dist_comm y o] at hp'
  have hsq : dist (geod o y t) (geod o y' t) ^ 2 ≤ (t * dist y y') ^ 2 := by
    have : dist (geod o y' t) y ^ 2 ≤ (1 - t) * dist o y ^ 2 + t * dist y y' ^ 2 -
        t * (1 - t) * dist o y' ^ 2 := hp'
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]
  exact (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg h0 dist_nonneg) two_ne_zero).1 hsq

/-- Two points of one geodesic are at the distance of their fractions. -/
theorem dist_geod_geod_self (o y : Y) {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t)
    (hst : t ≤ s) : dist (geod o y t) (geod o y s) = (s - t) * dist o y := by
  have ht1 : t ≤ 1 := hst.trans hs1
  have hp := isPointAt_geod o y hs0 hs1 (geod o y t)
  rw [dist_comm (geod o y t) o, dist_geod_left o y ht0 ht1, dist_comm (geod o y t) y,
    dist_comm y (geod o y t), dist_geod_right o y ht0 ht1] at hp
  have hle : dist (geod o y t) (geod o y s) ≤ (s - t) * dist o y := by
    refine (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg (sub_nonneg.2 hst) dist_nonneg)
      two_ne_zero).1 ?_
    nlinarith
  have htri := dist_triangle o (geod o y t) (geod o y s)
  rw [dist_geod_left o y ht0 ht1, dist_geod_left o y hs0 hs1] at htri
  linarith

/-- **A point of a point of a geodesic**: the point at fraction `l` of the geodesic from `o` to the
point at fraction `s` is the point at fraction `l s`. -/
theorem geod_geod (o y : Y) {s l : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    geod o (geod o y s) l = geod o y (l * s) := by
  have hls0 : 0 ≤ l * s := mul_nonneg hl0 hs0
  have hls : l * s ≤ s := mul_le_of_le_one_left hs0 hl1
  symm
  refine eq_geod_of_dist hl0 hl1 ?_ ?_
  · rw [dist_geod_left o y hls0 (hls.trans hs1), dist_geod_left o y hs0 hs1]; ring
  · rw [dist_geod_geod_self o y hs0 hs1 hls0 hls, dist_geod_left o y hs0 hs1]; ring

/-! ### Points at a distance -/

/-- The point at distance `r ≥ 0` from `o` towards `y`, or `y` itself if `r ≥ |o y|`. -/
@[expose] noncomputable def ray (o y : Y) (r : ℝ) : Y :=
  geod o y (min 1 (r / dist o y))

theorem ray_self (o : Y) (r : ℝ) : ray o o r = o := by
  exact geod_self _ _

theorem ray_zero (o y : Y) : ray o y 0 = o := by
  rw [ray, zero_div, min_eq_right zero_le_one, geod_zero]

theorem ray_dist (o z : Y) : ray o z (dist o z) = z := by
  rcases (dist_nonneg (x := o) (y := z)).lt_or_eq with hpos | h0
  · rw [ray, div_self hpos.ne', min_self, geod_one]
  · rw [ray, ← h0, div_zero, min_eq_right zero_le_one, geod_zero]
    exact (dist_eq_zero.1 h0.symm)

theorem dist_ray (o y : Y) {r : ℝ} (hr : 0 ≤ r) (hry : r ≤ dist o y) :
    dist o (ray o y r) = r := by
  rcases hry.lt_or_eq with hlt | heq
  · have hpos : 0 < dist o y := hr.trans_lt hlt
    have hfr : r / dist o y ≤ 1 := (div_le_one hpos).2 hlt.le
    rw [ray, min_eq_right hfr, dist_geod_left o y (div_nonneg hr hpos.le) hfr,
      div_mul_cancel₀ _ hpos.ne']
  · rcases (dist_nonneg (x := o) (y := y)).lt_or_eq with hpos | h0
    · rw [ray, heq, div_self hpos.ne', min_self, geod_one]
    · rw [← h0] at heq
      rw [ray, ← h0, div_zero, min_eq_right zero_le_one, geod_zero, dist_self, heq]

theorem dist_ray_le (o y : Y) {r : ℝ} (hr : 0 ≤ r) : dist o (ray o y r) ≤ r := by
  rcases le_total r (dist o y) with h | h
  · exact (dist_ray o y hr h).le
  · rcases (dist_nonneg (x := o) (y := y)).lt_or_eq with hpos | h0
    · have hfr : 1 ≤ r / dist o y := (one_le_div hpos).2 h
      rw [ray, min_eq_left hfr, geod_one]
      exact h
    · rw [ray, ← h0, div_zero, min_eq_right zero_le_one, geod_zero, dist_self]
      exact hr

/-- Along a geodesic, a point at distance `r` towards `y` is the point at fraction `r / |o y|`. -/
theorem ray_eq_geod (o y : Y) {r : ℝ} (hry : r ≤ dist o y) :
    ray o y r = geod o y (r / dist o y) := by
  rcases (dist_nonneg (x := o) (y := y)).lt_or_eq with hpos | h0
  · rw [ray, min_eq_right ((div_le_one hpos).2 hry)]
  · rw [ray, ← h0, div_zero, min_eq_right zero_le_one]

/-- The ray towards `y` at distance `|o y| / (k + 1)` is the point at fraction `1 / (k + 1)`. -/
theorem ray_div (o y : Y) {c : ℝ} (hc : 1 ≤ c) :
    ray o y (dist o y / c) = geod o y (1 / c) := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  rcases (dist_nonneg (x := o) (y := y)).lt_or_eq with hpos | h0
  · rw [ray_eq_geod o y (div_le_self hpos.le hc)]
    congr 1
    field_simp
  · have h1 : 1 / c ≤ 1 := (div_le_one hc0).2 hc
    have hgeod : geod o y (1 / c) = o := by
      have h := dist_geod_left o y (div_nonneg zero_le_one hc0.le) h1
      rw [← h0, mul_zero] at h
      exact (dist_eq_zero.1 h).symm
    rw [hgeod, ray, ← h0, zero_div, div_zero, min_eq_right zero_le_one, geod_zero]

/-- Rays towards `y` at two distances below `|o y|` are at the difference of the distances. -/
theorem dist_ray_ray_self (o y : Y) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ dist o y) :
    dist (ray o y r) (ray o y s) = s - r := by
  rcases (dist_nonneg (x := o) (y := y)).lt_or_eq with hpos | h0
  · rw [ray_eq_geod o y (hrs.trans hs), ray_eq_geod o y hs,
      dist_geod_geod_self o y (div_nonneg (hr.trans hrs) hpos.le) ((div_le_one hpos).2 hs)
        (div_nonneg hr hpos.le) (div_le_div_of_nonneg_right hrs hpos.le)]
    field_simp
  · have hs0 : s = 0 := le_antisymm (h0 ▸ hs) (hr.trans hrs)
    have hr0 : r = 0 := le_antisymm (hrs.trans hs0.le) hr
    subst hs0 hr0
    simp

/-- The ray at a fraction of a ray: the point at fraction `l` of the geodesic from `o` to the ray
at distance `r` is the ray at distance `l r`. -/
theorem geod_ray (o y : Y) {r l : ℝ} (hr : 0 ≤ r) (hry : r ≤ dist o y) (hl0 : 0 ≤ l)
    (hl1 : l ≤ 1) : geod o (ray o y r) l = ray o y (l * r) := by
  rcases (dist_nonneg (x := o) (y := y)).lt_or_eq with hpos | h0
  · rw [ray_eq_geod o y hry, geod_geod o y (div_nonneg hr hpos.le) ((div_le_one hpos).2 hry)
      hl0 hl1, ray_eq_geod o y ((mul_le_of_le_one_left hr hl1).trans hry),
      mul_div_assoc]
  · have hr0 : r = 0 := le_antisymm (h0 ▸ hry) hr
    subst hr0
    rw [mul_zero, ray_zero, geod_self]

/-! ### Monotone comparison angles -/

/-- **Monotone comparison angles**: for `0 ≤ λ ≤ 1` and `0 ≤ r ≤ |o y|`, the pairing at `o` of the
ray at distance `λ r` with any point `z` is at least `λ` times that of the ray at distance `r`. -/
theorem mul_pairing_ray_le (o y z : Y) {r l : ℝ} (hr : 0 ≤ r) (hry : r ≤ dist o y) (hl0 : 0 ≤ l)
    (hl1 : l ≤ 1) : l * pairing o (ray o y r) z ≤ pairing o (ray o y (l * r)) z := by
  have hp := isPointAt_geod o (ray o y r) hl0 hl1 z
  rw [geod_ray o y hr hry hl0 hl1] at hp
  have hd := dist_ray o y hr hry
  have hdl := dist_ray o y (mul_nonneg hl0 hr) ((mul_le_of_le_one_left hr hl1).trans hry)
  rw [hd] at hp
  simp only [pairing]
  rw [hd, hdl, dist_comm (ray o y (l * r)) z, dist_comm (ray o y r) z] at *
  rw [dist_comm z o] at hp
  linarith [hp]

end CAT0

end Cslib
