/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Geometry.CAT0.Basic
public import CslibFrontier.Foundations.Geometry.CAT0.Toolkit

/-!
# Midpoints of the sides of a quadrilateral

For four points `a, b, e, c` in cyclic order in a pseudometric space, the *defect*
`Δ = d(a,b)² + d(b,e)² + d(e,c)² + d(c,a)² - d(a,e)² - d(b,c)²` is the sum of the squared sides
minus the sum of the squared diagonals. In a complete CAT(0) space, four times the squared distance
between the midpoints of the diagonals is at most `Δ`, so `Δ ≥ 0` (`Cslib.CAT0.quadDefect_nonneg`).
The squared distance between the midpoints of two opposite sides is at most the mean of the squared
side lengths of the other two sides minus `Δ / 4`
[OpenAI2026HamiltonianPermanent, Equation (6.1)]
(`Cslib.CAT0.dist_mid_mid_sq_le_quadDefect`): taking pointwise midpoints of two parallel slices
lowers squared lengths on average, strictly where `Δ > 0`. Both estimates follow from three
applications of the inequality of Bruhat and Tits.

## Main definitions

* `Cslib.CAT0.quadDefect`.

## Main results

* `Cslib.CAT0.four_mul_dist_mid_mid_sq_le`, `Cslib.CAT0.quadDefect_nonneg`.
* `Cslib.CAT0.dist_mid_mid_sq_le_quadDefect`.
* `Cslib.CAT0.sides_eq_of_quadDefect_eq_zero`: opposite sides have equal lengths at zero defect.
* `Cslib.CAT0.dist_sq_of_quadDefect_eq_zero`: the distance formula for points on opposite sides of
  a zero-defect quadrilateral agrees with that of a Euclidean parallelogram.
* `Cslib.CAT0.abs_sides_sq_sub_le`: in a nearly flat quadrilateral with bounded sides, opposite
  sides are nearly equal.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 6.1,
  Equation (6.1)][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.CAT0

variable {X : Type*}

/-- The *defect* of the quadrilateral with vertices `a, b, e, c` in cyclic order: the sum of the
squared sides minus the sum of the squared diagonals. -/
@[expose] def quadDefect [PseudoMetricSpace X] (a b e c : X) : ℝ :=
  dist a b ^ 2 + dist b e ^ 2 + dist e c ^ 2 + dist c a ^ 2 - dist a e ^ 2 - dist b c ^ 2

variable [MetricSpace X] [CompleteCAT0Space X]

/-- **The midpoints of the diagonals**: four times their squared distance is at most the defect. -/
theorem four_mul_dist_mid_mid_sq_le (a b e c : X) :
    4 * dist (mid a e) (mid b c) ^ 2 ≤ quadDefect a b e c := by
  have h1 := dist_mid_sq_le b c (mid a e)
  have h2 := dist_mid_sq_le a e b
  have h3 := dist_mid_sq_le a e c
  rw [dist_comm (mid a e) b, dist_comm (mid a e) c] at h1
  rw [dist_comm b a] at h2
  unfold quadDefect
  rw [dist_comm e c]
  linarith

/-- **The defect of a quadrilateral is nonnegative.** -/
theorem quadDefect_nonneg (a b e c : X) : 0 ≤ quadDefect a b e c :=
  le_trans (by positivity) (four_mul_dist_mid_mid_sq_le a b e c)

/-- **Midpoints of opposite sides** [OpenAI2026HamiltonianPermanent, Equation (6.1)]: the midpoints
of the sides `a c` and `b e` are at squared distance at most the mean of the squared sides `a b` and
`c e`, minus a quarter of the defect. -/
theorem dist_mid_mid_sq_le_quadDefect (a b e c : X) :
    dist (mid a c) (mid b e) ^ 2 ≤
      (dist a b ^ 2 + dist c e ^ 2) / 2 - quadDefect a b e c / 4 := by
  have h := four_mul_dist_mid_mid_sq_le a b c e
  unfold quadDefect at h ⊢
  rw [dist_comm c e, dist_comm e a] at h
  rw [dist_comm c e, dist_comm c a]
  linarith only [h]

/-! ### Flat quadrilaterals -/

/-- **A flat quadrilateral has equal opposite sides**: if the defect vanishes, `|ab| = |ec|` and
`|be| = |ca|`. -/
theorem sides_eq_of_quadDefect_eq_zero {a b e c : X} (h0 : quadDefect a b e c = 0) :
    dist a b = dist e c ∧ dist b e = dist a c := by
  have he : dist a e ^ 2 + dist b c ^ 2 =
      dist a b ^ 2 + dist b e ^ 2 + dist e c ^ 2 + dist a c ^ 2 := by
    unfold quadDefect at h0
    rw [dist_comm c a] at h0
    linarith
  exact sides_eq_of_dist_sq_add_dist_sq_eq he

/-- **Points on opposite sides of a flat quadrilateral** [OpenAI2026HamiltonianPermanent,
Section 6.1]: if the defect of `a, b, e, c` vanishes, the point `p` at fraction `s` on `[a, b]` and
the point `q` at fraction `t` on `[c, e]` are at the distance of the Euclidean parallelogram,
`|pq|² = |ac|² + (t − s)²|ab|² + (t − s)(|ae|² − |bc|²)/2`. -/
theorem dist_sq_of_quadDefect_eq_zero {a b e c p q : X} (h0 : quadDefect a b e c = 0) {s t : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hp : IsPointAt a b s p)
    (hq : IsPointAt c e t q) :
    dist p q ^ 2 = dist a c ^ 2 + (t - s) ^ 2 * dist a b ^ 2 +
      (t - s) * (dist a e ^ 2 - dist b c ^ 2) / 2 := by
  obtain ⟨h1, h2⟩ := sides_eq_of_quadDefect_eq_zero h0
  have hd : 2 * dist a b ^ 2 + 2 * dist a c ^ 2 ≤ dist a e ^ 2 + dist b c ^ 2 := by
    unfold quadDefect at h0
    rw [dist_comm c a, h1, h2] at h0
    rw [h1]
    linarith
  exact dist_sq_of_parallelogram_of_isPointAt rfl (by rw [h1, dist_comm]) h2 rfl hd hs0 hs1 ht0 ht1
    hp hq

/-! ### Nearly flat quadrilaterals -/

private theorem abs_sq_sub_sq_le {x y R δ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxR : x ≤ R)
    (hyR : y ≤ R) (h : (x - y) ^ 2 ≤ δ) : |x ^ 2 - y ^ 2| ≤ 2 * R * √δ := by
  have hR : 0 ≤ R := hx.trans hxR
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg hx hy)]
  exact mul_le_mul (by linarith) (Real.abs_le_sqrt h) (abs_nonneg _) (by positivity)

/-- **A nearly flat quadrilateral has nearly equal opposite sides**: if its four sides are at most
`R`, then `|ab|²` and `|ec|²`, and `|be|²` and `|ca|²`, differ by at most `2Δ + 6R√Δ`. -/
theorem abs_sides_sq_sub_le {a b e c : X} {R : ℝ} (hab : dist a b ≤ R) (hbe : dist b e ≤ R)
    (hec : dist e c ≤ R) (hca : dist c a ≤ R) :
    |dist a b ^ 2 - dist e c ^ 2| ≤ 2 * quadDefect a b e c + 6 * R * √(quadDefect a b e c) ∧
    |dist b e ^ 2 - dist c a ^ 2| ≤ 2 * quadDefect a b e c + 6 * R * √(quadDefect a b e c) := by
  have hΔ := quadDefect_nonneg a b e c
  have hR : 0 ≤ R := dist_nonneg.trans hab
  have hbound : 2 * R * √(quadDefect a b e c) ≤
      2 * quadDefect a b e c + 6 * R * √(quadDefect a b e c) := by
    linarith only [hΔ, mul_nonneg hR (Real.sqrt_nonneg (quadDefect a b e c))]
  have h₁ := dist_sq_add_dist_sq_le a e b c
  have h₂ := dist_sq_add_dist_sq_le a e c b
  rw [dist_comm a c, dist_comm c e] at h₁
  rw [dist_comm c b, dist_comm c e, dist_comm a c] at h₂
  refine ⟨(abs_sq_sub_sq_le dist_nonneg dist_nonneg hab hec ?_).trans hbound,
    (abs_sq_sub_sq_le dist_nonneg dist_nonneg hbe hca ?_).trans hbound⟩
  · unfold quadDefect
    linarith only [h₁]
  · unfold quadDefect
    linarith only [h₂]

end Cslib.CAT0
