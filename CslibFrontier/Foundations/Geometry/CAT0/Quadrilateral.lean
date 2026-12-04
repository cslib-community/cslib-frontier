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

For four points `a, b, e, c` in cyclic order in a complete CAT(0) space, the *defect*
`Δ = d(a,b)² + d(b,e)² + d(e,c)² + d(c,a)² - d(a,e)² - d(b,c)²` is the sum of the squared sides
minus the sum of the squared diagonals. Four times the squared distance between the midpoints of the
diagonals is at most `Δ`, so `Δ ≥ 0` (`Cslib.CAT0.quadDefect_nonneg`), and the midpoints of two
opposite sides are closer than the average of the other two sides by at least `Δ / 4`
[OpenAI2026HamiltonianPermanent, Equation (6.1)]
(`Cslib.CAT0.dist_mid_mid_sq_le_quadDefect`): taking pointwise midpoints of two parallel slices
lowers squared lengths on average, strictly where `Δ > 0`. Both follow from the inequality of
Bruhat and Tits applied three times.

## Main definitions

* `Cslib.CAT0.quadDefect`.

## Main results

* `Cslib.CAT0.four_mul_dist_mid_mid_sq_le`, `Cslib.CAT0.quadDefect_nonneg`.
* `Cslib.CAT0.dist_mid_mid_sq_le_quadDefect`.
* `Cslib.CAT0.sides_eq_of_quadDefect_eq_zero`, `Cslib.CAT0.dist_sq_of_quadDefect_eq_zero`: a
  quadrilateral of defect zero has the distances of a Euclidean parallelogram.
* `Cslib.CAT0.abs_sides_sq_sub_le`: in a nearly flat quadrilateral with bounded sides, opposite
  sides are nearly equal.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 6.1,
  Equation (6.1)][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.CAT0

variable {X : Type*} [MetricSpace X] [CompleteCAT0Space X]

/-- The *defect* of the quadrilateral with vertices `a, b, e, c` in cyclic order: the sum of the
squared sides minus the sum of the squared diagonals. -/
@[expose] def quadDefect (a b e c : X) : ℝ :=
  dist a b ^ 2 + dist b e ^ 2 + dist e c ^ 2 + dist c a ^ 2 - dist a e ^ 2 - dist b c ^ 2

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
  have h1 := dist_mid_sq_le a c (mid b e)
  have h2 := dist_mid_sq_le b e a
  have h3 := dist_mid_sq_le b e c
  rw [dist_comm (mid b e) a, dist_comm (mid b e) c] at h1
  rw [dist_comm c b] at h3
  unfold quadDefect
  rw [dist_comm (mid a c) (mid b e), dist_comm e c, dist_comm c a]
  linarith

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

private theorem slacks_real {P Q S T U W x y z w : ℝ}
    (h1 : x ^ 2 ≤ (P + Q) / 2 - U / 4) (h2 : y ^ 2 ≤ (T + S) / 2 - U / 4)
    (h3 : z ^ 2 ≤ (P + T) / 2 - W / 4) (h4 : w ^ 2 ≤ (Q + S) / 2 - W / 4)
    (t1 : W ≤ (x + y) ^ 2) (t2 : U ≤ (z + w) ^ 2) :
    (x - y) ^ 2 ≤ 2 * (P + Q + S + T - U - W) ∧ (z - w) ^ 2 ≤ 2 * (P + Q + S + T - U - W) ∧
    |(P + Q) - (T + S) - 2 * (x ^ 2 - y ^ 2)| ≤ 2 * (P + Q + S + T - U - W) ∧
    |(P + T) - (Q + S) - 2 * (z ^ 2 - w ^ 2)| ≤ 2 * (P + Q + S + T - U - W) := by
  have e1 := sq_nonneg (x - y)
  have e2 := sq_nonneg (z - w)
  refine ⟨by nlinarith, by nlinarith, abs_le.2 ⟨by nlinarith, by nlinarith⟩,
    abs_le.2 ⟨by nlinarith, by nlinarith⟩⟩

/-- The four comparison slacks of a quadrilateral: with `m` the midpoint of `a e` and `m'` that of
`b c`, the differences `|bm| - |cm|` and `|am'| - |em'|` are controlled by the defect, and so
are the inequalities of Bruhat and Tits at `m` and `m'`. -/
private theorem slacks (a b e c : X) :
    (dist b (mid a e) - dist c (mid a e)) ^ 2 ≤ 2 * quadDefect a b e c ∧
    (dist a (mid b c) - dist e (mid b c)) ^ 2 ≤ 2 * quadDefect a b e c ∧
    |(dist a b ^ 2 + dist b e ^ 2) - (dist c a ^ 2 + dist e c ^ 2) -
      2 * (dist b (mid a e) ^ 2 - dist c (mid a e) ^ 2)| ≤ 2 * quadDefect a b e c ∧
    |(dist a b ^ 2 + dist c a ^ 2) - (dist b e ^ 2 + dist e c ^ 2) -
      2 * (dist a (mid b c) ^ 2 - dist e (mid b c) ^ 2)| ≤ 2 * quadDefect a b e c := by
  have h1 := dist_mid_sq_le a e b
  have h2 := dist_mid_sq_le a e c
  have h3 := dist_mid_sq_le b c a
  have h4 := dist_mid_sq_le b c e
  have t1 : dist b c ≤ dist b (mid a e) + dist c (mid a e) := by
    linarith [dist_triangle b (mid a e) c, dist_comm (mid a e) c]
  have t2 : dist a e ≤ dist a (mid b c) + dist e (mid b c) := by
    linarith [dist_triangle a (mid b c) e, dist_comm (mid b c) e]
  have t1' : dist b c ^ 2 ≤ (dist b (mid a e) + dist c (mid a e)) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg t1 2
  have t2' : dist a e ^ 2 ≤ (dist a (mid b c) + dist e (mid b c)) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg t2 2
  rw [dist_comm b a] at h1
  rw [dist_comm c e] at h2
  rw [dist_comm a c] at h3
  rw [dist_comm e b] at h4
  unfold quadDefect
  exact slacks_real h1 h2 h3 h4 t1' t2'

private theorem abs_sq_sub_sq_le {x y R δ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxR : x ≤ R)
    (hyR : y ≤ R) (h : (x - y) ^ 2 ≤ 2 * δ) :
    |x ^ 2 - y ^ 2| ≤ 3 * R * √δ := by
  have hs : |x - y| ≤ 3 / 2 * √δ := by
    have h2 : √(2 * δ) ≤ 3 / 2 * √δ := by
      rw [Real.sqrt_mul (by norm_num)]
      have : √(2 : ℝ) ≤ 3 / 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
    exact (Real.abs_le_sqrt h).trans h2
  rw [show x ^ 2 - y ^ 2 = (x - y) * (x + y) by ring, abs_mul,
    abs_of_nonneg (by linarith : 0 ≤ x + y)]
  calc |x - y| * (x + y) ≤ 3 / 2 * √δ * (2 * R) :=
        mul_le_mul hs (by linarith) (by linarith) (by positivity)
    _ = 3 * R * √δ := by ring

/-- **A nearly flat quadrilateral has nearly equal opposite sides**: if its four sides are at most
`R`, then `|ab|²` and `|ec|²`, and `|be|²` and `|ca|²`, differ by at most `2Δ + 6R√Δ`. -/
theorem abs_sides_sq_sub_le {a b e c : X} {R : ℝ} (hab : dist a b ≤ R) (hbe : dist b e ≤ R)
    (hec : dist e c ≤ R) (hca : dist c a ≤ R) :
    |dist a b ^ 2 - dist e c ^ 2| ≤ 2 * quadDefect a b e c + 6 * R * √(quadDefect a b e c) ∧
    |dist b e ^ 2 - dist c a ^ 2| ≤ 2 * quadDefect a b e c + 6 * R * √(quadDefect a b e c) := by
  obtain ⟨s1, s2, s3, s4⟩ := slacks a b e c
  have hΔ := quadDefect_nonneg a b e c
  -- the four distances to the midpoints are at most `R`
  have hR : ∀ {z u v : X}, dist z u ≤ R → dist z v ≤ R → dist z (mid u v) ≤ R := by
    intro z u v hu hv
    have h := dist_mid_sq_le u v z
    have hR0 : 0 ≤ R := dist_nonneg.trans hu
    have hu2 := pow_le_pow_left₀ dist_nonneg hu 2
    have hv2 := pow_le_pow_left₀ dist_nonneg hv 2
    exact (pow_le_pow_iff_left₀ dist_nonneg hR0 two_ne_zero).1
      (by nlinarith [sq_nonneg (dist u v)])
  have hx := hR (z := b) (by rwa [dist_comm]) hbe
  have hy := hR (z := c) hca (by rwa [dist_comm])
  have hz := hR (z := a) hab (by rwa [dist_comm])
  have hw := hR (z := e) (by rwa [dist_comm]) hec
  have k1 := abs_sq_sub_sq_le dist_nonneg dist_nonneg hx hy s1
  have k2 := abs_sq_sub_sq_le dist_nonneg dist_nonneg hz hw s2
  constructor
  · rw [abs_le] at s3 s4 k1 k2 ⊢
    constructor <;> nlinarith
  · rw [abs_le] at s3 s4 k1 k2 ⊢
    constructor <;> nlinarith

end Cslib.CAT0
