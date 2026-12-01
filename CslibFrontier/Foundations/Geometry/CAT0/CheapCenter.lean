/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.Toolkit
import CslibFrontier.Foundations.Geometry.CAT0.Convexity
import Mathlib.Algebra.Order.Chebyshev

/-!
# A center for cheap sets of isometries

The geometric core of the step "from the placement to a supplier for each list" in the proof of
the pointwise certificate [Anonymous, Theorem 17][Anonymous2026MonotoneCNF]. In a complete CAT(0)
space `Y`, fix a closed ball `B` about `p₀` of radius `ρ` and isometries `T r i` for `r ∈ κ` and
`i ∈ ι`. The *cheap set* `K_i` of `i` (`Cslib.CAT0.cheapSet`) is the set of points of `B` that
every `T r i` displaces by at most `s`; it is closed and convex. Suppose the isometries spread every
point of `B`: the mean of `|w T_{r,i}(w)|²` over `r` and `i` is at least `κ₀²`.

Then there is a point `o ∈ B` with nearest points `v_i ∈ K_i` such that
(`Cslib.CAT0.exists_cheapCenter`):

* `o` is the barycenter of the `v_i`;
* `|o v_i|² + |v_i q|² ≤ |o q|²` for every `q ∈ K_i`;
* `κ₀ - s ≤ 2 σ`, where `σ² = mean_i |o v_i|²`.

The point `o` minimizes `w ↦ ∑ᵢ d(w, K_i)²` on `B` (`Cslib.CAT0.exists_isMinOn_of_midConvex`). The
barycenter `b` of the `v_i` lies in `B`, and `∑ d(b, K_i)² ≤ ∑ |b v_i|² ≤ ∑ |o v_i|² - n |ob|²`,
so `o = b`. Finally `|o T(o)| ≤ 2 |o v_i| + s` for `T = T_{r,i}`, and the mean over `r, i` with
Cauchy–Schwarz gives the bound on `σ`.

In the manuscript `Y` is the product `X^G` over the digit arrays, the `T_{r,i}` shift one digit by
the site `i`, the cheap sets contain the points `p_f` of the list labels `f` whose list contains
`i`, and the spread comes from the coordinate exchange inequality; there `K_i` is the closed convex
hull of those `p_f`, a subset of the cheap set used here.

## Main definitions

* `Cslib.CAT0.cheapSet`: the points of the ball displaced at most `s` by the isometries of `i`.

## Main results

* `Cslib.CAT0.exists_cheapCenter`: the center.

## References

* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Section 8][Anonymous2026MonotoneCNF]
-/

public section

open Metric Finset

namespace Cslib.CAT0

variable {Y : Type*} [MetricSpace Y] {ι κ : Type*}

/-- The *cheap set* of `i`: the points of the closed ball about `p₀` of radius `ρ` that every
isometry `T r i` displaces by at most `s`. -/
@[expose] def cheapSet (p₀ : Y) (ρ s : ℝ) (T : κ → ι → Y → Y) (i : ι) : Set Y :=
  closedBall p₀ ρ ∩ ⋂ r, {w | dist w (T r i w) ≤ s}

theorem mem_cheapSet {p₀ : Y} {ρ s : ℝ} {T : κ → ι → Y → Y} {i : ι} {w : Y} :
    w ∈ cheapSet p₀ ρ s T i ↔ dist w p₀ ≤ ρ ∧ ∀ r, dist w (T r i w) ≤ s := by
  simp [cheapSet]

theorem isClosed_cheapSet (p₀ : Y) (ρ s : ℝ) {T : κ → ι → Y → Y} {i : ι}
    (hT : ∀ r, Continuous (T r i)) : IsClosed (cheapSet p₀ ρ s T i) :=
  isClosed_closedBall.inter <| isClosed_iInter fun r =>
    isClosed_le (continuous_id.dist (hT r)) continuous_const

theorem midConvex_cheapSet [CompleteCAT0Space Y] (p₀ : Y) (ρ s : ℝ) {T : κ → ι → Y → Y} {i : ι}
    (hT : ∀ r, Isometry (T r i)) : MidConvex (cheapSet p₀ ρ s T i) :=
  (midConvex_closedBall p₀ ρ).inter (MidConvex.iInter fun r => midConvex_setOf_dist_apply_le
    (hT r) s)

/-- **A center for the cheap sets.** If the isometries spread every point of the ball by a mean
square at least `κ₀²` and every cheap set is nonempty, some point `o` of the ball is the barycenter
of its nearest points `v_i` on the cheap sets, with the projection inequality, and
`κ₀ - s ≤ 2 √(mean_i |o v_i|²)`. -/
theorem exists_cheapCenter [CompleteCAT0Space Y] [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (p₀ : Y) (ρ s κ₀ : ℝ) (T : κ → ι → Y → Y) (hT : ∀ r i, Isometry (T r i))
    (hne : ∀ i, (cheapSet p₀ ρ s T i).Nonempty)
    (hspread : ∀ w ∈ closedBall p₀ ρ,
      κ₀ ^ 2 * (Fintype.card κ * Fintype.card ι) ≤ ∑ r, ∑ i, dist w (T r i w) ^ 2) :
    ∃ o ∈ closedBall p₀ ρ, ∃ v : ι → Y, (∀ i, v i ∈ cheapSet p₀ ρ s T i) ∧
      IsBarycenter (fun _ => 1) v o ∧
      (∀ i, ∀ q ∈ cheapSet p₀ ρ s T i, dist o (v i) ^ 2 + dist (v i) q ^ 2 ≤ dist o q ^ 2) ∧
      κ₀ - s ≤ 2 * √((∑ i, dist o (v i) ^ 2) / Fintype.card ι) := by
  set K := cheapSet p₀ ρ s T
  have hKc (i : ι) : IsClosed (K i) := isClosed_cheapSet p₀ ρ s fun r => (hT r i).continuous
  have hKconv (i : ι) : MidConvex (K i) := midConvex_cheapSet p₀ ρ s fun r => hT r i
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  set R : ℝ := (Fintype.card κ : ℝ) with hR
  have hR0 : 0 < R := by rw [hR]; exact_mod_cast Fintype.card_pos
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨r₀⟩ := ‹Nonempty κ›
  have hs : 0 ≤ s := dist_nonneg.trans ((mem_cheapSet.1 (hne i₀).some_mem).2 r₀)
  have hBne : (closedBall p₀ ρ).Nonempty := ⟨_, ((hne i₀).some_mem).1⟩
  have : Nonempty Y := ⟨p₀⟩
  -- `o` minimizes the sum of the squared distances to the cheap sets on the ball.
  set E : Y → ℝ := fun w => ∑ i, infDist w (K i) ^ 2 with hE
  obtain ⟨o, hoB, ho⟩ := exists_isMinOn_of_midConvex isClosed_closedBall hBne
    (midConvex_closedBall p₀ ρ) isBounded_closedBall (f := E)
    (continuous_finsetSum _ fun i _ => (continuous_infDist_pt _).pow 2)
    (fun x _ v _ => by
      have := Finset.sum_le_sum fun i (_ : i ∈ univ) =>
        infDist_mid_sq_le (hKconv i) (hne i) x v
      simp only [hE, ← Finset.sum_div, Finset.sum_add_distrib] at this ⊢
      exact this)
  -- Its nearest points on the cheap sets.
  choose v hvK hvnear hvproj using fun i => exists_proj (K i) (hKc i) (hne i) (hKconv i) o
  have hvinf (i : ι) : infDist o (K i) = dist o (v i) :=
    le_antisymm (infDist_le_dist_of_mem (hvK i)) ((le_infDist (hne i)).2 (hvnear i))
  -- The barycenter of the nearest points is `o`.
  obtain ⟨b, hb⟩ := exists_isBarycenter (fun _ : ι => (1 : ℝ)) (fun _ => zero_le_one) v
  have hb' (y : Y) : ∑ i, dist b (v i) ^ 2 + n * dist y b ^ 2 ≤ ∑ i, dist y (v i) ^ 2 := by
    have := hb y
    simp only [one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at this
    exact this
  have hbB : b ∈ closedBall p₀ ρ := by
    have h1 := hb' p₀
    have h2 : ∑ i, dist p₀ (v i) ^ 2 ≤ n * ρ ^ 2 := by
      have := Finset.sum_le_sum fun i (_ : i ∈ univ) =>
        pow_le_pow_left₀ dist_nonneg
          (show dist p₀ (v i) ≤ ρ by rw [dist_comm]; exact (mem_cheapSet.1 (hvK i)).1) 2
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
      exact this
    have h3 : 0 ≤ ∑ i, dist b (v i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hρ : 0 ≤ ρ := dist_nonneg.trans (mem_cheapSet.1 (hvK i₀)).1
    have h4 : dist p₀ b ^ 2 ≤ ρ ^ 2 := le_of_mul_le_mul_left (by linarith) hn0
    rw [mem_closedBall, dist_comm]
    exact (pow_le_pow_iff_left₀ dist_nonneg hρ two_ne_zero).1 h4
  have hob : o = b := by
    have h1 : E o ≤ E b := ho hbB
    have h2 : E b ≤ ∑ i, dist b (v i) ^ 2 := Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ infDist_nonneg (infDist_le_dist_of_mem (hvK i)) 2
    have h3 := hb' o
    have h4 : E o = ∑ i, dist o (v i) ^ 2 := by simp only [hE, hvinf]
    have h5 : n * dist o b ^ 2 ≤ 0 := by linarith
    exact dist_eq_zero.1 ((sq_nonpos_iff _).1 (nonpos_of_mul_nonpos_right h5 hn0))
  refine ⟨o, hoB, v, hvK, hob ▸ hb, hvproj, ?_⟩
  -- The bound on `σ`.
  set A := ∑ i, dist o (v i) ^ 2 with hA
  set σ := √(A / n) with hσ
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have hσsq : σ ^ 2 = A / n := Real.sq_sqrt (div_nonneg hA0 hn0.le)
  have hdisp (r : κ) (i : ι) : dist o (T r i o) ≤ 2 * dist o (v i) + s := by
    have h1 := dist_triangle4 o (v i) (T r i (v i)) (T r i o)
    rw [(hT r i).dist_eq, dist_comm (v i) o] at h1
    linarith [(mem_cheapSet.1 (hvK i)).2 r]
  have hsum : κ₀ ^ 2 * (R * n) ≤ R * ∑ i, (2 * dist o (v i) + s) ^ 2 := by
    refine (hspread o hoB).trans ?_
    have := Finset.sum_le_sum fun r (_ : r ∈ univ) => Finset.sum_le_sum fun i (_ : i ∈ univ) =>
      pow_le_pow_left₀ dist_nonneg (hdisp r i) 2
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    exact this
  have hexp : ∑ i, (2 * dist o (v i) + s) ^ 2 = 4 * A + 4 * s * ∑ i, dist o (v i) + n * s ^ 2 := by
    have e (i : ι) : (2 * dist o (v i) + s) ^ 2 =
        4 * dist o (v i) ^ 2 + 4 * s * dist o (v i) + s ^ 2 := by ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hA, hn]
  have hcs : (∑ i, dist o (v i)) ^ 2 ≤ n * A := by
    simpa [hn, hA] using sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => dist o (v i))
  have hlin : ∑ i, dist o (v i) ≤ n * σ := by
    have h0 : 0 ≤ ∑ i, dist o (v i) := Finset.sum_nonneg fun i _ => dist_nonneg
    have : (∑ i, dist o (v i)) ^ 2 ≤ (n * σ) ^ 2 := by
      have : (n * σ) ^ 2 = n * A := by rw [mul_pow, hσsq]; field_simp
      rw [this]
      exact hcs
    exact (pow_le_pow_iff_left₀ h0 (by positivity) two_ne_zero).1 this
  have hκ : κ₀ ^ 2 ≤ (2 * σ + s) ^ 2 := by
    have h1 : κ₀ ^ 2 * n ≤ 4 * A + 4 * s * (n * σ) + n * s ^ 2 := by
      have := le_of_mul_le_mul_left (by nlinarith [hsum, hexp] : R * (κ₀ ^ 2 * n) ≤
        R * (4 * A + 4 * s * ∑ i, dist o (v i) + n * s ^ 2)) hR0
      nlinarith [mul_le_mul_of_nonneg_left hlin (by positivity : (0 : ℝ) ≤ 4 * s)]
    have h2 : A = n * σ ^ 2 := by rw [hσsq]; field_simp
    have h3 : κ₀ ^ 2 * n ≤ (2 * σ + s) ^ 2 * n := by rw [h2] at h1; nlinarith
    exact le_of_mul_le_mul_right h3 hn0
  rcases le_or_gt κ₀ 0 with h | h
  · linarith
  · have := (pow_le_pow_iff_left₀ h.le (by positivity) two_ne_zero).1 hκ
    linarith

end Cslib.CAT0
