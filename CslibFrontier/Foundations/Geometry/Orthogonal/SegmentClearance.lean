/-
Copyright (c) 2026 lean-trominoes contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean-trominoes contributors, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Orthogonal.Trim
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Clearance from a grid vertex to a segment of arbitrary slope

A grid vertex off the supporting line differs from it by a nonzero integer determinant.
A collinear vertex outside the segment differs by at least one in a bounding coordinate.
Both cases give a uniform clearance bound from the vertex to the full real segment.

Adapted from the clearance argument in lean-trominoes at revision
96661a4d0aec857da619478f5f6ac0e3b4011f9c, module
LeanTrominoes.Common.Geometry.GridSegmentCollinearRectangleSeparation.
-/

public section

namespace Cslib.Orthogonal

private theorem fit_lineMap_coordinate {ax ay bx by' px py : ℝ} (hne : ax ≠ bx)
    (hx : px ∈ Set.uIcc ax bx)
    (hcol : (bx - ax) * (py - ay) - (by' - ay) * (px - ax) = 0) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, t * (bx - ax) + ax = px ∧ t * (by' - ay) + ay = py := by
  rw [← segment_eq_uIcc, segment_eq_image_lineMap] at hx
  obtain ⟨t, ht, he⟩ := hx
  rw [AffineMap.lineMap_apply_ring'] at he
  have hmul : (bx - ax) * (t * (by' - ay) + ay - py) = 0 := by
    linear_combination (by' - ay) * he - hcol
  have hy := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne.symm)
  exact ⟨t, ht, he, sub_eq_zero.mp hy⟩

private theorem mem_real_segment_of_collinear {a b p : ℝ × ℝ}
    (hx : p.1 ∈ Set.uIcc a.1 b.1) (hy : p.2 ∈ Set.uIcc a.2 b.2)
    (hcol : (b.1 - a.1) * (p.2 - a.2) - (b.2 - a.2) * (p.1 - a.1) = 0) :
    p ∈ _root_.segment ℝ a b := by
  rw [segment_eq_image_lineMap]
  suffices ∃ t ∈ Set.Icc (0 : ℝ) 1,
      t * (b.1 - a.1) + a.1 = p.1 ∧ t * (b.2 - a.2) + a.2 = p.2 by
    obtain ⟨t, ht, ex, ey⟩ := this
    exact ⟨t, ht, by rw [AffineMap.lineMap_apply_module']; exact Prod.ext ex ey⟩
  by_cases ex : a.1 = b.1
  · by_cases ey : a.2 = b.2
    · rw [← ex, Set.uIcc_self, Set.mem_singleton_iff] at hx
      rw [← ey, Set.uIcc_self, Set.mem_singleton_iff] at hy
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa only [zero_mul, zero_add] using hx.symm,
        by simpa only [zero_mul, zero_add] using hy.symm⟩
    · have hswap : (b.2 - a.2) * (p.1 - a.1) - (b.1 - a.1) * (p.2 - a.2) = 0 := by
        linear_combination -hcol
      obtain ⟨t, ht, he₂, he₁⟩ := fit_lineMap_coordinate ey hy hswap
      exact ⟨t, ht, he₁, he₂⟩
  · exact fit_lineMap_coordinate ex hx hcol

private theorem int_mem_uIcc_of_close {a b v : ℤ} {q : ℝ}
    (hq : q ∈ Set.uIcc (a : ℝ) b) (hclose : |(v : ℝ) - q| < 1) :
    (v : ℝ) ∈ Set.uIcc (a : ℝ) b := by
  rw [Set.uIcc, ← Int.cast_min, ← Int.cast_max, Set.mem_Icc] at hq ⊢
  have h := abs_lt.mp hclose
  have hl : min a b ≤ v := by
    by_contra! hn
    have hh : (v : ℝ) + 1 ≤ (min a b : ℤ) := by exact_mod_cast (show v + 1 ≤ min a b by omega)
    linarith [hq.1, h.1]
  have hu : v ≤ max a b := by
    by_contra! hn
    have hh : ((max a b : ℤ) : ℝ) + 1 ≤ v := by exact_mod_cast (show max a b + 1 ≤ v by omega)
    linarith [hq.2, h.2]
  exact ⟨Int.cast_le.mpr hl, Int.cast_le.mpr hu⟩

private theorem cross_eq_zero_of_mem_segment {a b : Point} {q : ℝ × ℝ}
    (hq : q ∈ segment a b) :
    ((b.1 : ℝ) - a.1) * (q.2 - a.2) - ((b.2 : ℝ) - a.2) * (q.1 - a.1) = 0 := by
  rw [segment, segment_eq_image_lineMap] at hq
  obtain ⟨t, _, rfl⟩ := hq
  rw [AffineMap.lineMap_apply_module']
  change ((b.1 : ℝ) - a.1) * (t * ((b.2 : ℝ) - a.2) + a.2 - a.2) -
    ((b.2 : ℝ) - a.2) * (t * ((b.1 : ℝ) - a.1) + a.1 - a.1) = 0
  ring

private theorem one_le_mul_dist_of_not_mem_segment {B : ℤ} (hB : 1 ≤ B) {a b v : Point}
    (hbx : |b.1 - a.1| ≤ B) (hby : |b.2 - a.2| ≤ B)
    (hv : realPoint v ∉ segment a b) {q : ℝ × ℝ} (hq : q ∈ segment a b) :
    1 ≤ 2 * (B : ℝ) * dist q (realPoint v) := by
  by_contra! hn
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hdist : dist q (realPoint v) < 1 := by
    nlinarith [dist_nonneg (x := q) (y := realPoint v)]
  rw [dist_comm, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hdist
  obtain ⟨hx, hy⟩ := mem_segment_bounds hq
  let Δ : ℤ := (b.1 - a.1) * (v.2 - a.2) - (b.2 - a.2) * (v.1 - a.1)
  have hΔ : (Δ : ℝ) =
      ((b.1 : ℝ) - a.1) * ((v.2 : ℝ) - q.2) - ((b.2 : ℝ) - a.2) * ((v.1 : ℝ) - q.1) := by
    simp only [Δ, Int.cast_sub, Int.cast_mul]
    linear_combination cross_eq_zero_of_mem_segment hq
  by_cases he : Δ = 0
  · apply hv
    refine mem_real_segment_of_collinear (int_mem_uIcc_of_close hx hdist.1)
      (int_mem_uIcc_of_close hy hdist.2) ?_
    simpa only [Δ, Int.cast_sub, Int.cast_mul, Int.cast_zero, realPoint] using
      congrArg (fun n : ℤ => (n : ℝ)) he
  · have hg : (1 : ℝ) ≤ |(Δ : ℝ)| := by exact_mod_cast Int.one_le_abs he
    have hbx' : |(b.1 : ℝ) - a.1| ≤ (B : ℝ) := by exact_mod_cast hbx
    have hby' : |(b.2 : ℝ) - a.2| ≤ (B : ℝ) := by exact_mod_cast hby
    have hcoords : |(v.1 : ℝ) - q.1| ≤ dist q (realPoint v) ∧
        |(v.2 : ℝ) - q.2| ≤ dist q (realPoint v) := by
      rw [dist_comm, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact ⟨le_max_left _ _, le_max_right _ _⟩
    apply hn.not_ge (hg.trans ?_)
    rw [hΔ, sub_eq_add_neg, two_mul, add_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_mul]
    exact add_le_add (mul_le_mul hbx' hcoords.2 (abs_nonneg _) (by positivity))
      (mul_le_mul hby' hcoords.1 (abs_nonneg _) (by positivity))

/-- Dilating a segment with coordinate spans bounded by a positive integer gives
clearance at least the dilation divided by twice the span bound, from every dilated
grid vertex off the original segment. -/
theorem dist_dilated_vertex_segment_ge {B : ℤ} (hB : 1 ≤ B) {a b v : Point}
    (hbx : |b.1 - a.1| ≤ B) (hby : |b.2 - a.2| ≤ B)
    (hv : realPoint v ∉ segment a b) {k : ℕ} {q : ℝ × ℝ}
    (hq : q ∈ segment (k • a) (k • b)) :
    (k : ℝ) ≤ 2 * (B : ℝ) * dist q (realPoint (k • v)) := by
  rw [segment_nsmul] at hq
  obtain ⟨q, hq, rfl⟩ := hq
  rw [realPoint_nsmul, dist_smul₀, Real.norm_of_nonneg (Nat.cast_nonneg k)]
  have h := one_le_mul_dist_of_not_mem_segment hB hbx hby hv hq
  simpa only [mul_assoc, mul_left_comm, mul_comm, mul_one] using
    mul_le_mul_of_nonneg_right h (Nat.cast_nonneg k)

end Cslib.Orthogonal
