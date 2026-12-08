/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Geometry.CAT0.Angle
public import CslibFrontier.Foundations.Geometry.CAT0.TangentCone
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complete CAT(0) Ptolemy Inequality and Supporting Tangent-Cone Lemmas

This module proves the four-point Ptolemy inequality for every complete CAT(0) metric space `Y`
(`Cslib.CompleteCAT0Space Y`) and collects supporting tangent-cone and weighted barycenter
first-variation steps built on `Cslib.CAT0.Basic`, `Cslib.CAT0.Geodesic`, `Cslib.CAT0.Angle`, and
`Cslib.CAT0.TangentCone`:

1. **Four-point Ptolemy inequality in complete CAT(0) spaces (`Cslib.CAT0.ptolemy`)**
   [FoertschLytchakSchroeder2007, §§1–2]:
   Every quadruple `a b c d : Y` in a `CompleteCAT0Space Y` satisfies
   `dist a c * dist b d ≤ dist a b * dist c d + dist a d * dist b c`.
   This formalizes the forward CAT(0)-implies-Ptolemy implication of
   [FoertschLytchakSchroeder2007, Theorem 1.3] (arXiv:0705.1042) and its direct discussion in
   `§§1–2`, restricted to complete CAT(0) spaces; the converse characterization of Theorem 1.3
   (that Busemann convexity together with the Ptolemy inequality implies CAT(0)) is not formalized
   here. The proof is elementary and trigonometry-free: degenerate zero distances are handled
   directly; otherwise the comparison triangles at `a` and `c` are placed in `ℂ`. When the
   comparison cosines at `a` (or symmetrically at `c`) satisfy `u₁ + u₂ ≤ 0`, placing `d̄'` on the
   opposite ray from `b̄` already yields Ptolemy via `Complex` cross-ratios; otherwise the Euclidean
   segment `[b̄, d̄]` meets `[ā, c̄]` at `m̄ = t * |ac|` (`t ∈ (0, 1)`), where `geod a c t` yields
   `dist b d ≤ dist b (geod a c t) + dist (geod a c t) d ≤ ‖b̄ - d̄‖` and `Complex` Ptolemy
   concludes.
2. **Supporting secant-ratio, tangent-cone, and barycenter first-variation steps**:
   Using `Cslib.CAT0.geod` and `Cslib.CAT0.cos₀`, we record the secant-ratio monotonicity step
   `t ↦ dist (geod p a t) (geod p b t) / t` on `(0, 1]` (`Cslib.CAT0.secant_mono`, a direct
   corollary of `dist_geod_geod_le` and `geod_geod`), define the universe-polymorphic algebraic
   tangent-cone squared distance `Cslib.CAT0.tangentDistSq p a b` as
   `dist p a ^ 2 + dist p b ^ 2 - 2 * dist p a * dist p b * cos₀ p a b`, bridge it both to the
   secant infimum (`Cslib.CAT0.tangentDistSq_eq_sInf`) and to
   `dist (Tangent.log p a) (Tangent.log p b) ^ 2` (`Cslib.CAT0.tangentDistSq_eq_dist_log_sq`), and
   derive intermediate weighted barycenter optimality and variance-transfer steps from an assumed
   `IsBarycenter π x p` witness and `tendsto_cosRay_dist`
   (`Cslib.CAT0.sum_mul_cos₀_le_of_isBarycenter`, `Cslib.CAT0.barycenter_first_variation`,
   `Cslib.CAT0.variance_le_two_mul_tangentDistSq`, generalizing the private uniform `Fin n` helper
   in `Cslib.CAT0.TangentCone`). These Part 2 declarations are supporting intermediate steps built
   on the existing `CAT0` modules, not standalone formalizations of general barycenter existence
   or NPC characterization theorems.

## Main definitions

* `Cslib.CAT0.tangentDistSq`: universe-polymorphic tangent-cone squared distance
  `dist p a ^ 2 + dist p b ^ 2 - 2 * dist p a * dist p b * cos₀ p a b`.

## Main results

* `Cslib.CAT0.ptolemy`: four-point Ptolemy inequality in every `CompleteCAT0Space`
  (forward CAT(0)-implies-Ptolemy direction of [FoertschLytchakSchroeder2007, Theorem 1.3] and
  `§§1–2`, restricted to complete CAT(0) spaces).
* Supporting intermediate steps: `Cslib.CAT0.secant_mono`, `Cslib.CAT0.tangentDistSq_eq_sInf`,
  `Cslib.CAT0.tangentDistSq_eq_dist_log_sq`, `Cslib.CAT0.sum_mul_cos₀_le_of_isBarycenter`,
  `Cslib.CAT0.barycenter_first_variation`, and `Cslib.CAT0.variance_le_two_mul_tangentDistSq`.

## References

* [T. Foertsch, A. Lytchak, V. Schroeder, *Nonpositive Curvature and the Ptolemy
  Inequality*][FoertschLytchakSchroeder2007], §§1–2 and the forward CAT(0)-implies-Ptolemy
  direction of Theorem 1.3 (arXiv:0705.1042)
-/

public section

namespace Cslib.CAT0

open Filter Finset Topology Set
open scoped BigOperators

variable {Y : Type*} [MetricSpace Y] [CompleteCAT0Space Y]

/-! ### Part 1: Universal `CompleteCAT0Space` Ptolemy Inequality -/

private theorem ptolemy_complex (a b c d : ℂ) :
    ‖a - c‖ * ‖b - d‖ ≤ ‖a - b‖ * ‖c - d‖ + ‖a - d‖ * ‖b - c‖ := by
  have hid : (a - c) * (b - d) = (a - b) * (c - d) + (a - d) * (b - c) := by ring
  calc ‖a - c‖ * ‖b - d‖ = ‖(a - c) * (b - d)‖ := (norm_mul _ _).symm
    _ = ‖(a - b) * (c - d) + (a - d) * (b - c)‖ := by rw [hid]
    _ ≤ ‖(a - b) * (c - d)‖ + ‖(a - d) * (b - c)‖ := norm_add_le _ _
    _ = ‖a - b‖ * ‖c - d‖ + ‖a - d‖ * ‖b - c‖ := by rw [norm_mul, norm_mul]

private theorem complex_norm_sq_mk (x y : ℝ) :
    ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.mul_im]
  ring

private theorem norm_eq_of_sq_eq {z : ℂ} {r : ℝ} (hr : 0 ≤ r) (h : ‖z‖ ^ 2 = r ^ 2) :
    ‖z‖ = r := by
  nlinarith [norm_nonneg z]

/-- Complex point with polar radius `r`, cosine `u`, and sine `s`. -/
private noncomputable def polarPt (r u s : ℝ) : ℂ :=
  ((r * u : ℝ) : ℂ) + ((r * s : ℝ) : ℂ) * Complex.I

private theorem norm_polarPt_sub_real_sq (r u s w : ℝ) (hs : s ^ 2 = 1 - u ^ 2) :
    ‖polarPt r u s - (w : ℂ)‖ ^ 2 = r ^ 2 - 2 * r * w * u + w ^ 2 := by
  have heq : polarPt r u s - (w : ℂ) =
      ((r * u - w : ℝ) : ℂ) + ((r * s : ℝ) : ℂ) * Complex.I := by
    unfold polarPt
    push_cast
    ring
  rw [heq, complex_norm_sq_mk]
  calc (r * u - w) ^ 2 + (r * s) ^ 2 = r ^ 2 * (u ^ 2 + s ^ 2) - 2 * r * w * u + w ^ 2 := by ring
    _ = r ^ 2 - 2 * r * w * u + w ^ 2 := by
      rw [hs]
      ring

private theorem norm_polarPt_eq {r u s : ℝ} (hr : 0 ≤ r) (hs : s ^ 2 = 1 - u ^ 2) :
    ‖polarPt r u s‖ = r :=
  norm_eq_of_sq_eq hr <| by simpa using norm_polarPt_sub_real_sq r u s 0 hs

private theorem cosine_abs_le_one {x y z : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h1 : z ≤ x + y) (h2 : x ≤ y + z) (h3 : y ≤ x + z) :
    |(x ^ 2 + y ^ 2 - z ^ 2) / (2 * x * y)| ≤ 1 := by
  have hden : 0 < 2 * x * y := by positivity
  rw [abs_le, le_div_iff₀ hden, div_le_iff₀ hden]
  constructor
  · nlinarith [show z ^ 2 ≤ (x + y) ^ 2 by nlinarith]
  · have hdiff : (x - y) ^ 2 ≤ z ^ 2 := by nlinarith
    nlinarith

/-- Euclidean comparison cosine at `x` of the triangle `(x, y, z)`. -/
private noncomputable def compCos (x y z : Y) : ℝ :=
  (dist x y ^ 2 + dist x z ^ 2 - dist y z ^ 2) / (2 * dist x y * dist x z)

omit [CompleteCAT0Space Y] in
private theorem abs_compCos_le_one {x y z : Y} (hxy : 0 < dist x y) (hxz : 0 < dist x z) :
    |compCos x y z| ≤ 1 :=
  cosine_abs_le_one hxy hxz
    (by linarith [dist_triangle_left y z x])
    (by linarith [dist_triangle x z y, dist_comm z y])
    (by linarith [dist_triangle x y z])

omit [CompleteCAT0Space Y] in
private theorem sq_sqrt_one_sub_compCos_sq {x y z : Y} (hxy : 0 < dist x y) (hxz : 0 < dist x z) :
    √(1 - compCos x y z ^ 2) ^ 2 = 1 - compCos x y z ^ 2 := by
  have h := abs_le.mp (abs_compCos_le_one hxy hxz)
  exact Real.sq_sqrt (by nlinarith)

omit [CompleteCAT0Space Y] in
private theorem two_mul_compCos {x y z : Y} (hxy : 0 < dist x y) (hxz : 0 < dist x z) :
    2 * dist x y * dist x z * compCos x y z = dist x y ^ 2 + dist x z ^ 2 - dist y z ^ 2 := by
  unfold compCos
  field_simp

omit [CompleteCAT0Space Y] in
private theorem norm_polarPt_sub_mul_sq {x y z : Y} {s : ℝ}
    (hxy : 0 < dist x y) (hxz : 0 < dist x z) (hs : s ^ 2 = 1 - compCos x y z ^ 2) (t : ℝ) :
    ‖polarPt (dist x y) (compCos x y z) s - ((t * dist x z : ℝ) : ℂ)‖ ^ 2 =
      (1 - t) * dist x y ^ 2 + t * dist y z ^ 2 - t * (1 - t) * dist x z ^ 2 := by
  rw [norm_polarPt_sub_real_sq _ _ _ _ hs,
    show 2 * dist x y * (t * dist x z) * compCos x y z =
      t * (2 * dist x y * dist x z * compCos x y z) by ring,
    two_mul_compCos hxy hxz]
  ring

private theorem mul_sqrt_add_pos {u₁ u₂ : ℝ} (h1 : |u₁| ≤ 1) (h2 : |u₂| ≤ 1)
    (hs1 : 0 < √(1 - u₁ ^ 2)) (hs2 : 0 < √(1 - u₂ ^ 2)) (hsum : 0 < u₁ + u₂) :
    0 < u₁ * √(1 - u₂ ^ 2) + u₂ * √(1 - u₁ ^ 2) := by
  have hopp {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hsx : 0 < √(1 - x ^ 2))
      (hsy : 0 < √(1 - y ^ 2)) (hxy : 0 < x + y) (hy_neg : y < 0) :
      0 < x * √(1 - y ^ 2) + y * √(1 - x ^ 2) := by
    have hsqx : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 :=
      Real.sq_sqrt (by nlinarith [(abs_le.mp hx).1, (abs_le.mp hx).2])
    have hsqy : √(1 - y ^ 2) ^ 2 = 1 - y ^ 2 :=
      Real.sq_sqrt (by nlinarith [(abs_le.mp hy).1, (abs_le.mp hy).2])
    have hdiff : (x * √(1 - y ^ 2)) ^ 2 - (-y * √(1 - x ^ 2)) ^ 2 = (x - y) * (x + y) := by
      rw [mul_pow, mul_pow, hsqx, hsqy]
      ring
    nlinarith [mul_pos (show 0 < x by linarith) hsy, mul_pos (neg_pos.mpr hy_neg) hsx]
  rcases lt_or_ge u₁ 0 with hu1 | hu1
  · rw [add_comm]
    exact hopp h2 h1 hs2 hs1 (by linarith) hu1
  · rcases lt_or_ge u₂ 0 with hu2 | hu2
    · exact hopp h1 h2 hs1 hs2 hsum hu2
    · rcases eq_or_lt_of_le hu1 with rfl | h1'
      · linarith [mul_pos (show 0 < u₂ by linarith) hs1]
      · linarith [mul_pos h1' hs2, mul_nonneg hu2 hs1.le]

omit [CompleteCAT0Space Y] in
/-- Case 1 of Ptolemy: when the two comparison cosines at `a` satisfy `u₁ + u₂ ≤ 0`, placing
`d̄'` on the opposite ray from `b̄` already yields Ptolemy by `Complex` cross-ratios alone. -/
private theorem ptolemy_of_cos_sum_nonpos {a b c d : Y}
    (hac : 0 < dist a c) (hab : 0 < dist a b) (had : 0 < dist a d)
    (hcos : compCos a b c + compCos a d c ≤ 0) :
    dist a c * dist b d ≤ dist a b * dist c d + dist a d * dist b c := by
  set u₁ := compCos a b c
  set s₁ := √(1 - u₁ ^ 2)
  have hs₁_sq : s₁ ^ 2 = 1 - u₁ ^ 2 := sq_sqrt_one_sub_compCos_sq hab hac
  let aC : ℂ := 0
  let cC : ℂ := (dist a c : ℂ)
  let bC : ℂ := polarPt (dist a b) u₁ s₁
  let dC' : ℂ := polarPt (-dist a d) u₁ s₁
  have h_ac : ‖aC - cC‖ = dist a c := by
    rw [zero_sub, norm_neg, Complex.norm_real, Real.norm_of_nonneg hac.le]
  have h_ab : ‖aC - bC‖ = dist a b := by
    simpa only [aC, zero_sub, norm_neg] using norm_polarPt_eq hab.le hs₁_sq
  have h_ad : ‖aC - dC'‖ = dist a d := by
    rw [show aC - dC' = polarPt (dist a d) u₁ s₁ by
      dsimp only [aC, dC', polarPt]
      push_cast
      ring]
    exact norm_polarPt_eq had.le hs₁_sq
  have h_bc : ‖bC - cC‖ = dist b c := norm_eq_of_sq_eq dist_nonneg <| by
    simpa only [one_mul, sub_self, zero_mul, zero_add, sub_zero] using
      norm_polarPt_sub_mul_sq hab hac hs₁_sq 1
  have h_bd : ‖bC - dC'‖ = dist a b + dist a d := by
    rw [show bC - dC' = polarPt (dist a b + dist a d) u₁ s₁ by
      dsimp only [bC, dC', polarPt]
      push_cast
      ring]
    exact norm_polarPt_eq (by positivity) hs₁_sq
  have h_cd : ‖cC - dC'‖ ≤ dist c d := by
    have hsq : ‖cC - dC'‖ ^ 2 ≤ dist c d ^ 2 := by
      rw [norm_sub_rev, norm_polarPt_sub_real_sq (-dist a d) u₁ s₁ (dist a c) hs₁_sq]
      have h2ad := two_mul_compCos had hac
      rw [dist_comm d c] at h2ad
      nlinarith [h2ad,
        mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * dist a d * dist a c by positivity) hcos]
    nlinarith [norm_nonneg (cC - dC'), dist_nonneg (x := c) (y := d)]
  have hbd_le : dist b d ≤ ‖bC - dC'‖ := by
    rw [h_bd]
    simpa only [dist_comm b a] using dist_triangle b a d
  have hpt := ptolemy_complex aC bC cC dC'
  rw [h_ac, h_ab, h_ad, h_bc] at hpt
  calc dist a c * dist b d ≤ dist a c * ‖bC - dC'‖ := mul_le_mul_of_nonneg_left hbd_le hac.le
    _ ≤ dist a b * ‖cC - dC'‖ + dist a d * dist b c := hpt
    _ ≤ dist a b * dist c d + dist a d * dist b c := by nlinarith

private theorem isPointAt_of_compSin_eq_zero {a b c : Y} {s : ℝ}
    (hab_pos : 0 < dist a b) (hbc_pos : 0 < dist b c) (hac_pos : 0 < dist a c)
    (hs_sq : s ^ 2 = 1 - compCos a b c ^ 2)
    (hu_gt : -1 < compCos a b c) (hv_gt : -1 < compCos c b a) (hs : s = 0) :
    compCos a b c = 1 ∧ IsPointAt a c (dist a b / dist a c) b := by
  have hu_eq : compCos a b c = 1 := by
    have hsq0 : compCos a b c ^ 2 = 1 := by nlinarith only [hs_sq, hs]
    rcases sq_eq_one_iff.mp hsq0 with h | h
    · exact h
    · linarith only [h, hu_gt]
  have h2ab := two_mul_compCos hab_pos hac_pos
  have hab_bc : dist a b + dist b c = dist a c := by
    have hsq : dist b c ^ 2 = (dist a c - dist a b) ^ 2 := by nlinarith only [h2ab, hu_eq]
    have hlt : dist a b < dist a c := by
      by_contra hge
      push Not at hge
      have hbc_eq : dist b c = dist a b - dist a c := by nlinarith only [hsq, hbc_pos, hge]
      have hv_eq : compCos c b a = -1 := by
        unfold compCos
        rw [dist_comm c b, dist_comm c a, dist_comm b a,
          div_eq_iff (by positivity : 2 * dist b c * dist a c ≠ 0), hbc_eq]
        ring
      linarith only [hv_eq, hv_gt]
    nlinarith only [hsq, hbc_pos, hlt]
  have ht0 : 0 ≤ dist a b / dist a c := div_nonneg dist_nonneg hac_pos.le
  have ht1 : dist a b / dist a c ≤ 1 :=
    (div_le_one hac_pos).2 (by linarith only [hab_bc, hbc_pos])
  refine ⟨hu_eq, isPointAt_of_dist ht0 ht1 (by rw [div_mul_cancel₀ _ hac_pos.ne']) ?_⟩
  rw [show 1 - dist a b / dist a c = dist b c / dist a c by
        rw [one_sub_div hac_pos.ne']
        congr 1
        linarith only [hab_bc],
    div_mul_cancel₀ _ hac_pos.ne']

/-- Collinear branch of Ptolemy: when one side's comparison sine vanishes, that vertex lies on the
geodesic `[a, c]` and `IsPointAt` bounds `dist b d` directly. -/
private theorem dist_le_polarPt_of_sin_zero {a b c d : Y} {s₁ s₂ : ℝ}
    (hac_pos : 0 < dist a c) (hab_pos : 0 < dist a b) (hbc_pos : 0 < dist b c)
    (had_pos : 0 < dist a d)
    (hs₁_sq : s₁ ^ 2 = 1 - compCos a b c ^ 2) (hs₂_sq : s₂ ^ 2 = 1 - compCos a d c ^ 2)
    (hu_gt : -1 < compCos a b c) (hv_gt : -1 < compCos c b a) (hs1 : s₁ = 0) :
    dist b d ≤ ‖polarPt (dist a b) (compCos a b c) s₁ - polarPt (dist a d) (compCos a d c) s₂‖ := by
  obtain ⟨hu1_eq, hpt_b⟩ :=
    isPointAt_of_compSin_eq_zero hab_pos hbc_pos hac_pos hs₁_sq hu_gt hv_gt hs1
  have hb_eq :
      polarPt (dist a b) (compCos a b c) s₁ = (((dist a b / dist a c) * dist a c : ℝ) : ℂ) := by
    unfold polarPt
    rw [hu1_eq, hs1]
    simp only [mul_one, mul_zero, Complex.ofReal_zero, zero_mul, add_zero,
      div_mul_cancel₀ _ hac_pos.ne']
  have hbd_sq : dist b d ^ 2 ≤
      ‖polarPt (dist a b) (compCos a b c) s₁ - polarPt (dist a d) (compCos a d c) s₂‖ ^ 2 := by
    rw [dist_comm b d, hb_eq, norm_sub_rev, norm_polarPt_sub_mul_sq had_pos hac_pos hs₂_sq]
    simpa only [dist_comm d a, dist_comm d c] using hpt_b d
  nlinarith only [hbd_sq, norm_nonneg (polarPt (dist a b) (compCos a b c) s₁ -
    polarPt (dist a d) (compCos a d c) s₂), dist_nonneg (x := b) (y := d)]

private theorem compSin_mul_side_eq {ac ab bc u v s s' : ℝ}
    (hac : 0 < ac) (hab : 0 ≤ ab) (hbc : 0 ≤ bc) (hs : 0 ≤ s) (hs' : 0 ≤ s')
    (h2ab : 2 * ab * ac * u = ab ^ 2 + ac ^ 2 - bc ^ 2)
    (h2bc : 2 * bc * ac * v = bc ^ 2 + ac ^ 2 - ab ^ 2)
    (hs_sq : s ^ 2 = 1 - u ^ 2) (hs'_sq : s' ^ 2 = 1 - v ^ 2) :
    ac - ab * u = bc * v ∧ ab * s = bc * s' := by
  have hproj : ac - ab * u = bc * v :=
    mul_left_cancel₀ (by positivity : (2 : ℝ) * ac ≠ 0) (by linarith only [h2ab, h2bc])
  have hsq : (ab * s) ^ 2 = (bc * s') ^ 2 := by
    calc (ab * s) ^ 2 = ab ^ 2 - (ab * u) ^ 2 := by
          rw [mul_pow, hs_sq]
          ring
      _ = bc ^ 2 - (ac - ab * u) ^ 2 := by linarith only [h2ab]
      _ = (bc * s') ^ 2 := by
          rw [hproj, mul_pow bc s', hs'_sq]
          ring
  exact ⟨hproj, by nlinarith only [hsq, mul_nonneg hab hs, mul_nonneg hbc hs']⟩

/-- The segment between `polarPt r₁ u₁ s₁` (upper half-plane) and `polarPt r₂ u₂ (-s₂)`
(lower half-plane) crosses the real axis at `r₁ * r₂ * (u₁ * s₂ + u₂ * s₁) / (r₁ * s₁ + r₂ * s₂)`,
so the distances to that crossing sum to `‖bC - dC‖`. -/
private theorem norm_polarPt_crossing_eq {r₁ r₂ u₁ u₂ s₁ s₂ : ℝ}
    (h1 : 0 < r₁ * s₁) (h2 : 0 < r₂ * s₂) :
    let mC : ℂ := ((r₁ * r₂ * (u₁ * s₂ + u₂ * s₁) / (r₁ * s₁ + r₂ * s₂) : ℝ) : ℂ)
    ‖polarPt r₁ u₁ s₁ - mC‖ + ‖mC - polarPt r₂ u₂ (-s₂)‖ =
      ‖polarPt r₁ u₁ s₁ - polarPt r₂ u₂ (-s₂)‖ := by
  dsimp only
  have hden : 0 < r₁ * s₁ + r₂ * s₂ := by positivity
  set bC : ℂ := polarPt r₁ u₁ s₁
  set dC : ℂ := polarPt r₂ u₂ (-s₂)
  set mC : ℂ := ((r₁ * r₂ * (u₁ * s₂ + u₂ * s₁) / (r₁ * s₁ + r₂ * s₂) : ℝ) : ℂ)
  set lam := r₁ * s₁ / (r₁ * s₁ + r₂ * s₂)
  have hlam0 : 0 ≤ lam := by positivity
  have hlam1 : lam ≤ 1 := (div_le_one hden).2 (by linarith)
  have hmC_eq : mC = ((1 - lam : ℝ) : ℂ) * bC + (lam : ℂ) * dC := by
    have hre : r₁ * r₂ * (u₁ * s₂ + u₂ * s₁) / (r₁ * s₁ + r₂ * s₂) =
        (1 - lam) * (r₁ * u₁) + lam * (r₂ * u₂) := by
      dsimp only [lam]
      field_simp [hden.ne']
      ring
    have him : (1 - lam) * (r₁ * s₁) + lam * (r₂ * (-s₂)) = 0 := by
      dsimp only [lam]
      field_simp [hden.ne']
      ring
    dsimp only [mC, bC, dC, polarPt]
    rw [hre]
    have hzero : (((1 - lam) * (r₁ * s₁) + lam * (r₂ * (-s₂)) : ℝ) : ℂ) * Complex.I = 0 := by
      rw [him]
      simp
    push_cast at hzero ⊢
    linear_combination -hzero
  have hsub1 : bC - mC = (lam : ℂ) * (bC - dC) := by
    rw [hmC_eq]
    push_cast
    ring
  have hsub2 : mC - dC = ((1 - lam : ℝ) : ℂ) * (bC - dC) := by
    rw [hmC_eq]
    push_cast
    ring
  rw [hsub1, hsub2, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hlam0, Real.norm_of_nonneg (sub_nonneg.mpr hlam1)]
  ring

/-- Crossing case of Ptolemy: when both comparison sines are positive and both angle sums are
strictly less than `π`, `[b̄, d̄]` intersects `[ā, c̄]` at `t * |ac|` with `t ∈ (0, 1)`, and
`geod a c t` gives `dist b d ≤ ‖b̄ - d̄‖`. -/
private theorem ptolemy_dist_le_crossing {a b c d : Y}
    (hac_pos : 0 < dist a c) (hab_pos : 0 < dist a b) (had_pos : 0 < dist a d)
    (hbc_pos : 0 < dist b c) (hcd_pos : 0 < dist c d)
    (hu_sum : 0 < compCos a b c + compCos a d c) (hv_sum : 0 < compCos c b a + compCos c d a)
    (hs1_pos : 0 < √(1 - compCos a b c ^ 2)) (hs2_pos : 0 < √(1 - compCos a d c ^ 2)) :
    dist b d ≤
      ‖polarPt (dist a b) (compCos a b c) √(1 - compCos a b c ^ 2) -
        polarPt (dist a d) (compCos a d c) (-√(1 - compCos a d c ^ 2))‖ := by
  set ac := dist a c
  set ab := dist a b
  set ad := dist a d
  set bc := dist b c
  set cd := dist c d
  set u₁ := compCos a b c
  set u₂ := compCos a d c
  set v₁ := compCos c b a
  set v₂ := compCos c d a
  set s₁ := √(1 - u₁ ^ 2)
  set s₂ := √(1 - u₂ ^ 2)
  set s₁' := √(1 - v₁ ^ 2)
  set s₂' := √(1 - v₂ ^ 2)
  have hs₁_sq : s₁ ^ 2 = 1 - u₁ ^ 2 := sq_sqrt_one_sub_compCos_sq hab_pos hac_pos
  have hs₂_sq : s₂ ^ 2 = 1 - u₂ ^ 2 := sq_sqrt_one_sub_compCos_sq had_pos hac_pos
  have hns₂_sq : (-s₂) ^ 2 = 1 - u₂ ^ 2 := by rw [neg_sq, hs₂_sq]
  have hca_pos : 0 < dist c a := by rwa [dist_comm]
  have hcb_pos : 0 < dist c b := by rwa [dist_comm]
  obtain ⟨hac_ab, hht1⟩ := compSin_mul_side_eq hac_pos hab_pos.le hbc_pos.le hs1_pos.le
    (Real.sqrt_nonneg _) (two_mul_compCos hab_pos hac_pos)
    (by simpa only [dist_comm c b, dist_comm c a, dist_comm b a] using
      two_mul_compCos hcb_pos hca_pos)
    hs₁_sq (sq_sqrt_one_sub_compCos_sq hcb_pos hca_pos)
  obtain ⟨hac_ad, hht2⟩ := compSin_mul_side_eq hac_pos had_pos.le hcd_pos.le hs2_pos.le
    (Real.sqrt_nonneg _)
    (by simpa only [dist_comm d c] using two_mul_compCos had_pos hac_pos)
    (by simpa only [dist_comm c a, dist_comm d a] using two_mul_compCos hcd_pos hca_pos)
    hs₂_sq (sq_sqrt_one_sub_compCos_sq hcd_pos hca_pos)
  have hs1'_pos : 0 < s₁' := by nlinarith only [hht1, mul_pos hab_pos hs1_pos, hbc_pos]
  have hs2'_pos : 0 < s₂' := by nlinarith only [hht2, mul_pos had_pos hs2_pos, hcd_pos]
  set t := ab * ad * (u₁ * s₂ + u₂ * s₁) / (ac * (ab * s₁ + ad * s₂))
  have ht_pos : 0 < t := div_pos
    (mul_pos (by positivity)
      (mul_sqrt_add_pos (abs_compCos_le_one hab_pos hac_pos) (abs_compCos_le_one had_pos hac_pos)
        hs1_pos hs2_pos hu_sum))
    (by positivity)
  have ht_lt1 : t < 1 := by
    rw [div_lt_one (by positivity)]
    have hv_pos := mul_sqrt_add_pos (abs_compCos_le_one hcb_pos hca_pos)
      (abs_compCos_le_one hcd_pos hca_pos) hs1'_pos hs2'_pos hv_sum
    have hdiff : ac * (ab * s₁ + ad * s₂) - ab * ad * (u₁ * s₂ + u₂ * s₁) =
        bc * cd * (v₁ * s₂' + v₂ * s₁') := by
      calc ac * (ab * s₁ + ad * s₂) - ab * ad * (u₁ * s₂ + u₂ * s₁)
          = (ad * s₂) * (ac - ab * u₁) + (ab * s₁) * (ac - ad * u₂) := by ring
        _ = (cd * s₂') * (bc * v₁) + (bc * s₁') * (cd * v₂) := by
          rw [hht2, hac_ab, hht1, hac_ad]
        _ = bc * cd * (v₁ * s₂' + v₂ * s₁') := by ring
    nlinarith only [hdiff, hv_pos, mul_pos hbc_pos hcd_pos]
  set m := geod a c t
  have hm : IsPointAt a c t m := isPointAt_geod a c ht_pos.le ht_lt1.le
  set mC : ℂ := ((t * ac : ℝ) : ℂ)
  have hbm_le : dist b m ≤ ‖polarPt ab u₁ s₁ - mC‖ := by
    have hsq : dist b m ^ 2 ≤ ‖polarPt ab u₁ s₁ - mC‖ ^ 2 := by
      rw [norm_polarPt_sub_mul_sq hab_pos hac_pos hs₁_sq]
      simpa only [dist_comm b a] using hm b
    nlinarith only [hsq, norm_nonneg (polarPt ab u₁ s₁ - mC), dist_nonneg (x := b) (y := m)]
  have hmd_le : dist m d ≤ ‖mC - polarPt ad u₂ (-s₂)‖ := by
    have hsq : dist m d ^ 2 ≤ ‖mC - polarPt ad u₂ (-s₂)‖ ^ 2 := by
      rw [dist_comm m d, norm_sub_rev, norm_polarPt_sub_mul_sq had_pos hac_pos hns₂_sq]
      simpa only [dist_comm d a, dist_comm d c] using hm d
    nlinarith only [hsq, norm_nonneg (mC - polarPt ad u₂ (-s₂)), dist_nonneg (x := m) (y := d)]
  have htac : t * ac = ab * ad * (u₁ * s₂ + u₂ * s₁) / (ab * s₁ + ad * s₂) := by
    dsimp only [t]
    have hden_ne : ab * s₁ + ad * s₂ ≠ 0 := (by positivity : 0 < ab * s₁ + ad * s₂).ne'
    field_simp [hac_pos.ne', hden_ne]
  have hcol : ‖polarPt ab u₁ s₁ - mC‖ + ‖mC - polarPt ad u₂ (-s₂)‖ =
      ‖polarPt ab u₁ s₁ - polarPt ad u₂ (-s₂)‖ := by
    simpa only [mC, htac] using
      norm_polarPt_crossing_eq (u₁ := u₁) (u₂ := u₂) (mul_pos hab_pos hs1_pos)
        (mul_pos had_pos hs2_pos)
  calc dist b d ≤ dist b m + dist m d := dist_triangle b m d
    _ ≤ ‖polarPt ab u₁ s₁ - mC‖ + ‖mC - polarPt ad u₂ (-s₂)‖ := add_le_add hbm_le hmd_le
    _ = ‖polarPt ab u₁ s₁ - polarPt ad u₂ (-s₂)‖ := hcol

/-- Non-degenerate case of Ptolemy when all five relevant distances are strictly positive. -/
private theorem ptolemy_of_pos {a b c d : Y}
    (hac_pos : 0 < dist a c) (hab_pos : 0 < dist a b) (had_pos : 0 < dist a d)
    (hbc_pos : 0 < dist b c) (hcd_pos : 0 < dist c d) :
    dist a c * dist b d ≤ dist a b * dist c d + dist a d * dist b c := by
  by_cases hu_sum : compCos a b c + compCos a d c ≤ 0
  · exact ptolemy_of_cos_sum_nonpos hac_pos hab_pos had_pos hu_sum
  by_cases hv_sum : compCos c b a + compCos c d a ≤ 0
  · have hsw := ptolemy_of_cos_sum_nonpos (a := c) (b := b) (c := a) (d := d)
      (by rwa [dist_comm]) (by rwa [dist_comm]) hcd_pos hv_sum
    simp only [dist_comm c a, dist_comm c b, dist_comm b a] at hsw
    linarith only [hsw]
  push Not at hu_sum hv_sum
  set s₁ := √(1 - compCos a b c ^ 2)
  set s₂ := √(1 - compCos a d c ^ 2)
  have hs₁_sq : s₁ ^ 2 = 1 - compCos a b c ^ 2 := sq_sqrt_one_sub_compCos_sq hab_pos hac_pos
  have hs₂_sq : s₂ ^ 2 = 1 - compCos a d c ^ 2 := sq_sqrt_one_sub_compCos_sq had_pos hac_pos
  have hns₂_sq : (-s₂) ^ 2 = 1 - compCos a d c ^ 2 := by rw [neg_sq, hs₂_sq]
  let aC : ℂ := 0
  let cC : ℂ := (dist a c : ℂ)
  let bC : ℂ := polarPt (dist a b) (compCos a b c) s₁
  let dC : ℂ := polarPt (dist a d) (compCos a d c) (-s₂)
  have h_ac : ‖aC - cC‖ = dist a c := by
    rw [zero_sub, norm_neg, Complex.norm_real, Real.norm_of_nonneg hac_pos.le]
  have h_ab : ‖aC - bC‖ = dist a b := by
    simpa only [aC, zero_sub, norm_neg] using norm_polarPt_eq hab_pos.le hs₁_sq
  have h_ad : ‖aC - dC‖ = dist a d := by
    simpa only [aC, zero_sub, norm_neg] using norm_polarPt_eq had_pos.le hns₂_sq
  have h_bc : ‖bC - cC‖ = dist b c := norm_eq_of_sq_eq hbc_pos.le <| by
    simpa only [one_mul, sub_self, zero_mul, zero_add, sub_zero] using
      norm_polarPt_sub_mul_sq hab_pos hac_pos hs₁_sq 1
  have h_cd : ‖cC - dC‖ = dist c d := norm_eq_of_sq_eq hcd_pos.le <| by
    rw [norm_sub_rev]
    simpa only [one_mul, sub_self, zero_mul, zero_add, sub_zero, dist_comm d c] using
      norm_polarPt_sub_mul_sq had_pos hac_pos hns₂_sq 1
  suffices hbd_le : dist b d ≤ ‖bC - dC‖ by
    have hpt := ptolemy_complex aC bC cC dC
    rw [h_ac, h_ab, h_ad, h_bc, h_cd] at hpt
    exact (mul_le_mul_of_nonneg_left hbd_le hac_pos.le).trans hpt
  have hca_pos : 0 < dist c a := by rwa [dist_comm]
  have hcb_pos : 0 < dist c b := by rwa [dist_comm]
  by_cases hs1 : s₁ = 0
  · exact dist_le_polarPt_of_sin_zero hac_pos hab_pos hbc_pos had_pos hs₁_sq hns₂_sq
      (by linarith only [hu_sum, (abs_le.mp (abs_compCos_le_one had_pos hac_pos)).2])
      (by linarith only [hv_sum, (abs_le.mp (abs_compCos_le_one hcd_pos hca_pos)).2]) hs1
  by_cases hs2 : s₂ = 0
  · rw [dist_comm b d, norm_sub_rev]
    exact dist_le_polarPt_of_sin_zero hac_pos had_pos (by rwa [dist_comm]) hab_pos hns₂_sq hs₁_sq
      (by linarith only [hu_sum, (abs_le.mp (abs_compCos_le_one hab_pos hac_pos)).2])
      (by linarith only [hv_sum, (abs_le.mp (abs_compCos_le_one hcb_pos hca_pos)).2])
      (neg_eq_zero.mpr hs2)
  exact ptolemy_dist_le_crossing hac_pos hab_pos had_pos hbc_pos hcd_pos hu_sum hv_sum
    (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs1))
    (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs2))

/-- **Four-point Ptolemy inequality in every `CompleteCAT0Space`**
[FoertschLytchakSchroeder2007, §§1–2]:
`dist a c * dist b d ≤ dist a b * dist c d + dist a d * dist b c` for all `a b c d : Y`.
Formalizes the forward CAT(0)-implies-Ptolemy implication of
[FoertschLytchakSchroeder2007, Theorem 1.3] (arXiv:0705.1042) under the completeness restriction
`CompleteCAT0Space Y`; the converse characterization via Busemann convexity is not formalized
here. -/
theorem ptolemy (a b c d : Y) :
    dist a c * dist b d ≤ dist a b * dist c d + dist a d * dist b c := by
  by_cases hac : dist a c = 0
  · rw [hac, zero_mul]
    positivity
  by_cases hab : dist a b = 0
  · obtain rfl : a = b := dist_eq_zero.mp hab
    rw [dist_self, zero_mul, zero_add, mul_comm]
  by_cases had : dist a d = 0
  · obtain rfl : a = d := dist_eq_zero.mp had
    rw [dist_self, zero_mul, add_zero, dist_comm a c, dist_comm b a, mul_comm]
  by_cases hbc : dist b c = 0
  · obtain rfl : b = c := dist_eq_zero.mp hbc
    rw [dist_self, mul_zero, add_zero]
  by_cases hcd : dist c d = 0
  · obtain rfl : c = d := dist_eq_zero.mp hcd
    rw [dist_self, mul_zero, zero_add, dist_comm b c]
  exact ptolemy_of_pos
    (lt_of_le_of_ne dist_nonneg (Ne.symm hac)) (lt_of_le_of_ne dist_nonneg (Ne.symm hab))
    (lt_of_le_of_ne dist_nonneg (Ne.symm had)) (lt_of_le_of_ne dist_nonneg (Ne.symm hbc))
    (lt_of_le_of_ne dist_nonneg (Ne.symm hcd))

/-! ### Part 2: Supporting Secant-Ratio, Tangent-Cone, and Barycenter First-Variation Steps -/

/-- Secant-ratio monotonicity step on `(0, 1]`: for every `p a b : Y`, the ratio
`t ↦ dist (geod p a t) (geod p b t) / t` is monotone nondecreasing on `(0, 1]`. Direct corollary
of `dist_geod_geod_le` and `geod_geod` (`Cslib.CAT0.Geodesic`). -/
theorem secant_mono (p a b : Y) {s t : ℝ} (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t ≤ 1) :
    dist (geod p a s) (geod p b s) / s ≤ dist (geod p a t) (geod p b t) / t := by
  have ht0 : 0 < t := hs0.trans_le hst
  have hu0 : 0 ≤ s / t := div_nonneg hs0.le ht0.le
  have hu1 : s / t ≤ 1 := (div_le_one ht0).2 hst
  have h := dist_geod_geod_le p (geod p a t) (geod p b t) hu0 hu1
  rw [geod_geod p a ht0.le ht1 hu0 hu1, geod_geod p b ht0.le ht1 hu0 hu1,
    div_mul_cancel₀ _ ht0.ne'] at h
  rw [div_le_div_iff₀ hs0 ht0]
  have hmul := mul_le_mul_of_nonneg_right h ht0.le
  rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ ht0.ne', mul_comm s] at hmul

/-- Tangent-cone squared distance between geodesic rays from `p` to `a` and `b`, defined
algebraically via the comparison cosine `Cslib.CAT0.cos₀` (matching the law-of-cosines cone
metric in `Cslib.CAT0.TangentCone`). -/
@[expose] noncomputable def tangentDistSq (p a b : Y) : ℝ :=
  dist p a ^ 2 + dist p b ^ 2 - 2 * dist p a * dist p b * cos₀ p a b

theorem tangentDistSq_nonneg (p a b : Y) : 0 ≤ tangentDistSq p a b := by
  have hc := cos₀_le_one p a b
  unfold tangentDistSq
  nlinarith [mul_nonneg (dist_nonneg (x := p) (y := a)) (dist_nonneg (x := p) (y := b)),
    sq_nonneg (dist p a - dist p b)]

theorem tangentDistSq_symm (p a b : Y) : tangentDistSq p a b = tangentDistSq p b a := by
  unfold tangentDistSq
  rw [cos₀_comm]
  ring

theorem sq_sub_le_tangentDistSq (p a b : Y) : (dist p a - dist p b) ^ 2 ≤ tangentDistSq p a b := by
  have hc := cos₀_le_one p a b
  unfold tangentDistSq
  nlinarith [mul_nonneg (dist_nonneg (x := p) (y := a)) (dist_nonneg (x := p) (y := b))]

/-- Relates the scaled secant distance along `geod` at `t ∈ (0, 1]` to `cosRay`. -/
private theorem secant_sq_eq_cosRay {p a b : Y} (ha : a ≠ p) (hb : b ≠ p)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (dist (geod p a t) (geod p b t) / t) ^ 2 =
      dist p a ^ 2 + dist p b ^ 2 -
        2 * dist p a * dist p b * cosRay p a b (t * dist p a) (t * dist p b) := by
  have hda : 0 < dist p a := dist_pos.2 ha.symm
  have hdb : 0 < dist p b := dist_pos.2 hb.symm
  have hra : t * dist p a ≤ dist p a := mul_le_of_le_one_left hda.le ht1
  have hrb : t * dist p b ≤ dist p b := mul_le_of_le_one_left hdb.le ht1
  have hga : geod p a t = ray p a (t * dist p a) := by
    rw [ray_eq_geod p a hra, mul_div_cancel_right₀ _ hda.ne']
  have hgb : geod p b t = ray p b (t * dist p b) := by
    rw [ray_eq_geod p b hrb, mul_div_cancel_right₀ _ hdb.ne']
  rw [hga, hgb, div_pow, dist_ray_ray_sq p a b (mul_pos ht0 hda) hra (mul_pos ht0 hdb) hrb]
  field_simp [ht0.ne']

theorem tangentDistSq_le_secant_sq (p a b : Y) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    tangentDistSq p a b ≤ (dist (geod p a t) (geod p b t) / t) ^ 2 := by
  rcases eq_or_ne a p with rfl | ha
  · rw [tangentDistSq, geod_self, dist_geod_left a b ht0.le ht1, mul_div_cancel_left₀ _ ht0.ne']
    simp
  rcases eq_or_ne b p with rfl | hb
  · rw [tangentDistSq, geod_self, dist_comm (geod b a t) b, dist_geod_left b a ht0.le ht1,
      mul_div_cancel_left₀ _ ht0.ne']
    simp
  have hda : 0 < dist p a := dist_pos.2 ha.symm
  have hdb : 0 < dist p b := dist_pos.2 hb.symm
  rw [tangentDistSq, secant_sq_eq_cosRay ha hb ht0 ht1]
  have hle := cosRay_le_cos₀ p a b (mul_pos ht0 hda) (mul_le_of_le_one_left hda.le ht1)
    (mul_pos ht0 hdb) (mul_le_of_le_one_left hdb.le ht1)
  nlinarith [mul_pos hda hdb]

theorem tangentDistSq_le_dist_sq (p a b : Y) : tangentDistSq p a b ≤ dist a b ^ 2 := by
  have h := tangentDistSq_le_secant_sq p a b zero_lt_one le_rfl
  rwa [geod_one, geod_one, div_one] at h

theorem tangentDistSq_self (p a : Y) : tangentDistSq p a a = 0 :=
  le_antisymm (by simpa only [dist_self, zero_pow two_ne_zero] using tangentDistSq_le_dist_sq p a a)
    (tangentDistSq_nonneg p a a)

theorem tangentDistSq_le_add_sq (p a b : Y) : tangentDistSq p a b ≤ (dist p a + dist p b) ^ 2 :=
  (tangentDistSq_le_dist_sq p a b).trans (pow_le_pow_left₀ dist_nonneg
    (by simpa only [dist_comm a p] using dist_triangle a p b) 2)

/-- `tangentDistSq p a b` equals the infimum of squared geodesic secant ratios over `(0, 1]`. -/
theorem tangentDistSq_eq_sInf (p a b : Y) :
    tangentDistSq p a b =
      sInf { y : ℝ | ∃ t ∈ Ioc (0 : ℝ) 1, y = (dist (geod p a t) (geod p b t) / t) ^ 2 } := by
  set S := { y : ℝ | ∃ t ∈ Ioc (0 : ℝ) 1, y = (dist (geod p a t) (geod p b t) / t) ^ 2 }
  have hne : S.Nonempty := ⟨(dist (geod p a 1) (geod p b 1) / 1) ^ 2, 1, ⟨zero_lt_one, le_rfl⟩, rfl⟩
  have hbdd : BddBelow S := ⟨0, by rintro _ ⟨_, _, rfl⟩; exact sq_nonneg _⟩
  refine le_antisymm
    (le_csInf hne fun _ ⟨t, ht, hy⟩ => hy ▸ tangentDistSq_le_secant_sq p a b ht.1 ht.2) ?_
  rcases eq_or_ne a p with rfl | ha
  · have hmem : dist a b ^ 2 ∈ S := ⟨1, ⟨zero_lt_one, le_rfl⟩, by simp [geod_one]⟩
    simpa [tangentDistSq] using csInf_le hbdd hmem
  rcases eq_or_ne b p with rfl | hb
  · have hmem : dist b a ^ 2 ∈ S := ⟨1, ⟨zero_lt_one, le_rfl⟩, by simp [geod_one, dist_comm]⟩
    simpa [tangentDistSq] using csInf_le hbdd hmem
  have hda : 0 < dist p a := dist_pos.2 ha.symm
  have hdb : 0 < dist p b := dist_pos.2 hb.symm
  have ht₀ : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hta : Tendsto (fun t : ℝ => t * dist p a) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using ht₀.mul_const (dist p a)) (hpos.mono fun _ ht => mul_pos ht hda)
  have htb : Tendsto (fun t : ℝ => t * dist p b) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using ht₀.mul_const (dist p b)) (hpos.mono fun _ ht => mul_pos ht hdb)
  have hlim : Tendsto (fun t : ℝ => (dist (geod p a t) (geod p b t) / t) ^ 2) (𝓝[>] 0)
      (𝓝 (tangentDistSq p a b)) := by
    refine ((tendsto_const_nhds (x := dist p a ^ 2 + dist p b ^ 2)).sub
      ((tendsto_cosRay ha hb hta htb).const_mul (2 * dist p a * dist p b))).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact (secant_sq_eq_cosRay ha hb ht.1 ht.2.le).symm
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  exact csInf_le hbdd ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩

/-- Bridge lemma identifying `tangentDistSq p a b` with the squared distance between the
tangent-cone logarithms `Tangent.log p a` and `Tangent.log p b` (`Cslib.CAT0.TangentCone`). -/
theorem tangentDistSq_eq_dist_log_sq {Y : Type*} [MetricSpace Y] [CompleteCAT0Space Y]
    (p a b : Y) :
    tangentDistSq p a b = dist (Tangent.log p a) (Tangent.log p b) ^ 2 := by
  rw [Tangent.log, Tangent.log, Tangent.dist_pt_sq p a b dist_nonneg dist_nonneg, tangentDistSq]
  have hnr (x : Y) : Tangent.nr p x (dist p x) = dist p x := by
    unfold Tangent.nr
    split_ifs with h
    · rw [h, dist_self]
    · rfl
  rw [hnr, hnr]

/-- Intermediate first-variation step at an assumed barycenter (cosine form): if
`hbary : IsBarycenter π x p`, then for every direction `a ≠ p`,
`∑ v, π v * dist p (x v) * cos₀ p a (x v) ≤ 0`. Derived from `IsBarycenter` and
`tendsto_cosRay_dist`, generalizing the private uniform `Fin n` helper in `Cslib.CAT0.TangentCone`
to arbitrary `[Fintype ι]` weights and `{Y : Type*}`. -/
theorem sum_mul_cos₀_le_of_isBarycenter {ι : Type*} [Fintype ι] {π : ι → ℝ}
    {x : ι → Y} {p : Y} (hbary : IsBarycenter π x p) {a : Y} (ha : a ≠ p) :
    ∑ v : ι, π v * dist p (x v) * cos₀ p a (x v) ≤ 0 := by
  have hda : 0 < dist p a := dist_pos.2 ha.symm
  have hpair (z : Y) {t : ℝ} (ht : 0 < t) :
      pairing p (ray p a t) z = t * dist p z * cosRay p a z t (dist p z) := by
    rcases (dist_nonneg (x := p) (y := z)).lt_or_eq with hpos | h0
    · rw [cosRay, ray_dist]
      field_simp
    · have hz : z = p := (dist_eq_zero.1 h0.symm).symm
      subst hz
      rw [dist_self, pairing]
      simp [dist_comm]
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∑ v : ι, π v * dist p (x v) * cosRay p a (x v) t (dist p (x v)) ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT hda] with t ht
    have hb' := hbary (ray p a t)
    have hdt : dist (ray p a t) p = t := by
      rw [dist_comm]
      exact dist_ray p a ht.1.le ht.2.le
    rw [hdt] at hb'
    have hp (v : ι) : dist (ray p a t) (x v) ^ 2 =
        t ^ 2 + dist p (x v) ^ 2 -
          2 * t * (dist p (x v) * cosRay p a (x v) t (dist p (x v))) := by
      have h1 := hpair (x v) ht.1
      rw [pairing, dist_ray p a ht.1.le ht.2.le] at h1
      linarith
    have hexp : ∑ v : ι, π v * dist (ray p a t) (x v) ^ 2 =
        (∑ v : ι, π v) * t ^ 2 + (∑ v : ι, π v * dist p (x v) ^ 2) -
          2 * t * ∑ v : ι, π v * dist p (x v) * cosRay p a (x v) t (dist p (x v)) := by
      simp_rw [hp]
      have hterm (v : ι) : π v * (t ^ 2 + dist p (x v) ^ 2 -
          2 * t * (dist p (x v) * cosRay p a (x v) t (dist p (x v)))) =
          π v * t ^ 2 + π v * dist p (x v) ^ 2 -
          2 * t * (π v * dist p (x v) * cosRay p a (x v) t (dist p (x v))) := by ring
      simp_rw [hterm, sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum]
    rw [hexp] at hb'
    have h2t : 0 < 2 * t := by linarith [ht.1]
    nlinarith
  have hlim : Tendsto (fun t => ∑ v : ι, π v * dist p (x v) * cosRay p a (x v) t (dist p (x v)))
      (𝓝[>] 0) (𝓝 (∑ v : ι, π v * dist p (x v) * cos₀ p a (x v))) := by
    refine tendsto_finsetSum _ fun v _ => ?_
    by_cases hv : x v = p
    · simp only [hv, dist_self, mul_zero, zero_mul]
      exact tendsto_const_nhds
    · exact (tendsto_cosRay_dist ha hv).const_mul (π v * dist p (x v))
  exact le_of_tendsto hlim hev

/-- Intermediate first-variation step at an assumed barycenter (`tangentDistSq` form): if
`hbary : IsBarycenter π x p`, then for every `a : Y`,
`∑ v, π v * (dist p a ^ 2 + dist p (x v) ^ 2 - tangentDistSq p a (x v)) ≤ 0`. -/
theorem barycenter_first_variation {ι : Type*} [Fintype ι] {π : ι → ℝ}
    {x : ι → Y} {p : Y} (hbary : IsBarycenter π x p) (a : Y) :
    ∑ v : ι, π v * (dist p a ^ 2 + dist p (x v) ^ 2 - tangentDistSq p a (x v)) ≤ 0 := by
  have heq : ∑ v : ι, π v * (dist p a ^ 2 + dist p (x v) ^ 2 - tangentDistSq p a (x v)) =
      2 * dist p a * ∑ v : ι, π v * dist p (x v) * cos₀ p a (x v) := by
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    unfold tangentDistSq
    ring
  rw [heq]
  rcases eq_or_ne a p with rfl | ha
  · simp
  · exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sum_mul_cos₀_le_of_isBarycenter hbary ha)

/-- Intermediate variance-transfer step at an assumed barycenter: for nonnegative weights `π` and
`hbary : IsBarycenter π x p`, the weighted ambient variance is at most twice the tangent-cone
variance. -/
theorem variance_le_two_mul_tangentDistSq {V : Type*} [Fintype V] {π : V → ℝ}
    (hπ : ∀ v, 0 ≤ π v) {x : V → Y} {p : Y} (hbary : IsBarycenter π x p) :
    ∑ u : V, ∑ v : V, π u * π v * dist (x u) (x v) ^ 2 ≤
      2 * ∑ u : V, ∑ v : V, π u * π v * tangentDistSq p (x u) (x v) := by
  have hfv : ∑ u : V, π u * ∑ v : V, π v *
      (dist p (x u) ^ 2 + dist p (x v) ^ 2 - tangentDistSq p (x u) (x v)) ≤ 0 :=
    Finset.sum_nonpos fun u _ =>
      mul_nonpos_of_nonneg_of_nonpos (hπ u) (barycenter_first_variation hbary (x u))
  have hfv_exp : (∑ u : V, ∑ v : V, π u * π v * (dist p (x u) ^ 2 + dist p (x v) ^ 2)) ≤
      ∑ u : V, ∑ v : V, π u * π v * tangentDistSq p (x u) (x v) := by
    have heq : (∑ u : V, π u * ∑ v : V, π v *
        (dist p (x u) ^ 2 + dist p (x v) ^ 2 - tangentDistSq p (x u) (x v))) =
        (∑ u : V, ∑ v : V, π u * π v * (dist p (x u) ^ 2 + dist p (x v) ^ 2)) -
          ∑ u : V, ∑ v : V, π u * π v * tangentDistSq p (x u) (x v) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    linarith
  have htri : ∑ u : V, ∑ v : V, π u * π v * dist (x u) (x v) ^ 2 ≤
      2 * ∑ u : V, ∑ v : V, π u * π v * (dist p (x u) ^ 2 + dist p (x v) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    have hsq : dist (x u) (x v) ^ 2 ≤ 2 * (dist p (x u) ^ 2 + dist p (x v) ^ 2) := by
      have h1 : dist (x u) (x v) ≤ dist p (x u) + dist p (x v) := by
        simpa only [dist_comm (x u) p] using dist_triangle (x u) p (x v)
      have h2 := pow_le_pow_left₀ dist_nonneg h1 2
      nlinarith [sq_nonneg (dist p (x u) - dist p (x v))]
    have hmul := mul_le_mul_of_nonneg_left hsq (mul_nonneg (hπ u) (hπ v))
    linarith
  linarith

end Cslib.CAT0
