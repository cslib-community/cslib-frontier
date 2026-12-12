/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Incidence.SzemerediTrotter.Drawing
public import CslibFrontier.Foundations.Combinatorics.Incidence.SzemerediTrotter.PlaneSegment
public import Mathlib.Geometry.Euclidean.Triangle
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Complex-Plane Coordinates, Directional Angles, and Maximal Crossing-Free Drawings

Internal geometric foundation for the planar straight-line Euler bound in
`CslibFrontier.Foundations.Combinatorics.Incidence.SzemerediTrotter`: identifies `ℝ²` with `ℂ`
(`zpos`), develops signed cross products (`zcross`), dot products (`zdot`), counter-clockwise
directional angles (`dirAngle`), complex open segments (`openSegC`), the collinear base case of
`e ≤ 3n - 6`, and the existence of a maximal crossing-free supergraph (`IsMaxCrossingFree`).

## Main definitions

* `Cslib.Incidence.PlanarEuler.zpos`: embeds `ℝ × ℝ` vertex positions into `ℂ`.
* `Cslib.Incidence.PlanarEuler.zcross`, `Cslib.Incidence.PlanarEuler.zdot`: 2D cross and dot
  products on `ℂ`.
* `Cslib.Incidence.PlanarEuler.dirAngle`: counter-clockwise angle in `[0, 2π)` from `d₀` to `x`.
* `Cslib.Incidence.PlanarEuler.openSegC`: open line segment in `ℂ`.
* `Cslib.Incidence.PlanarEuler.IsMaxCrossingFree`: maximal crossing-free straight-line drawing.

## Main results

* `Cslib.Incidence.PlanarEuler.telescoping_cycle_angle_sum`,
  `Cslib.Incidence.PlanarEuler.telescoping_arc_angle_sum`: angle telescoping identities around
  cycles and arcs.
* `Cslib.Incidence.PlanarEuler.edgeCount_le_three_mul_sub_six_of_collinear`: planar edge bound
  when all vertices are collinear.
* `Cslib.Incidence.PlanarEuler.exists_max_crossingFree`: every crossing-free straight-line drawing
  extends on the same vertex positions to a maximal crossing-free drawing.

## Implementation notes

* Bilinearity lemmas for `zcross` (`zcross_add_left`, `zcross_add_right`, `zcross_real_mul_left`,
  `zcross_real_mul_right`, `zcross_neg_left`, `zcross_neg_right`) keep downstream proofs free of
  low-level `Complex.re`/`Complex.im` expansion walls.
-/

namespace Cslib.Incidence.PlanarEuler

open scoped RealInnerProductSpace EuclideanGeometry

/-! ### Complex-plane coordinates, cross products, and dot products -/

/-- View a 2D vertex placement `V → ℝ × ℝ` as a map `V → ℂ`. -/
@[expose] public noncomputable def zpos {V : Type*} (pos : V → ℝ × ℝ) (v : V) : ℂ :=
  ⟨(pos v).1, (pos v).2⟩

/-- 2D signed cross product (determinant) of complex numbers. -/
@[expose] public def zcross (a b : ℂ) : ℝ :=
  a.re * b.im - a.im * b.re

/-- 2D real inner (dot) product of complex numbers. -/
@[expose] public def zdot (a b : ℂ) : ℝ :=
  a.re * b.re + a.im * b.im

/-- `zcross a a = 0`. -/
public theorem zcross_self (a : ℂ) : zcross a a = 0 := by
  simp only [zcross]
  ring

/-- `zcross a 0 = 0`. -/
public theorem zcross_zero_right (a : ℂ) : zcross a 0 = 0 := by
  simp only [zcross, Complex.zero_re, Complex.zero_im, mul_zero, sub_self]

/-- `zcross 0 a = 0`. -/
public theorem zcross_zero_left (a : ℂ) : zcross 0 a = 0 := by
  simp only [zcross, Complex.zero_re, Complex.zero_im, zero_mul, sub_self]

/-- `zdot a 0 = 0`. -/
public theorem zdot_zero_right (a : ℂ) : zdot a 0 = 0 := by
  simp only [zdot, Complex.zero_re, Complex.zero_im, mul_zero, add_zero]

/-- Skew-symmetry of `zcross`. -/
public theorem zcross_antisymm (a b : ℂ) : zcross b a = -zcross a b := by
  simp only [zcross]
  ring

/-- Negation in the first argument of `zcross`. -/
public theorem zcross_neg_left (a b : ℂ) : zcross (-a) b = -zcross a b := by
  simp only [zcross, Complex.neg_re, Complex.neg_im]
  ring

/-- Negation in the second argument of `zcross`. -/
public theorem zcross_neg_right (a b : ℂ) : zcross a (-b) = -zcross a b := by
  simp only [zcross, Complex.neg_re, Complex.neg_im]
  ring

/-- Real homogeneity in the first argument of `zcross`. -/
public theorem zcross_real_mul_left (r : ℝ) (a b : ℂ) :
    zcross ((r : ℂ) * a) b = r * zcross a b := by
  simp only [zcross, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  ring

/-- Real homogeneity in the second argument of `zcross`. -/
public theorem zcross_real_mul_right (r : ℝ) (a b : ℂ) :
    zcross a ((r : ℂ) * b) = r * zcross a b := by
  simp only [zcross, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  ring

/-- Additivity in the first argument of `zcross`. -/
public theorem zcross_add_left (a b c : ℂ) :
    zcross (a + b) c = zcross a c + zcross b c := by
  simp only [zcross, Complex.add_re, Complex.add_im]
  ring

/-- Additivity in the second argument of `zcross`. -/
public theorem zcross_add_right (a b c : ℂ) :
    zcross a (b + c) = zcross a b + zcross a c := by
  simp only [zcross, Complex.add_re, Complex.add_im]
  ring

/-- Linearity of subtraction in the first argument of `zcross`. -/
public theorem zcross_sub_left (a b c : ℂ) :
    zcross (a - b) c = zcross a c - zcross b c := by
  simp only [zcross, Complex.sub_re, Complex.sub_im]
  ring

/-- Linearity of subtraction in the second argument of `zcross`. -/
public theorem zcross_sub_right (a b c : ℂ) :
    zcross a (b - c) = zcross a b - zcross a c := by
  simp only [zcross, Complex.sub_re, Complex.sub_im]
  ring

/-- Swapping base vertices negates the signed area `zcross (b - a) (c - a)`. -/
public theorem zcross_sub_swap (a b c : ℂ) :
    zcross (a - b) (c - b) = -zcross (b - a) (c - a) := by
  simp only [zcross, Complex.sub_re, Complex.sub_im]
  ring

/-- Affine combination linearity of `zcross` in its second argument. -/
public theorem zcross_combo (u x y : ℂ) (t : ℝ) :
    zcross u (((1 - t : ℝ) : ℂ) * x + (t : ℂ) * y) =
      (1 - t) * zcross u x + t * zcross u y := by
  rw [zcross_add_right, zcross_real_mul_right, zcross_real_mul_right]

/-- Affine combination linearity of `zcross` in its first argument. -/
public theorem zcross_combo_left (x y u : ℂ) (t : ℝ) :
    zcross (((1 - t : ℝ) : ℂ) * x + (t : ℂ) * y) u =
      (1 - t) * zcross x u + t * zcross y u := by
  rw [zcross_add_left, zcross_real_mul_left, zcross_real_mul_left]

/-- Shifted affine combination linearity of `zcross` in its second argument. -/
public theorem zcross_sub_combo (a u x y : ℂ) (t : ℝ) :
    zcross u ((((1 - t : ℝ) : ℂ) * x + (t : ℂ) * y) - a) =
      (1 - t) * zcross u (x - a) + t * zcross u (y - a) := by
  have h1 : (((1 - t : ℝ) : ℂ) * x + (t : ℂ) * y) - a =
      ((1 - t : ℝ) : ℂ) * (x - a) + (t : ℂ) * (y - a) := by
    push_cast
    ring
  rw [h1, zcross_combo]

private theorem zcross_eq_cross2 {V : Type*} (pos : V → ℝ × ℝ) (u v w : V) :
    zcross (zpos pos v - zpos pos u) (zpos pos w - zpos pos u) =
      cross2 (sub2 (pos v) (pos u)) (sub2 (pos w) (pos u)) := by
  simp [zcross, zpos, cross2, sub2]

/-- `zpos pos` inherits injectivity from `pos`. -/
public theorem zpos_inj {V : Type*} {pos : V → ℝ × ℝ} (hinj : Function.Injective pos) :
    Function.Injective (zpos pos) := by
  intro u v h
  apply hinj
  ext
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

/-- Imaginary part of `b / a` in terms of `zcross`. -/
public theorem zcross_div {a b : ℂ} (ha : a ≠ 0) : (b / a).im = zcross a b / ‖a‖ ^ 2 := by
  have hns : Complex.normSq a = ‖a‖ ^ 2 := Complex.normSq_eq_norm_sq a
  have hne : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  rw [Complex.div_im, hns]
  simp only [zcross]
  field_simp

private theorem zdot_div {a b : ℂ} (ha : a ≠ 0) : (b / a).re = zdot a b / ‖a‖ ^ 2 := by
  have hns : Complex.normSq a = ‖a‖ ^ 2 := Complex.normSq_eq_norm_sq a
  have hne : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  rw [Complex.div_re, hns]
  simp only [zdot]
  field_simp

private theorem zinner_eq_zdot (a b : ℂ) : ⟪a, b⟫ = zdot a b := by
  simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, zdot]
  ring

/-- A vector with `zcross d u = 0` is a real scalar multiple of `d` with coefficient
`zdot d u / ‖d‖ ^ 2`. -/
public theorem complex_eq_proj_of_zcross_zero {d u : ℂ} (hd : d ≠ 0) (hz : zcross d u = 0) :
    u = ((zdot d u / ‖d‖ ^ 2 : ℝ) : ℂ) * d := by
  have him : (u / d).im = 0 := by
    rw [zcross_div hd, hz, zero_div]
  have hre : (u / d).re = zdot d u / ‖d‖ ^ 2 := zdot_div hd
  have hdiv : u / d = ((zdot d u / ‖d‖ ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp only [hre, him, Complex.ofReal_re, Complex.ofReal_im]
  calc u = (u / d) * d := by field_simp [hd]
    _ = ((zdot d u / ‖d‖ ^ 2 : ℝ) : ℂ) * d := by rw [hdiv]

/-! ### Directional angles and angle telescoping -/

/-- Unoriented Euclidean angle agrees with `Complex.arg (b / a)` when `0 ≤ zcross a b`. -/
public theorem angle_eq_arg_div {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : 0 ≤ zcross a b) :
    InnerProductGeometry.angle a b = Complex.arg (b / a) := by
  have hba : b / a ≠ 0 := div_ne_zero hb ha
  have him : 0 ≤ (b / a).im := by
    rw [zcross_div ha]
    exact div_nonneg hc (sq_nonneg _)
  rw [Complex.arg_of_im_nonneg_of_ne_zero him hba, InnerProductGeometry.angle,
    zinner_eq_zdot, zdot_div ha, norm_div]
  congr 1
  have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have hnb : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  field_simp

/-- Counter-clockwise angle from reference ray `d₀` to `x`, normalized into `[0, 2π)`. -/
@[expose] public noncomputable def dirAngle (d₀ x : ℂ) : ℝ :=
  let θ := Complex.arg (x / d₀)
  if 0 ≤ θ then θ else θ + 2 * Real.pi

/-- `dirAngle d₀ x` always lies in `[0, 2π)`. -/
public theorem dirAngle_mem_Ico (d₀ x : ℂ) : dirAngle d₀ x ∈ Set.Ico 0 (2 * Real.pi) := by
  dsimp only [dirAngle]
  split_ifs with h
  · exact ⟨h, (Complex.arg_le_pi _).trans_lt (by linarith [Real.pi_pos])⟩
  · have hlt := Complex.neg_pi_lt_arg (x / d₀)
    exact ⟨by linarith, by linarith [not_le.mp h]⟩

/-- Coercion of `dirAngle d₀ x` to `Real.Angle` equals `Complex.arg (x / d₀)`. -/
public theorem dirAngle_coe_angle (d₀ x : ℂ) :
    ((dirAngle d₀ x : ℝ) : Real.Angle) = (Complex.arg (x / d₀) : Real.Angle) := by
  dsimp only [dirAngle]
  split_ifs <;> simp [Real.Angle.coe_add]

/-- A real number in `(-2π, 2π)` whose `Real.Angle` coercion vanishes is `0`. -/
public theorem real_eq_zero_of_coe_angle_eq_zero {x : ℝ}
    (hcoe : (x : Real.Angle) = 0) (hlo : -(2 * Real.pi) < x) (hhi : x < 2 * Real.pi) :
    x = 0 := by
  rcases Real.Angle.coe_eq_zero_iff.mp hcoe with ⟨k, hk⟩
  have hmul : (k : ℝ) * (2 * Real.pi) = x := by rwa [zsmul_eq_mul] at hk
  have hk0 : k = 0 := by
    by_contra hne0
    rcases Int.lt_or_lt_of_ne hne0 with hkneg | hkpos
    · cast_nlinarith only [hkneg, hmul, hlo, Real.pi_pos]
    · cast_nlinarith only [hkpos, hmul, hhi, Real.pi_pos]
  subst k
  rw [Int.cast_zero, zero_mul] at hmul
  exact hmul.symm

/-- `dirAngle d₀ d₀ = 0` for nonzero `d₀`. -/
public theorem dirAngle_self {d₀ : ℂ} (hd : d₀ ≠ 0) : dirAngle d₀ d₀ = 0 := by
  simp [dirAngle, div_self hd]

/-- Positive real scaling leaves `dirAngle` invariant. -/
public theorem dirAngle_real_mul {d₀ x : ℂ} {r : ℝ} (hr : 0 < r) :
    dirAngle d₀ ((r : ℂ) * x) = dirAngle d₀ x := by
  rw [dirAngle, dirAngle, mul_div_assoc, Complex.arg_ofReal_mul hr _]

/-- When `0 ≤ zcross d₀ a`, `dirAngle d₀ a` equals the unoriented angle between `d₀` and `a`. -/
public theorem dirAngle_eq_angle_of_nonneg {d₀ a : ℂ} (hd : d₀ ≠ 0) (ha : a ≠ 0)
    (hc : 0 ≤ zcross d₀ a) :
    dirAngle d₀ a = InnerProductGeometry.angle d₀ a := by
  have him : 0 ≤ (a / d₀).im := by
    rw [zcross_div hd]
    exact div_nonneg hc (sq_nonneg _)
  have harg : 0 ≤ Complex.arg (a / d₀) := Complex.arg_nonneg_iff.mpr him
  rw [angle_eq_arg_div hd ha hc]
  simp [dirAngle, harg]

/-- Expresses `angle a b` as the counter-clockwise difference of `dirAngle d₀` when
`0 < zcross a b`. -/
public theorem angle_eq_dirAngle_sub {d₀ a b : ℂ} (hd : d₀ ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : 0 < zcross a b) :
    InnerProductGeometry.angle a b =
      if dirAngle d₀ a < dirAngle d₀ b then dirAngle d₀ b - dirAngle d₀ a
      else dirAngle d₀ b + 2 * Real.pi - dirAngle d₀ a := by
  have him_pos : 0 < (b / a).im := by
    rw [zcross_div ha]
    exact div_pos hc (sq_pos_iff.mpr (norm_ne_zero_iff.mpr ha))
  have harg_pos : 0 < Complex.arg (b / a) := by
    refine lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr him_pos.le) ?_
    intro h0
    have hzero := (Complex.arg_eq_zero_iff.mp h0.symm).2
    linarith
  have harg_lt : Complex.arg (b / a) < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr him_pos.ne')
  have hang : InnerProductGeometry.angle a b = Complex.arg (b / a) :=
    angle_eq_arg_div ha hb hc.le
  have hcoe : ((dirAngle d₀ b - dirAngle d₀ a : ℝ) : Real.Angle) =
      (Complex.arg (b / a) : Real.Angle) := by
    rw [Real.Angle.coe_sub, dirAngle_coe_angle, dirAngle_coe_angle,
      ← Complex.arg_div_coe_angle (div_ne_zero hb hd) (div_ne_zero ha hd),
      div_div_div_cancel_right₀ hd]
  have hne : dirAngle d₀ a ≠ dirAngle d₀ b := by
    intro heq
    have h0 : (Complex.arg (b / a) : Real.Angle) = 0 := by
      rw [← hcoe, heq, sub_self, Real.Angle.coe_zero]
    have harg0 := real_eq_zero_of_coe_angle_eq_zero h0 (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
    linarith
  have hma := dirAngle_mem_Ico d₀ a
  have hmb := dirAngle_mem_Ico d₀ b
  rw [hang]
  split_ifs with hlt
  · have hmod : (((dirAngle d₀ b - dirAngle d₀ a) - Complex.arg (b / a) : ℝ) : Real.Angle) = 0 := by
      rw [Real.Angle.coe_sub, hcoe, sub_self]
    have hx := real_eq_zero_of_coe_angle_eq_zero hmod
      (by linarith [hma.2, hmb.1, Real.pi_pos]) (by linarith [hma.1, hmb.2, Real.pi_pos])
    linarith
  · have hgt : dirAngle d₀ b < dirAngle d₀ a := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
    have hshift : dirAngle d₀ b + 2 * Real.pi - dirAngle d₀ a =
        (dirAngle d₀ b - dirAngle d₀ a) + 2 * Real.pi := by ring
    have hmod :
        (((dirAngle d₀ b + 2 * Real.pi - dirAngle d₀ a) - Complex.arg (b / a) : ℝ) : Real.Angle) =
          0 := by
      rw [Real.Angle.coe_sub, hshift, Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero, hcoe,
        sub_self]
    have hx := real_eq_zero_of_coe_angle_eq_zero hmod
      (by linarith [hma.2, hmb.1, Real.pi_pos]) (by linarith [hma.1, hmb.2, Real.pi_pos])
    linarith

/-- Cyclic sum of consecutive angles around strictly increasing rays equals `2π`. -/
public theorem telescoping_cycle_angle_sum {d : ℕ} (hd3 : 3 ≤ d) (d₀ : ℂ) (hd₀ : d₀ ≠ 0)
    (xs : Fin d → ℂ) (hne : ∀ i, xs i ≠ 0)
    (hmono : ∀ i j : Fin d, i < j → dirAngle d₀ (xs i) < dirAngle d₀ (xs j))
    (hc : ∀ i : Fin d, 0 < zcross (xs i) (xs ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩)) :
    ∑ i : Fin d,
        InnerProductGeometry.angle (xs i) (xs ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩) =
      2 * Real.pi := by
  have hd_pos : 0 < d := by omega
  let nextIdx : Fin d → Fin d := fun i => ⟨(i.val + 1) % d, Nat.mod_lt _ hd_pos⟩
  let g : ℕ → ℝ := fun j =>
    if hj : j < d then dirAngle d₀ (xs ⟨j, hj⟩) else dirAngle d₀ (xs ⟨0, hd_pos⟩)
  -- Express each step angle as a telescoping difference plus `2π` on the wrap-around edge.
  have hterm (i : Fin d) :
      InnerProductGeometry.angle (xs i) (xs (nextIdx i)) =
        (g (i.val + 1) - g i.val) + if i.val + 1 = d then 2 * Real.pi else 0 := by
    rw [angle_eq_dirAngle_sub hd₀ (hne i) (hne (nextIdx i)) (hc i)]
    by_cases hlt : i.val + 1 < d
    · have hmod : nextIdx i = ⟨i.val + 1, hlt⟩ := by
        ext
        dsimp [nextIdx]
        exact Nat.mod_eq_of_lt hlt
      have hcmp : dirAngle d₀ (xs i) < dirAngle d₀ (xs (nextIdx i)) :=
        hmono i (nextIdx i) (by
          rw [hmod, Fin.lt_def]
          exact Nat.lt_succ_self i.val)
      rw [ite_eq_left hcmp, ite_eq_right (by omega)]
      simp only [g, dite_eq_left i.isLt, dite_eq_left hlt, hmod, Fin.eta, add_zero]
    · have heq : i.val + 1 = d := by omega
      have hnext0 : nextIdx i = ⟨0, hd_pos⟩ := by
        ext
        dsimp [nextIdx]
        simp [heq]
      have h0lt : (⟨0, hd_pos⟩ : Fin d) < i := by
        rw [Fin.lt_def]
        dsimp only
        omega
      have hnot : ¬ dirAngle d₀ (xs i) < dirAngle d₀ (xs (nextIdx i)) := by
        rw [hnext0]
        exact (hmono ⟨0, hd_pos⟩ i h0lt).not_gt
      rw [ite_eq_right hnot, ite_eq_left heq, hnext0]
      simp only [g, dite_eq_left i.isLt, dite_eq_right (by omega : ¬ i.val + 1 < d), Fin.eta]
      ring
  have hpi : ∑ j ∈ Finset.range d, (if j + 1 = d then 2 * Real.pi else 0) = 2 * Real.pi := by
    rw [Finset.sum_eq_single (d - 1)]
    · rw [ite_eq_left (by omega)]
    · intro b _ hbne
      exact ite_eq_right (by omega)
    · intro hmem
      exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
  calc
    ∑ i : Fin d, InnerProductGeometry.angle (xs i) (xs (nextIdx i))
        = ∑ i : Fin d, ((g (i.val + 1) - g i.val) + if i.val + 1 = d then 2 * Real.pi else 0) :=
          Finset.sum_congr rfl fun i _ => hterm i
    _ = (∑ j ∈ Finset.range d, (g (j + 1) - g j)) +
          ∑ j ∈ Finset.range d, (if j + 1 = d then 2 * Real.pi else 0) := by
          rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (fun j => g (j + 1) - g j) d,
            Fin.sum_univ_eq_sum_range (fun j => if j + 1 = d then 2 * Real.pi else 0) d]
    _ = (g d - g 0) + 2 * Real.pi := by
          rw [Finset.sum_range_sub g d, hpi]
    _ = 2 * Real.pi := by
          dsimp only [g]
          rw [dite_eq_right (lt_irrefl d), dite_eq_left hd_pos]
          ring

/-- Sum of consecutive angles along an arc of strictly increasing rays in a half-plane equals the
total angle from the first ray to the last. -/
public theorem telescoping_arc_angle_sum {m : ℕ} (xs : Fin (m + 1) → ℂ)
    (hne : ∀ i, xs i ≠ 0)
    (hmono : ∀ i j : Fin (m + 1), i < j → dirAngle (xs 0) (xs i) < dirAngle (xs 0) (xs j))
    (hc : ∀ j : Fin m, 0 < zcross (xs j.castSucc) (xs j.succ))
    (hend : 0 ≤ zcross (xs 0) (xs (Fin.last m))) :
    ∑ j : Fin m, InnerProductGeometry.angle (xs j.castSucc) (xs j.succ) =
      InnerProductGeometry.angle (xs 0) (xs (Fin.last m)) := by
  let d₀ := xs 0
  have hd₀ : d₀ ≠ 0 := hne 0
  let g : ℕ → ℝ := fun k =>
    if hk : k ≤ m then dirAngle d₀ (xs ⟨k, Nat.lt_succ_of_le hk⟩) else 0
  have hterm (j : Fin m) :
      InnerProductGeometry.angle (xs j.castSucc) (xs j.succ) = g (j.val + 1) - g j.val := by
    rw [angle_eq_dirAngle_sub hd₀ (hne j.castSucc) (hne j.succ) (hc j)]
    have hcmp : dirAngle d₀ (xs j.castSucc) < dirAngle d₀ (xs j.succ) :=
      hmono j.castSucc j.succ Fin.castSucc_lt_succ
    rw [ite_eq_left hcmp]
    have h1 : j.val ≤ m := j.isLt.le
    have h2 : j.val + 1 ≤ m := j.isLt
    dsimp only [g]
    rw [dite_eq_left h1, dite_eq_left h2]
    rfl
  have hsum :
      ∑ j : Fin m, InnerProductGeometry.angle (xs j.castSucc) (xs j.succ) =
        dirAngle d₀ (xs (Fin.last m)) - dirAngle d₀ d₀ := by
    calc
      ∑ j : Fin m, InnerProductGeometry.angle (xs j.castSucc) (xs j.succ)
          = ∑ j : Fin m, (g (j.val + 1) - g j.val) := Finset.sum_congr rfl fun j _ => hterm j
      _ = ∑ k ∈ Finset.range m, (g (k + 1) - g k) :=
          Fin.sum_univ_eq_sum_range (fun k => g (k + 1) - g k) m
      _ = g m - g 0 := Finset.sum_range_sub g m
      _ = dirAngle d₀ (xs (Fin.last m)) - dirAngle d₀ d₀ := by
          dsimp only [g]
          rw [dite_eq_left (le_refl m), dite_eq_left (Nat.zero_le m)]
          rfl
  have hdir0 : dirAngle d₀ d₀ = 0 := dirAngle_self hd₀
  have hdirEnd :
      dirAngle d₀ (xs (Fin.last m)) = InnerProductGeometry.angle d₀ (xs (Fin.last m)) :=
    dirAngle_eq_angle_of_nonneg hd₀ (hne (Fin.last m)) hend
  rw [hsum, hdir0, hdirEnd, sub_zero]

private theorem im_div_eq_norm_mul_sin_sub_dirAngle {d₀ a b : ℂ} (hd : d₀ ≠ 0) (ha : a ≠ 0)
    (hb : b ≠ 0) (hba : dirAngle d₀ a ≤ dirAngle d₀ b)
    (hdiff : dirAngle d₀ b - dirAngle d₀ a ≤ Real.pi) :
    (b / a).im = ‖b / a‖ * Real.sin (dirAngle d₀ b - dirAngle d₀ a) := by
  set δ := dirAngle d₀ b - dirAngle d₀ a
  have hcoe : (δ : Real.Angle) = (Complex.arg (b / a) : Real.Angle) := by
    rw [Real.Angle.coe_sub, dirAngle_coe_angle, dirAngle_coe_angle,
      ← Complex.arg_div_coe_angle (div_ne_zero hb hd) (div_ne_zero ha hd),
      div_div_div_cancel_right₀ hd]
  have hmod : ((Complex.arg (b / a) - δ : ℝ) : Real.Angle) = 0 := by
    rw [Real.Angle.coe_sub, hcoe, sub_self]
  have harg_eq : Complex.arg (b / a) = δ := by
    have hgt := Complex.neg_pi_lt_arg (b / a)
    have hle := Complex.arg_le_pi (b / a)
    have hδ0 : 0 ≤ δ := sub_nonneg.mpr hba
    have hx := real_eq_zero_of_coe_angle_eq_zero hmod
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    linarith
  rw [← harg_eq, Complex.sin_arg]
  have hnb : ‖b / a‖ ≠ 0 := norm_ne_zero_iff.mpr (div_ne_zero hb ha)
  field_simp

/-- If `0 ≤ dirAngle d₀ a ≤ dirAngle d₀ b ≤ π`, then `0 ≤ zcross a b`. -/
public theorem zcross_nonneg_of_dirAngle_le {d₀ a b : ℂ} (hd : d₀ ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hba : dirAngle d₀ a ≤ dirAngle d₀ b) (hbp : dirAngle d₀ b ≤ Real.pi) :
    0 ≤ zcross a b := by
  have hla := (dirAngle_mem_Ico d₀ a).1
  have hδ0 : 0 ≤ dirAngle d₀ b - dirAngle d₀ a := sub_nonneg.mpr hba
  have hδp : dirAngle d₀ b - dirAngle d₀ a ≤ Real.pi := by linarith
  have him := im_div_eq_norm_mul_sin_sub_dirAngle hd ha hb hba hδp
  have hsin : 0 ≤ Real.sin (dirAngle d₀ b - dirAngle d₀ a) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hδ0 hδp
  have hmul := mul_nonneg (norm_nonneg (b / a)) hsin
  rw [← him, zcross_div ha] at hmul
  have ha2 : 0 ≤ ‖a‖ ^ 2 := sq_nonneg _
  exact (div_nonneg_iff.mp hmul).elim (fun h => h.1) fun ⟨_, h2⟩ => by
    have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
    exact False.elim (hna (sq_eq_zero_iff.mp (le_antisymm h2 ha2)))

/-- If `dirAngle d₀ a < dirAngle d₀ b` and their difference is `< π`, then `0 < zcross a b`. -/
public theorem zcross_pos_of_dirAngle_lt {d₀ a b : ℂ} (hd : d₀ ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hba : dirAngle d₀ a < dirAngle d₀ b) (hdiff : dirAngle d₀ b - dirAngle d₀ a < Real.pi) :
    0 < zcross a b := by
  have hδ0 : 0 < dirAngle d₀ b - dirAngle d₀ a := sub_pos.mpr hba
  have him := im_div_eq_norm_mul_sin_sub_dirAngle hd ha hb hba.le hdiff.le
  have hsin : 0 < Real.sin (dirAngle d₀ b - dirAngle d₀ a) :=
    Real.sin_pos_of_pos_of_lt_pi hδ0 hdiff
  have hmul := mul_pos (norm_pos_iff.mpr (div_ne_zero hb ha)) hsin
  rw [← him, zcross_div ha] at hmul
  have ha2 : 0 < ‖a‖ ^ 2 := sq_pos_iff.mpr (norm_ne_zero_iff.mpr ha)
  exact (div_pos_iff.mp hmul).elim (fun h => h.1) fun ⟨_, h2⟩ => False.elim (ha2.not_gt h2)

/-- When `dirAngle d₀ a < π` and `0 ≤ zcross a b`, we have `dirAngle d₀ a ≤ dirAngle d₀ b`. -/
public theorem dirAngle_le_of_zcross_nonneg {d₀ a b : ℂ} (hd : d₀ ≠ 0) (ha : a ≠ 0)
    (hb : b ≠ 0) (ha_lt : dirAngle d₀ a < Real.pi)
    (hc : 0 ≤ zcross a b) : dirAngle d₀ a ≤ dirAngle d₀ b := by
  by_contra hlt
  have hgt : dirAngle d₀ b < dirAngle d₀ a := not_le.mp hlt
  have hpos := zcross_pos_of_dirAngle_lt hd hb ha hgt
    (by linarith [(dirAngle_mem_Ico d₀ b).1, ha_lt])
  have hneg : zcross b a = -zcross a b := zcross_antisymm a b
  linarith

/-- When `dirAngle d₀ a ≤ π` and `0 < zcross a b`, we have `dirAngle d₀ a < dirAngle d₀ b`. -/
public theorem dirAngle_lt_of_zcross_pos {d₀ a b : ℂ} (hd : d₀ ≠ 0) (ha : a ≠ 0)
    (hb : b ≠ 0) (ha_le : dirAngle d₀ a ≤ Real.pi)
    (hc : 0 < zcross a b) : dirAngle d₀ a < dirAngle d₀ b := by
  by_contra hlt
  have hle : dirAngle d₀ b ≤ dirAngle d₀ a := not_lt.mp hlt
  have hpos := zcross_nonneg_of_dirAngle_le hd hb ha hle ha_le
  have hneg : zcross b a = -zcross a b := zcross_antisymm a b
  linarith

/-- Two nonzero complex vectors with the same `dirAngle` are positive real multiples of one
another. -/
public theorem exists_pos_scale_of_dirAngle_eq {d₀ d u : ℂ} (hd₀ : d₀ ≠ 0) (hd : d ≠ 0)
    (hu : u ≠ 0) (heq : dirAngle d₀ u = dirAngle d₀ d) :
    ∃ r : ℝ, 0 < r ∧ u = (r : ℂ) * d := by
  have hcoe : (Complex.arg (u / d) : Real.Angle) = 0 := by
    rw [← div_div_div_cancel_right₀ hd₀ u d,
      Complex.arg_div_coe_angle (div_ne_zero hu hd₀) (div_ne_zero hd hd₀),
      ← dirAngle_coe_angle, ← dirAngle_coe_angle, heq, sub_self]
  have harg : Complex.arg (u / d) = 0 := real_eq_zero_of_coe_angle_eq_zero hcoe
    (by linarith [Complex.neg_pi_lt_arg (u / d), Real.pi_pos])
    (by linarith [Complex.arg_le_pi (u / d), Real.pi_pos])
  refine ⟨‖u / d‖, norm_pos_iff.mpr (div_ne_zero hu hd), ?_⟩
  have h := Complex.norm_mul_exp_arg_mul_I (u / d)
  rw [harg, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at h
  rw [h, div_mul_cancel₀ _ hd]

/-- Equal `dirAngle` implies `zcross u w = 0`. -/
public theorem zcross_eq_zero_of_dirAngle_eq {d₀ u w : ℂ} (hd0 : d₀ ≠ 0) (hu : u ≠ 0)
    (hw : w ≠ 0) (heq : dirAngle d₀ u = dirAngle d₀ w) :
    zcross u w = 0 := by
  obtain ⟨r, _, rfl⟩ := exists_pos_scale_of_dirAngle_eq hd0 hw hu heq
  rw [zcross_real_mul_left, zcross_self, mul_zero]

/-- Wrap-around version of `zcross_pos_of_dirAngle_lt` when `b` wraps past `2π` after `a`. -/
public theorem zcross_pos_of_dirAngle_wrap {d₀ a b : ℂ} (hd₀ : d₀ ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hba : dirAngle d₀ b < dirAngle d₀ a)
    (hwrap : dirAngle d₀ b + 2 * Real.pi - dirAngle d₀ a < Real.pi) :
    0 < zcross a b := by
  have ha_ico := dirAngle_mem_Ico d₀ a
  have hb_ico := dirAngle_mem_Ico d₀ b
  have hpi_lt : Real.pi < dirAngle d₀ a := by linarith [hb_ico.1]
  have hzc_ad : 0 < zcross a d₀ := by
    have hle : ¬ 0 ≤ zcross d₀ a := by
      intro hnn
      have heq := dirAngle_eq_angle_of_nonneg hd₀ ha hnn
      linarith [InnerProductGeometry.angle_le_pi d₀ a]
    have hlt : zcross d₀ a < 0 := lt_of_not_ge hle
    have hid : zcross a d₀ = -zcross d₀ a := zcross_antisymm d₀ a
    linarith
  rcases eq_or_lt_of_le hb_ico.1 with hb0 | hb_pos
  · rcases exists_pos_scale_of_dirAngle_eq hd₀ hd₀ hb (by rw [dirAngle_self hd₀, ← hb0]) with
      ⟨r, hr, hbr⟩
    rw [hbr, zcross_real_mul_right]
    exact mul_pos hr hzc_ad
  · have hang_ad : InnerProductGeometry.angle a d₀ = 2 * Real.pi - dirAngle d₀ a := by
      rw [angle_eq_dirAngle_sub hd₀ ha hd₀ hzc_ad]
      have h0d : dirAngle d₀ d₀ = 0 := dirAngle_self hd₀
      split_ifs with hlt
      · linarith
      · rw [h0d]
        ring
    have hang_da : InnerProductGeometry.angle d₀ a = 2 * Real.pi - dirAngle d₀ a := by
      rw [InnerProductGeometry.angle_comm]
      exact hang_ad
    have hzc_neg : 0 < zcross d₀ (-a) := by
      rw [zcross_neg_right, ← zcross_antisymm]
      exact hzc_ad
    have hda_neg : dirAngle d₀ (-a) = dirAngle d₀ a - Real.pi := by
      rw [dirAngle_eq_angle_of_nonneg hd₀ (neg_ne_zero.mpr ha) hzc_neg.le,
        InnerProductGeometry.angle_neg_right, hang_da]
      ring
    have hdiff_lt : dirAngle d₀ (-a) - dirAngle d₀ b < Real.pi := by
      linarith [ha_ico.2]
    have hzc_bna : 0 < zcross b (-a) :=
      zcross_pos_of_dirAngle_lt hd₀ hb (neg_ne_zero.mpr ha) (by linarith) hdiff_lt
    have hid : zcross a b = zcross b (-a) := by
      rw [zcross_neg_right, zcross_antisymm]
    linarith

/-- Angle additivity for three counter-clockwise rays `a, b, c` inside a single half-plane. -/
public theorem angle_add_angle_eq_of_nonneg_zcross {a b c : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : 0 ≤ zcross a b) (hbc : 0 ≤ zcross b c) (hac : 0 ≤ zcross a c)
    (hle : InnerProductGeometry.angle a b ≤ InnerProductGeometry.angle a c) :
    InnerProductGeometry.angle a b + InnerProductGeometry.angle b c =
      InnerProductGeometry.angle a c := by
  have hab_arg := angle_eq_arg_div ha hb hab
  have hbc_arg := angle_eq_arg_div hb hc hbc
  have hac_arg := angle_eq_arg_div ha hc hac
  have hdiv_mul : (b / a) * (c / b) = c / a := by field_simp [hb]
  have hcoe :
      ((InnerProductGeometry.angle a b + InnerProductGeometry.angle b c -
        InnerProductGeometry.angle a c : ℝ) : Real.Angle) = 0 := by
    rw [Real.Angle.coe_sub, Real.Angle.coe_add, hab_arg, hbc_arg, hac_arg,
      ← Complex.arg_mul_coe_angle (div_ne_zero hb ha) (div_ne_zero hc hb), hdiv_mul, sub_self]
  have h01 := InnerProductGeometry.angle_nonneg a b
  have h02 := InnerProductGeometry.angle_nonneg b c
  have h12 := InnerProductGeometry.angle_le_pi b c
  have h13 := InnerProductGeometry.angle_le_pi a c
  have hx := real_eq_zero_of_coe_angle_eq_zero hcoe
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  linarith

/-- Two complex numbers with the same `Complex.arg` differ by the positive real ratio of their
norms. -/
public theorem complex_eq_scale_of_arg_eq {a b : ℂ} (ha : a ≠ 0)
    (harg : Complex.arg a = Complex.arg b) :
    b = ((‖b‖ / ‖a‖ : ℝ) : ℂ) * a := by
  have ha_norm : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha)
  have h1 : (‖a‖ : ℂ) * Complex.exp (Complex.arg b * Complex.I) = a :=
    harg ▸ Complex.norm_mul_exp_arg_mul_I a
  have h2 : (‖b‖ : ℂ) * Complex.exp (Complex.arg b * Complex.I) = b :=
    Complex.norm_mul_exp_arg_mul_I b
  have heq : ((‖b‖ / ‖a‖ : ℝ) : ℂ) * ((‖a‖ : ℂ) * Complex.exp (Complex.arg b * Complex.I)) =
      (‖b‖ : ℂ) * Complex.exp (Complex.arg b * Complex.I) := by
    push_cast
    rw [← mul_assoc, div_mul_cancel₀ _ ha_norm]
  rw [h1, h2] at heq
  exact heq.symm

/-! ### Complex open segments -/

/-- Open straight-line segment between two points `a, b : ℂ`. -/
@[expose] public def openSegC (a b : ℂ) : Set ℂ :=
  { q | ∃ t : ℝ, 0 < t ∧ t < 1 ∧ q = ((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b }

/-- Parametric membership characterization of `openSegC`. -/
public theorem mem_openSegC_iff {a b q : ℂ} :
    q ∈ openSegC a b ↔
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧ q = ((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b :=
  Iff.rfl

/-- Symmetry of `openSegC`. -/
public theorem openSegC_symm (a b : ℂ) : openSegC a b = openSegC b a := by
  ext q
  simp only [mem_openSegC_iff]
  constructor <;>
  · rintro ⟨t, ht0, ht1, rfl⟩
    refine ⟨1 - t, by linarith only [ht1], by linarith only [ht0], ?_⟩
    push_cast
    ring

/-- Equivalence between `openSegC` in `ℂ` and Mathlib's `openSegment ℝ` in `ℝ × ℝ`. -/
public theorem mem_openSegC_iff_openSegment (a b q : ℂ) :
    q ∈ openSegC a b ↔ (q.re, q.im) ∈ openSegment ℝ (a.re, a.im) (b.re, b.im) := by
  simp only [mem_openSegC_iff, mem_openSegment_prod_iff]
  constructor <;> rintro ⟨t, ht0, ht1, hq⟩ <;> refine ⟨t, ht0, ht1, ?_⟩
  · ext
    · simp only [hq, Complex.add_re, Complex.re_ofReal_mul]
    · simp only [hq, Complex.add_im, Complex.im_ofReal_mul]
  · apply Complex.ext
    · simpa only [Complex.add_re, Complex.re_ofReal_mul] using congrArg Prod.fst hq
    · simpa only [Complex.add_im, Complex.im_ofReal_mul] using congrArg Prod.snd hq

/-- Vertex-position bridge between `openSegC` and `openSegment ℝ`. -/
public theorem zpos_mem_openSegC_iff {V : Type*} (pos : V → ℝ × ℝ) (a b q : V) :
    zpos pos q ∈ openSegC (zpos pos a) (zpos pos b) ↔ pos q ∈ openSegment ℝ (pos a) (pos b) :=
  mem_openSegC_iff_openSegment (zpos pos a) (zpos pos b) (zpos pos q)

/-- The left endpoint of a nondegenerate segment does not lie in its interior. -/
public theorem left_notMem_openSegC {a b : ℂ} (hab : a ≠ b) : a ∉ openSegC a b := fun h =>
  hab <| by
    have h' := left_mem_openSegment_iff.mp ((mem_openSegC_iff_openSegment a b a).mp h)
    exact Complex.ext (congrArg Prod.fst h') (congrArg Prod.snd h')

/-- Sub-segment from `a` to an interior point `x ∈ openSegC a b` stays inside `openSegC a b`. -/
public theorem openSegC_left_sub {a b x : ℂ} (hx : x ∈ openSegC a b) :
    openSegC a x ⊆ openSegC a b := by
  rcases hx with ⟨tx, htx0, htx1, rfl⟩
  rintro q ⟨s, hs0, hs1, rfl⟩
  refine ⟨s * tx, mul_pos hs0 htx0, by nlinarith only [hs0, hs1, htx0, htx1], ?_⟩
  push_cast
  ring

/-- Any point on `openSegC a b` is collinear with `a` and `b`. -/
public theorem zcross_of_mem_openSegC {a b q : ℂ} (hq : q ∈ openSegC a b) :
    zcross (b - a) (q - a) = 0 := by
  rcases hq with ⟨t, _, _, rfl⟩
  have hsub : (((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b) - a = (t : ℂ) * (b - a) := by
    push_cast
    ring
  rw [hsub, zcross_real_mul_right, zcross_self, mul_zero]

/-- No vertex lies on the complex open segment of an edge of `D`. -/
public theorem zpos_notMem_openSegC_of_adj {V : Type*} {H : SimpleGraph V}
    (D : StraightLineDrawing V H) {c d : V} (hcd : H.Adj c d) (z : V) :
    zpos D.pos z ∉ openSegC (zpos D.pos c) (zpos D.pos d) :=
  fun h => D.no_vertex_on_edge c d z hcd ((zpos_mem_openSegC_iff D.pos c d z).mp h)

/-- No point on the open segment of an edge equals any vertex position. -/
public theorem not_eq_zpos_of_mem_openSegC {V : Type*} {H : SimpleGraph V}
    (D : StraightLineDrawing V H) {c d : V} (hcd : H.Adj c d) {r : ℂ}
    (hr : r ∈ openSegC (zpos D.pos c) (zpos D.pos d)) (z : V) : r ≠ zpos D.pos z :=
  fun hz => zpos_notMem_openSegC_of_adj D hcd z (hz ▸ hr)

/-- Midpoint of two points `a, b : ℂ`. -/
public noncomputable abbrev midC (a b : ℂ) : ℂ :=
  ((1 / 2 : ℝ) : ℂ) * a + ((1 / 2 : ℝ) : ℂ) * b

/-- The midpoint of `(a, b)` lies in `openSegC a b`. -/
public theorem midC_mem_openSegC (a b : ℂ) : midC a b ∈ openSegC a b := by
  refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
  dsimp only [midC]
  push_cast
  ring

/-- The midpoint of an edge in `D` does not coincide with any vertex. -/
public theorem midC_ne_zpos {V : Type*} {H : SimpleGraph V} (D : StraightLineDrawing V H)
    {u v : V} (huv : H.Adj u v) (z : V) :
    ((1 / 2 : ℝ) : ℂ) * zpos D.pos u + ((1 / 2 : ℝ) : ℂ) * zpos D.pos v ≠ zpos D.pos z :=
  not_eq_zpos_of_mem_openSegC D huv (midC_mem_openSegC (zpos D.pos u) (zpos D.pos v)) z

/-- Signed area scaling from `(u, v)` to `(u, midpoint(u, v))`. -/
public theorem zcross_mid_left (u v x : ℂ) :
    zcross ((((1 / 2 : ℝ) : ℂ) * u + ((1 / 2 : ℝ) : ℂ) * v) - u) (x - u) =
      (1 / 2 : ℝ) * zcross (v - u) (x - u) := by
  have h : (((1 / 2 : ℝ) : ℂ) * u + ((1 / 2 : ℝ) : ℂ) * v) - u = ((1 / 2 : ℝ) : ℂ) * (v - u) := by
    push_cast
    ring
  rw [h, zcross_real_mul_left]

/-- Signed area scaling from `(u, v)` to `(midpoint(u, v), v)`. -/
public theorem zcross_mid_right (u v x : ℂ) :
    zcross (v - (((1 / 2 : ℝ) : ℂ) * u + ((1 / 2 : ℝ) : ℂ) * v))
      (x - (((1 / 2 : ℝ) : ℂ) * u + ((1 / 2 : ℝ) : ℂ) * v)) =
      (1 / 2 : ℝ) * zcross (v - u) (x - u) := by
  have h1 : v - (((1 / 2 : ℝ) : ℂ) * u + ((1 / 2 : ℝ) : ℂ) * v) =
      ((1 / 2 : ℝ) : ℂ) * (v - u) := by
    push_cast
    ring
  have h2 : x - (((1 / 2 : ℝ) : ℂ) * u + ((1 / 2 : ℝ) : ℂ) * v) =
      (x - u) - ((1 / 2 : ℝ) : ℂ) * (v - u) := by
    push_cast
    ring
  rw [h1, h2, zcross_real_mul_left, zcross_sub_right, zcross_real_mul_right, zcross_self, mul_zero,
    sub_zero]

/-- The midpoint of `(u, v)` is collinear with `u` and `v`. -/
public theorem zcross_mid_zero (u v : ℂ) :
    zcross (v - u) ((((1 / 2 : ℝ) : ℂ) * u + ((1 / 2 : ℝ) : ℂ) * v) - u) = 0 :=
  zcross_of_mem_openSegC (midC_mem_openSegC u v)

/-- Non-disjoint real open segments witness a common point in `openSegC`. -/
public theorem exists_mem_openSegC_of_not_disjoint {V : Type*} {H : SimpleGraph V}
    (D : StraightLineDrawing V H) {a b c d : V}
    (hnd : ¬ Disjoint (openSegment ℝ (D.pos a) (D.pos b)) (openSegment ℝ (D.pos c) (D.pos d))) :
    ∃ q : ℂ, q ∈ openSegC (zpos D.pos a) (zpos D.pos b) ∧
      q ∈ openSegC (zpos D.pos c) (zpos D.pos d) := by
  rcases Set.not_disjoint_iff.mp hnd with ⟨q_raw, hq1, hq2⟩
  exact ⟨⟨q_raw.1, q_raw.2⟩, (mem_openSegC_iff_openSegment _ _ _).mpr hq1,
    (mem_openSegC_iff_openSegment _ _ _).mpr hq2⟩

/-- Orient an undirected edge `x ~ y` so the endpoint satisfying `P` comes first. -/
public theorem exists_oriented_edge_of_or {V : Type*} {H : SimpleGraph V} {p : V → ℂ}
    {P : V → Prop} {x y : V} {r : ℂ} (hor : P x ∨ P y) (hxy : H.Adj x y)
    (hr : r ∈ openSegC (p x) (p y)) :
    ∃ c d : V, P c ∧ H.Adj c d ∧ r ∈ openSegC (p c) (p d) :=
  hor.elim (fun hx => ⟨x, y, hx, hxy, hr⟩)
    (fun hy => ⟨y, x, hy, hxy.symm, openSegC_symm (p x) (p y) ▸ hr⟩)

/-- Complex-coordinate version of `mem_openSegment_or_of_collinear_inter`. -/
public theorem mem_openSegC_or_of_collinear_inter {a b c d : ℂ}
    (hab : a ≠ b) (hcd : c ≠ d)
    (hne : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)))
    (hc : zcross (b - a) (c - a) = 0)
    (hd : zcross (b - a) (d - a) = 0)
    (hq : (openSegC a b ∩ openSegC c d).Nonempty) :
    c ∈ openSegC a b ∨ d ∈ openSegC a b ∨ a ∈ openSegC c d ∨ b ∈ openSegC c d := by
  have h1 : (a.re, a.im) ≠ (b.re, b.im) :=
    fun h => hab (Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  have h2 : (c.re, c.im) ≠ (d.re, d.im) :=
    fun h => hcd (Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  have h3 : ¬ (((a.re, a.im) = (c.re, c.im) ∧ (b.re, b.im) = (d.re, d.im)) ∨
      ((a.re, a.im) = (d.re, d.im) ∧ (b.re, b.im) = (c.re, c.im))) := by
    rintro (⟨hac, hbd⟩ | ⟨had, hbc⟩)
    · exact hne (Or.inl ⟨Complex.ext (congrArg Prod.fst hac) (congrArg Prod.snd hac),
        Complex.ext (congrArg Prod.fst hbd) (congrArg Prod.snd hbd)⟩)
    · exact hne (Or.inr ⟨Complex.ext (congrArg Prod.fst had) (congrArg Prod.snd had),
        Complex.ext (congrArg Prod.fst hbc) (congrArg Prod.snd hbc)⟩)
  have hc1 : cross2 (sub2 (b.re, b.im) (a.re, a.im)) (sub2 (c.re, c.im) (a.re, a.im)) = 0 := by
    simpa [cross2, sub2, zcross] using hc
  have hc2 : cross2 (sub2 (b.re, b.im) (a.re, a.im)) (sub2 (d.re, d.im) (a.re, a.im)) = 0 := by
    simpa [cross2, sub2, zcross] using hd
  have hq2 :
      (openSegment ℝ (a.re, a.im) (b.re, b.im) ∩
        openSegment ℝ (c.re, c.im) (d.re, d.im)).Nonempty := by
    rcases hq with ⟨q, hqa, hqc⟩
    exact ⟨(q.re, q.im), (mem_openSegC_iff_openSegment a b q).mp hqa,
      (mem_openSegC_iff_openSegment c d q).mp hqc⟩
  rcases mem_openSegment_or_of_collinear_inter h1 h2 h3 hc1 hc2 hq2 with h | h | h | h
  · exact Or.inr (Or.inr (Or.inl ((mem_openSegC_iff_openSegment c d a).mpr h)))
  · exact Or.inr (Or.inr (Or.inr ((mem_openSegC_iff_openSegment c d b).mpr h)))
  · exact Or.inl ((mem_openSegC_iff_openSegment a b c).mpr h)
  · exact Or.inr (Or.inl ((mem_openSegC_iff_openSegment a b d).mpr h))

/-- Distinct neighbors of `u` in a straight-line drawing have distinct directional angles from
`u`. -/
public theorem neighbor_dirAngle_inj {V : Type*} {H : SimpleGraph V}
    (D : StraightLineDrawing V H) {u x y : V} {d₀ : ℂ} (hd₀ : d₀ ≠ 0)
    (hx : H.Adj u x) (hy : H.Adj u y)
    (heq : dirAngle d₀ (zpos D.pos x - zpos D.pos u) =
      dirAngle d₀ (zpos D.pos y - zpos D.pos u)) :
    x = y := by
  let p := zpos D.pos
  have hp_inj := zpos_inj D.inj
  have hvx : p x - p u ≠ 0 := sub_ne_zero.mpr (fun h => hx.ne' (hp_inj h))
  have hvy : p y - p u ≠ 0 := sub_ne_zero.mpr (fun h => hy.ne' (hp_inj h))
  have hcoe : ((Complex.arg ((p x - p u) / d₀) -
      Complex.arg ((p y - p u) / d₀) : ℝ) : Real.Angle) = 0 := by
    rw [Real.Angle.coe_sub, ← dirAngle_coe_angle, ← dirAngle_coe_angle, heq, sub_self]
  have hxgt := Complex.neg_pi_lt_arg ((p x - p u) / d₀)
  have hxle := Complex.arg_le_pi ((p x - p u) / d₀)
  have hygt := Complex.neg_pi_lt_arg ((p y - p u) / d₀)
  have hyle := Complex.arg_le_pi ((p y - p u) / d₀)
  have harg : Complex.arg ((p x - p u) / d₀) = Complex.arg ((p y - p u) / d₀) := by
    have hz := real_eq_zero_of_coe_angle_eq_zero hcoe (by linarith) (by linarith)
    linarith
  let r := ‖(p y - p u) / d₀‖ / ‖(p x - p u) / d₀‖
  have hr : 0 < r := div_pos
    (norm_pos_iff.mpr (div_ne_zero hvy hd₀))
    (norm_pos_iff.mpr (div_ne_zero hvx hd₀))
  have hvec : p y - p u = (r : ℂ) * (p x - p u) := by
    have hdiv := complex_eq_scale_of_arg_eq (div_ne_zero hvx hd₀) harg
    calc p y - p u = ((p y - p u) / d₀) * d₀ := by field_simp [hd₀]
      _ = ((r : ℂ) * ((p x - p u) / d₀)) * d₀ := by rw [hdiv]
      _ = (r : ℂ) * (p x - p u) := by field_simp [hd₀]
  rcases lt_trichotomy r 1 with hrlt | hreq | hrgt
  · have hy_seg : p y ∈ openSegC (p u) (p x) := by
      refine ⟨r, hr, hrlt, ?_⟩
      have hpy : p y = p u + (r : ℂ) * (p x - p u) := by linear_combination hvec
      rw [hpy]
      push_cast
      ring
    exact False.elim
      (D.no_vertex_on_edge u x y hx ((zpos_mem_openSegC_iff D.pos u x y).mp hy_seg))
  · have hpxy : p y = p x := by
      have hsub : p y - p u = p x - p u := by rw [hvec, hreq, Complex.ofReal_one, one_mul]
      exact sub_left_inj.mp hsub
    exact (hp_inj hpxy).symm
  · have hinv0 : 0 < 1 / r := div_pos zero_lt_one hr
    have hinv1 : 1 / r < 1 := (div_lt_one hr).mpr hrgt
    have hx_seg : p x ∈ openSegC (p u) (p y) := by
      refine ⟨1 / r, hinv0, hinv1, ?_⟩
      have hsub : p x - p u = ((1 / r : ℝ) : ℂ) * (p y - p u) := by
        rw [hvec]
        push_cast
        field_simp [hr.ne']
      have hpx : p x = p u + ((1 / r : ℝ) : ℂ) * (p y - p u) := by linear_combination hsub
      rw [hpx]
      push_cast
      ring
    exact False.elim
      (D.no_vertex_on_edge u y x hy ((zpos_mem_openSegC_iff D.pos u y x).mp hx_seg))

/-- If not all vertices of `D` are collinear and all lie in the closed left half-plane of `(u, v)`,
then some vertex lies strictly to the left. -/
public theorem zcross_noncollinear_left {V : Type*} {H : SimpleGraph V}
    (D : StraightLineDrawing V H)
    (hnoncol : ¬ ∀ a b c : V,
      cross2 (sub2 (D.pos b) (D.pos a)) (sub2 (D.pos c) (D.pos a)) = 0)
    {u v : V} (huv : u ≠ v)
    (hleft : ∀ z : V, 0 ≤ zcross (zpos D.pos v - zpos D.pos u) (zpos D.pos z - zpos D.pos u)) :
    ∃ w : V, 0 < zcross (zpos D.pos v - zpos D.pos u) (zpos D.pos w - zpos D.pos u) := by
  by_contra hnot
  push Not at hnot
  have hzero : ∀ z : V,
      cross2 (sub2 (D.pos v) (D.pos u)) (sub2 (D.pos z) (D.pos u)) = 0 := fun z => by
    rw [← zcross_eq_cross2]
    exact le_antisymm (hnot z) (hleft z)
  apply hnoncol
  intro a b c
  have huv_pos : D.pos u ≠ D.pos v := fun h => huv (D.inj h)
  have ha := line_coord_repr huv_pos (hzero a)
  have hb := line_coord_repr huv_pos (hzero b)
  have hc := line_coord_repr huv_pos (hzero c)
  rw [ha, hb, hc]
  simp only [cross2, sub2]
  ring

/-! ### Collinear planar bound and maximal crossing-free drawings -/

/-- When all `n ≥ 3` vertices are collinear, a straight-line drawing can connect only consecutive
vertices along the line, giving at most `n - 1 ≤ 3n - 6` edges. -/
public theorem edgeCount_le_three_mul_sub_six_of_collinear {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (D : StraightLineDrawing V G)
    (hn : 3 ≤ Fintype.card V)
    (hcol : ∀ u v w : V,
      cross2 (sub2 (D.pos v) (D.pos u)) (sub2 (D.pos w) (D.pos u)) = 0) :
    G.edgeFinset.card ≤ 3 * Fintype.card V - 6 := by
  classical
  -- Project all vertices injectively onto the common line and rank them in linear order.
  have h2 : 1 < Fintype.card V := by omega
  rcases Fintype.exists_pair_of_one_lt_card h2 with ⟨u₀, u₁, hne01⟩
  have hab : D.pos u₀ ≠ D.pos u₁ := fun h => hne01 (D.inj h)
  let coord : V → ℝ := fun v => lineCoord (D.pos u₀) (D.pos u₁) (D.pos v)
  have hrepr (v : V) :
      D.pos v = ((D.pos u₀).1 + coord v * ((D.pos u₁).1 - (D.pos u₀).1),
        (D.pos u₀).2 + coord v * ((D.pos u₁).2 - (D.pos u₀).2)) :=
    line_coord_repr hab (hcol u₀ u₁ v)
  have hcoord_inj : Function.Injective coord :=
    fun v w hvw => D.inj (by rw [hrepr v, hrepr w, hvw])
  let below : V → Finset V := fun v => Finset.univ.filter fun u => coord u < coord v
  let rk : V → Fin (Fintype.card V) := fun v =>
    ⟨(below v).card, by
      have hss : below v ⊆ Finset.univ.erase v := fun u hu => Finset.mem_erase.mpr
        ⟨fun h => by
          subst h
          exact (Finset.mem_filter.mp hu).2.false, Finset.mem_univ _⟩
      have hv_mem := Finset.mem_univ v
      rw [← Finset.card_univ]
      finset_card⟩
  have hrk_lt {u v : V} (hlt : coord u < coord v) : rk u < rk v :=
    Fin.lt_def.mpr <| Finset.card_lt_card <| Finset.ssubset_iff_of_subset
      (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.trans hlt⟩)
      |>.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
        fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩
  have hrk_inj : Function.Injective rk := fun u v huv =>
    (lt_trichotomy (coord u) (coord v)).elim (fun h => False.elim ((hrk_lt h).ne huv))
      (fun h => h.elim (fun he => hcoord_inj he) (fun h => False.elim ((hrk_lt h).ne huv.symm)))
  -- No edge can skip over an intermediate vertex, so every edge links consecutive ranks.
  have hadj_succ {u v : V} (hadj : G.Adj u v) (huv : rk u < rk v) :
      (rk u).val + 1 = (rk v).val := by
    by_contra hne
    have hlt_coord : coord u < coord v := by
      by_contra hle
      rcases lt_or_eq_of_le (not_lt.mp hle) with hgt | heq
      · exact (hrk_lt hgt).not_gt huv
      · exact hadj.ne (hcoord_inj heq.symm)
    have hsub : insert u (below u) ⊆ below v := fun x hx =>
      (Finset.mem_insert.mp hx).elim
        (fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hlt_coord⟩)
        (fun hx => Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.trans hlt_coord⟩)
    have hpos_sdiff : 0 < (below v \ insert u (below u)).card := by
      have hu : u ∉ below u := fun h => lt_irrefl _ (Finset.mem_filter.mp h).2
      have h1 : (below u).card < (below v).card := huv
      have h2 : (below u).card + 1 ≠ (below v).card := hne
      finset_card
    rcases Finset.card_pos.mp hpos_sdiff with ⟨x, hx⟩
    rcases Finset.mem_sdiff.mp hx with ⟨hxv, hxu⟩
    have hxv' : coord x < coord v := (Finset.mem_filter.mp hxv).2
    have hux : coord u < coord x := lt_of_le_of_ne
      (not_lt.mp fun h =>
        hxu (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
      (fun heq => hxu (Finset.mem_insert.mpr (Or.inl (hcoord_inj heq.symm))))
    have hseg : D.pos x ∈ openSegment ℝ (D.pos u) (D.pos v) := by
      let t : ℝ := (coord x - coord u) / (coord v - coord u)
      have hden : 0 < coord v - coord u := sub_pos.mpr hlt_coord
      refine mem_openSegment_prod_iff.mpr ⟨t, div_pos (sub_pos.mpr hux) hden,
        (div_lt_one hden).mpr (sub_lt_sub_right hxv' _), ?_⟩
      rw [hrepr u, hrepr v, hrepr x]
      dsimp only [t]
      ext <;> dsimp only <;> field_simp [hden.ne'] <;> ring
    exact D.no_vertex_on_edge u v x hadj hseg
  -- Count consecutive-rank edges via their smaller endpoint's rank in `Finset.range (n - 1)`.
  let pairs := Finset.univ.filter fun p : V × V => G.Adj p.1 p.2 ∧ (rk p.1).val + 1 = (rk p.2).val
  have hsub_img : G.edgeFinset ⊆ pairs.image fun p => s(p.1, p.2) := by
    intro e he
    induction e using Sym2.ind with | _ u v
    have hadj : G.Adj u v := G.mem_edgeFinset.mp he
    rcases lt_or_gt_of_ne (fun h => hadj.ne (hrk_inj h)) with hlt | hgt
    · exact Finset.mem_image.mpr
        ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hadj_succ hadj hlt⟩, rfl⟩
    · exact Finset.mem_image.mpr
        ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm, hadj_succ hadj.symm hgt⟩,
          Sym2.eq_swap⟩
  have hpairs_le : pairs.card ≤ Fintype.card V - 1 := by
    have hinj : Set.InjOn (fun p : V × V => (rk p.1).val) pairs := fun p hp q hq heq => by
      have hp' := (Finset.mem_filter.mp hp).2
      have hq' := (Finset.mem_filter.mp hq).2
      have h1 : p.1 = q.1 := hrk_inj (Fin.ext heq)
      exact Prod.ext h1 (hrk_inj (Fin.ext (by rw [← hp'.2, ← hq'.2, h1])))
    have hmap : pairs.image (fun p : V × V => (rk p.1).val) ⊆
        Finset.range (Fintype.card V - 1) := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨p, hp, rfl⟩
      have hp' := (Finset.mem_filter.mp hp).2
      exact Finset.mem_range.mpr (by
        have hlt2 := (rk p.2).isLt
        omega)
    calc
      pairs.card = (pairs.image fun p : V × V => (rk p.1).val).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (Fintype.card V - 1)).card := Finset.card_le_card hmap
      _ = Fintype.card V - 1 := Finset.card_range _
  finset_card [hsub_img, hpairs_le, hn]

/-- Distinct edges of `H` have disjoint open segments in `D`. -/
@[expose] public def HasDisjointEdges {V : Type*} {H : SimpleGraph V}
    (D : StraightLineDrawing V H) : Prop :=
  ∀ u₁ v₁ u₂ v₂ : V, H.Adj u₁ v₁ → H.Adj u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
    Disjoint (openSegment ℝ (D.pos u₁) (D.pos v₁)) (openSegment ℝ (D.pos u₂) (D.pos v₂))

private theorem hasDisjointEdges_of_crossingCount_eq_zero {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (D : StraightLineDrawing V G)
    (hcr : D.crossingCount = 0) : HasDisjointEdges D :=
  fun u₁ v₁ u₂ v₂ h1 h2 hne =>
    Set.disjoint_iff_inter_eq_empty.mpr <| Set.eq_empty_iff_forall_notMem.mpr fun q hq =>
      D.crossingCount_eq_zero_iff.mp hcr (G.mem_edgeFinset.mpr h1) (G.mem_edgeFinset.mpr h2) hne
        ((D.crosses_mk u₁ v₁ u₂ v₂).mpr ⟨q, hq⟩)

/-- A straight-line drawing `D` of `H` is maximal crossing-free if distinct edges have disjoint
open segments and no non-adjacent pair of distinct vertices can be joined without hitting another
vertex or crossing an existing edge. -/
public structure IsMaxCrossingFree {V : Type*} {H : SimpleGraph V}
    (D : StraightLineDrawing V H) : Prop where
  /-- Distinct edges of `H` have disjoint open segments. -/
  disjoint : HasDisjointEdges D
  /-- Every non-adjacent pair of distinct vertices is blocked by a vertex or an existing edge. -/
  maximal : ∀ u v : V, u ≠ v → ¬ H.Adj u v →
    (∃ w : V, w ≠ u ∧ w ≠ v ∧ D.pos w ∈ openSegment ℝ (D.pos u) (D.pos v)) ∨
    (∃ a b : V, H.Adj a b ∧
      ¬ Disjoint (openSegment ℝ (D.pos u) (D.pos v)) (openSegment ℝ (D.pos a) (D.pos b)))

/-- Every crossing-free straight-line drawing extends on the same vertex positions to a maximal
crossing-free drawing. -/
public theorem exists_max_crossingFree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (D : StraightLineDrawing V G)
    (hcr : D.crossingCount = 0) :
    ∃ (H : SimpleGraph V) (DH : StraightLineDrawing V H),
      G ≤ H ∧ DH.pos = D.pos ∧ IsMaxCrossingFree DH := by
  classical
  -- Induct on the number of non-adjacent ordered pairs, greedily adding unblocked edges.
  let nonAdjCount : SimpleGraph V → ℕ := fun H =>
    (@Finset.filter (V × V) (fun p => ¬ H.Adj p.1 p.2)
      (fun _ => Classical.propDecidable _) Finset.univ).card
  have step : ∀ k : ℕ, ∀ (H : SimpleGraph V) (DH : StraightLineDrawing V H),
      G ≤ H → DH.pos = D.pos →
      (∀ u₁ v₁ u₂ v₂ : V, H.Adj u₁ v₁ → H.Adj u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
        Disjoint (openSegment ℝ (DH.pos u₁) (DH.pos v₁))
          (openSegment ℝ (DH.pos u₂) (DH.pos v₂))) →
      nonAdjCount H ≤ k →
      ∃ (H' : SimpleGraph V) (DH' : StraightLineDrawing V H'),
        G ≤ H' ∧ DH'.pos = D.pos ∧ IsMaxCrossingFree DH' := by
    intro k
    induction k with
    | zero =>
      intro H DH hGH hpos hdisj hrem
      refine ⟨H, DH, hGH, hpos, hdisj, fun u v _ hnadj => False.elim ?_⟩
      have hle0 : nonAdjCount H = 0 := by omega
      have hnot := Finset.eq_empty_iff_forall_notMem.mp (Finset.card_eq_zero.mp hle0) (u, v)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      exact hnot hnadj
    | succ k ih =>
      intro H DH hGH hpos hdisj hrem
      by_cases hex : ∃ u v : V, u ≠ v ∧ ¬ H.Adj u v ∧
          (¬ ∃ w : V, w ≠ u ∧ w ≠ v ∧ DH.pos w ∈ openSegment ℝ (DH.pos u) (DH.pos v)) ∧
          (¬ ∃ a b : V, H.Adj a b ∧
            ¬ Disjoint (openSegment ℝ (DH.pos u) (DH.pos v))
                (openSegment ℝ (DH.pos a) (DH.pos b)))
      · rcases hex with ⟨u, v, hne, hnadj, hnov_uv, hnod_uv⟩
        let H1 : SimpleGraph V := H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
        have hH1_adj (x y : V) : H1.Adj x y ↔ H.Adj x y ∨ s(x, y) = s(u, v) := by
          simp only [H1, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
            ne_eq]
          refine ⟨fun h => h.elim Or.inl (fun h' => Or.inr h'.1), fun h => h.elim Or.inl fun h' =>
            Or.inr ⟨h', fun hxy => hne ?_⟩⟩
          subst hxy
          exact (Sym2.eq_iff.mp h').elim (fun ⟨h1, h2⟩ => h1.symm.trans h2)
            (fun ⟨h1, h2⟩ => h2.symm.trans h1)
        have hHH1 : H ≤ H1 := le_sup_left
        have hnov1 : ∀ x y w : V, H1.Adj x y →
            DH.pos w ∉ openSegment ℝ (DH.pos x) (DH.pos y) := by
          intro x y w hxy hwseg
          rcases (hH1_adj x y).mp hxy with hadj | heq
          · exact DH.no_vertex_on_edge x y w hadj hwseg
          · have hw_uv : DH.pos w ∈ openSegment ℝ (DH.pos u) (DH.pos v) :=
              (Sym2.eq_iff.mp heq).elim (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ hwseg)
                (fun ⟨h1, h2⟩ => openSegment_symm ℝ (DH.pos v) (DH.pos u) ▸ h1 ▸ h2 ▸ hwseg)
            by_cases hwu : w = u
            · exact hne (DH.inj (left_mem_openSegment_iff.mp (hwu ▸ hw_uv)))
            · by_cases hwv : w = v
              · exact hne (DH.inj (right_mem_openSegment_iff.mp (hwv ▸ hw_uv)))
              · exact hnov_uv ⟨w, hwu, hwv, hw_uv⟩
        have hdisj_new : ∀ {a b x y : V}, H.Adj a b → s(x, y) = s(u, v) →
            Disjoint (openSegment ℝ (DH.pos a) (DH.pos b))
              (openSegment ℝ (DH.pos x) (DH.pos y)) :=
          fun hab heq => by_contra fun hnd => hnod_uv ⟨_, _, hab, fun hd => hnd <|
            (Sym2.eq_iff.mp heq).elim (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ hd.symm)
              (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ (openSegment_symm ℝ (DH.pos u) (DH.pos v) ▸ hd).symm)⟩
        have hdisj1 : ∀ x₁ y₁ x₂ y₂ : V, H1.Adj x₁ y₁ → H1.Adj x₂ y₂ →
            s(x₁, y₁) ≠ s(x₂, y₂) →
            Disjoint (openSegment ℝ (DH.pos x₁) (DH.pos y₁))
              (openSegment ℝ (DH.pos x₂) (DH.pos y₂)) := by
          intro x₁ y₁ x₂ y₂ h1 h2 hne12
          rcases (hH1_adj x₁ y₁).mp h1 with h1' | heq1 <;>
            rcases (hH1_adj x₂ y₂).mp h2 with h2' | heq2
          · exact hdisj x₁ y₁ x₂ y₂ h1' h2' hne12
          · exact hdisj_new h1' heq2
          · exact (hdisj_new h2' heq1).symm
          · exact (hne12 (heq1.trans heq2.symm)).elim
        have hlt_miss : nonAdjCount H1 < nonAdjCount H := by
          refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun p hp => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            exact fun hadj => hp (hHH1 hadj)) |>.mpr ⟨(u, v), by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact hnadj, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
              exact (hH1_adj u v).mpr (Or.inr rfl)⟩)
        exact ih H1 ⟨DH.pos, DH.inj, hnov1⟩ (hGH.trans hHH1) hpos hdisj1 (by omega)
      · push Not at hex
        refine ⟨H, DH, hGH, hpos, hdisj, fun u v hne hnadj => ?_⟩
        by_cases hw : ∃ w : V, w ≠ u ∧ w ≠ v ∧ DH.pos w ∈ openSegment ℝ (DH.pos u) (DH.pos v)
        · exact Or.inl hw
        · push Not at hw
          exact Or.inr (hex u v hne hnadj hw)
  exact step (nonAdjCount G) G D le_rfl rfl
    (hasDisjointEdges_of_crossingCount_eq_zero D hcr) le_rfl

end Cslib.Incidence.PlanarEuler
