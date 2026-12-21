/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Convex.LorenzHull.Basic

/-!
# Grid Half-Plane Small-Integer Representation

Affine half-planes (`AffineHalfplane`), finite unions of half-plane intersections
(`RegionHalfplaneRep`), and the grid half-plane small-integer representation core of Lemma 4 in
Steinberger and Zhang ([SteinbergerZhang2026], Section 5, p. 5): every real affine half-plane on
`{0, …, m}²` is realized identically by integers `A, B, C` of magnitude at most `6 * m ^ 2`.

## Main definitions

* `Cslib.Analysis.Convex.LorenzHull.AffineHalfplane`, `AffineHalfplane.mem`: planar affine
  half-plane `{t | 0 ≤ a * t.1 + b * t.2 + c}`.
* `Cslib.Analysis.Convex.LorenzHull.RegionHalfplaneRep`, `RegionHalfplaneRep.mem`: finite union of
  half-plane intersections.

## Main results

* `Cslib.Analysis.Convex.LorenzHull.exists_smallInt_halfplane_on_grid`: exact integer half-plane
  representation on `{0, …, m}²` with `|A|, |B|, |C| ≤ 6 * m ^ 2` (Section 5, Lemma 4, p. 5).

## References

* [J. Steinberger and Z. Zhang, *Products of Distinguisher Hulls*][SteinbergerZhang2026],
  arXiv:2611.26169v2 [cs.CC], 22 November 2026, Section 5, Lemma 4, pp. 4–5.
-/

public section

namespace Cslib.Analysis.Convex.LorenzHull

/-- An affine half-plane `{(x, y) | a * x + b * y + c ≥ 0}` in `ℝ²`. -/
structure AffineHalfplane where
  /-- Coefficient of the first coordinate. -/
  a : ℝ
  /-- Coefficient of the second coordinate. -/
  b : ℝ
  /-- Constant offset. -/
  c : ℝ

/-- Membership predicate `0 ≤ h.a * t.1 + h.b * t.2 + h.c` for an affine half-plane. -/
@[expose] def AffineHalfplane.mem (h : AffineHalfplane) (t : ℝ × ℝ) : Prop :=
  0 ≤ h.a * t.1 + h.b * t.2 + h.c

/-- A finite union of convex regions each cut out by a finite list of affine half-planes. -/
structure RegionHalfplaneRep where
  /-- List of regions, each specified by a list of defining affine half-plane inequalities. -/
  regions : List (List AffineHalfplane)

/-- Membership in a `RegionHalfplaneRep`: `t` lies in at least one region, satisfying all of
that region's affine half-plane inequalities. -/
@[expose] def RegionHalfplaneRep.mem (R : RegionHalfplaneRep) (t : ℝ × ℝ) : Prop :=
  ∃ hs ∈ R.regions, ∀ h ∈ hs, h.mem t

private def dot3 (u v : ℝ × ℝ × ℝ) : ℝ := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

private def cross3 (u v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1, u.2.2 * v.1 - u.1 * v.2.2, u.1 * v.2.1 - u.2.1 * v.1)

private def det3 (r₁ r₂ r₃ : ℤ × ℤ × ℤ) : ℤ :=
  r₁.1 * (r₂.2.1 * r₃.2.2 - r₂.2.2 * r₃.2.1) -
  r₁.2.1 * (r₂.1 * r₃.2.2 - r₂.2.2 * r₃.1) +
  r₁.2.2 * (r₂.1 * r₃.2.1 - r₂.2.1 * r₃.1)

private def det3R (r₁ r₂ r₃ : ℝ × ℝ × ℝ) : ℝ :=
  r₁.1 * (r₂.2.1 * r₃.2.2 - r₂.2.2 * r₃.2.1) -
  r₁.2.1 * (r₂.1 * r₃.2.2 - r₂.2.2 * r₃.1) +
  r₁.2.2 * (r₂.1 * r₃.2.1 - r₂.2.1 * r₃.1)

private def int3ToR (r : ℤ × ℤ × ℤ) : ℝ × ℝ × ℝ := (r.1, r.2.1, r.2.2)

private theorem det3_abs_le (u₁ u₂ u₃ : ℤ × ℤ × ℤ) (M₁ M₂ M₃ : ℤ)
    (hM1 : 0 ≤ M₁) (hM2 : 0 ≤ M₂)
    (hu1 : |u₁.1| ≤ M₁ ∧ |u₁.2.1| ≤ M₂ ∧ |u₁.2.2| ≤ M₃)
    (hu2 : |u₂.1| ≤ M₁ ∧ |u₂.2.1| ≤ M₂ ∧ |u₂.2.2| ≤ M₃)
    (hu3 : |u₃.1| ≤ M₁ ∧ |u₃.2.1| ≤ M₂ ∧ |u₃.2.2| ≤ M₃) :
    |det3 u₁ u₂ u₃| ≤ 6 * (M₁ * M₂ * M₃) := by
  have hterm : ∀ x y z : ℤ, |x| ≤ M₁ → |y| ≤ M₂ → |z| ≤ M₃ → |x * (y * z)| ≤ M₁ * M₂ * M₃ := by
    intro x y z hx hy hz
    rw [abs_mul, abs_mul, ← mul_assoc]
    exact mul_le_mul (mul_le_mul hx hy (abs_nonneg _) hM1) hz (abs_nonneg _) (mul_nonneg hM1 hM2)
  have hexp : det3 u₁ u₂ u₃ =
      u₁.1 * (u₂.2.1 * u₃.2.2) + -(u₁.1 * (u₂.2.2 * u₃.2.1)) +
      -(u₁.2.1 * (u₂.1 * u₃.2.2)) + u₁.2.1 * (u₂.2.2 * u₃.1) +
      u₁.2.2 * (u₂.1 * u₃.2.1) + -(u₁.2.2 * (u₂.2.1 * u₃.1)) := by
    simp only [det3]
    ring
  have h1 : |u₁.1 * (u₂.2.1 * u₃.2.2)| ≤ M₁ * M₂ * M₃ := hterm _ _ _ hu1.1 hu2.2.1 hu3.2.2
  have h2 : |u₁.1 * (u₂.2.2 * u₃.2.1)| ≤ M₁ * M₂ * M₃ := by
    rw [mul_comm u₂.2.2]; exact hterm _ _ _ hu1.1 hu3.2.1 hu2.2.2
  have h3 : |u₁.2.1 * (u₂.1 * u₃.2.2)| ≤ M₁ * M₂ * M₃ := by
    rw [mul_left_comm]; exact hterm _ _ _ hu2.1 hu1.2.1 hu3.2.2
  have h4 : |u₁.2.1 * (u₂.2.2 * u₃.1)| ≤ M₁ * M₂ * M₃ := by
    rw [mul_comm u₂.2.2, mul_left_comm]; exact hterm _ _ _ hu3.1 hu1.2.1 hu2.2.2
  have h5 : |u₁.2.2 * (u₂.1 * u₃.2.1)| ≤ M₁ * M₂ * M₃ := by
    rw [mul_comm u₁.2.2, mul_assoc]; exact hterm _ _ _ hu2.1 hu3.2.1 hu1.2.2
  have h6 : |u₁.2.2 * (u₂.2.1 * u₃.1)| ≤ M₁ * M₂ * M₃ := by
    rw [mul_comm u₂.2.1, mul_comm u₁.2.2, mul_assoc]; exact hterm _ _ _ hu3.1 hu2.2.1 hu1.2.2
  rw [hexp]
  have ha1 := abs_add_le (u₁.1 * (u₂.2.1 * u₃.2.2) + -(u₁.1 * (u₂.2.2 * u₃.2.1)) +
      -(u₁.2.1 * (u₂.1 * u₃.2.2)) + u₁.2.1 * (u₂.2.2 * u₃.1) +
      u₁.2.2 * (u₂.1 * u₃.2.1)) (-(u₁.2.2 * (u₂.2.1 * u₃.1)))
  have ha2 := abs_add_le (u₁.1 * (u₂.2.1 * u₃.2.2) + -(u₁.1 * (u₂.2.2 * u₃.2.1)) +
      -(u₁.2.1 * (u₂.1 * u₃.2.2)) + u₁.2.1 * (u₂.2.2 * u₃.1)) (u₁.2.2 * (u₂.1 * u₃.2.1))
  have ha3 := abs_add_le (u₁.1 * (u₂.2.1 * u₃.2.2) + -(u₁.1 * (u₂.2.2 * u₃.2.1)) +
      -(u₁.2.1 * (u₂.1 * u₃.2.2))) (u₁.2.1 * (u₂.2.2 * u₃.1))
  have ha4 := abs_add_le (u₁.1 * (u₂.2.1 * u₃.2.2) + -(u₁.1 * (u₂.2.2 * u₃.2.1)))
      (-(u₁.2.1 * (u₂.1 * u₃.2.2)))
  have ha5 := abs_add_le (u₁.1 * (u₂.2.1 * u₃.2.2)) (-(u₁.1 * (u₂.2.2 * u₃.2.1)))
  simp only [abs_neg] at ha1 ha2 ha3 ha4 ha5
  linarith

private theorem rayStep_3d {R : Finset (ℤ × ℤ × ℤ)}
    (hspan : ∀ d : ℝ × ℝ × ℝ, d ≠ (0, 0, 0) → ∃ r ∈ R, dot3 (int3ToR r) d ≠ 0)
    {x : ℝ × ℝ × ℝ} (hx : ∀ r ∈ R, 1 ≤ dot3 (int3ToR r) x)
    {d : ℝ × ℝ × ℝ} (hd : d ≠ (0, 0, 0)) :
    ∃ x' : ℝ × ℝ × ℝ, ∃ r' ∈ R,
      (∀ r ∈ R, 1 ≤ dot3 (int3ToR r) x') ∧
      (∀ r ∈ R, dot3 (int3ToR r) d = 0 → dot3 (int3ToR r) x' = dot3 (int3ToR r) x) ∧
      dot3 (int3ToR r') d ≠ 0 ∧ dot3 (int3ToR r') x' = 1 := by
  classical
  obtain ⟨r₀, hr₀, hne⟩ := hspan d hd
  have hex_neg :
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
        ∃ r ∈ R, dot3 (int3ToR r) (s * d.1, s * d.2.1, s * d.2.2) < 0 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨1, Or.inl rfl, r₀, hr₀, by simp only [dot3, one_mul] at hlt ⊢; exact hlt⟩
    · refine ⟨-1, Or.inr rfl, r₀, hr₀, ?_⟩
      simp only [dot3, neg_mul, one_mul] at hgt ⊢
      linarith
  obtain ⟨s, hs, r_neg, hr_neg, hneg⟩ := hex_neg
  let d' : ℝ × ℝ × ℝ := (s * d.1, s * d.2.1, s * d.2.2)
  let negSet : Finset (ℤ × ℤ × ℤ) := R.filter fun r => dot3 (int3ToR r) d' < 0
  have hne_neg : negSet.Nonempty := ⟨r_neg, Finset.mem_filter.mpr ⟨hr_neg, hneg⟩⟩
  let ratio : (ℤ × ℤ × ℤ) → ℝ := fun r => (dot3 (int3ToR r) x - 1) / (-dot3 (int3ToR r) d')
  obtain ⟨r', hr'mem, hr'min⟩ := negSet.exists_min_image ratio hne_neg
  rcases Finset.mem_filter.mp hr'mem with ⟨hr'R, hr'neg⟩
  set t : ℝ := ratio r'
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr (hx r' hr'R)) (by linarith)
  let x' : ℝ × ℝ × ℝ := (x.1 + t * d'.1, x.2.1 + t * d'.2.1, x.2.2 + t * d'.2.2)
  have hdot_x' : ∀ r : ℤ × ℤ × ℤ,
      dot3 (int3ToR r) x' = dot3 (int3ToR r) x + t * dot3 (int3ToR r) d' := fun r => by
    simp only [dot3, x', int3ToR]
    ring
  refine ⟨x', r', hr'R, ?_, ?_, ?_, ?_⟩
  · intro r hrR
    rw [hdot_x']
    by_cases hlt : dot3 (int3ToR r) d' < 0
    · have hle : t ≤ ratio r := hr'min r (Finset.mem_filter.mpr ⟨hrR, hlt⟩)
      have hpos : 0 < -dot3 (int3ToR r) d' := by linarith
      have hmul : t * (-dot3 (int3ToR r) d') ≤ dot3 (int3ToR r) x - 1 :=
        (le_div_iff₀ hpos).mp hle
      linarith
    · have hge : 0 ≤ dot3 (int3ToR r) d' := le_of_not_gt hlt
      nlinarith [hx r hrR]
  · intro r _ h0
    rw [hdot_x']
    have h0' : dot3 (int3ToR r) d' = 0 := by
      have : dot3 (int3ToR r) d' = s * dot3 (int3ToR r) d := by simp only [dot3, d']; ring
      rw [this, h0, mul_zero]
    rw [h0', mul_zero, add_zero]
  · intro h0
    have : dot3 (int3ToR r') d' = s * dot3 (int3ToR r') d := by simp only [dot3, d']; ring
    rw [h0, mul_zero] at this
    linarith
  · rw [hdot_x']
    have hpos : 0 < -dot3 (int3ToR r') d' := by linarith
    have hmul : t * (-dot3 (int3ToR r') d') = dot3 (int3ToR r') x - 1 :=
      div_mul_cancel₀ _ hpos.ne'
    linarith

private theorem exists_three_active_rows {R : Finset (ℤ × ℤ × ℤ)}
    (hspan : ∀ d : ℝ × ℝ × ℝ, d ≠ (0, 0, 0) → ∃ r ∈ R, dot3 (int3ToR r) d ≠ 0)
    {x₀ : ℝ × ℝ × ℝ} (hx₀ : ∀ r ∈ R, 1 ≤ dot3 (int3ToR r) x₀) :
    ∃ (x₃ : ℝ × ℝ × ℝ) (r₁ r₂ r₃ : ℤ × ℤ × ℤ),
      r₁ ∈ R ∧ r₂ ∈ R ∧ r₃ ∈ R ∧
      (∀ r ∈ R, 1 ≤ dot3 (int3ToR r) x₃) ∧
      dot3 (int3ToR r₁) x₃ = 1 ∧ dot3 (int3ToR r₂) x₃ = 1 ∧ dot3 (int3ToR r₃) x₃ = 1 ∧
      det3 r₁ r₂ r₃ ≠ 0 := by
  obtain ⟨x₁, r₁, hr₁R, hx₁, _, hr₁_ne, hr₁_eq⟩ :=
    rayStep_3d hspan hx₀ (d := (1, 0, 0)) (fun h => one_ne_zero (congrArg Prod.fst h))
  let r₁R := int3ToR r₁
  have hr₁_nz : r₁R ≠ (0, 0, 0) := by
    intro h0
    change dot3 r₁R (1, 0, 0) ≠ 0 at hr₁_ne
    rw [h0] at hr₁_ne
    simp only [dot3, zero_mul, add_zero] at hr₁_ne
    exact hr₁_ne rfl
  let d₂ : ℝ × ℝ × ℝ :=
    if r₁R.1 ≠ 0 ∨ r₁R.2.1 ≠ 0 then (-r₁R.2.1, r₁R.1, 0) else (1, 0, 0)
  have hd₂_nz : d₂ ≠ (0, 0, 0) := by
    dsimp only [d₂]
    split_ifs with h12
    · intro h0
      have h1 : -r₁R.2.1 = 0 := congrArg Prod.fst h0
      have h2 : r₁R.1 = 0 := congrArg (fun z => z.2.1) h0
      rcases h12 with h | h
      · exact h h2
      · exact h (by linarith)
    · intro h0
      exact one_ne_zero (congrArg Prod.fst h0)
  have hd₂_orth : dot3 r₁R d₂ = 0 := by
    dsimp only [d₂]
    split_ifs with h12
    · simp only [dot3]; ring
    · push Not at h12
      simp only [dot3, h12.1, h12.2, mul_zero, zero_mul, add_zero]
  obtain ⟨x₂, r₂, hr₂R, hx₂, hx₂_keep, hr₂_ne, hr₂_eq⟩ := rayStep_3d hspan hx₁ hd₂_nz
  have hr₁_eq₂ : dot3 r₁R x₂ = 1 := (hx₂_keep r₁ hr₁R hd₂_orth).trans hr₁_eq
  let r₂R := int3ToR r₂
  let d₃ : ℝ × ℝ × ℝ := cross3 r₁R r₂R
  have hd₃_nz : d₃ ≠ (0, 0, 0) := by
    intro h0
    have hc1 : r₁R.2.1 * r₂R.2.2 - r₁R.2.2 * r₂R.2.1 = 0 := congrArg Prod.fst h0
    have hc2 : r₁R.2.2 * r₂R.1 - r₁R.1 * r₂R.2.2 = 0 := congrArg (fun z => z.2.1) h0
    have hc3 : r₁R.1 * r₂R.2.1 - r₁R.2.1 * r₂R.1 = 0 := congrArg (fun z => z.2.2) h0
    have hzero : dot3 r₂R d₂ = 0 := by
      by_cases h1 : r₁R.1 ≠ 0
      · have hmul : r₁R.1 * dot3 r₂R d₂ = r₂R.1 * dot3 r₁R d₂ := by
          simp only [dot3]
          linear_combination d₂.2.1 * hc3 - d₂.2.2 * hc2
        rw [hd₂_orth, mul_zero] at hmul
        exact (mul_eq_zero.mp hmul).resolve_left h1
      · push Not at h1
        by_cases h2 : r₁R.2.1 ≠ 0
        · have hmul : r₁R.2.1 * dot3 r₂R d₂ = r₂R.2.1 * dot3 r₁R d₂ := by
            simp only [dot3]
            linear_combination -d₂.1 * hc3 + d₂.2.2 * hc1
          rw [hd₂_orth, mul_zero] at hmul
          exact (mul_eq_zero.mp hmul).resolve_left h2
        · push Not at h2
          have h3 : r₁R.2.2 ≠ 0 := fun h3 => hr₁_nz (Prod.ext h1 (Prod.ext h2 h3))
          have hmul : r₁R.2.2 * dot3 r₂R d₂ = r₂R.2.2 * dot3 r₁R d₂ := by
            simp only [dot3]
            linear_combination d₂.1 * hc2 - d₂.2.1 * hc1
          rw [hd₂_orth, mul_zero] at hmul
          exact (mul_eq_zero.mp hmul).resolve_left h3
    exact hr₂_ne hzero
  have hd₃_orth1 : dot3 r₁R d₃ = 0 := by simp only [dot3, d₃, cross3]; ring
  have hd₃_orth2 : dot3 r₂R d₃ = 0 := by simp only [dot3, d₃, cross3]; ring
  obtain ⟨x₃, r₃, hr₃R, hx₃, hx₃_keep, hr₃_ne, hr₃_eq⟩ := rayStep_3d hspan hx₂ hd₃_nz
  have hr₁_eq₃ : dot3 r₁R x₃ = 1 := (hx₃_keep r₁ hr₁R hd₃_orth1).trans hr₁_eq₂
  have hr₂_eq₃ : dot3 r₂R x₃ = 1 := (hx₃_keep r₂ hr₂R hd₃_orth2).trans hr₂_eq
  refine ⟨x₃, r₁, r₂, r₃, hr₁R, hr₂R, hr₃R, hx₃, hr₁_eq₃, hr₂_eq₃, hr₃_eq, ?_⟩
  intro h0
  have hDR : ((det3 r₁ r₂ r₃ : ℤ) : ℝ) = det3R r₁R r₂R (int3ToR r₃) := by
    simp only [det3, det3R, r₁R, r₂R, int3ToR]
    push_cast
    ring
  have hdet_eq : det3R r₁R r₂R (int3ToR r₃) = dot3 (int3ToR r₃) d₃ := by
    simp only [det3R, dot3, d₃, cross3]
    ring
  have h0R : ((det3 r₁ r₂ r₃ : ℤ) : ℝ) = 0 := by exact_mod_cast h0
  rw [hDR, hdet_eq] at h0R
  exact hr₃_ne h0R

private theorem cramer3_int_solution {m : ℕ} (hm : 1 ≤ m) {r₁ r₂ r₃ : ℤ × ℤ × ℤ}
    {x₃ : ℝ × ℝ × ℝ}
    (hb1 : |r₁.1| ≤ (m : ℤ) ∧ |r₁.2.1| ≤ (m : ℤ) ∧ |r₁.2.2| ≤ 1)
    (hb2 : |r₂.1| ≤ (m : ℤ) ∧ |r₂.2.1| ≤ (m : ℤ) ∧ |r₂.2.2| ≤ 1)
    (hb3 : |r₃.1| ≤ (m : ℤ) ∧ |r₃.2.1| ≤ (m : ℤ) ∧ |r₃.2.2| ≤ 1)
    (h1 : dot3 (int3ToR r₁) x₃ = 1) (h2 : dot3 (int3ToR r₂) x₃ = 1)
    (h3 : dot3 (int3ToR r₃) x₃ = 1) (hD_ne : det3 r₁ r₂ r₃ ≠ 0) :
    ∃ A B C : ℤ, ∃ sgnD : ℤ, 0 < sgnD ∧
      |A| ≤ 6 * (m : ℤ) ^ 2 ∧ |B| ≤ 6 * (m : ℤ) ^ 2 ∧ |C| ≤ 6 * (m : ℤ) ^ 2 ∧
      (A : ℝ) = (sgnD : ℝ) * x₃.1 ∧ (B : ℝ) = (sgnD : ℝ) * x₃.2.1 ∧
      (C : ℝ) = (sgnD : ℝ) * x₃.2.2 := by
  have hm1 : (1 : ℤ) ≤ m := by exact_mod_cast hm
  have hm2 : (m : ℤ) ≤ (m : ℤ) ^ 2 := by nlinarith
  let r₁R := int3ToR r₁
  let r₂R := int3ToR r₂
  let r₃R := int3ToR r₃
  let D : ℤ := det3 r₁ r₂ r₃
  let NA : ℤ := det3 (1, r₁.2.1, r₁.2.2) (1, r₂.2.1, r₂.2.2) (1, r₃.2.1, r₃.2.2)
  let NB : ℤ := det3 (r₁.1, 1, r₁.2.2) (r₂.1, 1, r₂.2.2) (r₃.1, 1, r₃.2.2)
  let NC : ℤ := det3 (r₁.1, r₁.2.1, 1) (r₂.1, r₂.2.1, 1) (r₃.1, r₃.2.1, 1)
  have hDR : (D : ℝ) = det3R r₁R r₂R r₃R := by
    simp only [D, det3, det3R, r₁R, r₂R, r₃R, int3ToR]
    push_cast
    ring
  have hcramer1 : (D : ℝ) * x₃.1 = (NA : ℝ) := by
    rw [hDR]
    have hNA : (NA : ℝ) =
        det3R (1, r₁R.2.1, r₁R.2.2) (1, r₂R.2.1, r₂R.2.2) (1, r₃R.2.1, r₃R.2.2) := by
      simp only [NA, det3, det3R, r₁R, r₂R, r₃R, int3ToR]
      push_cast
      ring
    rw [hNA]
    simp only [det3R, dot3, r₁R, r₂R, r₃R] at h1 h2 h3 ⊢
    linear_combination (r₂R.2.1 * r₃R.2.2 - r₂R.2.2 * r₃R.2.1) * h1 -
      (r₁R.2.1 * r₃R.2.2 - r₁R.2.2 * r₃R.2.1) * h2 +
      (r₁R.2.1 * r₂R.2.2 - r₁R.2.2 * r₂R.2.1) * h3
  have hcramer2 : (D : ℝ) * x₃.2.1 = (NB : ℝ) := by
    rw [hDR]
    have hNB : (NB : ℝ) =
        det3R (r₁R.1, 1, r₁R.2.2) (r₂R.1, 1, r₂R.2.2) (r₃R.1, 1, r₃R.2.2) := by
      simp only [NB, det3, det3R, r₁R, r₂R, r₃R, int3ToR]
      push_cast
      ring
    rw [hNB]
    simp only [det3R, dot3, r₁R, r₂R, r₃R] at h1 h2 h3 ⊢
    linear_combination -(r₂R.1 * r₃R.2.2 - r₂R.2.2 * r₃R.1) * h1 +
      (r₁R.1 * r₃R.2.2 - r₁R.2.2 * r₃R.1) * h2 -
      (r₁R.1 * r₂R.2.2 - r₁R.2.2 * r₂R.1) * h3
  have hcramer3 : (D : ℝ) * x₃.2.2 = (NC : ℝ) := by
    rw [hDR]
    have hNC : (NC : ℝ) =
        det3R (r₁R.1, r₁R.2.1, 1) (r₂R.1, r₂R.2.1, 1) (r₃R.1, r₃R.2.1, 1) := by
      simp only [NC, det3, det3R, r₁R, r₂R, r₃R, int3ToR]
      push_cast
      ring
    rw [hNC]
    simp only [det3R, dot3, r₁R, r₂R, r₃R] at h1 h2 h3 ⊢
    linear_combination (r₂R.1 * r₃R.2.1 - r₂R.2.1 * r₃R.1) * h1 -
      (r₁R.1 * r₃R.2.1 - r₁R.2.1 * r₃R.1) * h2 +
      (r₁R.1 * r₂R.2.1 - r₁R.2.1 * r₂R.1) * h3
  have hNA_bd : |NA| ≤ 6 * (m : ℤ) ^ 2 := by
    have h := det3_abs_le (1, r₁.2.1, r₁.2.2) (1, r₂.2.1, r₂.2.2) (1, r₃.2.1, r₃.2.2) 1 m 1
      zero_le_one (by linarith)
      ⟨by simp only [abs_one, le_rfl], hb1.2.1, hb1.2.2⟩
      ⟨by simp only [abs_one, le_rfl], hb2.2.1, hb2.2.2⟩
      ⟨by simp only [abs_one, le_rfl], hb3.2.1, hb3.2.2⟩
    linarith
  have hNB_bd : |NB| ≤ 6 * (m : ℤ) ^ 2 := by
    have h := det3_abs_le (r₁.1, 1, r₁.2.2) (r₂.1, 1, r₂.2.2) (r₃.1, 1, r₃.2.2) m 1 1
      (by linarith) zero_le_one
      ⟨hb1.1, by simp only [abs_one, le_rfl], hb1.2.2⟩
      ⟨hb2.1, by simp only [abs_one, le_rfl], hb2.2.2⟩
      ⟨hb3.1, by simp only [abs_one, le_rfl], hb3.2.2⟩
    linarith
  have hNC_bd : |NC| ≤ 6 * (m : ℤ) ^ 2 := by
    have h := det3_abs_le (r₁.1, r₁.2.1, 1) (r₂.1, r₂.2.1, 1) (r₃.1, r₃.2.1, 1) m m 1
      (by linarith) (by linarith)
      ⟨hb1.1, hb1.2.1, by simp only [abs_one, le_rfl]⟩
      ⟨hb2.1, hb2.2.1, by simp only [abs_one, le_rfl]⟩
      ⟨hb3.1, hb3.2.1, by simp only [abs_one, le_rfl]⟩
    linarith
  let sgn : ℤ := if 0 < D then 1 else -1
  have hsgn_abs : ∀ z : ℤ, |sgn * z| = |z| := fun z => by
    rw [abs_mul]
    dsimp only [sgn]
    split_ifs <;> simp only [abs_one, abs_neg, one_mul]
  refine ⟨sgn * NA, sgn * NB, sgn * NC, sgn * D, ?_,
    (hsgn_abs NA).le.trans hNA_bd, (hsgn_abs NB).le.trans hNB_bd, (hsgn_abs NC).le.trans hNC_bd,
    ?_, ?_, ?_⟩
  · dsimp only [sgn]
    split_ifs <;> omega
  · push_cast
    rw [← hcramer1]
    ring
  · push_cast
    rw [← hcramer2]
    ring
  · push_cast
    rw [← hcramer3]
    ring

/-- Lemma 4 (Grid half-plane small-integer representation, [SteinbergerZhang2026], Section 5,
p. 5): for every `m ≥ 1` and every real affine half-plane, there exist integers `A, B, C` with
`|A|, |B|, |C| ≤ 6 * m ^ 2` inducing the exact same classification on `{0, …, m}²`. -/
theorem exists_smallInt_halfplane_on_grid {m : ℕ} (hm : 1 ≤ m) (a b c : ℝ) :
    ∃ A B C : ℤ,
      |A| ≤ 6 * (m : ℤ) ^ 2 ∧ |B| ≤ 6 * (m : ℤ) ^ 2 ∧ |C| ≤ 6 * (m : ℤ) ^ 2 ∧
      ∀ k ℓ : Fin (m + 1),
        (0 ≤ a * (k : ℝ) + b * (ℓ : ℝ) + c ↔ 0 ≤ A * (k : ℤ) + B * (ℓ : ℤ) + C) := by
  classical
  have hm1 : (1 : ℤ) ≤ m := by exact_mod_cast hm
  have h6m2 : (1 : ℤ) ≤ 6 * (m : ℤ) ^ 2 := by nlinarith
  let eval : Fin (m + 1) × Fin (m + 1) → ℝ := fun p => a * (p.1 : ℝ) + b * (p.2 : ℝ) + c
  let negPts : Finset (Fin (m + 1) × Fin (m + 1)) := Finset.univ.filter fun p => eval p < 0
  let posPts : Finset (Fin (m + 1) × Fin (m + 1)) := Finset.univ.filter fun p => 0 ≤ eval p
  have h0bd : |(0 : ℤ)| ≤ 6 * (m : ℤ) ^ 2 := by
    rw [abs_zero]
    linarith
  by_cases hneg_empty : negPts = ∅
  · refine ⟨0, 0, 1, h0bd, h0bd, abs_one.le.trans h6m2, fun k ℓ => ?_⟩
    have hge : 0 ≤ eval (k, ℓ) := by
      by_contra hlt
      have hmem : (k, ℓ) ∈ negPts :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hlt⟩
      rw [hneg_empty] at hmem
      exact Finset.notMem_empty _ hmem
    simp only [zero_mul, zero_add, zero_le_one, iff_true]
    exact hge
  · by_cases hpos_empty : posPts = ∅
    · refine ⟨0, 0, -1, h0bd, h0bd, (abs_neg 1).le.trans (abs_one.le.trans h6m2), fun k ℓ => ?_⟩
      have hlt : eval (k, ℓ) < 0 := by
        by_contra hge
        have hmem : (k, ℓ) ∈ posPts :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge⟩
        rw [hpos_empty] at hmem
        exact Finset.notMem_empty _ hmem
      simp only [zero_mul, zero_add]
      exact ⟨fun h => absurd h (not_le_of_gt hlt), fun h => by omega⟩
    · have hne_neg : negPts.Nonempty := Finset.ne_empty_iff_nonempty.mp hneg_empty
      obtain ⟨pmax, hpmax_mem, hpmax⟩ := negPts.exists_max_image eval hne_neg
      set μ : ℝ := eval pmax
      have hμ : μ < 0 := (Finset.mem_filter.mp hpmax_mem).2
      let rowOf : Fin (m + 1) × Fin (m + 1) → ℤ × ℤ × ℤ := fun p =>
        if 0 ≤ eval p then ((p.1 : ℤ), (p.2 : ℤ), 1) else (-(p.1 : ℤ), -(p.2 : ℤ), -1)
      let R : Finset (ℤ × ℤ × ℤ) := Finset.univ.image rowOf
      let scale : ℝ := 2 / (-μ)
      have hscale : 0 < scale := div_pos (by norm_num) (by linarith)
      have hmul : scale * (-μ / 2) = 1 := by
        simp only [scale]
        have hμne : μ ≠ 0 := hμ.ne
        field_simp [hμne]
      let x₀ : ℝ × ℝ × ℝ := (scale * a, scale * b, scale * (c - μ / 2))
      have hx₀ : ∀ r ∈ R, 1 ≤ dot3 (int3ToR r) x₀ := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨p, _, rfl⟩
        dsimp only [rowOf]
        split_ifs with hp
        · have heq : dot3 (int3ToR ((p.1 : ℤ), (p.2 : ℤ), 1)) x₀ = scale * (eval p - μ / 2) := by
            simp only [dot3, int3ToR, x₀, eval, Int.cast_natCast, Int.cast_one]
            ring
          rw [heq]
          nlinarith
        · have hp_neg : eval p ≤ μ :=
            hpmax p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hp⟩)
          have heq : dot3 (int3ToR (-(p.1 : ℤ), -(p.2 : ℤ), -1)) x₀ =
              scale * (μ / 2 - eval p) := by
            simp only [dot3, int3ToR, x₀, eval, Int.cast_neg, Int.cast_natCast, Int.cast_one]
            ring
          rw [heq]
          nlinarith
      have hspan : ∀ d : ℝ × ℝ × ℝ, d ≠ (0, 0, 0) → ∃ r ∈ R, dot3 (int3ToR r) d ≠ 0 := by
        intro d hd
        by_contra hall
        push Not at hall
        have hdrop : ∀ p : Fin (m + 1) × Fin (m + 1),
            (p.1 : ℝ) * d.1 + (p.2 : ℝ) * d.2.1 + d.2.2 = 0 := by
          intro p
          have h0 := hall (rowOf p) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          dsimp only [rowOf] at h0
          split_ifs at h0
          · simpa only [dot3, int3ToR, Int.cast_natCast, Int.cast_one, one_mul] using h0
          · simp only [dot3, int3ToR, Int.cast_neg, Int.cast_natCast, Int.cast_one, neg_mul,
              one_mul] at h0
            linarith
        have eq00 := hdrop (⟨0, Nat.zero_lt_succ m⟩, ⟨0, Nat.zero_lt_succ m⟩)
        have eq10 := hdrop (⟨1, by omega⟩, ⟨0, Nat.zero_lt_succ m⟩)
        have eq01 := hdrop (⟨0, Nat.zero_lt_succ m⟩, ⟨1, by omega⟩)
        simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, Nat.cast_one, one_mul]
          at eq00 eq10 eq01
        exact hd (Prod.ext (by linarith) (Prod.ext (by linarith) eq00))
      have hrow_bd : ∀ r ∈ R, |r.1| ≤ (m : ℤ) ∧ |r.2.1| ≤ (m : ℤ) ∧ |r.2.2| ≤ 1 := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨p, _, rfl⟩
        have hp1 : ((p.1 : ℕ) : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.le_of_lt_succ p.1.isLt
        have hp2 : ((p.2 : ℕ) : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.le_of_lt_succ p.2.isLt
        dsimp only [rowOf]
        split_ifs
        · exact ⟨(Nat.abs_cast p.1).le.trans hp1, (Nat.abs_cast p.2).le.trans hp2, abs_one.le⟩
        · exact ⟨(abs_neg _).le.trans ((Nat.abs_cast p.1).le.trans hp1),
            (abs_neg _).le.trans ((Nat.abs_cast p.2).le.trans hp2),
            (abs_neg 1).le.trans abs_one.le⟩
      obtain ⟨x₃, r₁, r₂, r₃, hr₁, hr₂, hr₃, hx₃, h1, h2, h3, hD_ne⟩ :=
        exists_three_active_rows hspan hx₀
      obtain ⟨A, B, C, sgnD, hsgnD, hA, hB, hC, hAx, hBx, hCx⟩ :=
        cramer3_int_solution hm (hrow_bd r₁ hr₁) (hrow_bd r₂ hr₂) (hrow_bd r₃ hr₃) h1 h2 h3 hD_ne
      have hsgnDR : (0 : ℝ) < (sgnD : ℝ) := by exact_mod_cast hsgnD
      refine ⟨A, B, C, hA, hB, hC, fun k ℓ => ?_⟩
      have hval : ((A * (k : ℤ) + B * (ℓ : ℤ) + C : ℤ) : ℝ) =
          (sgnD : ℝ) * ((k : ℝ) * x₃.1 + (ℓ : ℝ) * x₃.2.1 + x₃.2.2) := by
        push_cast
        rw [hAx, hBx, hCx]
        ring
      have hfeas := hx₃ _ (Finset.mem_image_of_mem _ (Finset.mem_univ (k, ℓ)))
      dsimp only [rowOf] at hfeas
      by_cases hge : 0 ≤ eval (k, ℓ)
      · simp only [hge, ↓reduceIte] at hfeas
        have hdot_pos : 1 ≤ (k : ℝ) * x₃.1 + (ℓ : ℝ) * x₃.2.1 + x₃.2.2 := by
          simpa only [dot3, int3ToR, Int.cast_natCast, Int.cast_one, one_mul] using hfeas
        have hposZ : 0 ≤ A * (k : ℤ) + B * (ℓ : ℤ) + C := by
          have hposR : (0 : ℝ) ≤ ((A * (k : ℤ) + B * (ℓ : ℤ) + C : ℤ) : ℝ) := by
            rw [hval]
            nlinarith
          exact_mod_cast hposR
        exact ⟨fun _ => hposZ, fun _ => hge⟩
      · simp only [hge, ↓reduceIte] at hfeas
        have hdot_neg : (k : ℝ) * x₃.1 + (ℓ : ℝ) * x₃.2.1 + x₃.2.2 ≤ -1 := by
          simp only [dot3, int3ToR, Int.cast_neg, Int.cast_natCast, Int.cast_one, neg_mul,
            one_mul] at hfeas
          linarith
        have hnegZ : A * (k : ℤ) + B * (ℓ : ℤ) + C < 0 := by
          have hnegR : ((A * (k : ℤ) + B * (ℓ : ℤ) + C : ℤ) : ℝ) < 0 := by
            rw [hval]
            nlinarith
          exact_mod_cast hnegR
        exact ⟨fun h => absurd h hge, fun h => absurd h (not_le_of_gt hnegZ)⟩

end Cslib.Analysis.Convex.LorenzHull
