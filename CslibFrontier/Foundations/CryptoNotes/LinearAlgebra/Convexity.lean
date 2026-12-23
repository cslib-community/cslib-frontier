/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Init -- shake: keep
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Convex.Function
import CslibFrontier.Foundations.CryptoNotes.LinearAlgebra.Jensen
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Positivity.Finset

/-! # Convex functions of a real variable

Jensen's inequality for real numbers, chords, supporting lines, and a few more convex and concave
functions.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

open _root_.Finset _root_.Real

variable {ι : Type*} {s : Set ℝ} {f : ℝ → ℝ} {x y z : ℝ}

open _root_.Real in
/-- A point of an interval is a convex combination of its ends. -/
theorem Real.exists_combo_eq (hxy : x ≤ y) (hyz : y ≤ z) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ a * x + b * z = y :=
  (Convex.mem_Icc (hxy.trans hyz)).1 ⟨hxy, hyz⟩

/-! ## Jensen's inequality for real numbers -/

section Jensen

variable {t : Finset ι} {w p : ι → ℝ}

open _root_.ConvexOn Cslib.CryptoNotes.ConvexOn in
theorem ConvexOn.map_sum_mul_le (hf : ConvexOn ℝ s f) (h₀ : ∀ i ∈ t, 0 ≤ w i) (h₁ : ∑ i ∈ t,
    w i = 1)
    (hp : ∀ i ∈ t, p i ∈ s) : f (∑ i ∈ t, w i * p i) ≤ ∑ i ∈ t, w i * f (p i) :=
  hf.map_sum_le h₀ h₁ hp

open _root_.ConcaveOn Cslib.CryptoNotes.ConcaveOn in
theorem ConcaveOn.le_map_sum_mul (hf : ConcaveOn ℝ s f) (h₀ : ∀ i ∈ t, 0 ≤ w i) (h₁ : ∑ i ∈ t,
    w i = 1)
    (hp : ∀ i ∈ t, p i ∈ s) : ∑ i ∈ t, w i * f (p i) ≤ f (∑ i ∈ t, w i * p i) :=
  hf.le_map_sum h₀ h₁ hp

open _root_.ConvexOn Cslib.CryptoNotes.ConvexOn in
/-- Jensen's inequality with weights that need not sum to one. -/
theorem ConvexOn.map_weightedAverage_le (hf : ConvexOn ℝ s f) (h₀ : ∀ i ∈ t,
    0 ≤ w i) (h₁ : 0 < ∑ i ∈ t, w i)
    (hp : ∀ i ∈ t, p i ∈ s) :
    f ((∑ i ∈ t, w i * p i) / ∑ i ∈ t, w i) ≤ (∑ i ∈ t, w i * f (p i)) / ∑ i ∈ t, w i := by
  have := ConvexOn.map_sum_mul_le hf (w := fun i =>
      w i / ∑ j ∈ t, w j) (fun i hi => div_nonneg (h₀ i hi) h₁.le)
    (by rw [← sum_div, div_self h₁.ne']) hp
  simpa only [div_mul_eq_mul_div, ← sum_div] using this

open _root_.ConcaveOn Cslib.CryptoNotes.ConcaveOn in
theorem ConcaveOn.le_map_weightedAverage (hf : ConcaveOn ℝ s f) (h₀ : ∀ i ∈ t,
    0 ≤ w i) (h₁ : 0 < ∑ i ∈ t, w i)
    (hp : ∀ i ∈ t, p i ∈ s) :
    (∑ i ∈ t, w i * f (p i)) / ∑ i ∈ t, w i ≤ f ((∑ i ∈ t, w i * p i) / ∑ i ∈ t, w i) := by
  simpa only [Pi.neg_apply, mul_neg, sum_neg_distrib, neg_div, neg_le_neg_iff] using
    ConvexOn.map_weightedAverage_le hf.neg h₀ h₁ hp

open _root_.ConvexOn Cslib.CryptoNotes.ConvexOn in
/-- Jensen's inequality for a plain average. -/
theorem ConvexOn.map_sum_div_card_le (hf : ConvexOn ℝ s f) (ht : t.Nonempty) (hp : ∀ i ∈ t,
    p i ∈ s) :
    f ((∑ i ∈ t, p i) / #t) ≤ (∑ i ∈ t, f (p i)) / #t := by
  simpa using ConvexOn.map_weightedAverage_le hf (w := fun _ => 1) (fun _ _ => zero_le_one)
    (sum_pos (fun _ _ => zero_lt_one) ht) hp

open _root_.ConcaveOn Cslib.CryptoNotes.ConcaveOn in
theorem ConcaveOn.le_map_sum_div_card (hf : ConcaveOn ℝ s f) (ht : t.Nonempty) (hp : ∀ i ∈ t,
    p i ∈ s) :
    (∑ i ∈ t, f (p i)) / #t ≤ f ((∑ i ∈ t, p i) / #t) := by
  simpa only [Pi.neg_apply, sum_neg_distrib, neg_div,
      neg_le_neg_iff] using ConvexOn.map_sum_div_card_le hf.neg ht hp

end Jensen

theorem ConvexOn.map_add_div_two_le (hf : ConvexOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s) :
    f ((x + y) / 2) ≤ (f x + f y) / 2 := by
  have half : (0 : ℝ) ≤ 2⁻¹ := by norm_num
  have := hf.2 hx hy half half (by norm_num)
  simpa only [smul_eq_mul, inv_mul_eq_div, ← add_div] using this

theorem ConcaveOn.le_map_add_div_two (hf : ConcaveOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s) :
    (f x + f y) / 2 ≤ f ((x + y) / 2) := by
  have := ConvexOn.map_add_div_two_le hf.neg hx hy
  simp only [Pi.neg_apply] at this
  linarith

/-! ## Chords -/

/-- A convex function lies below its chords. -/
theorem ConvexOn.mul_le_chord (hf : ConvexOn ℝ s f) (hx : x ∈ s) (hz : z ∈ s) (hxy : x ≤ y) (hyz : y
    ≤ z) :
    (z - x) * f y ≤ (z - y) * f x + (y - x) * f z := by
  obtain ⟨a, b, ha, hb, h, rfl⟩ := Real.exists_combo_eq hxy hyz
  refine (mul_le_mul_of_nonneg_left (hf.2 hx hz ha hb h) (sub_nonneg.2 (hxy.trans hyz))).trans_eq ?_
  obtain rfl := eq_sub_of_add_eq h
  simp only [smul_eq_mul]
  ring

/-- A concave function lies above its chords. -/
theorem ConcaveOn.chord_le_mul (hf : ConcaveOn ℝ s f) (hx : x ∈ s) (hz : z ∈ s) (hxy : x
    ≤ y) (hyz : y ≤ z) :
    (z - y) * f x + (y - x) * f z ≤ (z - x) * f y := by
  simpa only [Pi.neg_apply, mul_neg, ← neg_add,
      neg_le_neg_iff] using ConvexOn.mul_le_chord hf.neg hx hz hxy hyz

/-- Moving two points apart, with their sum fixed, increases the sum of a convex function. -/
theorem ConvexOn.add_le_add_of_add_eq (hf : ConvexOn ℝ s f) {y' : ℝ} (hx : x ∈ s) (hz : z ∈ s) (hxy
    : x ≤ y)
    (hyz : y ≤ z) (e : y + y' = x + z) : f y + f y' ≤ f x + f z := by
  obtain ⟨a, b, ha, hb, h, rfl⟩ := Real.exists_combo_eq hxy hyz
  obtain rfl : y' = b * x + a * z := by linear_combination e - (x + z) * h
  refine (add_le_add (hf.2 hx hz ha hb h) (hf.2 hx hz hb ha (by linarith))).trans_eq ?_
  simp only [smul_eq_mul]
  linear_combination (f x + f z) * h

theorem ConcaveOn.add_le_add_of_add_eq (hf : ConcaveOn ℝ s f) {y' : ℝ} (hx : x ∈ s) (hz : z ∈ s)
    (hxy : x ≤ y)
    (hyz : y ≤ z) (e : y + y' = x + z) : f x + f z ≤ f y + f y' := by
  simpa only [Pi.neg_apply, ← neg_add,
      neg_le_neg_iff] using ConvexOn.add_le_add_of_add_eq hf.neg hx hz hxy hyz e

/-- A concave function that is nonnegative at zero is subadditive. -/
theorem ConcaveOn.map_add_le (hf : ConcaveOn ℝ s f) (h₀ : 0 ∈ s) (hf₀ : 0 ≤ f 0) (hx : 0
    ≤ x) (hy : 0 ≤ y)
    (hxy : x + y ∈ s) : f (x + y) ≤ f x + f y := by
  linarith [ConcaveOn.add_le_add_of_add_eq hf (y' :=
      y) h₀ hxy hx (le_add_of_nonneg_right hy) (zero_add _).symm]

/-- A convex function that is nonpositive at zero is superadditive. -/
theorem ConvexOn.le_map_add (hf : ConvexOn ℝ s f) (h₀ : 0 ∈ s) (hf₀ : f 0 ≤ 0) (hx : 0 ≤ x) (hy : 0
    ≤ y)
    (hxy : x + y ∈ s) : f x + f y ≤ f (x + y) := by
  linarith [ConvexOn.add_le_add_of_add_eq hf (y' :=
      y) h₀ hxy hx (le_add_of_nonneg_right hy) (zero_add _).symm]

/-! ## Criteria -/

/-- A function that has a supporting line at every point is convex. -/
theorem convexOn_of_supporting_lines (hs : Convex ℝ s) (h : ∀ m ∈ s, ∃ c, ∀ x ∈ s,
    f m + c * (x - m) ≤ f x) :
    ConvexOn ℝ s f := by
  refine ⟨hs, fun x hx y hy a b ha hb hab => ?_⟩
  obtain ⟨c, hc⟩ := h _ (hs hx hy ha hb hab)
  refine le_of_eq_of_le ?_ (add_le_add (mul_le_mul_of_nonneg_left (hc x hx) ha)
      (mul_le_mul_of_nonneg_left (hc y hy) hb))
  generalize f (a • x + b • y) = v
  obtain rfl := eq_sub_of_add_eq hab
  simp only [smul_eq_mul]
  ring

theorem concaveOn_of_supporting_lines (hs : Convex ℝ s) (h : ∀ m ∈ s, ∃ c, ∀ x ∈ s,
    f x ≤ f m + c * (x - m)) :
    ConcaveOn ℝ s f :=
  neg_convexOn_iff.1 <| convexOn_of_supporting_lines hs fun m hm => by
    obtain ⟨c, hc⟩ := h m hm
    exact ⟨-c, fun x hx => by simp only [Pi.neg_apply]; linarith [hc x hx]⟩

/-- On `[0, ∞)` no supporting line is needed at zero, where the tangent may be vertical. -/
theorem convexOn_Ici_of_supporting_lines (h : ∀ m > 0, ∃ c, ∀ x ≥ 0, f m + c * (x - m) ≤ f x) :
    ConvexOn ℝ (Set.Ici 0) f := by
  refine ⟨convex_Ici 0, fun x (hx : 0 ≤ x) y (hy : 0 ≤ y) a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  rcases (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)).eq_or_lt with zero | pos
  · have key {a x : ℝ} (h : a * x = 0) : a * f x = a * f 0 := by
      rcases mul_eq_zero.1 h with rfl | rfl <;> simp
    rw [← zero, key (a := a) (by linarith [mul_nonneg ha hx, mul_nonneg hb hy]),
      key (a := b) (x := y) (by
          linarith [mul_nonneg ha hx, mul_nonneg hb hy]), ← add_mul, hab, one_mul]
  obtain ⟨c, hc⟩ := h _ pos
  refine le_of_eq_of_le ?_ (add_le_add (mul_le_mul_of_nonneg_left (hc x hx) ha)
      (mul_le_mul_of_nonneg_left (hc y hy) hb))
  generalize f (a * x + b * y) = v
  obtain rfl := eq_sub_of_add_eq hab
  ring

/-- An affine change of variable preserves convexity. -/
theorem ConvexOn.comp_mul_add (hf : ConvexOn ℝ s f) {t : Set ℝ} (ht : Convex ℝ t) (c d : ℝ)
    (h : ∀ x ∈ t, c * x + d ∈ s) : ConvexOn ℝ t fun x => f (c * x + d) :=
  ⟨ht, fun x hx y hy a b ha hb hab => le_of_eq_of_le
    (congrArg f (by
        simp only [smul_eq_mul]; linear_combination (-d) * hab)) (hf.2 (h x hx) (h y hy) ha hb hab)⟩

theorem ConcaveOn.comp_mul_add (hf : ConcaveOn ℝ s f) {t : Set ℝ} (ht : Convex ℝ t) (c d : ℝ)
    (h : ∀ x ∈ t, c * x + d ∈ s) : ConcaveOn ℝ t fun x => f (c * x + d) :=
  neg_convexOn_iff.1 (ConvexOn.comp_mul_add hf.neg ht c d h)

/-! ## Examples -/

theorem concaveOn_log_Ioi : ConcaveOn ℝ (Set.Ioi 0) log := strictConcaveOn_log_Ioi.concaveOn

theorem convexOn_rpow_of_nonpos {p : ℝ} (hp : p ≤ 0) : ConvexOn ℝ (Set.Ioi 0) fun x : ℝ => x ^ p :=
  (ConvexOn.comp_of_mapsTo convexOn_exp (concaveOn_log_Ioi.neg.smul (neg_nonneg.2 hp)) (fun _ _ _ _
      h => exp_le_exp.2 h)
    fun _ _ => trivial).congr fun x (hx : 0 < x) => by
      simp only [Function.comp_apply, Pi.neg_apply, smul_eq_mul, neg_mul_neg, rpow_def_of_pos hx,
          mul_comm]

theorem Real.concaveOn_sqrt : ConcaveOn ℝ (Set.Ici 0) fun x => √x := strictConcaveOn_sqrt.concaveOn

theorem convexOn_inv : ConvexOn ℝ (Set.Ioi 0) fun x : ℝ => x⁻¹ :=
  (convexOn_rpow_of_nonpos (p := -1) (by norm_num)).congr fun x _ => rpow_neg_one x

theorem convexOn_abs : ConvexOn ℝ Set.univ fun x : ℝ => |x| := convexOn_univ_norm

theorem convexOn_abs_rpow {p : ℝ} (hp : 1 ≤ p) : ConvexOn ℝ Set.univ fun x : ℝ => |x| ^ p :=
  ConvexOn.comp_of_mapsTo (convexOn_rpow hp) convexOn_abs (monotoneOn_rpow_Ici_of_exponent_nonneg
      (by linarith))
    fun x _ => abs_nonneg x

theorem convexOn_abs_pow (n : ℕ) : ConvexOn ℝ Set.univ fun x : ℝ => |x| ^ n :=
  ConvexOn.comp_of_mapsTo (convexOn_pow n) convexOn_abs (fun _ hx _ _ h =>
      pow_le_pow_left₀ hx h n) fun x _ => abs_nonneg x

section Lattice

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E} {f g : E → ℝ}

protected theorem ConvexOn.max (hf : ConvexOn ℝ s f) (hg : ConvexOn ℝ s g) : ConvexOn ℝ s fun x =>
    max (f x) (g x) :=
  hf.sup hg

protected theorem ConcaveOn.min (hf : ConcaveOn ℝ s f) (hg : ConcaveOn ℝ s g) :
    ConcaveOn ℝ s fun x => min (f x) (g x) :=
  hf.inf hg

end Lattice

end Cslib.CryptoNotes
