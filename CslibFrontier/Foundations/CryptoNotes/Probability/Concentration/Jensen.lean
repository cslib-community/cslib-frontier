/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import CslibFrontier.Foundations.CryptoNotes.Probability.Definitions
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.Analysis.Convex.Mul
import CslibFrontier.Foundations.CryptoNotes.LinearAlgebra.Convexity
import CslibFrontier.Foundations.CryptoNotes.LinearAlgebra.Means
import CslibFrontier.Foundations.CryptoNotes.Probability.Expectation
import CslibFrontier.Tactic.PositivityLemma
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # The inequalities of Jensen, Hölder and Minkowski

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes



open _root_.Real _root_.Finset Cslib.CryptoNotes.Real

variable {α ι : Type*} {s : Set ℝ} {f : ℝ → ℝ} {X Y : α → ℝ} {p q : ℝ}

open _root_.ConvexOn Cslib.CryptoNotes.ConvexOn in
/-- **Jensen's inequality.** -/
theorem ConvexOn.map_ex_le (hf : ConvexOn ℝ s f) (μ : Law α) (h : ∀ a ∈ μ.support, X a ∈ s) :
    f (μ.ex X) ≤ μ.ex fun a => f (X a) := by
  simpa only [Law.ex_eq_sum_support] using ConvexOn.map_sum_mul_le hf (fun a _ =>
      μ.mass_nonneg a) μ.sum_support_mass h
open _root_.ConcaveOn Cslib.CryptoNotes.ConcaveOn in
/-- **Jensen's inequality** for a concave function. -/
theorem ConcaveOn.ex_le_map (hf : ConcaveOn ℝ s f) (μ : Law α) (h : ∀ a ∈ μ.support, X a ∈ s) :
    (μ.ex fun a => f (X a)) ≤ f (μ.ex X) := by
  simpa only [Law.ex_eq_sum_support] using ConcaveOn.le_map_sum_mul hf (fun a _ =>
      μ.mass_nonneg a) μ.sum_support_mass h

namespace Law

variable (μ : Law α)

theorem jensen_exp (X : α → ℝ) : exp (μ.ex X) ≤ μ.ex fun a =>
    exp (X a) := ConvexOn.map_ex_le convexOn_exp μ fun _ _ => trivial
theorem jensen_const_rpow {b : ℝ} (hb : 0 < b) (X : α → ℝ) : b ^ μ.ex X ≤ μ.ex fun a => b ^ X a :=
  ConvexOn.map_ex_le (convexOn_rpow_left hb) μ fun _ _ => trivial
theorem jensen_log (h : ∀ a ∈ μ.support, 0 < X a) : (μ.ex fun a => log (X a)) ≤ log (μ.ex X) :=
  ConcaveOn.ex_le_map concaveOn_log_Ioi μ h
theorem jensen_logb (h : ∀ a ∈ μ.support, 0 < X a) : (μ.ex fun a =>
    logb 2 (X a)) ≤ logb 2 (μ.ex X) :=
  (μ.ex_div_const _ _).trans_le (div_le_div_of_nonneg_right (μ.jensen_log h) (log_nonneg
      one_le_two))
theorem jensen_sqrt (h : ∀ a ∈ μ.support, 0 ≤ X a) : (μ.ex fun a =>
    √(X a)) ≤ √(μ.ex X) := ConcaveOn.ex_le_map Real.concaveOn_sqrt μ h
theorem jensen_inv (h : ∀ a ∈ μ.support, 0 < X a) : (μ.ex X)⁻¹ ≤ μ.ex fun a =>
    (X a)⁻¹ := ConvexOn.map_ex_le convexOn_inv μ h
theorem jensen_mul_log (h : ∀ a ∈ μ.support, 0 ≤ X a) : μ.ex X * log (μ.ex X) ≤ μ.ex fun a =>
    X a * log (X a) :=
  ConvexOn.map_ex_le convexOn_mul_log μ h
theorem jensen_pow (h : ∀ a ∈ μ.support, 0 ≤ X a) (n : ℕ) : μ.ex X ^ n ≤ μ.ex fun a => X a ^ n :=
  ConvexOn.map_ex_le (convexOn_pow n) μ h
theorem jensen_abs_pow (X : α → ℝ) (n : ℕ) : |μ.ex X| ^ n ≤ μ.ex fun a => |X a| ^ n :=
  ConvexOn.map_ex_le (convexOn_abs_pow n) μ fun _ _ => trivial
theorem jensen_even_pow (X : α → ℝ) {n : ℕ} (hn : Even n) : μ.ex X ^ n ≤ μ.ex fun a => X a ^ n := by
  simpa only [hn.pow_abs] using μ.jensen_abs_pow X n
theorem jensen_rpow (h : ∀ a ∈ μ.support, 0 ≤ X a) (hp : 1 ≤ p) : μ.ex X ^ p ≤ μ.ex fun a =>
    X a ^ p :=
  ConvexOn.map_ex_le (convexOn_rpow hp) μ h
theorem jensen_abs_rpow (X : α → ℝ) (hp : 1 ≤ p) : |μ.ex X| ^ p ≤ μ.ex fun a => |X a| ^ p :=
  ConvexOn.map_ex_le (convexOn_abs_rpow hp) μ fun _ _ => trivial
theorem jensen_rpow_of_le_one (h : ∀ a ∈ μ.support, 0 ≤ X a) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (μ.ex fun a => X a ^ p) ≤ μ.ex X ^ p := ConcaveOn.ex_le_map (concaveOn_rpow h0 h1) μ h
theorem jensen_rpow_of_nonpos (h : ∀ a ∈ μ.support,
    0 < X a) (hp : p ≤ 0) : μ.ex X ^ p ≤ μ.ex fun a => X a ^ p :=
  ConvexOn.map_ex_le (convexOn_rpow_of_nonpos hp) μ h

/-! ## Comparing moments -/

/-- The Cauchy–Schwarz inequality, with square roots. -/
theorem abs_ex_mul_le_sqrt (X Y : α → ℝ) :
    |μ.ex fun a => X a * Y a| ≤ √(μ.ex fun a => X a ^ 2) * √(μ.ex fun a => Y a ^ 2) := by
  rw [← sqrt_mul (μ.ex_nonneg _ fun _ => sq_nonneg _)]
  exact abs_le_sqrt (μ.ex_mul_sq_le X Y)
theorem ex_abs_le_sqrt_ex_sq (X : α → ℝ) : (μ.ex fun a => |X a|) ≤ √(μ.ex fun a => X a ^ 2) :=
  (le_abs_self _).trans (abs_le_sqrt (by simpa only [sq_abs] using μ.ex_sq_le fun a => |X a|))
/-- The `Lᵖ` norm grows with `p`. -/
theorem moment_mono (h : ∀ a ∈ μ.support, 0 ≤ X a) (hp : 0 < p) (hpq : p ≤ q) :
    (μ.ex fun a => X a ^ p) ^ (1 / p) ≤ (μ.ex fun a => X a ^ q) ^ (1 / q) := by
  simpa only [ex_eq_sum_support] using
    Real.rpow_mean_le_rpow_mean μ.support μ.mass X (fun a _ =>
        μ.mass_nonneg a) μ.sum_support_mass h hp hpq
/-- **Hölder's inequality.** -/
theorem holder (h : p.HolderConjugate q) (hX : ∀ a ∈ μ.support, 0 ≤ X a) (hY : ∀ a ∈ μ.support,
    0 ≤ Y a) :
    (μ.ex fun a =>
        X a * Y a) ≤ (μ.ex fun a => X a ^ p) ^ (1 / p) * (μ.ex fun a => Y a ^ q) ^ (1 / q) := by
  simpa only [ex_eq_sum_support] using Real.sum_mul_mul_le_Lp_mul_Lq μ.support h (fun a _ =>
      μ.mass_nonneg a) hX hY
theorem holder_abs (h : p.HolderConjugate q) (X Y : α → ℝ) :
    |μ.ex fun a =>
        X a * Y a| ≤ (μ.ex fun a => |X a| ^ p) ^ (1 / p) * (μ.ex fun a => |Y a| ^ q) ^ (1 / q) :=
  ((μ.abs_ex_le _).trans_eq (μ.ex_congr fun _ => abs_mul _ _)).trans
    (μ.holder h (fun _ _ => abs_nonneg _) fun _ _ => abs_nonneg _)
/-- Hölder's inequality for many factors, with equal exponents. -/
theorem holder_prod (S : Finset ι) (X : ι → α → ℝ) (h : ∀ i ∈ S, ∀ a ∈ μ.support, 0 ≤ X i a) :
    (μ.ex fun a => ∏ i ∈ S, X i a) ^ #S ≤ ∏ i ∈ S, μ.ex fun a => X i a ^ #S := by
  simpa only [ex_eq_sum_support] using Real.sum_mul_prod_pow_card_le μ.support S μ.mass X (fun a _
      => μ.mass_nonneg a) h
/-- Hölder's inequality, as an interpolation. -/
theorem holder_rpow (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) (hX : ∀ a ∈ μ.support, 0 ≤ X a)
    (hY : ∀ a ∈ μ.support, 0 ≤ Y a) : (μ.ex fun a =>
        X a ^ p * Y a ^ q) ≤ μ.ex X ^ p * μ.ex Y ^ q := by
  simp only [ex_eq_sum_support]
  refine (Finset.sum_congr rfl fun a ha =>
      ?_).trans_le (Real.sum_rpow_mul_rpow_le μ.support hp hq hpq
    (fun a ha =>
        mul_nonneg (μ.mass_nonneg a) (hX a ha)) fun a ha => mul_nonneg (μ.mass_nonneg a) (hY a ha))
  rw [mul_rpow (μ.mass_nonneg a) (hX a ha), mul_rpow (μ.mass_nonneg a) (hY a ha), mul_mul_mul_comm,
    ← rpow_add (mass_pos ha), hpq, rpow_one]
/-- **Minkowski's inequality.** -/
theorem minkowski (X Y : α → ℝ) (hp : 1 ≤ p) :
    (μ.ex fun a =>
        |X a + Y a| ^ p) ^ (1 / p) ≤ (μ.ex fun a =>
        |X a| ^ p) ^ (1 / p) + (μ.ex fun a => |Y a| ^ p) ^ (1 / p) := by
  simpa only [ex_eq_sum_support] using Real.Lp_add_le_weighted μ.support μ.mass X Y (fun a _ =>
      μ.mass_nonneg a) hp
/-- The fourth moment method: a small fourth moment makes the first absolute moment large. -/
theorem ex_sq_cube_le (X : α → ℝ) : (μ.ex fun a =>
    X a ^ 2) ^ 3 ≤ (μ.ex fun a => |X a|) ^ 2 * μ.ex fun a => X a ^ 4 := by
  have first := μ.ex_mul_sq_le (fun a => √|X a|) fun a => √|X a| * |X a|
  have second := μ.ex_mul_sq_le (fun a => |X a|) fun a => X a ^ 2
  simp only [← mul_assoc, mul_self_sqrt (abs_nonneg _), mul_pow, sq_sqrt (abs_nonneg _),
      sq_abs] at first
  simp only [← sq, sq_abs] at first
  simp only [sq_abs, ← pow_mul] at second
  rcases (μ.ex_nonneg (fun a => X a ^ 2) fun _ => sq_nonneg _).eq_or_lt with h | h
  · rw [← h, zero_pow three_ne_zero]
    exact mul_nonneg (sq_nonneg _) (μ.ex_nonneg _ fun a => by positivity)
  refine le_of_mul_le_mul_left ?_ h
  linarith [pow_le_pow_left₀ (sq_nonneg _) first 2,
      mul_le_mul_of_nonneg_left second (sq_nonneg (μ.ex fun a => |X a|))]

end Law

end Cslib.CryptoNotes
