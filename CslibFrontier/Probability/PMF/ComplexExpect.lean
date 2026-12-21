/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (addition to `Cslib/Probability/PMF.lean`)

public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF
public import Mathlib.Basic.Complex.Basic
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Tactic.Ring

/-!
# Complex-valued expectations over finite `PMF`s

Complex-valued counterparts of the finite-`PMF` expectation identities in
`CslibFrontier.Probability.PMF.Expect`: normalization (`sum_toReal_complex`), point masses
(`sum_pure_mul_complex`), pushforwards (`sum_map_mul_complex`), binds (`sum_bind_mul_complex`),
and uniform averages (`sum_uniformOfFintype_mul_complex`).

## Main results

* `Cslib.Probability.PMF.sum_toReal_complex`: `∑ x, ((p x).toReal : ℂ) = 1`.
* `Cslib.Probability.PMF.sum_pure_mul_complex`: expectation under a point mass.
* `Cslib.Probability.PMF.sum_map_mul_complex`: expectation under `p.map f`.
* `Cslib.Probability.PMF.sum_bind_mul_complex`: iterated expectation under `p.bind kernel`.
* `Cslib.Probability.PMF.sum_uniformOfFintype_mul_complex`: expectation under `uniformOfFintype`.
* `Cslib.Probability.PMF.norm_sum_toReal_mul_le`: uniform bound `‖𝔼_p[f]‖ ≤ M`.
* `Cslib.Probability.PMF.norm_sum_toReal_mul_sub_le`: pointwise difference bound for `𝔼_p`.
* `Cslib.Probability.PMF.norm_sum_toReal_mul_sub_le_two_mul_dist`: total-variation perturbation
  bound `‖𝔼_p[g] - 𝔼_q[g]‖ ≤ 2 * dist p q` for `1`-bounded `g`.
* `Cslib.Probability.PMF.norm_sum_toReal_mul_sq_le`: Cauchy–Schwarz bound `‖𝔼_p[f]‖² ≤ 𝔼_p[‖f‖²]`.
-/

public section

namespace Cslib.Probability.PMF

open Finset
open scoped BigOperators

/-- The complex-cast probabilities of a finite `PMF` sum to `1`. -/
theorem sum_toReal_complex {α : Type*} [Fintype α] (p : PMF α) :
    ∑ x : α, ((p x).toReal : ℂ) = 1 := by
  exact_mod_cast sum_toReal p

/-- Complex expectation under a point mass evaluates the score at that point. -/
theorem sum_pure_mul_complex {α : Type*} [Fintype α] (a : α) (score : α → ℂ) :
    ∑ x : α, ((PMF.pure a x).toReal : ℂ) * score x = score a := by
  apply Complex.ext
  · simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    exact sum_pure_toReal_mul (mem_univ a) fun x => (score x).re
  · simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero]
    exact sum_pure_toReal_mul (mem_univ a) fun x => (score x).im

/-- Complex expectation under a deterministic pushforward `p.map f`. -/
theorem sum_map_mul_complex {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (f : α → β) (score : β → ℂ) :
    ∑ b : β, ((p.map f b).toReal : ℂ) * score b = ∑ a : α, ((p a).toReal : ℂ) * score (f a) := by
  apply Complex.ext
  · simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    exact sum_map_mul p f fun b => (score b).re
  · simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero]
    exact sum_map_mul p f fun b => (score b).im

/-- Complex expectation under a random continuation `p.bind kernel`. -/
theorem sum_bind_mul_complex {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (kernel : α → PMF β) (score : β → ℂ) :
    ∑ b : β, ((p.bind kernel b).toReal : ℂ) * score b =
      ∑ a : α, ((p a).toReal : ℂ) * ∑ b : β, ((kernel a b).toReal : ℂ) * score b := by
  apply Complex.ext
  · simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    exact sum_bind_mul p kernel fun b => (score b).re
  · simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero]
    exact sum_bind_mul p kernel fun b => (score b).im

/-- Complex expectation under the uniform distribution on a finite nonempty type. -/
theorem sum_uniformOfFintype_mul_complex {α : Type*} [Fintype α] [Nonempty α]
    (score : α → ℂ) :
    ∑ a : α, (((PMF.uniformOfFintype α) a).toReal : ℂ) * score a =
      (Fintype.card α : ℂ)⁻¹ * ∑ a : α, score a := by
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Complex.ofReal_inv, Complex.ofReal_natCast, ← Finset.mul_sum]

/-- Uniform norm bound for a complex expectation under a finite `PMF`. -/
theorem norm_sum_toReal_mul_le {α : Type*} [Fintype α] (p : PMF α) (f : α → ℂ)
    {M : ℝ} (hf : ∀ a, ‖f a‖ ≤ M) :
    ‖∑ a : α, ((p a).toReal : ℂ) * f a‖ ≤ M := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ a : α, ‖((p a).toReal : ℂ) * f a‖
      ≤ ∑ a : α, (p a).toReal * M := sum_le_sum fun a _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left (hf a) ENNReal.toReal_nonneg
    _ = M := by rw [← Finset.sum_mul, sum_toReal, one_mul]

/-- Pointwise difference bound for complex expectations under a finite `PMF`. -/
theorem norm_sum_toReal_mul_sub_le {α : Type*} [Fintype α] (p : PMF α) (f g : α → ℂ)
    {ε : ℝ} (h : ∀ a, ‖f a - g a‖ ≤ ε) :
    ‖(∑ a : α, ((p a).toReal : ℂ) * f a) - ∑ a : α, ((p a).toReal : ℂ) * g a‖ ≤ ε := by
  rw [← sum_sub_distrib]
  simpa only [← mul_sub] using norm_sum_toReal_mul_le p (fun a => f a - g a) h

/-- Complex expectations of a `1`-bounded function under `p` and `q` differ by at most
`2 * dist p q`. -/
theorem norm_sum_toReal_mul_sub_le_two_mul_dist {α : Type*} [Fintype α]
    (p q : PMF α) (g : α → ℂ) (hg : ∀ a, ‖g a‖ ≤ 1) :
    ‖(∑ a : α, ((p a).toReal : ℂ) * g a) - ∑ a : α, ((q a).toReal : ℂ) * g a‖ ≤
      2 * dist p q := by
  rw [← sum_sub_distrib, dist_eq]
  have hterm (a : α) :
      ‖((p a).toReal : ℂ) * g a - ((q a).toReal : ℂ) * g a‖ ≤ |(p a).toReal - (q a).toReal| := by
    rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hg a)
  calc ‖∑ a : α, (((p a).toReal : ℂ) * g a - ((q a).toReal : ℂ) * g a)‖
      ≤ ∑ a : α, |(p a).toReal - (q a).toReal| :=
        (norm_sum_le _ _).trans (sum_le_sum fun a _ => hterm a)
    _ = 2 * ((∑ a : α, |(p a).toReal - (q a).toReal|) / 2) := by ring

/-- Cauchy–Schwarz inequality for complex expectations under a finite `PMF`:
`‖𝔼_p[f]‖² ≤ 𝔼_p[‖f‖²]`. -/
theorem norm_sum_toReal_mul_sq_le {α : Type*} [Fintype α] (p : PMF α) (f : α → ℂ) :
    ‖∑ a : α, ((p a).toReal : ℂ) * f a‖ ^ 2 ≤ ∑ a : α, (p a).toReal * ‖f a‖ ^ 2 := by
  have hnorm_le : ‖∑ a : α, ((p a).toReal : ℂ) * f a‖ ≤
      ∑ a : α, Real.sqrt (p a).toReal * (Real.sqrt (p a).toReal * ‖f a‖) := by
    refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun a _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
      ← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset α)
    (fun a => Real.sqrt (p a).toReal) (fun a => Real.sqrt (p a).toReal * ‖f a‖)
  simp_rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, sum_toReal, one_mul] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hcs

end Cslib.Probability.PMF
