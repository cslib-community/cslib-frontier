/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (addition to `Cslib/Probability/PMF.lean`)

public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF
public import Mathlib.Basic.Complex.Basic
import CslibFrontier.Probability.PMF.Expect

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

end Cslib.Probability.PMF
