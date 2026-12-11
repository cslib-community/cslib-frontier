/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.PMF
import CslibFrontier.Probability.PMF

/-!
# Pointwise and bind evaluation of uniform discrete distributions

Real-valued point masses, uniform finite weighted sums in sum-over-cardinality form, and pointwise
expansions of `(PMF.uniformOfFintype α).bind f` in `ℝ≥0∞` and `ℝ`. Unlike
`CslibFrontier.Probability.PMF.Expect` and `CslibFrontier.Probability.PMF.UniformBridge`, these
lemmas avoid `BigOperators.Expect` (`𝔼`) and depend publicly only on `Cslib.Probability.PMF`.

## Main results

* `Cslib.Probability.PMF.uniformOfFintype_apply_toReal`,
  `Cslib.Probability.PMF.uniformOfFintype_bool_apply_toReal`,
  `Cslib.Probability.PMF.uniformOfFinset_apply_toReal`: real-valued uniform point masses.
* `Cslib.Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div`: uniform weighted real sum as
  `(∑ a, f a) / Fintype.card α`.
* `Cslib.Probability.PMF.uniformOfFintype_bind_apply`,
  `Cslib.Probability.PMF.card_mul_uniformOfFintype_bind_apply`,
  `Cslib.Probability.PMF.uniformOfFintype_bind_apply_toReal`: `ℝ≥0∞` and `ℝ` bind evaluation.
-/

public section

namespace Cslib.Probability.PMF

open scoped ENNReal

variable {α β : Type*}

/-- Real-valued point mass of `PMF.uniformOfFintype α`. -/
theorem uniformOfFintype_apply_toReal [Fintype α] [Nonempty α] (a : α) :
    ((PMF.uniformOfFintype α) a).toReal = (Fintype.card α : ℝ)⁻¹ := by
  rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Each outcome of `PMF.uniformOfFintype Bool` has real-valued mass `1 / 2`. -/
theorem uniformOfFintype_bool_apply_toReal (b : Bool) :
    ((PMF.uniformOfFintype Bool) b).toReal = 1 / 2 := by
  rw [uniformOfFintype_apply_toReal, Fintype.card_bool, Nat.cast_ofNat, one_div]

/-- Real-valued point mass of `PMF.uniformOfFinset s hs`. -/
theorem uniformOfFinset_apply_toReal (s : Finset α) (hs : s.Nonempty) (a : α)
    [Decidable (a ∈ s)] :
    ((PMF.uniformOfFinset s hs) a).toReal = if a ∈ s then (s.card : ℝ)⁻¹ else 0 := by
  rw [PMF.uniformOfFinset_apply]
  split_ifs <;> simp

/-- A uniform weighted real sum equals the total sum divided by cardinality. -/
theorem sum_uniformOfFintype_toReal_mul_eq_div [Fintype α] [Nonempty α] (f : α → ℝ) :
    ∑ a : α, ((PMF.uniformOfFintype α) a).toReal * f a = (∑ a : α, f a) / Fintype.card α := by
  simp only [uniformOfFintype_apply_toReal, inv_mul_eq_div, Finset.sum_div]

/-- Pointwise `ℝ≥0∞` evaluation of `(PMF.uniformOfFintype α).bind f`. -/
theorem uniformOfFintype_bind_apply [Fintype α] [Nonempty α] (f : α → PMF β) (b : β) :
    ((PMF.uniformOfFintype α).bind f) b = (Fintype.card α : ℝ≥0∞)⁻¹ * ∑ a : α, f a b := by
  rw [PMF.bind_apply, tsum_fintype, Finset.mul_sum]
  simp only [PMF.uniformOfFintype_apply]

/-- Scaling `(PMF.uniformOfFintype α).bind f b` by `Fintype.card α` recovers `∑ a, f a b`. -/
theorem card_mul_uniformOfFintype_bind_apply [Fintype α] [Nonempty α] (f : α → PMF β) (b : β) :
    (Fintype.card α : ℝ≥0∞) * ((PMF.uniformOfFintype α).bind f) b = ∑ a : α, f a b := by
  rw [uniformOfFintype_bind_apply, ← mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _),
    one_mul]

/-- Pointwise real-valued evaluation of `(PMF.uniformOfFintype α).bind f`. -/
theorem uniformOfFintype_bind_apply_toReal [Fintype α] [Nonempty α] (f : α → PMF β) (b : β) :
    (((PMF.uniformOfFintype α).bind f) b).toReal = (∑ a : α, (f a b).toReal) / Fintype.card α := by
  rw [bind_apply_toReal, sum_uniformOfFintype_toReal_mul_eq_div]

end Cslib.Probability.PMF
