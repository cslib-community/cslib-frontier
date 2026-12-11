/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Probability.PMF
public import Cslib.Probability.StatisticalDistance
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Tactic.Ring

/-! # Statistical distance of a bit in terms of its bias -/

public section

namespace Cslib.Probability

open Finset Cslib.Probability.PMF
open scoped Cslib.Probability.PMF

open BitString in
/-- **Statistical distance of a bit from uniform is half its bias**: for a bit `f a` computed from
a sample `a` of `p`, the distance from a uniform bit is `|𝔼 (-1)^{f a}| / 2`. -/
theorem dist_map_uniformOfFintype_bool {α : Type*} [Fintype α] (p : PMF α) (f : α → Bool) :
    dist (p.map f) (PMF.uniformOfFintype Bool) = |∑ a, (p a).toReal * signVal (f a)| / 2 := by
  rw [dist_uniformOfFintype_bool, map_apply_toReal]
  have hsign : ∑ a, (p a).toReal * signVal (f a) =
      1 - 2 * ∑ a, if true = f a then (p a).toReal else 0 := by
    rw [mul_sum, ← sum_toReal p, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    cases f a <;> simp [signVal]
    ring
  rw [hsign, show (1 : ℝ) - 2 * ∑ a, (if true = f a then (p a).toReal else 0) =
    -(2 * ((∑ a, if true = f a then (p a).toReal else 0) - 1 / 2)) by ring, abs_neg, abs_mul,
    abs_two, mul_div_cancel_left₀ _ two_ne_zero]

end Cslib.Probability
