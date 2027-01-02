/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Perspective on the positive half-line

Rescaling the weights by the arguments exchanges a convex combination with
a combination of reciprocals. Negation gives the other curvature direction.
-/

namespace Cslib.ForMathlib

/-- The perspective at unit numerator preserves concavity on positive inputs. -/
public theorem ConcaveOn.perspective {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ioi 0) f) :
    ConcaveOn ℝ (Set.Ioi 0) (fun x => x * f x⁻¹) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy a b ha hb hab
  change 0 < x at hx
  change 0 < y at hy
  let z := a * x + b * y
  have hz : 0 < z := (convex_Ioi (0 : ℝ)) hx hy ha hb hab
  have h := hf.2 (show x⁻¹ ∈ Set.Ioi (0 : ℝ) from inv_pos.mpr hx)
    (show y⁻¹ ∈ Set.Ioi (0 : ℝ) from inv_pos.mpr hy)
    (show 0 ≤ a * x / z by positivity) (show 0 ≤ b * y / z by positivity)
    (by rw [← add_div]; exact div_self hz.ne')
  simp only [smul_eq_mul] at h ⊢
  rw [show a * x / z * x⁻¹ + b * y / z * y⁻¹ = z⁻¹ by field_simp; linear_combination hab] at h
  change _ ≤ z * f z⁻¹
  rw [← div_le_iff₀' hz]
  convert h using 1
  ring

/-- The perspective at unit numerator preserves convexity on positive inputs. -/
public theorem ConvexOn.perspective {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) :
    ConvexOn ℝ (Set.Ioi 0) (fun x => x * f x⁻¹) := by
  apply neg_concaveOn_iff.mp
  convert ConcaveOn.perspective (neg_concaveOn_iff.mpr hf) using 1
  ext x
  simp only [Pi.neg_apply, mul_neg]

end Cslib.ForMathlib
