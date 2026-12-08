/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Uniform sampling of a homomorphism fiber

Let `f : G →+ H` be a homomorphism of finite groups, written additively, and let
`s : H → G` be any right inverse. Shifting the equation `f x = y` by a uniform
`r : G`, applying `s` to `y - f r`, and shifting back produces a uniform point
of the fiber over `y`. This point is independent of the shifted target supplied
to the section. Neither commutativity nor additivity of the section is required.

The joint law represents a uniform fiber point as `x₀ + k`, where `f x₀ = y`
and `k` is uniform in the kernel. The argument is a bijective change of variables.

## Main results

* `Cslib.Probability.PMF.uniformOfFintype_map_shifted_section`: exact joint law of the
  shifted target and solution for an arbitrary section of a finite-group homomorphism.
-/

public section

namespace Cslib.Probability.PMF

variable {G H : Type*} [AddGroup G] [AddGroup H] [Fintype G] [Fintype H]

open Classical in
/-- A uniform shift makes the solution uniform in the target fiber and independent of the
shifted target. The right inverse `s` need not be additive. The point `x₀` can be any
solution, so the right-hand side does not depend on the section. -/
theorem uniformOfFintype_map_shifted_section (f : G →+ H) (s : H → G)
    (hs : Function.RightInverse s f) (y : H) (x₀ : G) (hx₀ : f x₀ = y) :
    (uniformOfFintype G).map (fun r => (y - f r, s (y - f r) + r)) =
      (uniformOfFintype H).bind fun z =>
        (uniformOfFintype f.ker).map fun k => (z, x₀ + k.val) := by
  let e : G ≃ H × f.ker :=
    { toFun := fun r =>
        (y - f r, ⟨-x₀ + (s (y - f r) + r), by
          change f (-x₀ + (s (y - f r) + r)) = 0
          rw [map_add, map_neg, map_add, hs, hx₀, sub_add_cancel, neg_add_cancel]⟩)
      invFun := fun p => -s p.1 + (x₀ + p.2.val)
      left_inv := by
        intro r
        dsimp
        simp only [add_neg_cancel_left, neg_add_cancel_left]
      right_inv := by
        rintro ⟨z, k⟩
        have hk : f k.val = 0 := k.property
        have ht : y - f (-s z + (x₀ + k.val)) = z := by
          apply sub_eq_iff_eq_add.mpr
          rw [map_add, map_neg, map_add, hs, hx₀, hk, add_zero, add_neg_cancel_left]
        apply Prod.ext
        · exact ht
        · apply Subtype.ext
          change -x₀ + (s (y - f (-s z + (x₀ + k.val))) +
            (-s z + (x₀ + k.val))) = k.val
          rw [ht]
          simp only [add_neg_cancel_left, neg_add_cancel_left] }
  rw [uniformOfFintype_bind_map,
    ← uniformOfFintype_map_equiv e, _root_.PMF.map_comp]
  congr 1
  funext r
  apply Prod.ext
  · rfl
  · change s (y - f r) + r = x₀ + (-x₀ + (s (y - f r) + r))
    simp only [add_neg_cancel_left]

end Cslib.Probability.PMF
