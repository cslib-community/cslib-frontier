/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Algebra/Module/Basic.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.GroupWithZero.Action.Units

/-!
# Solving two representations for the second generator

Let `g` and `y` be elements of a module over a division ring. If one element has two
representations `a₁ • g + c₁ • y = a₂ • g + c₂ • y` whose `y`-coefficients differ, then `y` is the
multiple `((c₁ - c₂)⁻¹ * (a₂ - a₁)) • g` of `g`.

With `c • g` in place of `g ^ c`, this is how a discrete logarithm is extracted from two openings
of one Pedersen commitment, or from two accepting Schnorr-type conversations with the same
commitment and different challenges.

## Main results

* `inv_sub_mul_sub_smul_eq_of_smul_add_smul_eq`: from `a₁ • g + c₁ • y = a₂ • g + c₂ • y` and
  `c₁ ≠ c₂`, conclude `((c₁ - c₂)⁻¹ * (a₂ - a₁)) • g = y`.
-/

public section

/-- If `a₁ • g + c₁ • y = a₂ • g + c₂ • y` with `c₁ ≠ c₂`, then `y` is the multiple
`((c₁ - c₂)⁻¹ * (a₂ - a₁)) • g` of `g`. -/
theorem inv_sub_mul_sub_smul_eq_of_smul_add_smul_eq {K M : Type*} [DivisionRing K]
    [AddCommGroup M] [Module K M] {g y : M} {a₁ c₁ a₂ c₂ : K}
    (h : a₁ • g + c₁ • y = a₂ • g + c₂ • y) (hc : c₁ ≠ c₂) :
    ((c₁ - c₂)⁻¹ * (a₂ - a₁)) • g = y := by
  have hlin : (a₂ - a₁) • g = (c₁ - c₂) • y := by
    rw [sub_smul, sub_smul, sub_eq_sub_iff_add_eq_add]
    exact h.symm.trans (add_comm _ _)
  rw [mul_smul, hlin, inv_smul_smul₀ (sub_ne_zero.mpr hc)]
