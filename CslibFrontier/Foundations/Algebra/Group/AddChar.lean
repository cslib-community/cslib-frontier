/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Algebra/Group/AddChar.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.AddChar

/-!
# Finite sums under additive characters

This module provides the `Finset.sum`-to-`Finset.prod` bridge for Mathlib's `AddChar`, turning
an additive character applied to a finite sum into the corresponding finite product.

## Main results

* `Cslib.ForMathlib.AddChar.map_sum_eq_prod`: for any `ψ : AddChar A M`,
  `ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i)`.
-/

public section

namespace Cslib.ForMathlib.AddChar

/-- An additive character maps a finite sum to the corresponding finite product. -/
theorem map_sum_eq_prod {ι A M : Type*} [AddCommMonoid A] [CommMonoid M]
    (ψ : AddChar A M) (s : Finset ι) (f : ι → A) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  simpa only [← ofAdd_sum, AddChar.toMonoidHom_apply, toAdd_ofAdd] using
    map_prod ψ.toMonoidHom (fun i => Multiplicative.ofAdd (f i)) s

end Cslib.ForMathlib.AddChar
