/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.SharpP.Aggregation
import CslibFrontier.Computability.Complexity.Classes.SharpP.Products

/-!
# Uniform powers of #P functions

Raising a `#P` function to an input-dependent polynomial-time unary exponent preserves `#P`, as
the constant-factor case of `SharpP.prod_range_mem` (including exponent zero).

## Main results

* `SharpP.pow_mem_polyTime`: unary polynomial-time powers preserve `#P`.

## References

* [S. Fenner, L. Fortnow, S. Kurtz, *Gap-definable counting classes*][FennerFortnowKurtz1994].
-/

public section

namespace Cslib.Complexity.SharpP

open Turing.MultiTapeTM

variable {α : Type} {enc : α ↪ List Bool}

/-- A `#P` function raised to an input-dependent polynomial-time unary exponent remains in `#P`. -/
theorem pow_mem_polyTime {f : α → ℕ} {r : α → ℕ} (hf : f ∈ SharpP enc)
    (hr : ComputableInPolyTime r enc encUnary) :
    (fun a => f a ^ r a) ∈ SharpP enc := by
  simpa only [Function.comp_apply, Finset.prod_const, Finset.card_range] using
    SharpP.prod_range_mem (SharpP.comp_mem hf (.fst enc encUnary)) hr

end Cslib.Complexity.SharpP
