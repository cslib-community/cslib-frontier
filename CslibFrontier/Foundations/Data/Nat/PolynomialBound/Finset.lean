/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate (addition to `Cslib/Foundations/Data/Nat/PolynomialBound.lean`)

public import Cslib.Foundations.Data.Nat.PolynomialBound
public import Mathlib.Data.Finset.Lattice.Fold
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# Polynomial bounds for finite suprema

Taking the pointwise supremum over a fixed `Finset` preserves `PolynomiallyBounded`.

## Main results

* `Cslib.PolynomiallyBounded.finset_sup`: finite suprema of polynomially bounded functions are
  polynomially bounded.
-/

public section

namespace Cslib.PolynomiallyBounded

/-- The finite supremum of polynomially bounded functions is polynomially bounded. -/
theorem finset_sup {ι : Type*} (s : Finset ι) {g : ι → ℕ → ℕ}
    (hg : ∀ i ∈ s, PolynomiallyBounded (g i)) :
    PolynomiallyBounded (fun n => s.sup fun i => g i n) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using PolynomiallyBounded.const 0
  | insert a s ha ih =>
    have hmax := (hg a (Finset.mem_insert_self a s)).max
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sup_insert] using hmax

end Cslib.PolynomiallyBounded
