/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: local-only (test)

import CslibFrontier.Computability.Complexity.Classes.EXPSPACE.CircuitLowerBound
import CslibFrontier.Computability.Complexity.Classes.Inclusions

/-!
# Client tests for the `EXPSPACE` exponential circuit lower bound

Exercises every public declaration of
`CslibFrontier.Computability.Complexity.Classes.EXPSPACE.CircuitLowerBound` from a strict `module`
client using ordinary `import` (zero `import all`, zero `native_decide`):

* Non-vacuity: the empty language lies in both `EXPSPACE encBits` and `PPolyOn encBits`, confirming
  neither class is empty.
* Concrete witnesses for `shannonHardLanguage_mem_EXPSPACE`,
  `eventually_shannon_lt_complexity_slice`, `shannonHardLanguage_notMem_SIZE_poly` (at both
  `(c, k) = (0, 0)` and `(c, k) = (10, 3)`), and `not_EXPSPACE_subset_PPolyOn`.
-/

-- Regression tests intentionally export no declarations.
set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Complexity.Classes.EXPSPACE.CircuitLowerBound

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity _root_.Turing.MultiTapeTM Filter

/-- Non-vacuity: the empty language belongs to both `EXPSPACE encBits` and `PPolyOn encBits`. -/
example : (∅ : Set (List Bool)) ∈ EXPSPACE encBits ∧
    (∅ : Set (List Bool)) ∈ PPolyOn encBits :=
  ⟨PSPACE_subset_EXPSPACE (P_subset_PSPACE empty_mem_P),
    mem_PPolyOn_encBits_iff.mpr PPoly.zero_mem⟩

/-- Concrete instantiations of every headline theorem of `EXPSPACE.CircuitLowerBound`. -/
example :
    (shannonHardLanguage : Set (List Bool)) ∈ EXPSPACE encBits ∧
    (∀ᶠ n in atTop,
      2 ^ n / (n + 1) < complexity interpretation (single (shannonHardLanguage.slice n))) ∧
    shannonHardLanguage ∉ SIZE (fun n => 0 * (n + 1) ^ 0) ∧
    shannonHardLanguage ∉ SIZE (fun n => 10 * (n + 1) ^ 3) ∧
    ¬ EXPSPACE encBits ⊆ PPolyOn encBits :=
  ⟨shannonHardLanguage_mem_EXPSPACE,
    eventually_shannon_lt_complexity_slice,
    shannonHardLanguage_notMem_SIZE_poly 0 0,
    shannonHardLanguage_notMem_SIZE_poly 10 3,
    not_EXPSPACE_subset_PPolyOn⟩

end CslibFrontierTests.Computability.Complexity.Classes.EXPSPACE.CircuitLowerBound
