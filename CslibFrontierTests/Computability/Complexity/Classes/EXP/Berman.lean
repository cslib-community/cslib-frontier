/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.EXP.Berman
import CslibFrontier.Computability.Complexity.Problems.BoundedHalting

/-!
# Tests for Berman (1977) `E` / `EXP` Theorems

Ordinary-`module` client tests exercising every public theorem of
`CslibFrontier.Computability.Complexity.Classes.EXP.Berman` on concrete witnesses:

* `Cslib.Complexity.BoundedHalting` (`PolyTimeComplete @E encBits` and
  `PolyTimeComplete @EXP encBits`): `≤₁,ₗᵢ`-completeness for both `encBits` and non-`encBits`
  (`encUnary`) source languages, `≤_m^p` non-sparseness, and exponential lower density.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.EXP.Berman

open Cslib.Complexity Turing.MultiTapeTM

/-- Concrete `encUnary` source language (`Set.univ : Set ℕ`) reduces to `BoundedHalting` via a
strictly length-increasing one-one polynomial-time reduction (exercising `E` completeness on a
non-`encBits` source encoding). -/
example : PolyTimeLengthIncreasingOneOneReducible encUnary encBits (Set.univ : Set ℕ)
    BoundedHalting :=
  BoundedHalting.polyTimeComplete_E.lengthIncreasingOneOne_of_E (P_subset_E univ_mem_P)

/-- Every problem in `EXP` (under any encoding) reduces to `BoundedHalting` via a strictly
length-increasing one-one polynomial-time reduction; in particular `Set.univ : Set Bool` under
`encBool`. -/
example : PolyTimeLengthIncreasingOneOneReducible encBool encBits (Set.univ : Set Bool)
    BoundedHalting :=
  BoundedHalting.polyTimeComplete_EXP.lengthIncreasingOneOne_of_EXP (P_subset_EXP univ_mem_P)

/-- `BoundedHalting` itself reduces to `BoundedHalting` via a strictly length-increasing one-one
polynomial-time reduction (non-trivial witness beyond identity). -/
example : PolyTimeLengthIncreasingOneOneReducible encBits encBits BoundedHalting BoundedHalting :=
  BoundedHalting.polyTimeComplete_E.lengthIncreasingOneOne_of_E BoundedHalting.mem_E

/-- `BoundedHalting` is not sparse via `PolyTimeHard.not_mem_SPARSE_of_E` and `_of_EXP`. -/
example : BoundedHalting ∉ SPARSE encBits :=
  BoundedHalting.polyTimeComplete_E.2.not_mem_SPARSE_of_E

example : BoundedHalting ∉ SPARSE encBits :=
  BoundedHalting.polyTimeHard_EXP.not_mem_SPARSE_of_EXP

/-- `BoundedHalting` has exponential lower density via both the `E` and `EXP` theorems. -/
example : ∃ k n₀, ∀ n ≥ n₀,
    2 ^ n ≤ Set.ncard {w ∈ BoundedHalting | w.length ≤ (n + 1) ^ k} :=
  BoundedHalting.polyTimeComplete_E.exponential_density_of_E

example : ∃ k n₀, ∀ n ≥ n₀,
    2 ^ n ≤ Set.ncard {w ∈ BoundedHalting | w.length ≤ (n + 1) ^ k} :=
  BoundedHalting.polyTimeComplete_EXP.exponential_density_of_EXP

end CslibFrontierTests.Computability.Complexity.Classes.EXP.Berman
