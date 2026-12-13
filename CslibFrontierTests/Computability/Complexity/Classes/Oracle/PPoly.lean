/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.PPoly

/-!
# Tests for `P^A ⊆ P^A/poly` and oracle circuit transitivity

Exercises `PWithOracle_subset_PPolyOracle` and `PPolyOracle_subset_PPolyOracle_of_mem` on
oracle-querying witnesses and oracle-chain transitivity.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.Oracle.PPoly

open Cslib.Circuits.Boolean Cslib.Complexity _root_.Turing.MultiTapeTM

/-- Every oracle language belongs to `P/poly` relative to itself via
`PWithOracle_subset_PPolyOracle`. -/
example (A : Language Bool) : A ∈ PPolyOracle A :=
  PWithOracle_subset_PPolyOracle A A (mem_PWithOracle_self A)

/-- For the empty oracle, `PWithOracle_subset_PPolyOracle` composes with `PPolyOracle_subset_PPoly`
to place `P^∅` inside `P/poly`. -/
example (L : Language Bool) (hL : (L : Set (List Bool)) ∈ PWithOracle (0 : Language Bool) encBits) :
    L ∈ PPoly :=
  PPolyOracle_subset_PPoly PPoly.zero_mem (PWithOracle_subset_PPolyOracle 0 L hL)

/-- Oracle transitivity for `PPolyOracle` composes with `PWithOracle_subset_PPolyOracle`. -/
example (A B : Language Bool) (hAB : (A : Set (List Bool)) ∈ PWithOracle B encBits) :
    PPolyOracle A ⊆ PPolyOracle B :=
  PPolyOracle_subset_PPolyOracle_of_mem (PWithOracle_subset_PPolyOracle B A hAB)

end CslibFrontierTests.Computability.Complexity.Classes.Oracle.PPoly
