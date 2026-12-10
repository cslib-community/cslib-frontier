/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.Oracle.AlgebrizationNonUniform.Bridge
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure

/-!
# Tests for `CslibFrontier.Computability.Complexity.Classes.Oracle.AlgebrizationNonUniform.Bridge`

Strict `module` tests exercising `PWithOracle_subset_PPolyOracle`,
`PPolyOracle_subset_PPolyOracle_of_mem`, `ExtensionOracle.PPolyOracle_subset_language`, and
`exists_NPWithOracle_extension_subset_PPolyOracle` on concrete languages and extension oracles.
-/

public section

namespace CslibFrontierTests.Computability.Complexity.Classes.Oracle.AlgebrizationNonUniform.Bridge

open Cslib.Circuits.Boolean Cslib.Complexity _root_.Turing.MultiTapeTM

example (A : Language Bool) : A ∈ PPolyOracle A :=
  PWithOracle_subset_PPolyOracle A A (mem_PWithOracle_self A)

example (L : Language Bool) (hL : (L : Set (List Bool)) ∈ PWithOracle (0 : Language Bool) encBits) :
    L ∈ PPoly :=
  PPolyOracle_subset_PPoly PPoly.zero_mem (PWithOracle_subset_PPolyOracle 0 L hL)

example (A B : Language Bool) (hAB : (A : Set (List Bool)) ∈ PWithOracle B encBits) :
    PPolyOracle A ⊆ PPolyOracle B :=
  PPolyOracle_subset_PPolyOracle_of_mem (PWithOracle_subset_PPolyOracle B A hAB)

example (ν : FieldNaming) :
    ({[true]} : Language Bool) ∈ PPolyOracle ((ExtensionOracle.multilinear {[true]}).language ν) :=
  (ExtensionOracle.multilinear ({[true]} : Language Bool)).PPolyOracle_subset_language ν
    (PWithOracle_subset_PPolyOracle {[true]} {[true]} (mem_PWithOracle_self _))

example :
    ∃ (A : Language Bool) (E : ExtensionOracle A 1), ∀ ν : FieldNaming,
      (E.language ν : Language Bool) ∈ PPolyOracle A ∧
      ∀ L : Language Bool,
        (L : Set (List Bool)) ∈ NPWithWordOracle (E.valueOracle ν) encBits →
          L ∈ PPolyOracle A ∧ L ∈ PPolyOracle (E.language ν) := by
  obtain ⟨A, E, h⟩ := exists_NPWithOracle_extension_subset_PPolyOracle
  refine ⟨A, E, fun ν => ⟨?_, fun L hL => h ν L (E.NPWithWordOracle_valueOracle_subset ν _ hL)⟩⟩
  exact (h ν (E.language ν) (PWithOracle_subset_NPWithOracle _ _ (mem_PWithOracle_self _))).1

end CslibFrontierTests.Computability.Complexity.Classes.Oracle.AlgebrizationNonUniform.Bridge
