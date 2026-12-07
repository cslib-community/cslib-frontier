/-
Copyright (c) 2026 Nissan Hajaj, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Communication.KRWUniversal
import Mathlib.Data.Fin.VecNotation

/-!
# Tests: Consistency-Promised KRW Universal-Relation and Direct Sum Universal Relation

Concrete boundary and complexity bounds for `KRWUniversalCompose`, `DirectSumUniversalRel`, etc.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CslibFrontierTests.Computability.Communication.KRWUniversal

open Cslib Cslib.Communication

example : Protocol.ecomplexity (DirectSumUniversalRel [2, 2]) Set.univ Set.univ ≤ 6 := by
  have hpos : ∀ m ∈ [2, 2], 1 ≤ m := by
    intro m hm
    simp only [List.mem_cons] at hm
    rcases hm with rfl | rfl | h
    · decide
    · decide
    · contradiction
  exact (ecomplexity_directSumUniversalRel_le hpos).trans (by decide)

example : Protocol.ecomplexity (KRWUniversalCompose 2 2) Set.univ Set.univ ≤ 4 := by
  exact (ecomplexity_krwUniversalCompose_le (by decide) (by decide)).trans (by decide)

end CslibFrontierTests.Computability.Communication.KRWUniversal
