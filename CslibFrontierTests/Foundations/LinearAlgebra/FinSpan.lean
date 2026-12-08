/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.LinearAlgebra.FinSpan

/-! # Client Tests for Computable `ZMod p` Spans and Pivot-Based `finrank` Certification -/

namespace CslibFrontierTests.Foundations.LinearAlgebra.FinSpan

open Cslib.LinearAlgebra

-- Computable span certification over `ZMod 2`.
example :
    let vs : List (Fin 3 → ZMod 2) := [![1, 0, 0], ![0, 1, 1], ![1, 1, 1]]
    Module.finrank (ZMod 2)
      ↥(Submodule.span (ZMod 2) (vs.toFinset : Set (Fin 3 → ZMod 2))) = 2 := by
  intro vs
  exact finrank_span_eq_of_spanList_length vs (by decide)

-- Pivot-based linear independence and `finrank` certification over `ℚ`.
example :
    let b : Fin 2 → (Fin 3 → ℚ) := ![![1, 2, 0], ![0, 3, 1]]
    LinearIndependent ℚ b ∧
      Module.finrank ℚ ↥(Submodule.span ℚ (Set.range b)) = 2 := by
  intro b
  let j : Fin 2 → Fin 3 := ![0, 1]
  have hdiag : ∀ r, b r (j r) ≠ 0 := by decide
  have htri : ∀ r s, r < s → b s (j r) = 0 := by decide
  exact ⟨linearIndependent_of_pivot b j hdiag htri,
    finrank_eq_of_pivot (fun i => Submodule.subset_span ⟨i, rfl⟩) le_rfl j hdiag htri⟩

end CslibFrontierTests.Foundations.LinearAlgebra.FinSpan
