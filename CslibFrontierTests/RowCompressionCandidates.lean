/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.CandidateList

/-! # Representatives of repeated row positions -/

set_option linter.privateModule false

open Cslib.RowCompression

-- The old position is repeated by two increment terms. A distinct position
-- is still represented even though testing a position does not inspect its row value.
example :
    let old (_ : ℕ) : Option ℕ := some 0
    let fresh (i : ℕ) : Option ℕ := if i = 2 then some 1 else some 0
    let position := candPos 1 old fresh
    IsRep position 0 ∧ ¬ IsRep position 1 ∧ ¬ IsRep position 2 ∧ IsRep position 3 := by
  dsimp only
  refine ⟨by simp [IsRep, candPos], ?_, ?_, ?_⟩
  · intro h
    exact h.2 0 (by decide) (by simp [candPos])
  · intro h
    exact h.2 0 (by decide) (by simp [candPos])
  · refine ⟨by simp [candPos], ?_⟩
    intro i hi
    have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases h with rfl | rfl | rfl <;> simp [candPos]
