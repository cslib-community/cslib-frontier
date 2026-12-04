/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.CandidateRow

/-! # Representatives and retention in compressed row lists -/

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

private def zeroRow : CandidateRow (Finset.univ : Finset Unit) (fun _ _ _ => 0) where
  terms _ := 1
  term _ _ := some ()
  keep _ _ := false
  mem _ _ _ _ _ := Finset.mem_univ _
  cover _ _ _ := rfl

-- A zero increment enumerates an in-range representative. Rejecting it satisfies the first
-- group's retention tests and still gives a list of the clamped row.
example :
    let one : ℕ → ℕ := fun _ => 1
    let floor : ℕ → ℝ := fun _ => 1
    let prev := CandidateRow.state Finset.univ one one floor floor (fun _ _ _ => 0) 1
    0 < zeroRow.count one 0 ∧ zeroRow.repPos one 0 0 = some () ∧
      zeroRow.keep 0 0 = false ∧
      PosList Finset.univ prev.defaultValue prev.row 1 (zeroRow.pos one 1) := by
  dsimp only
  have hcount : 0 < zeroRow.count (fun _ => 1) 0 := by decide
  have hrep : zeroRow.repPos (fun _ => 1) 0 0 = some () := by
    simp [CandidateRow.repPos, CandidateRow.cand, CandidateRow.oldLen, candPos, IsRep, zeroRow]
  refine ⟨hcount, hrep, rfl, ?_⟩
  apply zeroRow.posList (fun _ => by decide) (fun _ => zero_le_one) 1
  intro j hj
  have hj0 : j = 0 := by omega
  subst j
  constructor
  · intro _ _ hk
    cases hk
  · intro _ _ y _ hlarge
    have hfloor : (1 : ℝ) ≤ CandidateRow.thresholdAt (Finset.univ : Finset Unit)
        (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ _ _ => 0) 0 :=
      floor_le_threshold
    have hsize : entrySize (CandidateRow.input (Finset.univ : Finset Unit)
        (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ _ _ => 0) 0 y) = 0 := by
      simp [clampedIterate, entrySize]
    rw [hsize] at hlarge
    linarith
