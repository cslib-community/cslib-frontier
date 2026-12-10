/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.FineGrained.LCSHardness

/-!
# Tests for `LCSHardness` and `OVToLCS` unfolding lemmas

Strict-`module` concrete boundary and non-vacuity witnesses exercising
`CslibFrontier.Computability.Complexity.FineGrained.LCSHardness` and the unfolding theorems in
`CslibFrontier.Computability.Complexity.FineGrained.OVToLCS`:
* tight boundary encodings `encLCSFin6 ⟨[], [], 0⟩ = [false, false]` (length `2`) and
  `encLCSFin6 (ovToLCS ([], [])) = [false, false, true]` (length `3`),
* concrete `instToy ∈ LCSFin6` / `instDisjoint ∉ LCSFin6` checks and exact `length_encLCSFin6_eq`
  evaluation,
* cross-module concrete checks of `ovToLCS_fst_of_nonempty`, `ovToLCS_snd_of_nonempty`,
  `ovToLCS_target_of_nonempty`, and `ovToLCS_mem_LCSFin6_iff` across `d = 0`, orthogonal,
  non-orthogonal, and ragged instances.
-/

namespace CslibFrontierTests.FineGrained.LCSHardness

open Cslib.Complexity Cslib.Algorithms.Lean.EditDistance Turing.MultiTapeTM

/-! ### 1. Concrete `LCSFin6`, `encLCSFin6`, and boundary witnesses -/

example :
    let instZero : LCSInstance (Fin 6) := ⟨[], [], 0⟩
    encLCSFin6 instZero = [false, false] ∧ (encLCSFin6 instZero).length = 2 := by
  intro instZero
  rw [encLCSFin6_apply, encLCSFin6Fields]
  decide

example :
    encLCSFin6 (ovToLCS ([], [])) = [false, false, true] ∧
      (encLCSFin6 (ovToLCS ([], []))).length = 3 := by
  rw [ovToLCS_of_empty (Or.inl rfl), encLCSFin6_apply, encLCSFin6Fields]
  decide

example :
    let instToy : LCSInstance (Fin 6) := ⟨[0, 1, 2], [2, 0, 1, 2], 3⟩
    instToy ∈ LCSFin6 ∧
      (encLCSFin6 instToy).length = 50 ∧
      instToy.fst.length + instToy.snd.length ≤ (encLCSFin6 instToy).length := by
  intro instToy
  refine ⟨(mem_LCSFin6_iff instToy).mpr (by decide), ?_,
    length_fst_add_snd_le_encLCSFin6 instToy⟩
  rw [length_encLCSFin6_eq]
  decide

example :
    let instDisjoint : LCSInstance (Fin 6) := ⟨[0, 0], [1, 1], 1⟩
    instDisjoint ∉ LCSFin6 :=
  let instDisjoint : LCSInstance (Fin 6) := ⟨[0, 0], [1, 1], 1⟩
  fun h => absurd ((mem_LCSFin6_iff instDisjoint).mp h) (by decide)

/-! ### 2. Concrete `OVToLCS` unfolding and membership witnesses -/

example :
    let pDimZero : List (List Bool) × List (List Bool) := ([[]], [[]])
    (ovToLCS pDimZero).fst.length = 34 ∧
      (ovToLCS pDimZero).snd.length = 34 ∧
      (ovToLCS pDimZero).target = 31 ∧
      ovToLCS pDimZero ∈ LCSFin6 := by
  intro pDimZero
  refine ⟨?_, ?_, ?_, (ovToLCS_mem_LCSFin6_iff pDimZero).mpr (by decide)⟩
  · rw [ovToLCS_fst_of_nonempty (by decide) (by decide)]; decide
  · rw [ovToLCS_snd_of_nonempty (by decide) (by decide)]; decide
  · rw [ovToLCS_target_of_nonempty (by decide) (by decide)]; decide

example :
    let pYes : List (List Bool) × List (List Bool) :=
      ([[true, true], [true, false]], [[true, false], [false, true]])
    let pNo : List (List Bool) × List (List Bool) :=
      ([[true, true], [true, false]], [[true, true], [true, false]])
    let pRaggedYes : List (List Bool) × List (List Bool) := ([[true]], [[false, true]])
    let pRaggedNo : List (List Bool) × List (List Bool) := ([[true]], [[true, false]])
    ovToLCS pYes ∈ LCSFin6 ∧
      ovToLCS pNo ∉ LCSFin6 ∧
      ovToLCS pRaggedYes ∈ LCSFin6 ∧
      ovToLCS pRaggedNo ∉ LCSFin6 := by
  intro pYes pNo pRaggedYes pRaggedNo
  refine ⟨(ovToLCS_mem_LCSFin6_iff pYes).mpr (by decide), ?_,
    (ovToLCS_mem_LCSFin6_iff pRaggedYes).mpr (by decide), ?_⟩
  · intro h; exact absurd ((ovToLCS_mem_LCSFin6_iff pNo).mp h) (by decide)
  · intro h; exact absurd ((ovToLCS_mem_LCSFin6_iff pRaggedNo).mp h) (by decide)

end CslibFrontierTests.FineGrained.LCSHardness
