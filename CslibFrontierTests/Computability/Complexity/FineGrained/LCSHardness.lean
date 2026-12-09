/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.FineGrained.LCSHardness
import Mathlib.Tactic.NormNum

/-!
# Tests for `LCSHardness` and `OVToLCS` unfolding lemmas

Strict-module client tests (`0` exported declarations) exercising every public declaration of
`CslibFrontier.Computability.Complexity.FineGrained.LCSHardness` plus the unfolding theorems in
`CslibFrontier.Computability.Complexity.FineGrained.OVToLCS`:
* tight boundary encodings `encLCSFin6 ⟨[], [], 0⟩ = [false, false]` (length `2`) and
  `encLCSFin6 (ovToLCS ([], [])) = [false, false, true]` (length `3`),
* concrete `instToy ∈ LCSFin6` / `instDisjoint ∉ LCSFin6` checks, exact `length_encLCSFin6_eq`
  evaluation, and linear encoding bounds,
* cross-module concrete checks of `ovToLCS_fst_of_nonempty`, `ovToLCS_snd_of_nonempty`,
  `ovToLCS_mem_LCSFin6_iff`, and `length_encLCSFin6_ovToLCS_le` across `d = 0`, orthogonal,
  non-orthogonal, and ragged instances,
* concrete runtime-bound instantiations of `OV.computableInO_ovToLCS` and
  `DecidableInTimeO.decidableInTimeO_OV_of_lcsFin6` (`ε = 1 / 4`, `ε = 3 / 4`, and `ε = 1`), plus
  `OVH` lower-bound corollaries for `LCSFin6`.
-/

namespace CslibFrontierTests.FineGrained.LCSHardness

open Cslib.Complexity Cslib.Algorithms.Lean.EditDistance Turing.MultiTapeTM

/-! ### 1. Concrete `LCSFin6`, `encLCSFin6`, and length witnesses -/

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

/-! ### 2. Concrete `OVToLCS` unfolding, membership, and `O(N(d+1))` encoding length -/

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

example :
    let pDimZero : List (List Bool) × List (List Bool) := ([[]], [[]])
    let pRaggedYes : List (List Bool) × List (List Bool) := ([[true]], [[false, true]])
    (encLCSFin6 (ovToLCS ([], []))).length ≤ 3 ∧
      (encLCSFin6 (ovToLCS pDimZero)).length ≤ 6743 ∧
      (encLCSFin6 (ovToLCS pRaggedYes)).length ≤ 20223 := by
  intro pDimZero pRaggedYes
  have h0 :
      3370 * (([] : List (List Bool)).length + ([] : List (List Bool)).length) *
        (OV.dim ([], []) + 1) + 3 = 3 := by decide
  have h1 : 3370 * (pDimZero.1.length + pDimZero.2.length) * (OV.dim pDimZero + 1) + 3 = 6743 := by
    decide
  have h2 :
      3370 * (pRaggedYes.1.length + pRaggedYes.2.length) * (OV.dim pRaggedYes + 1) + 3 = 20223 := by
    decide
  exact ⟨(length_encLCSFin6_ovToLCS_le ([], [])).trans_eq h0,
    (length_encLCSFin6_ovToLCS_le pDimZero).trans_eq h1,
    (length_encLCSFin6_ovToLCS_le pRaggedYes).trans_eq h2⟩

/-! ### 3. `MultiTapeTM` bounds, unconditional OV reduction, and conditional `OVH` lower bounds -/

example :
    let pDimZero : List (List Bool) × List (List Bool) := ([[]], [[]])
    let pRaggedYes : List (List Bool) × List (List Bool) := ([[true]], [[false, true]])
    ∃ c : ℕ,
      ComputableInTimeAndSpace ovToLCS encOV encLCSFin6
        (fun p => c * ((p.1.length + p.2.length) * (OV.dim p + 1) + 1))
        (fun p => c * ((p.1.length + p.2.length) * (OV.dim p + 1) + 1)) ∧
      (encLCSFin6 (ovToLCS pDimZero)).length ≤ c * 3 ∧
      (encLCSFin6 (ovToLCS pRaggedYes)).length ≤ c * 7 := by
  intro pDimZero pRaggedYes
  obtain ⟨c, hts, hl⟩ := OV.computableInO_ovToLCS
  refine ⟨c, hts, ?_, ?_⟩
  · have h2 : (pDimZero.1.length + pDimZero.2.length) * (OV.dim pDimZero + 1) + 1 = 3 := by
      decide
    simpa only [h2] using hl pDimZero
  · have h6 : (pRaggedYes.1.length + pRaggedYes.2.length) * (OV.dim pRaggedYes + 1) + 1 = 7 := by
      decide
    simpa only [h6] using hl pRaggedYes

example (hLCS : DecidableInTimeO LCSFin6 encLCSFin6 fun inst =>
      ((encLCSFin6 inst).length : ℝ) ^ (7 / 4 : ℝ)) :
    DecidableInTimeO OV encOV fun p =>
      ((p.1.length + p.2.length : ℕ) : ℝ) ^ (7 / 4 : ℝ) * (OV.dim p + 1) ^ 2 := by
  have hLCS' : DecidableInTimeO LCSFin6 encLCSFin6 fun inst =>
      ((encLCSFin6 inst).length : ℝ) ^ (2 - (1 / 4 : ℝ)) := by
    simpa only [show (2 : ℝ) - 1 / 4 = 7 / 4 by norm_num] using hLCS
  have hOV := DecidableInTimeO.decidableInTimeO_OV_of_lcsFin6
    (by norm_num : (0 : ℝ) < 1 / 4) hLCS'
  simpa only [show (2 : ℝ) - min (1 / 4 : ℝ) 1 = 7 / 4 by norm_num] using hOV

example (hLCS : DecidableInTimeO LCSFin6 encLCSFin6 fun inst =>
      ((encLCSFin6 inst).length : ℝ) ^ (5 / 4 : ℝ)) :
    DecidableInTimeO OV encOV fun p =>
      ((p.1.length + p.2.length : ℕ) : ℝ) ^ (5 / 4 : ℝ) * (OV.dim p + 1) ^ 2 := by
  have hLCS' : DecidableInTimeO LCSFin6 encLCSFin6 fun inst =>
      ((encLCSFin6 inst).length : ℝ) ^ (2 - (3 / 4 : ℝ)) := by
    simpa only [show (2 : ℝ) - 3 / 4 = 5 / 4 by norm_num] using hLCS
  have hOV := DecidableInTimeO.decidableInTimeO_OV_of_lcsFin6
    (by norm_num : (0 : ℝ) < 3 / 4) hLCS'
  simpa only [show (2 : ℝ) - min (3 / 4 : ℝ) 1 = 5 / 4 by norm_num] using hOV

example (hLCS : DecidableInTimeO LCSFin6 encLCSFin6 fun inst =>
      ((encLCSFin6 inst).length : ℝ) ^ (1 : ℝ)) :
    DecidableInTimeO OV encOV fun p =>
      ((p.1.length + p.2.length : ℕ) : ℝ) ^ (1 : ℝ) * (OV.dim p + 1) ^ 2 := by
  have hLCS' : DecidableInTimeO LCSFin6 encLCSFin6 fun inst =>
      ((encLCSFin6 inst).length : ℝ) ^ (2 - (1 : ℝ)) := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using hLCS
  have hOV := DecidableInTimeO.decidableInTimeO_OV_of_lcsFin6
    (by norm_num : (0 : ℝ) < 1) hLCS'
  simpa only [show (2 : ℝ) - min (1 : ℝ) 1 = 1 by norm_num] using hOV

example (hOVH : OVH) :
    ¬DecidableInTimeO LCSFin6 encLCSFin6 fun inst =>
      ((encLCSFin6 inst).length : ℝ) ^ (7 / 4 : ℝ) := by
  have h := not_decidableInTimeO_lcsFin6_of_OVH hOVH (by norm_num : (0 : ℝ) < 1 / 4)
  simpa only [show (2 : ℝ) - 1 / 4 = 7 / 4 by norm_num] using h

example (hOVH : OVH) :
    ¬DecidableInTimeO LCSFin6 encLCSFin6 fun inst =>
      ((inst.fst.length + inst.snd.length : ℕ) : ℝ) ^ (5 / 3 : ℝ) + (encLCSFin6 inst).length := by
  have h := not_decidableInTimeO_lcsFin6_size_of_OVH hOVH (by norm_num : (0 : ℝ) < 1 / 3)
  simpa only [show (2 : ℝ) - 1 / 3 = 5 / 3 by norm_num] using h

end CslibFrontierTests.FineGrained.LCSHardness
