/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.FineGrained.OVToLCS

/-!
# Tests for `OVToLCS`

Strict-module client tests (`0` exported declarations) exercising the public API of
`CslibFrontier.Computability.Complexity.FineGrained.OVToLCS`:
* concrete `N_A = N_B = 2, d = 2` YES and NO instances for both `ovToLCS_lcsLength_iff` and
  `ovToLCS_editDist_indel_iff`,
* concrete boundary witnesses: empty left (`N_A = 0`), rectangular `2 × 4`, ragged-length, and
  `d = 0` (`([[]], [[]])`) instances,
* explicit `decide` evaluation of `lcsLength` and `editDist Costs.indel` on `ovToLCS` of an empty
  instance and on the concrete `d = 0` output strings (`lcsLength = 31 = (ovToLCS p).target`),
* concrete target formula evaluation (`ovToLCS_target_of_nonempty`) and linear length bounds
  (`ovToLCS_fst_length_le`, `ovToLCS_snd_length_le`).
-/

namespace CslibFrontierTests.OVToLCS

open Cslib.Complexity Cslib.Algorithms.Lean.EditDistance

/-! ### 1. Concrete YES, NO, empty, rectangular, ragged, and `d = 0` OV → LCS / indel witnesses -/

example :
    let pYes : List (List Bool) × List (List Bool) :=
      ([[true, true], [true, false]], [[true, false], [false, true]])
    (ovToLCS pYes).target ≤ lcsLength (ovToLCS pYes).fst (ovToLCS pYes).snd ∧
      editDist Costs.indel (ovToLCS pYes).fst (ovToLCS pYes).snd +
          2 * (ovToLCS pYes).target ≤
        (ovToLCS pYes).fst.length + (ovToLCS pYes).snd.length :=
  let pYes : List (List Bool) × List (List Bool) :=
    ([[true, true], [true, false]], [[true, false], [false, true]])
  ⟨(ovToLCS_lcsLength_iff pYes).mpr (by decide),
    (ovToLCS_editDist_indel_iff pYes).mpr (by decide)⟩

example :
    let pNo : List (List Bool) × List (List Bool) :=
      ([[true, true], [true, false]], [[true, true], [true, false]])
    ¬((ovToLCS pNo).target ≤ lcsLength (ovToLCS pNo).fst (ovToLCS pNo).snd) ∧
      ¬(editDist Costs.indel (ovToLCS pNo).fst (ovToLCS pNo).snd +
          2 * (ovToLCS pNo).target ≤
        (ovToLCS pNo).fst.length + (ovToLCS pNo).snd.length) :=
  let pNo : List (List Bool) × List (List Bool) :=
    ([[true, true], [true, false]], [[true, true], [true, false]])
  ⟨fun h => absurd ((ovToLCS_lcsLength_iff pNo).mp h) (by decide),
    fun h => absurd ((ovToLCS_editDist_indel_iff pNo).mp h) (by decide)⟩

example :
    let pEmpty : List (List Bool) × List (List Bool) := ([], [[false, false]])
    ¬((ovToLCS pEmpty).target ≤ lcsLength (ovToLCS pEmpty).fst (ovToLCS pEmpty).snd) :=
  let pEmpty : List (List Bool) × List (List Bool) := ([], [[false, false]])
  fun h => absurd ((ovToLCS_lcsLength_iff pEmpty).mp h) (by decide)

example :
    let pDimZero : List (List Bool) × List (List Bool) := ([[]], [[]])
    (ovToLCS pDimZero).target ≤ lcsLength (ovToLCS pDimZero).fst (ovToLCS pDimZero).snd :=
  let pDimZero : List (List Bool) × List (List Bool) := ([[]], [[]])
  (ovToLCS_lcsLength_iff pDimZero).mpr (by decide)

example :
    let pRagged : List (List Bool) × List (List Bool) :=
      ([[true], [false, true]], [[true, false, true], [true, true], [false], [true]])
    (ovToLCS pRagged).target ≤ lcsLength (ovToLCS pRagged).fst (ovToLCS pRagged).snd :=
  let pRagged : List (List Bool) × List (List Bool) :=
    ([[true], [false, true]], [[true, false, true], [true, true], [false], [true]])
  (ovToLCS_lcsLength_iff pRagged).mpr (by decide)

example :
    let pYes : List (List Bool) × List (List Bool) :=
      ([[true, true], [true, false]], [[true, false], [false, true]])
    (ovToLCS pYes).fst.length ≤ 828 ∧ (ovToLCS pYes).snd.length ≤ 984 := by
  intro pYes
  have h1 := ovToLCS_fst_length_le pYes
  have h2 := ovToLCS_snd_length_le pYes
  have hdim : OV.dim pYes = 2 := by decide
  rw [hdim] at h1 h2
  simp only [pYes, List.length_cons, List.length_nil] at h1 h2
  exact ⟨h1, h2⟩

/-! ### 2. End-to-end concrete `lcsLength` evaluations and public interface checks -/

example :
    let pEmpty : List (List Bool) × List (List Bool) := ([], [[false, false]])
    lcsLength (ovToLCS pEmpty).fst (ovToLCS pEmpty).snd = 0 ∧
      (ovToLCS pEmpty).target = 1 := by
  intro pEmpty
  rw [ovToLCS_of_empty (Or.inl rfl)]
  decide

example :
    let pDimZero : List (List Bool) × List (List Bool) := ([[]], [[]])
    let xDimZero : List (Fin 6) :=
      List.replicate 9 4 ++ List.replicate 9 5 ++ List.replicate 3 3 ++ List.replicate 4 2 ++
        List.replicate 9 4
    let yDimZero : List (Fin 6) :=
      List.replicate 9 4 ++ List.replicate 9 5 ++ List.replicate 4 2 ++ List.replicate 3 3 ++
        List.replicate 9 4
    lcsLength xDimZero yDimZero = 31 ∧
      editDist Costs.indel xDimZero yDimZero = 6 ∧
      (ovToLCS pDimZero).target = 31 := by
  intro pDimZero xDimZero yDimZero
  have hlcs : lcsLength xDimZero yDimZero = 31 := by
    have hinner :
        lcsLength (List.replicate 3 (3 : Fin 6) ++ List.replicate 4 2 ++ List.replicate 9 4)
          (List.replicate 4 (2 : Fin 6) ++ List.replicate 3 3 ++ List.replicate 9 4) = 13 := by
      decide
    dsimp only [xDimZero, yDimZero]
    simp only [List.append_assoc]
    rw [lcsLength_replicate_append 9 4, lcsLength_replicate_append 9 5]
    simpa only [List.append_assoc] using congrArg (fun k => 9 + (9 + k)) hinner
  have hed : editDist Costs.indel xDimZero yDimZero = 6 := by
    have hduality := editDist_indel_add_two_mul xDimZero yDimZero
    have hlenX : xDimZero.length = 34 := by decide
    have hlenY : yDimZero.length = 34 := by decide
    omega
  refine ⟨hlcs, hed, ?_⟩
  rw [ovToLCS_target_of_nonempty (by decide) (by decide)]
  decide

example :
    let pYes : List (List Bool) × List (List Bool) :=
      ([[true, true], [true, false]], [[true, false], [false, true]])
    (ovToLCS pYes).target = 290 := by
  intro pYes
  rw [ovToLCS_target_of_nonempty (by decide) (by decide)]
  decide

end CslibFrontierTests.OVToLCS
