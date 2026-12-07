/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.MatrixPowering

/-! # Tests for catalytic `ZMod (2 ^ m)` matrix powering and threshold extraction

Concrete boundary and membership witnesses for `MatPowThresholdInstance`, `encMatPowThreshold`,
`MatPowThreshold`, `two_pow_lt_iff_testBit`, `matPowThresholdCatProgram_reaches`, and
`MatPowThreshold_mem_CL`.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.CatalyticSpace.MatrixPowering

open Cslib.Complexity
open Cslib.Complexity.CatalyticStep

example :
    let sampleYes : MatPowThresholdInstance :=
      { n := 2
        entry := fun u v => if u = 0 ∧ v = 1 then ⟨2, by decide⟩ else ⟨1, by decide⟩
        s := 0
        t := 1
        steps := 2
        stepsPos := by decide
        thr := 1 }
    let sampleNo : MatPowThresholdInstance := { sampleYes with thr := 2 }
    sampleYes.headerLen = 11 ∧
      sampleYes.encode.length = 19 ∧
      encMatPowThreshold sampleYes ≠ encMatPowThreshold sampleNo ∧
      sampleYes ∈ MatPowThreshold ∧
      sampleNo ∉ MatPowThreshold := by
  intro sampleYes sampleNo
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · intro h
    have hinj := congrArg MatPowThresholdInstance.thr (encMatPowThreshold.injective h)
    simp [sampleYes, sampleNo] at hinj
  · rw [mem_MatPowThreshold]
    decide
  · rw [mem_MatPowThreshold]
    decide

example : 2 ^ 2 < 5 ↔
    (∃ j : Fin 4, 2 < j.val ∧ (5 : ℕ).testBit j.val = true) ∨
      ((5 : ℕ).testBit 2 = true ∧ ∃ j : Fin 4, j.val < 2 ∧ (5 : ℕ).testBit j.val = true) :=
  two_pow_lt_iff_testBit (m := 4) (thr := 2) (x := 5) (by decide) (by decide)

example : MatPowThresholdᶜ ∈ CL encMatPowThreshold :=
  compl_mem_CL MatPowThreshold_mem_CL

example : MatPowThreshold ∈ ZPP encMatPowThreshold :=
  CL_subset_ZPP MatPowThreshold_mem_CL

example (τ : List Bool) (hτ : 100 ≤ τ.length) :
    let sampleYes : MatPowThresholdInstance :=
      { n := 2
        entry := fun u v => if u = 0 ∧ v = 1 then ⟨2, by decide⟩ else ⟨1, by decide⟩
        s := 0
        t := 1
        steps := 2
        stepsPos := by decide
        thr := 1 }
    ∃ cEnd,
      matPowThresholdCatProgram.Reaches sampleYes.encode
        (matPowThresholdCatProgram.Running ((sampleYes.encode.length + 1) ^ 18))
        (matPowThresholdCatProgram.initCfg τ) cEnd ∧
      cEnd.cat = τ ∧
      matPowThresholdCatProgram.instr cEnd.label =
        .halt (open scoped Classical in decide (sampleYes ∈ MatPowThreshold)) := by
  intro sampleYes
  have hfits : (2 * Nat.clog 2 sampleYes.steps + 1) * sampleYes.n * sampleYes.n *
      sampleYes.bitWidth ≤ τ.length := by
    have : (2 * Nat.clog 2 sampleYes.steps + 1) * sampleYes.n * sampleYes.n *
        sampleYes.bitWidth = 84 := by decide
    omega
  obtain ⟨cEnd, hreach, _, _, _, hcat, hhalt⟩ :=
    matPowThresholdCatProgram_reaches sampleYes τ hfits
  exact ⟨cEnd, hreach, hcat, hhalt⟩

end CslibFrontierTests.Computability.Complexity.Classes.CatalyticSpace.MatrixPowering
