/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Catalytic.TransparentProgram
import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.MatrixPowering

/-! # Tests for catalytic `ZMod (2 ^ m)` matrix powering and threshold extraction

Concrete boundary and membership witnesses for `MatPowThresholdInstance`, `encMatPowThreshold`,
`MatPowThreshold`, iterative catalytic squaring (`matPowIterStep`), streaming bit extraction
(`extractBit`), `matPowThresholdCatProgram_reaches`, and `CatalyticStep.MatPowThreshold_mem_CL`.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.CatalyticSpace.MatrixPowering

open Cslib.Catalytic Cslib.Complexity Cslib.Complexity.CatalyticStep

/-- Concrete asymmetric `2 × 2` matrix `A = [[1, 2], [1, 1]]` (`A ^ 2 = [[3, 4], [2, 3]]`):
tests strict threshold separation (`2 ^ 1 < 4` vs exact equality boundary `¬ 2 ^ 2 < 4`),
asymmetry between `(0, 1)` (`= 4`) and `(1, 0)` (`= 2`), header/encoding lengths, and encoding
injectivity. -/
example :
    let entry : Fin 2 → Fin 2 → Fin 3 := fun u v =>
      if u = 0 ∧ v = 1 then ⟨2, by decide⟩ else ⟨1, by decide⟩
    let sampleYes : MatPowThresholdInstance :=
      { n := 2, entry := entry, s := 0, t := 1, steps := 2, stepsPos := by decide, thr := 1 }
    let sampleEqBoundary : MatPowThresholdInstance := { sampleYes with thr := 2 }
    let sampleRevYes : MatPowThresholdInstance := { sampleYes with s := 1, t := 0, thr := 0 }
    let sampleRevNo : MatPowThresholdInstance := { sampleYes with s := 1, t := 0, thr := 1 }
    sampleYes.headerLen = 11 ∧
      sampleYes.encode.length = 19 ∧
      encMatPowThreshold sampleYes ≠ encMatPowThreshold sampleEqBoundary ∧
      sampleYes ∈ MatPowThreshold ∧
      sampleEqBoundary ∉ MatPowThreshold ∧
      sampleRevYes ∈ MatPowThreshold ∧
      sampleRevNo ∉ MatPowThreshold := by
  intro entry sampleYes sampleEqBoundary sampleRevYes sampleRevNo
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hinj := congrArg MatPowThresholdInstance.thr (encMatPowThreshold.injective h)
    simp [sampleYes, sampleEqBoundary] at hinj
  · rw [mem_MatPowThreshold]
    decide
  · rw [mem_MatPowThreshold]
    decide
  · rw [mem_MatPowThreshold]
    decide
  · rw [mem_MatPowThreshold]
    decide

/-- Boundary `1 × 1` self-loop instance `[[2]]` with `steps = 1` (`2 ^ Nat.clog 2 1 = 1`, so
`(A ^ 1)[0, 0] = 2`): `thr = 0` (`1 < 2`) accepts while `thr = 1` (`¬ 2 < 2`) rejects. -/
example :
    let loopYes : MatPowThresholdInstance :=
      { n := 1, entry := fun _ _ => ⟨2, by decide⟩, s := 0, t := 0,
        steps := 1, stepsPos := by decide, thr := 0 }
    let loopNo : MatPowThresholdInstance := { loopYes with thr := 1 }
    loopYes ∈ MatPowThreshold ∧ loopNo ∉ MatPowThreshold := by
  intro loopYes loopNo
  refine ⟨?_, ?_⟩
  · rw [mem_MatPowThreshold]
    decide
  · rw [mem_MatPowThreshold]
    decide

/-- Iterative catalytic squaring adds `A ^ 2` into register `0`, restores auxiliary registers `1`
and `2`, and subtracting restores all registers identically; streaming 1-carry-bit extraction
recovers the exact 6 LSB-first bits of `(A ^ 2)[0, 1] = 4` (`001000₂`). -/
example :
    let A : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ 6)) :=
      Matrix.of fun u v => if u = 0 ∧ v = 1 then 2 else 1
    let S₀ : Fin 3 → Matrix (Fin 2) (Fin 2) (ZMod (2 ^ 6)) := fun r =>
      match r with
      | 0 => Matrix.of fun i j => ((17 + 11 * i.val + 7 * j.val : ℕ) : ZMod (2 ^ 6))
      | 1 => Matrix.of fun i j => ((29 + 5 * i.val + 13 * j.val : ℕ) : ZMod (2 ^ 6))
      | 2 => Matrix.of fun i j => ((43 + 3 * i.val + 19 * j.val : ℕ) : ZMod (2 ^ 6))
    let afterPlus := (matPowIterStep A 1)^[matPowIterSteps 1] ([⟨false, true, ⟨0, by decide⟩⟩], S₀)
    let afterMinus :=
      (matPowIterStep A 1)^[matPowIterSteps 1] ([⟨false, false, ⟨0, by decide⟩⟩], afterPlus.2)
    afterPlus.1 = [] ∧
      afterPlus.2 0 0 1 = S₀ 0 0 1 + 4 ∧
      afterPlus.2 1 = S₀ 1 ∧
      afterPlus.2 2 = S₀ 2 ∧
      afterMinus.1 = [] ∧
      afterMinus.2 = S₀ ∧
      (List.finRange 6).map (fun i =>
        extractBit (S₀ 0 0 1).val (S₀ 0 0 1 + (A ^ 2) 0 1).val i.val) =
        [false, false, true, false, false, false] := by
  intro A S₀ afterPlus afterMinus
  have h1 := matPowIterStep_spec A 1 true S₀
  have h2 := matPowIterStep_spec A 1 false
    (Function.update S₀ 0 (S₀ 0 + signedOne true * A ^ (2 ^ 1)))
  have hA2 : (A ^ 2) 0 1 = 4 := by decide
  dsimp only [afterPlus, afterMinus]
  rw [h1, h2]
  refine ⟨rfl, ?_, by simp, by simp, rfl, ?_, by decide⟩
  · simp only [Function.update_self, signedOne_true, one_mul, Matrix.add_apply, pow_one, hA2]
  · funext r
    by_cases hr : r = 0
    · subst hr
      simp [signedOne, add_assoc]
    · simp [hr]

/-- Full catalytic counter-program execution on concrete positive (`thr = 1`, `.halt true`) and
negative (`thr = 2`, `.halt false`) instances with nontrivial catalytic tapes, verifying exact
bit-for-bit tape restoration `cEnd.cat = τ`. -/
example :
    let entry : Fin 2 → Fin 2 → Fin 3 := fun u v =>
      if u = 0 ∧ v = 1 then ⟨2, by decide⟩ else ⟨1, by decide⟩
    let Ipos : MatPowThresholdInstance :=
      { n := 2, entry := entry, s := 0, t := 1, steps := 2, stepsPos := by decide, thr := 1 }
    let Ineg : MatPowThresholdInstance := { Ipos with thr := 2 }
    let τPos : List Bool := (List.range ((2 * Nat.clog 2 Ipos.steps + 1) * Ipos.n * Ipos.n *
      Ipos.bitWidth)).map fun i => decide (i % 3 = 1)
    let τNeg : List Bool := (List.range ((2 * Nat.clog 2 Ineg.steps + 1) * Ineg.n * Ineg.n *
      Ineg.bitWidth)).map fun i => decide (i % 5 = 2)
    (∃ cEnd,
      matPowThresholdCatProgram.Reaches Ipos.encode
        (matPowThresholdCatProgram.Running ((Ipos.encode.length + 1) ^ 18))
        (matPowThresholdCatProgram.initCfg τPos) cEnd ∧
      cEnd.cat = τPos ∧
      matPowThresholdCatProgram.instr cEnd.label = .halt true) ∧
    (∃ cEnd,
      matPowThresholdCatProgram.Reaches Ineg.encode
        (matPowThresholdCatProgram.Running ((Ineg.encode.length + 1) ^ 18))
        (matPowThresholdCatProgram.initCfg τNeg) cEnd ∧
      cEnd.cat = τNeg ∧
      matPowThresholdCatProgram.instr cEnd.label = .halt false) := by
  intro entry Ipos Ineg τPos τNeg
  have hmem : Ipos ∈ MatPowThreshold := by
    rw [mem_MatPowThreshold]
    decide
  have hnmem : Ineg ∉ MatPowThreshold := by
    rw [mem_MatPowThreshold]
    decide
  obtain ⟨cPos, hrPos, -, -, -, hcatPos, hhaltPos⟩ :=
    matPowThresholdCatProgram_reaches Ipos τPos (by simp [τPos])
  obtain ⟨cNeg, hrNeg, -, -, -, hcatNeg, hhaltNeg⟩ :=
    matPowThresholdCatProgram_reaches Ineg τNeg (by simp [τNeg])
  exact ⟨⟨cPos, hrPos, hcatPos, by simpa [hmem] using hhaltPos⟩,
    ⟨cNeg, hrNeg, hcatNeg, by simpa [hnmem] using hhaltNeg⟩⟩

end CslibFrontierTests.Computability.Complexity.Classes.CatalyticSpace.MatrixPowering
