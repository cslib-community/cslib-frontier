/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.StepMachine

/-! # Tests for catalytic step machines and catalytic counter programs

Concrete boundary witnesses for `StepDir`, `optOfBits`, `flipBitList`, `CatalyticStepMachine`,
and `CatalyticCounterProgram`, including a `CatalyticCounterProgram.mem_CL` witness.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.CatalyticSpace.StepMachine

open Cslib.Complexity
open Cslib.Complexity.CatalyticStep

example : StepDir.ofBits StepDir.left.bit0 StepDir.left.bit1 = .left := rfl
example : StepDir.ofBits StepDir.stay.bit0 StepDir.stay.bit1 = .stay := rfl
example : StepDir.ofBits StepDir.right.bit0 StepDir.right.bit1 = .right := rfl
example : optOfBits (optBit0 (some true)) (optBit1 (some true)) = some true := rfl
example : optOfBits (optBit0 none) (optBit1 none) = none := rfl

example : flipBitList [true, false] 0 = [false, false] := rfl
example : flipBitList [true, false] 2 = [true, false] := rfl
example : flipBitList [] 0 = [] := rfl

example :
    ({w : List Bool | w[0]? = some true} : Set (List Bool)) ∈
      CL (Function.Embedding.refl (List Bool)) := by
  let P : CatalyticCounterProgram :=
    { code := [.inRead (.const 0) 1 2 2, .halt true, .halt false], registers := 0 }
  refine P.mem_CL 0 0 fun w τ _ => ?_
  have hrun0 : P.Running 1 (P.initCfg τ) := by
    refine ⟨fun x hx => by simp [P, CatalyticCounterProgram.initCfg] at hx, rfl,
      by simp [P, CatalyticCounterProgram.initCfg], fun b hb => ?_⟩
    simp [P, CatalyticCounterProgram.instr, CatalyticCounterProgram.initCfg] at hb
  by_cases h0 : w[0]? = some true
  · have hstep : P.exec w (P.initCfg τ) = ⟨1, [], τ⟩ := by
      simp [P, CatalyticCounterProgram.exec, CatalyticCounterProgram.instr,
        CatalyticCounterProgram.initCfg, h0]
    refine ⟨⟨1, [], τ⟩, .step hrun0 (hstep ▸ .refl _),
      fun x hx => by simp at hx, rfl, by simp [P], rfl, ?_⟩
    simp [P, CatalyticCounterProgram.instr, h0]
  · have hstep : P.exec w (P.initCfg τ) = ⟨2, [], τ⟩ := by
      rcases hw : w[0]? with _ | b
      · simp [P, CatalyticCounterProgram.exec, CatalyticCounterProgram.instr,
          CatalyticCounterProgram.initCfg, hw]
      · cases b
        · simp [P, CatalyticCounterProgram.exec, CatalyticCounterProgram.instr,
            CatalyticCounterProgram.initCfg, hw]
        · exact absurd hw h0
    refine ⟨⟨2, [], τ⟩, .step hrun0 (hstep ▸ .refl _),
      fun x hx => by simp at hx, rfl, by simp [P], rfl, ?_⟩
    simp [P, CatalyticCounterProgram.instr, h0]

end CslibFrontierTests.Computability.Complexity.Classes.CatalyticSpace.StepMachine
