/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: candidate

import CslibFrontier.Foundations.Algebra.Group.StraightLineProgram
import Mathlib.Data.Fintype.Perm

/-!
# Group straight-line programs: checked executable witnesses

Checks for `CslibFrontier/Foundations/Algebra/Group/StraightLineProgram.lean`:

* Concrete evaluation of a 5-gate group circuit over `Equiv.Perm (Fin 3)` exercising `.gen`,
  `.inv`, `.mul`, non-commutativity, and argument order (changing under `inv ↦ id`, under reversed
  `.mul`, and under both together).
* Empty-generator and trivial-group boundary witness exercising `.one` over
  `∅ : Set (Equiv.Perm (Fin 1))`.
-/

-- This regression module checks ordinary imports and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.Algebra.Group.StraightLineProgram

open Cslib.Circuits Cslib.Group.StraightLineProgram

private abbrev S3 := Equiv.Perm (Fin 3)

/-- Standard generators of `S₃`: the transposition `(0 1)` of order `2` and the 3-cycle
`(0 1 2) = (0 1) * (1 2)` of order `3` (under left-action composition `(f * g) x = f (g x)`). -/
private def genS3 : Fin 2 → S3
  | 0 => Equiv.swap 0 1
  | 1 => Equiv.swap 0 1 * Equiv.swap 1 2

/-- 5-gate group circuit computing `(gen 1)⁻¹ * (gen 0 * gen 1)` in `S₃`. -/
private def sampleCircuit : Circuit (groupSignature (Fin 2)) 0 1 :=
  let p0 : Program (groupSignature (Fin 2)) 0 0 := .empty
  let p1 := p0.gate ⟨.gen 0, Fin.elim0⟩
  let p2 := p1.gate ⟨.gen 1, Fin.elim0⟩
  let p3 := p2.gate ⟨.mul, fun i ↦ if i = 0 then .gate 0 else .gate 1⟩
  let p4 := p3.gate ⟨.inv, fun _ ↦ .gate 1⟩
  let p5 := p4.gate ⟨.mul, fun i ↦ if i = 0 then .gate 3 else .gate 2⟩
  ⟨p5, fun _ ↦ .gate 4⟩

/-- Concrete evaluation in `S₃` with `genS3 0 = (0 1)` and `genS3 1 = (0 1 2)`:
`(0 1 2)⁻¹ * ((0 1) * (0 1 2)) = (0 2)`. This value differs from the `inv ↦ id` evaluation
`(0 1 2) * ((0 1) * (0 1 2)) = (0 1)`, the reversed-`.mul` evaluation
`((0 1 2) * (0 1)) * (0 1 2)⁻¹ = (1 2)`, and their combination
`((0 1 2) * (0 1)) * (0 1 2) = (0 1)`. -/
example :
    sampleCircuit.size = 5 ∧
    sampleCircuit.eval (groupInterpretation genS3) Fin.elim0 0 = Equiv.swap 0 2 ∧
    sampleCircuit.eval (groupInterpretation genS3) Fin.elim0 0 =
      (genS3 1)⁻¹ * (genS3 0 * genS3 1) ∧
    sampleCircuit.eval (groupInterpretation genS3) Fin.elim0 0 ≠
      genS3 1 * (genS3 0 * genS3 1) ∧
    sampleCircuit.eval (groupInterpretation genS3) Fin.elim0 0 ≠
      (genS3 1 * genS3 0) * (genS3 1)⁻¹ ∧
    sampleCircuit.eval (groupInterpretation genS3) Fin.elim0 0 ≠
      (genS3 1 * genS3 0) * genS3 1 := by
  decide

/-- Empty-generator / trivial-group boundary witness: a 1-gate `.one` circuit over
`∅ : Set (Equiv.Perm (Fin 1))` evaluates to `1` in size `1 = (1 + Nat.log 2 1) ^ 2`. -/
private def oneCircuit : Circuit (groupSignature (∅ : Set (Equiv.Perm (Fin 1)))) 0 1 :=
  ⟨.gate .empty ⟨.one, Fin.elim0⟩, fun _ ↦ .gate 0⟩

example :
    oneCircuit.size = 1 ∧
    oneCircuit.eval (groupInterpretation Subtype.val) Fin.elim0 0 = 1 := by
  decide

end CslibFrontierTests.Foundations.Algebra.Group.StraightLineProgram
