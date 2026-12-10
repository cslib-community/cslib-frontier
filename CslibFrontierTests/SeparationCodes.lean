/-
Copyright (c) 2026 Anthropic, PBC, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Aviv Bar Natan, Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Cuts.Codes
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Cuts.Units
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Dealing.Instances
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.GroupProgram.Group
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Pieces.Program
import Mathlib.Data.Fin.VecNotation

/-! Concrete kernel-checked tests for arithmetic circuit separation primitives: unit framing,
side strings and code words, group-program encoding/flags/units, staged-tree heavy/piece
decompositions, and dealing row/group predicates. -/

set_option linter.privateModule false

namespace CslibFrontierTests.SeparationCodes

open Cslib.Circuits.Arithmetic.Separation.Cut

/-- Labels of one bit for the indices `Bool`. -/
private def lab : Bool → Cslib.BitString 1 := fun b => ![b]

/-- The index `true` has strings of two bits, and the index `false` has the empty string. -/
private def len : Bool → ℕ := fun b => if b then 2 else 0

/-- Two blocks with the indices `true` and `false`. -/
private def idx : Fin 2 → Bool := ![true, false]

/-- The string on the side: the label `1`, the string `11`, the label `0`, the empty string. -/
example : sideString lab len idx (fun _ _ => true) = [true, true, true, false] := by decide

/-- Its three units of two bits; the last one holds the `1` that ends the string. -/
example : codeWord lab len 2 3 idx (fun _ _ => true) =
    ![some ![true, true], some ![true, false], some ![true, false]] := by decide

example : (codeWord lab len 2 3 idx (fun _ _ => true) 1).bits = [true, false] := by decide

/-- The first unit alone does not determine the strings: it holds only the label and first bit. -/
example : codeWord lab len 2 1 idx (fun _ _ => true) =
    codeWord lab len 2 1 idx (fun k b => k = 0 ∧ b.val = 0) := by decide

/-- One bit in units of two bits: a single unit, the bit followed by the `1`. -/
example : unitCount 2 [true] = 1 ∧ unitsOf 2 [false] 0 = some ![false, true] ∧
    unitsOf 2 [false] 1 = none := by decide

/-- Two bits fill a unit, so the `1` goes into a second unit, followed by a zero. -/
example : unitCount 2 [true, true] = 2 ∧ unitsOf 2 [true, true] 0 = some ![true, true] ∧
    unitsOf 2 [true, true] 1 = some ![true, false] := by decide

/-- The empty string has one unit, distinguishing it from `[false]`. -/
example : unitsOf 2 [] 0 = some ![true, false] ∧ unitsOf 2 [] ≠ unitsOf 2 [false] :=
  ⟨by decide, (unitsOf_injective Nat.zero_lt_two).ne (by decide)⟩

/-- The bits of a word over `Fin 2`, each letter coded by two bits. -/
example : bitsOf (fun a : Fin 2 => ![a = 1, true]) [0, 1] = [false, true, true, true] := by
  decide

end CslibFrontierTests.SeparationCodes

namespace CslibFrontierTests.SeparationGroupPrograms

open Cslib.Circuits.Arithmetic.Separation.Interpreter
  Cslib.Circuits.Arithmetic.Separation.Interpreter.Tree
  Cslib.Circuits.Arithmetic.Separation.GroupProgram
  Cslib.Circuits.Arithmetic.Separation.Dealing
  Cslib.Circuits.Arithmetic.Separation.Cut

private def script₂ : List Instruction := [.agree [true] [false], .fixed [true, true] [false]]

example : scriptEnc [true] [true, false] script₂ =
    .cons (.cons (ofBits [true]) (ofBits [true, false]))
      (listT [.cons (num 2) (.cons (ofBits [true]) (ofBits [false])),
        .cons (num 3) (.cons (ofBits [true, true]) (ofBits [false]))]) := rfl

example : (Instruction.role 0 2 [[[true]]] [[[false], [true]]]).cost 5 3 = 26 := by decide

example : (flagAllows 0 false, flagAllows 0 true, flagAllows 1 false, flagAllows 1 true,
    flagAllows 2 false) = (true, false, false, true, true) := rfl

/-- Three bits in units of two bits at two keys: the second unit is padded; one key overflows. -/
example : (putUnits 2 [[true], [false]] [true, false, true] .nil).map
      (fun t => (tget [true] t, tget [false] t)) =
      [(ofBits [true, false], ofBits [true, false])] ∧
    putUnits 2 [[true]] [true, false, true] .nil = [] := by decide

/-- Indices below `2`, row flags, row-validity boundary, and `OneIn` boundary. -/
example : indicesBelow (2 : Fin 4) = [0, 1] ∧
    List.ofFn (rowFlag (A := 4) ⟨false, 1, 3⟩) = [0, 1, 2, 1] ∧
    flagsTree (⟨false, 1, 3⟩ : RowData 4) =
      listT [Tree.num 1, Tree.num 2, Tree.num 1, Tree.num 0] ∧
    RowValidAfter 1 (⟨false, 1, 3⟩ : RowData 4) ∧
    ¬RowValidAfter 2 (⟨false, 1, 3⟩ : RowData 4) ∧
    OneIn (fun (_ : Unit) (d : Bool) => d) id true () := by decide

example : ¬OneIn (fun (_ : Unit) (_ : Bool) => ()) id () () := by
  rw [oneIn_iff, not_not]

end CslibFrontierTests.SeparationGroupPrograms

namespace CslibFrontierTests.SeparationPieces

open Finset Cslib Cslib.Circuits Cslib.Circuits.Arithmetic.Separation.Pieces

/-- The 5-node staged tree `0, 1 ↦ 2 ↦ 4` and `3 ↦ 4`. -/
private def tree : StagedTree (Fin 5) where
  parent := ![2, 2, 4, 4, 4]
  stage := ![0, 0, 1, 1, 2]
  depth := 2
  root := 4
  stage_le := by decide
  stage_eq_depth_iff {p} := by revert p; decide
  stage_parent {p} := by revert p; decide

private def g : Fin 5 → ℕ := ![1, 0, 0, 0, 0]
private def u : Fin 5 → ℕ := ![0, 0, 0, 1, 0]

/-- Node `3` is heavy and `2` is light, partitioning nodes into pieces `{0, 1, 2}`, `{3}`, `{4}`. -/
example : tree.Heavy g u 1 1 3 3 ∧ ¬tree.Heavy g u 1 1 3 2 ∧
    (List.finRange 5).map (tree.piece g u 1 1 3) = [0, 0, 0, 1, 2] := by decide

end CslibFrontierTests.SeparationPieces
