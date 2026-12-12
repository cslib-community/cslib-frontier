/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Tape
import CslibFrontier.Tactic.PolyTime

/-! Tape programs over infinite and empty alphabets, using the ordinary functional API. -/

set_option linter.privateModule false

namespace CslibFrontierTests.TapePolyTime

open Cslib.Turing Turing.MultiTapeTM

private def writeWordAndMove (input : BiTape (List Bool) × List Bool) : BiTape (List Bool) :=
  (input.1.write (some input.2)).moveRight

private def encEmpty : Empty ↪ List Bool := ⟨Empty.elim, fun value => value.elim⟩

example {Symbol : Type} (enc : Symbol ↪ List Bool) (tape : BiTape Bool) :
    ComputableInPolyTime writeWordAndMove
      (encProd (encBiTape encBits) encBits) (encBiTape encBits) ∧
    ComputableInPolyTime (fun values : List ℕ => (BiTape.mk₁ values.tail).head)
      (encList encUnary) (encSilentOption encUnary) ∧
    ComputableInPolyTime (fun values : List Symbol => StackTape.mapSome values.tail)
      (encList enc) (encStackTape enc) ∧
    ComputableInPolyTime
      (fun pair : Option (List Bool) × StackTape (List Bool) => StackTape.cons pair.1 pair.2)
      (encProd (encSilentOption encBits) (encStackTape encBits)) (encStackTape encBits) ∧
    ComputableInPolyTime (fun tape : BiTape Empty => tape.step (some none, .neg))
      (encBiTape encEmpty) (encBiTape encEmpty) ∧
    encStackTape encBool (StackTape.cons none StackTape.nil) = [] ∧
    (encStackTape encBool (StackTape.cons none (StackTape.mapSome [true]))).length = 6 ∧
    (encBiTape encBool tape).length ≤ 12 * tape.spaceUsed ∧
    ComputableInPolyTime (List.head? (α := Empty))
      (encList encEmpty) (encSilentOption encEmpty) ∧
    ComputableInPolyTime (List.isEmpty (α := Symbol)) (encList enc) encBool ∧
    ComputableInPolyTime
      (fun tape : BiTape (List Bool) =>
        if tape.left.toList.isEmpty then tape.moveRight else tape.moveLeft)
      (encBiTape encBits) (encBiTape encBits) :=
  ⟨by unfold writeWordAndMove; fun_prop, by fun_prop, by fun_prop, by polytime,
    by fun_prop, by decide, by decide, length_encBiTape_le encBool tape (bound := 1) (by simp),
    by fun_prop, by fun_prop, by fun_prop⟩

end CslibFrontierTests.TapePolyTime
