/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import all CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.SignedProgram
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.SignedProgram.Encoding
import CslibFrontier.Computability.Circuit.Boolean.SignedVerifier

/-! Multiplicity, padding, input tape boundaries and malformed program prefixes for the
clocked signed workload. -/

set_option linter.privateModule false

open Turing.MultiTapeCTM.SignedProgram

private def row (q : ℕ) (symbol : Option Bool) (i : Instruction 0) : Rule 0 :=
  ⟨⟨q, symbol, Fin.elim0⟩, i⟩

private def moveTo (q : ℕ) (d : SignType) : Move 0 := ⟨q, d, Fin.elim0⟩

private def duplicateBranch : Program where
  tapes := 0
  rules := [row 0 (some true) (.branch (moveTo 1 0) (moveTo 1 0)),
    row 1 (some true) (.halt (some true))]
  uniqueKeys := by decide

-- Both branch occurrences reach the same state. Each path has one valid halt bit, zero.
example : duplicateBranch.pathCount [true] 1 = 0 ∧ duplicateBranch.pathCount [true] 2 = 2 ∧
    duplicateBranch.verifies [true] ![false, false] true ∧
    duplicateBranch.verifies [true] ![true, false] true ∧
    !duplicateBranch.verifies [true] ![true, true] true ∧
    !duplicateBranch.verifies [true] ![true, false, true] true := by decide

-- Moving two cells left of the first input bit and one cell right is still on blank.
private def crossLeft : Program where
  tapes := 0
  rules := [row 0 (some true) (.step (moveTo 1 (-1))), row 1 none (.step (moveTo 2 (-1))),
    row 2 none (.step (moveTo 3 1)), row 3 none (.step (moveTo 4 1)),
    row 4 (some true) (.halt (some false))]
  uniqueKeys := by decide

example : crossLeft.pathCount [true] 5 = -1 ∧ crossLeft.pathCount [false] 5 = 0 := by decide

-- This payload starts with false. The program sees the true first bit of its own encoded prefix.
example : duplicateBranch.pathCount (duplicateBranch.encode ++ [false]) 2 = 2 := by decide

private def workTape : Program where
  tapes := 1
  rules := [⟨⟨0, none, ![none]⟩, .step ⟨1, 0, ![(some true, 1)]⟩⟩,
    ⟨⟨1, none, ![none]⟩, .step ⟨2, 0, ![(some false, -1)]⟩⟩,
    ⟨⟨2, none, ![some true]⟩, .step ⟨3, 0, ![(none, 0)]⟩⟩,
    ⟨⟨3, none, ![none]⟩, .halt (some true)⟩]
  uniqueKeys := by decide

-- Write before moving, return to the written cell and erase it to blank.
example : workTape.pathCount [] 4 = 1 := by decide

example (payload : List Bool) : decode (workTape.encode ++ payload) = some workTape :=
  decode_encode_append _ _

private def frame (fields : List ℕ) : List Bool :=
  let body := fields.flatMap List.unaryCode
  List.unaryCode body.length ++ body

-- Duplicate keys, an unknown opcode, an unused body field and a truncated frame.
example : (decode (frame [0, 2, 0, 2, 0, 1, 0, 2, 0, 1])).isNone ∧
    (decode (frame [0, 1, 0, 2, 3])).isNone ∧ (decode (frame [0, 0, 0])).isNone ∧
    (decode [true, false]).isNone := by decide

example : signedWitness (fun _ : Fin 0 => false) = 0 := rfl

open Cslib.Circuits Cslib.Circuits.Boolean

-- The next circuit construction can plug into the signed-network compiler by proving these
-- two verifier outputs. This also checks the public-input and sign ordering over every field.
example {ℓ : ℕ} (R : Type) [CommRing R] (c : Circuit (fullSignature 2 Bool) (ℓ + ℓ ^ 100) 2)
    (hc : ∀ (x : Fin ℓ → Bool) (y : Fin (ℓ ^ 100) → Bool),
      c.eval fullInterpretation (Fin.append x y) =
        ![signedVerifier x y true, signedVerifier x y false])
    (x : Fin ℓ → Bool) : signedPathCount R (g := ℓ ^ 100) c x = (signedWitness x : R) := by
  rw [← map_signedPathCount (Int.castRingHom R)]
  apply congrArg (Int.castRingHom R)
  rw [signedWitness_eq_sum_verifier]
  simp [signedPathCount, hc]
