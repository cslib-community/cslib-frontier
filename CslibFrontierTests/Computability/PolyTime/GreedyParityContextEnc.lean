/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify that the private `enc_structure` encodings match the former
-- nested-pair tuple encodings bit-for-bit.
import all CslibFrontier.Computability.PolyTime.CNF.GreedyParityContext

/-!
# Encoding-preservation tests for `Computability.PolyTime.CNF.GreedyParityContext`

Checked equalities confirming that `encAcc`, `encSelectIn`, and `encGreedyInStruct` produce the
exact same bitstrings as the former nested-pair tuple encodings.
-/

open Cslib.Logic.PL.CNF Cslib.Logic.PL.CNF.GreedyContext Turing.MultiTapeTM

example {C : Type} (encC : C ↪ List Bool) (c : C) (acc : SelectBestAcc) :
    encAcc encC ⟨c, acc⟩ = encProd encC encSelectBestAcc (c, acc) :=
  rfl

example {C : Type} (encC : C ↪ List Bool) (c : C) (width tupleLen : ℕ) (rows : List (List Bool)) :
    encSelectIn encC ⟨c, width, tupleLen, rows⟩ = encInput encC (c, width, tupleLen, rows) :=
  rfl

example {C : Type} (encC : C ↪ List Bool) (c : C) (rounds width tupleLen : ℕ)
    (rows : List (List Bool)) :
    encGreedyInStruct encC ⟨c, rounds, width, tupleLen, rows⟩ =
      encGreedyInput encC (c, rounds, width, tupleLen, rows) :=
  rfl
