/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Savitch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words

/-!
# Savitch's theorem: concrete word, `sinkReach`, and `encSearch` layout checks
-/

set_option linter.privateModule false

namespace CslibFrontierTests.LogSpaceSavitch

open Cslib.Turing Turing Turing.MultiTapeTM
open Turing.MultiTapeNTM.ConfigurationGraph Turing.MultiTapeNTM.SquareSavitch
open Cslib.BitString (lowBits)

example :
    lowBits 4 5 = [true, false, true, false] ∧
    ofBits (lowBits 6 37) = 37 ∧
    (lowBits 3 0, lowBits 0 0) = ([false, false, false], []) := by
  decide

private def acceptAction : Action 0 Bool Unit :=
  { inputTape := 0, workTapes := Fin.elim0, output := some true, state := none }

private def acceptMachine : MultiTapeNTM 0 Bool Unit where
  q₀ := ()
  Tr _ _ _ a := a = acceptAction

private theorem accepts_acceptMachine (w : List Bool) : acceptMachine.Accepts w := by
  have hstep : acceptMachine.Step (acceptMachine.initCfg w)
      (acceptAction.apply (acceptMachine.initCfg w)) := ⟨acceptAction, rfl, rfl⟩
  refine ⟨⟨(RelSeries.singleton _ _).cons (acceptMachine.initCfg w) hstep, rfl⟩, ?_, ?_⟩ <;>
    simp [acceptAction]

-- A zero-space recognizer reports no overflow and accepts under `sinkReach`.
example (w : List Bool) :
    sinkReach acceptMachine true (roundRadix Unit w.length 1) w = false ∧
    sinkReach acceptMachine false (roundRadix Unit w.length 1) w = true :=
  ⟨Bool.eq_false_iff.mpr fun h => not_overflowReachable_of_runsInSpace (S := 0)
      (MultiTapeNTM.runsInSpace_zero_tapes _ _ _) le_rfl ((sinkReach_true_iff
        (card_lt_roundRadix (State := Unit) w.length 1)).mp h),
    (sinkReach_false_iff (card_lt_roundRadix (State := Unit) w.length 1)
      (not_overflowReachable_of_runsInSpace (S := 0) (MultiTapeNTM.runsInSpace_zero_tapes _ _ _)
        le_rfl)).mpr (accepts_acceptMachine w)⟩

-- `enc_structure` layout guard: named `SearchState` registers keep the encoded words.
example (s : SearchState) :
    encSearch s = encProd encNat (encSilentOption encBool) (s.radix, s.answer) := rfl

end CslibFrontierTests.LogSpaceSavitch
