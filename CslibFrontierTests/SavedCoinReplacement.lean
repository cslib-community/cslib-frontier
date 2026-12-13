/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.Substitution
import CslibFrontier.Computability.Probabilistic.Sampling

/-!
# Concrete coin-tape execution and support boundary tests

Checks concrete `MultiTapePTM.runCoins` execution across differing saved first coins and
support/non-support membership for `BitString.sampleList`.
-/

namespace CslibFrontierTests.SavedCoinReplacement

open Cslib Cslib.Probability Turing Turing.MultiTapePTM

private def machine : MultiTapePTM 0 Bool Bool Bool where
  initial := false
  tr state _ _ answer bit := if state then
    .step { inputTape := 0, workTapes := Fin.elim0, output := answer true, state := none }
      (fun _ => none) (fun _ => 0)
    else .query bit true

private def query (op : Bool) (word : List Bool) :
    OracleComp (fun _ : Bool × List Bool => List Bool) (List Bool) :=
  OracleComp.query (op, word)

private def record (q : Bool × List Bool) : StateT ℕ Id (List Bool) :=
  fun s => ([q.1], s + 1)

-- Selecting another saved first coin changes the output channel, while both runs increment state.
example : (OracleComp.interpret record (machine.runCoins query [true, false] [])).run 4 =
    ([true], 5) := rfl

example : (OracleComp.interpret record (machine.runCoins query [false, false] [])).run 4 =
    ([], 5) := rfl

-- Both 1-bit words lie in support, while a 2-bit word does not.
example : [false] ∈ (ProbComp.eval (BitString.sampleList [true].length)).support ∧
    [true] ∈ (ProbComp.eval (BitString.sampleList [true].length)).support ∧
    [false, true] ∉ (ProbComp.eval (BitString.sampleList [true].length)).support := by
  simp only [BitString.eval_sampleList, BitString.mem_support_uniformList_iff]
  decide

end CslibFrontierTests.SavedCoinReplacement
