/-
Copyright (c) 2026 Erik Demaine, Samuel Schlesinger, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Oracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.WithOracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.OraclePrograms

/-!
# Oracle machine replay, saved-coin replay, and halting evaluation tests

Covers adaptive transcript replay (`replayPrefix`/`replayOutput`/`oracleReplies`), native
saved-coin replay with external stateful handlers, and halting vs non-halting deterministic
oracle-machine evaluation (`OracleDesc`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.OracleReplay

open Cslib Turing MultiTapeMachine MultiTapeTM MultiTapePTM

/-! ### Adaptive transcript replay -/

private inductive Phase where
  | start | ask | copy | askAgain | finish
  deriving DecidableEq

private local instance : Fintype Phase :=
  ⟨{.start, .ask, .copy, .askAgain, .finish}, by intro phase; cases phase <;> simp⟩

private def phaseAction (output : Option Bool) (next : Option Phase) :
    Turing.Action 0 Bool Phase where
  inputTape := 0
  workTapes := Fin.elim0
  output := output
  state := next

private def replayMachine : MultiTapePTM 0 Bool Phase Unit where
  initial := .start
  tr state _ _ answer _ := match state with
    | .start => .step (phaseAction none (some .ask)) (fun _ => some true) (fun _ => 0)
    | .ask => .query () .copy
    | .copy => .step (phaseAction none (some .askAgain)) (fun _ => answer ()) (fun _ => 0)
    | .askAgain => .query () .finish
    | .finish => .step (phaseAction (answer ()) none) (fun _ => none) (fun _ => 0)

example :
    replayMachine.pendingRequest (replayMachine.replayPrefix [] [true] 1) = [true] ∧
    replayMachine.pendingRequest (replayMachine.replayPrefix [] [false, false, true] 3) =
      [false] ∧
    replayMachine.pendingRequest (replayMachine.replayPrefix [] [true, true, false] 3) = [true] ∧
    replayMachine.replayOutput [] [true, false, true, true, true, true] = [true] ∧
    replayMachine.replayOutput [] [false, true, false, false, false, true] = [false] ∧
    replayMachine.oracleReplies (fun w => !w.headD false) 7 [] =
      [false, false, false, true, false, false, false] := by
  decide

example :
    ((replayMachine.answerStep (fun q => [!q.2.headD false]))^[5]
      (FiniteConfig.init replayMachine.initial [])).tapes.output = [true] := by
  rw [← replayMachine.replayConfig_oracleReplies (fun w => !w.headD false) 5 []]
  decide

example :
    ComputableInPolyTime
      (fun p : List Bool × List Bool => replayMachine.replayOutput p.1 p.2)
      (encProd encBits encBits) encBits ∧
    ComputableInPolyTime
      (fun p : (List Bool × List Bool) × ℕ =>
        replayMachine.pendingRequest (replayMachine.replayPrefix p.1.1 p.1.2 p.2))
      (encProd (encProd encBits encBits) encUnary) encBits :=
  ⟨by fun_prop, by fun_prop⟩

/-! ### Saved-coin replay with external stateful handlers -/

private inductive SavedControl
  | branch
  | ask (op : Bool)
  | emit (op : Bool)
  deriving DecidableEq, Fintype

private def savedMachine : MultiTapePTM 0 Bool SavedControl Bool where
  initial := .branch
  tr state _ _ answer bit := match state with
    | .branch => .step
        { inputTape := 0, workTapes := Fin.elim0, output := none, state := some (.ask bit) }
        (fun _ => none) (fun _ => 0)
    | .ask op => .query op (.emit op)
    | .emit op => .step
        { inputTape := 0, workTapes := Fin.elim0, output := answer op, state := none }
        (fun _ => none) (fun _ => 0)

private def savedQuery (op : Bool) (word : List Bool) :
    OracleComp (fun _ : Bool × List Bool => List Bool) (List Bool) :=
  OracleComp.query (op, word)

private def record : (q : Bool × List Bool) → StateT ℕ Id (List Bool) :=
  fun _ => modifyGet fun count => ([count % 2 == 0], count + 1)

private def savedInitial : Config 0 Bool SavedControl Bool [] :=
  { savedMachine.initialConfig [] with
    channels := fun op => { queryBuffer := if op then [true, false] else [false] } }

private def observe (cfg : Config 1 Bool (ReplayWithOracle.Control SavedControl) Bool []) :=
  (cfg.tapes.output, (cfg.channels true).queryBuffer, (cfg.channels false).queryBuffer,
    (cfg.channels true).answer, cfg.tapes.state, cfg.tapes.workTapePos 0)

example :
    (OracleComp.interpret record (observe <$> savedMachine.replayWithOracle.runConfigFrom
      (pure false) savedQuery 7
        (AuxiliaryTape.config savedInitial (tapeOfList [true, false, true]) 0 none))).run 4 =
      (([true], [], [false], [true], none, 3), 5) ∧
    (OracleComp.interpret record (observe <$> savedMachine.replayWithOracle.runConfigFrom
      (pure true) savedQuery 9
        (AuxiliaryTape.config savedInitial (tapeOfList []) 0 none))).run 4 =
      (([], [true, false], [false], [], none, 0), 4) ∧
    (OracleComp.interpret record (observe <$> savedMachine.replayWithOracle.runConfigFrom
      (pure true) savedQuery 5 (AuxiliaryTape.config
        { savedInitial with tapes := { savedInitial.tapes with state := none, output := [false] } }
        (tapeOfList [true, false]) 0 none))).run 4 =
      (([false], [true, false], [false], [], none, 2), 4) :=
  ⟨rfl, rfl, rfl⟩

example (coins : List Bool) :
    savedMachine.replayWithOracle.runConfigFrom (pure false) savedQuery (2 * coins.length + 1)
        (AuxiliaryTape.config savedInitial (tapeOfList coins) 0 none) =
      (fun final => AuxiliaryTape.stopped final (tapeOfList coins) coins.length) <$>
        savedMachine.runConfigFromCoins savedQuery coins savedInitial := by
  simpa only [zero_add] using ReplayWithOracle.run_coins savedMachine savedQuery savedInitial
    coins (tapeOfList coins) 0 (fun i _ => by simp [tapeOfList_ofNat])
    (by simp [tapeOfList_ofNat])

private noncomputable def statefulHandler : (q : Bool × List Bool) → StateT ℕ PMF (List Bool) :=
  fun _ s => PMF.pure ([s % 2 == 0], s + 1)

example (fuel s : ℕ) :
    (OracleComp.interpret statefulHandler (savedMachine.replayWithOracle.runConfigFrom
      (pure true) savedQuery fuel
      (AuxiliaryTape.config savedInitial (tapeOfList [true]) 0 none))).run s =
    (OracleComp.interpret statefulHandler (savedMachine.replayWithOracle.runConfigFrom
      (pure false) savedQuery fuel
      (AuxiliaryTape.config savedInitial (tapeOfList [true]) 0 none))).run s :=
  ReplayWithOracle.run_interpret_coin_independent savedMachine (pure true) savedQuery
    statefulHandler (PMF.pure true) (fun _ => by simp) fuel _ s

/-! ### Deterministic oracle-machine halting evaluation -/

private def queryOne : Turing.MultiTapeTM.Universal.OracleDesc where
  tapes := 0
  initial := 0
  table :=
    [(⟨0, none, []⟩, .step ⟨.zero, [], none, some 1⟩ true),
     (⟨1, none, []⟩, .query 2 3),
     (⟨2, none, []⟩, .step ⟨.zero, [], some 7, none⟩ false),
     (⟨3, none, []⟩, .step ⟨.zero, [], none, some 3⟩ false)]

example : [7] ∈ queryOne.eval (· == 1) [] :=
  (queryOne.mem_eval_iff (· == 1) [] [7]).mpr ⟨3, rfl, rfl⟩

example : ¬ (queryOne.eval (· == 0) []).Dom := by
  intro h
  obtain ⟨out, hout⟩ := Part.dom_iff_mem.mp h
  obtain ⟨t, ht, _⟩ := (queryOne.mem_eval_iff (· == 0) [] out).mp hout
  have fixed : queryOne.step (· == 0) [] (queryOne.runFor (· == 0) [] 2) =
      queryOne.runFor (· == 0) [] 2 := rfl
  match t with
  | 0 => exact (by decide : ¬ (queryOne.runFor (· == 0) [] 0).ordinary.state = none) ht
  | 1 => exact (by decide : ¬ (queryOne.runFor (· == 0) [] 1).ordinary.state = none) ht
  | t + 2 =>
    rw [Turing.MultiTapeTM.Universal.OracleDesc.runFor, Function.iterate_add_apply,
      ← Turing.MultiTapeTM.Universal.OracleDesc.runFor, Function.iterate_fixed fixed] at ht
    exact (by decide : ¬ (queryOne.runFor (· == 0) [] 2).ordinary.state = none) ht

example : Turing.MultiTapeTM.Universal.OracleDesc.unaryQuery.evalUnary (· == 5) 5 =
    Part.some 1 := by
  rw [Turing.MultiTapeTM.Universal.OracleDesc.evalUnary_unaryQuery]
  rfl

example : Turing.MultiTapeTM.Universal.OracleDesc.unaryQuery.eval (· == 4) [1, 1, 1, 1, 1] =
    Part.some [] := by
  change Turing.MultiTapeTM.Universal.OracleDesc.unaryQuery.eval (· == 4) (List.replicate 5 1) =
    Part.some []
  rw [Turing.MultiTapeTM.Universal.OracleDesc.eval_unaryQuery]
  rfl

end CslibFrontierTests.OracleReplay
