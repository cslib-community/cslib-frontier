/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Equivalence
import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.OutputPrefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.PrepareClock
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.PrepareInput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Clock
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ExtendTapes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.InputFromTape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.OutputToTape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Sequential
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm

/-! # Tests for multi-tape probabilistic machine programs, clocks, and buffers -/

set_option linter.privateModule false

/-! ## MachinePrograms.lean -/

section
namespace CslibFrontierTests.MachinePrograms

open Cslib Turing
open Turing.MultiTapeMachine

private def emit (bit : Bool) (next : Option (Fin 3)) : Turing.Action 0 Bool (Fin 3) where
  inputTape := 0
  workTapes := Fin.elim0
  output := some bit
  state := next

-- Two distinct successors survive the nondeterministic conversion.
private def branches : MultiTapeMachine 0 Bool (Fin 3) Empty Set where
  initial := 0
  tr _ _ _ _ := {Action.step (emit false none) Empty.elim Empty.elim,
    Action.step (emit true none) Empty.elim Empty.elim}

example (bit : Bool) : branches.toNTM.Step (branches.initialConfig []).tapes
    ((emit bit none).apply (branches.initialConfig []).tapes) := by
  cases bit <;> simp [MultiTapeNTM.Step, MultiTapeMachine.toNTM, branches,
    MultiTapeMachine.initialConfig, Cfg.init, Action.emptyOracleEquiv]

private def stuck : MultiTapeMachine 0 Bool Unit Empty Set where
  initial := ()
  tr _ _ _ _ := ∅

-- Empty choices remain stuck, whereas halted configurations still have their self-loop.
example (next : Cfg 0 Bool Unit []) : ¬stuck.toNTM.Step (stuck.initialConfig []).tapes next := by
  simp [MultiTapeNTM.Step, MultiTapeMachine.toNTM, stuck,
    MultiTapeMachine.initialConfig, Cfg.init]

example (cfg : Config 0 Bool Unit Empty []) (h : cfg.tapes.state = none) :
    stuck.Step cfg cfg ∧ stuck.toNTM.Step cfg.tapes cfg.tapes := by
  simp [MultiTapeMachine.Step, MultiTapeNTM.Step, h]

-- Write one bit to each channel, submit only the true channel, then emit its first reply bit.
private def queryMachine : MultiTapeMachine 0 Bool (Fin 3) Bool Id where
  initial := 0
  tr state _ _ answer :=
    if state = 0 then
      .step { emit false (some 1) with output := none } (fun op => some op) (fun _ => 0)
    else if state = 1 then .query true 2
    else .step { emit false none with output := answer true } (fun _ => none) (fun _ => 0)

private abbrev Requests := List (Bool × List Bool)

private def query (op : Bool) (word : List Bool) :
    OracleComp (fun _ : Bool × List Bool => List Bool) (List Bool) :=
  OracleComp.query (op, word)

private def record (request : Bool × List Bool) : StateT Requests Id (List Bool) :=
  modifyGet fun requests => ([false, true], requests ++ [request])

-- The pending buffers survive clock exhaustion; submitting one clears only that channel.
example :
    (OracleComp.interpret record
      ((fun cfg => ((cfg.channels false).queryBuffer, (cfg.channels true).queryBuffer,
        (cfg.channels true).answer, (cfg.channels true).answerPos)) <$>
          queryMachine.runConfigFrom pure query 2 (queryMachine.initialConfig []))).run [] =
      (([false], [], [false, true], 0), [(true, [true])]) := by rfl

-- The machine reads the installed reply and writes its first bit. Later fuel makes no calls.
example : (OracleComp.interpret record (queryMachine.run pure query 7 [])).run [] =
    ([false], [(true, [true])]) := by rfl

-- An existing prefix does not affect the submitted query, its reply, or the private request log.
example : (OracleComp.interpret record ((fun cfg => cfg.tapes.output) <$>
    queryMachine.runConfigFrom pure query 7
      ((queryMachine.initialConfig []).prependOutput [true, false]))).run [(false, [])] =
    ([true, false, false], [(false, []), (true, [true])]) := by
  rw [MultiTapeMachine.runConfigFrom_prependOutput]
  rfl

-- Pause before the query and resume in the same hidden state, retaining the pending payload.
example :
    (OracleComp.interpret record (do
      let cfg ← queryMachine.runConfigFrom pure query 1 (queryMachine.initialConfig [])
      queryMachine.runFrom pure query 6 cfg)).run [] = ([false], [(true, [true])]) := by
  rw [← MultiTapeMachine.runFrom_add]
  rfl

-- Pausing after a query retains both its changed private state and an earlier request history.
example :
    (OracleComp.interpret record (do
      let cfg ← queryMachine.runConfigFrom pure query 2 (queryMachine.initialConfig [])
      queryMachine.runFrom pure query 5 cfg)).run [(false, [])] =
      ([false], [(false, []), (true, [true])]) := by rfl

private def randomBit : MultiTapePTM 0 Bool (Fin 3) where
  initial := 0
  tr _ _ _ _ bit := .step (emit bit none) Empty.elim Empty.elim

example : ProbComp.eval (randomBit.runClosed 1 []) =
    (Probability.PMF.uniformOfFintype Bool).map (fun bit => [bit]) := by
  simp [MultiTapePTM.runClosed, MultiTapePTM.run, MultiTapePTM.runFrom,
    MultiTapePTM.runConfigFrom, MultiTapeMachine.runConfigFrom, randomBit,
    MultiTapeMachine.initialConfig, Cfg.init, Config.step, Turing.Action.apply, emit]

-- Equal branches still consume one coin, and halt prevents a second coin from being consumed.
private def ignoreCoin : MultiTapePTM 0 Bool (Fin 3) where
  initial := 0
  tr _ _ _ _ _ := .step (emit true none) Empty.elim Empty.elim

private def countCoin (_ : Unit) : StateT ℕ Id Bool :=
  modifyGet fun count => (false, count + 1)

example :
    (OracleComp.interpret countCoin
      (ignoreCoin.run (OracleComp.query ()) (fun oracle => oracle.elim) 5 [])).run 0 =
      ([true], 1) := by rfl

-- The general conversion theorem applies to every deterministic machine and every clock.
example (machine : MultiTapeTM 2 Bool Unit) (fuel : ℕ) (input : List Bool) :
    Config.tapes <$>
        machine.toMachine.runConfigFrom (spec := unifSpec) pure (fun oracle => oracle.elim)
          fuel (machine.toMachine.initialConfig input) =
      pure (machine.runFrom (machine.initCfg input) fuel) := by
  have h := machine.toMachine.runConfigFrom_toTM (spec := unifSpec) fuel
    (machine.toMachine.initialConfig input)
  rw [MultiTapeTM.toMachine_toTM] at h
  exact h

end CslibFrontierTests.MachinePrograms
end

/-! ## MachineClock.lean -/

section
namespace CslibFrontierTests.MachineClock

open Cslib Turing MultiTapeMachine

private def echoForever : MultiTapePTM 0 Bool Bool Bool where
  initial := false
  tr state _ _ answer _ := if state then
    .step { inputTape := 0, workTapes := Fin.elim0, output := answer true, state := some false }
      (fun _ => none) (fun _ => 0)
    else .query true true

private abbrev Query := Unit ⊕ (Bool × List Bool)

private def spec : OracleSpec Query
  | .inl _ => Bool
  | .inr _ => List Bool

private def coin : OracleComp spec Bool := OracleComp.query (spec := spec) (.inl ())

private def query (op : Bool) (word : List Bool) : OracleComp spec (List Bool) :=
  OracleComp.query (spec := spec) (.inr (op, word))

private def record : (q : Query) → StateT ℕ Id (spec q)
  | .inl _ => pure false
  | .inr _ => modifyGet fun count => ([count % 2 == 0], count + 1)

private noncomputable def oracle (law : PMF Bool) : (q : Query) → StateT ℕ PMF (spec q)
  | .inl _ => fun s => law.map (fun bit => (bit, s))
  | .inr _ => fun s => PMF.pure ([s % 2 == 0], s + 1)

private def initial : Config 0 Bool Bool Bool [] :=
  { echoForever.initialConfig [] with
    channels := fun op => { queryBuffer := if op then [true, false] else [false] } }

private def tape (budget : ℕ) : ℤ → Option Bool :=
  tapeOfList (List.replicate budget true)

private def observe (cfg : Config 1 Bool (Clock.Control Bool) Bool []) :=
  (cfg.tapes.output, (cfg.channels false).queryBuffer, (cfg.channels true).queryBuffer,
    (cfg.channels true).answer, cfg.tapes.state, cfg.tapes.workTapePos 0)

-- Three source instructions submit two queries; extra fuel causes no further query after cutoff.
example : (OracleComp.interpret record (observe <$> echoForever.withClock.runConfigFrom
    coin query 12 (AuxiliaryTape.config initial (tape 3) 0 false))).run 7 =
    (([false], [false], [], [true], none, 3), 9) := by rfl

-- A zero budget stops before even the first source query and retains both pending buffers.
example : (OracleComp.interpret record (observe <$> echoForever.withClock.runConfigFrom
    coin query 4 (AuxiliaryTape.config initial (tape 0) 0 false))).run 7 =
    (([], [false], [true, false], [], none, 0), 7) := by rfl

-- A halted source is padded, a false cell stops the clock, and its head may start below zero.
example : (OracleComp.interpret record (observe <$> echoForever.withClock.runConfigFrom
    coin query 8 (AuxiliaryTape.config
      { initial with tapes := { initial.tapes with state := none, output := [true] } }
      (fun z => some (z == -1)) (-1) false))).run 7 =
    (([true], [false], [true, false], [], none, 0), 7) := by rfl

-- The distribution theorem has a concrete stateful query interpreter and arbitrary coin law.
example (law : PMF Bool) (budget padding s : ℕ) :
    (OracleComp.interpret (oracle law)
      (echoForever.withClock.runConfigFrom coin query (2 * budget + 1 + padding)
        (AuxiliaryTape.config initial (tape budget) 0 false))).run s =
      ((OracleComp.interpret (oracle law)
        (echoForever.runConfigFrom coin query budget initial)).run s).map
        (fun (final, s') => (AuxiliaryTape.stopped final (tape budget) budget, s')) := by
  simpa only [zero_add] using
    MultiTapePTM.run_interpret_runConfigFrom_withClock_add echoForever coin query (oracle law) law
      (fun s => congrArg (fun p => p.run s) (OracleComp.interpret_query (oracle law) (.inl ())))
      initial (tape budget) 0 budget padding s
      (fun i hi => by simp [tape, tapeOfList_ofNat, hi])
      (by simp [tape, tapeOfList_ofNat])

private def countCoins : (q : Query) → StateT ℕ Id (spec q)
  | .inl _ => modifyGet fun count => (false, count + 1)
  | .inr _ => pure []

-- Statelessness is essential: even a zero budget consumes the controller's stopping coin.
example : (OracleComp.interpret countCoins
      (echoForever.withClock.runFrom coin query 1
        (AuxiliaryTape.config initial (tape 0) 0 false))).run 0 ≠
    (OracleComp.interpret countCoins (echoForever.runFrom coin query 0 initial)).run 0 := by
  change (([], 1) : List Bool × ℕ) ≠ ([], 0)
  decide

-- Budget generation is a reusable functional certificate, including zero coefficient and degree.
example : MultiTapeTM.ComputableInPolyTime (MultiTapeTM.PolynomialClock.budget 0 7)
    MultiTapeTM.encBits MultiTapeTM.encBits := by fun_prop

example : MultiTapeTM.ComputableInPolyTime (MultiTapeTM.PolynomialClock.budget 5 0)
    MultiTapeTM.encBits MultiTapeTM.encBits := by fun_prop

end CslibFrontierTests.MachineClock
end

/-! ## MachineExtendTapes.lean -/

section
namespace CslibFrontierTests.MachineExtendTapes

open Cslib Turing MultiTapeMachine

private def writeCoin : MultiTapePTM 1 Bool Unit Bool where
  initial := ()
  tr _ _ _ _ coin := .step
    { inputTape := 0, workTapes := fun _ => (some coin, 1), output := some coin, state := none }
    (fun op => some op) (fun _ => -1)

private def spec : OracleSpec Unit := fun _ => Bool

private def coin : OracleComp spec Bool := OracleComp.query ()

private def countCoins : (q : Unit) → StateT ℕ Id (spec q) :=
  fun _ => modifyGet fun state => (true, state + 1)

private def initial : Config 1 Bool Unit Bool [] :=
  { writeCoin.initialConfig [] with
    channels := fun _ => { queryBuffer := [false], answer := [true], answerPos := 2 } }

private def extraTapes : Fin 3 → ℤ → Option Bool := fun _ _ => some false

private def extraPos : Fin 3 → ℤ := fun _ => -3

private def observe (cfg : Config 3 Bool Unit Bool []) :=
  (cfg.tapes.output, cfg.tapes.state, cfg.tapes.workTapes 0 17, cfg.tapes.workTapePos 0,
    cfg.tapes.workTapes 1 0, cfg.tapes.workTapePos 1,
    cfg.tapes.workTapes 2 (-9), cfg.tapes.workTapePos 2,
    (cfg.channels true).queryBuffer, (cfg.channels true).answerPos)

-- Tape 1 is active; tapes 0 and 2 retain nonblank data and negative heads. One coin is counted.
example : (OracleComp.interpret countCoins
    (observe <$> (writeCoin.extendTapes (MultiTapeTM.tapeEmb (1 : Fin 3))).runConfigFrom
      coin (fun _ _ => pure []) 5
      (initial.embed (MultiTapeTM.tapeEmb (1 : Fin 3)) extraTapes extraPos))).run 4 =
    (([true], none, some false, -3, some true, 1, some false, -3, [false, true], 1), 5) := by
  rw [MultiTapePTM.runConfigFrom_embed]
  change (observe (Config.embed _ _ _ _), 5) = _
  simp [observe, Config.embed, MultiTapeTM.embed_tapeEmb,
    extraTapes, extraPos, initial, Config.step, Turing.Action.apply,
    initialConfig, Cfg.init]

end CslibFrontierTests.MachineExtendTapes
end

/-! ## MachineIOBuffer.lean -/

section
namespace CslibFrontierTests.MachineIOBuffer

open Cslib Turing MultiTapeMachine

private def advance (direction : SignType) : MultiTapePTM 0 Bool Unit Bool where
  initial := ()
  tr _ _ _ _ bit := .step
    { inputTape := direction, workTapes := Fin.elim0, output := some bit, state := some () }
    (fun op => if op then some bit else none) (fun _ => -1)

private def spec : OracleSpec Unit := fun _ => Bool

private def coin : OracleComp spec Bool := OracleComp.query ()

private def countCoins : (q : Unit) → StateT ℕ Id (spec q) :=
  fun _ => modifyGet fun state => (true, state + 1)

private def initial (position : Fin 2) : Config 0 Bool Unit Bool [] :=
  { tapes := { ((advance 0).initialConfig []).tapes with inputPos := position, output := [false] }
    channels := fun _ => { queryBuffer := [false], answer := [true], answerPos := 2 } }

private def observeInput (cfg : Config 2 Bool Unit Bool [true, false]) :=
  (cfg.tapes.inputPos.val, cfg.tapes.workTapePos 0, cfg.tapes.workTapePos 1, cfg.tapes.output,
    (cfg.channels false).queryBuffer, (cfg.channels true).queryBuffer,
    (cfg.channels true).answerPos)

-- Repeated left moves at the left end stay at -1 on both virtual tapes. The real head stays at 2.
example : (OracleComp.interpret countCoins (observeInput <$>
    (advance (-1)).inputFromTape.runConfigFrom coin (fun _ _ => pure []) 3
      (InputFromTape.config true (initial 0) [true, false] 2))).run 4 =
    ((2, -1, -1, [false, true, true, true], [false], [false, true, true, true], -1), 7) := by
  rw [MultiTapePTM.runConfigFrom_inputFromTape]
  rfl

-- At the right end of the empty input, repeated right moves stay at cell zero.
example : (OracleComp.interpret countCoins (observeInput <$>
    (advance 1).inputFromTape.runConfigFrom coin (fun _ _ => pure []) 3
      (InputFromTape.config false (initial 1) [true, false] 2))).run 4 =
    ((2, 0, 0, [false, true, true, true], [false], [false, true, true, true], -1), 7) := by
  rw [MultiTapePTM.runConfigFrom_inputFromTape]
  rfl

private def observeOutput (cfg : Config 1 Bool Unit Bool []) :=
  (cfg.tapes.output, cfg.tapes.workTapePos 0, cfg.tapes.workTapes 0 0,
    cfg.tapes.workTapes 0 1, cfg.tapes.workTapes 0 3, cfg.tapes.workTapes 0 4,
    (cfg.channels false).queryBuffer, (cfg.channels true).queryBuffer)

-- Existing output is retained in the buffer, followed by all three new bits, with no real output.
example : (OracleComp.interpret countCoins (observeOutput <$>
    (advance 0).outputToTape.runConfigFrom coin (fun _ _ => pure []) 3
      (OutputToTape.config (initial 1)))).run 4 =
    (([], 4, some false, some true, some true, none, [false], [false, true, true, true]), 7) := by
  rw [MultiTapePTM.runConfigFrom_outputToTape]
  rfl

end CslibFrontierTests.MachineIOBuffer
end

/-! ## MachineSequential.lean -/

section
namespace CslibFrontierTests.MachineSequential

open Cslib Turing MultiTapeMachine MultiTapeMachine.Sequential

private def action (output : Option Bool) (next : Option Bool) : Turing.Action 0 Bool Bool where
  inputTape := 0
  workTapes := Fin.elim0
  output := output
  state := next

-- Both channels receive the sampled bit. False takes an extra instruction before handoff.
private def prepare : MultiTapePTM 0 Bool Bool Bool where
  initial := false
  tr state _ _ _ bit := if state then
    .step (action none none) (fun _ => none) (fun _ => 0)
    else .step (action none (if bit then none else some true)) (fun _ => some bit) (fun _ => 0)

-- Query only the true channel and emit its reply, preserving the other channel's buffer.
private def respond : MultiTapePTM 0 Bool Bool Bool where
  initial := false
  tr state _ _ answer _ := if state then
    .step (action (answer true) none) (fun _ => none) (fun _ => 0)
    else .query true true

private abbrev Query := Unit ⊕ (Bool × List Bool)

private def spec : OracleSpec Query
  | .inl _ => Bool
  | .inr _ => List Bool

private def coin : OracleComp spec Bool := OracleComp.query (spec := spec) (.inl ())

private def query (op : Bool) (word : List Bool) : OracleComp spec (List Bool) :=
  OracleComp.query (spec := spec) (.inr (op, word))

private abbrev History := ℕ × List (Bool × List Bool)

-- Query replies depend on the number of coins already consumed, including the query instruction.
private def record (bit : Bool) : (q : Query) → StateT History Id (spec q)
  | .inl _ => modifyGet fun (count, requests) => (bit, (count + 1, requests))
  | .inr request => modifyGet fun (count, requests) =>
    ([count % 2 == 0], (count, requests ++ [request]))

private def observe (cfg : Config 0 Bool (Bool ⊕ Bool) Bool []) :=
  (cfg.tapes.output, (cfg.channels false).queryBuffer, (cfg.channels true).queryBuffer,
    (cfg.channels true).answer, cfg.tapes.state)

-- A one-instruction first phase hands off immediately. No dummy coin is drawn for spare fuel.
example : (OracleComp.interpret (record true) (observe <$>
    (prepare.seq respond).runConfigFrom coin query 4
      ((prepare.seq respond).initialConfig []))).run (7, [(false, [])]) =
    (([false], [true], [], [false], none), (10, [(false, []), (true, [true])])) := by rfl

-- The other branch takes two instructions and passes the same private state to the continuation.
example : (OracleComp.interpret (record false) (observe <$>
    (prepare.seq respond).runConfigFrom coin query 4
      ((prepare.seq respond).initialConfig []))).run (7, [(false, [])]) =
    (([true], [false], [], [true], none), (11, [(false, []), (true, [false])])) := by rfl

private theorem prepare_halts {S : Type} (oracle : (q : Query) → StateT S PMF (spec q))
    (input : List Bool) (s : S) : ∀ result ∈ ((OracleComp.interpret oracle
      (prepare.runConfigFrom coin query 2 (prepare.initialConfig input))).run s).support,
      result.1.tapes.state = none := by
  rintro ⟨final, s'⟩ hfinal
  simp only [MultiTapePTM.runConfigFrom, MultiTapeMachine.runConfigFrom, prepare,
    MultiTapeMachine.initialConfig, Cfg.init, Bool.false_eq_true, ↓reduceIte, bind_map_left,
    interp_norm, Probability.PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at hfinal
  obtain ⟨⟨bit, s₁⟩, _, hfinal⟩ := hfinal
  cases bit <;> aesop (add simp [Config.step, Turing.Action.apply, action])

private theorem respond_halts {S : Type} (oracle : (q : Query) → StateT S PMF (spec q))
    {input : List Bool} (cfg : Config 0 Bool Bool Bool input) (s : S) :
    ∀ result ∈ ((OracleComp.interpret oracle
      (respond.runConfigFrom coin query 2 (start respond cfg))).run s).support,
      result.1.tapes.state = none := by
  rintro ⟨final, s'⟩ hfinal
  simp only [MultiTapePTM.runConfigFrom, MultiTapeMachine.runConfigFrom, start, Cfg.withState,
    respond, Bool.false_eq_true, ↓reduceIte, bind_map_left, interp_norm,
    Probability.PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at hfinal
  obtain ⟨⟨_, s₁⟩, _, ⟨⟨answer, s₂⟩, _, hfinal⟩⟩ := hfinal
  aesop (add simp [Config.receive, Config.step, Turing.Action.apply, action])

-- Both halting hypotheses hold for every stateful probabilistic interpreter, not just a test coin.
example : prepare.HaltsWithin (fun choices => choices <$> coin) query 5 [] := by
  apply HaltsWithin.mono (fuel := 2) _ (by decide)
  intro S oracle s final s' hfinal
  exact prepare_halts oracle [] s (final, s') hfinal

example {S : Type} (oracle : (q : Query) → StateT S PMF (spec q)) (input : List Bool) (s : S) :
    (OracleComp.interpret oracle ((prepare.seq respond).runConfigFrom coin query 4
      ((prepare.seq respond).initialConfig input))).run s =
      ((OracleComp.interpret oracle
        (prepare.runConfigFrom coin query 2 (prepare.initialConfig input))).run s).bind
        (fun result => ((OracleComp.interpret oracle
          (respond.runConfigFrom coin query 2 (start respond result.1))).run result.2).map
          (fun (final, s') => (right final, s'))) := by
  exact MultiTapePTM.run_interpret_runConfigFrom_seq prepare respond coin query oracle
    (prepare.initialConfig input) 2 2 s (prepare_halts oracle input s)
    (fun result _ => respond_halts oracle result.1 result.2)

private def emitForever : MultiTapePTM 0 Bool Bool Bool where
  initial := false
  tr _ _ _ _ _ := .step (action (some true) (some false)) (fun _ => none) (fun _ => 0)

-- A clock alone does not justify composition: leftover first-phase time lets this continuation
-- emit three bits, whereas running it separately for its two-instruction clock emits only two.
example : (OracleComp.interpret (record true)
      ((prepare.seq emitForever).run (pure true) query 4 [])).run (0, []) ≠
    (OracleComp.interpret (record true) (do
      let cfg ← prepare.runConfigFrom (pure true) query 2 (prepare.initialConfig [])
      emitForever.runFrom (pure true) query 2 (start emitForever cfg))).run (0, []) := by
  change (([true, true, true], (0, [])) : List Bool × History) ≠ ([true, true], (0, []))
  decide

end CslibFrontierTests.MachineSequential
end

/-! ## MachineStateMap.lean -/

section
namespace CslibFrontierTests.MachineStateMap

open Cslib Turing Turing.MultiTapeMachine

-- The former public import still supports the original positional and named arguments.
example {k : ℕ} {Symbol State State' Oracle : Type} (e : State → State')
    (action : Action k Symbol State Oracle) :
    @Action.mapState k Symbol State State' Oracle e action =
      Action.mapState (e := e) action := rfl

example {k : ℕ} {Symbol State State' Oracle : Type} {input : List Symbol}
    (e : State → State') (cfg : Config k Symbol State Oracle input) :
    @Config.mapState k Symbol State State' Oracle input e cfg =
      Config.mapState (e := e) cfg := rfl

private abbrev Branches := ReaderT Bool Id

private def source : MultiTapeMachine 0 ℕ Bool Unit Branches where
  initial := false
  tr state _ _ _ coin := .query () (state ^^ coin)

private def target : MultiTapeMachine 0 ℕ Unit Unit Branches where
  initial := ()
  tr _ _ _ _ _ := .query () ()

private abbrev Request := Unit ⊕ (Unit × List ℕ)

private def spec : OracleSpec Request
  | .inl _ => Bool
  | .inr _ => List ℕ

private def choose {α : Type} (branches : Branches α) : OracleComp spec α :=
  branches <$> OracleComp.query (spec := spec) (.inl ())

private def query (op : Unit) (word : List ℕ) : OracleComp spec (List ℕ) :=
  OracleComp.query (spec := spec) (.inr (op, word))

-- The commuting tables are actual machines; no injectivity assumption hides the merged states.
private theorem map_run {input : List ℕ} (fuel : ℕ) (cfg : Config 0 ℕ Bool Unit input) :
    target.runConfigFrom choose query fuel (cfg.mapState (fun _ : Bool => ())) =
      Config.mapState (fun _ : Bool => ()) <$> source.runConfigFrom choose query fuel cfg := by
  apply runConfigFrom_mapState source target choose ?_ query (fun _ : Bool => ()) ?_ fuel cfg
  · intro α β f branches
    exact (Functor.map_map branches f (OracleComp.query (spec := spec) (.inl ()))).symm
  · intro state inp work answer
    funext coin
    rfl

private def record (request : Request) : StateT (List Request) Id (spec request) :=
  fun seen => match request with
  | .inl _ => (true, seen ++ [request])
  | .inr (_, word) => (word ++ [word.length], seen ++ [request])

private def initial : Config 0 ℕ Bool Unit [5] :=
  { source.initialConfig [5] with
    tapes := { (source.initialConfig [5]).tapes with output := [42] }
    channels := fun _ =>
      { queryBuffer := [3, 7], answer := [99], answerPos := -2 } }

-- Both choice calls remain, even though all target choices select the same action.
example :
    (OracleComp.interpret record
      ((fun cfg => (cfg.tapes.state, cfg.tapes.output,
        (cfg.channels ()).queryBuffer, (cfg.channels ()).answer,
        (cfg.channels ()).answerPos)) <$>
          target.runConfigFrom choose query 2 (initial.mapState (fun _ : Bool => ())))).run [] =
      ((some (), [42], [], [0], 0),
        [.inl (), .inr ((), [3, 7]), .inl (), .inr ((), [])]) := by
  rw [map_run]
  rfl

private def halted : Config 0 ℕ Bool Unit [5] :=
  { initial with tapes := { initial.tapes with state := none } }

-- Any fuel retains halted data and existing private history, without another request.
example (fuel : ℕ) :
    (OracleComp.interpret record
      (target.runConfigFrom choose query fuel (halted.mapState (fun _ : Bool => ())))).run
        [.inr ((), [88])] =
      (halted.mapState (fun _ : Bool => ()), [.inr ((), [88])]) := by
  rw [map_run, MultiTapeMachine.runConfigFrom_halted source choose query fuel halted rfl]
  rfl

end CslibFrontierTests.MachineStateMap
end
