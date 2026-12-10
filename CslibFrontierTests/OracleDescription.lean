/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Universal.Description
import
  CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Universal.Interpreter.Native

/-!
# Finite oracle-machine description and fixed-channel interpreter tests

Exercises an adaptive four-step oracle-machine description (`description`) through both its direct
`Desc.runOracle` trace and the fixed-channel Boolean/native interpreter (`run`, `artifact`), plus
zero-clock, malformed-tag, tight reply-prefix, channel-mismatch, and malformed-request boundaries.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.OracleDescription

open Cslib Cslib.Probability Turing Turing.MultiTapeMachine Turing.MultiTapeTM
open Turing.MultiTapePTM.Universal Turing.MultiTapePTM.Universal.NativeInterpreter

private def ordinary (next output : Option ℕ) : Turing.MultiTapeTM.Universal.Act where
  inputTape := 0
  workTapes := []
  output := output
  state := next

private def either (action : Act) : Branches := ⟨action, action⟩
private def noWork : Fin 0 → Option ℕ := Fin.elim0
private def oneAnswer (answer : Option ℕ) : Fin 1 → Option ℕ := fun _ => answer

private def description : Desc where
  tapes := 0
  states := 4
  operations := 1
  q₀ := 0
  table :=
    [ (key 0 none noWork (oneAnswer none), either (.query 0 1))
    , (key 1 none noWork (oneAnswer (some 7)),
        either (.step (ordinary (some 2) none) [some 7] []))
    , (key 2 none noWork (oneAnswer (some 7)), either (.query 0 3))
    , (key 3 none noWork (oneAnswer (some 9)),
        either (.step (ordinary none (some 9)) [] [])) ]

private noncomputable def handler (_operationAndRequest : Fin 1 × List ℕ) :
    StateT (List (List ℕ)) PMF (List ℕ) := fun log =>
  PMF.pure ((if log.isEmpty then [7] else [9]), log ++ [_operationAndRequest.2])

private abbrev Control := Option (Fin 4)
private def operation : Fin 1 := 0
private def machine : MultiTapePTM 0 ℕ Control (Fin 1) := description.toMachine
private def cfg₀ : Config 0 ℕ Control (Fin 1) [] := machine.initialConfig []
private def cfg₁ : Config 0 ℕ Control (Fin 1) [] := cfg₀.receive operation (some (1 : Fin 4)) [7]
private def cfg₂ : Config 0 ℕ Control (Fin 1) [] :=
  cfg₁.step (localAction 0 4 (ordinary (some 2) none))
    (fun op => [some 7].getD op.val none) (fun op => [].getD op.val 0)
private def cfg₃ : Config 0 ℕ Control (Fin 1) [] := cfg₂.receive operation (some (3 : Fin 4)) [9]
private def cfg₄ : Config 0 ℕ Control (Fin 1) [] :=
  cfg₃.step (localAction 0 4 (ordinary none (some 9)))
    (fun op => [].getD op.val none) (fun op => [].getD op.val 0)

@[simp] private theorem cfg₀_state : cfg₀.tapes.state = some (some (0 : Fin 4)) := rfl
@[simp] private theorem cfg₀_queryBuffer : (cfg₀.channels (0 : Fin 1)).queryBuffer = [] := rfl
@[simp] private theorem cfg₁_state : cfg₁.tapes.state = some (some (1 : Fin 4)) := rfl
@[simp] private theorem cfg₂_state : cfg₂.tapes.state = some (some (2 : Fin 4)) := rfl
@[simp] private theorem cfg₂_queryBuffer : (cfg₂.channels (0 : Fin 1)).queryBuffer = [7] := rfl
@[simp] private theorem cfg₃_state : cfg₃.tapes.state = some (some (3 : Fin 4)) := rfl
@[simp] private theorem cfg₄_output : cfg₄.tapes.output = [9] := rfl

private theorem transition₀ (coin : Bool) :
    machine.tr (some (0 : Fin 4)) cfg₀.tapes.inputSymbol
      cfg₀.tapes.workTapeSymbols cfg₀.answerSymbols coin =
      .query operation (some (1 : Fin 4)) := by
  change description.action (some (0 : Fin 4)) cfg₀.tapes.inputSymbol
    cfg₀.tapes.workTapeSymbols cfg₀.answerSymbols coin = _
  have hfind : description.table.find?
      (·.1 = key (0 : Fin 4).val cfg₀.tapes.inputSymbol
        cfg₀.tapes.workTapeSymbols cfg₀.answerSymbols) =
      some (key 0 none noWork (oneAnswer none), either (.query 0 1)) := rfl
  rw [Desc.action_of_find_eq_some description (0 : Fin 4) cfg₀.tapes.inputSymbol
    cfg₀.tapes.workTapeSymbols cfg₀.answerSymbols coin _ hfind]
  cases coin <;> rfl

private theorem transition₁ (coin : Bool) :
    machine.tr (some (1 : Fin 4)) cfg₁.tapes.inputSymbol
      cfg₁.tapes.workTapeSymbols cfg₁.answerSymbols coin =
      .step (localAction 0 4 (ordinary (some 2) none))
        (fun op => [some 7].getD op.val none) (fun op => [].getD op.val 0) := by
  change description.action (some (1 : Fin 4)) cfg₁.tapes.inputSymbol
    cfg₁.tapes.workTapeSymbols cfg₁.answerSymbols coin = _
  have hfind : description.table.find?
      (·.1 = key (1 : Fin 4).val cfg₁.tapes.inputSymbol
        cfg₁.tapes.workTapeSymbols cfg₁.answerSymbols) =
      some (key 1 none noWork (oneAnswer (some 7)),
        either (.step (ordinary (some 2) none) [some 7] [])) := rfl
  rw [Desc.action_of_find_eq_some description (1 : Fin 4) cfg₁.tapes.inputSymbol
    cfg₁.tapes.workTapeSymbols cfg₁.answerSymbols coin _ hfind]
  cases coin <;> rfl

private theorem transition₂ (coin : Bool) :
    machine.tr (some (2 : Fin 4)) cfg₂.tapes.inputSymbol
      cfg₂.tapes.workTapeSymbols cfg₂.answerSymbols coin =
      .query operation (some (3 : Fin 4)) := by
  change description.action (some (2 : Fin 4)) cfg₂.tapes.inputSymbol
    cfg₂.tapes.workTapeSymbols cfg₂.answerSymbols coin = _
  have hfind : description.table.find?
      (·.1 = key (2 : Fin 4).val cfg₂.tapes.inputSymbol
        cfg₂.tapes.workTapeSymbols cfg₂.answerSymbols) =
      some (key 2 none noWork (oneAnswer (some 7)), either (.query 0 3)) := rfl
  rw [Desc.action_of_find_eq_some description (2 : Fin 4) cfg₂.tapes.inputSymbol
    cfg₂.tapes.workTapeSymbols cfg₂.answerSymbols coin _ hfind]
  cases coin <;> rfl

private theorem transition₃ (coin : Bool) :
    machine.tr (some (3 : Fin 4)) cfg₃.tapes.inputSymbol
      cfg₃.tapes.workTapeSymbols cfg₃.answerSymbols coin =
      .step (localAction 0 4 (ordinary none (some 9)))
        (fun op => [].getD op.val none) (fun op => [].getD op.val 0) := by
  change description.action (some (3 : Fin 4)) cfg₃.tapes.inputSymbol
    cfg₃.tapes.workTapeSymbols cfg₃.answerSymbols coin = _
  have hfind : description.table.find?
      (·.1 = key (3 : Fin 4).val cfg₃.tapes.inputSymbol
        cfg₃.tapes.workTapeSymbols cfg₃.answerSymbols) =
      some (key 3 none noWork (oneAnswer (some 9)),
        either (.step (ordinary none (some 9)) [] [])) := rfl
  rw [Desc.action_of_find_eq_some description (3 : Fin 4) cfg₃.tapes.inputSymbol
    cfg₃.tapes.workTapeSymbols cfg₃.answerSymbols coin _ hfind]
  cases coin <;> rfl

private theorem runWith_uniformBool_bind_const {Query State α : Type}
    {spec : Query → Type} (oracle : (q : Query) → StateT State PMF (spec q))
    (next : Bool → ProbOracleComp spec α) (state : State) (target : PMF (α × State))
    (hnext : ∀ bit, ProbOracleComp.runWith oracle (next bit) state = target) :
    ProbOracleComp.runWith oracle
      (ProbOracleComp.sample (ProbComp.uniform Bool) >>= next) state = target := by
  rw [ProbOracleComp.runWith_sample_bind, ProbComp.eval_uniform]
  simpa only [hnext] using PMF.bind_const (PMF.uniformOfFintype Bool) target

private theorem run_description :
    ProbOracleComp.runWith handler (description.runOracle 4 []) [] =
      PMF.pure ([9], [[], [7]]) := by
  unfold Desc.runOracle MultiTapePTM.runOracle MultiTapePTM.run
  change ProbOracleComp.runWith handler
    (machine.runFrom (ProbOracleComp.sample (ProbComp.uniform Bool))
      (fun op word => ProbOracleComp.query (op, word)) 4 cfg₀) [] = _
  have h₀ : ProbOracleComp.runWith handler
      (machine.runFrom (ProbOracleComp.sample (ProbComp.uniform Bool))
        (fun op word => ProbOracleComp.query (op, word)) 4 cfg₀) [] =
      ProbOracleComp.runWith handler
        (machine.runFrom (ProbOracleComp.sample (ProbComp.uniform Bool))
          (fun op word => ProbOracleComp.query (op, word)) 3 cfg₁) [[]] := by
    rw [show 4 = 3 + 1 by omega, MultiTapePTM.runFrom_succ]
    simp only [cfg₀_state, Fin.isValue]
    apply runWith_uniformBool_bind_const
    intro bit
    simp [transition₀, handler, cfg₁, operation, cfg₀_queryBuffer]
  rw [h₀]
  have h₁ : ProbOracleComp.runWith handler
      (machine.runFrom (ProbOracleComp.sample (ProbComp.uniform Bool))
        (fun op word => ProbOracleComp.query (op, word)) 3 cfg₁) [[]] =
      ProbOracleComp.runWith handler
        (machine.runFrom (ProbOracleComp.sample (ProbComp.uniform Bool))
          (fun op word => ProbOracleComp.query (op, word)) 2 cfg₂) [[]] := by
    rw [show 3 = 2 + 1 by omega, MultiTapePTM.runFrom_succ]
    simp only [cfg₁_state, Fin.isValue]
    apply runWith_uniformBool_bind_const
    intro bit
    simp [transition₁, cfg₂]
  rw [h₁]
  have h₂ : ProbOracleComp.runWith handler
      (machine.runFrom (ProbOracleComp.sample (ProbComp.uniform Bool))
        (fun op word => ProbOracleComp.query (op, word)) 2 cfg₂) [[]] =
      ProbOracleComp.runWith handler
        (machine.runFrom (ProbOracleComp.sample (ProbComp.uniform Bool))
          (fun op word => ProbOracleComp.query (op, word)) 1 cfg₃) [[], [7]] := by
    rw [show 2 = 1 + 1 by omega, MultiTapePTM.runFrom_succ]
    simp only [cfg₂_state, Fin.isValue]
    apply runWith_uniformBool_bind_const
    intro bit
    simp [transition₂, handler, cfg₃, operation, cfg₂_queryBuffer]
  rw [h₂]
  change ProbOracleComp.runWith handler
    (machine.runFrom (ProbOracleComp.sample (ProbComp.uniform Bool))
      (fun op word => ProbOracleComp.query (op, word)) (0 + 1) cfg₃) [[], [7]] = _
  rw [MultiTapePTM.runFrom_succ]
  simp only [cfg₃_state, Fin.isValue]
  apply runWith_uniformBool_bind_const
  intro bit
  simp only [transition₃, MultiTapePTM.runFrom_zero, ProbOracleComp.runWith_pure]
  change PMF.pure (cfg₄.tapes.output, [[], [7]]) = PMF.pure ([9], [[], [7]])
  rw [cfg₄_output]

example : ProbOracleComp.runWith handler (description.runOracle 0 []) [] = PMF.pure ([], []) := by
  simp [description]

example : descLen ({ tapes := 0, states := 0, operations := 0, q₀ := 0, table := [] } : Desc) = 4 :=
  rfl

-- Invalid initial state tag enters the trap control and halts locally.
example (coin : Bool) :
    let malformed : Desc :=
      { tapes := 0, states := 1, operations := 1, q₀ := 1, table := description.table }
    malformed.action malformed.toMachine.initial none noWork (oneAnswer none) coin =
      haltAction 0 1 1 := by
  dsimp
  simp only [Fin.ofNat?_eq_none_of_not_lt 1 1 (by omega)]
  rfl

/-! ### Fixed-channel Boolean and retained native interpreter -/

private def runInput : RunInput := ⟨description, 4, [], 19⟩

private theorem handler_prefix_fits :
    ReplyPrefixFits handler runInput.fuel runInput.replyBits := by
  intro query log reply nextState hreply
  by_cases hlog : log.isEmpty
  · simp only [handler, hlog, PMF.mem_support_pure_iff, Prod.mk.injEq] at hreply
    rcases hreply with ⟨rfl, rfl⟩
    decide
  · simp only [handler, hlog, PMF.mem_support_pure_iff, Prod.mk.injEq] at hreply
    rcases hreply with ⟨rfl, rfl⟩
    decide

-- Tightness: an 18-bit budget fails on the reachable reply `[9]`.
example : ¬ ReplyPrefixFits handler 4 18 := by
  intro hfit
  have h := hfit (0, [7]) [[]] [9] [[], [7]] (by simp [handler])
  exact (by decide : ¬ (encList encUnary ([9] : List ℕ)).length ≤ 18) h

example :
    ProbOracleComp.runWith handler ((wordCodec 1).adapt (run 1 runInput)) [] =
      PMF.pure ([9], [[], [7]]) :=
  (runWith_eq_runOracle runInput handler [] handler_prefix_fits).trans run_description

example (log : List (List ℕ)) :
    ProbOracleComp.runWith (fun query : Fin 0 × List ℕ => Fin.elim0 query.1)
        ((wordCodec 0).adapt (run 0 ⟨description, 4, [], 19⟩)) log = PMF.pure ([], log) := by
  rw [run_of_operations_ne]
  · simp only [OracleCodec.adapt_pure, ProbOracleComp.runWith_pure]
  · simp [description]

example (log : List (List ℕ)) :
    ProbOracleComp.runWith handler ((wordCodec 1).adapt (run 1 ⟨description, 0, [], 19⟩)) log =
      PMF.pure ([], log) := by
  simp only [Turing.MultiTapePTM.Universal.run_zero, OracleCodec.adapt_pure,
    ProbOracleComp.runWith_pure]

-- A malformed framed request returns `[]` without invoking the handler.
example (log : List (List ℕ)) :
    (wordCodec 1).wordOracle handler ((0, [true]) : Fin 1 × List Bool) log =
      PMF.pure ([], log) := by
  have hdec : (wordCodec 1).decodeQuery ((0, [true]) : Fin 1 × List Bool) = none := by
    simp [wordCodec, PartialDecoder.ofDecoder, PartialDecoder.checked,
      unaryListDecoder, Decoder.list, Decoder.unary, frames_of_ne_nil, undelimit,
      dropDelimited, encList_cons, encList_nil, encUnary_apply, delimit]
  rw [OracleCodec.wordOracle_of_decodeQuery_eq_none (wordCodec 1) handler hdec]
  rfl

example :
    ProbOracleComp.runWith handler
        ((wordCodec runInput.desc.operations).adapt
          (unaryListDecoder.decode <$>
            (artifact runInput.desc.operations).machine.runOracle
              ((artifact runInput.desc.operations).time runInput) (eRunInput runInput))) [] =
      PMF.pure ([9], [[], [7]]) := by
  calc
    _ = ProbOracleComp.runWith handler
        (runInput.desc.runOracle runInput.fuel runInput.input) [] :=
      runWith_artifact_eq_runOracle runInput handler [] handler_prefix_fits
    _ = PMF.pure ([9], [[], [7]]) := by
      simpa only [runInput] using run_description

example (log : List (List ℕ)) :
    ProbOracleComp.runWith (fun q : Fin 0 × List Bool => Fin.elim0 q.1)
        ((artifact 0).machine.runOracle ((artifact 0).time runInput) (eRunInput runInput)) log =
      PMF.pure (encList encUnary [], log) := by
  rw [Turing.MultiTapePTM.Internal.NativeOracleProgram.time,
    ((artifact 0).computes runInput).runOracle, run_of_operations_ne 0 runInput (by decide)]
  simp

end CslibFrontierTests.OracleDescription
