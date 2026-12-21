/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.IP.CoinFixing
public import CslibFrontier.Computability.Complexity.Classes.SharpP.Space
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Configuration
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Configuration
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# Counting the accepting coins in polynomial space

This file computes, for a verifier machine, the number of coin values whose programs accept after
a history (`Cslib.Complexity.Interaction.accepted`), within space polynomial in the input and the
history. The counting resource theorem proved here
(`Cslib.Complexity.Interaction.computableInPolySpace_countAccepts`) bounds space only
(`Turing.MultiTapeTM.ComputableInPolySpace`) and states no explicit exponential bound on machine
time.

* A replay keeping only whether it is still live
  (`Cslib.Complexity.Interaction.aliveStep`) decides whether the program of given coins accepts
  after a history (`Cslib.Complexity.Interaction.accepts_eq_true_iff`), in polynomial time
  (`Cslib.Complexity.Interaction.computableInPolyTime_accepts`): it folds one instruction per
  coin over the configuration of the machine, whose storage grows by a bounded amount per
  instruction.
* The coin values are enumerated by the binary counter of the shared streaming count
  `Cslib.Complexity.streamAcceptCount`, and the accepting ones are counted with a binary accumulator
  (`Cslib.Complexity.Interaction.countAccepts`,
  `Cslib.Complexity.Interaction.countAccepts_eq_accepted`), within polynomial space
  (`Turing.MultiTapeTM.ComputableInPolySpace`,
  `Cslib.Complexity.Interaction.computableInPolySpace_countAccepts`).

## Main definitions

* `Cslib.Complexity.Interaction.accepts`: whether the program of given coins accepts.
* `Cslib.Complexity.Interaction.countAccepts`: the number of accepting coin values.

## Main results

* `Cslib.Complexity.Interaction.computableInPolyTime_accepts`: acceptance in polynomial time.
* `Cslib.Complexity.Interaction.countAccepts_eq_accepted`: the count of accepting coin values.
* `Cslib.Complexity.Interaction.computableInPolySpace_countAccepts`: the count in polynomial
  space.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

@[expose] public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM

namespace Interaction

/-! ### A live replay -/

/-- Histories, encoded as lists of pairs of words. -/
abbrev encHistory : History ↪ List Bool := encList (encProd encBits encBits)

/-- The state of a replay that only records whether it is still live: the configuration, the rest
of the history and liveness. -/
structure AliveState (k : ℕ) (Control Operation Entry : Type) where
  /-- Current finite machine configuration. -/
  config : MultiTapeMachine.FiniteConfig k Bool Control Operation
  /-- Remaining unconsumed history entries. -/
  rest : List Entry
  /-- Whether the replay is still live. -/
  live : Bool

noncomputable section

variable {k : ℕ} {Control Operation Entry : Type} [Finite Control] [Fintype Operation]

/-- Encoding of `AliveState` as `(config, (rest, live))`: framed finite configuration
(`encFiniteConfig`), framed remaining history (`encList encEntry`), and liveness bit
(`encBool`). -/
enc_structure encAliveState (encEntry : Entry ↪ List Bool) :
    AliveState k Control Operation Entry where
  config : (encFiniteConfig (k := k) (State := Control) (Oracle := Operation)),
  rest : (encList encEntry), live : encBool

/-- Finite observation bundle read by a single `instruction` step. -/
private structure InstructionObs (k : ℕ) (Control Operation : Type) where
  /-- Current control state (or `none` if halted). -/
  state : Option Control
  /-- Symbol currently under the input-tape head. -/
  inputSym : Option Bool
  /-- Symbols currently under the `k` work-tape heads. -/
  workSyms : Fin k → Option Bool
  /-- Current symbols under the oracle answer-channel heads. -/
  answerSyms : Operation → Option Bool
  /-- Random coin bit for the step. -/
  coin : Bool

omit [Fintype Operation] in
private instance [Finite Operation] : Finite (InstructionObs k Control Operation) :=
  Finite.of_injective
    (fun o : InstructionObs k Control Operation =>
      (o.state, o.inputSym, o.workSyms, o.answerSyms, o.coin))
    fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h => by cases h; rfl

/-- Private right-nested `encProd` framing for `InstructionObs`: `state` (`encFinite`),
`inputSym` (`encFinEnum`), `workSyms` (`encFinEnum`), `answerSyms` (`encFinite`), and `coin`
(`encBool`) in field order, matching the 5-tuple encoding in `computableInPolyTime_instruction`
bit-for-bit. -/
private enc_structure encInstructionObs : InstructionObs k Control Operation where
  state : (encFinite (Option Control)),
  inputSym : (encFinEnum (Option Bool)),
  workSyms : (encFinEnum (Fin k → Option Bool)),
  answerSyms : (encFinite (Operation → Option Bool)),
  coin : encBool

/-- Input bundle `(fuel, state, coin)` for a single live replay step. -/
private structure AliveStepIn (k : ℕ) (Control Operation Entry : Type) where
  /-- Unary step/message-length fuel bound. -/
  fuel : ℕ
  /-- Current live replay state. -/
  state : AliveState k Control Operation Entry
  /-- Random coin bit for the step. -/
  coin : Bool

/-- Private right-nested `encProd` framing for `AliveStepIn`: unary `fuel` (`encUnary`),
`state` (`encAliveState encEntry`), and `coin` (`encBool`) in field order. Purely private
flattened helper replacing `(ℕ × AliveState ...) × Bool` in `computableInPolyTime_answerFromHistory`
and `computableInPolyTime_aliveStep`; does not affect any public encoding. -/
private enc_structure encAliveStepIn (encEntry : Entry ↪ List Bool) :
    AliveStepIn k Control Operation Entry where
  fuel : encUnary,
  state : (encAliveState (k := k) (Control := Control) (Operation := Operation) encEntry),
  coin : encBool

end

section

variable {Entry : Type}

/-- Input bundle `(input, coins, history)` for a full live replay run. -/
private structure AliveRunIn (Entry : Type) where
  /-- Verifier input word. -/
  input : List Bool
  /-- Sequence of verifier random coins. -/
  coins : List Bool
  /-- Recorded interaction history. -/
  history : List Entry

/-- Private right-nested `encProd` framing for `AliveRunIn`: `input` (`encBits`), `coins`
(`encBits`), and `history` (`encList encEntry`) in field order, matching
`encProd encBits (encProd encBits (encList encEntry))` bit-for-bit. -/
private enc_structure encAliveRunIn (encEntry : Entry ↪ List Bool) :
    AliveRunIn Entry where
  input : encBits, coins : encBits, history : (encList encEntry)

end

variable {k : ℕ} {Control Operation Entry : Type} [DecidableEq Operation] [Inhabited Entry]
  (matchOp : Operation → Entry → Bool) (entryPair : Entry → List Bool × List Bool)
  (M : MultiTapePTM k Bool Control Operation)

/-- The instruction of `M` in the configuration `cfg` with the coin `b`, unless it has halted. -/
def instruction (cfg : MultiTapeMachine.FiniteConfig k Bool Control Operation) (b : Bool) :
    Option (MultiTapeMachine.Action k Bool Control Operation) :=
  cfg.tapes.state.map fun c =>
    M.tr c cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols b

/-- Answer a request on the channel `op` from the history, moving to the control state `next`, or
stop when the history is exhausted or sends another message. -/
def answerFromHistory (t : ℕ) (op : Operation) (next : Control)
    (s : AliveState k Control Operation Entry) : AliveState k Control Operation Entry :=
  let ⟨cfg, rest, _⟩ := s
  if rest.isEmpty then ⟨cfg, rest, false⟩
  else if matchOp op (rest.headD default) &&
      (entryPair (rest.headD default)).1 == (cfg.channels op).1 then
    ⟨cfg.receive op next ((entryPair (rest.headD default)).2.take t), rest.tail, true⟩
  else ⟨cfg, rest, false⟩

/-- The live replay step by its liveness and instruction. -/
def taggedStep (t : ℕ) :
    Bool × Option (MultiTapeMachine.Action k Bool Control Operation) →
      AliveState k Control Operation Entry → AliveState k Control Operation Entry
  | (false, _), s => s
  | (true, none), s => s
  | (true, some (.step action symbol move)), s =>
    let ⟨cfg, rest, _⟩ := s
    ⟨cfg.step action symbol move, rest, true⟩
  | (true, some (.query op next)), s => answerFromHistory matchOp entryPair t op next s

/-- One instruction of a live replay: `taggedStep` dispatched by liveness and `instruction`. -/
def aliveStep (t : ℕ) (s : AliveState k Control Operation Entry) (b : Bool) :
    AliveState k Control Operation Entry :=
  taggedStep matchOp entryPair t (s.live, instruction M s.config b) s

/-- The live replay of `M` on the input `x` with the coins `r` against the history `h`, its replies
truncated to the number of coins. -/
def aliveRun (x r : List Bool) (h : List Entry) : AliveState k Control Operation Entry :=
  r.foldl (aliveStep matchOp entryPair M r.length)
    ⟨MultiTapeMachine.FiniteConfig.init M.initial x, h, true⟩

/-- Whether the program of the coins `r` accepts after the history `h`: the replay is live, has
consumed the whole history and has output `[true]`. -/
def accepts (x r : List Bool) (h : List Entry) : Bool :=
  let s := aliveRun matchOp entryPair M x r h
  s.live && s.rest.isEmpty && decide (s.config.tapes.output = [true])

theorem aliveStep_of_false (t : ℕ)
    (cfg : MultiTapeMachine.FiniteConfig k Bool Control Operation) (h : List Entry) (b : Bool) :
    aliveStep matchOp entryPair M t ⟨cfg, h, false⟩ b = ⟨cfg, h, false⟩ := rfl

theorem foldl_aliveStep_false (t : ℕ) (l : List Bool)
    (cfg : MultiTapeMachine.FiniteConfig k Bool Control Operation) (h : List Entry) :
    l.foldl (aliveStep matchOp entryPair M t) ⟨cfg, h, false⟩ = ⟨cfg, h, false⟩ :=
  List.foldl_fixed' (aliveStep_of_false matchOp entryPair M t cfg h) l

section SingleProver

variable (MUnit : MultiTapePTM k Bool Control Unit)

/-- For a single-prover machine, `aliveStep` is `replayStep` where a failure stops the replay. -/
private theorem aliveStep_eq_replayStep (t : ℕ)
    (s : AliveState k Control Unit (List Bool × List Bool)) (b : Bool) :
    aliveStep (fun _ _ => true) id MUnit t s b =
      if s.live then
        match replayStep MUnit t (s.config, s.rest) b with
        | .ok p => ⟨p.1, p.2, true⟩
        | .error _ => ⟨s.config, s.rest, false⟩
      else s := by
  obtain ⟨cfg, rest, _ | _⟩ := s
  · rfl
  · simp only [aliveStep, instruction, replayStep, ite_true]
    cases cfg.tapes.state with
    | none => rfl
    | some c =>
      simp only [Option.map_some]
      cases MUnit.tr c cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols b with
      | step => rfl
      | query op next =>
        rcases rest with _ | ⟨⟨m, y⟩, rest⟩
        · rfl
        · simp only [taggedStep, answerFromHistory, Bool.true_and, id_eq, List.isEmpty_cons,
            Bool.false_eq_true, ite_false, List.headD_cons, List.tail_cons, beq_iff_eq]
          split_ifs with hm <;> simp

private theorem foldl_bind_error {α β γ : Type*} (f : β → γ → Except α β) (l : List γ) (e : α) :
    l.foldl (fun (acc : Except α β) x => acc.bind fun b => f b x) (.error e) = .error e :=
  List.foldl_fixed' (fun _ => rfl) l

/-- The live replay follows the replay while it succeeds, and freezes at the failing configuration
on the first error (recording the channel message when pausing on an empty history). -/
private theorem foldl_aliveStep (t : ℕ) (l : List Bool)
    (cfg : MultiTapeMachine.FiniteConfig k Bool Control Unit) (h : History) :
    match l.foldl (fun acc b => Except.bind acc fun p => replayStep MUnit t p b) (.ok (cfg, h))
    with
    | .ok p => l.foldl (aliveStep (fun _ _ => true) id MUnit t) ⟨cfg, h, true⟩ = ⟨p.1, p.2, true⟩
    | .error e =>
      (l.foldl (aliveStep (fun _ _ => true) id MUnit t) ⟨cfg, h, true⟩).live = false ∧
      (∀ m, e = some m →
        ((l.foldl (aliveStep (fun _ _ => true) id MUnit t) ⟨cfg, h, true⟩).config.channels ()).1
          = m) := by
  induction l generalizing cfg h with
  | nil => rfl
  | cons b l ih =>
    have hbind : (Except.ok (cfg, h)).bind (fun p => replayStep MUnit t p b) =
        replayStep MUnit t (cfg, h) b := rfl
    simp only [List.foldl_cons, aliveStep_eq_replayStep, ite_true, hbind]
    rcases hr : replayStep MUnit t (cfg, h) b with e | ⟨cfg', h'⟩
    · simp only [foldl_bind_error, foldl_aliveStep_false, true_and]
      rintro m rfl
      unfold replayStep at hr
      cases hst : cfg.tapes.state with
      | none => simp [hst] at hr
      | some c =>
        simp only [hst] at hr
        cases htr : MUnit.tr c cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
            cfg.answerSymbols b with
        | step => simp [htr] at hr
        | query op next =>
          cases h with
          | nil => simpa [htr] using hr
          | cons _ _ => simp only [htr] at hr; split_ifs at hr; cases hr
    · exact ih cfg' h'

private theorem aliveRun_spec (x r : List Bool) (h : History) :
    match simulate MUnit r.length x r h with
    | .ok p => aliveRun (fun _ _ => true) id MUnit x r h = ⟨p.1, p.2, true⟩
    | .error e =>
      (aliveRun (fun _ _ => true) id MUnit x r h).live = false ∧
      (∀ m, e = some m →
        ((aliveRun (fun _ _ => true) id MUnit x r h).config.channels ()).1 = m) :=
  foldl_aliveStep MUnit r.length r (MultiTapeMachine.FiniteConfig.init MUnit.initial x) h

/-- When the replay succeeds on `x`, `r`, `h`, the live replay stops at the same state and stays
live. -/
theorem aliveRun_of_simulate_ok {x r : List Bool} {h : History}
    {p : MultiTapeMachine.FiniteConfig k Bool Control Unit × History}
    (hsim : simulate MUnit r.length x r h = .ok p) :
    aliveRun (fun _ _ => true) id MUnit x r h = ⟨p.1, p.2, true⟩ := by
  simpa [hsim] using aliveRun_spec MUnit x r h

/-- When the replay pauses waiting for a reply to `m`, the live replay stops inactive with `m` on
channel `()`. -/
theorem aliveRun_of_simulate_error_some {x r : List Bool} {h : History} {m : List Bool}
    (hsim : simulate MUnit r.length x r h = .error (some m)) :
    ∃ cfg rem, aliveRun (fun _ _ => true) id MUnit x r h = ⟨cfg, rem, false⟩ ∧
      (cfg.channels ()).1 = m := by
  have hrun := aliveRun_spec MUnit x r h
  rcases hst : aliveRun (fun _ _ => true) id MUnit x r h with ⟨cfg, rem, live⟩
  simp_all

/-- **The live replay decides acceptance**: `accepts` holds exactly when the program of the coins
accepts after the history. -/
theorem accepts_eq_true_iff (x r : List Bool) (h : History) :
    accepts (fun _ _ => true) id MUnit x r h = true ↔
      outcome (coinProgram MUnit r.length x r) h = .done true := by
  have hrun := aliveRun_spec MUnit x r h
  rw [outcome_coinProgram]
  unfold accepts
  rcases hsim : simulate MUnit r.length x r h with e | ⟨cfg, rest⟩ <;> rw [hsim] at hrun
  · simp only [hrun.1, Bool.false_and, Bool.false_eq_true, false_iff]
    rcases e with _ | m <;> simp [Except.map, replayOutcome]
  · rw [hrun]
    cases rest <;> simp [Except.map, replayOutcome]

/-- `accepts_eq_true_iff` for any number of coins equal to the length of the coins. -/
private theorem accepts_eq_true_iff_of_length {x r : List Bool} {t : ℕ} (hr : r.length = t)
    (h : History) :
    accepts (fun _ _ => true) id MUnit x r h = true ↔
      outcome (coinProgram MUnit t x r) h = .done true := by
  subst hr
  exact accepts_eq_true_iff MUnit x r h

end SingleProver

/-! ### The live replay in polynomial time -/

section PolyTime

open ComputableInPolyTime

variable [Finite Control] [Fintype Operation] {encEntry : Entry ↪ List Bool}
  (hmatch : ∀ op, ComputableInPolyTime (matchOp op) encEntry encBool)
  (hpair : ComputableInPolyTime entryPair encEntry (encProd encBits encBits))

attribute [local fun_prop] encInstructionObs_mk_polyTime encAliveStepIn_mk_polyTime
  encAliveStepIn_fuel_polyTime encAliveStepIn_state_polyTime encAliveStepIn_coin_polyTime
  encAliveRunIn_mk_polyTime encAliveRunIn_input_polyTime encAliveRunIn_coins_polyTime
  encAliveRunIn_history_polyTime

omit [DecidableEq Operation] in
/-- The instruction is polynomial-time: it reads finitely many observations. -/
theorem computableInPolyTime_instruction :
    ComputableInPolyTime
      (fun p : MultiTapeMachine.FiniteConfig k Bool Control Operation × Bool =>
        instruction M p.1 p.2) (encProd encFiniteConfig encBool)
      (encFinite (Option (MultiTapeMachine.Action k Bool Control Operation))) := by
  have hobs : ComputableInPolyTime
      (fun p : MultiTapeMachine.FiniteConfig k Bool Control Operation × Bool =>
        (⟨p.1.tapes.state, p.1.tapes.inputSymbol, p.1.tapes.workTapeSymbols, p.1.answerSymbols,
          p.2⟩ : InstructionObs k Control Operation))
      (encProd encFiniteConfig encBool) encInstructionObs := by
    fun_prop
  exact ((of_finite fun obs : InstructionObs k Control Operation => obs.state.map fun c =>
        M.tr c obs.inputSym obs.workSyms obs.answerSyms obs.coin).comp hobs).of_enc_eq
    fun _ => rfl

include hmatch hpair in
/-- Answering from the history is polynomial-time. -/
private theorem computableInPolyTime_answerFromHistory (op : Operation) (next : Control) :
    ComputableInPolyTime
      (fun p : AliveStepIn k Control Operation Entry =>
        answerFromHistory matchOp entryPair p.fuel op next p.state)
      (encAliveStepIn encEntry)
      (encAliveState encEntry) := by
  fun_prop [answerFromHistory]

include hmatch hpair in
/-- **A step of the live replay is polynomial-time.** -/
private theorem computableInPolyTime_aliveStep :
    ComputableInPolyTime
      (fun p : (ℕ × AliveState k Control Operation Entry) × Bool =>
        aliveStep matchOp entryPair M p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary (encAliveState encEntry)) encBool)
      (encAliveState encEntry) := by
  have hstruct : ComputableInPolyTime
      (fun p : AliveStepIn k Control Operation Entry =>
        aliveStep matchOp entryPair M p.fuel p.state p.coin)
      (encAliveStepIn encEntry)
      (encAliveState encEntry) := by
    unfold aliveStep
    refine finite_cases (tag := fun p : AliveStepIn k Control Operation Entry =>
        (p.state.live, instruction M p.state.config p.coin))
      (branch := fun tag p => taggedStep matchOp entryPair p.fuel tag p.state)
      (tagEncoding := encProd encBool (encFinite (Option (MultiTapeMachine.Action k Bool Control
        Operation)))) ?_ ?_
    · have h := computableInPolyTime_instruction M
      fun_prop
    · intro tag
      match tag with
      | (false, _) | (true, none) => fun_prop [taggedStep]
      | (true, some (.step action symbol move)) => fun_prop [taggedStep]
      | (true, some (.query op next)) =>
        exact computableInPolyTime_answerFromHistory matchOp entryPair hmatch hpair op next
  exact hstruct.comp (g := fun p : (ℕ × AliveState k Control Operation Entry) × Bool =>
    (⟨p.1.1, p.1.2, p.2⟩ : AliveStepIn k Control Operation Entry)) (by fun_prop)

omit [Finite Control] [Fintype Operation] in
/-- A step of the live replay grows the storage by a bounded amount and consumes the history. -/
private theorem aliveStep_spaceBound {n i t : ℕ} {h : List Entry}
    {s : AliveState k Control Operation Entry}
    (hs : MultiTapeMachine.FiniteConfig.SpaceBound n i t s.config ∧ s.rest <:+ h) (b : Bool) :
    MultiTapeMachine.FiniteConfig.SpaceBound n (i + 1) t
      (aliveStep matchOp entryPair M t s b).config ∧
      (aliveStep matchOp entryPair M t s b).rest <:+ h := by
  obtain ⟨cfg, rest, _ | _⟩ := s
  · exact ⟨hs.1.mono le_rfl (by lia) le_rfl, hs.2⟩
  · dsimp only at hs ⊢
    obtain ⟨hspace, hsuffix⟩ := hs
    rcases hst : cfg.tapes.state with _ | c
    · simp only [aliveStep, instruction, hst, Option.map_none, taggedStep]
      exact ⟨hspace.mono le_rfl (by lia) le_rfl, hsuffix⟩
    · rcases htr : M.tr c cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols b with
        ⟨action, symbol, move⟩ | ⟨op, next⟩
      · simp only [aliveStep, instruction, hst, Option.map_some, htr, taggedStep]
        exact ⟨hspace.step action symbol move, hsuffix⟩
      · simp only [aliveStep, instruction, hst, Option.map_some, htr, taggedStep,
          answerFromHistory]
        cases rest with
        | nil => exact ⟨hspace.mono le_rfl (by lia) le_rfl, hsuffix⟩
        | cons e rest =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
            List.tail_cons]
          by_cases hcond : (matchOp op e && (entryPair e).1 == (cfg.channels op).1) = true <;>
            simp only [hcond, ↓reduceIte]
          · exact ⟨hspace.receive op next _ (List.length_take_le _ _),
              (List.suffix_cons _ _).trans hsuffix⟩
          · exact ⟨hspace.mono le_rfl (by lia) le_rfl, hsuffix⟩

include hmatch hpair in
/-- **The live replay is polynomial-time** in the input, the coins and the history. -/
theorem computableInPolyTime_aliveRun :
    ComputableInPolyTime (fun p : List Bool × List Bool × List Entry =>
      aliveRun matchOp entryPair M p.1 p.2.1 p.2.2)
      (encProd encBits (encProd encBits (encList encEntry)))
      (encAliveState encEntry) := by
  obtain ⟨cf, hcf⟩ := length_encFiniteConfig_le (k := k) (State := Control) (Oracle := Operation)
  have hstruct : ComputableInPolyTime
      (fun p : AliveRunIn Entry => aliveRun matchOp entryPair M p.input p.coins p.history)
      (encAliveRunIn encEntry) (encAliveState encEntry) := by
    unfold aliveRun
    refine (foldlWith_spec (par := fun p : AliveRunIn Entry => p.coins.length)
      (list := fun p => p.coins)
      (init := fun p => ⟨MultiTapeMachine.FiniteConfig.init M.initial p.input, p.history, true⟩)
      (step := aliveStep matchOp entryPair M) (encP := encUnary) (encA := encBool) (encL := encBits)
      (by fun_prop) (by fun_prop) (by fun_prop)
      (computableInPolyTime_aliveStep matchOp entryPair M hmatch hpair)
      (fun p consumed s => MultiTapeMachine.FiniteConfig.SpaceBound p.input.length consumed.length
        p.coins.length s.config ∧ s.rest <:+ p.history)
      (fun p => ⟨MultiTapeMachine.FiniteConfig.spaceBound_init _ _ _, List.suffix_refl _⟩)
      (fun p consumed s b _ hs => by simpa using aliveStep_spaceBound matchOp entryPair M hs b)
      (size := fun p => 2 * cf * (3 * (encAliveRunIn encEntry p).length + 1) +
        2 * (encAliveRunIn encEntry p).length + 3)
      (by growth_poly)
      (fun p consumed s hprefix hs => ?_)).1
    have hcfg := hcf _ _ _ _ hs.1
    have hhist := length_encList_sublist encEntry hs.2.sublist
    have hcons : consumed.length ≤ p.coins.length := hprefix.length_le
    simp only [encAliveState_apply, encAliveStateFields, encAliveRunIn_apply, encAliveRunInFields,
      length_encProd, encBool_apply, List.length_singleton, encBits_apply] at hcfg hhist ⊢
    have hcfg' := Nat.mul_le_mul_left 2 (hcfg.trans (Nat.mul_le_mul_left cf
      (show p.input.length + consumed.length + p.coins.length + 1 ≤
        3 * (2 * p.input.length + 1 +
          (2 * p.coins.length + 1 + (encList encEntry p.history).length)) + 1 by lia)))
    rw [← Nat.mul_assoc] at hcfg'
    lia
  exact hstruct.comp (g := fun p : List Bool × List Bool × List Entry =>
    (⟨p.1, p.2.1, p.2.2⟩ : AliveRunIn Entry)) (by fun_prop)

omit [Fintype Operation] in
include hmatch hpair in
/-- **Acceptance is polynomial-time** in the input, the coins and the history. -/
theorem computableInPolyTime_accepts [Finite Operation] :
    Turing.MultiTapeTM.ComputableInPolyTime (fun p : List Bool × List Bool × List Entry =>
      accepts matchOp entryPair M p.1 p.2.1 p.2.2)
      (encProd encBits (encProd encBits (encList encEntry))) encBool := by
  cases nonempty_fintype Operation
  have := computableInPolyTime_aliveRun matchOp entryPair M (encEntry := encEntry) hmatch hpair
  fun_prop [accepts]

end PolyTime

/-! ### Counting the accepting coins -/

section Count

variable {α : Type} (MUnit : MultiTapePTM k Bool Control Unit) (enc : α ↪ List Bool) (fuel : α → ℕ)

/-- The number of accepting values of `fuel a` coins after the history `h`, counted by trying the
coins one after another with a binary counter (`Cslib.Complexity.streamAcceptCount`). -/
def countAccepts (q : α × History) : ℕ :=
  streamAcceptCount
    (fun p : (α × History) × List Bool =>
      let ⟨⟨a, h⟩, r⟩ := p
      accepts (fun _ _ => true) id MUnit (enc a) r h)
    q (fuel q.1)

/-- **The count of accepting coins**: `countAccepts` is the number of coin values of `fuel a` coins
whose programs accept after the history. -/
theorem countAccepts_eq_accepted (q : α × History) :
    countAccepts MUnit enc fuel q = accepted (coinFamily MUnit (fuel q.1) (enc q.1)) q.2 := by
  rw [countAccepts, streamAcceptCount_eq_acceptCount, acceptCount, accepted]
  exact congrArg Finset.card (Finset.filter_congr fun r _ =>
    accepts_eq_true_iff_of_length MUnit (List.length_ofFn (f := r)) q.2)

/-- **The count of accepting coins within polynomial space**, in the input and the history, for a
number of coins computed in polynomial time. -/
theorem computableInPolySpace_countAccepts [Finite Control]
    (hfuel : Turing.MultiTapeTM.ComputableInPolyTime fuel enc encUnary) :
    Turing.MultiTapeTM.ComputableInPolySpace (countAccepts MUnit enc fuel) (encProd enc encHistory)
      encNat := by
  have hacc := computableInPolyTime_accepts (fun _ _ => true) id MUnit
    (encEntry := encProd encBits encBits) (fun _ => .const true) .id'
  have hverify : ComputableInPolyTime
      (fun p : (α × History) × List Bool =>
        accepts (fun _ _ => true) id MUnit (enc p.1.1) p.2 p.1.2)
      (encProd (encProd enc encHistory) encBits) encBool := by fun_prop
  exact (computableInPolySpace_acceptCount (.of_polyTime hverify)
    (hfuel.comp (.fst _ _))).congr fun q => (streamAcceptCount_eq_acceptCount _ q _).symm

end Count

end Interaction

end Cslib.Complexity
