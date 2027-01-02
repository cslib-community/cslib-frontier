/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Computability.Automata.TwoWayDA.Basic
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Logic.Relation

/-!
# Two-way deterministic automata that halt anywhere

`Cslib.Automata.TwoWayHaltingDA` is the unrestricted two-way deterministic finite automaton of
the state-complexity literature. It reads `⊢ w ⊣` with one read-only head, starts in its initial
state on `⊢`, and at each step either moves its head one cell left, keeps it in place or moves it
one cell right while changing its state, or halts by accepting or rejecting. The head never
crosses an endmarker. It may turn anywhere, any number of times, and it rejects by halting in
`reject` or by running forever. All states, including the initial one, are counted by the state
type. This is the model of Section 3.1 of [AnthropicCryptoNotes2026SakodaSipser].

Two other conventions for the same machines are in use, and both are translated here into this
one *without new states*, so that one state-counting argument applies to all of them:

* CSLib's `Cslib.Automata.TwoWayDA` (total transitions, no stay moves, acceptance by moving off
  `⊣` in an accepting state) is a special case (`TwoWayHaltingDA.ofTwoWayDA`).
* [OpenAI2026OneWayLiveness] (Section 1.1 and Section 4) uses partial transition functions, stay
  moves and a set of accepting states. A missing transition halts and rejects, and a computation
  accepts when it reaches an accepting state, either at any time including time zero or only
  after a positive number of transitions (`TwoWayPartialDA.Accepts`). Under either convention the
  machine becomes a `TwoWayHaltingDA` with the same states (`TwoWayPartialDA.toHalting`). The
  source charges one more state for the positive convention (its `s + 2` in place of `s + 1`);
  accepting at the transition that enters an accepting state avoids it.

## Main definitions

* `Cslib.Automata.TwoWayHaltingDA`: the automaton, with `Cslib.Automata.TwoWayHaltingDA.Action`
  for one step and `Cslib.Automata.TwoWayHaltingDA.AcceptsFrom` for acceptance from a
  configuration.
* `Cslib.Automata.TwoWayPartialDA`: partial transition function and accepting states, with the
  two acceptance conventions `Cslib.Automata.TwoWayPartialDA.Accepts`.

## Main results

* `Cslib.Automata.TwoWayHaltingDA.acceptsFrom_iff`: determinism; a configuration leads to
  acceptance if and only if its successor does.
* `Cslib.Automata.TwoWayHaltingDA.language_ofTwoWayDA`: a CSLib two-way automaton and its
  translation, with the same states, recognize the same language.
* `Cslib.Automata.TwoWayPartialDA.mem_language_toHalting`: under either acceptance convention, a
  partial automaton and its translation, with the same states, recognize the same language.

## References

* [Anthropic, *crypto-notes*, note 000166][AnthropicCryptoNotes2026SakodaSipser], Section 3.1;
  the model of the note's file `Definitions.lean`.
* [OpenAI, *An exponential two-way deterministic state lower bound for one-way
  liveness*][OpenAI2026OneWayLiveness], Sections 1.1 and 4.
-/

public section

namespace Cslib.Automata

open TwoWayDA (TapeSymbol tape)

namespace TwoWayHaltingDA

/-- One step of a two-way halting automaton: enter the state `q` and move the head by `m`
(`-1` left, `0` stay, `1` right), or halt by accepting or by rejecting. -/
inductive Action (State : Type*) where
  /-- Enter the state `q` and move the head by `m`. -/
  | go (q : State) (m : SignType)
  /-- Halt and accept. -/
  | accept
  /-- Halt and reject. -/
  | reject

/-- The cell that a head move leads to. -/
@[expose] def moveHead : SignType → ℕ → ℕ
  | .neg, i => i - 1
  | .zero, i => i
  | .pos, i => i + 1

@[simp] theorem moveHead_neg (i : ℕ) : moveHead .neg i = i - 1 := rfl

@[simp] theorem moveHead_zero (i : ℕ) : moveHead .zero i = i := rfl

@[simp] theorem moveHead_pos (i : ℕ) : moveHead .pos i = i + 1 := rfl

end TwoWayHaltingDA

/-- A two-way deterministic automaton that may halt anywhere. The only restriction is that the
head does not pass the endmarkers. -/
structure TwoWayHaltingDA (State Symbol : Type*) where
  /-- The action on reading a tape symbol in a state. -/
  tr : State → TapeSymbol Symbol → TwoWayHaltingDA.Action State
  /-- The initial state. -/
  start : State
  /-- The head does not move left from `⊢`. -/
  tr_leftEnd : ∀ p q, tr p .leftEnd ≠ .go q .neg
  /-- The head does not move right from `⊣`. -/
  tr_rightEnd : ∀ p q, tr p .rightEnd ≠ .go q .pos

namespace TwoWayHaltingDA

open Action

variable {State State' Symbol : Type*}

/-- On input `w`, started in the state `p` on the cell `i` of `⊢ w ⊣` (cell `0` holds `⊢`), the
automaton accepts after finitely many steps. -/
inductive AcceptsFrom (a : TwoWayHaltingDA State Symbol) (w : List Symbol) : State → ℕ → Prop
  /-- The automaton accepts in the current configuration. -/
  | accept {p i} : a.tr p (tape w i) = .accept → AcceptsFrom a w p i
  /-- The automaton moves to a configuration from which it accepts. -/
  | go {p i q m} : a.tr p (tape w i) = .go q m → AcceptsFrom a w q (moveHead m i) →
      AcceptsFrom a w p i

/-- The automaton accepts `w` when it accepts from its initial state on `⊢`. On the other words it
rejects or runs forever. -/
instance : Acceptor (TwoWayHaltingDA State Symbol) Symbol where
  Accepts a w := a.AcceptsFrom w a.start 0

variable {a : TwoWayHaltingDA State Symbol} {w : List Symbol} {p : State} {i : ℕ}

theorem accepts_iff : Acceptor.Accepts a w ↔ a.AcceptsFrom w a.start 0 := .rfl

/-- Determinism: a configuration leads to acceptance if and only if its successor does. -/
theorem acceptsFrom_iff : a.AcceptsFrom w p i ↔
    match a.tr p (tape w i) with
    | .go q m => a.AcceptsFrom w q (moveHead m i)
    | .accept => True
    | .reject => False := by
  constructor
  · rintro (h | ⟨h, next⟩) <;> rw [h] <;> trivial
  · split
    exacts [fun h => .go ‹_› h, fun _ => .accept ‹_›, False.elim]

/-- A head that does not move right from `⊣` stays on the tape. -/
theorem moveHead_le {m : SignType} (hi : i ≤ w.length + 1)
    (h : tape w i = .rightEnd → m ≠ .pos) : moveHead m i ≤ w.length + 1 := by
  match m with
  | .zero => exact hi
  | .neg => exact (Nat.sub_le i 1).trans hi
  | .pos =>
    refine Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hi fun e => h ?_ rfl)
    rw [e, TwoWayDA.tape_last]

/-! ## CSLib's two-way automata -/

/-- The cell `i` holds `⊣` exactly when it lies beyond the letters. -/
private theorem tape_eq_rightEnd : tape w i = .rightEnd ↔ w.length < i := by
  match i with
  | 0 => exact ⟨nofun, fun h => absurd h (Nat.not_lt_zero _)⟩
  | i + 1 =>
    by_cases h : i < w.length
    · rw [TwoWayDA.tape_succ_lt w h]
      exact ⟨nofun, fun h' => absurd h (Nat.not_lt.2 (Nat.le_of_lt_succ h'))⟩
    · simp only [tape, h, dite_false, true_iff]
      omega

open Classical in
/-- A CSLib two-way automaton (`Cslib.Automata.TwoWayDA`: total, no stay moves, accepting by
moving off `⊣` in an accepting state) as a halting automaton with the same states. Moving right
from `⊣` becomes acceptance or rejection. -/
noncomputable def ofTwoWayDA (a : TwoWayDA State Symbol) : TwoWayHaltingDA State Symbol where
  tr p σ :=
    match a.tr p σ with
    | (q, .left) => .go q .neg
    | (q, .right) =>
      match σ with
      | .rightEnd => if q ∈ a.accept then .accept else .reject
      | _ => .go q .pos
  start := a.start
  tr_leftEnd p q := by
    have hl : (a.tr p .leftEnd).2 = .right := a.tr_leftEnd p
    revert hl
    rcases a.tr p .leftEnd with ⟨q', _ | _⟩
    · nofun
    · intro _ h; cases h
  tr_rightEnd p q := by
    rcases a.tr p .rightEnd with ⟨q', _ | _⟩
    · nofun
    · dsimp only; split <;> nofun

variable {b : TwoWayDA State Symbol}

private theorem ofTwoWayDA_tr_left {σ : TapeSymbol Symbol} {q : State}
    (h : b.tr p σ = (q, .left)) : (ofTwoWayDA b).tr p σ = .go q .neg := by
  simp only [ofTwoWayDA, h]

open Classical in
private theorem ofTwoWayDA_tr_rightEnd {q : State} (h : b.tr p .rightEnd = (q, .right)) :
    (ofTwoWayDA b).tr p .rightEnd = if q ∈ b.accept then .accept else .reject := by
  simp only [ofTwoWayDA, h]

private theorem ofTwoWayDA_tr_right {σ : TapeSymbol Symbol} {q : State}
    (h : b.tr p σ = (q, .right)) (hσ : σ ≠ .rightEnd) : (ofTwoWayDA b).tr p σ = .go q .pos := by
  cases σ <;> simp_all only [ofTwoWayDA, ne_eq, not_true_eq_false]

/-- One CSLib step to the left from a running configuration. -/
private theorem step_of_tr_left {c : TwoWayDACfg State w} (hc : c.pos.val < w.length + 2)
    {q : State} (h : b.tr c.state (tape w c.pos) = (q, .left)) :
    (b.step w c).state = q ∧ (b.step w c).pos.val = c.pos.val - 1 := by
  simp [TwoWayDA.step, hc, h]

/-- One CSLib step to the right from a running configuration. -/
private theorem step_of_tr_right {c : TwoWayDACfg State w} (hc : c.pos.val < w.length + 2)
    {q : State} (h : b.tr c.state (tape w c.pos) = (q, .right)) :
    (b.step w c).state = q ∧ (b.step w c).pos.val = c.pos.val + 1 := by
  simp [TwoWayDA.step, hc, h]

/-- A CSLib run that accepts from a running configuration gives acceptance of the translation. -/
private theorem acceptsFrom_of_iterate (n : ℕ) (c : TwoWayDACfg State w)
    (hc : c.pos.val < w.length + 2) (acc : ((b.step w)^[n] c).IsAccepting b) :
    (ofTwoWayDA b).AcceptsFrom w c.state c.pos := by
  induction n generalizing c with
  | zero =>
    have := congrArg Fin.val acc.1
    simp only [Function.iterate_zero, id, Fin.val_last] at this
    omega
  | succ n ih =>
    rw [Function.iterate_succ_apply] at acc
    rcases hqd : b.tr c.state (tape w c.pos) with ⟨q, d⟩
    cases d with
    | left =>
      obtain ⟨hq, hpos⟩ := step_of_tr_left hc hqd
      have next := ih (b.step w c) (by rw [hpos]; omega) acc
      rw [hq, hpos] at next
      exact .go (ofTwoWayDA_tr_left hqd) next
    | right =>
      obtain ⟨hq, hpos⟩ := step_of_tr_right hc hqd
      by_cases hend : tape w c.pos = .rightEnd
      · have halted : (b.step w c).IsHalted := by
          have := tape_eq_rightEnd.1 hend
          exact Fin.ext (by simp only [Fin.val_last] at *; omega)
        rw [Function.iterate_fixed (b.step_of_isHalted halted)] at acc
        rw [hend] at hqd
        refine .accept ?_
        rw [hend, ofTwoWayDA_tr_rightEnd hqd, ite_eq_left (hq ▸ acc.2)]
      · have := tape_eq_rightEnd.not.1 hend
        have next := ih (b.step w c) (by rw [hpos]; omega) acc
        rw [hq, hpos] at next
        exact .go (ofTwoWayDA_tr_right hqd hend) next

/-- Acceptance of the translation gives an accepting CSLib run. -/
private theorem exists_iterate_of_acceptsFrom {p : State} {i : ℕ}
    (h : (ofTwoWayDA b).AcceptsFrom w p i) (hi : i < w.length + 2) :
    ∃ n, ((b.step w)^[n] ⟨p, ⟨i, by omega⟩⟩).IsAccepting b := by
  classical
  induction h with
  | @accept p i h =>
    rcases hqd : b.tr p (tape w i) with ⟨q, d⟩
    cases d with
    | left => rw [ofTwoWayDA_tr_left hqd] at h; cases h
    | right =>
      obtain ⟨hs, hpos⟩ := step_of_tr_right (c := ⟨p, ⟨i, by omega⟩⟩) hi hqd
      by_cases hend : tape w i = .rightEnd
      · rw [hend] at hqd h
        rw [ofTwoWayDA_tr_rightEnd hqd] at h
        have hq : q ∈ b.accept := by
          by_contra hq
          rw [ite_eq_right hq] at h
          cases h
        have hlen := tape_eq_rightEnd.1 hend
        refine ⟨1, Fin.ext ?_, ?_⟩
        · simp only [Function.iterate_one, hpos, Fin.val_last]; omega
        · simpa only [Function.iterate_one, hs] using hq
      · rw [ofTwoWayDA_tr_right hqd hend] at h; cases h
  | @go p i q m h _ ih =>
    rcases hqd : b.tr p (tape w i) with ⟨q', d⟩
    cases d with
    | left =>
      obtain ⟨hs, hpos⟩ := step_of_tr_left (c := ⟨p, ⟨i, by omega⟩⟩) hi hqd
      rw [ofTwoWayDA_tr_left hqd] at h
      cases h
      obtain ⟨n, hn⟩ := ih (by simp only [moveHead]; omega)
      refine ⟨n + 1, ?_⟩
      rw [Function.iterate_succ_apply]
      convert hn using 2
      ext <;> simp [hs, hpos, moveHead]
    | right =>
      obtain ⟨hs, hpos⟩ := step_of_tr_right (c := ⟨p, ⟨i, by omega⟩⟩) hi hqd
      by_cases hend : tape w i = .rightEnd
      · rw [hend] at hqd h
        rw [ofTwoWayDA_tr_rightEnd hqd] at h
        split at h <;> cases h
      · rw [ofTwoWayDA_tr_right hqd hend] at h
        cases h
        have hlt : i ≤ w.length := Nat.not_lt.1 fun h' => hend (tape_eq_rightEnd.2 h')
        obtain ⟨n, hn⟩ := ih (by simp only [moveHead]; omega)
        refine ⟨n + 1, ?_⟩
        rw [Function.iterate_succ_apply]
        convert hn using 2
        ext <;> simp [hs, hpos, moveHead]

/-- A CSLib two-way automaton and its translation, which has the same states, recognize the same
language. So a lower bound on the states of halting automata applies to CSLib's automata. -/
theorem language_ofTwoWayDA (b : TwoWayDA State Symbol) :
    Acceptor.language (ofTwoWayDA b) = Acceptor.language b := by
  ext w
  simp only [Acceptor.mem_language]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := exists_iterate_of_acceptsFrom (i := 0) h (by omega)
    exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩
    exact acceptsFrom_of_iterate n (b.initCfg w)
      (by simp only [TwoWayDA.initCfg, Fin.val_zero]; omega) hn

end TwoWayHaltingDA

/-! ## Partial transition functions and accepting states -/

/-- A two-way deterministic automaton with a partial transition function and a set of accepting
states, the model of Section 1.1 of [OpenAI2026OneWayLiveness]. On reading a symbol it either
enters a state and moves its head by `-1`, `0` or `1`, or has no transition and halts. The head
does not cross the endmarkers. -/
structure TwoWayPartialDA (State Symbol : Type*) where
  /-- The partial transition function. -/
  tr : State → TapeSymbol Symbol → Option (State × SignType)
  /-- The initial state. -/
  start : State
  /-- The accepting states. -/
  accept : Set State
  /-- The head does not move left from `⊢`. -/
  tr_leftEnd : ∀ p q, tr p .leftEnd ≠ some (q, .neg)
  /-- The head does not move right from `⊣`. -/
  tr_rightEnd : ∀ p q, tr p .rightEnd ≠ some (q, .pos)

namespace TwoWayPartialDA

open TwoWayHaltingDA (moveHead AcceptsFrom)

variable {State Symbol : Type*} (D : TwoWayPartialDA State Symbol) (w : List Symbol)

/-- A configuration: a state and a head position, cell `0` holding `⊢`. -/
structure Cfg (State : Type*) where
  /-- The current state. -/
  state : State
  /-- The current cell. -/
  pos : ℕ

/-- One transition on the input `w`. -/
def Step (c c' : Cfg State) : Prop :=
  ∃ m, D.tr c.state (tape w c.pos) = some (c'.state, m) ∧ c'.pos = moveHead m c.pos

/-- Acceptance: a finite computation from the initial configuration reaches an accepting state. If
`positive` is false, the initial configuration itself counts (time-zero acceptance); if it is
true, at least one transition is required. This is the `positive` flag of the comparator statement
of [OpenAI2026OneWayLiveness]. -/
def Accepts (positive : Bool) (w : List Symbol) : Prop :=
  ∃ c, (if positive then Relation.TransGen (D.Step w) else Relation.ReflTransGen (D.Step w))
    ⟨D.start, 0⟩ c ∧ c.state ∈ D.accept

open Classical in
/-- The transition function of the translation. -/
private noncomputable def haltingTr (positive : Bool) (p : State) (σ : TapeSymbol Symbol) :
    TwoWayHaltingDA.Action State :=
  if positive then
    match D.tr p σ with
    | none => .reject
    | some (q, m) => if q ∈ D.accept then .accept else .go q m
  else if p ∈ D.accept then .accept
  else
    match D.tr p σ with
    | none => .reject
    | some (q, m) => .go q m

private theorem tr_of_haltingTr {positive : Bool} {p q : State} {σ : TapeSymbol Symbol}
    {m : SignType} (h : D.haltingTr positive p σ = .go q m) : D.tr p σ = some (q, m) := by
  revert h
  rcases ht : D.tr p σ with _ | ⟨q', m'⟩ <;> cases positive <;>
    simp only [haltingTr, ht, Bool.false_eq_true, ite_false, ite_true]
  all_goals intro h; try split_ifs at h
  all_goals first | (cases h; done) | (cases h; rfl)

/-- The translation into a halting automaton with the same states. Under time-zero acceptance
an accepting state accepts at once; under positive acceptance a transition into an accepting
state accepts. A missing transition rejects. -/
noncomputable def toHalting (positive : Bool) : TwoWayHaltingDA State Symbol where
  tr := D.haltingTr positive
  start := D.start
  tr_leftEnd p q h := D.tr_leftEnd p q (D.tr_of_haltingTr h)
  tr_rightEnd p q h := D.tr_rightEnd p q (D.tr_of_haltingTr h)

/-- Time-zero acceptance from a configuration is acceptance of the translation. -/
private theorem acceptsFrom_false_iff (p : State) (i : ℕ) :
    (D.toHalting false).AcceptsFrom w p i ↔
      ∃ c, Relation.ReflTransGen (D.Step w) ⟨p, i⟩ c ∧ c.state ∈ D.accept := by
  classical
  constructor
  · intro h
    induction h with
    | @accept p i h =>
      refine ⟨⟨p, i⟩, .refl, ?_⟩
      by_contra hp
      simp only [toHalting, haltingTr, Bool.false_eq_true, ite_false, hp] at h
      split at h <;> cases h
    | @go p i q m h _ ih =>
      obtain ⟨c, hc, acc⟩ := ih
      refine ⟨c, .head ?_ hc, acc⟩
      by_cases hp : p ∈ D.accept
      · simp only [toHalting, haltingTr, Bool.false_eq_true, ite_false, hp, ite_true] at h; cases h
      · simp only [toHalting, haltingTr, Bool.false_eq_true, ite_false, hp] at h
        split at h
        · cases h
        · cases h; exact ⟨m, ‹_›, rfl⟩
  · rintro ⟨c, hc, acc⟩
    suffices ∀ c₀, Relation.ReflTransGen (D.Step w) c₀ c →
        (D.toHalting false).AcceptsFrom w c₀.state c₀.pos from this _ hc
    intro c₀ hc
    induction hc using Relation.ReflTransGen.head_induction_on with
    | refl =>
      exact .accept (by simp only [toHalting, haltingTr, Bool.false_eq_true, ite_false, acc,
        ite_true])
    | @head c c' hstep _ ih =>
      by_cases hp : c.state ∈ D.accept
      · exact .accept (by simp only [toHalting, haltingTr, Bool.false_eq_true, ite_false, hp,
          ite_true])
      · obtain ⟨m, htr, hpos⟩ := hstep
        refine .go (q := c'.state) (m := m) ?_ (hpos ▸ ih)
        simp only [toHalting, haltingTr, Bool.false_eq_true, ite_false, hp, htr]

/-- Positive acceptance from a configuration is acceptance of the translation. -/
private theorem acceptsFrom_true_iff (p : State) (i : ℕ) :
    (D.toHalting true).AcceptsFrom w p i ↔
      ∃ c, Relation.TransGen (D.Step w) ⟨p, i⟩ c ∧ c.state ∈ D.accept := by
  classical
  constructor
  · intro h
    induction h with
    | @accept p i h =>
      simp only [toHalting, haltingTr, ite_true] at h
      split at h
      · cases h
      · rename_i q m htr
        by_cases hq : q ∈ D.accept
        · exact ⟨⟨q, moveHead m i⟩, .single ⟨m, htr, rfl⟩, hq⟩
        · simp only [hq, ite_false] at h; cases h
    | @go p i q m h _ ih =>
      obtain ⟨c, hc, acc⟩ := ih
      simp only [toHalting, haltingTr, ite_true] at h
      split at h
      · cases h
      · rename_i q' m' htr
        by_cases hq : q' ∈ D.accept
        · simp only [hq, ite_true] at h; cases h
        · simp only [hq, ite_false] at h
          cases h
          exact ⟨c, .head ⟨m, htr, rfl⟩ hc, acc⟩
  · rintro ⟨c, hc, acc⟩
    suffices ∀ c₀, Relation.TransGen (D.Step w) c₀ c →
        (D.toHalting true).AcceptsFrom w c₀.state c₀.pos from this _ hc
    intro c₀ hc
    induction hc using Relation.TransGen.head_induction_on with
    | @single c hstep =>
      obtain ⟨m, htr, -⟩ := hstep
      exact .accept (by simp only [toHalting, haltingTr, ite_true, htr, acc])
    | @head c c' hstep _ ih =>
      obtain ⟨m, htr, hpos⟩ := hstep
      by_cases hq : c'.state ∈ D.accept
      · exact .accept (by simp only [toHalting, haltingTr, ite_true, htr, hq])
      · refine .go (q := c'.state) (m := m) ?_ (hpos ▸ ih)
        simp only [toHalting, haltingTr, ite_true, htr, hq, ite_false]

/-- Under either acceptance convention, a partial automaton and its translation, which has the same
states, accept the same words. -/
theorem mem_language_toHalting (positive : Bool) :
    w ∈ Acceptor.language (D.toHalting positive) ↔ D.Accepts positive w := by
  cases positive
  · exact D.acceptsFrom_false_iff w D.start 0
  · exact D.acceptsFrom_true_iff w D.start 0

end TwoWayPartialDA

end Cslib.Automata
