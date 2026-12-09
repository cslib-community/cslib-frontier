/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Encoding.Basic
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.WordsCfg
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Mathlib.Computability.TuringMachine.Tape
public import Mathlib.Data.Fintype.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.WordsCfg
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import CslibFrontier.Computability.Machines.Turing.MultiTape.TapeLemmas
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Option

/-!
# Read-write multi-tape deterministic Turing machines

This file defines a canonical read-write `k`-tape deterministic Turing machine model
(`Turing.MultiTapeRW`) with `k` bi-infinite read-write tapes over `Option Symbol` (`none` is
blank), explicit start and halting control states (`qStart` and `qHalt`), and a total deterministic
transition function `delta`, together with an exact two-way simulation bridge to canonical
`Turing.MultiTapeTM` [AroraBarak09, Chapter 1][Sipser2013, Section 3.2].

Unlike `Turing.MultiTapeTM` (which separates a clamped read-only input tape, `k` work tapes, and a
write-only output tape, and represents halting by `Option State := none`), `Turing.MultiTapeRW`
places the input word in cells `0, …, input.length - 1` of tape `0`, allows reading and writing on
all `k` tapes uniformly, and reads output words starting at cell `0` of a designated output tape
`outTape` (defaulting to tape `0`).

## Main definitions

* `Turing.HeadMove`: three-way head movement (`left`, `stay`, `right`) with equivalences to
  `SignType` and `Option Turing.Dir`.
* `Turing.TMConfig`: instantaneous configuration (`state`, `tapes`, `heads`) and local agreement
  `Turing.TMConfig.AgreeOn`.
* `Turing.MultiTapeRW`, `Turing.MultiTapeRW.Action`: read-write `k`-tape deterministic Turing
  machine with explicit `qStart`, `qHalt`, `step`, `runFrom`, `run`, `HaltsIn`, `visitedCells`,
  `spaceUsed`, `outputAt`, `ComputesInTime`, `Computes`, `ComputesFunInTime`, and `DecidesInTime`.
* `Turing.readTapePrefix`, `Turing.ReadsWordAt`: reading a blank-terminated word from a tape.
* `Turing.MultiTapeRW.toMultiTapeTM`, `Turing.MultiTapeRW.toMultiTapeTMDecider`: computable
  simulation of a `k`-tape `MultiTapeRW` on a `(k + 1)`-work-tape `Turing.MultiTapeTM` (using one
  auxiliary origin-marker tape so arbitrary halting head positions return to cell `0`).
* `Turing.MultiTapeRW.ofMultiTapeTM`: exact step-for-step simulation of a `k`-work-tape
  `Turing.MultiTapeTM` on a `(k + 2)`-tape `MultiTapeRW` (with input on tape `0`, output on
  tape `1`, and work tapes on tapes `2, …, k + 1`).

## Main results

* `Turing.MultiTapeRW.head_dist_le_steps`,
  `Turing.MultiTapeRW.tapes_runFrom_eq_of_notMem_visitedCells`,
  `Turing.MultiTapeRW.agreeOn_runFrom`: head-travel, cell-invariance, and locality bounds.
* `Turing.MultiTapeRW.computesInTimeAndSpace_toMultiTapeTM`,
  `Turing.MultiTapeRW.computesInTimeAndSpace_toMultiTapeTM_of_input`,
  `Turing.MultiTapeRW.runsInTime_toMultiTapeTM`, `Turing.MultiTapeRW.computes_toMultiTapeTM_iff`:
  exact output equivalence, time (`2 * |x| + 2 * t + |y| + 5`, and `3 * |x| + 3 * t + 5`
  independent of `|y|`), and space preservation for `toMultiTapeTM`.
* `Turing.MultiTapeRW.polyTime_toMultiTapeTM`, `Turing.MultiTapeRW.polyTime_of_decidesInTime`:
  direct bridges to `Turing.MultiTapeTM.ComputableInPolyTime`.
* `Turing.MultiTapeRW.haltsIn_ofMultiTapeTM_iff`, `Turing.MultiTapeRW.outputAt_ofMultiTapeTM`,
  `Turing.MultiTapeRW.computesInTime_ofMultiTapeTM_iff`: exact zero-overhead simulation of
  `Turing.MultiTapeTM` by `ofMultiTapeTM`.
* `Turing.MultiTapeRW.computableInPolyTime_iff`: exact equivalence between
  `Turing.MultiTapeTM.ComputableInPolyTime` and polynomial-time computability on `MultiTapeRW`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Chapter 1][AroraBarak09]
* [M. Sipser, *Introduction to the Theory of Computation*, Section 3.2][Sipser2013]
-/

public section

namespace Turing

universe u v

/-! ### Head movement -/

/-- Head movement direction on a Turing machine tape: left (`-1`), stay (`0`), or right (`+1`). -/
inductive HeadMove : Type
  /-- Move one cell to the left (`-1`). -/
  | left
  /-- Remain on the current cell (`0`). -/
  | stay
  /-- Move one cell to the right (`+1`). -/
  | right
  deriving DecidableEq, Repr

namespace HeadMove

instance : Inhabited HeadMove := ⟨.stay⟩

instance : Fintype HeadMove where
  elems := {.left, .stay, .right}
  complete m := by cases m <;> simp

/-- Integer head displacement: `-1` for `left`, `0` for `stay`, and `1` for `right`. -/
@[expose] def toInt : HeadMove → ℤ
  | .left => -1
  | .stay => 0
  | .right => 1

/-- Convert a `HeadMove` to the corresponding `SignType`. -/
@[expose] def toSignType : HeadMove → SignType
  | .left => .neg
  | .stay => .zero
  | .right => .pos

/-- Convert a `SignType` to the corresponding `HeadMove`. -/
@[expose] def ofSignType : SignType → HeadMove
  | .neg => .left
  | .zero => .stay
  | .pos => .right

/-- Equivalence between `HeadMove` and `SignType`. -/
@[expose] def equivSignType : HeadMove ≃ SignType where
  toFun := toSignType
  invFun := ofSignType
  left_inv m := by cases m <;> rfl
  right_inv s := by cases s <;> rfl

/-- Convert a `HeadMove` to an optional `Turing.Dir` (`none` for `stay`). -/
@[expose] def toOptionDir : HeadMove → Option Dir
  | .left => some .left
  | .stay => none
  | .right => some .right

/-- Convert an optional `Turing.Dir` to a `HeadMove`. -/
@[expose] def ofOptionDir : Option Dir → HeadMove
  | some .left => .left
  | none => .stay
  | some .right => .right

/-- Equivalence between `HeadMove` and `Option Turing.Dir`. -/
@[expose] def equivOptionDir : HeadMove ≃ Option Dir where
  toFun := toOptionDir
  invFun := ofOptionDir
  left_inv m := by cases m <;> rfl
  right_inv
    | none => rfl
    | some .left => rfl
    | some .right => rfl

/-- The integer displacement of a `HeadMove` agrees with the coercion of its `SignType`. -/
theorem toInt_eq_toSignType (m : HeadMove) : m.toInt = (m.toSignType : ℤ) := by
  cases m <;> rfl

/-- The integer displacement of `ofSignType s` agrees with `(s : ℤ)`. -/
theorem toInt_ofSignType (s : SignType) : (ofSignType s).toInt = (s : ℤ) := by
  cases s <;> rfl

/-- Every head move shifts a head by at most one cell. -/
theorem abs_toInt_le (m : HeadMove) : |m.toInt| ≤ 1 := by
  cases m <;> simp [toInt]

end HeadMove

/-! ### Configurations and read-write machines -/

/-- Instantaneous configuration of a `k`-tape read-write deterministic Turing machine. -/
@[ext]
structure TMConfig (k : ℕ) (Symbol : Type u) (State : Type v) where
  /-- Current control state. -/
  state : State
  /-- Contents of each of the `k` bi-infinite read-write tapes (`none` is blank). -/
  tapes : Fin k → ℤ → Option Symbol
  /-- Integer head position on each of the `k` tapes. -/
  heads : Fin k → ℤ

namespace TMConfig

variable {k : ℕ} {Symbol : Type u} {State : Type v}

/-- The tuple of symbols currently under the `k` tape heads. -/
@[expose] def headSymbols (cfg : TMConfig k Symbol State) : Fin k → Option Symbol :=
  fun i => cfg.tapes i (cfg.heads i)

/-- Two configurations agree on a family `W` of tape cells when they have the same control state,
the same head positions, and the same tape contents on `W`. -/
structure AgreeOn (W : Fin k → Set ℤ) (c c' : TMConfig k Symbol State) : Prop where
  /-- The same control state. -/
  state_eq : c.state = c'.state
  /-- The same head positions. -/
  heads_eq : c.heads = c'.heads
  /-- The same tape contents on `W`. -/
  tapes_eq : ∀ i, ∀ z ∈ W i, c.tapes i z = c'.tapes i z

/-- Agreement is reflexive. -/
theorem AgreeOn.refl (W : Fin k → Set ℤ) (c : TMConfig k Symbol State) : c.AgreeOn W c :=
  ⟨rfl, rfl, fun _ _ _ => rfl⟩

/-- Agreement is symmetric. -/
theorem AgreeOn.symm {W : Fin k → Set ℤ} {c c' : TMConfig k Symbol State} (h : c.AgreeOn W c') :
    c'.AgreeOn W c :=
  ⟨h.state_eq.symm, h.heads_eq.symm, fun i z hz => (h.tapes_eq i z hz).symm⟩

/-- Agreement is transitive. -/
theorem AgreeOn.trans {W : Fin k → Set ℤ} {c c' c'' : TMConfig k Symbol State}
    (h : c.AgreeOn W c') (h' : c'.AgreeOn W c'') : c.AgreeOn W c'' :=
  ⟨h.state_eq.trans h'.state_eq, h.heads_eq.trans h'.heads_eq,
    fun i z hz => (h.tapes_eq i z hz).trans (h'.tapes_eq i z hz)⟩

/-- Agreement restricts to smaller cell families. -/
theorem AgreeOn.mono {W W' : Fin k → Set ℤ} {c c' : TMConfig k Symbol State}
    (h : c.AgreeOn W c') (hW : ∀ i, W' i ⊆ W i) : c.AgreeOn W' c' :=
  ⟨h.state_eq, h.heads_eq, fun i z hz => h.tapes_eq i z (hW i hz)⟩

/-- Configurations agreeing on cells containing their heads read the same symbols. -/
theorem AgreeOn.headSymbols_eq {W : Fin k → Set ℤ} {c c' : TMConfig k Symbol State}
    (h : c.AgreeOn W c') (hpos : ∀ i, c.heads i ∈ W i) : c.headSymbols = c'.headSymbols := by
  funext i
  simpa only [headSymbols, ← h.heads_eq] using h.tapes_eq i _ (hpos i)

end TMConfig

namespace MultiTapeRW

/-- One-step transition action of a `k`-tape read-write deterministic Turing machine. -/
@[ext]
structure Action (k : ℕ) (Symbol : Type u) (State : Type v) where
  /-- Successor control state. -/
  nextState : State
  /-- Symbol written under each tape head (`none` writes blank). -/
  write : Fin k → Option Symbol
  /-- Direction each tape head moves after writing. -/
  move : Fin k → HeadMove

end MultiTapeRW

/-- A deterministic `k`-tape Turing machine whose `k` tapes are all bi-infinite read-write tapes
over `Option Symbol` (`none` is blank), with explicit start state `qStart` and halting state
`qHalt`. -/
structure MultiTapeRW (k : ℕ) (Symbol : Type u) (State : Type v) where
  /-- Initial control state. -/
  qStart : State
  /-- Halting control state; configurations in `qHalt` are fixed points of `step`. -/
  qHalt : State
  /-- Total deterministic transition function on the current state and symbols under the heads. -/
  delta : State → (Fin k → Option Symbol) → MultiTapeRW.Action k Symbol State

/-! ### Reading blank-terminated words from a tape -/

section TapeWord

variable {Symbol : Type u}

/-- Read non-blank symbols from `tape` starting at `pos` for at most `fuel` cells, stopping at the
first blank (`none`). -/
@[expose] def readTapePrefix (tape : ℤ → Option Symbol) : ℕ → ℤ → List Symbol
  | 0, _ => []
  | fuel + 1, pos =>
    match tape pos with
    | none => []
    | some s => s :: readTapePrefix tape fuel (pos + 1)

/-- The tape `tape` holds the word `y` starting at `start`, followed by a blank (`none`) at
`start + y.length`. -/
@[expose] def ReadsWordAt (tape : ℤ → Option Symbol) (start : ℤ) (y : List Symbol) : Prop :=
  (∀ (j : ℕ) (hj : j < y.length), tape (start + j) = some y[j]) ∧
    tape (start + y.length) = none

/-- At most one word is blank-terminated starting at `start`. -/
theorem ReadsWordAt.unique {tape : ℤ → Option Symbol} {start : ℤ} {y₁ y₂ : List Symbol}
    (h₁ : ReadsWordAt tape start y₁) (h₂ : ReadsWordAt tape start y₂) : y₁ = y₂ := by
  have hlen : y₁.length = y₂.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := (h₂.1 y₁.length hlt).symm.trans h₁.2
      cases h
    · have h := (h₁.1 y₂.length hgt).symm.trans h₂.2
      cases h
  refine List.ext_getElem hlen fun j hj₁ hj₂ => ?_
  exact Option.some.inj ((h₁.1 j hj₁).symm.trans (h₂.1 j hj₂))

/-- `tapeOfList y` holds `y` starting at cell `0`. -/
theorem ReadsWordAt.tapeOfList (y : List Symbol) : ReadsWordAt (tapeOfList y) 0 y := by
  refine ⟨fun j hj => ?_, ?_⟩
  · simpa only [zero_add, tapeOfList_ofNat] using List.getElem?_eq_getElem hj
  · simp

/-- Reading with fuel at least `y.length` recovers a blank-terminated word `y` exactly. -/
theorem readTapePrefix_eq_of_readsWordAt {tape : ℤ → Option Symbol} {start : ℤ} {y : List Symbol}
    (h : ReadsWordAt tape start y) {fuel : ℕ} (hfuel : y.length ≤ fuel) :
    readTapePrefix tape fuel start = y := by
  induction y generalizing start fuel with
  | nil =>
    cases fuel with
    | zero => rfl
    | succ f =>
      have h0 : tape start = none := by
        simpa only [List.length_nil, Nat.cast_zero, add_zero] using h.2
      simp [readTapePrefix, h0]
  | cons a ys ih =>
    cases fuel with
    | zero => simp at hfuel
    | succ f =>
      have ha : tape start = some a := by
        simpa only [Nat.cast_zero, add_zero, List.getElem_cons_zero] using
          h.1 0 (Nat.zero_lt_succ _)
      have htail : ReadsWordAt tape (start + 1) ys := by
        refine ⟨fun j hj => ?_, ?_⟩
        · have h1 := h.1 (j + 1) (Nat.succ_lt_succ hj)
          have heq : start + 1 + (j : ℤ) = start + ((j + 1 : ℕ) : ℤ) := by omega
          simpa only [heq, List.getElem_cons_succ] using h1
        · have heq : start + 1 + (ys.length : ℤ) = start + ((ys.length + 1 : ℕ) : ℤ) := by omega
          simpa only [heq, List.length_cons] using h.2
      simp only [readTapePrefix, ha]
      exact congrArg (a :: ·) (ih htail (by simpa using hfuel))

/-- If a blank cell occurs within `fuel` steps of `start`, `readTapePrefix` yields the
blank-terminated word at `start`. -/
theorem readsWordAt_readTapePrefix {tape : ℤ → Option Symbol} {fuel : ℕ} {start : ℤ}
    (hblank : ∃ n ≤ fuel, tape (start + n) = none) :
    ReadsWordAt tape start (readTapePrefix tape fuel start) := by
  induction fuel generalizing start with
  | zero =>
    obtain ⟨n, hn, h0⟩ := hblank
    obtain rfl : n = 0 := Nat.le_zero.mp hn
    refine ⟨fun j hj => by simp [readTapePrefix] at hj, ?_⟩
    simpa only [readTapePrefix, List.length_nil, Nat.cast_zero, add_zero] using h0
  | succ f ih =>
    cases h0 : tape start with
    | none =>
      refine ⟨fun j hj => by simp [readTapePrefix, h0] at hj, ?_⟩
      simp only [readTapePrefix, h0, List.length_nil, Nat.cast_zero, add_zero]
    | some a =>
      obtain ⟨n, hn, hbn⟩ := hblank
      cases n with
      | zero => simp [h0] at hbn
      | succ m =>
        have htail : ReadsWordAt tape (start + 1) (readTapePrefix tape f (start + 1)) :=
          ih ⟨m, by omega, by rwa [show start + 1 + (m : ℤ) = start + ((m + 1 : ℕ) : ℤ) by omega]⟩
        simp only [readTapePrefix, h0]
        refine ⟨fun j hj => ?_, ?_⟩
        · cases j with
          | zero => simpa only [Nat.cast_zero, add_zero, List.getElem_cons_zero] using h0
          | succ j =>
            have hj' : j < (readTapePrefix tape f (start + 1)).length := by simpa using hj
            have heq : start + ((j + 1 : ℕ) : ℤ) = start + 1 + (j : ℤ) := by omega
            simpa only [heq, List.getElem_cons_succ] using htail.1 j hj'
        · have heq : start + (((readTapePrefix tape f (start + 1)).length + 1 : ℕ) : ℤ) =
              start + 1 + ((readTapePrefix tape f (start + 1)).length : ℤ) := by omega
          simpa only [List.length_cons, heq] using htail.2

/-- The length of `readTapePrefix tape fuel start` is at most `fuel`. -/
theorem length_readTapePrefix_le (tape : ℤ → Option Symbol) (fuel : ℕ) (start : ℤ) :
    (readTapePrefix tape fuel start).length ≤ fuel := by
  induction fuel generalizing start with
  | zero => simp [readTapePrefix]
  | succ f ih =>
    cases h : tape start with
    | none => simp [readTapePrefix, h]
    | some a =>
      simp only [readTapePrefix, h, List.length_cons]
      exact Nat.succ_le_succ (ih (start + 1))

end TapeWord

/-! ### Operational semantics, step lemmas, space, and locality -/

namespace MultiTapeRW

variable {k : ℕ} {Symbol : Type u} {State : Type v}

/-- Initial configuration on `input`: control starts in `M.qStart`, tape `0` holds
`tapeOfList input`, all other tapes are blank, and every head starts at cell `0`. -/
@[expose] def initCfg [NeZero k] (M : MultiTapeRW k Symbol State) (input : List Symbol) :
    TMConfig k Symbol State where
  state := M.qStart
  tapes := fun i => if i = 0 then tapeOfList input else fun _ => none
  heads := fun _ => 0

/-- A configuration is halted when its control state equals `M.qHalt`. -/
abbrev Halted (M : MultiTapeRW k Symbol State) (cfg : TMConfig k Symbol State) : Prop :=
  cfg.state = M.qHalt

/-- One deterministic step of `M`. Configurations in `M.qHalt` are absorbing. -/
@[expose] def step [DecidableEq State] (M : MultiTapeRW k Symbol State)
    (cfg : TMConfig k Symbol State) : TMConfig k Symbol State :=
  if cfg.state = M.qHalt then cfg
  else
    let act := M.delta cfg.state cfg.headSymbols
    { state := act.nextState
      tapes := fun i => Function.update (cfg.tapes i) (cfg.heads i) (act.write i)
      heads := fun i => cfg.heads i + (act.move i).toInt }

/-- Run `M` for `t` steps starting from an arbitrary configuration `cfg`. -/
@[expose] def runFrom [DecidableEq State] (M : MultiTapeRW k Symbol State)
    (cfg : TMConfig k Symbol State) (t : ℕ) : TMConfig k Symbol State :=
  M.step^[t] cfg

/-- Run `M` for `t` steps from the initial configuration on `input`. -/
@[expose] def run [NeZero k] [DecidableEq State] (M : MultiTapeRW k Symbol State)
    (input : List Symbol) (t : ℕ) : TMConfig k Symbol State :=
  M.runFrom (M.initCfg input) t

/-- `M` halts on `input` within `t` steps. -/
@[expose] def HaltsIn [NeZero k] [DecidableEq State] (M : MultiTapeRW k Symbol State)
    (input : List Symbol) (t : ℕ) : Prop :=
  M.Halted (M.run input t)

/-- Cells visited by head `i` during the first `t` steps from `cfg` (inclusive of steps `0` and
`t`). -/
@[expose] def visitedCells [DecidableEq State] (M : MultiTapeRW k Symbol State)
    (cfg : TMConfig k Symbol State) (t : ℕ) (i : Fin k) : Finset ℤ :=
  (Finset.range (t + 1)).image fun m => (M.runFrom cfg m).heads i

/-- Total number of distinct cells visited across all `k` tapes in the first `t` steps from
`cfg`. -/
@[expose] def spaceUsedFrom [DecidableEq State] (M : MultiTapeRW k Symbol State)
    (cfg : TMConfig k Symbol State) (t : ℕ) : ℕ :=
  ∑ i : Fin k, (M.visitedCells cfg t i).card

/-- Total number of distinct cells visited across all `k` tapes in the first `t` steps on
`input`. -/
@[expose] def spaceUsed [NeZero k] [DecidableEq State] (M : MultiTapeRW k Symbol State)
    (input : List Symbol) (t : ℕ) : ℕ :=
  M.spaceUsedFrom (M.initCfg input) t

section StepLemmas

variable [DecidableEq State] (M : MultiTapeRW k Symbol State)

/-- A halted configuration is a fixed point of `step`. -/
theorem step_halted {cfg : TMConfig k Symbol State} (h : M.Halted cfg) : M.step cfg = cfg := by
  simp only [step, h, ↓reduceIte]

/-- A non-halted configuration applies `M.delta cfg.state cfg.headSymbols`. -/
theorem step_of_ne_halt {cfg : TMConfig k Symbol State} (h : ¬M.Halted cfg) :
    M.step cfg =
      let act := M.delta cfg.state cfg.headSymbols
      { state := act.nextState
        tapes := fun i => Function.update (cfg.tapes i) (cfg.heads i) (act.write i)
        heads := fun i => cfg.heads i + (act.move i).toInt } := by
  simp only [step, h, ↓reduceIte]

/-- Zero steps leave the configuration unchanged. -/
theorem runFrom_zero (cfg : TMConfig k Symbol State) : M.runFrom cfg 0 = cfg := rfl

/-- One more step of a run. -/
theorem runFrom_succ (cfg : TMConfig k Symbol State) (t : ℕ) :
    M.runFrom cfg (t + 1) = M.step (M.runFrom cfg t) :=
  Function.iterate_succ_apply' _ _ _

/-- Runs compose additively. -/
theorem runFrom_add (cfg : TMConfig k Symbol State) (m n : ℕ) :
    M.runFrom cfg (m + n) = M.runFrom (M.runFrom cfg m) n := by
  rw [runFrom, Nat.add_comm, Function.iterate_add_apply]
  rfl

/-- Zero steps from the initial configuration on `input` leave it unchanged. -/
theorem run_zero [NeZero k] (input : List Symbol) : M.run input 0 = M.initCfg input := rfl

/-- One more step of a run on `input`. -/
theorem run_succ [NeZero k] (input : List Symbol) (t : ℕ) :
    M.run input (t + 1) = M.step (M.run input t) :=
  M.runFrom_succ _ _

/-- Runs on `input` compose additively. -/
theorem run_add [NeZero k] (input : List Symbol) (m n : ℕ) :
    M.run input (m + n) = M.runFrom (M.run input m) n :=
  M.runFrom_add _ _ _

/-- Once halted, further steps leave the configuration unchanged. -/
theorem runFrom_eq_of_halted (cfg : TMConfig k Symbol State) {τ t : ℕ} (hle : τ ≤ t)
    (hhalt : M.Halted (M.runFrom cfg τ)) : M.runFrom cfg t = M.runFrom cfg τ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  rw [runFrom_add]
  induction d with
  | zero => rfl
  | succ d ih => rw [runFrom_succ, ih, M.step_halted hhalt]

/-- Halting within `t₁` steps implies halting within any `t₂ ≥ t₁` steps. -/
theorem HaltsIn.mono [NeZero k] {M : MultiTapeRW k Symbol State} {input : List Symbol}
    {t₁ t₂ : ℕ} (h : M.HaltsIn input t₁) (hle : t₁ ≤ t₂) : M.HaltsIn input t₂ := by
  rw [HaltsIn, run, M.runFrom_eq_of_halted _ hle h]
  exact h

/-- A run halted by step `t` has a unique earliest halting step `u ≤ t`. -/
theorem exists_first_halt (cfg : TMConfig k Symbol State) {t : ℕ}
    (hhalt : M.Halted (M.runFrom cfg t)) :
    ∃ u ≤ t, M.Halted (M.runFrom cfg u) ∧ ∀ s < u, ¬M.Halted (M.runFrom cfg s) := by
  have hex : ∃ n, M.Halted (M.runFrom cfg n) := ⟨t, hhalt⟩
  exact ⟨Nat.find hex, Nat.find_min' hex hhalt, Nat.find_spec hex,
    fun s hs => Nat.find_min hex hs⟩

/-- A single step moves every head by at most one cell. -/
theorem abs_heads_step_sub_le (cfg : TMConfig k Symbol State) (i : Fin k) :
    |(M.step cfg).heads i - cfg.heads i| ≤ 1 := by
  by_cases h : M.Halted cfg
  · rw [M.step_halted h, sub_self, abs_zero]
    exact zero_le_one
  · rw [M.step_of_ne_halt h]
    simpa only [add_sub_cancel_left] using ((M.delta cfg.state cfg.headSymbols).move i).abs_toInt_le

/-- After `t` steps, every head lies within distance `t` of its starting position. -/
theorem head_dist_le_steps (cfg : TMConfig k Symbol State) (t : ℕ) (i : Fin k) :
    |(M.runFrom cfg t).heads i - cfg.heads i| ≤ (t : ℤ) := by
  induction t with
  | zero => simp [runFrom_zero]
  | succ t ih =>
    rw [runFrom_succ]
    have hstep := abs_le.mp (M.abs_heads_step_sub_le (M.runFrom cfg t) i)
    have hprev := abs_le.mp ih
    exact abs_le.mpr ⟨by omega, by omega⟩

/-- After `t` steps from `initCfg input`, every head lies in `[-t, t]`. -/
theorem abs_heads_run_le [NeZero k] (input : List Symbol) (t : ℕ) (i : Fin k) :
    |(M.run input t).heads i| ≤ (t : ℤ) := by
  simpa only [run, initCfg, sub_zero] using M.head_dist_le_steps (M.initCfg input) t i

/-- A step modifies at most the cell under each head. -/
theorem tapes_step_of_ne (cfg : TMConfig k Symbol State) {i : Fin k} {z : ℤ}
    (hz : z ≠ cfg.heads i) : (M.step cfg).tapes i z = cfg.tapes i z := by
  by_cases h : M.Halted cfg
  · rw [M.step_halted h]
  · rw [M.step_of_ne_halt h]
    exact Function.update_of_ne hz _ _

/-- A cell never occupied by head `i` before step `t` retains its initial contents. -/
theorem tapes_runFrom_eq_of_heads_ne (cfg : TMConfig k Symbol State) {t : ℕ} {i : Fin k} {z : ℤ}
    (h : ∀ m < t, (M.runFrom cfg m).heads i ≠ z) :
    (M.runFrom cfg t).tapes i z = cfg.tapes i z := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [runFrom_succ, M.tapes_step_of_ne _ (Ne.symm (h t (Nat.lt_succ_self t)))]
    exact ih fun m hm => h m (Nat.lt_succ_of_lt hm)

/-- A cell outside the visited set of head `i` retains its initial contents. -/
theorem tapes_runFrom_eq_of_notMem_visitedCells (cfg : TMConfig k Symbol State) {t : ℕ}
    {i : Fin k} {z : ℤ} (hz : z ∉ M.visitedCells cfg t i) :
    (M.runFrom cfg t).tapes i z = cfg.tapes i z :=
  M.tapes_runFrom_eq_of_heads_ne cfg fun m hm hEq =>
    hz (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega), hEq⟩)

/-- Any cell at distance at least `t` from the initial head position is untouched after `t`
steps. -/
theorem tapes_runFrom_eq_of_dist_ge (cfg : TMConfig k Symbol State) {t : ℕ} {i : Fin k} {z : ℤ}
    (hz : (t : ℤ) ≤ |z - cfg.heads i|) : (M.runFrom cfg t).tapes i z = cfg.tapes i z := by
  refine M.tapes_runFrom_eq_of_heads_ne cfg fun m hm hEq => ?_
  have hd := M.head_dist_le_steps cfg m i
  rw [hEq] at hd
  omega

/-- Every cell at coordinate `≥ max input.length t` is blank after `t` steps on `input`. -/
theorem tapes_run_eq_none_of_le [NeZero k] (input : List Symbol) (t : ℕ) (i : Fin k) {z : ℤ}
    (hz : (max input.length t : ℤ) ≤ z) : (M.run input t).tapes i z = none := by
  have hdist : (t : ℤ) ≤ |z - (M.initCfg input).heads i| := by
    have : (t : ℤ) ≤ z := le_trans (by exact_mod_cast le_max_right input.length t) hz
    rw [initCfg, sub_zero, abs_of_nonneg (by omega)]
    exact this
  rw [run, M.tapes_runFrom_eq_of_dist_ge (M.initCfg input) hdist]
  simp only [initCfg]
  split_ifs
  · exact (tapeOfList_eq_none_iff input z).mpr
      (Or.inr (le_trans (by exact_mod_cast le_max_left input.length t) hz))
  · rfl

/-- Locality of a step: configurations agreeing on a cell family `W` containing their heads still
agree on `W` after one step. -/
theorem agreeOn_step {W : Fin k → Set ℤ} {c c' : TMConfig k Symbol State}
    (h : c.AgreeOn W c') (hpos : ∀ i, c.heads i ∈ W i) :
    (M.step c).AgreeOn W (M.step c') := by
  by_cases hq : M.Halted c
  · rw [M.step_halted hq, M.step_halted (h.state_eq.symm.trans hq)]
    exact h
  · have hq' : ¬M.Halted c' := fun hc' => hq (h.state_eq.trans hc')
    rw [M.step_of_ne_halt hq, M.step_of_ne_halt hq', h.state_eq, h.headSymbols_eq hpos]
    refine ⟨rfl, by funext i; simp [h.heads_eq], fun i z hz => ?_⟩
    simp only [← h.heads_eq]
    by_cases hzh : z = c.heads i
    · simp [hzh]
    · simp [Function.update_of_ne hzh, h.tapes_eq i z hz]

/-- Locality of a `t`-step run: agreement on the `t`-ball around the initial heads persists for
`t` steps. -/
theorem agreeOn_runFrom {W : Fin k → Set ℤ} {c c' : TMConfig k Symbol State}
    (h : c.AgreeOn W c') (t : ℕ) (hwindow : ∀ i z, |z - c.heads i| ≤ (t : ℤ) → z ∈ W i) :
    (M.runFrom c t).AgreeOn W (M.runFrom c' t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    have hprev := ih fun i z hz => hwindow i z (hz.trans (by omega))
    rw [runFrom_succ, runFrom_succ]
    refine M.agreeOn_step hprev fun i => hwindow i _ ?_
    exact (M.head_dist_le_steps c t i).trans (by omega)

/-- In `t` steps, at most `k * (t + 1)` tape cells are visited across all `k` tapes. -/
theorem spaceUsedFrom_le_mul_add_one (cfg : TMConfig k Symbol State) (t : ℕ) :
    M.spaceUsedFrom cfg t ≤ k * (t + 1) :=
  calc M.spaceUsedFrom cfg t
      ≤ ∑ _ : Fin k, (t + 1) :=
        Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans_eq (Finset.card_range _)
    _ = k * (t + 1) := by simp

/-- Space usage is monotone in the number of steps. -/
theorem spaceUsedFrom_mono (cfg : TMConfig k Symbol State) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    M.spaceUsedFrom cfg t₁ ≤ M.spaceUsedFrom cfg t₂ :=
  Finset.sum_le_sum fun _ _ => Finset.card_le_card
    (Finset.image_subset_image (Finset.range_mono (Nat.succ_le_succ h)))

/-- Once halted, visited sets stop growing so space usage stays constant. -/
theorem spaceUsedFrom_eq_of_halted (cfg : TMConfig k Symbol State) {τ t : ℕ} (hle : τ ≤ t)
    (hhalt : M.Halted (M.runFrom cfg τ)) : M.spaceUsedFrom cfg t = M.spaceUsedFrom cfg τ := by
  refine Finset.sum_congr rfl fun i _ => congrArg Finset.card (Finset.Subset.antisymm ?_ ?_)
  · intro z hz
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hz
    rcases le_or_gt m τ with hmt | htm
    · exact Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega), rfl⟩
    · rw [M.runFrom_eq_of_halted cfg htm.le hhalt]
      exact Finset.mem_image.mpr ⟨τ, Finset.mem_range.mpr (Nat.lt_succ_self _), rfl⟩
  · exact Finset.image_subset_image (Finset.range_mono (Nat.succ_le_succ hle))

end StepLemmas

/-! ### Output extraction and computation predicates -/

section Output

variable [NeZero k] [DecidableEq State] (M : MultiTapeRW k Symbol State)

/-- Output word on tape `outTape` starting at cell `0` (up to the first blank) after `t` steps on
`input`. Since cells at coordinate `≥ max input.length t` are untouched and blank,
`max input.length t` always suffices as reading fuel. -/
@[expose] def outputAt (input : List Symbol) (t : ℕ) (outTape : Fin k := 0) : List Symbol :=
  readTapePrefix ((M.run input t).tapes outTape) (max input.length t) 0

/-- `M.outputAt input t outTape` is the blank-terminated word starting at cell `0` of `outTape`. -/
theorem readsWordAt_outputAt (input : List Symbol) (t : ℕ) (outTape : Fin k := 0) :
    ReadsWordAt ((M.run input t).tapes outTape) 0 (M.outputAt input t outTape) :=
  readsWordAt_readTapePrefix ⟨max input.length t, le_rfl, by
    simpa only [zero_add, Nat.cast_max] using M.tapes_run_eq_none_of_le input t outTape le_rfl⟩

/-- The output word after `t` steps has length at most `max input.length t`. -/
theorem length_outputAt_le (input : List Symbol) (t : ℕ) (outTape : Fin k := 0) :
    (M.outputAt input t outTape).length ≤ max input.length t :=
  length_readTapePrefix_le _ _ _

/-- `M.outputAt input t outTape = y` holds iff `outTape` holds `y` blank-terminated from cell
`0`. -/
theorem outputAt_eq_iff_readsWordAt (input y : List Symbol) (t : ℕ) (outTape : Fin k := 0) :
    M.outputAt input t outTape = y ↔ ReadsWordAt ((M.run input t).tapes outTape) 0 y :=
  ⟨fun h => h ▸ M.readsWordAt_outputAt input t outTape,
    fun h => (M.readsWordAt_outputAt input t outTape).unique h⟩

/-- Once halted, the output word no longer changes. -/
theorem outputAt_eq_of_halted (input : List Symbol) {τ t : ℕ} (hle : τ ≤ t)
    (hhalt : M.HaltsIn input τ) (outTape : Fin k := 0) :
    M.outputAt input t outTape = M.outputAt input τ outTape := by
  have hrun : M.run input t = M.run input τ := M.runFrom_eq_of_halted _ hle hhalt
  exact (M.outputAt_eq_iff_readsWordAt input _ t outTape).mpr
    (hrun ▸ M.readsWordAt_outputAt input τ outTape)

/-- `M` halts on `input` within `t` steps with blank-terminated word `output` on `outTape` starting
at cell `0`. -/
@[expose] def ComputesInTime (input output : List Symbol) (t : ℕ) (outTape : Fin k := 0) : Prop :=
  M.HaltsIn input t ∧ M.outputAt input t outTape = output

/-- `M` eventually halts on `input` with word `output` on `outTape`. -/
@[expose] def Computes (input output : List Symbol) (outTape : Fin k := 0) : Prop :=
  ∃ t, M.ComputesInTime input output t outTape

/-- Deterministic machines produce at most one output word per input and output tape. -/
theorem Computes.unique {M : MultiTapeRW k Symbol State} {input y₁ y₂ : List Symbol}
    {outTape : Fin k} (h₁ : M.Computes input y₁ outTape) (h₂ : M.Computes input y₂ outTape) :
    y₁ = y₂ := by
  obtain ⟨t₁, hh₁, ho₁⟩ := h₁
  obtain ⟨t₂, hh₂, ho₂⟩ := h₂
  rcases le_total t₁ t₂ with hle | hle
  · rw [← ho₁, ← ho₂, M.outputAt_eq_of_halted input hle hh₁ outTape]
  · rw [← ho₁, ← ho₂, M.outputAt_eq_of_halted input hle hh₂ outTape]

/-- `M` computes `f` relative to encodings `encIn` and `encOut` within time bound `t` on
`outTape`. -/
@[expose] def ComputesFunInTime {α β : Type*} (encIn : α ↪ List Symbol) (encOut : β ↪ List Symbol)
    (f : α → β) (t : α → ℕ) (outTape : Fin k := 0) : Prop :=
  ∀ a, M.ComputesInTime (encIn a) (encOut (f a)) (t a) outTape

/-- `M` decides a Boolean function `f` within time `t` by halting with `some (f a)` at cell `0`
of `outTape` (cells to the right of cell `0` need not be blank). -/
@[expose] def DecidesInTime {α : Type*} (M : MultiTapeRW k Bool State) (encIn : α ↪ List Bool)
    (f : α → Bool) (t : α → ℕ) (outTape : Fin k := 0) : Prop :=
  ∀ a, M.HaltsIn (encIn a) (t a) ∧ (M.run (encIn a) (t a)).tapes outTape 0 = some (f a)

end Output

/-! ### Forward simulation bridge: `MultiTapeRW` to `Turing.MultiTapeTM` -/

/-- Control states of `MultiTapeRW.toMultiTapeTM` and `MultiTapeRW.toMultiTapeTMDecider`. -/
inductive ToMultiState (State : Type v) : Type v
  /-- Initial step: write the origin marker on the auxiliary tape and begin copying input. -/
  | start
  /-- Copy the remaining input symbols onto work tape `0`. -/
  | copy
  /-- Rewind work tape `0` back to cell `0`. -/
  | rewind
  /-- Simulate `M` in state `q`, tracking whether `outTape` lies strictly right of `0` (`true`)
  or strictly left of `0` (`false`) whenever off the origin marker. -/
  | sim (q : State) (rightOfOrigin : Bool)
  /-- Walk `outTape` (and the origin marker in lockstep) back to cell `0`. -/
  | returnOrigin (rightOfOrigin : Bool)
  /-- Emit output symbols from `outTape` starting at cell `0`. -/
  | emit
  deriving DecidableEq

instance ToMultiState.instFinite [Finite State] : Finite (ToMultiState State) := by
  let e : ToMultiState State ≃
      Unit ⊕ Unit ⊕ Unit ⊕ (State × Bool) ⊕ Bool ⊕ Unit :=
    { toFun
        | .start => .inl ()
        | .copy => .inr (.inl ())
        | .rewind => .inr (.inr (.inl ()))
        | .sim q b => .inr (.inr (.inr (.inl (q, b))))
        | .returnOrigin b => .inr (.inr (.inr (.inr (.inl b))))
        | .emit => .inr (.inr (.inr (.inr (.inr ()))))
      invFun
        | .inl () => .start
        | .inr (.inl ()) => .copy
        | .inr (.inr (.inl ())) => .rewind
        | .inr (.inr (.inr (.inl (q, b)))) => .sim q b
        | .inr (.inr (.inr (.inr (.inl b)))) => .returnOrigin b
        | .inr (.inr (.inr (.inr (.inr ())))) => .emit
      left_inv s := by cases s <;> rfl
      right_inv s := by rcases s with ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨q, b⟩ | b | ⟨⟩ <;> rfl }
  exact Finite.of_equiv _ e.symm

section ToMultiTapeTM

variable [NeZero k] [DecidableEq State]

/-- Tape holding a single origin marker `mark` at cell `0` and blank elsewhere. -/
private def originTape (mark : Symbol) : ℤ → Option Symbol :=
  Function.update (fun _ : ℤ => (none : Option Symbol)) (0 : ℤ) (some mark)

private theorem originTape_zero (mark : Symbol) : originTape mark 0 = some mark := by
  simp [originTape]

private theorem originTape_of_ne (mark : Symbol) {z : ℤ} (hz : z ≠ 0) :
    originTape mark z = none := by
  simp [originTape, hz]

/-- Sign invariant for the auxiliary origin-tracking bit: `rightOfOrigin` is `true` strictly right
of `0` and `false` strictly left of `0`. -/
private def OriginInv (pos : ℤ) (rightOfOrigin : Bool) : Prop :=
  (0 < pos → rightOfOrigin = true) ∧ (pos < 0 → rightOfOrigin = false)

private theorem OriginInv.step (mark : Symbol) {pos : ℤ} {b : Bool} (h : OriginInv pos b)
    (m : HeadMove) :
    OriginInv (pos + m.toInt)
      (match originTape mark pos with | some _ => decide (m = .right) | none => b) := by
  by_cases hp : pos = 0
  · subst hp
    rw [originTape_zero]
    cases m <;> simp [OriginInv, HeadMove.toInt]
  · rw [originTape_of_ne mark hp]
    rcases lt_or_gt_of_ne hp with hlt | hgt
    · have hb : b = false := h.2 hlt
      subst hb
      cases m <;> refine ⟨fun h' => ?_, fun _ => rfl⟩ <;> simp [HeadMove.toInt] at h' <;> omega
    · have hb : b = true := h.1 hgt
      subst hb
      cases m <;> refine ⟨fun _ => rfl, fun h' => ?_⟩ <;> simp [HeadMove.toInt] at h' <;> omega

/-- Number of Phase-1 steps used to copy `input` onto work tape `0` and rewind to cell `0`. -/
private def phase1Steps (n : ℕ) : ℕ :=
  if n = 0 then 1 else 2 * n + 2

/-- Core `(k + 1)`-work-tape `MultiTapeTM` simulating `M : MultiTapeRW k Symbol State`.
When `singleCell = false`, Phase 4 emits the blank-terminated word on `outTape` from cell `0`;
when `singleCell = true`, Phase 4 emits only the symbol at cell `0` of `outTape`. -/
private def toMultiTapeTMWith (M : MultiTapeRW k Symbol State) (mark : Symbol)
    (outTape : Fin k) (singleCell : Bool) :
    MultiTapeTM (k + 1) Symbol (ToMultiState State) :=
  MultiTapeTM.ofTr .start fun q inp work =>
    match q with
    | .start =>
      match inp with
      | none =>
        ⟨0, Fin.lastCases (some (some mark), 0) fun _ => (none, 0), none,
          some (.sim M.qStart false)⟩
      | some a =>
        ⟨1, Fin.lastCases (some (some mark), 0) fun j =>
          if j = 0 then (some (some a), 1) else (none, 0), none, some .copy⟩
    | .copy =>
      match inp with
      | none =>
        ⟨0, Fin.lastCases (none, 0) fun j => if j = 0 then (none, -1) else (none, 0),
          none, some .rewind⟩
      | some a =>
        ⟨1, Fin.lastCases (none, 0) fun j => if j = 0 then (some (some a), 1) else (none, 0),
          none, some .copy⟩
    | .rewind =>
      match work (0 : Fin k).castSucc with
      | some _ =>
        ⟨0, Fin.lastCases (none, 0) fun j => if j = 0 then (none, -1) else (none, 0),
          none, some .rewind⟩
      | none =>
        ⟨0, Fin.lastCases (none, 0) fun j => if j = 0 then (none, 1) else (none, 0),
          none, some (.sim M.qStart false)⟩
    | .sim s b =>
      if s = M.qHalt then
        ⟨0, fun _ => (none, 0), none, some (.returnOrigin b)⟩
      else
        let act := M.delta s (fun j => work j.castSucc)
        let mOut := act.move outTape
        let b' := match work (Fin.last k) with
          | some _ => decide (mOut = .right)
          | none => b
        ⟨0, Fin.lastCases (none, mOut.toSignType) fun j =>
          (some (act.write j), (act.move j).toSignType), none, some (.sim act.nextState b')⟩
    | .returnOrigin b =>
      match work (Fin.last k) with
      | some _ => ⟨0, fun _ => (none, 0), none, some .emit⟩
      | none =>
        let dir : SignType := if b then -1 else 1
        ⟨0, Fin.lastCases (none, dir) fun j => if j = outTape then (none, dir) else (none, 0),
          none, some (.returnOrigin b)⟩
    | .emit =>
      if singleCell then
        ⟨0, fun _ => (none, 0), work outTape.castSucc, none⟩
      else
        match work outTape.castSucc with
        | some a =>
          ⟨0, Fin.lastCases (none, 0) fun j => if j = outTape then (none, 1) else (none, 0),
            some a, some .emit⟩
        | none => ⟨0, fun _ => (none, 0), none, none⟩

/-- Computable simulation of a read-write `k`-tape machine `M` on a canonical `(k + 1)`-work-tape
`Turing.MultiTapeTM`: copies input onto work tape `0`, runs `M` step-for-step while tracking cell
`0` of `outTape` with marker `mark` on the auxiliary tape, returns `outTape` to cell `0`, and emits
the blank-terminated output word from `outTape`. -/
def toMultiTapeTM (M : MultiTapeRW k Symbol State) (mark : Symbol) (outTape : Fin k := 0) :
    MultiTapeTM (k + 1) Symbol (ToMultiState State) :=
  toMultiTapeTMWith M mark outTape false

/-- Computable simulation of a read-write `k`-tape Boolean decision machine `M` on a canonical
`(k + 1)`-work-tape `Turing.MultiTapeTM`: copies input, simulates `M`, returns `outTape` to cell
`0`, and emits the single bit at cell `0` of `outTape`. -/
def toMultiTapeTMDecider (M : MultiTapeRW k Bool State) (outTape : Fin k := 0) :
    MultiTapeTM (k + 1) Bool (ToMultiState State) :=
  toMultiTapeTMWith M true outTape true

omit [NeZero k] in
/-- Applying an action that leaves the auxiliary tape `Fin.last k` stationary and acts only on
work tape `i₀.castSucc`. -/
private lemma apply_singleTape {input : List Symbol} {Q : Type v}
    {q q' : Option Q} {ip ip' : Fin (input.length + 2)} {inMv : SignType}
    {i₀ : Fin k} {w : Option (Option Symbol)} {d : SignType} {out : Option Symbol}
    {tLast : ℤ → Option Symbol} {pLast : ℤ}
    {ts ts' : Fin k → ℤ → Option Symbol} {ps ps' : Fin k → ℤ} {emitted emitted' : List Symbol}
    (hip : moveInputPos ip inMv = ip')
    (hts : ∀ j, (if j = i₀ then w.elim (ts i₀) (Function.update (ts i₀) (ps i₀)) else ts j) = ts' j)
    (hps : ∀ j, (if j = i₀ then ps i₀ + d else ps j) = ps' j)
    (hout : emitted ++ out.toList = emitted') :
    (⟨inMv, Fin.lastCases (none, 0) fun j => if j = i₀ then (w, d) else (none, 0),
      out, q'⟩ : Turing.Action (k + 1) Symbol Q).apply
      ⟨q, ip, Fin.lastCases tLast ts, Fin.lastCases pLast ps, emitted⟩ =
    ⟨q', ip', Fin.lastCases tLast ts', Fin.lastCases pLast ps', emitted'⟩ := by
  refine Cfg.ext rfl hip (funext fun l => ?_) (funext fun l => ?_) hout
  · induction l using Fin.lastCases with
    | last => simp [Turing.Action.apply]
    | cast j =>
      simp only [Turing.Action.apply, Fin.lastCases_castSucc]
      by_cases hj : j = i₀
      · subst hj; rw [← hts j]; cases w <;> simp
      · rw [← hts j]; simp [hj]
  · induction l using Fin.lastCases with
    | last => simp [Turing.Action.apply]
    | cast j =>
      simp only [Turing.Action.apply, Fin.lastCases_castSucc]
      by_cases hj : j = i₀
      · subst hj; rw [← hps j]; simp
      · rw [← hps j]; simp [hj]

private lemma toMultiTapeTMWith_copy_loop (M : MultiTapeRW k Symbol State) (mark : Symbol)
    (outTape : Fin k) (singleCell : Bool) (input : List Symbol) (hpos : 1 ≤ input.length) :
    ∀ m (hm : m ≤ input.length), 1 ≤ m →
      (toMultiTapeTMWith M mark outTape singleCell).runFrom
        ((toMultiTapeTMWith M mark outTape singleCell).initCfg input) m =
      ⟨some .copy, ⟨m + 1, by omega⟩,
        Fin.lastCases (originTape mark) fun j =>
          if j = 0 then tapeOfList (input.take m) else fun _ => none,
        Fin.lastCases 0 fun j => if j = 0 then (m : ℤ) else 0, []⟩ := by
  intro m
  induction m with
  | zero => intro _ h1; omega
  | succ m ih =>
    intro hm _
    have hlt : m < input.length := by omega
    have hmv : moveInputPos (⟨1 + m, by omega⟩ : Fin (input.length + 2)) 1 =
        ⟨m + 1 + 1, by omega⟩ :=
      (moveInputPos_pos_of_ne_right _ (by simp; omega)).trans (Fin.ext (by simp; omega))
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · rw [MultiTapeTM.runFrom_one, MultiTapeTM.step_of_state rfl]
      have hinp : ((toMultiTapeTMWith M mark outTape singleCell).initCfg input).inputSymbol =
          some input[0] := inputSymbolInner 0 (by simp) hlt
      rw [hinp]
      simp only [toMultiTapeTMWith, MultiTapeTM.q₀_ofTr, MultiTapeTM.tr_ofTr, Action.apply]
      refine Cfg.ext rfl ?_ (funext fun l => ?_) (funext fun l => ?_) rfl
      · simpa only [MultiTapeNTM.initCfg, Cfg.init, show (1 : Fin (input.length + 2)) =
            ⟨1 + 0, by omega⟩ from Fin.ext (by simp)] using hmv
      · induction l using Fin.lastCases with
        | last => simp [originTape]
        | cast j =>
          dsimp only; simp only [Fin.lastCases_castSucc]
          by_cases hj : j = 0
          · subst hj; simpa only [↓reduceIte, MultiTapeNTM.initCfg, Cfg.init,
              List.take_zero, tapeOfList_nil, Nat.cast_zero] using update_tapeOfList_take input hlt
          · simp [hj]
      · induction l using Fin.lastCases with
        | last => simp
        | cast j =>
          dsimp only; simp only [Fin.lastCases_castSucc]
          by_cases hj : j = 0 <;> simp [hj]
    · rw [MultiTapeTM.runFrom_succ, ih (by omega) hmpos, MultiTapeTM.step_of_state rfl,
        inputSymbolInner m (by simp; omega) hlt]
      simp only [toMultiTapeTMWith, MultiTapeTM.tr_ofTr]
      refine apply_singleTape ?_ (fun j => ?_) (fun j => ?_) (by simp)
      · simpa only [show (⟨m + 1, by omega⟩ : Fin (input.length + 2)) =
            ⟨1 + m, by omega⟩ from Fin.ext (by simp; omega)] using hmv
      · by_cases hj : j = 0 <;> simp [hj, update_tapeOfList_take input hlt]
      · by_cases hj : j = 0 <;> simp [hj]

private lemma toMultiTapeTMWith_rewind_loop (M : MultiTapeRW k Symbol State) (mark : Symbol)
    (outTape : Fin k) (singleCell : Bool) (input : List Symbol) (ip : Fin (input.length + 2)) :
    ∀ d ≤ input.length,
      (toMultiTapeTMWith M mark outTape singleCell).runFrom
        ⟨some .rewind, ip,
          Fin.lastCases (originTape mark) (M.initCfg input).tapes,
          Fin.lastCases 0 fun j => if j = 0 then ((input.length : ℤ) - 1) else 0, []⟩ d =
      ⟨some .rewind, ip,
        Fin.lastCases (originTape mark) (M.initCfg input).tapes,
        Fin.lastCases 0 fun j => if j = 0 then ((input.length : ℤ) - 1 - d) else 0, []⟩ := by
  intro d
  induction d with
  | zero => intro _; simp [MultiTapeTM.runFrom]
  | succ d ih =>
    intro hd
    rw [MultiTapeTM.runFrom_succ, ih (by omega), MultiTapeTM.step_of_state rfl]
    have hidx : input.length - 1 - d < input.length := by omega
    have hsym : (M.initCfg input).tapes 0 ((input.length : ℤ) - 1 - d) =
        some input[input.length - 1 - d] := by
      have hz : (input.length : ℤ) - 1 - d = ((input.length - 1 - d : ℕ) : ℤ) := by omega
      simp only [initCfg, ↓reduceIte, hz, tapeOfList_ofNat, List.getElem?_eq_getElem hidx]
    simp only [toMultiTapeTMWith, MultiTapeTM.tr_ofTr, Cfg.workTapeSymbols, Fin.lastCases_castSucc,
      ↓reduceIte, hsym]
    refine apply_singleTape (moveInputPos_zero ip) (fun j => ?_) (fun j => ?_) (by simp)
    · by_cases hj : j = 0 <;> simp [hj]
    · by_cases hj : j = 0
      · simp only [hj, ↓reduceIte, SignType.coe_neg_one]; omega
      · simp [hj]

private lemma toMultiTapeTMWith_phase1 (M : MultiTapeRW k Symbol State) (mark : Symbol)
    (outTape : Fin k) (singleCell : Bool) (input : List Symbol) :
    ∃ ip : Fin (input.length + 2),
      (toMultiTapeTMWith M mark outTape singleCell).runFrom
        ((toMultiTapeTMWith M mark outTape singleCell).initCfg input) (phase1Steps input.length) =
      ⟨some (.sim (M.initCfg input).state false), ip,
        Fin.lastCases (originTape mark) (M.initCfg input).tapes,
        Fin.lastCases ((M.initCfg input).heads outTape) (M.initCfg input).heads, []⟩ := by
  cases input with
  | nil =>
    refine ⟨1, ?_⟩
    rw [show phase1Steps ([] : List Symbol).length = 1 from rfl,
      MultiTapeTM.runFrom_one, MultiTapeTM.step_of_state rfl]
    have hinp : ((toMultiTapeTMWith M mark outTape singleCell).initCfg []).inputSymbol = none :=
      inputSymbol_eq_none_of_boundary (.inr (by simp))
    rw [hinp]
    simp only [toMultiTapeTMWith, MultiTapeTM.q₀_ofTr, MultiTapeTM.tr_ofTr, Action.apply]
    refine Cfg.ext rfl (by simp) (funext fun l => ?_) (funext fun l => ?_) rfl
    · induction l using Fin.lastCases with
      | last => simp [originTape]
      | cast j => dsimp only; simp only [Fin.lastCases_castSucc]; by_cases hj : j = 0 <;>
          simp [hj, initCfg]
    · induction l using Fin.lastCases <;> simp [initCfg]
  | cons a xs =>
    set input := a :: xs
    have hpos : 1 ≤ input.length := by simp [input]
    have hsteps : phase1Steps input.length = ((input.length + 1) + input.length) + 1 := by
      simp [phase1Steps, show input.length ≠ 0 by omega]; omega
    let ip : Fin (input.length + 2) := ⟨input.length + 1, by omega⟩
    refine ⟨ip, ?_⟩
    rw [hsteps, MultiTapeTM.runFrom_add, MultiTapeTM.runFrom_add, MultiTapeTM.runFrom_add,
      toMultiTapeTMWith_copy_loop M mark outTape singleCell input hpos input.length le_rfl hpos]
    have hcopy_end : (toMultiTapeTMWith M mark outTape singleCell).runFrom
        ⟨some .copy, ip,
          Fin.lastCases (originTape mark) fun j =>
            if j = 0 then tapeOfList (input.take input.length) else fun _ => none,
          Fin.lastCases 0 fun j => if j = 0 then (input.length : ℤ) else 0, []⟩ 1 =
        ⟨some .rewind, ip, Fin.lastCases (originTape mark) (M.initCfg input).tapes,
          Fin.lastCases 0 fun j => if j = 0 then ((input.length : ℤ) - 1) else 0, []⟩ := by
      rw [MultiTapeTM.runFrom_one, MultiTapeTM.step_of_state rfl,
        inputSymbol_eq_none_of_boundary (.inr rfl)]
      simp only [toMultiTapeTMWith, MultiTapeTM.tr_ofTr]
      refine apply_singleTape (moveInputPos_zero ip) (fun j => ?_) (fun j => ?_) (by simp)
      · by_cases hj : j = 0 <;> simp [hj, initCfg]
      · by_cases hj : j = 0
        · simp only [hj, ↓reduceIte, SignType.coe_neg_one]; omega
        · simp [hj]
    rw [hcopy_end, toMultiTapeTMWith_rewind_loop M mark outTape singleCell input ip
      input.length le_rfl, MultiTapeTM.runFrom_one, MultiTapeTM.step_of_state rfl]
    have hblank : (M.initCfg input).tapes 0 ((input.length : ℤ) - 1 - input.length) = none := by
      rw [show (input.length : ℤ) - 1 - input.length = -1 by omega]
      simp only [initCfg, ↓reduceIte]; rfl
    simp only [toMultiTapeTMWith, MultiTapeTM.tr_ofTr, Cfg.workTapeSymbols, Fin.lastCases_castSucc,
      ↓reduceIte, hblank]
    refine apply_singleTape (moveInputPos_zero ip) (fun j => ?_) (fun j => ?_) (by simp)
    · by_cases hj : j = 0 <;> simp [hj]
    · by_cases hj : j = 0
      · simp only [hj, ↓reduceIte, initCfg, SignType.coe_one]; omega
      · simp [hj, initCfg]

private lemma toMultiTapeTMWith_sim_run (M : MultiTapeRW k Symbol State) (mark : Symbol)
    (outTape : Fin k) (singleCell : Bool) {input : List Symbol} (ip : Fin (input.length + 2))
    (cfg : TMConfig k Symbol State) :
    ∀ n (b : Bool), OriginInv (cfg.heads outTape) b →
      (∀ s < n, ¬M.Halted (M.runFrom cfg s)) →
      ∃ b', OriginInv ((M.runFrom cfg n).heads outTape) b' ∧
        (toMultiTapeTMWith M mark outTape singleCell).runFrom
          ⟨some (.sim cfg.state b), ip,
            Fin.lastCases (originTape mark) cfg.tapes,
            Fin.lastCases (cfg.heads outTape) cfg.heads, []⟩ n =
        ⟨some (.sim (M.runFrom cfg n).state b'), ip,
          Fin.lastCases (originTape mark) (M.runFrom cfg n).tapes,
          Fin.lastCases ((M.runFrom cfg n).heads outTape) (M.runFrom cfg n).heads, []⟩ := by
  intro n
  induction n with
  | zero => intro b hb _; exact ⟨b, hb, rfl⟩
  | succ n ih =>
    intro b hb hrun
    obtain ⟨b₁, hb₁, hprev⟩ := ih b hb fun s hs => hrun s (Nat.lt_succ_of_lt hs)
    have hne : ¬M.Halted (M.runFrom cfg n) := hrun n (Nat.lt_succ_self n)
    let act := M.delta (M.runFrom cfg n).state (M.runFrom cfg n).headSymbols
    let b₂ := match originTape mark ((M.runFrom cfg n).heads outTape) with
      | some _ => decide (act.move outTape = HeadMove.right)
      | none => b₁
    refine ⟨b₂, ?_, ?_⟩
    · rw [M.runFrom_succ, M.step_of_ne_halt hne]
      exact hb₁.step mark (act.move outTape)
    · rw [MultiTapeTM.runFrom_succ, hprev, MultiTapeTM.step_of_state rfl]
      simp only [toMultiTapeTMWith, MultiTapeTM.tr_ofTr, show (M.runFrom cfg n).state ≠ M.qHalt
        from hne, ↓reduceIte, Cfg.workTapeSymbols, Fin.lastCases_castSucc, Fin.lastCases_last,
        Action.apply, moveInputPos_zero]
      rw [M.runFrom_succ, M.step_of_ne_halt hne]
      refine Cfg.ext rfl rfl (funext fun l => ?_) (funext fun l => ?_) rfl
      · dsimp only
        induction l using Fin.lastCases with
        | last => simp
        | cast j => simp only [Fin.lastCases_castSucc]; rfl
      · dsimp only
        induction l using Fin.lastCases with
        | last =>
          simp only [Fin.lastCases_last]
          exact congrArg _ (HeadMove.toInt_eq_toSignType _).symm
        | cast j =>
          simp only [Fin.lastCases_castSucc]
          exact congrArg _ (HeadMove.toInt_eq_toSignType _).symm

private lemma toMultiTapeTMWith_returnOrigin_loop (M : MultiTapeRW k Symbol State) (mark : Symbol)
    (outTape : Fin k) (singleCell : Bool) {input : List Symbol} (ip : Fin (input.length + 2))
    (tapes : Fin k → ℤ → Option Symbol) (heads : Fin k → ℤ) (b : Bool)
    (hb : OriginInv (heads outTape) b) :
    ∀ d ≤ (heads outTape).natAbs,
      (toMultiTapeTMWith M mark outTape singleCell).runFrom
        ⟨some (.returnOrigin b), ip,
          Fin.lastCases (originTape mark) tapes,
          Fin.lastCases (heads outTape) heads, []⟩ d =
      ⟨some (.returnOrigin b), ip,
        Fin.lastCases (originTape mark) tapes,
        Fin.lastCases (if b then heads outTape - d else heads outTape + d)
          (fun j => if j = outTape then
            (if b then heads outTape - d else heads outTape + d) else heads j), []⟩ := by
  intro d
  induction d with
  | zero =>
    intro _
    rw [MultiTapeTM.runFrom, Function.iterate_zero_apply]
    refine Cfg.ext rfl rfl rfl (funext fun l => ?_) rfl
    induction l using Fin.lastCases with
    | last => cases b <;> simp
    | cast j =>
      simp only [Fin.lastCases_castSucc]
      by_cases hj : j = outTape
      · subst hj; cases b <;> simp
      · simp [hj]
  | succ d ih =>
    intro hd
    rw [MultiTapeTM.runFrom_succ, ih (by omega), MultiTapeTM.step_of_state rfl]
    have hp_ne : (if b then heads outTape - d else heads outTape + d) ≠ 0 := by
      cases hb' : b
      · have hle : heads outTape ≤ 0 := by
          by_contra hgt; exact Bool.false_ne_true (hb'.symm.trans (hb.1 (by omega)))
        simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · have hge : 0 ≤ heads outTape := by
          by_contra hlt; exact Bool.false_ne_true ((hb.2 (by omega)).symm.trans hb')
        simp only [↓reduceIte]; omega
    simp only [toMultiTapeTMWith, MultiTapeTM.tr_ofTr, Cfg.workTapeSymbols, Fin.lastCases_last,
      originTape_of_ne mark hp_ne, Action.apply, moveInputPos_zero]
    refine Cfg.ext rfl rfl (funext fun l => ?_) (funext fun l => ?_) rfl
    · induction l using Fin.lastCases with
      | last => simp
      | cast j =>
        simp only [Fin.lastCases_castSucc]
        by_cases hj : j = outTape <;> simp [hj]
    · induction l using Fin.lastCases with
      | last => cases b <;> simp <;> omega
      | cast j =>
        simp only [Fin.lastCases_castSucc]
        by_cases hj : j = outTape
        · subst hj; cases b <;> simp <;> omega
        · simp [hj]

private lemma toMultiTapeTMWith_returnOrigin (M : MultiTapeRW k Symbol State) (mark : Symbol)
    (outTape : Fin k) (singleCell : Bool) {input : List Symbol} (ip : Fin (input.length + 2))
    (tapes : Fin k → ℤ → Option Symbol) (heads : Fin k → ℤ) (b : Bool)
    (hb : OriginInv (heads outTape) b) :
    (toMultiTapeTMWith M mark outTape singleCell).runFrom
      ⟨some (.returnOrigin b), ip,
        Fin.lastCases (originTape mark) tapes,
        Fin.lastCases (heads outTape) heads, []⟩ ((heads outTape).natAbs + 1) =
    ⟨some .emit, ip,
      Fin.lastCases (originTape mark) tapes,
      Fin.lastCases 0 (fun j => if j = outTape then 0 else heads j), []⟩ := by
  have hzero : (if b then heads outTape - (heads outTape).natAbs
      else heads outTape + (heads outTape).natAbs) = 0 := by
    cases hb' : b
    · have hle : heads outTape ≤ 0 := by
        by_contra hgt; exact Bool.false_ne_true (hb'.symm.trans (hb.1 (by omega)))
      simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · have hge : 0 ≤ heads outTape := by
        by_contra hlt; exact Bool.false_ne_true ((hb.2 (by omega)).symm.trans hb')
      simp only [↓reduceIte]; omega
  rw [MultiTapeTM.runFrom_succ,
    toMultiTapeTMWith_returnOrigin_loop M mark outTape singleCell ip tapes heads b hb _ le_rfl,
    hzero, MultiTapeTM.step_of_state rfl]
  simp [toMultiTapeTMWith, originTape_zero, Cfg.workTapeSymbols, Action.apply]

private lemma toMultiTapeTMWith_toEmit (M : MultiTapeRW k Symbol State) (mark : Symbol)
    (outTape : Fin k) (singleCell : Bool) {input : List Symbol} {t : ℕ}
    (hhalt : M.HaltsIn input t) :
    ∃ (T₃ : ℕ) (ip : Fin (input.length + 2)),
      T₃ ≤ 2 * input.length + 2 * t + 4 ∧
      (toMultiTapeTMWith M mark outTape singleCell).runFrom
        ((toMultiTapeTMWith M mark outTape singleCell).initCfg input) T₃ =
      ⟨some .emit, ip,
        Fin.lastCases (originTape mark) (M.run input t).tapes,
        Fin.lastCases 0 (fun j => if j = outTape then 0 else (M.run input t).heads j), []⟩ := by
  obtain ⟨u, hu, huHalt, huMin⟩ := M.exists_first_halt (M.initCfg input) hhalt
  have hrunEq : M.run input u = M.run input t := (M.runFrom_eq_of_halted _ hu huHalt).symm
  obtain ⟨ip, hph1⟩ := toMultiTapeTMWith_phase1 M mark outTape singleCell input
  obtain ⟨b', hb', hsim⟩ := toMultiTapeTMWith_sim_run M mark outTape singleCell ip
    (M.initCfg input) u false ⟨by simp [initCfg], by simp [initCfg]⟩ huMin
  have hhead : ((M.runFrom (M.initCfg input) u).heads outTape).natAbs ≤ u := by
    have := abs_le.mp (M.abs_heads_run_le input u outTape)
    rw [run] at this
    omega
  refine ⟨((phase1Steps input.length + u) + 1) +
      (((M.runFrom (M.initCfg input) u).heads outTape).natAbs + 1), ip, ?_, ?_⟩
  · unfold phase1Steps
    split_ifs <;> omega
  · rw [MultiTapeTM.runFrom_add (m := (phase1Steps input.length + u) + 1),
      MultiTapeTM.runFrom_add (m := phase1Steps input.length + u),
      MultiTapeTM.runFrom_add (m := phase1Steps input.length), hph1, hsim]
    have hleave : (toMultiTapeTMWith M mark outTape singleCell).runFrom
        ⟨some (.sim (M.runFrom (M.initCfg input) u).state b'), ip,
          Fin.lastCases (originTape mark) (M.runFrom (M.initCfg input) u).tapes,
          Fin.lastCases ((M.runFrom (M.initCfg input) u).heads outTape)
            (M.runFrom (M.initCfg input) u).heads, []⟩ 1 =
        ⟨some (.returnOrigin b'), ip,
          Fin.lastCases (originTape mark) (M.runFrom (M.initCfg input) u).tapes,
          Fin.lastCases ((M.runFrom (M.initCfg input) u).heads outTape)
            (M.runFrom (M.initCfg input) u).heads, []⟩ := by
      rw [MultiTapeTM.runFrom_one, MultiTapeTM.step_of_state rfl]
      simp [toMultiTapeTMWith, show (M.runFrom (M.initCfg input) u).state = M.qHalt from huHalt,
        Action.apply]
    rw [hleave, toMultiTapeTMWith_returnOrigin M mark outTape singleCell ip _ _ b' hb']
    rw [show M.runFrom (M.initCfg input) u = M.run input t from hrunEq]

private lemma toMultiTapeTM_emit_loop (M : MultiTapeRW k Symbol State) (mark : Symbol)
    (outTape : Fin k) {input y : List Symbol} (ip : Fin (input.length + 2))
    (tapes : Fin k → ℤ → Option Symbol) (heads : Fin k → ℤ)
    (hword : ReadsWordAt (tapes outTape) 0 y) :
    ∀ n ≤ y.length,
      (M.toMultiTapeTM mark outTape).runFrom
        ⟨some .emit, ip, Fin.lastCases (originTape mark) tapes,
          Fin.lastCases 0 (fun j => if j = outTape then 0 else heads j), []⟩ n =
      ⟨some .emit, ip, Fin.lastCases (originTape mark) tapes,
        Fin.lastCases 0 (fun j => if j = outTape then (n : ℤ) else heads j), y.take n⟩ := by
  intro n
  induction n with
  | zero => simp [MultiTapeTM.runFrom]
  | succ n ih =>
    intro hn
    have hlt : n < y.length := by omega
    rw [MultiTapeTM.runFrom_succ, ih (by omega), MultiTapeTM.step_of_state rfl]
    have hsym : tapes outTape n = some y[n] := by
      simpa only [zero_add] using hword.1 n hlt
    simp only [toMultiTapeTM, toMultiTapeTMWith, MultiTapeTM.tr_ofTr, Bool.false_eq_true,
      ↓reduceIte, Cfg.workTapeSymbols, Fin.lastCases_castSucc, hsym]
    refine apply_singleTape (moveInputPos_zero ip) (fun j => ?_) (fun j => ?_) ?_
    · by_cases hj : j = outTape <;> simp [hj]
    · by_cases hj : j = outTape <;> simp [hj]
    · rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some]

/-- Exact time-and-space simulation of `MultiTapeRW.ComputesInTime`: if `M` computes `output` from
`input` in `t` steps on `outTape`, then `M.toMultiTapeTM mark outTape` computes `output` in
`2 * input.length + 2 * t + output.length + 5` steps and `(k + 1) * (T + 1)` space. -/
theorem computesInTimeAndSpace_toMultiTapeTM (M : MultiTapeRW k Symbol State) (mark : Symbol)
    {input output : List Symbol} {t : ℕ} {outTape : Fin k}
    (h : M.ComputesInTime input output t outTape) :
    let T := 2 * input.length + 2 * t + output.length + 5
    (M.toMultiTapeTM mark outTape).ComputesInTimeAndSpace input output T ((k + 1) * (T + 1)) := by
  intro T
  obtain ⟨T₃, ip, hT₃, hrun₃⟩ := toMultiTapeTMWith_toEmit M mark outTape false h.1
  change (M.toMultiTapeTM mark outTape).runFrom
      ((M.toMultiTapeTM mark outTape).initCfg input) T₃ = _ at hrun₃
  have hword : ReadsWordAt ((M.run input t).tapes outTape) 0 output :=
    (M.outputAt_eq_iff_readsWordAt input output t outTape).mp h.2
  have hemit : (M.toMultiTapeTM mark outTape).runFrom
      ((M.toMultiTapeTM mark outTape).initCfg input) (T₃ + (output.length + 1)) =
      ⟨none, ip, Fin.lastCases (originTape mark) (M.run input t).tapes,
        Fin.lastCases 0 (fun j => if j = outTape then (output.length : ℤ)
          else (M.run input t).heads j), output⟩ := by
    rw [MultiTapeTM.runFrom_add, hrun₃, MultiTapeTM.runFrom_succ,
      toMultiTapeTM_emit_loop M mark outTape ip _ _ hword _ le_rfl,
      MultiTapeTM.step_of_state rfl]
    have hblank : (M.run input t).tapes outTape output.length = none := by
      simpa only [zero_add] using hword.2
    simp only [toMultiTapeTM, toMultiTapeTMWith, MultiTapeTM.tr_ofTr, Bool.false_eq_true,
      ↓reduceIte, Cfg.workTapeSymbols, Fin.lastCases_castSucc, hblank, Action.apply,
      moveInputPos_zero, SignType.coe_zero, add_zero, Option.toList_none, List.append_nil,
      List.take_length]
  have hhalt_u : ((M.toMultiTapeTM mark outTape).runFrom
      ((M.toMultiTapeTM mark outTape).initCfg input) (T₃ + (output.length + 1))).Halted := by
    rw [hemit]
  have hle : T₃ + (output.length + 1) ≤ T := by omega
  have hhalt_T : ((M.toMultiTapeTM mark outTape).runFrom
      ((M.toMultiTapeTM mark outTape).initCfg input) T).Halted := by
    rw [MultiTapeTM.runFrom_eq_of_halt _ _ hle hhalt_u]
    exact hhalt_u
  refine ⟨⟨T₃ + (output.length + 1), hhalt_u, by rw [hemit]⟩,
    MultiTapeTM.runsInTime_of_halted hhalt_T,
    MultiTapeTM.runsInSpace_of_halted hhalt_T (MultiTapeNTM.RunPath.space_le_mul_time_add_one _)⟩

/-- Input-only time-and-space bound for `toMultiTapeTM`: since `output.length ≤ max input.length t`,
`3 * input.length + 3 * t + 5` steps always suffice. -/
theorem computesInTimeAndSpace_toMultiTapeTM_of_input (M : MultiTapeRW k Symbol State)
    (mark : Symbol) {input output : List Symbol} {t : ℕ} {outTape : Fin k}
    (h : M.ComputesInTime input output t outTape) :
    let T := 3 * input.length + 3 * t + 5
    (M.toMultiTapeTM mark outTape).ComputesInTimeAndSpace input output T ((k + 1) * (T + 1)) := by
  intro T
  have hlen : output.length ≤ max input.length t := by
    rw [← h.2]
    exact M.length_outputAt_le input t outTape
  have hbase := computesInTimeAndSpace_toMultiTapeTM M mark h
  exact ⟨hbase.1, hbase.2.1.mono (by omega), hbase.2.2.mono (Nat.mul_le_mul_left _ (by omega))⟩

/-- `M.toMultiTapeTM` halts within `3 * input.length + 3 * t + 5` steps whenever `M` halts within
`t` steps. -/
theorem runsInTime_toMultiTapeTM (M : MultiTapeRW k Symbol State) (mark : Symbol)
    {input : List Symbol} {t : ℕ} {outTape : Fin k} (h : M.HaltsIn input t) :
    (M.toMultiTapeTM mark outTape).RunsInTime input (3 * input.length + 3 * t + 5) :=
  (computesInTimeAndSpace_toMultiTapeTM_of_input M mark ⟨h, rfl⟩).2.1

private lemma halts_of_toMultiTapeTMWith_halted (M : MultiTapeRW k Symbol State) (mark : Symbol)
    (outTape : Fin k) (singleCell : Bool) {input : List Symbol} {T : ℕ}
    (hT : ((toMultiTapeTMWith M mark outTape singleCell).runFrom
      ((toMultiTapeTMWith M mark outTape singleCell).initCfg input) T).Halted) :
    ∃ t, M.HaltsIn input t := by
  by_contra hno
  set N := max T (phase1Steps input.length)
  have hhaltN : ((toMultiTapeTMWith M mark outTape singleCell).runFrom
      ((toMultiTapeTMWith M mark outTape singleCell).initCfg input) N).Halted := by
    rw [MultiTapeTM.runFrom_eq_of_halt _ _ (le_max_left _ _) hT]
    exact hT
  obtain ⟨ip, hph1⟩ := toMultiTapeTMWith_phase1 M mark outTape singleCell input
  obtain ⟨b', -, hsim⟩ := toMultiTapeTMWith_sim_run M mark outTape singleCell ip
    (M.initCfg input) (N - phase1Steps input.length) false
    ⟨by simp [initCfg], by simp [initCfg]⟩ (fun s _ hs => hno ⟨s, hs⟩)
  rw [Cfg.Halted, show N = phase1Steps input.length + (N - phase1Steps input.length) by omega,
    MultiTapeTM.runFrom_add, hph1, hsim] at hhaltN
  exact Option.some_ne_none _ hhaltN

/-- `M.toMultiTapeTM` computes `output` from `input` iff `M` computes `output` from `input` on
`outTape`. -/
theorem computes_toMultiTapeTM_iff (M : MultiTapeRW k Symbol State) (mark : Symbol)
    (input output : List Symbol) (outTape : Fin k := 0) :
    (M.toMultiTapeTM mark outTape).Computes input output ↔ M.Computes input output outTape := by
  constructor
  · rintro ⟨T, hT, hout⟩
    obtain ⟨t, ht⟩ := halts_of_toMultiTapeTMWith_halted M mark outTape false hT
    obtain ⟨T', hT', hout'⟩ := (computesInTimeAndSpace_toMultiTapeTM M mark ⟨ht, rfl⟩).1
    have heq : M.outputAt input t outTape = output := by
      rcases le_total T T' with hle | hle
      · rw [← hout', MultiTapeTM.runFrom_eq_of_halt _ _ hle hT, hout]
      · rw [← hout, MultiTapeTM.runFrom_eq_of_halt _ _ hle hT', hout']
    exact ⟨t, ht, heq⟩
  · rintro ⟨t, ht⟩
    exact (computesInTimeAndSpace_toMultiTapeTM M mark ht).1

/-- Any function computed in polynomial time by a finite-state `MultiTapeRW` over `Bool` is
computable in polynomial time on canonical `Turing.MultiTapeTM`. -/
theorem polyTime_toMultiTapeTM {State : Type} [DecidableEq State] [Finite State]
    {α β : Type*} (M : MultiTapeRW k Bool State)
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {f : α → β} {t : ℕ → ℕ} {outTape : Fin k}
    (ht : Cslib.PolynomiallyBounded t)
    (hcomp : M.ComputesFunInTime encIn encOut f (fun a => t (encIn a).length) outTape) :
    MultiTapeTM.ComputableInPolyTime f encIn encOut := by
  have hcts : MultiTapeTM.ComputableInTimeAndSpace f encIn encOut
      (fun a => 3 * (encIn a).length + 3 * t (encIn a).length + 5)
      (fun a => (k + 1) * (3 * (encIn a).length + 3 * t (encIn a).length + 6)) :=
    ⟨k + 1, ToMultiState State, inferInstance, M.toMultiTapeTM true outTape,
      fun a => computesInTimeAndSpace_toMultiTapeTM_of_input M true (hcomp a)⟩
  have hpoly : Cslib.PolynomiallyBounded (fun n => 3 * n + 3 * t n + 5) := by fun_prop
  exact hcts.computableInPolyTime hpoly

/-- Exact time-and-space simulation for a single-cell Boolean decider `M.toMultiTapeTMDecider`. -/
theorem computesInTimeAndSpace_toMultiTapeTMDecider (M : MultiTapeRW k Bool State)
    {input : List Bool} {b : Bool} {t : ℕ} {outTape : Fin k}
    (hhalt : M.HaltsIn input t) (hbit : (M.run input t).tapes outTape 0 = some b) :
    let T := 2 * input.length + 2 * t + 5
    (M.toMultiTapeTMDecider outTape).ComputesInTimeAndSpace input [b] T ((k + 1) * (T + 1)) := by
  intro T
  obtain ⟨T₃, ip, hT₃, hrun₃⟩ := toMultiTapeTMWith_toEmit M true outTape true hhalt
  change (M.toMultiTapeTMDecider outTape).runFrom
      ((M.toMultiTapeTMDecider outTape).initCfg input) T₃ = _ at hrun₃
  have hfin : (M.toMultiTapeTMDecider outTape).runFrom
      ((M.toMultiTapeTMDecider outTape).initCfg input) (T₃ + 1) =
      ⟨none, ip, Fin.lastCases (originTape true) (M.run input t).tapes,
        Fin.lastCases 0 (fun j => if j = outTape then 0 else (M.run input t).heads j), [b]⟩ := by
    rw [MultiTapeTM.runFrom_succ, hrun₃, MultiTapeTM.step_of_state rfl]
    simp [toMultiTapeTMDecider, toMultiTapeTMWith, Cfg.workTapeSymbols, hbit, Action.apply]
  have hhalt_u : ((M.toMultiTapeTMDecider outTape).runFrom
      ((M.toMultiTapeTMDecider outTape).initCfg input) (T₃ + 1)).Halted := by
    rw [hfin]
  have hhalt_T : ((M.toMultiTapeTMDecider outTape).runFrom
      ((M.toMultiTapeTMDecider outTape).initCfg input) T).Halted := by
    rw [MultiTapeTM.runFrom_eq_of_halt _ _ (by omega) hhalt_u]
    exact hhalt_u
  refine ⟨⟨T₃ + 1, hhalt_u, by rw [hfin]⟩, MultiTapeTM.runsInTime_of_halted hhalt_T,
    MultiTapeTM.runsInSpace_of_halted hhalt_T (MultiTapeNTM.RunPath.space_le_mul_time_add_one _)⟩

/-- A Boolean function decided in polynomial time at cell `0` of `outTape` by a finite-state
`MultiTapeRW` is computable in polynomial time on canonical `Turing.MultiTapeTM`. -/
theorem polyTime_of_decidesInTime {State : Type} [DecidableEq State] [Finite State]
    {α : Type*} (M : MultiTapeRW k Bool State)
    {encIn : α ↪ List Bool} {f : α → Bool} {t : ℕ → ℕ} {outTape : Fin k}
    (ht : Cslib.PolynomiallyBounded t)
    (hdec : M.DecidesInTime encIn f (fun a => t (encIn a).length) outTape) :
    MultiTapeTM.ComputableInPolyTime f encIn Cslib.Encoding.encBool := by
  have hcts : MultiTapeTM.ComputableInTimeAndSpace f encIn Cslib.Encoding.encBool
      (fun a => 2 * (encIn a).length + 2 * t (encIn a).length + 5)
      (fun a => (k + 1) * (2 * (encIn a).length + 2 * t (encIn a).length + 6)) :=
    ⟨k + 1, ToMultiState State, inferInstance, M.toMultiTapeTMDecider outTape,
      fun a => computesInTimeAndSpace_toMultiTapeTMDecider M (hdec a).1 (hdec a).2⟩
  have hpoly : Cslib.PolynomiallyBounded (fun n => 2 * n + 2 * t n + 5) := by fun_prop
  exact hcts.computableInPolyTime hpoly

end ToMultiTapeTM

/-! ### Reverse simulation bridge: `Turing.MultiTapeTM` to `MultiTapeRW` -/

/-- Control states of `MultiTapeRW.ofMultiTapeTM`: either running in state `q` with `atLeft`
recording whether a blank on tape `0` is the left boundary (`true`) or right boundary (`false`),
or halted (`halt`). -/
inductive OfMultiState (State : Type v) : Type v
  /-- Active control state `q`, with boundary disambiguation bit `atLeft`. -/
  | run (q : State) (atLeft : Bool)
  /-- Absorbing halting state. -/
  | halt
  deriving DecidableEq

instance OfMultiState.instFinite [Finite State] : Finite (OfMultiState State) := by
  let e : OfMultiState State ≃ Option (State × Bool) :=
    { toFun
        | .run q b => some (q, b)
        | .halt => none
      invFun
        | some (q, b) => .run q b
        | none => .halt
      left_inv s := by cases s <;> rfl
      right_inv s := by rcases s with _ | ⟨q, b⟩ <;> rfl }
  exact Finite.of_equiv _ e.symm

section OfMultiTapeTM

/-- Input-head move and next boundary-disambiguation bit for simulating the clamped input head of
`Turing.MultiTapeTM` on read-write tape `0`. -/
private def clampedInputStep (inp : Option Symbol) (m : SignType) (atLeft : Bool) :
    HeadMove × Bool :=
  match inp, m with
  | some _, .neg => (.left, true)
  | some _, .zero => (.stay, atLeft)
  | some _, .pos => (.right, false)
  | none, .neg => if atLeft then (.stay, true) else (.left, true)
  | none, .zero => (.stay, atLeft)
  | none, .pos => if atLeft then (.right, false) else (.stay, false)

/-- Exact step-for-step simulation of a `k`-work-tape `Turing.MultiTapeTM` on a `(k + 2)`-tape
`MultiTapeRW`. Tape `0` holds the read-only input, tape `1` accumulates the output word from cell
`0`, and tapes `2, …, k + 1` mirror the `k` work tapes. -/
noncomputable def ofMultiTapeTM (tm : MultiTapeTM k Symbol State) :
    MultiTapeRW (k + 2) Symbol (OfMultiState State) where
  qStart := .run tm.q₀ false
  qHalt := .halt
  delta q syms :=
    match q with
    | .halt => ⟨.halt, syms, fun _ => .stay⟩
    | .run s atLeft =>
      let a := tm.tr s (syms 0) (fun j => syms j.succ.succ)
      let inStep := clampedInputStep (syms 0) a.inputTape atLeft
      { nextState := match a.state with | none => .halt | some s' => .run s' inStep.2
        write := Fin.cons (syms 0) (Fin.cons (a.output.elim (syms 1) some)
          fun j => (a.workTapes j).1.getD (syms j.succ.succ))
        move := Fin.cons inStep.1 (Fin.cons (if a.output.isSome then .right else .stay)
          fun j => HeadMove.ofSignType (a.workTapes j).2) }

/-- Step-exact simulation invariant between `Turing.Cfg` and `(ofMultiTapeTM tm)` configurations. -/
private structure OfMultiRel {input : List Symbol} (c : Cfg k Symbol State input)
    (r : TMConfig (k + 2) Symbol (OfMultiState State)) : Prop where
  state_match : match c.state, r.state with
    | none, .halt => True
    | some q, .run q' atLeft =>
      q = q' ∧ (c.inputPos.val = 0 → atLeft = true) ∧
        (c.inputPos.val = input.length + 1 → atLeft = false)
    | _, _ => False
  tape0 : r.tapes 0 = tapeOfList input
  head0 : r.heads 0 = (c.inputPos.val : ℤ) - 1
  tape1 : r.tapes 1 = tapeOfList c.output
  head1 : r.heads 1 = (c.output.length : ℤ)
  workTapes : ∀ j : Fin k, r.tapes j.succ.succ = c.workTapes j
  workHeads : ∀ j : Fin k, r.heads j.succ.succ = c.workTapePos j

private lemma ofMultiTapeTM_inputSymbol {input : List Symbol} (c : Cfg k Symbol State input) :
    tapeOfList input ((c.inputPos.val : ℤ) - 1) = c.inputSymbol := by
  by_cases h0 : c.inputPos = 0
  · rw [inputSymbol_eq_none_of_boundary (.inl (by simp [h0])), h0]
    exact tapeOfList_negSucc input 0
  · by_cases h1 : c.inputPos.val = input.length + 1
    · rw [inputSymbol_eq_none_of_boundary (.inr h1), h1]
      simp [tapeOfList]
    · have hp : 1 ≤ c.inputPos.val := Nat.pos_of_ne_zero (fun hv => h0 (Fin.ext hv))
      have hlt : c.inputPos.val - 1 < input.length := by have := c.inputPos.isLt; omega
      have hsym := inputSymbolInner (cfg := c) (c.inputPos.val - 1) (by omega) hlt
      rw [hsym, show (c.inputPos.val : ℤ) - 1 = ((c.inputPos.val - 1 : ℕ) : ℤ) by omega,
        tapeOfList_ofNat, List.getElem?_eq_getElem hlt]

private lemma clampedInputStep_spec {input : List Symbol} (p : Fin (input.length + 2))
    (m : SignType) (atLeft : Bool) (hL : p.val = 0 → atLeft = true)
    (hR : p.val = input.length + 1 → atLeft = false) :
    let step := clampedInputStep (tapeOfList input ((p.val : ℤ) - 1)) m atLeft
    ((p.val : ℤ) - 1) + step.1.toInt = ((moveInputPos p m).val : ℤ) - 1 ∧
      ((moveInputPos p m).val = 0 → step.2 = true) ∧
      ((moveInputPos p m).val = input.length + 1 → step.2 = false) := by
  have hmv := val_moveInputPos_eq p m
  cases m with
  | zero =>
    cases tapeOfList input ((p.val : ℤ) - 1) <;>
      exact ⟨by simp [clampedInputStep, HeadMove.toInt],
        fun h => hL (by simpa using h), fun h => hR (by simpa using h)⟩
  | neg | pos =>
    have hpLt := p.isLt
    simp only [SignType.cast] at hmv
    cases hread : tapeOfList input ((p.val : ℤ) - 1) with
    | none =>
      have hbnd : p.val = 0 ∨ p.val = input.length + 1 := by
        have := (tapeOfList_eq_none_iff input ((p.val : ℤ) - 1)).mp hread
        omega
      rcases hbnd with h0 | h1
      · simp [clampedInputStep, hL h0, HeadMove.toInt]; omega
      · simp [clampedInputStep, hR h1, HeadMove.toInt]; omega
    | some _ =>
      have hin : 1 ≤ p.val ∧ p.val ≤ input.length := by
        by_contra h
        have hnone := (tapeOfList_eq_none_iff input ((p.val : ℤ) - 1)).mpr (by omega)
        rw [hnone] at hread
        cases hread
      simp [clampedInputStep, HeadMove.toInt]; omega

private lemma fin_cons_cons_one {α : Type*} {k : ℕ} (a b : α) (f : Fin k → α) :
    Fin.cons (α := fun _ => α) a (Fin.cons (α := fun _ => α) b f) (1 : Fin (k + 2)) = b := by
  rw [show (1 : Fin (k + 2)) = Fin.succ 0 from Fin.ext (by simp)]
  rfl

private lemma ofMultiTapeTM_step [DecidableEq State] (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} {c : Cfg k Symbol State input}
    {r : TMConfig (k + 2) Symbol (OfMultiState State)} (h : OfMultiRel c r) :
    OfMultiRel (tm.step c) ((ofMultiTapeTM tm).step r) := by
  rcases hq : c.state with _ | q
  · have hr : r.state = .halt := by
      have := h.state_match; rw [hq] at this; cases hrs : r.state <;> simp [hrs] at this; rfl
    rw [MultiTapeTM.step_of_halt hq, (ofMultiTapeTM tm).step_halted hr]
    exact h
  · have hsm := h.state_match
    rw [hq] at hsm
    rcases hrs : r.state with ⟨q', atLeft⟩ | _
    · rw [hrs] at hsm
      obtain ⟨rfl, hL, hR⟩ := hsm
      have hinp : r.headSymbols 0 = c.inputSymbol := by
        rw [TMConfig.headSymbols, h.tape0, h.head0, ofMultiTapeTM_inputSymbol]
      have hwork : (fun j : Fin k => r.headSymbols j.succ.succ) = c.workTapeSymbols := by
        funext j; simp [TMConfig.headSymbols, Cfg.workTapeSymbols, h.workTapes j, h.workHeads j]
      have hspec := clampedInputStep_spec c.inputPos
        (tm.tr q c.inputSymbol c.workTapeSymbols).inputTape atLeft hL hR
      rw [ofMultiTapeTM_inputSymbol] at hspec
      rw [MultiTapeTM.step_of_state hq,
        (ofMultiTapeTM tm).step_of_ne_halt (by simp [Halted, ofMultiTapeTM, hrs])]
      simp only [ofMultiTapeTM, hrs, hinp, hwork]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · cases ha : (tm.tr q c.inputSymbol c.workTapeSymbols).state with
        | none => simp only [Action.apply_state, ha]
        | some q₂ =>
          simp only [Action.apply_state, ha, Action.apply_inputPos]
          exact ⟨trivial, hspec.2.1, hspec.2.2⟩
      · simp only [Fin.cons_zero, ← hinp, TMConfig.headSymbols, Function.update_eq_self, h.tape0]
      · simpa only [Fin.cons_zero, h.head0, Action.apply_inputPos] using hspec.1
      · simp only [fin_cons_cons_one, h.tape1, h.head1, Action.apply_output]
        cases ho : (tm.tr q c.inputSymbol c.workTapeSymbols).output with
        | none => simp [TMConfig.headSymbols, h.tape1, h.head1]
        | some s => simpa only [Option.elim_some, Option.toList_some] using
            (tapeOfList_append_single c.output s).symm
      · simp only [fin_cons_cons_one, h.head1, Action.apply_output]
        cases (tm.tr q c.inputSymbol c.workTapeSymbols).output <;> simp [HeadMove.toInt]
      · intro j
        simp only [Fin.cons_succ, h.workTapes j, h.workHeads j, Action.apply_workTapes]
        cases (tm.tr q c.inputSymbol c.workTapeSymbols).workTapes j |>.1 with
        | none => simp [TMConfig.headSymbols, h.workTapes j, h.workHeads j]
        | some w => rfl
      · intro j
        simp [HeadMove.toInt_ofSignType, h.workHeads j, Action.apply_workTapePos]
    · rw [hrs] at hsm; exact False.elim hsm

private lemma ofMultiTapeTM_run [DecidableEq State] (tm : MultiTapeTM k Symbol State)
    (input : List Symbol) (t : ℕ) :
    OfMultiRel (tm.runFrom (tm.initCfg input) t) ((ofMultiTapeTM tm).run input t) := by
  induction t with
  | zero =>
    rw [MultiTapeTM.runFrom, Function.iterate_zero_apply, run, runFrom_zero]
    refine ⟨⟨rfl, fun h => by simp at h, fun _ => rfl⟩,
      by simp [initCfg], by simp [initCfg],
      by simp [initCfg], rfl, fun j => by simp [initCfg], fun _ => rfl⟩
  | succ t ih =>
    rw [MultiTapeTM.runFrom_succ, run, runFrom_succ]
    exact ofMultiTapeTM_step tm ih

/-- `ofMultiTapeTM tm` halts within `t` steps iff `tm` has halted after `t` steps (zero step
overhead). -/
theorem haltsIn_ofMultiTapeTM_iff [DecidableEq State] (tm : MultiTapeTM k Symbol State)
    (input : List Symbol) (t : ℕ) :
    (ofMultiTapeTM tm).HaltsIn input t ↔ (tm.runFrom (tm.initCfg input) t).Halted := by
  have h := (ofMultiTapeTM_run tm input t).state_match
  rw [HaltsIn, Halted, Cfg.Halted, show (ofMultiTapeTM tm).qHalt = .halt from rfl]
  rcases hc : (tm.runFrom (tm.initCfg input) t).state with _ | q <;>
    rcases hr : ((ofMultiTapeTM tm).run input t).state with ⟨q', b⟩ | _ <;>
    rw [hc, hr] at h <;> simp at h ⊢

/-- At every step `t`, tape `1` of `ofMultiTapeTM tm` holds the exact output emitted by `tm` so
far. -/
theorem outputAt_ofMultiTapeTM [DecidableEq State] (tm : MultiTapeTM k Symbol State)
    (input : List Symbol) (t : ℕ) :
    (ofMultiTapeTM tm).outputAt input t 1 = (tm.runFrom (tm.initCfg input) t).output := by
  rw [outputAt_eq_iff_readsWordAt (outTape := 1), (ofMultiTapeTM_run tm input t).tape1]
  exact ReadsWordAt.tapeOfList _

/-- Exact time-step equivalence for computation by `ofMultiTapeTM`. -/
theorem computesInTime_ofMultiTapeTM_iff [DecidableEq State] (tm : MultiTapeTM k Symbol State)
    (input output : List Symbol) (t : ℕ) :
    (ofMultiTapeTM tm).ComputesInTime input output t 1 ↔
      (tm.runFrom (tm.initCfg input) t).Halted ∧
        (tm.runFrom (tm.initCfg input) t).output = output := by
  simp only [ComputesInTime, haltsIn_ofMultiTapeTM_iff, outputAt_ofMultiTapeTM]

/-- `ofMultiTapeTM tm` computes `output` from `input` on tape `1` iff `tm.Computes input
output`. -/
theorem computes_ofMultiTapeTM_iff [DecidableEq State] (tm : MultiTapeTM k Symbol State)
    (input output : List Symbol) :
    (ofMultiTapeTM tm).Computes input output 1 ↔ tm.Computes input output := by
  simp only [Computes, MultiTapeTM.Computes, computesInTime_ofMultiTapeTM_iff]

/-- **Exact equivalence of polynomial-time computability.** A function is computable in polynomial
time on canonical `Turing.MultiTapeTM` if and only if it is computable in polynomial time by a
finite-state read-write multi-tape machine `MultiTapeRW` over `Bool`. -/
theorem computableInPolyTime_iff {α β : Type*} {f : α → β} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} :
    MultiTapeTM.ComputableInPolyTime f encIn encOut ↔
      ∃ (k : ℕ) (_ : NeZero k) (State : Type) (_ : Finite State) (_ : DecidableEq State)
        (M : MultiTapeRW k Bool State) (outTape : Fin k) (t : ℕ → ℕ),
        Cslib.PolynomiallyBounded t ∧
          M.ComputesFunInTime encIn encOut f (fun a => t (encIn a).length) outTape := by
  constructor
  · intro h
    obtain ⟨t, s, ht, -, k, State, hfin, tm, htm⟩ := h.exists_bounds
    classical
    refine ⟨k + 2, inferInstance, OfMultiState State, inferInstance, inferInstance,
      ofMultiTapeTM tm, 1, t, ht, fun a => ?_⟩
    rw [computesInTime_ofMultiTapeTM_iff]
    exact MultiTapeTM.ComputesInTimeAndSpace.runFrom_of_le (htm a) le_rfl
  · rintro ⟨k, hk, State, hfin, hdec, M, outTape, t, ht, hcomp⟩
    exact M.polyTime_toMultiTapeTM ht hcomp

end OfMultiTapeTM

end MultiTapeRW

end Turing
