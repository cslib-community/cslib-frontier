/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Binary
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.WordsCfg
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Signed binary-branching multitape programs

A program in [OpenAI2026HamiltonianPermanent, §12.1] sees its whole input on a two-sided
read-only tape. A rule halts with one of three signs, makes a forced move, or supplies two
independently counted moves. We interpret it on the native `MultiTapeCTM`. Work tape zero
holds the input and is never written. The other work tapes start blank.

`Program.pathCount_eq_sum` computes the signed terminal count within an arbitrary clock by
summing two Boolean outputs over binary certificates. A forced tick and padding after a halt
require a zero bit. Two occurrences of the same move at a branch still admit both bits.
At OpenAI revision `3344da59991ed94f9ba711217b29c1d760badfa6`, this is the tick-indexed
convention of `tableauStep` and `sum_tableauOutput` in [the tableau execution][tableau].
The release's `MachinePadding.lean`, `paddedOutput` (lines 22–34), reads a bit
only at a branch and pads the suffix with zeros. On a step, a branch choosing its second move,
and a halt, the release's branch string is `100` and the tick string here is `010`. Each gives
one contribution from that path. The program syntax follows the release's `SignedMachine.Program`.

[tableau]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/SpectralBooks/SignedMachine/SignedTableauExecution.lean#L69-L89
-/

namespace Turing.MultiTapeCTM.SignedProgram

variable {k : ℕ}

/-- One transition writes every work symbol before moving its head. A blank is `none` and a
direction is negative (left), zero (stay), or positive (right). -/
public structure Move (k : ℕ) where
  /-- Destination control state. -/
  state : ℕ
  /-- Movement of the read-only input tape. -/
  inputMove : SignType
  /-- New symbol and head movement of each work tape. -/
  work : Fin k → Option Bool × SignType

/-- A halt emits `some true` for a positive path, `some false` for a negative path, or
`none` for weight zero. The two moves of a branch need not be different. -/
public inductive Instruction (k : ℕ) where
  /-- Emit the indicated sign and halt. -/
  | halt (sign : Option Bool)
  /-- Take the only move. -/
  | step (move : Move k)
  /-- Guess one bit to select its move. -/
  | branch (zero one : Move k)

@[expose] public section

/-- A transition table key tests the current state, input symbol and all work symbols. -/
structure Key (k : ℕ) where
  /-- Current state. -/
  state : ℕ
  /-- Input symbol under its head. -/
  inputSymbol : Option Bool
  /-- Work symbols under their heads, in tape order. -/
  workSymbols : Fin k → Option Bool
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq

end

/-- A row executes its instruction on its unique key. -/
public structure Rule (k : ℕ) where
  /-- The local view matched by the row. -/
  key : Key k
  /-- The instruction at this view. -/
  instruction : Instruction k

/-- A finite signed program starts in state zero and has at most one rule per local view. -/
public structure Program where
  /-- Number of work tapes other than the read-only input. -/
  tapes : ℕ
  /-- Transition rows in program order. -/
  rules : List (Rule tapes)
  /-- Each local view determines one instruction. -/
  uniqueKeys : (rules.map Rule.key).Nodup

/-- The native tape action leaves the input word intact and writes every work symbol. -/
@[expose] public def Move.action (m : Move k) : Action (k + 1) Bool ℕ where
  inputTape := 0
  workTapes := Fin.cons (none, m.inputMove) fun i => (some (m.work i).1, (m.work i).2)
  output := none
  state := some m.state

/-- The native actions of an instruction in occurrence order, including repeated moves. -/
@[expose] public def Instruction.actions : Instruction k → List (Action (k + 1) Bool ℕ)
  | .halt sign => [{ inputTape := 0, workTapes := fun _ => (none, 0), output := sign,
                      state := none }]
  | .step m => [m.action]
  | .branch a b => [a.action, b.action]

/-- The native list-choice machine executing a signed program. A missing row has no
successors. Its first work tape supplies the program's unbounded read-only input head. -/
@[expose] public def Program.machine (p : Program) : MultiTapeCTM (p.tapes + 1) Bool ℕ where
  initial := 0
  tr q _ w _ :=
    let key : Key p.tapes := ⟨q, w 0, Fin.tail w⟩
    let row := p.rules.find? (fun r => r.key == key)
    ((row.map (fun r => r.instruction.actions)).getD []).map
      MultiTapeMachine.Action.emptyOracleEquiv.symm

/-- The initial configuration places the complete given word at cells `0,1,…` of work
tape zero, with blanks on both sides. Each other tape is blank. -/
@[expose] public def Program.start (p : Program) (x : List Bool) : Cfg (p.tapes + 1) Bool ℕ x :=
  { Cfg.init 0 x with workTapes := Fin.cons (tapeOfList x) (fun _ _ => none) }

/-- The two terminal counts stop at the first halt within the clock. A halt without an
output, a stuck computation and a timeout all have weight zero. -/
@[expose] public def Program.pathCount (p : Program) (x : List Bool) (fuel : ℕ) : ℤ :=
  (p.machine.branchCount (· == [true]) fuel (p.start x) : ℤ) -
    p.machine.branchCount (· == [false]) fuel (p.start x)

private theorem Program.actions_length_le_two (p : Program) {x : List Bool}
    (cfg : Cfg (p.tapes + 1) Bool ℕ x) : (p.machine.actions cfg).length ≤ 2 := by
  cases hs : cfg.state with
  | none => simp [MultiTapeCTM.actions, hs]
  | some q =>
    simp only [MultiTapeCTM.actions, hs, machine, List.length_map]
    generalize p.rules.find? _ = row
    cases row with
    | none => exact Nat.zero_le _
    | some r =>
      change r.instruction.actions.length ≤ 2
      cases r.instruction <;> simp [Instruction.actions]

/-- Read one occurrence bit per tick and ask for the stated terminal sign. The native
certificate decoder rejects a bad choice, a nonzero padding bit, or an unfinished run. -/
@[expose] public def Program.verifies (p : Program) (x : List Bool) {fuel : ℕ}
    (guesses : Fin fuel → Bool) (sign : Bool) : Bool :=
  p.machine.certificateAccepts (· == [sign]) (p.start x)
    (binaryIndices fuel 1 (List.ofFn guesses))

/-- The signed branch sum equals the signed count of the two-output verifier. This includes
repeated moves, since the fixed-width certificate addresses an occurrence in a list. -/
public theorem Program.pathCount_eq_sum (p : Program) (x : List Bool) (fuel : ℕ) :
    p.pathCount x fuel = ∑ y : Fin fuel → Bool,
      ((if p.verifies x y true then (1 : ℤ) else 0) -
       (if p.verifies x y false then 1 else 0)) := by
  have count (b : Bool) (n : ℕ) (hn : n = fuel * 1) :
      (Finset.univ.filter fun y : Fin n → Bool => p.machine.certificateAccepts (· == [b])
        (p.start x) (binaryIndices fuel 1 (List.ofFn y)) = true).card =
      p.machine.branchCount (· == [b]) fuel (p.start x) := by
    subst n
    exact p.machine.card_binaryCertificateAccepts _ p.actions_length_le_two _ _
  rw [pathCount, ← count true fuel (Nat.mul_one fuel).symm,
    ← count false fuel (Nat.mul_one fuel).symm, Finset.sum_sub_distrib,
    Finset.natCast_card_filter, Finset.natCast_card_filter]
  rfl

end Turing.MultiTapeCTM.SignedProgram
