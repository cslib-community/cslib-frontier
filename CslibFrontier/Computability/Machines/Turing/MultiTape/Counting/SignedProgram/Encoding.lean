/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.SignedProgram
public import CslibFrontier.Foundations.Data.List.UnaryCode
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# The encoded universal signed workload

In [OpenAI2026MatrixExponentNineFourths, §4.3] the signed path coefficient comes from the universal
program of [OpenAI2026HamiltonianPermanent, §12.1]. This module uses the binary grammar of
OpenAI's released `SignedWitness.lean` at revision
`3344da59991ed94f9ba711217b29c1d760badfa6`. The first unary field frames the program body.
The complete input, including that prefix and all subsequent data, is visible to the program.

`decode_encode_append` recovers every program, with any suffix. `decode_size_le` bounds the
tape and row counts of every successfully decoded input. `signedWitness_eq_sum_verifier`
identifies the clocked signed count with the sum of a deterministic two-output Boolean
function. `abs_signedWitness_le` bounds each coefficient by the number of guesses.
The polynomial-size circuit for variable program encodings remains open in #8448 and #9127.
-/

namespace Turing.MultiTapeCTM.SignedProgram

private abbrev Parser := StateT (List Bool) Option

private def natField : Parser ℕ := List.readUnaryCode

private def fields {α : Type} (field : Parser α) : (k : ℕ) → Parser (Fin k → α)
  | 0 => pure Fin.elim0
  | k + 1 => do
    let a ← field
    let rest ← fields field k
    pure (Fin.cons a rest)

private def three {α : Type} (a b c : α) : Parser α := do
  match ← natField with
  | 0 => pure a
  | 1 => pure b
  | 2 => pure c
  | _ => fun _ => none

private def symbol := three none (some false) (some true)
private def direction := three SignType.neg .zero .pos
private def output := three none (some true) (some false)

private def move (k : ℕ) : Parser (Move k) := do
  return ⟨← natField, ← direction, ← fields (Prod.mk <$> symbol <*> direction) k⟩

private def instruction (k : ℕ) : Parser (Instruction k) := do
  match ← natField with
  | 0 => return .halt (← output)
  | 1 => return .step (← move k)
  | 2 => return .branch (← move k) (← move k)
  | _ => fun _ => none

private def rule (k : ℕ) : Parser (Rule k) := do
  return ⟨⟨← natField, ← symbol, ← fields symbol k⟩, ← instruction k⟩

private def decodeBody (body : List Bool) : Option Program := do
  let (k, bits) ← body.readUnaryCode
  let (n, bits) ← bits.readUnaryCode
  let (rows, rest) ← (fields (rule k) n).run bits
  guard rest.isEmpty
  let rules := List.ofFn rows
  if h : (rules.map Rule.key).Nodup then some ⟨k, rules, h⟩ else none

/-- Read a unary body length and exactly that many bits. Unknown field codes, truncated
fields, extra body bits and repeated keys are rejected. Data after the body is unrestricted. -/
public def decode (bits : List Bool) : Option Program := do
  let (n, rest) ← bits.readUnaryCode
  guard (n ≤ rest.length)
  decodeBody (rest.take n)

private def symbolBits : Option Bool → List Bool
  | none => List.unaryCode 0
  | some false => List.unaryCode 1
  | some true => List.unaryCode 2

private def directionBits : SignType → List Bool
  | .neg => List.unaryCode 0
  | .zero => List.unaryCode 1
  | .pos => List.unaryCode 2

private def outputBits : Option Bool → List Bool
  | none => List.unaryCode 0
  | some true => List.unaryCode 1
  | some false => List.unaryCode 2

private def workBits (m : Option Bool × SignType) := symbolBits m.1 ++ directionBits m.2

private def moveBits {k : ℕ} (m : Move k) :=
  List.unaryCode m.state ++ directionBits m.inputMove ++ (List.ofFn m.work).flatMap workBits

private def instructionBits {k : ℕ} : Instruction k → List Bool
  | .halt s => List.unaryCode 0 ++ outputBits s
  | .step m => List.unaryCode 1 ++ moveBits m
  | .branch a b => List.unaryCode 2 ++ moveBits a ++ moveBits b

private def ruleBits {k : ℕ} (r : Rule k) :=
  List.unaryCode r.key.state ++ symbolBits r.key.inputSymbol ++
    (List.ofFn r.key.workSymbols).flatMap symbolBits ++ instructionBits r.instruction

private def bodyBits (p : Program) :=
  List.unaryCode p.tapes ++ List.unaryCode p.rules.length ++ p.rules.flatMap ruleBits

/-- Encode a signed program as a self-delimiting prefix. The unary-framed body contains the
work-tape count, row count and rows in table order. All scalar fields are unary. -/
public def Program.encode (p : Program) := List.unaryCode (bodyBits p).length ++ bodyBits p

private abbrev Reads {α : Type} (p : Parser α) (bits : List Bool) (a : α) : Prop :=
  ∀ rest, p.run (bits ++ rest) = some (a, rest)

private theorem reads_natField (n : ℕ) : Reads natField (List.unaryCode n) n :=
  List.readUnaryCode_unaryCode_append n

private theorem reads_symbol (s : Option Bool) : Reads symbol (symbolBits s) s := by
  rcases s with _ | (_ | _) <;> exact fun _ => rfl

private theorem reads_direction (d : SignType) : Reads direction (directionBits d) d := by
  cases d <;> exact fun _ => rfl

private theorem reads_output (s : Option Bool) : Reads output (outputBits s) s := by
  rcases s with _ | (_ | _) <;> exact fun _ => rfl

private theorem reads_fields {α : Type} {p : Parser α} {code : α → List Bool}
    (h : ∀ a, Reads p (code a) a) {k : ℕ} (f : Fin k → α) :
    Reads (fields p k) ((List.ofFn f).flatMap code) f := by
  induction k with
  | zero =>
    intro rest
    simp [fields, Subsingleton.elim Fin.elim0 f]
  | succ k ih =>
    intro rest
    simp [fields, List.ofFn_succ, List.append_assoc, StateT.run_bind, h, ih, ← Fin.tail_def]

private theorem reads_work (m : Option Bool × SignType) :
    Reads (Prod.mk <$> symbol <*> direction) (workBits m) m := by
  intro rest
  simp [workBits, List.append_assoc, StateT.run_seq, StateT.run_map, reads_symbol, reads_direction]

private theorem reads_move {k : ℕ} (m : Move k) : Reads (move k) (moveBits m) m := by
  intro rest
  simp [move, moveBits, List.append_assoc, StateT.run_bind, reads_natField, reads_direction,
    reads_fields reads_work]

private theorem reads_instruction {k : ℕ} (ins : Instruction k) :
    Reads (instruction k) (instructionBits ins) ins := by
  intro rest
  cases ins <;> simp [instruction, instructionBits, List.append_assoc, StateT.run_bind,
    reads_natField, reads_output, reads_move]

private theorem reads_rule {k : ℕ} (r : Rule k) : Reads (rule k) (ruleBits r) r := by
  intro rest
  simp [rule, ruleBits, List.append_assoc, StateT.run_bind, reads_natField, reads_symbol,
    reads_fields reads_symbol, reads_instruction]

/-- Every signed transition table decodes from its encoding followed by arbitrary data. -/
public theorem decode_encode_append (p : Program) (data : List Bool) :
    decode (p.encode ++ data) = some p := by
  have hr := reads_fields (@reads_rule p.tapes) p.rules.get []
  simp only [List.ofFn_get, List.append_nil] at hr
  have frame (body : List Bool) :
      decode (List.unaryCode body.length ++ (body ++ data)) = decodeBody body := by
    simp [decode]
  rw [Program.encode, List.append_assoc, frame]
  simp [decodeBody, bodyBits, List.append_assoc, hr, -List.map_ofFn, p.uniqueKeys]

/-- The unary counts and the enclosing frame bound the number of work tapes and rows jointly,
even when the program varies with its input. -/
public theorem decode_size_le {bits : List Bool} {p : Program} (hp : decode bits = some p) :
    2 * (p.tapes + p.rules.length + 2) + 1 ≤ bits.length := by
  obtain ⟨⟨n, rest⟩, hf, hp⟩ := Option.bind_eq_some_iff.mp hp
  by_cases hn : n ≤ rest.length
  · have body : decodeBody (rest.take n) = some p := by simpa [hn] using hp
    obtain ⟨⟨k, data⟩, hk, body⟩ := Option.bind_eq_some_iff.mp body
    obtain ⟨⟨m, rowBits⟩, hm, body⟩ := Option.bind_eq_some_iff.mp body
    obtain ⟨⟨rows, tail⟩, _, body⟩ := Option.bind_eq_some_iff.mp body
    obtain ⟨_, _, parsed⟩ := Option.bind_eq_some_iff.mp body
    dsimp only at parsed
    split at parsed
    · cases parsed
      have len {s r : List Bool} {i : ℕ} (h : s.readUnaryCode = some (i, r)) :
          s.length = i + 1 + r.length := by simp [List.readUnaryCode_eq_some_iff.mp h]
      have hf' := len hf
      have hk' := len hk
      have hm' := len hm
      simp only [List.length_take, Nat.min_eq_left hn] at hk'
      simp only [List.length_ofFn]
      lia
    · contradiction
  · simp [hn] at hp

/-- The signed universal workload at public width `ℓ`. A valid prefix is run on the
whole input for `ℓ^100` ticks. Malformed inputs have weight zero. -/
@[expose] public def signedWitness {ℓ : ℕ} (x : Fin ℓ → Bool) : ℤ :=
  let bits := List.ofFn x
  match decode bits with
  | none => 0
  | some p => p.pathCount bits (ℓ ^ 100)

/-- The positive or negative output of the deterministic verifier on one guess per tick.
Both outputs are clear on malformed inputs. -/
@[expose] public def signedVerifier {ℓ : ℕ} (x : Fin ℓ → Bool) (y : Fin (ℓ ^ 100) → Bool)
    (positive : Bool) : Bool :=
  let bits := List.ofFn x
  match decode bits with
  | none => false
  | some p => p.verifies bits y positive

/-- Each accepted occurrence path of the encoded program contributes exactly once to its
signed value. The verifier rejects a nonzero padding or a computation past the clock. -/
public theorem signedWitness_eq_sum_verifier {ℓ : ℕ} (x : Fin ℓ → Bool) :
    signedWitness x = ∑ y : Fin (ℓ ^ 100) → Bool,
      ((if signedVerifier x y true then (1 : ℤ) else 0) -
       (if signedVerifier x y false then 1 else 0)) := by
  cases h : decode (List.ofFn x) with
  | none => simp [signedWitness, signedVerifier, h]
  | some p => simpa only [signedWitness, signedVerifier, h] using p.pathCount_eq_sum _ _

/-- The absolute value of a coefficient is at most the number of fixed-length guesses. -/
public theorem abs_signedWitness_le {ℓ : ℕ} (x : Fin ℓ → Bool) :
    |signedWitness x| ≤ (2 : ℤ) ^ (ℓ ^ 100) := by
  rw [signedWitness_eq_sum_verifier]
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _y : Fin (ℓ ^ 100) → Bool, (1 : ℤ) := by
      apply Finset.sum_le_sum
      intro y _
      cases signedVerifier x y true <;> cases signedVerifier x y false <;> decide
    _ = _ := by simp

end Turing.MultiTapeCTM.SignedProgram
