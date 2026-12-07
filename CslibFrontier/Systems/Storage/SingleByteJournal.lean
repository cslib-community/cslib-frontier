/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Semantics.LTS.Basic

/-!
# Recovery of a single-byte transaction journal

This original model has one writer, a pre-existing empty journal, and an immutable base image.
Each transaction has a single `UInt8` payload, framed as `[165, payload, 90]`: the last byte is
its commit marker. `parse` stops at the first incomplete or malformed frame. `recover` applies
only parsed payloads, in order, to the immutable base.

The protocol separates submission, append results, successful and failed flushes, replies, and
crashes. An incomplete or failed append stops the writer, including a failure that accepted all
bytes. A failed flush also stops it. A crash retains any prefix of accepted bytes that covers the
last successful flush. This ordered-prefix persistence contract is an explicit model assumption;
it is not a generic filesystem or Linux `fsync` guarantee. Unflushed and unanswered transactions
can survive. Reply positions count journal transactions, not application request identifiers.

Recovery does not modify persistent storage. Rerunning it reads the same immutable base and bytes;
appending after a torn tail, checkpoints, concurrent writers, and the SQLite file format are outside
this model. The application and operating-system refinements are tracked in #11890.

## Main definitions

* `frame`, `encode`, `parse`, `recover`: concrete three-byte framing and executable recovery.
* `State`, `Event`, `Step`, `lts`: the single-writer protocol and its persistence contract.

## Main results

* `parse_take_encode`: a byte cut recovers exactly the completely framed transaction prefix.
* `recover_after_crash`: recovery folds a submitted prefix containing every acknowledged position.
-/

public section

namespace Cslib.Systems.Storage.SingleByteJournal

/-- Three-byte transaction frame: data tag `165`, one payload byte, then commit marker `90`. -/
@[expose] def frame (payload : UInt8) : List UInt8 := [165, payload, 90]

/-- Concatenate the three-byte frames, preserving transaction order. -/
@[expose] def encode (submitted : List UInt8) : List UInt8 := submitted.flatMap frame

/-- Read complete three-byte frames, stopping at the first incomplete or malformed frame. -/
@[expose] def parse : List UInt8 → List UInt8
  | tag :: payload :: marker :: rest =>
    if tag = 165 ∧ marker = 90 then payload :: parse rest else []
  | _ => []

/-- Replay committed one-byte transactions from an immutable base, without modifying the log. -/
@[expose] def recover {Image : Type*} (apply : Image → UInt8 → Image) (base : Image)
    (bytes : List UInt8) : Image := (parse bytes).foldl apply base

@[simp] theorem length_encode (submitted : List UInt8) :
    (encode submitted).length = 3 * submitted.length := by
  induction submitted with
  | nil => rfl
  | cons payload submitted ih => simp [encode, frame, Nat.mul_add, ← ih, encode]

/-- Every byte cut retains precisely the complete frames before it, including cuts inside a frame.
No parser-correctness assumption is supplied by the caller. -/
theorem parse_take_encode (submitted : List UInt8) (count : ℕ) :
    parse ((encode submitted).take count) = submitted.take (count / 3) := by
  induction submitted generalizing count with
  | nil => simp [encode, parse]
  | cons payload submitted ih =>
    cases count with
    | zero => simp [parse]
    | succ count =>
      cases count with
      | zero => simp [encode, frame, parse]
      | succ count =>
        cases count with
        | zero => simp [encode, frame, parse]
        | succ count =>
          simpa [encode, frame, parse, Nat.add_assoc, Nat.add_div_right] using
            congrArg (List.cons payload) (ih count)

/-- Writer phases. Failure and crash phases admit no further submissions or appends. -/
inductive Phase where
  /-- No transaction is in flight. -/
  | idle
  /-- A submitted frame awaits its append result. -/
  | writing
  /-- All frame bytes were accepted; the flush result is pending. -/
  | syncing
  /-- The flush succeeded; the success reply is pending. -/
  | replying
  /-- A write or flush failed; the run has stopped. -/
  | stopped
  /-- A crash selected the retained bytes; only read-only recovery is intended. -/
  | crashed
  deriving DecidableEq, Repr

/-- Protocol state. `submitted` and `answered` are history observations, retained as ghost state
across a crash; `bytes` becomes the persistent byte prefix at the crash transition. -/
structure State where
  /-- Transaction payloads in submission order, including the transaction currently being logged. -/
  submitted : List UInt8 := []
  /-- Bytes accepted by the file, or the retained bytes after a crash. -/
  bytes : List UInt8 := []
  /-- Number of initial bytes covered by the last successful flush. -/
  flushed : ℕ := 0
  /-- Zero-based journal positions for which durable success was returned. -/
  answered : List ℕ := []
  /-- Current protocol phase. -/
  phase : Phase := .idle
  deriving DecidableEq, Repr

/-- Observations of the protocol. Append acceptance, flush success, and success replies differ. -/
inductive Event where
  /-- Submit one byte as a transaction payload. -/
  | submit (payload : UInt8)
  /-- The append accepted `count` bytes and reported `success`. -/
  | append (count : ℕ) (success : Bool)
  /-- The flush returned success or failure. -/
  | flush (success : Bool)
  /-- Return durable success for this zero-based journal position. -/
  | reply (position : ℕ)
  /-- Crash after retaining `count` accepted bytes. -/
  | crash (count : ℕ)
  deriving DecidableEq, Repr

/-- Protocol transitions. The crash rule is the ordered-prefix persistence assumption. An append
accepts actual bytes from the pending encoded suffix; partial acceptance or failure stops the run.
A successful full append only permits a flush, and only a successful flush permits a reply. -/
inductive Step : State → Event → State → Prop where
  /-- Submission begins logging a new transaction. -/
  | submit (s : State) (payload : UInt8) (ready : s.phase = .idle) :
      Step s (.submit payload)
        { s with submitted := s.submitted ++ [payload], phase := .writing }
  /-- Append the accepted prefix of the pending byte suffix. -/
  | append (s : State) (count : ℕ) (success : Bool) (writing : s.phase = .writing)
      (bound : count ≤ ((encode s.submitted).drop s.bytes.length).length) :
      Step s (.append count success)
        { s with
          bytes := s.bytes ++ ((encode s.submitted).drop s.bytes.length).take count
          phase := if success ∧ count = ((encode s.submitted).drop s.bytes.length).length
            then .syncing else .stopped }
  /-- Successful flush protects all bytes already accepted. -/
  | flushSuccess (s : State) (syncing : s.phase = .syncing) :
      Step s (.flush true) { s with flushed := s.bytes.length, phase := .replying }
  /-- Failed flush makes no new persistence promise and stops the writer. -/
  | flushFailure (s : State) (syncing : s.phase = .syncing) :
      Step s (.flush false) { s with phase := .stopped }
  /-- A reply names the last submitted position, after its flush has succeeded. -/
  | reply (s : State) (position : ℕ) (replying : s.phase = .replying)
      (last : s.submitted.length = position + 1) :
      Step s (.reply position) { s with answered := s.answered ++ [position], phase := .idle }
  /-- A crash may retain any accepted prefix covering the successful-flush frontier. This also
  admits persistence of unflushed data and of data from failed writes or flushes. -/
  | crash (s : State) (count : ℕ) (accepted : count ≤ s.bytes.length)
      (durable : s.flushed ≤ count) :
      Step s (.crash count) { s with bytes := s.bytes.take count, phase := .crashed }

/-- The journal protocol as CSLib's labelled transition system. -/
@[expose] def lts : LTS State Event := ⟨Step⟩

private structure Invariant (s : State) : Prop where
  bytes_prefix : s.bytes.IsPrefix (encode s.submitted)
  flushed_le : s.flushed ≤ s.bytes.length
  answered_le : ∀ position ∈ s.answered, 3 * (position + 1) ≤ s.flushed
  complete : s.phase = .syncing ∨ s.phase = .replying → s.bytes = encode s.submitted
  durable : s.phase = .replying → s.flushed = s.bytes.length

private theorem initial_invariant : Invariant ({} : State) := by
  constructor <;> simp [encode]

private theorem invariant_step : lts.TrInv Invariant := by
  intro s event next step inv
  cases step with
  | submit payload ready =>
    refine ⟨?_, inv.flushed_le, inv.answered_le, ?_, ?_⟩
    · exact inv.bytes_prefix.trans (by simp [encode, List.prefix_append])
    · simp
    · simp
  | append count success writing bound =>
    have hprefix : (s.bytes ++ ((encode s.submitted).drop s.bytes.length).take count).IsPrefix
        (encode s.submitted) := by
      calc
        s.bytes ++ ((encode s.submitted).drop s.bytes.length).take count =
            (encode s.submitted).take s.bytes.length ++
              ((encode s.submitted).drop s.bytes.length).take count := by
          exact congrArg (· ++ ((encode s.submitted).drop s.bytes.length).take count)
            (List.prefix_iff_eq_take.mp inv.bytes_prefix)
        _ = (encode s.submitted).take (s.bytes.length + count) := List.take_add.symm
        _ <+: encode s.submitted := List.take_prefix _ _
    refine ⟨hprefix, ?_, inv.answered_le, ?_, ?_⟩
    · simp only [List.length_append]
      exact inv.flushed_le.trans (Nat.le_add_right _ _)
    · simp only
      split_ifs with h
      · intro _
        rw [h.2, List.take_length]
        exact List.prefix_iff_eq_append.mp inv.bytes_prefix
      · simp
    · simp only
      split_ifs <;> simp
  | flushSuccess syncing =>
    refine ⟨inv.bytes_prefix, le_rfl, ?_, ?_, fun _ => rfl⟩
    · exact fun p hp => (inv.answered_le p hp).trans inv.flushed_le
    · exact fun _ => inv.complete (Or.inl syncing)
  | flushFailure syncing =>
    exact ⟨inv.bytes_prefix, inv.flushed_le, inv.answered_le, by simp, by simp⟩
  | reply position replying last =>
    refine ⟨inv.bytes_prefix, inv.flushed_le, ?_, by simp, by simp⟩
    intro p hp
    simp only [List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact inv.answered_le p hp
    · rw [inv.durable replying, inv.complete (Or.inr replying), length_encode, last]
  | crash count accepted durable =>
    exact ⟨(List.take_prefix _ _).trans inv.bytes_prefix,
      by simpa [List.length_take, Nat.min_eq_left accepted] using durable,
      inv.answered_le, by simp, by simp⟩

/-- Under the explicit ordered-prefix crash rule, replay from any immutable base applies exactly
`count / 3` submitted transactions and includes every durably acknowledged journal position.
A complete marker may survive before a reply, so the recovered prefix can be longer than the
acknowledged prefix. This is an original result for this single-byte journal model. -/
theorem recover_after_crash {Image : Type*} (apply : Image → UInt8 → Image) (base : Image)
    {events : List Event} {s : State} (run : lts.MTr {} events s)
    {count : ℕ} (accepted : count ≤ s.bytes.length) (durable : s.flushed ≤ count) :
    count / 3 ≤ s.submitted.length ∧
      recover apply base (s.bytes.take count) =
        (s.submitted.take (count / 3)).foldl apply base ∧
      ∀ position ∈ s.answered, position < count / 3 := by
  have inv := LTS.mtrInv_of_trInv invariant_step _ _ _ run initial_invariant
  have hlength := inv.bytes_prefix.length_le
  rw [length_encode] at hlength
  have bytes : s.bytes.take count = (encode s.submitted).take count := by
    rw [List.prefix_iff_eq_take.mp inv.bytes_prefix, List.take_take, Nat.min_eq_left accepted]
  refine ⟨by lia, ?_, ?_⟩
  · simp [recover, bytes, parse_take_encode]
  · intro position hp
    have := (inv.answered_le position hp).trans durable
    lia

end Cslib.Systems.Storage.SingleByteJournal
