/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Systems.Storage.SingleByteJournal

/-! Importing-client witnesses for framing, durable replies, stopped writers and crash cuts. -/

-- This test module intentionally exports no API.
set_option linter.privateModule false

open Cslib
open Cslib.Systems.Storage.SingleByteJournal

private def pending : State := { submitted := [7], phase := .writing }
private def appended : State := { submitted := [7], bytes := frame 7, phase := .syncing }
private def flushed : State :=
  { submitted := [7], bytes := frame 7, flushed := 3, phase := .replying }
private def answered : State :=
  { submitted := [7], bytes := frame 7, flushed := 3, answered := [0] }

private theorem append_run : lts.MTr {} [.submit 7, .append 3 true] appended :=
  .stepL (.submit {} 7 rfl) (.stepL (.append pending 3 true rfl (by decide)) .refl)

private theorem flush_run : lts.MTr {} [.submit 7, .append 3 true, .flush true] flushed :=
  append_run.stepR lts (.flushSuccess appended rfl)

private theorem reply_run :
    lts.MTr {} [.submit 7, .append 3 true, .flush true, .reply 0] answered :=
  flush_run.stepR lts (.reply flushed 0 rfl rfl)

-- All byte values can be payloads, including both framing tags and repeated values.
example : parse (encode [0, 165, 90, 255, 7, 7]) = [0, 165, 90, 255, 7, 7] := by decide

-- A malformed marker ends parsing; a later valid frame is not searched for or replayed.
example : parse ([165, 8, 0] ++ frame 9) = [] := by decide
example : parse ([0, 8, 90] ++ frame 9) = [] := by decide

-- Neither a data tag alone nor a data record without its commit marker takes effect.
example : parse ((encode [7, 8]).take 4) = [7] := by decide
example : parse ((encode [7, 8]).take 5) = [7] := by decide

-- The base is immutable and transactions are replayed in order, including repetitions.
example : recover (fun db byte => db ++ [byte]) [99] (encode [7, 7, 8]) = [99, 7, 7, 8] := by
  decide

-- Recovery after any allowed crash of this answered state retains its transaction.
example (count : ℕ) (accepted : count ≤ answered.bytes.length)
    (durable : answered.flushed ≤ count) :
    recover (fun db byte => db ++ [byte]) [99] (answered.bytes.take count) = [99, 7] := by
  have h := recover_after_crash (fun db byte => db ++ [byte]) [99] reply_run accepted durable
  have hc : count = 3 := by
    change count ≤ 3 at accepted
    change 3 ≤ count at durable
    lia
  simpa [hc, answered] using h.2.1

-- A crash before the success reply may retain the already-flushed transaction.
example : lts.Tr flushed (.crash 3)
    { flushed with bytes := frame 7, phase := .crashed } :=
  .crash flushed 3 (by decide) (by decide)
example : flushed.answered = [] ∧ parse flushed.bytes = [7] := by decide

-- Successful flush excludes a cut that would lose its marker.
example (finish : State) : ¬ lts.Tr flushed (.crash 2) finish := by
  intro step
  cases step
  simp_all [flushed]

-- A reply is not possible until the flush has succeeded.
example (finish : State) : ¬ lts.Tr appended (.reply 0) finish := by
  intro step
  cases step
  simp_all [appended]

-- After one answered transaction, a partial append of the next data record stops the run.
private def secondPending : State := { answered with submitted := [7, 8], phase := .writing }
private def torn : State :=
  { secondPending with bytes := frame 7 ++ [165], phase := .stopped }

private theorem torn_run :
    lts.MTr {} [.submit 7, .append 3 true, .flush true, .reply 0, .submit 8, .append 1 true]
      torn :=
  (reply_run.stepR lts (.submit answered 8 rfl)).stepR lts
    (.append secondPending 1 true rfl (by decide))

example : lts.Tr torn (.crash 4) { torn with phase := .crashed } :=
  .crash torn 4 (by decide) (by decide)
example : parse torn.bytes = [7] := by decide
example (finish : State) : ¬ lts.Tr torn (.submit 9) finish := by
  intro step
  cases step
  simp_all [torn]
example (finish : State) (count : ℕ) (success : Bool) :
    ¬ lts.Tr torn (.append count success) finish := by
  intro step
  cases step
  simp_all [torn]

-- The general theorem applies to the torn-tail trace, preserving its answered log position.
example : ∀ position ∈ torn.answered, position < 4 / 3 :=
  (recover_after_crash (fun db byte => db ++ [byte]) ([] : List UInt8) torn_run
    (count := 4) (by decide) (by decide)).2.2

-- Failure can be reported after all bytes were accepted; that complete frame may survive.
private def failedWrite : State := { appended with phase := .stopped }
example : lts.MTr {} [.submit 7, .append 3 false, .crash 3]
    { failedWrite with phase := .crashed } :=
  .stepL (.submit {} 7 rfl)
    (.stepL (.append pending 3 false rfl (by decide))
      (.stepL (.crash failedWrite 3 (by decide) (by decide)) .refl))
example : failedWrite.flushed = 0 ∧ failedWrite.answered = [] ∧
    parse failedWrite.bytes = [7] := by decide

-- A failed flush makes no durability promise, but does not force accepted bytes to disappear.
example : lts.MTr {} [.submit 7, .append 3 true, .flush false, .crash 3]
    { failedWrite with phase := .crashed } :=
  (append_run.stepR lts (.flushFailure appended rfl)).stepR lts
    (.crash failedWrite 3 (by decide) (by decide))
example : lts.Tr failedWrite (.crash 0) { failedWrite with bytes := [], phase := .crashed } :=
  .crash failedWrite 0 (by decide) (by decide)

-- Repeated recovery restarts from the immutable base, so it does not apply the first result again.
example :
    let first := recover (fun db byte => db ++ [byte]) [99] torn.bytes
    let second := recover (fun db byte => db ++ [byte]) [99] torn.bytes
    first = [99, 7] ∧ second = [99, 7] := by decide
