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
# Ordered byte delivery over a lossy channel

An executable one-way, established stream assigns natural-number offsets to submitted bytes.
The channel can drop or duplicate any queued packet and deliver queued packets in any order.
The receiver consumes only the next offset. A retransmission re-enqueues a byte from sender
history.

At every point in a run, the receiver has delivered the first zero or more bytes the sender
submitted, in exactly that order. The proof maintains two facts. The receiver output is a
prefix of the sender history, and each in-flight packet contains the byte the sender submitted
at that packet's offset. Dropping and duplication can remove or repeat a packet but cannot
change its contents. Delivery can take a packet from any channel position, which permits
reordering. If its offset is anything other than the receiver's next offset, it is discarded.

The model uses single-byte packets, unbounded offsets, and sender history for retransmission.
The environment chooses every action, including each retry and its offset. The model has no
clock or automatic retransmission timer. Dropping an absent channel position succeeds without
changing the state; retries, duplications, and deliveries at absent positions are disabled.

This original model isolates ordered delivery. It does not model acknowledgements, bounded
buffers, connection setup, or byte corruption. Fair-loss progress and correspondence to deployed
TCP remain in [#11891](https://github.com/cslib-community/cslib-frontier/issues/11891).

## Main definitions

* `State`, `Action`, `step`, and `lts`: an executable established stream and its transition system.
* `Action.submittedByte?`: the application submission, if any, in an action.

## Main results

* `received_prefix_submitted`: the receiver output is a prefix of the application's submissions
  in every finite trace from `start`.
-/

public section

namespace Cslib.Distributed.OrderedByteStream

/-- A datagram consisting of a stream offset and one byte. -/
structure Packet where
  /-- Zero-based offset of the byte in the submitted stream. -/
  offset : Nat
  /-- The byte carried by the packet. -/
  byte : UInt8

/-- Sender history, receiver output, and packets available to the channel. -/
structure State where
  /-- Bytes accepted from the sender application in order. -/
  submitted : List UInt8
  /-- Bytes delivered to the receiver application in order. -/
  received : List UInt8
  /-- Packets in flight. Channel actions may select any position in this list. -/
  pending : List Packet

/-- Commands of the sender and the modeled datagram channel. -/
inductive Action where
  /-- Submit one byte and place its first packet in flight. -/
  | submit (byte : UInt8)
  /-- Re-enqueue an already submitted byte at an offset chosen by the environment. -/
  | retry (offset : Nat)
  /-- Drop the packet at the given channel position, if present. -/
  | drop (index : Nat)
  /-- Copy the packet at the given channel position; disabled if it is absent. -/
  | duplicate (index : Nat)
  /-- Remove the packet at the given channel position and offer it to the receiver. -/
  | deliver (index : Nat)

/-- The byte submitted by an application action, if any. Channel actions submit no bytes. -/
@[expose] def Action.submittedByte? : Action → Option UInt8
  | .submit b => some b
  | _ => none

/-- An established stream before the sender has submitted any bytes. -/
@[expose] def start : State :=
  { submitted := [], received := [], pending := [] }

/-- Execute one externally chosen action. An absent drop is a no-op; other absent lookups fail. -/
@[expose] def step (s : State) : Action → Option State
  | .submit b => some
      { s with submitted := s.submitted ++ [b], pending := ⟨s.submitted.length, b⟩ :: s.pending }
  | .retry i => s.submitted[i]?.map fun b => { s with pending := ⟨i, b⟩ :: s.pending }
  | .drop i => some { s with pending := s.pending.eraseIdx i }
  | .duplicate i => s.pending[i]?.map fun p => { s with pending := p :: s.pending }
  | .deliver i => s.pending[i]?.map fun p =>
      { s with
        pending := s.pending.eraseIdx i
        received := if p.offset = s.received.length then s.received ++ [p.byte] else s.received }

/-- The transition relation induced by the executable channel and receiver. -/
@[expose] def lts : LTS State Action :=
  ⟨fun s a s' => step s a = some s'⟩

/-- Every received byte is in its submitted position, and queued packets have sender provenance. -/
private structure Valid (s : State) : Prop where
  ordered : s.received <+: s.submitted
  provenance : ∀ p ∈ s.pending, s.submitted[p.offset]? = some p.byte

private theorem Valid.of_step {s s' : State} (valid : Valid s) {a : Action}
    (next : step s a = some s') : Valid s' := by
  rcases valid with ⟨ordered, provenance⟩
  cases a with
  | submit b =>
      simp only [step, Option.some.injEq] at next
      subst s'
      refine ⟨ordered.trans (List.prefix_append ..), ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · simp
      · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp (provenance p hp)).choose]
        exact provenance p hp
  | retry i =>
      simp only [step, Option.map_eq_some_iff] at next
      obtain ⟨b, submitted, rfl⟩ := next
      refine ⟨ordered, ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact submitted
      · exact provenance p hp
  | drop i =>
      simp only [step, Option.some.injEq] at next
      subst s'
      exact ⟨ordered, fun p hp => provenance p ((List.eraseIdx_sublist ..).subset hp)⟩
  | duplicate i =>
      simp only [step, Option.map_eq_some_iff] at next
      obtain ⟨p, pending, rfl⟩ := next
      refine ⟨ordered, ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact provenance q (List.mem_of_getElem? pending)
      · exact provenance q hq
  | deliver i =>
      simp only [step, Option.map_eq_some_iff] at next
      obtain ⟨p, pending, rfl⟩ := next
      refine ⟨?_, fun q hq => provenance q ((List.eraseIdx_sublist ..).subset hq)⟩
      change (if p.offset = s.received.length then s.received ++ [p.byte] else s.received)
        <+: s.submitted
      by_cases atNext : p.offset = s.received.length
      · have byte := provenance p (List.mem_of_getElem? pending)
        rw [atNext] at byte
        rw [ite_eq_left atNext, List.prefix_iff_eq_take, List.length_append,
          List.length_singleton, List.take_add_one, byte, Option.toList_some]
        exact congrArg (· ++ [p.byte]) (List.prefix_iff_eq_take.mp ordered)
      · simpa only [ite_eq_right atNext] using ordered

private theorem submitted_of_step {s s' : State} {a : Action} (next : lts.Tr s a s') :
    s'.submitted = s.submitted ++ a.submittedByte?.toList := by
  change step s a = some s' at next
  cases a <;> simp only [step, Option.some.injEq, Option.map_eq_some_iff] at next
  case submit =>
    subst s'
    rfl
  case drop =>
    subst s'
    simp [Action.submittedByte?]
  all_goals
    obtain ⟨_, _, rfl⟩ := next
    simp [Action.submittedByte?]

private theorem submitted_of_trace {s s' : State} {as : List Action} (trace : lts.MTr s as s') :
    s'.submitted = s.submitted ++ as.filterMap Action.submittedByte? := by
  induction trace with
  | refl => simp
  | @stepL _ a _ as _ first _ ih =>
      rw [ih, submitted_of_step first, List.append_assoc, List.filterMap_cons]
      cases a <;> rfl

/-- In every finite run from the established empty stream, the delivered bytes are a prefix
of the actual submissions in the action trace. -/
theorem received_prefix_submitted {s : State} {as : List Action} (trace : lts.MTr start as s) :
    s.received <+: as.filterMap Action.submittedByte? := by
  have valid : Valid s := LTS.mtrInv_of_trInv (lts := lts)
    (fun _ _ _ next valid => valid.of_step next) _ _ _ trace
    ⟨List.nil_prefix, by simp [start]⟩
  simpa only [submitted_of_trace trace, start, List.nil_append] using valid.ordered

end Cslib.Distributed.OrderedByteStream
