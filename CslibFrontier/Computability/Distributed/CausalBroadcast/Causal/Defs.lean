/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Semantics.LTS.OmegaExecution
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# Single-Group Vector-Clock Asynchronous Causal Broadcast Definitions

This module defines the static single-group, single-hop Birman–Schiper–Stephenson `CBCAST`
protocol state machine ([BirmanSchiperStephenson1991], §§4.2–4.3, §5.1;
[HadzilacosToueg1994], §§3.1, 3.3, 3.8–3.9): broadcast packets (`Packet`), vector-clock weight
(`vtWeight`), causal deliverability (`Deliverable`), network and process configurations (`NetMsg`,
`BSSProcState`, `BSSState`), actions and LTS (`BSSAction`, `bssStep`, `BSSEnabled`, `bssLTS`),
trace execution (`bssRun`, `bssValidTrace`, `bssStateAt`, `emittedPacket`), causal precedence
(`BroadcastIn`, `CausalStep`, `CausalPrec`), and basic trace-extension and monotonicity lemmas.

## Main definitions

* `Cslib.Distributed.CausalBroadcast.Packet`, `Cslib.Distributed.CausalBroadcast.vtWeight`,
  `Cslib.Distributed.CausalBroadcast.Deliverable`: packets, timestamp weight, and causal delivery
  guard.
* `Cslib.Distributed.CausalBroadcast.NetMsg`,
  `Cslib.Distributed.CausalBroadcast.BSSProcState`,
  `Cslib.Distributed.CausalBroadcast.BSSState`,
  `Cslib.Distributed.CausalBroadcast.BSSAction`: network envelopes, local/global state, and
  transition labels.
* `Cslib.Distributed.CausalBroadcast.bssInit`, `Cslib.Distributed.CausalBroadcast.bssStep`,
  `Cslib.Distributed.CausalBroadcast.bssLTS`: initial configuration, step function, and
  crash-fault `Cslib.LTS`.
* `Cslib.Distributed.CausalBroadcast.BroadcastIn`,
  `Cslib.Distributed.CausalBroadcast.CausalStep`,
  `Cslib.Distributed.CausalBroadcast.CausalPrec`: broadcast sets and causal precedence relation.

## Main results

* `Cslib.Distributed.CausalBroadcast.sup_ts_eq_update_of_deliverable`: under `Deliverable vt pkt`,
  `vt ⊔ pkt.ts = Function.update vt pkt.sender (vt pkt.sender + 1)`.
* `Cslib.Distributed.CausalBroadcast.bssLTS_mTr_iff`: equivalence between `LTS.MTr` on `bssLTS F`
  and `bssValidTrace` + `bssRun`.

## References

* [K. Birman, A. Schiper, P. Stephenson, *Lightweight causal and atomic group
  multicast*][BirmanSchiperStephenson1991]
* [V. Hadzilacos, S. Toueg, *A modular approach to fault-tolerant broadcasts and related
  problems*][HadzilacosToueg1994]
-/

public section

namespace Cslib.Distributed.CausalBroadcast

open Cslib

/-! ### Packets, vector timestamps, and causal deliverability -/

/-- A broadcast packet emitted in the Birman–Schiper–Stephenson `CBCAST` protocol
([BirmanSchiperStephenson1991], §5.1, p. 281): `sender` is the originating broadcaster, `ts` is
the vector timestamp `VT(m) : P → ℕ` assigned upon broadcast, and `payload` is the message body. -/
@[ext]
structure Packet (P V : Type*) where
  /-- Originating broadcaster process. -/
  sender : P
  /-- Vector timestamp `VT(m)` recording causal broadcast counts per sender. -/
  ts : P → ℕ
  /-- Application payload carried by the broadcast. -/
  payload : V

instance {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V] :
    DecidableEq (Packet P V) :=
  fun a b => decidable_of_iff (a.sender = b.sender ∧ a.ts = b.ts ∧ a.payload = b.payload)
    ⟨fun ⟨h1, h2, h3⟩ => Packet.ext h1 h2 h3, fun h => h ▸ ⟨rfl, rfl, rfl⟩⟩

/-- Total coordinate weight `∑ r : P, vt r` of a vector timestamp, measuring the size of a
broadcast's causal past for liveness induction. -/
@[expose]
def vtWeight {P : Type*} [Fintype P] (vt : P → ℕ) : ℕ :=
  ∑ r : P, vt r

/-- The Birman–Schiper–Stephenson causal delivery guard ([BirmanSchiperStephenson1991], §5.1,
step 2, p. 281): a buffered packet `pkt` from `s = pkt.sender` is deliverable against local vector
time `vt` iff `pkt` is the next undelivered broadcast from `s` (`pkt.ts s = vt s + 1`) and the
recipient has already delivered all broadcasts from other senders `r ≠ s` that causally precede
`pkt` (`pkt.ts r ≤ vt r`). -/
@[expose]
def Deliverable {P V : Type*} (vt : P → ℕ) (pkt : Packet P V) : Prop :=
  pkt.ts pkt.sender = vt pkt.sender + 1 ∧ ∀ r, r ≠ pkt.sender → pkt.ts r ≤ vt r

instance {P V : Type*} [Fintype P] [DecidableEq P] (vt : P → ℕ) (pkt : Packet P V) :
    Decidable (Deliverable vt pkt) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Under `Deliverable vt pkt`, the coordinatewise `max` rule of [BirmanSchiperStephenson1991],
§4.3 (p. 280), coincides with incrementing `vt` only at `pkt.sender`. -/
theorem sup_ts_eq_update_of_deliverable {P V : Type*} [DecidableEq P] {vt : P → ℕ}
    {pkt : Packet P V} (h : Deliverable vt pkt) :
    vt ⊔ pkt.ts = Function.update vt pkt.sender (vt pkt.sender + 1) := by
  ext r
  rcases eq_or_ne r pkt.sender with rfl | hr
  · simp [h.1]
  · simp [Function.update_of_ne hr, h.2 r hr]

/-! ### Network state, actions, and transition system -/

/-- A point-to-point network message in flight to `dest` carrying broadcast `pkt`. -/
@[ext]
structure NetMsg (P V : Type*) where
  /-- Recipient process identity. -/
  dest : P
  /-- Broadcast packet in transit. -/
  pkt : Packet P V

instance {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V] :
    DecidableEq (NetMsg P V) :=
  fun a b => decidable_of_iff (a.dest = b.dest ∧ a.pkt = b.pkt)
    ⟨fun ⟨h1, h2⟩ => NetMsg.ext h1 h2, fun h => h ▸ ⟨rfl, rfl⟩⟩

/-- Local state of a process in the Birman–Schiper–Stephenson `CBCAST` protocol. Note that protocol
guards and transitions inspect only `vt`, `pending`, and `halted`; `delivered` records the sequence
of locally delivered packets for specification. -/
@[ext]
structure BSSProcState (P V : Type*) where
  /-- Current vector timestamp `VT(p)` of delivered broadcasts per sender. -/
  vt : P → ℕ
  /-- Delay buffer of received packets awaiting causal delivery. -/
  pending : Multiset (Packet P V)
  /-- Chronological log of broadcasts delivered to the local application. -/
  delivered : List (Packet P V)
  /-- Whether this process has halted due to a crash fault. -/
  halted : Bool

instance {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V] :
    DecidableEq (BSSProcState P V) :=
  fun a b => decidable_of_iff
    (a.vt = b.vt ∧ a.pending = b.pending ∧ a.delivered = b.delivered ∧ a.halted = b.halted)
    ⟨fun ⟨h1, h2, h3, h4⟩ => BSSProcState.ext h1 h2 h3 h4, fun h => h ▸ ⟨rfl, rfl, rfl, rfl⟩⟩

/-- Global asynchronous network state of the `CBCAST` protocol: unordered multiset `inFlight` of
point-to-point packets in transit and per-process local states `proc`. -/
@[ext]
structure BSSState (P V : Type*) where
  /-- Unordered multiset of point-to-point network packets currently in transit. -/
  inFlight : Multiset (NetMsg P V)
  /-- Local state of each process. -/
  proc : P → BSSProcState P V

instance {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V] :
    DecidableEq (BSSState P V) :=
  fun a b => decidable_of_iff (a.inFlight = b.inFlight ∧ a.proc = b.proc)
    ⟨fun ⟨h1, h2⟩ => BSSState.ext h1 h2, fun h => h ▸ ⟨rfl, rfl⟩⟩

/-- Initial configuration of the `CBCAST` protocol: empty channels, zero vector clocks, empty
delay buffers, empty delivery logs, and all processes operational (`halted = false`). -/
@[expose]
def bssInit (P V : Type*) : BSSState P V where
  inFlight := 0
  proc := fun _ => ⟨0, 0, [], false⟩

/-- Increment coordinate `p` of vector clock `vt` by `1`. -/
@[expose]
def bssNextTimestamp {P : Type*} [DecidableEq P] (vt : P → ℕ) (p : P) : P → ℕ :=
  Function.update vt p (vt p + 1)

/-- The `Packet` constructed when process `p` broadcasts `payload` in state `s`. -/
@[expose]
def bssBroadcastPacket {P V : Type*} [DecidableEq P] (s : BSSState P V) (p : P) (payload : V) :
    Packet P V :=
  ⟨p, bssNextTimestamp (s.proc p).vt p, payload⟩

/-- Execute an atomic broadcast by `p` of `payload`: increment `vt p`, deliver locally at `p`
immediately, and enqueue network copies to all `q ≠ p`. -/
@[expose]
def bssExecBroadcast {P V : Type*} [Fintype P] [DecidableEq P]
    (s : BSSState P V) (p : P) (payload : V) : BSSState P V :=
  let pkt := bssBroadcastPacket s p payload
  let out : Multiset (NetMsg P V) := (Finset.univ.erase p).val.map (fun q => ⟨q, pkt⟩)
  { inFlight := s.inFlight + out
    proc := Function.update s.proc p
      ⟨pkt.ts, (s.proc p).pending, (s.proc p).delivered ++ [pkt], (s.proc p).halted⟩ }

/-- Execute a crash-interrupted broadcast by a faulty process `p`: `p` increments `vt p`, delivers
locally, transmits copies only to `dests`, and halts. -/
@[expose]
def bssExecCrashBroadcast {P V : Type*} [DecidableEq P]
    (s : BSSState P V) (p : P) (dests : Finset P) (payload : V) : BSSState P V :=
  let pkt := bssBroadcastPacket s p payload
  let out : Multiset (NetMsg P V) := dests.val.map (fun q => ⟨q, pkt⟩)
  { inFlight := s.inFlight + out
    proc := Function.update s.proc p
      ⟨pkt.ts, (s.proc p).pending, (s.proc p).delivered ++ [pkt], true⟩ }

/-- Receive an in-flight network message `m` into `m.dest`'s `pending` delay buffer. -/
@[expose]
def bssExecRecv {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    (s : BSSState P V) (m : NetMsg P V) : BSSState P V :=
  let q := m.dest
  { inFlight := s.inFlight.erase m
    proc := Function.update s.proc q
      ⟨(s.proc q).vt, m.pkt ::ₘ (s.proc q).pending, (s.proc q).delivered, (s.proc q).halted⟩ }

/-- Deliver a buffered packet `pkt` at `q`, incrementing `vt q pkt.sender` and appending `pkt` to
`delivered`. -/
@[expose]
def bssExecDeliver {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    (s : BSSState P V) (q : P) (pkt : Packet P V) : BSSState P V :=
  let s₀ := pkt.sender
  let vt' := Function.update (s.proc q).vt s₀ ((s.proc q).vt s₀ + 1)
  { inFlight := s.inFlight
    proc := Function.update s.proc q
      ⟨vt', (s.proc q).pending.erase pkt, (s.proc q).delivered ++ [pkt], (s.proc q).halted⟩ }

/-- Halt process `p` due to a crash fault. -/
@[expose]
def bssExecCrash {P V : Type*} [DecidableEq P] (s : BSSState P V) (p : P) : BSSState P V :=
  { inFlight := s.inFlight
    proc := Function.update s.proc p
      ⟨(s.proc p).vt, (s.proc p).pending, (s.proc p).delivered, true⟩ }

/-- Transition labels of the `CBCAST` labelled transition system. -/
inductive BSSAction (P V : Type*) where
  /-- Process `p` broadcasts `payload` to all `q ≠ p`. -/
  | broadcast (p : P) (payload : V)
  /-- Faulty process `p ∈ F` crashes mid-multicast after sending `payload` only to `dests`. -/
  | crashBroadcast (p : P) (dests : Finset P) (payload : V)
  /-- Network message `m` arrives at `m.dest` and enters its delay buffer. -/
  | recv (m : NetMsg P V)
  /-- Process `q` causally delivers `pkt` from its delay buffer. -/
  | deliver (q : P) (pkt : Packet P V)
  /-- Faulty process `p ∈ F` crashes and halts. -/
  | crash (p : P)
  /-- Dummy stuttering step leaving the global state unchanged. -/
  | stutter

/-- Deterministic state-update function for `BSSAction`. -/
@[expose]
def bssStep {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    (s : BSSState P V) : BSSAction P V → BSSState P V
  | .broadcast p payload => bssExecBroadcast s p payload
  | .crashBroadcast p dests payload => bssExecCrashBroadcast s p dests payload
  | .recv m => bssExecRecv s m
  | .deliver q pkt => bssExecDeliver s q pkt
  | .crash p => bssExecCrash s p
  | .stutter => s

/-- Guard predicate specifying when `act` is enabled in state `s` under crash-fault set `F`. -/
@[expose]
def BSSEnabled {P V : Type*} [Fintype P] [DecidableEq P]
    (F : Set P) (s : BSSState P V) : BSSAction P V → Prop
  | .broadcast p _ => (s.proc p).halted = false
  | .crashBroadcast p dests _ =>
      p ∈ F ∧ (s.proc p).halted = false ∧ dests ⊆ Finset.univ.erase p
  | .recv m => m ∈ s.inFlight ∧ (s.proc m.dest).halted = false
  | .deliver q pkt =>
      (s.proc q).halted = false ∧ pkt ∈ (s.proc q).pending ∧ Deliverable (s.proc q).vt pkt
  | .crash p => p ∈ F ∧ (s.proc p).halted = false
  | .stutter => True

instance {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    (F : Set P) [DecidablePred (· ∈ F)] (s : BSSState P V) :
    DecidablePred (BSSEnabled F s) := fun act =>
  match act with
  | .broadcast _ _ => inferInstanceAs (Decidable (_ = _))
  | .crashBroadcast _ _ _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  | .recv _ => inferInstanceAs (Decidable (_ ∧ _))
  | .deliver _ _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  | .crash _ => inferInstanceAs (Decidable (_ ∧ _))
  | .stutter => isTrue trivial

/-- Labelled transition system of the Birman–Schiper–Stephenson `CBCAST` protocol for an arbitrary
crash-fault set `F : Set P` (with no cardinality restriction on `F`). -/
@[expose]
def bssLTS {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    (F : Set P) : LTS (BSSState P V) (BSSAction P V) where
  Tr s act s' := BSSEnabled F s act ∧ s' = bssStep s act

/-- Fold a finite list of `BSSAction`s starting from `s₀`. -/
@[expose]
def bssRun {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    (s₀ : BSSState P V) (xl : List (BSSAction P V)) : BSSState P V :=
  xl.foldl bssStep s₀

/-- Check whether every action in `xl` is enabled from `s₀` under fault set `F`. -/
@[expose]
def bssValidTrace {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    (F : Set P) : BSSState P V → List (BSSAction P V) → Prop
  | _, [] => True
  | s, act :: xl => BSSEnabled F s act ∧ bssValidTrace F (bssStep s act) xl

instance instDecidableBSSValidTrace {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    (F : Set P) [DecidablePred (· ∈ F)] (s : BSSState P V) :
    (xl : List (BSSAction P V)) → Decidable (bssValidTrace F s xl)
  | [] => isTrue trivial
  | act :: xl =>
      letI := instDecidableBSSValidTrace F (bssStep s act) xl
      inferInstanceAs (Decidable (BSSEnabled F s act ∧ bssValidTrace F (bssStep s act) xl))

/-- Equivalence between `LTS.MTr` on `bssLTS F` and `bssValidTrace` + `bssRun`. -/
theorem bssLTS_mTr_iff {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    (F : Set P) (s₀ : BSSState P V) (xl : List (BSSAction P V)) (s : BSSState P V) :
    (bssLTS F).MTr s₀ xl s ↔ bssValidTrace F s₀ xl ∧ s = bssRun s₀ xl := by
  induction xl generalizing s₀ with
  | nil =>
    refine ⟨fun h => ?_, fun ⟨_, hs⟩ => hs ▸ .refl⟩
    cases h
    exact ⟨trivial, rfl⟩
  | cons act xl ih =>
    refine ⟨fun h => ?_, fun ⟨⟨hen, hv⟩, hs⟩ => .stepL ⟨hen, rfl⟩ ((ih _).mpr ⟨hv, hs⟩)⟩
    rcases h with _ | ⟨⟨hen, rfl⟩, hmtr⟩
    obtain ⟨hv, hs⟩ := (ih _).mp hmtr
    exact ⟨⟨hen, hv⟩, hs⟩

/-! ### Trace snapshots and causal precedence -/

/-- State after the first `i` actions of a trace starting from `bssInit P V`. -/
@[expose]
def bssStateAt {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    (xl : List (BSSAction P V)) (i : ℕ) : BSSState P V :=
  bssRun (bssInit P V) (xl.take i)

/-- The `Packet` newly broadcast by `act` from state `s`, or `none` if `act` is not a broadcast. -/
@[expose]
def emittedPacket {P V : Type*} [DecidableEq P] (s : BSSState P V) :
    BSSAction P V → Option (Packet P V)
  | .broadcast p payload => some (bssBroadcastPacket s p payload)
  | .crashBroadcast p _ payload => some (bssBroadcastPacket s p payload)
  | _ => none

/-- Set of packets broadcast along the finite trace `xl` from `bssInit P V`. -/
@[expose]
def BroadcastIn {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    (xl : List (BSSAction P V)) : Set (Packet P V) :=
  {b | ∃ (i : ℕ) (hi : i < xl.length), emittedPacket (bssStateAt xl i) xl[i] = some b}

/-- Direct (single-hop) causal relation between two packets broadcast along `xl`: either the same
process broadcast `b₁` strictly before `b₂`, or `b₂.sender` had already delivered `b₁` when it
broadcast `b₂` ([BirmanSchiperStephenson1991], §4.2, pp. 278–279; [HadzilacosToueg1994], §3.3,
p. 11). -/
@[expose]
def CausalStep {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    (xl : List (BSSAction P V)) (b₁ b₂ : Packet P V) : Prop :=
  (∃ (i j : ℕ) (hi : i < xl.length) (hj : j < xl.length),
      i < j ∧
      emittedPacket (bssStateAt xl i) xl[i] = some b₁ ∧
      emittedPacket (bssStateAt xl j) xl[j] = some b₂ ∧
      b₁.sender = b₂.sender) ∨
  (b₁ ∈ BroadcastIn xl ∧
    ∃ (j : ℕ) (hj : j < xl.length),
      emittedPacket (bssStateAt xl j) xl[j] = some b₂ ∧
      b₁ ∈ ((bssStateAt xl j).proc b₂.sender).delivered)

/-- Broadcast causal precedence `b₁ ≺_bcast b₂`, the transitive closure of `CausalStep xl`. -/
@[expose]
def CausalPrec {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    (xl : List (BSSAction P V)) : Packet P V → Packet P V → Prop :=
  Relation.TransGen (CausalStep xl)

/-! ### Trace-extension and monotonicity lemmas -/

section TraceLemmas

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]

/-- `bssRun` splits across list concatenation. -/
theorem bssRun_append (s₀ : BSSState P V) (xl yl : List (BSSAction P V)) :
    bssRun s₀ (xl ++ yl) = bssRun (bssRun s₀ xl) yl :=
  List.foldl_append

/-- `bssStateAt (xl ++ [act]) i` agrees with `bssStateAt xl i` for `i ≤ xl.length`. -/
theorem bssStateAt_append_of_le (xl : List (BSSAction P V)) (act : BSSAction P V)
    {i : ℕ} (hi : i ≤ xl.length) :
    bssStateAt (xl ++ [act]) i = bssStateAt xl i :=
  congrArg (bssRun (bssInit P V)) (List.take_append_of_le_length hi)

/-- `bssStateAt xl xl.length` equals `bssRun (bssInit P V) xl`. -/
theorem bssStateAt_length (xl : List (BSSAction P V)) :
    bssStateAt xl xl.length = bssRun (bssInit P V) xl :=
  congrArg (bssRun (bssInit P V)) List.take_length

/-- At any index `i < xl.length`, appending `act` does not change the packet emitted at step `i`. -/
theorem emittedPacket_append_of_lt (xl : List (BSSAction P V)) (act : BSSAction P V)
    {i : ℕ} (hi : i < xl.length) :
    emittedPacket (bssStateAt (xl ++ [act]) i) ((xl ++ [act])[i]'(by simp; omega)) =
      emittedPacket (bssStateAt xl i) xl[i] := by
  rw [bssStateAt_append_of_le xl act hi.le, List.getElem_append_left hi]

/-- One step of `bssStep` never decreases any coordinate of any process's vector clock. -/
theorem bssStep_vt_le (s : BSSState P V) (act : BSSAction P V) (q : P) :
    (s.proc q).vt ≤ ((bssStep s act).proc q).vt := by
  cases act with
  | broadcast p _ | crashBroadcast p _ _ | deliver p _ =>
    simp only [bssStep, bssExecBroadcast, bssExecCrashBroadcast, bssExecDeliver,
      Function.update_apply, bssBroadcastPacket, bssNextTimestamp]
    split_ifs with h <;> simp [h, le_update_self_iff]
  | recv _ | crash _ =>
    simp only [bssStep, bssExecRecv, bssExecCrash,
      Function.apply_update (fun _ => BSSProcState.vt), Function.update_eq_self, le_rfl]
  | stutter => exact le_rfl

/-- Multi-step vector-clock monotonicity along `bssRun`. -/
theorem bssRun_vt_le (s : BSSState P V) (xl : List (BSSAction P V)) (q : P) :
    (s.proc q).vt ≤ ((bssRun s xl).proc q).vt := by
  induction xl generalizing s with
  | nil => exact le_rfl
  | cons act xl ih => exact le_trans (bssStep_vt_le s act q) (ih (bssStep s act))

/-- One step of `bssStep` only extends each process's `delivered` log by appending. -/
theorem bssStep_delivered_prefix (s : BSSState P V) (act : BSSAction P V) (q : P) :
    (s.proc q).delivered <+: ((bssStep s act).proc q).delivered := by
  cases act with
  | broadcast p _ | crashBroadcast p _ _ | deliver p _ =>
    simp only [bssStep, bssExecBroadcast, bssExecCrashBroadcast, bssExecDeliver,
      Function.update_apply]
    split_ifs with h <;> simp [h]
  | recv _ | crash _ =>
    simp only [bssStep, bssExecRecv, bssExecCrash,
      Function.apply_update (fun _ => BSSProcState.delivered), Function.update_eq_self,
      List.prefix_refl]
  | stutter => exact List.prefix_refl _

/-- Multi-step `delivered` prefix monotonicity along `bssRun`. -/
theorem bssRun_delivered_prefix (s : BSSState P V) (xl : List (BSSAction P V)) (q : P) :
    (s.proc q).delivered <+: ((bssRun s xl).proc q).delivered := by
  induction xl generalizing s with
  | nil => exact List.prefix_refl _
  | cons act xl ih =>
    exact (bssStep_delivered_prefix s act q).trans (ih (bssStep s act))

/-- Broadcasts along a prefix `xl.take j` form a subset of `BroadcastIn xl`. -/
theorem broadcastIn_take_subset (xl : List (BSSAction P V)) (j : ℕ) :
    BroadcastIn (xl.take j) ⊆ BroadcastIn xl := by
  rintro b ⟨u, hu, hbu⟩
  simp only [List.length_take] at hu
  have huj : u ≤ j := by omega
  exact ⟨u, by omega,
    by simpa [bssStateAt, List.take_take, Nat.min_eq_left huj, List.getElem_take] using hbu⟩

end TraceLemmas

end Cslib.Distributed.CausalBroadcast
