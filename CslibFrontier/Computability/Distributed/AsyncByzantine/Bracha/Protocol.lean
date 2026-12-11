/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.AsyncByzantine.Basic
import CslibFrontier.Foundations.Data.Finset.Update
import CslibFrontier.Tactic.FinsetCard

/-!
# Bracha's Asynchronous Byzantine Reliable Broadcast: Protocol and `O(n²)` Complexity

Operational definition, local step specifications, and exact `O(n²)` message-complexity bound for
the streamlined three-phase presentation of Bracha's asynchronous reliable broadcast protocol
(`brachaProtocol`, [Bracha1987]).

Safety, liveness (`solvesReliableBroadcast_bracha`), and the sharp threshold characterization
(`exists_solvesReliableBroadcast_iff`) live in
`CslibFrontier.Computability.Distributed.AsyncByzantine.Bracha.Correctness`.

## Streamlined `echo` rule (difference from [Bracha1987] original rule)

In this formalization, a correct process sends `echo v` **only** upon receiving its first
`initial v` message directly from `dealer`. In some presentations of Bracha's original protocol,
a process also emits `echo v` upon receiving `echoThreshold n t` `echo v` or `t + 1` `ready v`
messages when it has not yet sent an `echo`. Omitting those echo-amplification branches yields the
same safety and liveness guarantees under `n > 3t`, keeps the exact `O(n²)` message bound tighter,
and avoids checking an extra transition rule.

## Main definitions

* `Cslib.Distributed.AsyncByzantine.echoThreshold`: quorum size `(n + t) / 2 + 1`.
* `Cslib.Distributed.AsyncByzantine.BrachaMsg`: message tag (`initial`, `echo`, `ready`).
* `Cslib.Distributed.AsyncByzantine.BrachaState`: local process state.
* `Cslib.Distributed.AsyncByzantine.BrachaStepResult`: return record of `brachaStep`.
* `Cslib.Distributed.AsyncByzantine.brachaStep`: unified local transition handler.
* `Cslib.Distributed.AsyncByzantine.brachaProtocol`: streamlined three-phase asynchronous reliable
  broadcast protocol.

## Main results

* `Cslib.Distributed.AsyncByzantine.echo_quorum_inter_notMem`: two echo quorums share a correct
  process.
* `Cslib.Distributed.AsyncByzantine.brachaSentInTrace_le`: exact `O(n²)` authentic communication
  bound `n + 2 * (n - F.card) * n` via `Protocol.sentInTrace`.

## References

* [G. Bracha, *Asynchronous Byzantine agreement protocols*][Bracha1987]
* [G. Bracha, S. Toueg, *Asynchronous consensus and broadcast protocols*][BrachaToueg1985]
-/

public section

namespace Cslib.Distributed.AsyncByzantine

open Cslib

/-! ### Threshold arithmetic and quorum intersection -/

/-- The Bracha echo-quorum threshold `⌈(n + t + 1) / 2⌉ = (n + t) / 2 + 1`. -/
@[expose] def echoThreshold (n t : ℕ) : ℕ := (n + t) / 2 + 1

/-- Any two echo quorums (of size at least `echoThreshold |P| t`) share a correct process
(`∉ F`) when `F.card ≤ t`. -/
theorem echo_quorum_inter_notMem {P : Type*} [Fintype P] [DecidableEq P]
    {F S₁ S₂ : Finset P} {t : ℕ} (hF : F.card ≤ t)
    (h₁ : echoThreshold (Fintype.card P) t ≤ S₁.card)
    (h₂ : echoThreshold (Fintype.card P) t ≤ S₂.card) :
    ∃ p ∈ S₁ ∩ S₂, p ∉ F := by
  finset_card [echoThreshold]

/-! ### Protocol definition -/

/-- Message payloads exchanged by Bracha's three-phase reliable broadcast protocol. -/
inductive BrachaMsg (V : Type*) where
  /-- Phase 1: original value sent by `dealer`. -/
  | initial (v : V)
  /-- Phase 2: echo confirmation of a value. -/
  | echo (v : V)
  /-- Phase 3: ready amplification/delivery confirmation of a value. -/
  | ready (v : V)
  deriving @[expose] DecidableEq

/-- Local internal state of a process running `brachaProtocol`. Retaining only the first message
per sender deduplicates Byzantine replays and equivocations without assuming `[Fintype V]`. -/
structure BrachaState (P V : Type*) where
  /-- The unique `echo` value emitted by this process, if any. -/
  sentEcho : Option V
  /-- The unique `ready` value emitted by this process, if any. -/
  sentReady : Option V
  /-- First `echo` value received from each sender `j : P`. -/
  echoFrom : P → Option V
  /-- First `ready` value received from each sender `j : P`. -/
  readyFrom : P → Option V

/-- Senders from whom `st` has recorded `echo v`. -/
@[expose] def echoSenders {P V : Type*} [Fintype P] [DecidableEq V]
    (st : BrachaState P V) (v : V) : Finset P :=
  Finset.univ.filter fun j => st.echoFrom j = some v

/-- Senders from whom `st` has recorded `ready v`. -/
@[expose] def readySenders {P V : Type*} [Fintype P] [DecidableEq V]
    (st : BrachaState P V) (v : V) : Finset P :=
  Finset.univ.filter fun j => st.readyFrom j = some v

/-- Output record of one local step of Bracha's protocol. -/
structure BrachaStepResult (P V : Type*) where
  /-- Updated local internal state. -/
  nextState : BrachaState P V
  /-- Outgoing `(dest, msg)` multiset emitted in this step. -/
  outgoing : Multiset (P × BrachaMsg V)
  /-- Value delivered (`some v`), if the delivery threshold `2t + 1` was reached. -/
  delivered : Option V

/-- Shared local transition handler for the streamlined three-phase `brachaProtocol`. Unlike
variants that also emit `echo v` after collecting enough `echo`/`ready` messages, this handler
emits `echo v` only upon receiving the first `initial v` from `dealer`. -/
@[expose] def brachaStep {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    (dealer : P) (t : ℕ) (st : BrachaState P V) (src : P) :
    BrachaMsg V → BrachaStepResult P V
  | .initial v =>
    if src = dealer ∧ st.sentEcho.isNone then
      ⟨{ st with sentEcho := some v }, broadcastAll P (.echo v), none⟩
    else
      ⟨st, 0, none⟩
  | .echo v =>
    if (st.echoFrom src).isNone then
      let st' : BrachaState P V := { st with echoFrom := Function.update st.echoFrom src (some v) }
      if echoThreshold (Fintype.card P) t ≤ (echoSenders st' v).card ∧ st.sentReady.isNone then
        ⟨{ st' with sentReady := some v }, broadcastAll P (.ready v), none⟩
      else
        ⟨st', 0, none⟩
    else
      ⟨st, 0, none⟩
  | .ready v =>
    if (st.readyFrom src).isNone then
      let st' : BrachaState P V :=
        { st with readyFrom := Function.update st.readyFrom src (some v) }
      let cnt := (readySenders st' v).card
      let sendR := t + 1 ≤ cnt ∧ st.sentReady.isNone
      ⟨if sendR then { st' with sentReady := some v } else st',
       if sendR then broadcastAll P (.ready v) else 0,
       if 2 * t + 1 ≤ cnt then some v else none⟩
    else
      ⟨st, 0, none⟩

/-- Initial local state of a process running Bracha's protocol. -/
@[expose] def brachaInit (P V : Type*) : BrachaState P V where
  sentEcho := none
  sentReady := none
  echoFrom _ := none
  readyFrom _ := none

/-- Streamlined three-phase asynchronous Byzantine reliable broadcast protocol for sender `dealer`
and fault threshold `t` ([Bracha1987]). A correct process emits `echo v` only upon its first
`initial v` from `dealer` (without secondary echo amplification from `echo`/`ready` thresholds),
then emits `ready v` and delivers `v` via the standard `echoThreshold n t`, `t + 1`, and
`2 * t + 1` thresholds. -/
@[expose] def brachaProtocol (P V : Type*) [Fintype P] [DecidableEq P] [DecidableEq V]
    (dealer : P) (t : ℕ) : Protocol P (BrachaState P V) (BrachaMsg V) V dealer where
  init _ := brachaInit P V
  initDealer _ := brachaInit P V
  initMsgs _ := 0
  initDealerMsgs
    | none => 0
    | some v => broadcastAll P (.initial v)
  next _ st src m := (brachaStep dealer t st.state src m).nextState
  send _ st src m := (brachaStep dealer t st.state src m).outgoing
  out _ st src m := (brachaStep dealer t st.state src m).delivered

/-! ### Phase-indexed accessors and `brachaStep` specifications -/

/-- Message tag for Bracha's two all-to-all phases (`false = echo`, `true = ready`). -/
@[expose] def BrachaMsg.ofPhase {V : Type*} : Bool → V → BrachaMsg V
  | false, v => .echo v
  | true, v => .ready v

/-- Write-once outgoing broadcast recorded in phase `b` (`false = sentEcho`, `true = sentReady`). -/
@[expose] def BrachaState.sentPhase {P V : Type*} : Bool → BrachaState P V → Option V
  | false, st => st.sentEcho
  | true, st => st.sentReady

/-- Per-sender receipt table for phase `b` (`false = echoFrom`, `true = readyFrom`). -/
@[expose] def BrachaState.recvFromPhase {P V : Type*} : Bool → BrachaState P V → P → Option V
  | false, st => st.echoFrom
  | true, st => st.readyFrom

/-- Senders recorded for `v` in phase `b` (`echoSenders` for `false`, `readySenders` for `true`). -/
@[expose] def phaseSenders {P V : Type*} [Fintype P] [DecidableEq V]
    (b : Bool) (st : BrachaState P V) (v : V) : Finset P :=
  Finset.univ.filter fun j => st.recvFromPhase b j = some v

/-- Sender-count threshold in phase `b` that triggers emitting `ready v` (`echoThreshold n t` for
`false`, `t + 1` for `true`). -/
@[expose] def phaseReadyThreshold (n t : ℕ) : Bool → ℕ
  | false => echoThreshold n t
  | true => t + 1

private lemma filter_optUpdate_ne {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {f : P → Option V} {src : P} {v w : V} (hne : v ≠ w) :
    (Finset.univ.filter fun j =>
      (if (f src).isNone then Function.update f src (some v) else f) j = some w) =
      Finset.univ.filter fun j => f j = some w := by
  split_ifs with hnone
  · exact Finset.filter_apply_update_of_iff Finset.univ (fun _ o => o = some w) f (some v)
      (by simp [Option.isNone_iff_eq_none.mp hnone, hne])
  · rfl

private lemma optUpdate_mono {P V : Type*} [DecidableEq P] {f : P → Option V} {src j : P} {u v : V}
    (h : f j = some u) :
    (if (f src).isNone then Function.update f src (some v) else f) j = some u := by
  split_ifs with hnone
  · by_cases hj : j = src
    · subst hj
      simp [h] at hnone
    · simpa [Function.update_of_ne hj] using h
  · exact h

private lemma optUpdate_eq_some {P V : Type*} [DecidableEq P] {f : P → Option V} {src j : P}
    {w v : V} (h : (if (f src).isNone then Function.update f src (some w) else f) j = some v) :
    f j = some v ∨ (j = src ∧ w = v) := by
  split_ifs at h
  · by_cases hj : j = src
    · subst hj
      simp only [Function.update_self, Option.some.injEq] at h
      exact Or.inr ⟨rfl, h⟩
    · exact Or.inl (by rwa [Function.update_of_ne hj] at h)
  · exact Or.inl h

section BrachaStepSpecs

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
  {dealer : P} {t : ℕ} {st : BrachaState P V} {src : P} {body : BrachaMsg V}

/-- Every `brachaStep` emits either nothing (leaving both `sentEcho` and `sentReady` unchanged) or
a fresh all-to-all broadcast `ofPhase b v` transitioning `sentPhase b` from `none` to `some v`
while leaving the opposite phase untouched. -/
theorem brachaStep_outgoing_spec :
    let r := brachaStep dealer t st src body
    (r.outgoing = 0 ∧ ∀ b, r.nextState.sentPhase b = st.sentPhase b) ∨
    (∃ b v, r.outgoing = broadcastAll P (.ofPhase b v) ∧
      st.sentPhase b = none ∧ r.nextState.sentPhase b = some v ∧
      r.nextState.sentPhase (!b) = st.sentPhase (!b)) := by
  cases body with
  | initial w =>
    dsimp only [brachaStep]
    split_ifs with hc
    · exact Or.inr ⟨false, w, rfl, Option.isNone_iff_eq_none.mp hc.2, rfl, rfl⟩
    · exact Or.inl ⟨rfl, fun _ => rfl⟩
  | echo w =>
    dsimp only [brachaStep]
    split_ifs with h1 h2
    · exact Or.inr ⟨true, w, rfl, Option.isNone_iff_eq_none.mp h2.2, rfl, rfl⟩
    · exact Or.inl ⟨rfl, fun b => by cases b <;> rfl⟩
    · exact Or.inl ⟨rfl, fun _ => rfl⟩
  | ready w =>
    dsimp only [brachaStep]
    split_ifs with h1 h2
    · exact Or.inr ⟨true, w, rfl, Option.isNone_iff_eq_none.mp h2.2, rfl, rfl⟩
    · exact Or.inr ⟨true, w, rfl, Option.isNone_iff_eq_none.mp h2.2, rfl, rfl⟩
    · exact Or.inl ⟨rfl, fun b => by cases b <;> rfl⟩
    · exact Or.inl ⟨rfl, fun b => by cases b <;> rfl⟩
    · exact Or.inl ⟨rfl, fun _ => rfl⟩

/-- Explicit update formula for `recvFromPhase b` under `brachaStep`. -/
private lemma brachaStep_recvFromPhase_eq (b : Bool) :
    (brachaStep dealer t st src body).nextState.recvFromPhase b =
      match b, body with
      | false, .echo w =>
        if (st.echoFrom src).isNone then
          Function.update st.echoFrom src (some w)
        else st.echoFrom
      | true, .ready w =>
        if (st.readyFrom src).isNone then
          Function.update st.readyFrom src (some w)
        else st.readyFrom
      | _, _ => st.recvFromPhase b := by
  cases b <;> cases body <;> dsimp only [brachaStep, BrachaState.recvFromPhase] <;>
    split_ifs <;> rfl

/-- `sentPhase b` (`sentEcho` / `sentReady`) is write-once across `brachaStep`. -/
theorem brachaStep_sentPhase_mono (b : Bool) {v : V} (h : st.sentPhase b = some v) :
    (brachaStep dealer t st src body).nextState.sentPhase b = some v := by
  rcases brachaStep_outgoing_spec (dealer := dealer) (t := t) (st := st) (src := src)
      (body := body) with ⟨_, hsame⟩ | ⟨b', _, _, h0, _, hother⟩
  · exact (hsame b).trans h
  · cases hbb : (b == b')
    · have hne : b = !b' := by cases b <;> cases b' <;> simp_all
      rw [hne, hother, ← hne, h]
    · have heq : b = b' := eq_of_beq hbb
      rw [heq, h0] at h
      cases h

/-- Per-sender receipt tables (`echoFrom` / `readyFrom`) are write-once across `brachaStep`. -/
theorem brachaStep_recvFromPhase_mono (b : Bool) {j : P} {v : V}
    (h : st.recvFromPhase b j = some v) :
    (brachaStep dealer t st src body).nextState.recvFromPhase b j = some v := by
  rw [brachaStep_recvFromPhase_eq]
  cases b <;> cases body <;> first | exact optUpdate_mono h | exact h

/-- Any recorded `(j, v)` entry after `brachaStep` was already present or came from `src` carrying
`BrachaMsg.ofPhase b v`. -/
theorem brachaStep_recvFromPhase_eq_some (b : Bool) {j : P} {v : V}
    (h : (brachaStep dealer t st src body).nextState.recvFromPhase b j = some v) :
    st.recvFromPhase b j = some v ∨ (j = src ∧ body = .ofPhase b v) := by
  rw [brachaStep_recvFromPhase_eq] at h
  cases b <;> cases body
  · exact Or.inl h
  · exact (optUpdate_eq_some h).imp_right fun ⟨hj, hw⟩ => ⟨hj, hw ▸ rfl⟩
  · exact Or.inl h
  · exact Or.inl h
  · exact Or.inl h
  · exact (optUpdate_eq_some h).imp_right fun ⟨hj, hw⟩ => ⟨hj, hw ▸ rfl⟩

/-- Receiving `BrachaMsg.ofPhase b v` from `src` when `recvFromPhase b src = none` records
`some v`. -/
theorem brachaStep_recvFromPhase_of_none (b : Bool) {v : V}
    (h : st.recvFromPhase b src = none) :
    (brachaStep dealer t st src (.ofPhase b v)).nextState.recvFromPhase b src = some v := by
  cases b with
  | false =>
    rw [brachaStep_recvFromPhase_eq]
    dsimp only [BrachaState.recvFromPhase] at h
    simp [BrachaMsg.ofPhase, h]
  | true =>
    rw [brachaStep_recvFromPhase_eq]
    dsimp only [BrachaState.recvFromPhase] at h
    simp [BrachaMsg.ofPhase, h]

/-- Messages other than `BrachaMsg.ofPhase b v` leave `(phaseSenders b _ v).card` unchanged. -/
theorem brachaStep_phaseSenders_card_eq (b : Bool) {v : V} (h : body ≠ .ofPhase b v) :
    (phaseSenders b (brachaStep dealer t st src body).nextState v).card =
      (phaseSenders b st v).card := by
  simp only [phaseSenders, brachaStep_recvFromPhase_eq]
  cases b with
  | false =>
    cases body with
    | echo _ => exact congrArg Finset.card (filter_optUpdate_ne fun hw => h (hw ▸ rfl))
    | _ => rfl
  | true =>
    cases body with
    | ready _ => exact congrArg Finset.card (filter_optUpdate_ne fun hw => h (hw ▸ rfl))
    | _ => rfl

/-- If `sentReady = some v` after a step, either it was already `some v`, or `echoSenders` reached
`echoThreshold`, or `readySenders` reached `t + 1`. -/
theorem brachaStep_sentReady_eq_some {v : V}
    (h : (brachaStep dealer t st src body).nextState.sentReady = some v) :
    st.sentReady = some v ∨
      echoThreshold (Fintype.card P) t ≤
        (echoSenders (brachaStep dealer t st src body).nextState v).card ∨
      t + 1 ≤ (readySenders (brachaStep dealer t st src body).nextState v).card := by
  cases body with
  | initial _ =>
    dsimp only [brachaStep] at h
    split_ifs at h <;> exact Or.inl h
  | echo _ =>
    dsimp only [brachaStep] at h ⊢
    split_ifs at h with h1 h2
    · cases h
      exact Or.inr (Or.inl (by simp only [h1, h2, ↓reduceIte]; exact h2.1))
    · exact Or.inl h
    · exact Or.inl h
  | ready _ =>
    dsimp only [brachaStep] at h ⊢
    by_cases h1 : (st.readyFrom src).isNone = true
    · simp only [h1, ↓reduceIte] at h ⊢
      split_ifs at h with h2
      · cases h
        exact Or.inr (Or.inr (by simp only [h2]; exact h2.1))
      · exact Or.inl h
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      exact Or.inl h

/-- Crossing `phaseReadyThreshold` upon receiving `BrachaMsg.ofPhase b v` when `sentReady = none`
either already held beforehand or sets `sentReady = some v`. -/
theorem brachaStep_phase_sat_none (b : Bool) {v : V} (hsr : st.sentReady = none)
    (hcnt : phaseReadyThreshold (Fintype.card P) t b ≤
      (phaseSenders b (brachaStep dealer t st src (.ofPhase b v)).nextState v).card) :
    phaseReadyThreshold (Fintype.card P) t b ≤ (phaseSenders b st v).card ∨
      (brachaStep dealer t st src (.ofPhase b v)).nextState.sentReady = some v := by
  cases b with
  | false =>
    dsimp only [brachaStep, BrachaMsg.ofPhase, phaseReadyThreshold, phaseSenders,
      BrachaState.recvFromPhase] at hcnt ⊢
    by_cases h1 : (st.echoFrom src).isNone = true
    · simp only [h1, ↓reduceIte] at hcnt ⊢
      split_ifs at hcnt ⊢ with h2
      exacts [Or.inr rfl, absurd ⟨hcnt, by simp [hsr]⟩ h2]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hcnt
      exact Or.inl hcnt
  | true =>
    dsimp only [brachaStep, BrachaMsg.ofPhase, phaseReadyThreshold, phaseSenders,
      BrachaState.recvFromPhase] at hcnt ⊢
    by_cases h1 : (st.readyFrom src).isNone = true
    · simp only [h1, ↓reduceIte] at hcnt ⊢
      split_ifs at hcnt ⊢ with h2
      exacts [Or.inr rfl, absurd ⟨hcnt, by simp [hsr]⟩ h2]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hcnt
      exact Or.inl hcnt

/-- Crossing `2 * t + 1` ready senders upon receiving `.ready v` either already held beforehand or
delivers `some v`. -/
theorem brachaStep_deliver_sat {v : V}
    (hcnt : 2 * t + 1 ≤ (readySenders (brachaStep dealer t st src (.ready v)).nextState v).card) :
    2 * t + 1 ≤ (readySenders st v).card ∨
      (brachaStep dealer t st src (.ready v)).delivered = some v := by
  dsimp only [brachaStep] at hcnt ⊢
  by_cases h1 : (st.readyFrom src).isNone = true
  · simp only [h1, ↓reduceIte] at hcnt ⊢
    have hcnt' : 2 * t + 1 ≤
        (readySenders { st with readyFrom := Function.update st.readyFrom src (some v) } v).card :=
      by split_ifs at hcnt <;> exact hcnt
    exact Or.inr (by simp [hcnt'])
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hcnt
    exact Or.inl hcnt

end BrachaStepSpecs

/-! ### Exact `O(n²)` communication complexity -/

section Complexity

variable {P V : Type*} [Fintype P] [DecidableEq P]

private def sentFieldCount (F : Finset P) (field : BrachaState P V → Option V)
    (s : State P (BrachaState P V) (BrachaMsg V) V) : ℕ :=
  (Finset.univ.filter fun p => p ∉ F ∧ (field (s.proc p).state).isSome).card

private lemma sentFieldCount_congr (F : Finset P) (field : BrachaState P V → Option V)
    {s s' : State P (BrachaState P V) (BrachaMsg V) V} {dest : P}
    (hne : ∀ y ≠ dest, (s'.proc y).state = (s.proc y).state)
    (heq : (field (s'.proc dest).state).isSome = (field (s.proc dest).state).isSome) :
    sentFieldCount F field s' = sentFieldCount F field s := by
  unfold sentFieldCount
  congr 1
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hy : y = dest <;> simp [hy, heq, hne]

private lemma sentFieldCount_inc (F : Finset P) (field : BrachaState P V → Option V)
    {s s' : State P (BrachaState P V) (BrachaMsg V) V} {dest : P} (hdest : dest ∉ F)
    (hne : ∀ y ≠ dest, (s'.proc y).state = (s.proc y).state)
    (h0 : field (s.proc dest).state = none) (h1 : (field (s'.proc dest).state).isSome = true) :
    sentFieldCount F field s' = sentFieldCount F field s + 1 := by
  have heq : (Finset.univ.filter fun y => y ∉ F ∧ (field (s'.proc y).state).isSome = true) =
      insert dest (Finset.univ.filter fun y => y ∉ F ∧ (field (s.proc y).state).isSome = true) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hy : y = dest <;> simp [hy, hdest, h1, hne]
  unfold sentFieldCount
  rw [heq, Finset.card_insert_of_notMem]
  simp [h0]

private lemma brachaStep_sent_telescopes [DecidableEq V] (dealer : P) (t : ℕ) (F : Finset P)
    (s : State P (BrachaState P V) (BrachaMsg V) V) (src dest : P) (hdest : dest ∉ F)
    (body : BrachaMsg V) (msgsBase : Multiset (Envelope P (BrachaMsg V))) :
    let s' := (brachaProtocol P V dealer t).recvCore src dest body msgsBase s
    (brachaStep dealer t (s.proc dest).state src body).outgoing.card +
      Fintype.card P * (sentFieldCount F BrachaState.sentEcho s +
        sentFieldCount F BrachaState.sentReady s) =
      Fintype.card P * (sentFieldCount F BrachaState.sentEcho s' +
        sentFieldCount F BrachaState.sentReady s') := by
  intro s'
  have hne : ∀ y ≠ dest, (s'.proc y).state = (s.proc y).state := fun y hy => by
    simp [s', Protocol.recvCore, hy]
  have hst : (s'.proc dest).state =
      (brachaStep dealer t (s.proc dest).state src body).nextState := by
    simp [s', Protocol.recvCore, Protocol.updateProc, brachaProtocol]
  rcases brachaStep_outgoing_spec (dealer := dealer) (t := t) (st := (s.proc dest).state)
      (src := src) (body := body) with
    ⟨ho, hsame⟩ | ⟨b, _, ho, h0, h1, hother⟩
  · have hE : (brachaStep dealer t (s.proc dest).state src body).nextState.sentEcho =
        (s.proc dest).state.sentEcho := hsame false
    have hR : (brachaStep dealer t (s.proc dest).state src body).nextState.sentReady =
        (s.proc dest).state.sentReady := hsame true
    rw [ho, Multiset.card_zero, zero_add,
      sentFieldCount_congr F BrachaState.sentEcho hne (by rw [hst, hE]),
      sentFieldCount_congr F BrachaState.sentReady hne (by rw [hst, hR])]
  · cases b with
    | false =>
      simp only [Bool.not_false, BrachaState.sentPhase] at h0 h1 hother
      rw [ho, card_broadcastAll,
        sentFieldCount_inc F BrachaState.sentEcho hdest hne h0 (by rw [hst, h1]; rfl),
        sentFieldCount_congr F BrachaState.sentReady hne (by rw [hst, hother]),
        Nat.add_right_comm, Nat.mul_succ, Nat.add_comm]
    | true =>
      simp only [Bool.not_true, BrachaState.sentPhase] at h0 h1 hother
      rw [ho, card_broadcastAll,
        sentFieldCount_congr F BrachaState.sentEcho hne (by rw [hst, hother]),
        sentFieldCount_inc F BrachaState.sentReady hdest hne h0 (by rw [hst, h1]; rfl),
        ← Nat.add_assoc, Nat.mul_succ, Nat.add_comm]

private lemma brachaTraceSent_eq [DecidableEq V] {dealer : P} {t : ℕ} {F : Finset P}
    {s₀ s₁ : State P (BrachaState P V) (BrachaMsg V) V} {xl : List (Action P (BrachaMsg V))}
    (hmtr : ((brachaProtocol P V dealer t).lts F).MTr s₀ xl s₁) :
    (brachaProtocol P V dealer t).traceSent s₀ xl +
        Fintype.card P * (sentFieldCount F BrachaState.sentEcho s₀ +
          sentFieldCount F BrachaState.sentReady s₀) =
      Fintype.card P * (sentFieldCount F BrachaState.sentEcho s₁ +
        sentFieldCount F BrachaState.sentReady s₁) := by
  induction hmtr with
  | refl => simp [Protocol.traceSent]
  | @stepL s a s' xl' s₁ htr _ ih =>
    cases a with
    | deliver _ | byzRecv _ _ _ =>
      obtain ⟨_, hdest, rfl⟩ := htr
      simp only [Protocol.traceSent, brachaProtocol]
      rw [Nat.add_right_comm, brachaStep_sent_telescopes dealer t F s _ _ hdest, Nat.add_comm]
      exact ih
    | stutter =>
      obtain rfl := htr
      exact ih

end Complexity

/-- **Exact message-complexity bound** for the streamlined `brachaProtocol`: across **any** finite
execution trace `xl` (independent of trace length, fault threshold `t`, or Byzantine flooding),
correct processes emit at most `n + 2 * (n - F.card) * n` authentic envelopes in total
(`initial` + `echo` + `ready`). -/
theorem brachaSentInTrace_le {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    (dealer : P) (t : ℕ) (F : Finset P) (input : Option V)
    {s : State P (BrachaState P V) (BrachaMsg V) V} {xl : List (Action P (BrachaMsg V))}
    (hmtr : ((brachaProtocol P V dealer t).lts F).MTr
      ((brachaProtocol P V dealer t).start F input) xl s) :
    (brachaProtocol P V dealer t).sentInTrace F input xl ≤
      Fintype.card P + 2 * (Fintype.card P - F.card) * Fintype.card P := by
  have hinit_card : ((brachaProtocol P V dealer t).start F input).msgs.card ≤ Fintype.card P := by
    have hbind : ((brachaProtocol P V dealer t).start F input).msgs.card =
        Finset.univ.sum fun p =>
          (if p ∈ F then (0 : Multiset (Envelope P (BrachaMsg V)))
            else ((brachaProtocol P V dealer t).initSend input p).map (tagSender p)).card := by
      simp [Protocol.start, Multiset.card_bind]
    rw [hbind, Finset.sum_eq_single dealer
      (fun p _ hp => by simp [Protocol.initSend, brachaProtocol, hp])
      (fun h => absurd (Finset.mem_univ dealer) h)]
    by_cases hd : dealer ∈ F
    · simp [hd]
    · cases input <;> simp [hd, Protocol.initSend, brachaProtocol]
  have h0 : ∀ field, field (brachaInit P V) = none →
      sentFieldCount F field ((brachaProtocol P V dealer t).start F input) = 0 := fun field hf => by
    simp [sentFieldCount, Protocol.start, Protocol.initState, brachaProtocol, hf]
  have hsum := brachaTraceSent_eq hmtr
  rw [h0 _ rfl, h0 _ rfl, add_zero, mul_zero, add_zero] at hsum
  have hbound (field) : sentFieldCount F field s ≤ Fintype.card P - F.card :=
    (Finset.card_le_card (t := Fᶜ) fun _ hp =>
      Finset.mem_compl.mpr (Finset.mem_filter.mp hp).2.1).trans (by finset_card)
  have hmul : Fintype.card P * (sentFieldCount F BrachaState.sentEcho s +
      sentFieldCount F BrachaState.sentReady s) ≤ 2 * (Fintype.card P - F.card) * Fintype.card P :=
    Nat.mul_comm (2 * (Fintype.card P - F.card)) _ ▸ Nat.mul_le_mul_left _
      (by
        have := hbound BrachaState.sentEcho
        have := hbound BrachaState.sentReady
        omega)
  simpa [Protocol.sentInTrace, hsum] using Nat.add_le_add hinit_card hmul

end Cslib.Distributed.AsyncByzantine
