/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.CausalBroadcast.TotalOrder.Model

/-!
# Zero-Fault Deterministic Sequencer Total-Order Broadcast (`f = 0`)

This module constructs `zeroFaultTotalOrderAlg leader`, a deterministic fixed-sequencer algorithm
on `TotalOrderBroadcastAlg` decoupled from `Cslib.FLP`, and proves that it satisfies
`SolvesTotalOrderBroadcast 0` (`zeroFaultTotalOrderAlg_solves`).

1. Upon receiving initial input `Sum.inl v` at `p`, `p` sends `SeqMsg.propose ⟨p, v⟩` to `leader`.
2. Upon receiving `SeqMsg.propose item` at `leader`, `leader` assigns `slot := st.nextSlot`,
   increments `nextSlot`, and sends `SeqMsg.ordered slot item` to every `q : P`.
3. Upon receiving `SeqMsg.ordered slot item` at `q`, `q` buffers `⟨slot, item⟩` and drains all
   consecutive available slots starting at `st.nextDeliver`.

## Main definitions

* `Cslib.Distributed.CausalBroadcast.SlotEntry`,
  `Cslib.Distributed.CausalBroadcast.DrainResult`,
  `Cslib.Distributed.CausalBroadcast.SeqMsg`,
  `Cslib.Distributed.CausalBroadcast.SeqState`: sequencer message and local state types.
* `Cslib.Distributed.CausalBroadcast.lookupSlot`,
  `Cslib.Distributed.CausalBroadcast.drainConsecutive`: consecutive-slot reorder buffer operations.
* `Cslib.Distributed.CausalBroadcast.zeroFaultTotalOrderAlg`: deterministic fixed-sequencer
  one-shot algorithm solving `0`-fault `SolvesTotalOrderBroadcast`.

## Main results

* `Cslib.Distributed.CausalBroadcast.zeroFaultTotalOrderAlg_solves`: `zeroFaultTotalOrderAlg`
  satisfies `SolvesTotalOrderBroadcast 0` on any finite process set `P`.
-/

public section

namespace Cslib.Distributed.CausalBroadcast

open Cslib Cslib.ωSequence Multiset Set

section ZeroFaultSequencer

/-- Entry in a process's sequencer reorder buffer pairing sequence `slot` with `item`. -/
@[ext]
structure SlotEntry (P V : Type*) where
  /-- Assigned sequence number. -/
  slot : ℕ
  /-- Broadcast message assigned to `slot`. -/
  item : BcastMsg P V
  deriving @[expose] DecidableEq

/-- Result of draining consecutive available slots from a sequencer reorder buffer. -/
@[ext]
structure DrainResult (P V : Type*) where
  /-- Updated next-undelivered slot index. -/
  nextDeliver : ℕ
  /-- Broadcast messages newly drained in slot order. -/
  delivered : List (BcastMsg P V)
  deriving @[expose] DecidableEq

/-- Protocol message type of `zeroFaultTotalOrderAlg`: processes send `propose item` to the fixed
`leader`, and `leader` broadcasts `ordered slot item` to all processes. -/
inductive SeqMsg (P V : Type*) where
  /-- Process proposes its initial `BcastMsg` to `leader`. -/
  | propose (item : BcastMsg P V)
  /-- Sequencer `leader` assigns `slot` to `item` and broadcasts it to all processes. -/
  | ordered (slot : ℕ) (item : BcastMsg P V)
  deriving @[expose] DecidableEq

/-- Local state of each process in `zeroFaultTotalOrderAlg`. -/
@[ext]
structure SeqState (P V : Type*) where
  /-- Next sequence number to be assigned by `leader` (unused at non-leaders). -/
  nextSlot : ℕ
  /-- Next consecutive slot index this process is waiting to deliver. -/
  nextDeliver : ℕ
  /-- Buffer of received `SlotEntry` records from `leader`. -/
  buf : List (SlotEntry P V)
  deriving @[expose] DecidableEq

/-- Look up the first item assigned to `slot` in `buf`. -/
@[expose]
def lookupSlot {P V : Type*} : ℕ → List (SlotEntry P V) → Option (BcastMsg P V)
  | _, [] => none
  | slot, entry :: rest =>
    if entry.slot = slot then some entry.item else lookupSlot slot rest

/-- Drain consecutive slots `k, k + 1, …` available in `buf` for up to `fuel` steps. -/
@[expose]
def drainConsecutive {P V : Type*} : ℕ → ℕ → List (SlotEntry P V) → DrainResult P V
  | k, 0, _ => ⟨k, []⟩
  | k, fuel + 1, buf =>
    match lookupSlot k buf with
    | none => ⟨k, []⟩
    | some item =>
      let res := drainConsecutive (k + 1) fuel buf
      ⟨res.nextDeliver, item :: res.delivered⟩

/-- One-shot deterministic `0`-fault fixed-sequencer algorithm (`leader : P`) on
`TotalOrderBroadcastAlg` (toward #7297):
1. Upon receiving initial input `Sum.inl v` at `p`, `p` sends `SeqMsg.propose ⟨p, v⟩` to `leader`.
2. Upon receiving `SeqMsg.propose item` at `leader`, `leader` assigns `slot := st.nextSlot`,
   increments `nextSlot`, and sends `SeqMsg.ordered slot item` to every `q : P`.
3. Upon receiving `SeqMsg.ordered slot item` at `q`, `q` buffers `⟨slot, item⟩` and delivers all
   consecutive available slots starting at `st.nextDeliver`. -/
@[expose]
def zeroFaultTotalOrderAlg {P V : Type*} [Fintype P] [DecidableEq P] (leader : P) :
    TotalOrderBroadcastAlg P (SeqMsg P V) (SeqState P V) V where
  init _ := ⟨0, 0, []⟩
  next e st := match e.evt with
    | Sum.inl _ => st
    | Sum.inr (.propose _) =>
      if e.dest = leader then ⟨st.nextSlot + 1, st.nextDeliver, st.buf⟩ else st
    | Sum.inr (.ordered slot item) =>
      let buf' : List (SlotEntry P V) := ⟨slot, item⟩ :: st.buf
      let res := drainConsecutive st.nextDeliver (buf'.length + 1) buf'
      ⟨st.nextSlot, res.nextDeliver, buf'⟩
  send e st := match e.evt with
    | Sum.inl v => {⟨leader, .propose ⟨e.dest, v⟩⟩}
    | Sum.inr (.propose item) =>
      if e.dest = leader then
        Finset.univ.val.map (fun q => ⟨q, .ordered st.nextSlot item⟩)
      else 0
    | Sum.inr (.ordered _ _) => 0
  deliver e st := match e.evt with
    | Sum.inl _ => []
    | Sum.inr (.propose _) => []
    | Sum.inr (.ordered slot item) =>
      let buf' : List (SlotEntry P V) := ⟨slot, item⟩ :: st.buf
      (drainConsecutive st.nextDeliver (buf'.length + 1) buf').delivered

/-! ### Reorder-buffer drain lemmas -/

private theorem mem_of_lookupSlot_eq_some {P V : Type*} {slot : ℕ} {item : BcastMsg P V}
    {buf : List (SlotEntry P V)} (hl : lookupSlot slot buf = some item) :
    ⟨slot, item⟩ ∈ buf := by
  induction buf with
  | nil => simp [lookupSlot] at hl
  | cons hd tl ih =>
    simp only [lookupSlot] at hl
    by_cases hs : hd.slot = slot
    · simp only [hs, ↓reduceIte, Option.some.injEq] at hl
      cases hd
      cases hs
      cases hl
      exact List.mem_cons_self
    · simp only [hs, ↓reduceIte] at hl
      exact List.mem_cons_of_mem _ (ih hl)

private theorem drainConsecutive_spec {P V : Type*} {log : List (BcastMsg P V)}
    {buf : List (SlotEntry P V)}
    (hbuf : ∀ entry ∈ buf, ∃ h : entry.slot < log.length, log[entry.slot] = entry.item) :
    ∀ k fuel, k ≤ log.length →
      let res := drainConsecutive k fuel buf
      res.nextDeliver ≤ log.length ∧
      log.take k ++ res.delivered = log.take res.nextDeliver ∧
      (lookupSlot res.nextDeliver buf = none ∨
        (res.nextDeliver = k + fuel ∧
          ∀ j, k ≤ j → j < k + fuel → (lookupSlot j buf).isSome)) := by
  intro k fuel hkle
  induction fuel generalizing k with
  | zero =>
    refine ⟨hkle, by simp [drainConsecutive], Or.inr ⟨by simp [drainConsecutive], ?_⟩⟩
    intro j hkj hjlt
    omega
  | succ fuel ih =>
    simp only [drainConsecutive]
    cases hl : lookupSlot k buf with
    | none =>
      exact ⟨hkle, by simp, Or.inl hl⟩
    | some item =>
      simp only
      obtain ⟨hk_lt, hlog_k⟩ : ∃ h : k < log.length, log[k] = item :=
        hbuf _ (mem_of_lookupSlot_eq_some hl)
      obtain ⟨hle', htake', hstop'⟩ := ih (k + 1) (by omega)
      refine ⟨hle', ?_, ?_⟩
      · have htake_succ : log.take (k + 1) = log.take k ++ [item] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hk_lt, Option.toList_some, hlog_k]
        calc log.take k ++ item :: (drainConsecutive (k + 1) fuel buf).delivered
            = (log.take k ++ [item]) ++ (drainConsecutive (k + 1) fuel buf).delivered := by simp
          _ = log.take (k + 1) ++ (drainConsecutive (k + 1) fuel buf).delivered := by
              rw [← htake_succ]
          _ = log.take (drainConsecutive (k + 1) fuel buf).nextDeliver := htake'
      · rcases hstop' with hnone | ⟨heq, hall⟩
        · exact Or.inl hnone
        · refine Or.inr ⟨by omega, fun j hkj hjlt => ?_⟩
          by_cases hjk : j = k
          · subst hjk
            simp [hl]
          · exact hall j (by omega) (by omega)

private theorem drainConsecutive_stops_none {P V : Type*} {log : List (BcastMsg P V)}
    {buf : List (SlotEntry P V)}
    (hbuf : ∀ entry ∈ buf, ∃ h : entry.slot < log.length, log[entry.slot] = entry.item)
    {k : ℕ} (hkle : k ≤ log.length) :
    lookupSlot (drainConsecutive k (buf.length + 1) buf).nextDeliver buf = none := by
  obtain ⟨_, _, hstop⟩ := drainConsecutive_spec hbuf k (buf.length + 1) hkle
  rcases hstop with hnone | ⟨_, hall⟩
  · exact hnone
  · exfalso
    let rng := (List.range (buf.length + 1)).map (fun i => k + i)
    have hnodup_rng : rng.Nodup :=
      List.Nodup.map (fun x y (h : k + x = k + y) => by omega) List.nodup_range
    have hsub : rng.toFinset ⊆ (buf.map SlotEntry.slot).toFinset := by
      intro j hj
      rw [List.mem_toFinset] at hj ⊢
      simp only [rng, List.mem_map, List.mem_range] at hj
      obtain ⟨i, hi, rfl⟩ := hj
      obtain ⟨item, hl⟩ := Option.isSome_iff_exists.mp (hall (k + i) (by omega) (by omega))
      exact List.mem_map.mpr ⟨⟨k + i, item⟩, mem_of_lookupSlot_eq_some hl, rfl⟩
    have hcard_le := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnodup_rng] at hcard_le
    have hlen_rng : rng.length = buf.length + 1 := by simp [rng]
    have hcard_buf : (buf.map SlotEntry.slot).toFinset.card ≤ buf.length := by
      simpa using List.toFinset_card_le (buf.map SlotEntry.slot)
    omega

private theorem lookupSlot_isSome_of_mem {P V : Type*} {slot : ℕ} {item : BcastMsg P V}
    {buf : List (SlotEntry P V)} (hmem : ⟨slot, item⟩ ∈ buf) :
    (lookupSlot slot buf).isSome := by
  induction buf with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [lookupSlot]
    by_cases hs : hd.slot = slot
    · simp [hs]
    · simp only [hs, ↓reduceIte]
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact absurd rfl hs
      · exact ih htl

/-! ### Sequencer invariant and shadow log -/

/-- Global inductive invariant for `zeroFaultTotalOrderAlg leader` on input assignment `inp`,
relating a reachable global state `s` to the sequencer's shadow sequence log `log`. -/
private structure SeqInv {P V : Type*} [DecidableEq P] [DecidableEq V]
    (leader : P) (inp : P → V)
    (s : BcastState P (SeqMsg P V) (SeqState P V) V)
    (log : List (BcastMsg P V)) : Prop where
  /-- The sequencer's assigned log contains no duplicate broadcast messages. -/
  log_nodup : log.Nodup
  /-- Every assigned message in `log` carries the initial input of its sender. -/
  log_wf : ∀ item ∈ log, item = ⟨item.sender, inp item.sender⟩
  /-- The sequencer's `nextSlot` counter equals `log.length`. -/
  nextSlot_eq : (s.proc leader).state.nextSlot = log.length
  /-- Each process `p`'s single message resides in exactly one of: its initial input trigger, a
  pending `propose` to `leader`, or the assigned shadow `log`. -/
  msg_conservation : ∀ p : P,
    Multiset.count ⟨p, Sum.inl (inp p)⟩ s.msgs +
      Multiset.count ⟨leader, Sum.inr (.propose ⟨p, inp p⟩)⟩ s.msgs +
      (if ⟨p, inp p⟩ ∈ log then 1 else 0) = 1
  /-- Every in-flight event is an initial trigger, a `propose` addressed to `leader`, or a valid
  `ordered` assignment matching `log`. -/
  msgs_wf : ∀ e ∈ s.msgs,
    (∃ p, e = ⟨p, Sum.inl (inp p)⟩) ∨
    (∃ p, e = ⟨leader, Sum.inr (.propose ⟨p, inp p⟩)⟩) ∨
    (∃ q slot item, e = ⟨q, Sum.inr (.ordered slot item)⟩ ∧
      ∃ h : slot < log.length, log[slot] = item)
  /-- Every reorder-buffer entry at every process agrees with `log`. -/
  buf_wf : ∀ q, ∀ entry ∈ (s.proc q).state.buf,
    ∃ h : entry.slot < log.length, log[entry.slot] = entry.item
  /-- Each process's `nextDeliver` slot index does not exceed `log.length`. -/
  nextDeliver_le : ∀ q, (s.proc q).state.nextDeliver ≤ log.length
  /-- Each process's delivery log equals the drained prefix `log.take nextDeliver`. -/
  delivered_eq : ∀ q, (s.proc q).delivered = log.take (s.proc q).state.nextDeliver

/-- Advance the sequencer shadow log across one action: append `item` when `leader` processes a
`propose item` event, and leave `log` unchanged on all other events and stuttering steps. -/
private def seqStepLog {P V : Type*} [DecidableEq P] (leader : P)
    (log : List (BcastMsg P V)) : BcastAction P (SeqMsg P V) V → List (BcastMsg P V)
  | some ⟨dest, Sum.inr (.propose item)⟩ =>
    if dest = leader then log ++ [item] else log
  | _ => log

/-- Shadow sequence log accumulated after the first `k` actions of an infinite schedule `xs`. -/
private def seqRunLog {P V : Type*} [DecidableEq P] (leader : P)
    (xs : ωSequence (BcastAction P (SeqMsg P V) V)) : ℕ → List (BcastMsg P V) :=
  Nat.rec [] (fun k acc => seqStepLog leader acc (xs k))

/-- Dichotomy for `seqStepLog`: each action either leaves `log` unchanged or is a `propose`
delivered to `leader` that appends `propItem`. -/
private theorem seqStepLog_cases {P V : Type*} [DecidableEq P] (leader : P)
    (log : List (BcastMsg P V)) (act : BcastAction P (SeqMsg P V) V) :
    seqStepLog leader log act = log ∨
      ∃ propItem, act = some ⟨leader, Sum.inr (.propose propItem)⟩ ∧
        seqStepLog leader log act = log ++ [propItem] := by
  rcases act with _ | ⟨dest, _ | (propItem | _)⟩
  · exact Or.inl rfl
  · exact Or.inl rfl
  · by_cases hdl : dest = leader
    · exact Or.inr ⟨propItem, hdl ▸ rfl, by simp [seqStepLog, hdl]⟩
    · exact Or.inl (by simp [seqStepLog, hdl])
  · exact Or.inl rfl

/-- The shadow sequence log grows only by appending along a schedule `xs`. -/
private theorem seqRunLog_prefix {P V : Type*} [DecidableEq P] (leader : P)
    (xs : ωSequence (BcastAction P (SeqMsg P V) V)) {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    seqRunLog leader xs k₁ <+: seqRunLog leader xs k₂ := by
  induction k₂, hle using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ m _ ih =>
    refine ih.trans ?_
    change seqRunLog leader xs m <+: seqStepLog leader (seqRunLog leader xs m) (xs m)
    rcases seqStepLog_cases leader (seqRunLog leader xs m) (xs m) with heq | ⟨_, _, heq⟩
    · rw [heq]
    · rw [heq]
      exact List.prefix_append _ _

/-- Base case: `SeqInv` holds in the initial configuration `start inp` with an empty shadow log. -/
private theorem seqInv_start {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    (leader : P) (inp : P → V) :
    SeqInv leader inp ((zeroFaultTotalOrderAlg (V := V) leader).start inp) [] where
  log_nodup := List.nodup_nil
  log_wf := by simp
  nextSlot_eq := rfl
  msg_conservation p := by
    have hcnt1 :
        Multiset.count ⟨p, Sum.inl (inp p)⟩
          ((zeroFaultTotalOrderAlg (V := V) leader).start inp).msgs = 1 := by
      simp only [TotalOrderBroadcastAlg.start]
      rw [Multiset.count_map_eq_count'
        (fun q : P => (⟨q, Sum.inl (inp q)⟩ : BcastEvent P (SeqMsg P V) V))
        Finset.univ.val (fun a b h => (BcastEvent.mk.inj h).1) p]
      exact Multiset.count_eq_one_of_mem Finset.univ.nodup
        (Finset.mem_def.mp (Finset.mem_univ p))
    have hcnt2 :
        Multiset.count ⟨leader, Sum.inr (.propose ⟨p, inp p⟩)⟩
          ((zeroFaultTotalOrderAlg (V := V) leader).start inp).msgs = 0 :=
      Multiset.count_eq_zero.mpr (by simp [TotalOrderBroadcastAlg.start])
    simp [hcnt1, hcnt2]
  msgs_wf e he := by
    simp only [TotalOrderBroadcastAlg.start, Multiset.mem_map] at he
    obtain ⟨p, _, rfl⟩ := he
    exact Or.inl ⟨p, rfl⟩
  buf_wf q entry hmem := by simp [TotalOrderBroadcastAlg.start, zeroFaultTotalOrderAlg] at hmem
  nextDeliver_le q := by simp [TotalOrderBroadcastAlg.start, zeroFaultTotalOrderAlg]
  delivered_eq q := by simp [TotalOrderBroadcastAlg.start, zeroFaultTotalOrderAlg]

/-! ### Per-action preservation of `SeqInv` -/

/-- Preservation of `SeqInv` when process `p₀` receives its initial input trigger `Sum.inl (inp p₀)`
and sends `propose ⟨p₀, inp p₀⟩` to `leader`. -/
private theorem seqInv_step_initInput {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {leader p₀ : P} {inp : P → V} {s : BcastState P (SeqMsg P V) (SeqState P V) V}
    {log : List (BcastMsg P V)} (hinv : SeqInv leader inp s log)
    (he_mem : ⟨p₀, Sum.inl (inp p₀)⟩ ∈ s.msgs) :
    SeqInv leader inp
      ((zeroFaultTotalOrderAlg (V := V) leader).recvEvent ⟨p₀, Sum.inl (inp p₀)⟩ s) log := by
  have hproc : ((zeroFaultTotalOrderAlg (V := V) leader).recvEvent
      ⟨p₀, Sum.inl (inp p₀)⟩ s).proc = s.proc := by
    funext q
    by_cases hq : q = p₀ <;>
      simp [zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent, hq]
  exact
    { log_nodup := hinv.log_nodup
      log_wf := hinv.log_wf
      nextSlot_eq := hproc ▸ hinv.nextSlot_eq
      msg_conservation := fun p => by
        have hc := hinv.msg_conservation p
        have hpos := Multiset.count_pos.mpr he_mem
        simp only [zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent,
          Multiset.map_singleton, Multiset.count_add, Multiset.count_singleton]
        by_cases hpp₀ : p = p₀
        · subst hpp₀
          rw [Multiset.count_erase_self, Multiset.count_erase_of_ne (by simp)]
          simp
          omega
        · rw [Multiset.count_erase_of_ne (by simp [hpp₀]), Multiset.count_erase_of_ne (by simp)]
          simp [hpp₀]
          omega
      msgs_wf := fun e' he' => by
        simp only [zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent,
          Multiset.map_singleton, Multiset.mem_add, Multiset.mem_singleton] at he'
        rcases he' with he' | rfl
        · exact hinv.msgs_wf e' (Multiset.mem_of_mem_erase he')
        · exact Or.inr (Or.inl ⟨p₀, rfl⟩)
      buf_wf := hproc ▸ hinv.buf_wf
      nextDeliver_le := hproc ▸ hinv.nextDeliver_le
      delivered_eq := hproc ▸ hinv.delivered_eq }

/-- Preservation of `SeqInv` when `leader` receives `propose ⟨p₀, inp p₀⟩`, assigns it the next
sequence slot, broadcasts `.ordered` to every process, and appends it to the shadow log. -/
private theorem seqInv_step_propose {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {leader p₀ : P} {inp : P → V} {s : BcastState P (SeqMsg P V) (SeqState P V) V}
    {log : List (BcastMsg P V)} (hinv : SeqInv leader inp s log)
    (he_mem : ⟨leader, Sum.inr (.propose ⟨p₀, inp p₀⟩)⟩ ∈ s.msgs) :
    SeqInv leader inp
      ((zeroFaultTotalOrderAlg (V := V) leader).recvEvent
        ⟨leader, Sum.inr (.propose ⟨p₀, inp p₀⟩)⟩ s)
      (log ++ [⟨p₀, inp p₀⟩]) := by
  let newItem : BcastMsg P V := ⟨p₀, inp p₀⟩
  have hnot_in_log : newItem ∉ log := by
    intro hin
    have hc := hinv.msg_conservation p₀
    have hpos : Multiset.count ⟨leader, Sum.inr (.propose newItem)⟩ s.msgs ≥ 1 :=
      Multiset.count_pos.mpr he_mem
    simp only [newItem, hin, ↓reduceIte] at hc hpos
    omega
  have hlog_ext : ∀ {sl : ℕ} {it : BcastMsg P V},
      (∃ h : sl < log.length, log[sl] = it) →
      ∃ h : sl < (log ++ [newItem]).length, (log ++ [newItem])[sl] = it := fun ⟨hsl, hit⟩ =>
    ⟨by simp only [List.length_append, List.length_singleton]; omega,
      by simpa [List.getElem_append_left hsl] using hit⟩
  refine
    { log_nodup := by
        rw [List.nodup_append]
        refine ⟨hinv.log_nodup, List.nodup_singleton newItem, fun a ha b hb hab => ?_⟩
        simp only [List.mem_singleton] at hb
        rw [hab, hb] at ha
        exact hnot_in_log ha
      log_wf := fun it hit => by
        rcases List.mem_append.mp hit with hit | hit
        · exact hinv.log_wf it hit
        · simp only [List.mem_singleton] at hit
          subst hit
          rfl
      nextSlot_eq := by
        simp [zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent, hinv.nextSlot_eq]
      msg_conservation := fun p => by
        have hc := hinv.msg_conservation p
        have hpos := Multiset.count_pos.mpr he_mem
        simp only [zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent, ↓reduceIte,
          Multiset.map_map, Function.comp_def, Multiset.count_add]
        rw [Multiset.count_eq_zero_of_notMem (s := Multiset.map _ _) (by simp),
          Multiset.count_eq_zero_of_notMem (s := Multiset.map _ _) (by simp)]
        by_cases hpp₀ : p = p₀
        · subst hpp₀
          rw [Multiset.count_erase_self, Multiset.count_erase_of_ne (by simp)]
          simp only [newItem, hnot_in_log, ↓reduceIte] at hc
          simp only [List.mem_append, List.mem_singleton, or_true, ↓reduceIte]
          omega
        · rw [Multiset.count_erase_of_ne (by simp),
            Multiset.count_erase_of_ne (by simp [hpp₀])]
          simpa [hpp₀] using hc
      msgs_wf := fun e' he' => by
        simp only [zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent, ↓reduceIte,
          Multiset.map_map, Function.comp_def, Multiset.mem_add, Multiset.mem_map] at he'
        rcases he' with he' | ⟨q, _, rfl⟩
        · rcases hinv.msgs_wf e' (Multiset.mem_of_mem_erase he') with
            h1 | h2 | ⟨q, sl, it, rfl, hslot⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr ⟨q, sl, it, rfl, hlog_ext hslot⟩)
        · refine Or.inr (Or.inr ⟨q, (s.proc leader).state.nextSlot, newItem, rfl, ?_, ?_⟩)
          · simp [hinv.nextSlot_eq]
          · simp [newItem, hinv.nextSlot_eq]
      buf_wf := fun q entry hmem => by
        by_cases hq : q = leader <;>
          simp only [zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent, hq,
            ↓reduceIte] at hmem <;>
          exact hlog_ext (hinv.buf_wf _ entry hmem)
      nextDeliver_le := fun q => by
        have hnd := hinv.nextDeliver_le q
        by_cases hq : q = leader <;>
          simp only [zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent,
            List.length_append, List.length_singleton, hq, ↓reduceIte] <;>
          (try subst hq) <;> omega
      delivered_eq := fun q => by
        by_cases hq : q = leader <;>
          simp only [zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent, List.append_nil,
            hq, ↓reduceIte] <;>
          (try subst hq) <;>
          exact (hinv.delivered_eq _).trans
            (List.take_append_of_le_length (hinv.nextDeliver_le _)).symm }

/-- Preservation of `SeqInv` when process `q₀` receives `ordered slot item`, buffers it, and drains
consecutive available slots from `q₀.buf`. -/
private theorem seqInv_step_ordered {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {leader q₀ : P} {inp : P → V} {s : BcastState P (SeqMsg P V) (SeqState P V) V}
    {log : List (BcastMsg P V)} {slot : ℕ} {item : BcastMsg P V}
    (hinv : SeqInv leader inp s log) (hslot : slot < log.length) (hlog : log[slot] = item) :
    SeqInv leader inp
      ((zeroFaultTotalOrderAlg (V := V) leader).recvEvent
        ⟨q₀, Sum.inr (.ordered slot item)⟩ s) log := by
  let buf' : List (SlotEntry P V) := ⟨slot, item⟩ :: (s.proc q₀).state.buf
  have hbuf'_wf :
      ∀ entry ∈ buf', ∃ h : entry.slot < log.length, log[entry.slot] = entry.item := by
    intro entry hmem
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact ⟨hslot, hlog⟩
    · exact hinv.buf_wf q₀ entry htl
  obtain ⟨hres_le, hres_take, _⟩ :=
    drainConsecutive_spec hbuf'_wf (s.proc q₀).state.nextDeliver (buf'.length + 1)
      (hinv.nextDeliver_le q₀)
  refine
    { log_nodup := hinv.log_nodup
      log_wf := hinv.log_wf
      nextSlot_eq := by
        by_cases h : leader = q₀ <;>
          simpa [zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent, h]
            using hinv.nextSlot_eq
      msg_conservation := fun p => by
        simp only [zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent,
          Multiset.map_zero, add_zero]
        have hne1 : (⟨p, Sum.inl (inp p)⟩ : BcastEvent P (SeqMsg P V) V) ≠
            ⟨q₀, Sum.inr (.ordered slot item)⟩ := by simp
        have hne2 : (⟨leader, Sum.inr (.propose ⟨p, inp p⟩)⟩ : BcastEvent P (SeqMsg P V) V) ≠
            ⟨q₀, Sum.inr (.ordered slot item)⟩ := by simp
        rw [Multiset.count_erase_of_ne hne1, Multiset.count_erase_of_ne hne2]
        exact hinv.msg_conservation p
      msgs_wf := fun e' he' => by
        simp only [zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent,
          Multiset.map_zero, add_zero] at he'
        exact hinv.msgs_wf e' (Multiset.mem_of_mem_erase he')
      buf_wf := fun q entry hmem => by
        rcases eq_or_ne q q₀ with rfl | hqq₀
        · simp only [zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent,
            ↓reduceIte] at hmem
          exact hbuf'_wf entry hmem
        · simp only [zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent, hqq₀,
            ↓reduceIte] at hmem
          exact hinv.buf_wf q entry hmem
      nextDeliver_le := fun q => by
        rcases eq_or_ne q q₀ with rfl | hqq₀
        · simp only [zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent, ↓reduceIte]
          exact hres_le
        · simp only [zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent, hqq₀, ↓reduceIte]
          exact hinv.nextDeliver_le q
      delivered_eq := fun q => by
        rcases eq_or_ne q q₀ with rfl | hqq₀
        · simp only [zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent, ↓reduceIte]
          exact (hinv.delivered_eq q) ▸ hres_take
        · simp only [zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent, hqq₀, ↓reduceIte]
          exact hinv.delivered_eq q }

/-- Single-step preservation of `SeqInv` along any transition of `zeroFaultTotalOrderAlg leader`. -/
private theorem seqInv_step {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {leader : P} {inp : P → V} {s s' : BcastState P (SeqMsg P V) (SeqState P V) V}
    {act : BcastAction P (SeqMsg P V) V} {log : List (BcastMsg P V)}
    (hinv : SeqInv leader inp s log)
    (htr : (zeroFaultTotalOrderAlg (V := V) leader).lts.Tr s act s') :
    SeqInv leader inp s' (seqStepLog leader log act) := by
  cases act with
  | none =>
    simp only [TotalOrderBroadcastAlg.lts] at htr
    subst htr
    exact hinv
  | some e =>
    rcases htr with ⟨he_mem, rfl⟩
    rcases hinv.msgs_wf e he_mem with
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl, hslot_lt, hlog_s⟩
    · exact seqInv_step_initInput hinv he_mem
    · simpa [seqStepLog] using seqInv_step_propose hinv he_mem
    · exact seqInv_step_ordered hinv hslot_lt hlog_s

/-- `SeqInv` holds at every step `k` of an infinite execution starting at `start inp`. -/
private theorem seqInv_runLog {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {leader : P} {inp : P → V}
    {ss : ωSequence (BcastState P (SeqMsg P V) (SeqState P V) V)}
    {xs : ωSequence (BcastAction P (SeqMsg P V) V)}
    (hs0 : ss 0 = (zeroFaultTotalOrderAlg (V := V) leader).start inp)
    (he : (zeroFaultTotalOrderAlg (V := V) leader).lts.OmegaExecution ss xs) (k : ℕ) :
    SeqInv leader inp (ss k) (seqRunLog leader xs k) := by
  induction k with
  | zero => simpa [seqRunLog, ← hs0] using seqInv_start leader inp
  | succ k ih => exact seqInv_step ih (he k)

/-! ### Fairness, buffer monotonicity, and eventual slot delivery -/

/-- In any `0`-admissible run, the faulty set is empty, so every process is `BcastProcFair`. -/
private theorem bcastProcFair_of_admissibleZero {P M S V : Type*}
    [Fintype P] [DecidableEq P] [DecidableEq M] [DecidableEq V]
    {π : TotalOrderBroadcastAlg P M S V} {inp : P → V}
    {ss : ωSequence (BcastState P M S V)} {xs : ωSequence (BcastAction P M V)}
    (hadm : π.AdmissibleRun inp 0 ss xs) (r : P) :
    TotalOrderBroadcastAlg.BcastProcFair r ss xs := by
  rcases hadm with ⟨_, _, hfair_run, hnum⟩
  have hzero : {q | TotalOrderBroadcastAlg.BcastProcFaulty q ss xs} = ∅ :=
    (Set.ncard_eq_zero (s := {q | TotalOrderBroadcastAlg.BcastProcFaulty q ss xs})).mp
      (Nat.eq_zero_of_le_zero hnum)
  rcases hfair_run r with hfaulty | hfair
  · exact False.elim ((Set.eq_empty_iff_forall_notMem.mp hzero r) hfaulty)
  · exact hfair

/-- Each process's reorder buffer `buf` is monotone (append-only) along any execution of
`zeroFaultTotalOrderAlg leader`. -/
private theorem seqBuf_mono {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {leader : P} {ss : ωSequence (BcastState P (SeqMsg P V) (SeqState P V) V)}
    {xs : ωSequence (BcastAction P (SeqMsg P V) V)}
    (he : (zeroFaultTotalOrderAlg (V := V) leader).lts.OmegaExecution ss xs)
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (q : P) (entry : SlotEntry P V)
    (hmem : entry ∈ ((ss k₁).proc q).state.buf) :
    entry ∈ ((ss k₂).proc q).state.buf := by
  induction k₂, hle using Nat.le_induction with
  | base => exact hmem
  | succ m _ ih =>
    have htr := he m
    cases hact : xs m with
    | none =>
      rw [hact] at htr
      simp only [TotalOrderBroadcastAlg.lts] at htr
      rwa [htr]
    | some e =>
      rw [hact] at htr
      rcases htr with ⟨_, hstep⟩
      rw [hstep]
      rcases e with ⟨dest, _ | (_ | ⟨_, _⟩)⟩
      · by_cases hqd : q = dest <;>
          simpa [zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent, hqd] using ih
      · rcases eq_or_ne q dest with rfl | hqd
        · by_cases hdl : q = leader <;>
            simpa [zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent, hdl] using ih
        · simpa [zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent, hqd] using ih
      · rcases eq_or_ne q dest with rfl | hqe
        · simp only [zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent, ↓reduceIte]
          exact List.mem_cons_of_mem _ ih
        · simpa [zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent, hqe] using ih

/-- Every slot `i` appearing in `seqRunLog leader xs N` had its `ordered` message enqueued to
process `q` at some earlier step `t < N`. -/
private theorem seqRunLog_ordered_sent {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {leader : P} {inp : P → V}
    {ss : ωSequence (BcastState P (SeqMsg P V) (SeqState P V) V)}
    {xs : ωSequence (BcastAction P (SeqMsg P V) V)}
    (hs0 : ss 0 = (zeroFaultTotalOrderAlg (V := V) leader).start inp)
    (he : (zeroFaultTotalOrderAlg (V := V) leader).lts.OmegaExecution ss xs)
    (q : P) (N i : ℕ) (hi : i < (seqRunLog leader xs N).length) :
    ∃ t < N, ⟨q, Sum.inr (.ordered i (seqRunLog leader xs N)[i])⟩ ∈ (ss (t + 1)).msgs := by
  induction N generalizing i with
  | zero => simp [seqRunLog] at hi
  | succ n ihn =>
    have hpref_n := seqRunLog_prefix leader xs (Nat.le_succ n)
    by_cases hin : i < (seqRunLog leader xs n).length
    · obtain ⟨t, ht_lt, hmsg⟩ := ihn i hin
      obtain ⟨_, htail⟩ := hpref_n
      have hget_eq : (seqRunLog leader xs (n + 1))[i] = (seqRunLog leader xs n)[i] := by
        simp only [← htail, List.getElem_append_left hin]
      exact ⟨t, by omega, hget_eq ▸ hmsg⟩
    · rcases seqStepLog_cases leader (seqRunLog leader xs n) (xs n) with
        heq | ⟨propItem, hact, hlog_succ⟩
      · change i < (seqStepLog leader (seqRunLog leader xs n) (xs n)).length at hi
        rw [heq] at hi
        omega
      · have hlog_succ' : seqRunLog leader xs (n + 1) = seqRunLog leader xs n ++ [propItem] :=
          hlog_succ
        have hi_eq : i = (seqRunLog leader xs n).length := by
          rw [hlog_succ', List.length_append, List.length_singleton] at hi
          omega
        subst hi_eq
        have hget_item : (seqRunLog leader xs (n + 1))[(seqRunLog leader xs n).length] = propItem :=
          by simp [hlog_succ']
        have htr_n := he n
        rw [hact] at htr_n
        rcases htr_n with ⟨_, hstep_n⟩
        have hns := (seqInv_runLog hs0 he n).nextSlot_eq
        refine ⟨n, Nat.lt_succ_self n, ?_⟩
        rw [hget_item, hstep_n]
        simp only [zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent,
          ↓reduceIte, hns, Multiset.mem_add, Multiset.mem_map]
        exact Or.inr ⟨⟨q, .ordered (seqRunLog leader xs n).length propItem⟩,
          ⟨q, Finset.mem_def.mp (Finset.mem_univ q), rfl⟩, rfl⟩

/-- Core liveness helper: in any `0`-admissible run, every message assigned a slot
`m < (seqRunLog leader xs K).length` is eventually delivered at every process `q`. -/
private theorem zeroFaultTotalOrderAlg_eventually_delivers_slot
    {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {leader : P} {inp : P → V}
    {ss : ωSequence (BcastState P (SeqMsg P V) (SeqState P V) V)}
    {xs : ωSequence (BcastAction P (SeqMsg P V) V)}
    (hadm : (zeroFaultTotalOrderAlg (V := V) leader).AdmissibleRun inp 0 ss xs)
    (K m : ℕ) (hm : m < (seqRunLog leader xs K).length) (q : P) :
    ∃ k', (seqRunLog leader xs K)[m] ∈ ((ss k').proc q).delivered := by
  have hfair_q := bcastProcFair_of_admissibleZero hadm q
  rcases hadm with ⟨hs0, he, _, _⟩
  have hex_recv : ∀ i : Fin (m + 1),
      ∃ j, xs j =
          some ⟨q, Sum.inr (.ordered i.val ((seqRunLog leader xs K)[i.val]'(by omega)))⟩ := by
    intro i
    obtain ⟨t, _, hmsg⟩ := seqRunLog_ordered_sent hs0 he q K i.val (by omega)
    obtain ⟨j, _, hxj⟩ := hfair_q _ rfl (t + 1) hmsg
    exact ⟨j, hxj⟩
  choose jFn hjFn using hex_recv
  obtain ⟨iMax, _, hiMax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin (m + 1))) jFn Finset.univ_nonempty
  let jStar := jFn iMax
  have htr_star := he jStar
  rw [hjFn iMax] at htr_star
  rcases htr_star with ⟨_, hstep_star⟩
  have hinv_star := seqInv_runLog hs0 he jStar
  have hinv_next := seqInv_runLog hs0 he (jStar + 1)
  let itemMax := (seqRunLog leader xs K)[iMax.val]'(by omega)
  let bufStar : List (SlotEntry P V) := ⟨iMax.val, itemMax⟩ :: ((ss jStar).proc q).state.buf
  have hall_in_bufStar : ∀ i : Fin (m + 1), (lookupSlot i.val bufStar).isSome := by
    intro i
    have hij_le : jFn i ≤ jStar := hiMax i (Finset.mem_univ i)
    by_cases hlt : jFn i < jStar
    · have htr_i := he (jFn i)
      rw [hjFn i] at htr_i
      rcases htr_i with ⟨_, hstep_i⟩
      have hin_next : ⟨i.val, (seqRunLog leader xs K)[i.val]'(by omega)⟩ ∈
          ((ss (jFn i + 1)).proc q).state.buf := by
        rw [hstep_i]
        simp [zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent]
      have hin_jStar := seqBuf_mono he (Nat.succ_le_of_lt hlt) q _ hin_next
      exact lookupSlot_isSome_of_mem (List.mem_cons_of_mem _ hin_jStar)
    · have hxs_eq : xs (jFn i) = xs jStar := congrArg xs (by omega : jFn i = jStar)
      rw [hjFn i, hjFn iMax] at hxs_eq
      simp only [Option.some.injEq, BcastEvent.mk.injEq, Sum.inr.injEq,
        SeqMsg.ordered.injEq] at hxs_eq
      have hi_eq : i = iMax := Fin.ext hxs_eq.2.1
      subst hi_eq
      exact lookupSlot_isSome_of_mem List.mem_cons_self
  have hbufStar_eq : ((ss (jStar + 1)).proc q).state.buf = bufStar := by
    rw [hstep_star]
    simp [zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent, bufStar, itemMax]
  have hstepLog_star : seqRunLog leader xs (jStar + 1) = seqRunLog leader xs jStar := by
    change seqStepLog leader (seqRunLog leader xs jStar) (xs jStar) = seqRunLog leader xs jStar
    rw [hjFn iMax]
    rfl
  have hbufStar_wf : ∀ entry ∈ bufStar,
      ∃ h : entry.slot < (seqRunLog leader xs jStar).length,
        (seqRunLog leader xs jStar)[entry.slot] = entry.item := by
    rw [← hstepLog_star, ← hbufStar_eq]
    exact hinv_next.buf_wf q
  have hnone_res := drainConsecutive_stops_none hbufStar_wf (hinv_star.nextDeliver_le q)
  let resNext := (drainConsecutive ((ss jStar).proc q).state.nextDeliver
    (bufStar.length + 1) bufStar).nextDeliver
  have hm_lt_res : m < resNext := by
    by_contra hge
    have hisSome := hall_in_bufStar ⟨resNext, by omega⟩
    change (lookupSlot resNext bufStar).isSome = true at hisSome
    rw [hnone_res] at hisSome
    cases hisSome
  have hnd_star1 : ((ss (jStar + 1)).proc q).state.nextDeliver = resNext := by
    rw [hstep_star]
    simp [zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent, bufStar, itemMax, resNext]
  have hres_le_len : resNext ≤ (seqRunLog leader xs (jStar + 1)).length :=
    hnd_star1 ▸ hinv_next.nextDeliver_le q
  have hprefK := seqRunLog_prefix leader xs (Nat.le_max_left K (jStar + 1))
  have hprefJ := seqRunLog_prefix leader xs (Nat.le_max_right K (jStar + 1))
  have hm_lt_j : m < (seqRunLog leader xs (jStar + 1)).length := by omega
  have hget_eq : (seqRunLog leader xs K)[m] = (seqRunLog leader xs (jStar + 1))[m] :=
    (hprefK.getElem hm).trans (hprefJ.getElem hm_lt_j).symm
  refine ⟨jStar + 1, ?_⟩
  rw [hinv_next.delivered_eq q, hnd_star1, hget_eq]
  have htake_get :
      ((seqRunLog leader xs (jStar + 1)).take resNext)[m]'(by simp; omega) =
        (seqRunLog leader xs (jStar + 1))[m] :=
    List.getElem_take
  rw [← htake_get]
  exact List.getElem_mem _

/-! ### Broadcast specification properties for `zeroFaultTotalOrderAlg` -/

/-- One-shot `Validity` (`0` faults) for `zeroFaultTotalOrderAlg leader`. -/
private theorem zeroFaultTotalOrderAlg_validity
    {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V] (leader : P) :
    (zeroFaultTotalOrderAlg (V := V) leader).Validity 0 := by
  intro inp ss xs hadm p _
  have hfair_p := bcastProcFair_of_admissibleZero hadm p
  have hfair_l := bcastProcFair_of_admissibleZero hadm leader
  have hs0 := hadm.1
  have he := hadm.2.1
  have hin0 : (⟨p, Sum.inl (inp p)⟩ : BcastEvent P (SeqMsg P V) V) ∈ (ss 0).msgs := by
    rw [hs0]
    simp only [TotalOrderBroadcastAlg.start, Multiset.mem_map]
    exact ⟨p, Finset.mem_def.mp (Finset.mem_univ p), rfl⟩
  obtain ⟨j₁, _, hxj₁⟩ := hfair_p _ rfl 0 hin0
  have hprop_in :
      (⟨leader, Sum.inr (.propose ⟨p, inp p⟩)⟩ : BcastEvent P (SeqMsg P V) V) ∈
        (ss (j₁ + 1)).msgs := by
    have htr₁ := he j₁
    rw [hxj₁] at htr₁
    rcases htr₁ with ⟨_, hstep₁⟩
    rw [hstep₁]
    simp [zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent]
  obtain ⟨j₂, _, hxj₂⟩ := hfair_l _ rfl (j₁ + 1) hprop_in
  have hlog_j₂ : seqRunLog leader xs (j₂ + 1) = seqRunLog leader xs j₂ ++ [⟨p, inp p⟩] := by
    change seqStepLog leader (seqRunLog leader xs j₂) (xs j₂) =
      seqRunLog leader xs j₂ ++ [⟨p, inp p⟩]
    rw [hxj₂]
    simp [seqStepLog]
  have hm_lt : (seqRunLog leader xs j₂).length < (seqRunLog leader xs (j₂ + 1)).length := by
    simp [hlog_j₂]
  have hget_m : (seqRunLog leader xs (j₂ + 1))[(seqRunLog leader xs j₂).length] = ⟨p, inp p⟩ := by
    simp [hlog_j₂]
  obtain ⟨k', hk'⟩ := zeroFaultTotalOrderAlg_eventually_delivers_slot hadm
    (j₂ + 1) (seqRunLog leader xs j₂).length hm_lt p
  exact ⟨k', hget_m ▸ hk'⟩

/-- One-shot `Integrity` (`0` faults) for `zeroFaultTotalOrderAlg leader`. -/
private theorem zeroFaultTotalOrderAlg_integrity
    {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V] (leader : P) :
    (zeroFaultTotalOrderAlg (V := V) leader).Integrity 0 := by
  rintro inp ss xs ⟨hs0, he, _, _⟩ p _ k
  have hinv_k := seqInv_runLog hs0 he k
  rw [hinv_k.delivered_eq p]
  exact ⟨hinv_k.log_nodup.take, fun m hm => hinv_k.log_wf m (List.mem_of_mem_take hm)⟩

/-- One-shot `Agreement` (`0` faults) for `zeroFaultTotalOrderAlg leader`. -/
private theorem zeroFaultTotalOrderAlg_agreement
    {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V] (leader : P) :
    (zeroFaultTotalOrderAlg (V := V) leader).Agreement 0 := by
  intro inp ss xs hadm p q _ _ m k hm
  rw [(seqInv_runLog hadm.1 hadm.2.1 k).delivered_eq p] at hm
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (List.mem_of_mem_take hm)
  exact zeroFaultTotalOrderAlg_eventually_delivers_slot hadm k idx hidx q

/-- Non-uniform `TotalOrder` (`0` faults) for `zeroFaultTotalOrderAlg leader`. -/
private theorem zeroFaultTotalOrderAlg_totalOrder
    {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V] (leader : P) :
    (zeroFaultTotalOrderAlg (V := V) leader).TotalOrder 0 := by
  rintro inp ss xs ⟨hs0, he, _, _⟩ p q _ _ m₁ m₂ k₁ k₂ hm₁p hm₂p hm₁q hm₂q
  have hpref_p : ((ss k₁).proc p).delivered <+: seqRunLog leader xs (max k₁ k₂) := by
    rw [(seqInv_runLog hs0 he k₁).delivered_eq p]
    exact (List.take_prefix _ _).trans (seqRunLog_prefix leader xs (Nat.le_max_left k₁ k₂))
  have hpref_q : ((ss k₂).proc q).delivered <+: seqRunLog leader xs (max k₁ k₂) := by
    rw [(seqInv_runLog hs0 he k₂).delivered_eq q]
    exact (List.take_prefix _ _).trans (seqRunLog_prefix leader xs (Nat.le_max_right k₁ k₂))
  rw [hpref_p.idxOf_eq_of_mem hm₁p, hpref_p.idxOf_eq_of_mem hm₂p,
    hpref_q.idxOf_eq_of_mem hm₁q, hpref_q.idxOf_eq_of_mem hm₂q]

/-- One-shot `0`-fault solvability step (toward #7297): `zeroFaultTotalOrderAlg leader` satisfies
`SolvesTotalOrderBroadcast 0` on any finite process set `P`. -/
theorem zeroFaultTotalOrderAlg_solves {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    (leader : P) :
    (zeroFaultTotalOrderAlg (V := V) leader).SolvesTotalOrderBroadcast 0 :=
  ⟨⟨zeroFaultTotalOrderAlg_validity leader,
    zeroFaultTotalOrderAlg_integrity leader,
    zeroFaultTotalOrderAlg_agreement leader⟩,
   zeroFaultTotalOrderAlg_totalOrder leader⟩

end ZeroFaultSequencer

end Cslib.Distributed.CausalBroadcast
