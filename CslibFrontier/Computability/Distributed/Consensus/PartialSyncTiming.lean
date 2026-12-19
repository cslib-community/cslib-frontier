/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Computability.Distributed.FLP.Impossibility
public import CslibFrontier.Computability.Distributed.AsyncNet
public import CslibFrontier.Computability.Distributed.Consensus.SMR
public import CslibFrontier.Computability.Distributed.PartialSynchrony.Model
public import CslibFrontier.Init

/-!
# Timed Partial Synchrony, Optimistic Responsiveness, and FLP-to-SMR Impossibility

Foundational timing layer for partially synchronous consensus protocols (such as Multi-Paxos,
Tendermint, and HotStuff), connecting three components:

1. **Timed partial synchrony & optimistic responsiveness** (original library timing spine after
   [DworkLynchStockmeyer1988], §2.1): discrete-time traces `TimedTrace` over
   `Cslib.Distributed.Envelope`, post-`GST` delivery bounds `MaxDelayBounded`
   (`t' ≤ max t gst + Δ`), actual network delay `ActualDelayBounded` (`δ ≤ Δ`), and
   `OptimisticallyResponsive` (latency bounded by `c * δ` with `c` independent of `Δ`), plus a
   separation theorem showing `Δ`-paced protocols are not optimistically responsive.
2. **Round-model `IsGST` bridge**: `isGST_iff_maxDelayBounded_roundModelTrace` connects
   `Cslib.Distributed.PartialSynchrony.IsGST` in the basic round model
   (`CslibFrontier.Computability.Distributed.PartialSynchrony.Model`) to `MaxDelayBounded` with
   `Δ = 1` on the post-`GST` trace slice `(roundModelTrace deliver).since gst` (honestly reflecting
   that the basic round model may permanently drop pre-`GST` messages, whereas asynchronous
   `MaxDelayBounded` buffers pre-`GST` messages until `gst + Δ`).
3. **FLP-to-SMR impossibility bridge**: `not_exists_async_oneCrash_deterministic_smr` models
   deterministic asynchronous message-passing SMR (`AsyncSMRProtocol`) using the predicates of
   `SMR.lean` (`SMRSlotAgreement`, `SMRValidity`, `SMRLiveness`), compiles any 1-crash-tolerant
   protocol over `[Nontrivial Cmd]` directly into upstream `Cslib.FLP.Algorithm`, and derives a
   contradiction from `Cslib.FLP.Consensus.one_not_exists` ([FLP1985]; [Volzer2004]) without
   re-proving FLP. Thus partial synchrony / `GST` is necessary for deterministic SMR consensus.

## Main definitions

* `Cslib.Distributed.Consensus.TimedEventKind`, `Cslib.Distributed.Consensus.TimedEvent`,
  `Cslib.Distributed.Consensus.TimedTrace`: discrete-time event traces over `Envelope P M`.
* `Cslib.Distributed.Consensus.AfterGST`,
  `Cslib.Distributed.Consensus.MaxDelayBounded`,
  `Cslib.Distributed.Consensus.ActualDelayBounded`,
  `Cslib.Distributed.Consensus.OptimisticallyResponsive`: partial-synchrony delay bounds and
  optimistic responsiveness.
* `Cslib.Distributed.Consensus.roundModelTrace`: timed-trace embedding of a basic-round-model
  delivery schedule `deliver : ℕ → P → P → Bool`.
* `Cslib.Distributed.Consensus.SMRMessage`, `Cslib.Distributed.Consensus.SMRConfig`,
  `Cslib.Distributed.Consensus.AsyncSMRProtocol`,
  `Cslib.Distributed.Consensus.AsyncSMRProtocol.SolvesSMR`: asynchronous deterministic SMR model
  and fault-tolerant correctness specification.
* `Cslib.Distributed.Consensus.singleReplicaSMR`: non-vacuity witness on `[Subsingleton P]`.

## Main results

* `Cslib.Distributed.Consensus.MaxDelayBounded.postGST_delivery`,
  `Cslib.Distributed.Consensus.ActualDelayBounded.toMaxDelayBounded`: timing monotonicity and
  post-`GST` delivery guarantees.
* `Cslib.Distributed.Consensus.not_optimisticallyResponsive_of_delta_lowerBound`: `Δ`-paced
  protocols are not optimistically responsive.
* `Cslib.Distributed.Consensus.isGST_iff_maxDelayBounded_roundModelTrace`: exact equivalence
  between `PartialSynchrony.IsGST` and post-`GST` `MaxDelayBounded` with `Δ = 1`.
* `Cslib.Distributed.Consensus.solvesSMR_singleReplica`: non-vacuity of `SolvesSMR` for `|P| ≤ 1`.
* `Cslib.Distributed.Consensus.not_exists_async_oneCrash_deterministic_smr`: no deterministic
  asynchronous SMR protocol over `≥ 2` processes and `[Nontrivial Cmd]` tolerates 1 crash fault.

## References

* [C. Dwork, N. Lynch, L. Stockmeyer, *Consensus in the presence of partial
  synchrony*][DworkLynchStockmeyer1988]
* [M. J. Fischer, N. A. Lynch, M. S. Paterson, *Impossibility of Distributed Consensus with One
  Faulty Process*][FLP1985]
* [H. Völzer, *A constructive proof for FLP*][Volzer2004]
-/

public section

namespace Cslib.Distributed.Consensus

open Cslib Cslib.ωSequence

/-! ### Timed events, traces, partial synchrony, and optimistic responsiveness -/

/-- Kind of event occurring at a discrete timestamp in a timed network trace. -/
inductive TimedEventKind (P M : Type*) where
  /-- Sender `env.src` transmits `env` into the network. -/
  | send (env : Envelope P M)
  /-- Recipient `env.dest` receives `env` from the network. -/
  | deliver (env : Envelope P M)
  /-- Process `proc` performs a local internal or decision step. -/
  | localStep (proc : P)
  deriving @[expose] DecidableEq

/-- A discrete-time network event pairing global timestamp `time : ℕ` with `kind`. -/
@[ext]
structure TimedEvent (P M : Type*) where
  /-- Discrete global timestamp of the event. -/
  time : ℕ
  /-- Send, deliver, or local action occurring at `time`. -/
  kind : TimedEventKind P M
  deriving @[expose] DecidableEq

/-- A timed distributed trace recording which timestamped `TimedEvent`s occur in an execution. -/
structure TimedTrace (P M : Type*) where
  /-- Membership predicate for timestamped events occurring in the trace. -/
  occurs : TimedEvent P M → Prop

section TimedTraceOps

variable {P M : Type*}

/-- Envelope `env` is sent at timestamp `t` in trace `tr`. -/
@[expose] def TimedTrace.SentAt (tr : TimedTrace P M) (t : ℕ) (env : Envelope P M) : Prop :=
  tr.occurs ⟨t, .send env⟩

/-- Envelope `env` is delivered at timestamp `t` in trace `tr`. -/
@[expose] def TimedTrace.DeliveredAt (tr : TimedTrace P M) (t : ℕ) (env : Envelope P M) : Prop :=
  tr.occurs ⟨t, .deliver env⟩

/-- Build a `TimedTrace` from an infinite sequence of timestamped events. -/
@[expose] def TimedTrace.ofSeq (seq : ωSequence (TimedEvent P M)) : TimedTrace P M where
  occurs e := ∃ k : ℕ, seq k = e

/-- Build a `TimedTrace` from a finite list of timestamped events. -/
@[expose] def TimedTrace.ofList (es : List (TimedEvent P M)) : TimedTrace P M where
  occurs e := e ∈ es

/-- Restrict trace `tr` to events occurring at or after timestamp `gst`. -/
@[expose] def TimedTrace.since (gst : ℕ) (tr : TimedTrace P M) : TimedTrace P M where
  occurs e := gst ≤ e.time ∧ tr.occurs e

/-- An envelope is sent in `tr.since gst` iff `gst ≤ t` and it is sent in `tr`. -/
@[simp, scoped grind =]
theorem TimedTrace.sentAt_since_iff {tr : TimedTrace P M} {gst t : ℕ} {env : Envelope P M} :
    (tr.since gst).SentAt t env ↔ gst ≤ t ∧ tr.SentAt t env :=
  Iff.rfl

/-- An envelope is delivered in `tr.since gst` iff `gst ≤ t` and it is delivered in `tr`. -/
@[simp, scoped grind =]
theorem TimedTrace.deliveredAt_since_iff {tr : TimedTrace P M} {gst t : ℕ} {env : Envelope P M} :
    (tr.since gst).DeliveredAt t env ↔ gst ≤ t ∧ tr.DeliveredAt t env :=
  Iff.rfl

end TimedTraceOps

/-- Timestamp `t` lies at or after the Global Stabilization Time `gst`. -/
@[expose] def AfterGST (gst t : ℕ) : Prop :=
  gst ≤ t

/-- `AfterGST` is closed upward under `≤`. -/
theorem AfterGST.mono {gst t₁ t₂ : ℕ} (h : AfterGST gst t₁) (hle : t₁ ≤ t₂) :
    AfterGST gst t₂ :=
  h.trans hle

/-- `max t gst` always satisfies `AfterGST gst`. -/
@[simp]
theorem afterGST_max_right (gst t : ℕ) : AfterGST gst (max t gst) :=
  le_max_right t gst

/-- When `AfterGST gst t` holds, `max t gst = t`. -/
@[scoped grind =]
theorem max_eq_left_of_afterGST {gst t : ℕ} (h : AfterGST gst t) : max t gst = t :=
  max_eq_left h

/-- **Partial-synchrony maximum delay bound (`MaxDelayBounded`):** every message sent at time `t`
between honest processes (`env.src ∉ F`, `env.dest ∉ F`) is delivered at some time `t'` satisfying
`t ≤ t' ≤ max t gst + Δ` ([DworkLynchStockmeyer1988], §2.1). -/
@[expose] def MaxDelayBounded {P M : Type*} (F : Finset P) (gst Δ : ℕ)
    (tr : TimedTrace P M) : Prop :=
  ∀ t env, env.src ∉ F → env.dest ∉ F → tr.SentAt t env →
    ∃ t', t ≤ t' ∧ t' ≤ max t gst + Δ ∧ tr.DeliveredAt t' env

/-- Increasing the maximum delay bound preserves `MaxDelayBounded`. -/
theorem MaxDelayBounded.mono_delay {P M : Type*} {F : Finset P} {gst Δ₁ Δ₂ : ℕ}
    {tr : TimedTrace P M} (hΔ : Δ₁ ≤ Δ₂) (h : MaxDelayBounded F gst Δ₁ tr) :
    MaxDelayBounded F gst Δ₂ tr := by
  intro t env hsrc hdest hsent
  obtain ⟨t', hge, hle, hdel⟩ := h t env hsrc hdest hsent
  exact ⟨t', hge, hle.trans (Nat.add_le_add_left hΔ _), hdel⟩

/-- Delaying `gst` preserves `MaxDelayBounded`. -/
theorem MaxDelayBounded.mono_gst {P M : Type*} {F : Finset P} {gst₁ gst₂ Δ : ℕ}
    {tr : TimedTrace P M} (hgst : gst₁ ≤ gst₂) (h : MaxDelayBounded F gst₁ Δ tr) :
    MaxDelayBounded F gst₂ Δ tr := by
  intro t env hsrc hdest hsent
  obtain ⟨t', hge, hle, hdel⟩ := h t env hsrc hdest hsent
  exact ⟨t', hge, hle.trans (Nat.add_le_add_right (max_le_max_left t hgst) Δ), hdel⟩

/-- Enlarging the fault set `F` preserves `MaxDelayBounded`. -/
theorem MaxDelayBounded.mono_faults {P M : Type*} {F₁ F₂ : Finset P} {gst Δ : ℕ}
    {tr : TimedTrace P M} (hF : F₁ ⊆ F₂) (h : MaxDelayBounded F₁ gst Δ tr) :
    MaxDelayBounded F₂ gst Δ tr :=
  fun t env hsrc hdest hsent => h t env (fun hs => hsrc (hF hs)) (fun hd => hdest (hF hd)) hsent

/-- After `GST` (`AfterGST gst t`), `MaxDelayBounded` delivers honest messages within `Δ` ticks
(`t ≤ t' ≤ t + Δ`). -/
theorem MaxDelayBounded.postGST_delivery {P M : Type*} {F : Finset P} {gst Δ t : ℕ}
    {tr : TimedTrace P M} (h : MaxDelayBounded F gst Δ tr) (hafter : AfterGST gst t)
    {env : Envelope P M} (hsrc : env.src ∉ F) (hdest : env.dest ∉ F) (hsent : tr.SentAt t env) :
    ∃ t', t ≤ t' ∧ t' ≤ t + Δ ∧ tr.DeliveredAt t' env := by
  obtain ⟨t', hge, hle, hdel⟩ := h t env hsrc hdest hsent
  rw [max_eq_left_of_afterGST hafter] at hle
  exact ⟨t', hge, hle, hdel⟩

/-- **Actual post-GST delay bound (`ActualDelayBounded`):** the unknown actual network delay `δ`
satisfies `δ ≤ Δ` and bounds honest message delivery on `tr` after `gst`. -/
@[expose] def ActualDelayBounded {P M : Type*} (F : Finset P) (gst δ Δ : ℕ)
    (tr : TimedTrace P M) : Prop :=
  δ ≤ Δ ∧ MaxDelayBounded F gst δ tr

/-- Extract `δ ≤ Δ` from `ActualDelayBounded`. -/
theorem ActualDelayBounded.delay_le {P M : Type*} {F : Finset P} {gst δ Δ : ℕ}
    {tr : TimedTrace P M} (h : ActualDelayBounded F gst δ Δ tr) : δ ≤ Δ :=
  h.1

scoped grind_pattern ActualDelayBounded.delay_le => ActualDelayBounded F gst δ Δ tr

/-- Every `ActualDelayBounded F gst δ Δ tr` trace satisfies `MaxDelayBounded F gst Δ tr`. -/
theorem ActualDelayBounded.toMaxDelayBounded {P M : Type*} {F : Finset P} {gst δ Δ : ℕ}
    {tr : TimedTrace P M} (h : ActualDelayBounded F gst δ Δ tr) :
    MaxDelayBounded F gst Δ tr :=
  h.2.mono_delay h.1

/-- **Optimistic responsiveness (`OptimisticallyResponsive`):** a protocol family parameterized by
maximum delay parameter `Δ` (with optimistic post-`GST` execution predicate `Optimistic Δ gst tr`
and measured latency `latency Δ gst tr`) is optimistically responsive if there exists a constant
factor `c : ℕ` independent of `Δ` such that every optimistic trace with actual network delay
`δ ≤ Δ` commits within `c * δ` time. -/
@[expose] def OptimisticallyResponsive {P M : Type*}
    (F : Finset P)
    (Optimistic : ℕ → ℕ → TimedTrace P M → Prop)
    (latency : ℕ → ℕ → TimedTrace P M → ℕ) : Prop :=
  ∃ c : ℕ, ∀ (Δ gst δ : ℕ) (tr : TimedTrace P M),
    ActualDelayBounded F gst δ Δ tr → Optimistic Δ gst tr → latency Δ gst tr ≤ c * δ

/-- **Separation from `Δ`-paced protocols (`not_optimisticallyResponsive_of_delta_lowerBound`):**
if for every `Δ ≥ 1` there is an optimistic trace with actual delay `δ = 1` whose latency is at
least `Δ`, then the protocol family is not optimistically responsive. -/
theorem not_optimisticallyResponsive_of_delta_lowerBound {P M : Type*}
    {F : Finset P}
    {Optimistic : ℕ → ℕ → TimedTrace P M → Prop}
    {latency : ℕ → ℕ → TimedTrace P M → ℕ}
    (hlb : ∀ Δ : ℕ, 1 ≤ Δ → ∃ gst tr,
      ActualDelayBounded F gst 1 Δ tr ∧ Optimistic Δ gst tr ∧ Δ ≤ latency Δ gst tr) :
    ¬ OptimisticallyResponsive F Optimistic latency := by
  rintro ⟨c, hc⟩
  obtain ⟨gst, tr, hact, hopt, hlat⟩ := hlb (c + 1) (Nat.succ_le_succ (Nat.zero_le c))
  have hle := hc (c + 1) gst 1 tr hact hopt
  omega

/-! ### Bridge to basic-round-model `PartialSynchrony.IsGST` -/

/-- Embeds a basic-round-model delivery schedule `deliver : ℕ → P → P → Bool`
(`Cslib.Distributed.PartialSynchrony`) as a discrete-time trace where every sender `j` sends its
round-`r` message to `i` at time `r`, and it is delivered at time `r + 1` iff
`deliver r j i = true`. -/
@[expose] def roundModelTrace {P : Type*} (deliver : ℕ → P → P → Bool) : TimedTrace P ℕ where
  occurs
    | ⟨t, .send env⟩ => env.body = t
    | ⟨t, .deliver env⟩ => t = env.body + 1 ∧ deliver env.body env.src env.dest = true
    | ⟨_, .localStep _⟩ => False

/-- Sending in `roundModelTrace` occurs at timestamp `env.body`. -/
@[simp, scoped grind =]
theorem roundModelTrace_sentAt_iff {P : Type*} {deliver : ℕ → P → P → Bool}
    {t : ℕ} {env : Envelope P ℕ} :
    (roundModelTrace deliver).SentAt t env ↔ env.body = t :=
  Iff.rfl

/-- Delivery in `roundModelTrace` occurs at `env.body + 1` precisely when `deliver` is `true`. -/
@[simp, scoped grind =]
theorem roundModelTrace_deliveredAt_iff {P : Type*} {deliver : ℕ → P → P → Bool}
    {t : ℕ} {env : Envelope P ℕ} :
    (roundModelTrace deliver).DeliveredAt t env ↔
      t = env.body + 1 ∧ deliver env.body env.src env.dest = true :=
  Iff.rfl

/-- **Basic-round-model `IsGST` bridge (`isGST_iff_maxDelayBounded_roundModelTrace`):**
`PartialSynchrony.IsGST deliver F gst` holds if and only if the post-`GST` slice
`(roundModelTrace deliver).since gst` satisfies `MaxDelayBounded F gst 1` (`Δ = 1`).
Restricting to `.since gst` reflects that the basic round model permits permanent pre-`GST` message
omissions, whereas `MaxDelayBounded` on an unrestricted trace buffers pre-`GST` messages until
`gst + Δ`. -/
theorem isGST_iff_maxDelayBounded_roundModelTrace {P : Type*}
    (deliver : ℕ → P → P → Bool) (F : Finset P) (gst : ℕ) :
    PartialSynchrony.IsGST deliver F gst ↔
      MaxDelayBounded F gst 1 ((roundModelTrace deliver).since gst) := by
  constructor
  · intro hgst t env hsrc hdest hsent
    obtain ⟨hge, rfl⟩ := hsent
    refine ⟨env.body + 1, Nat.le_succ env.body, ?_, ?_⟩
    · rw [max_eq_left hge]
    · exact ⟨hge.trans (Nat.le_succ env.body), rfl, hgst env.body hge env.src hsrc env.dest hdest⟩
  · intro hmdb r hr j hj i hi
    have hsent : ((roundModelTrace deliver).since gst).SentAt r ⟨j, i, r⟩ := ⟨hr, rfl⟩
    obtain ⟨t', _, _, _, _, hdel⟩ := hmdb r ⟨j, i, r⟩ hj hi hsent
    exact hdel

/-! ### Deterministic asynchronous SMR and FLP-to-SMR impossibility bridge -/

/-- A network message in an asynchronous SMR execution: destination replica `dest` and payload
carrying either a client command proposal (`Sum.inl c`) or an internal protocol message
(`Sum.inr m`). -/
@[ext]
structure SMRMessage (P Cmd M : Type*) where
  /-- Destination replica receiving the message. -/
  dest : P
  /-- Either a client command proposal (`inl`) or an internal protocol message (`inr`). -/
  payload : Cmd ⊕ M
  deriving @[expose] DecidableEq

/-- Global configuration of an asynchronous SMR execution: in-flight message multiset `msgs` and
per-replica local state map `localState`. -/
@[ext]
structure SMRConfig (P Cmd M S : Type*) where
  /-- Unordered multiset of in-flight messages. -/
  msgs : Multiset (SMRMessage P Cmd M)
  /-- Local state of each replica. -/
  localState : P → S

/-- A deterministic asynchronous message-passing SMR protocol over replicas `P`, client commands
`Cmd`, internal protocol messages `M`, and local states `S`. -/
structure AsyncSMRProtocol (P Cmd M S : Type*) where
  /-- Initial local state of replica `p`. -/
  init : P → S
  /-- Deterministic state transition of replica `p` upon receiving a proposal or message. -/
  next : P → (Cmd ⊕ M) → S → S
  /-- Multiset of outgoing messages emitted by `p` upon receiving a proposal or message. -/
  send : P → (Cmd ⊕ M) → S → Multiset (SMRMessage P Cmd M)
  /-- Committed command log exposed by local state `s`. -/
  committedLog : S → List Cmd

namespace AsyncSMRProtocol

variable {P Cmd M S : Type*}

/-- Initial global configuration for client proposals `prop : P → Cmd`, placing one proposal
message `⟨p, Sum.inl (prop p)⟩` in-flight to each replica `p`. -/
@[expose] def start [Fintype P] (proto : AsyncSMRProtocol P Cmd M S) (prop : P → Cmd) :
    SMRConfig P Cmd M S where
  msgs := Finset.univ.val.map fun p => ⟨p, Sum.inl (prop p)⟩
  localState := proto.init

/-- Deterministic reception of message `m` in configuration `cfg`. -/
@[expose] def recv [DecidableEq P] [DecidableEq Cmd] [DecidableEq M]
    (proto : AsyncSMRProtocol P Cmd M S) (m : SMRMessage P Cmd M)
    (cfg : SMRConfig P Cmd M S) : SMRConfig P Cmd M S :=
  let p := m.dest
  { msgs := cfg.msgs.erase m + proto.send p m.payload (cfg.localState p)
    localState := Function.update cfg.localState p (proto.next p m.payload (cfg.localState p)) }

/-- Labelled transition system of `proto`, with `some m` for message reception and `none` for
stuttering (matching `Cslib.FLP.Algorithm.lts`). -/
@[expose] def lts [DecidableEq P] [DecidableEq Cmd] [DecidableEq M]
    (proto : AsyncSMRProtocol P Cmd M S) :
    LTS (SMRConfig P Cmd M S) (Option (SMRMessage P Cmd M)) where
  Tr cfg act cfg' :=
    match act with
    | some m => m ∈ cfg.msgs ∧ cfg' = proto.recv m cfg
    | none => cfg' = cfg

/-- Replica `p` has crash-stopped in infinite execution `(ss, xs)`: from some step `k` onward a
message addressed to `p` is in-flight yet `p` never receives another message. -/
@[expose] def ProcFaulty (p : P)
    (ss : ωSequence (SMRConfig P Cmd M S))
    (xs : ωSequence (Option (SMRMessage P Cmd M))) : Prop :=
  ∃ k, (∃ m ∈ (ss k).msgs, m.dest = p) ∧ ∀ j, k ≤ j → ∀ m', xs j = some m' → m'.dest ≠ p

/-- Replica `p` is fair in infinite execution `(ss, xs)`: every in-flight message addressed to `p`
is eventually received. -/
@[expose] def ProcFair (p : P)
    (ss : ωSequence (SMRConfig P Cmd M S))
    (xs : ωSequence (Option (SMRMessage P Cmd M))) : Prop :=
  ∀ m, m.dest = p → ∀ k, m ∈ (ss k).msgs → ∃ j, k ≤ j ∧ xs j = some m

/-- Finset of crash-faulty replicas in infinite execution `(ss, xs)`. -/
noncomputable def faultyFinset [Fintype P]
    (ss : ωSequence (SMRConfig P Cmd M S))
    (xs : ωSequence (Option (SMRMessage P Cmd M))) : Finset P :=
  open scoped Classical in
  Finset.univ.filter fun p => ProcFaulty p ss xs

/-- Membership in `faultyFinset` is `ProcFaulty`. -/
@[simp]
theorem mem_faultyFinset_iff [Fintype P]
    {ss : ωSequence (SMRConfig P Cmd M S)} {xs : ωSequence (Option (SMRMessage P Cmd M))}
    {p : P} :
    p ∈ faultyFinset ss xs ↔ ProcFaulty p ss xs := by
  classical
  simp only [faultyFinset, Finset.mem_filter, Finset.mem_univ, true_and]

/-- An infinite execution `(ss, xs)` is `f`-admissible for client proposals `prop` when it starts
at `proto.start prop`, follows `proto.lts`, makes every replica either crash-faulty or fair, and
has at most `f` crash-faulty replicas. -/
@[expose] def AdmissibleExec [Fintype P] [DecidableEq P] [DecidableEq Cmd] [DecidableEq M]
    (proto : AsyncSMRProtocol P Cmd M S) (prop : P → Cmd) (f : ℕ)
    (ss : ωSequence (SMRConfig P Cmd M S))
    (xs : ωSequence (Option (SMRMessage P Cmd M))) : Prop :=
  ss 0 = proto.start prop ∧ proto.lts.OmegaExecution ss xs ∧
    (∀ p, ProcFaulty p ss xs ∨ ProcFair p ss xs) ∧ (faultyFinset ss xs).card ≤ f

/-- Committed command log of replica `p` at step `k` of execution `ss`. -/
@[expose] def execLog (proto : AsyncSMRProtocol P Cmd M S)
    (ss : ωSequence (SMRConfig P Cmd M S)) (k : ℕ) (p : P) : List Cmd :=
  proto.committedLog ((ss k).localState p)

/-- `proto` solves `f`-crash-tolerant asynchronous SMR if every `f`-admissible execution satisfies
`SMRSlotAgreement`, `SMRValidity`, and `SMRLiveness` (relative to the execution's crash-faulty
replicas `faultyFinset ss xs` and proposed commands `Set.range prop`). -/
structure SolvesSMR [Fintype P] [DecidableEq P] [DecidableEq Cmd] [DecidableEq M]
    (proto : AsyncSMRProtocol P Cmd M S) (f : ℕ) : Prop where
  /-- All honest replicas agree at every commonly committed slot. -/
  slotAgreement : ∀ prop ss xs, proto.AdmissibleExec prop f ss xs →
    SMRSlotAgreement (faultyFinset ss xs) (proto.execLog ss)
  /-- Every command committed by an honest replica was proposed by some client. -/
  validity : ∀ prop ss xs, proto.AdmissibleExec prop f ss xs →
    SMRValidity (faultyFinset ss xs) (Set.range prop) (proto.execLog ss)
  /-- Every proposed command is eventually committed by every honest replica. -/
  liveness : ∀ prop ss xs, proto.AdmissibleExec prop f ss xs →
    SMRLiveness (faultyFinset ss xs) (Set.range prop) (proto.execLog ss)

/-- Monotonicity of `SolvesSMR` in the fault budget. -/
theorem SolvesSMR.fault_mono [Fintype P] [DecidableEq P] [DecidableEq Cmd] [DecidableEq M]
    {proto : AsyncSMRProtocol P Cmd M S} {f₁ f₂ : ℕ} (hle : f₁ ≤ f₂) (h : proto.SolvesSMR f₂) :
    proto.SolvesSMR f₁ where
  slotAgreement prop ss xs hadm :=
    h.slotAgreement prop ss xs ⟨hadm.1, hadm.2.1, hadm.2.2.1, hadm.2.2.2.trans hle⟩
  validity prop ss xs hadm :=
    h.validity prop ss xs ⟨hadm.1, hadm.2.1, hadm.2.2.1, hadm.2.2.2.trans hle⟩
  liveness prop ss xs hadm :=
    h.liveness prop ss xs ⟨hadm.1, hadm.2.1, hadm.2.2.1, hadm.2.2.2.trans hle⟩

end AsyncSMRProtocol

/-! ### Non-vacuity witness on at most one replica (`|P| ≤ 1`) -/

/-- Single-replica asynchronous SMR protocol that commits each received client command immediately
without sending messages. -/
@[expose] def singleReplicaSMR (P Cmd : Type*) : AsyncSMRProtocol P Cmd PUnit (List Cmd) where
  init _ := []
  next _ payload s :=
    match payload with
    | .inl c => s ++ [c]
    | .inr _ => s
  send _ _ _ := 0
  committedLog s := s

private theorem singleReplicaSMR_state_subset {P Cmd : Type*}
    [Fintype P] [DecidableEq P] [DecidableEq Cmd]
    {prop : P → Cmd} {ss : ωSequence (SMRConfig P Cmd PUnit (List Cmd))}
    {xs : ωSequence (Option (SMRMessage P Cmd PUnit))}
    (h0 : ss 0 = (singleReplicaSMR P Cmd).start prop)
    (hexec : (singleReplicaSMR P Cmd).lts.OmegaExecution ss xs) :
    ∀ k, (∀ m ∈ (ss k).msgs, ∀ c, m.payload = .inl c → c ∈ Set.range prop) ∧
      ∀ p c, c ∈ (ss k).localState p → c ∈ Set.range prop := by
  intro k
  induction k with
  | zero =>
    rw [h0]
    refine ⟨fun m hm c hc => ?_, fun _ _ hc => absurd hc List.not_mem_nil⟩
    simp only [AsyncSMRProtocol.start, Multiset.mem_map, Finset.mem_val, Finset.mem_univ,
      true_and] at hm
    obtain ⟨q, rfl⟩ := hm
    exact ⟨q, Sum.inl.inj hc⟩
  | succ k ih =>
    have htr := hexec k
    cases hact : xs k with
    | none =>
      rw [hact] at htr
      exact htr ▸ ih
    | some m =>
      rw [hact] at htr
      obtain ⟨hm, hEq⟩ := htr
      rw [hEq]
      refine ⟨fun m' hm' c hc => ?_, fun p c hc => ?_⟩
      · simp only [AsyncSMRProtocol.recv, singleReplicaSMR, add_zero] at hm'
        exact ih.1 m' (Multiset.mem_of_mem_erase hm') c hc
      · simp only [AsyncSMRProtocol.recv] at hc
        rcases eq_or_ne p m.dest with rfl | hne
        · rw [Function.update_self] at hc
          cases hpay : m.payload with
          | inl c' =>
            simp only [singleReplicaSMR, hpay, List.mem_append, List.mem_singleton] at hc
            rcases hc with hc | rfl
            · exact ih.2 m.dest c hc
            · exact ih.1 m hm c hpay
          | inr _ =>
            simp only [singleReplicaSMR, hpay] at hc
            exact ih.2 m.dest c hc
        · rw [Function.update_of_ne hne] at hc
          exact ih.2 p c hc

private theorem singleReplicaSMR_state_mono {P Cmd : Type*}
    [DecidableEq P] [DecidableEq Cmd]
    {ss : ωSequence (SMRConfig P Cmd PUnit (List Cmd))}
    {xs : ωSequence (Option (SMRMessage P Cmd PUnit))}
    (hexec : (singleReplicaSMR P Cmd).lts.OmegaExecution ss xs) :
    ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → ∀ p, (ss k₁).localState p <+: (ss k₂).localState p := by
  intro k₁ k₂ hle p
  induction hle with
  | refl => exact List.prefix_rfl
  | @step m _ ih =>
    have htr := hexec m
    cases hact : xs m with
    | none =>
      rw [hact] at htr
      exact htr ▸ ih
    | some msg =>
      rw [hact] at htr
      obtain ⟨_, hEq⟩ := htr
      rw [hEq]
      simp only [AsyncSMRProtocol.recv]
      rcases eq_or_ne p msg.dest with rfl | hne
      · rw [Function.update_self]
        cases hpay : msg.payload with
        | inl c =>
          exact ih.trans (List.prefix_append _ [c])
        | inr _ =>
          exact ih
      · rw [Function.update_of_ne hne]
        exact ih

/-- **Non-vacuity and sharpness witness (`solvesSMR_singleReplica`):** on at most one replica
(`[Subsingleton P]`), `singleReplicaSMR` solves `SolvesSMR f` for every fault bound `f`. Thus
`2 ≤ Fintype.card P` is sharp in `not_exists_async_oneCrash_deterministic_smr`. -/
theorem solvesSMR_singleReplica {P Cmd : Type*} [Fintype P] [DecidableEq P] [DecidableEq Cmd]
    [Subsingleton P] (f : ℕ) : (singleReplicaSMR P Cmd).SolvesSMR f where
  slotAgreement prop ss xs hadm := by
    rw [← smrLogAgreement_iff_slotAgreement]
    intro t₁ t₂ p₁ _ p₂ _
    rw [Subsingleton.elim p₁ p₂]
    rcases le_total t₁ t₂ with hle | hle
    · exact Or.inl (singleReplicaSMR_state_mono hadm.2.1 hle p₂)
    · exact Or.inr (singleReplicaSMR_state_mono hadm.2.1 hle p₂)
  validity prop ss xs hadm t p _ c hc :=
    (singleReplicaSMR_state_subset hadm.1 hadm.2.1 t).2 p c hc
  liveness prop ss xs hadm c hc p hp := by
    obtain ⟨q, rfl⟩ := hc
    have hqp : q = p := Subsingleton.elim q p
    subst hqp
    have hfair : AsyncSMRProtocol.ProcFair q ss xs :=
      (hadm.2.2.1 q).resolve_left (by simpa only [AsyncSMRProtocol.mem_faultyFinset_iff] using hp)
    have hmem0 : (⟨q, Sum.inl (prop q)⟩ : SMRMessage P Cmd PUnit) ∈ (ss 0).msgs := by
      rw [hadm.1]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ q)
    obtain ⟨j, _, hj⟩ := hfair ⟨q, Sum.inl (prop q)⟩ rfl 0 hmem0
    have htr := hadm.2.1 j
    rw [hj] at htr
    refine ⟨j + 1, ?_⟩
    simp only [AsyncSMRProtocol.execLog, htr.2, AsyncSMRProtocol.recv, Function.update_self,
      singleReplicaSMR, List.mem_append, List.mem_singleton, or_true]

/-! ### Compilation from `AsyncSMRProtocol` to `Cslib.FLP.Algorithm` -/

section FLPBridge

variable {P Cmd M S : Type*}

private def flpMsgToSMR (encode : Bool → Cmd) (m : Cslib.FLP.Message P (Cmd ⊕ M)) :
    SMRMessage P Cmd M :=
  ⟨m.dest, match m.msg with | .inl b => .inl (encode b) | .inr payload => payload⟩

private def smrMsgToFLP (m : SMRMessage P Cmd M) : Cslib.FLP.Message P (Cmd ⊕ M) :=
  ⟨m.dest, .inr m.payload⟩

private lemma flpMsgToSMR_smrMsgToFLP (encode : Bool → Cmd) (m : SMRMessage P Cmd M) :
    flpMsgToSMR encode (smrMsgToFLP m) = m :=
  rfl

/-- Compiles an `AsyncSMRProtocol` into a binary `Cslib.FLP.Algorithm` by encoding Boolean inputs
via `encode`, running the SMR protocol unchanged, and latching the decoded slot-0 command as the
process's binary decision. -/
private def toFLPAlgorithm (proto : AsyncSMRProtocol P Cmd M S)
    (encode : Bool → Cmd) (decode : Cmd → Bool) :
    Cslib.FLP.Algorithm P (Cmd ⊕ M) S where
  init := proto.init
  next m ps := proto.next m.dest (flpMsgToSMR encode m).payload ps.state
  send m ps := (proto.send m.dest (flpMsgToSMR encode m).payload ps.state).map smrMsgToFLP
  out m ps :=
    ((proto.committedLog
      (proto.next m.dest (flpMsgToSMR encode m).payload ps.state))[0]?).map decode

private def eraseFLPOut (encode : Bool → Cmd) (s : Cslib.FLP.State P (Cmd ⊕ M) S) :
    SMRConfig P Cmd M S where
  msgs := s.msgs.map (flpMsgToSMR encode)
  localState p := (s.proc p).state

private lemma eraseFLPOut_start [Fintype P] (proto : AsyncSMRProtocol P Cmd M S)
    (encode : Bool → Cmd) (decode : Cmd → Bool) (inp : P → Bool) :
    eraseFLPOut encode ((toFLPAlgorithm proto encode decode).start inp) =
      proto.start (encode ∘ inp) := by
  ext
  · simp only [eraseFLPOut, Cslib.FLP.Algorithm.start, AsyncSMRProtocol.start, Multiset.map_map]
    rfl
  · rfl

private lemma eraseFLPOut_tr [DecidableEq P] [DecidableEq Cmd] [DecidableEq M]
    (proto : AsyncSMRProtocol P Cmd M S)
    (encode : Bool → Cmd) (decode : Cmd → Bool)
    {s s' : Cslib.FLP.State P (Cmd ⊕ M) S} {x : Cslib.FLP.Action P (Cmd ⊕ M)}
    (htr : (toFLPAlgorithm proto encode decode).lts.Tr s x s') :
    proto.lts.Tr (eraseFLPOut encode s) (x.map (flpMsgToSMR encode)) (eraseFLPOut encode s') := by
  cases x with
  | none =>
    exact congrArg (eraseFLPOut encode) htr
  | some m =>
    obtain ⟨hm, rfl⟩ := htr
    refine ⟨Multiset.mem_map_of_mem _ hm, ?_⟩
    have hdest : (flpMsgToSMR encode m).dest = m.dest := rfl
    ext
    · simp only [eraseFLPOut, Cslib.FLP.Algorithm.recvMsg, AsyncSMRProtocol.recv,
        toFLPAlgorithm, Multiset.map_add, Multiset.map_erase_of_mem (flpMsgToSMR encode) s.msgs hm,
        Multiset.map_map, Function.comp_def, flpMsgToSMR_smrMsgToFLP, Multiset.map_id', hdest]
    · rename_i q
      simp only [eraseFLPOut, Cslib.FLP.Algorithm.recvMsg, AsyncSMRProtocol.recv,
        toFLPAlgorithm, hdest]
      rcases eq_or_ne q m.dest with rfl | hne
      · simp only [↓reduceIte, Function.update_self]
      · simp only [hne, ↓reduceIte, Function.update_of_ne hne]

private lemma eraseFLPOut_procFaulty_iff (encode : Bool → Cmd)
    (ss : ωSequence (Cslib.FLP.State P (Cmd ⊕ M) S))
    (xs : ωSequence (Cslib.FLP.Action P (Cmd ⊕ M))) (p : P) :
    Cslib.FLP.ProcFaulty p ss xs ↔
      AsyncSMRProtocol.ProcFaulty p (ss.map (eraseFLPOut encode))
        (xs.map (Option.map (flpMsgToSMR encode))) := by
  constructor
  · rintro ⟨k, ⟨m, hm, hdest⟩, hnever⟩
    refine ⟨k, ⟨flpMsgToSMR encode m, Multiset.mem_map_of_mem _ hm, hdest⟩, ?_⟩
    intro j hj m' hm'
    simp only [ωSequence.get_map] at hm'
    cases hxj : xs j with
    | none => simp only [hxj, Option.map_none, reduceCtorEq] at hm'
    | some m₀ =>
      simp only [hxj, Option.map_some, Option.some.injEq] at hm'
      rw [← hm']
      exact hnever j hj m₀ hxj
  · rintro ⟨k, ⟨m', hm', hdest⟩, hnever⟩
    simp only [ωSequence.get_map, eraseFLPOut, Multiset.mem_map] at hm'
    obtain ⟨m, hm, rfl⟩ := hm'
    refine ⟨k, ⟨m, hm, hdest⟩, ?_⟩
    intro j hj m₀ hxj
    exact hnever j hj (flpMsgToSMR encode m₀)
      (by simp only [ωSequence.get_map, hxj, Option.map_some])

private lemma eraseFLPOut_procFair (encode : Bool → Cmd)
    {ss : ωSequence (Cslib.FLP.State P (Cmd ⊕ M) S)}
    {xs : ωSequence (Cslib.FLP.Action P (Cmd ⊕ M))} {p : P}
    (hfair : Cslib.FLP.ProcFair p ss xs) :
    AsyncSMRProtocol.ProcFair p (ss.map (eraseFLPOut encode))
      (xs.map (Option.map (flpMsgToSMR encode))) := by
  intro m' hdest k hm'
  simp only [ωSequence.get_map, eraseFLPOut, Multiset.mem_map] at hm'
  obtain ⟨m, hm, rfl⟩ := hm'
  obtain ⟨j, hj, hxj⟩ := hfair m hdest k hm
  exact ⟨j, hj, by simp only [ωSequence.get_map, hxj, Option.map_some]⟩

private lemma eraseFLPOut_admissible [Fintype P] [DecidableEq P] [DecidableEq Cmd] [DecidableEq M]
    (proto : AsyncSMRProtocol P Cmd M S)
    (encode : Bool → Cmd) (decode : Cmd → Bool)
    {inp : P → Bool} {f : ℕ}
    {ss : ωSequence (Cslib.FLP.State P (Cmd ⊕ M) S)}
    {xs : ωSequence (Cslib.FLP.Action P (Cmd ⊕ M))}
    (hadm : (toFLPAlgorithm proto encode decode).AdmissibleRun inp f ss xs) :
    proto.AdmissibleExec (encode ∘ inp) f (ss.map (eraseFLPOut encode))
      (xs.map (Option.map (flpMsgToSMR encode))) := by
  obtain ⟨h0, hexec, hfair, hnum⟩ := hadm
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [ωSequence.get_map, h0, eraseFLPOut_start]
  · intro k
    simpa only [ωSequence.get_map] using eraseFLPOut_tr proto encode decode (hexec k)
  · intro p
    rcases hfair p with hf | hfr
    · exact Or.inl ((eraseFLPOut_procFaulty_iff encode ss xs p).mp hf)
    · exact Or.inr (eraseFLPOut_procFair encode hfr)
  · have hcard : (AsyncSMRProtocol.faultyFinset (ss.map (eraseFLPOut encode))
        (xs.map (Option.map (flpMsgToSMR encode)))).card = Cslib.FLP.numProcFaulty ss xs := by
      rw [Cslib.FLP.numProcFaulty, ← Set.ncard_coe_finset]
      congr 1
      ext p
      simp only [Finset.mem_coe, AsyncSMRProtocol.mem_faultyFinset_iff, Set.mem_ofPred_eq]
      exact (eraseFLPOut_procFaulty_iff encode ss xs p).symm
    exact hcard.le.trans hnum

private lemma flp_out_sound [Fintype P] [DecidableEq P] [DecidableEq Cmd] [DecidableEq M]
    (proto : AsyncSMRProtocol P Cmd M S)
    (encode : Bool → Cmd) (decode : Cmd → Bool) {inp : P → Bool}
    {ss : ωSequence (Cslib.FLP.State P (Cmd ⊕ M) S)}
    {xs : ωSequence (Cslib.FLP.Action P (Cmd ⊕ M))}
    (h0 : ss 0 = (toFLPAlgorithm proto encode decode).start inp)
    (hexec : (toFLPAlgorithm proto encode decode).lts.OmegaExecution ss xs) :
    ∀ k p b, ((ss k).proc p).out = some b →
      ∃ j ≤ k, ∃ c, (proto.committedLog ((ss j).proc p).state)[0]? = some c ∧ decode c = b := by
  intro k
  induction k with
  | zero =>
    intro p b hb
    rw [h0] at hb
    simp only [Cslib.FLP.Algorithm.start, reduceCtorEq] at hb
  | succ k ih =>
    intro p b hb
    have htr := hexec k
    cases hact : xs k with
    | none =>
      rw [hact] at htr
      obtain ⟨j, hj, c, hc, hdec⟩ := ih p b (htr ▸ hb)
      exact ⟨j, hj.trans (Nat.le_succ k), c, hc, hdec⟩
    | some m =>
      rw [hact] at htr
      obtain ⟨_, hEq⟩ := htr
      rcases eq_or_ne p m.dest with rfl | hne
      · have hb' := hb
        rw [hEq] at hb'
        simp only [Cslib.FLP.Algorithm.recvMsg, ↓reduceIte] at hb'
        split_ifs at hb' with hnone
        · simp only [toFLPAlgorithm, Option.map_eq_some_iff] at hb'
          obtain ⟨c, hc, hdec⟩ := hb'
          refine ⟨k + 1, le_rfl, c, ?_, hdec⟩
          simpa only [hEq, Cslib.FLP.Algorithm.recvMsg, ↓reduceIte, toFLPAlgorithm] using hc
        · obtain ⟨j, hj, c, hc, hdec⟩ := ih m.dest b hb'
          exact ⟨j, hj.trans (Nat.le_succ k), c, hc, hdec⟩
      · rw [hEq] at hb
        simp only [Cslib.FLP.Algorithm.recvMsg, hne, ↓reduceIte] at hb
        obtain ⟨j, hj, c, hc, hdec⟩ := ih p b hb
        exact ⟨j, hj.trans (Nat.le_succ k), c, hc, hdec⟩

private lemma flp_out_complete [Fintype P] [DecidableEq P] [DecidableEq Cmd] [DecidableEq M]
    (proto : AsyncSMRProtocol P Cmd M S)
    (encode : Bool → Cmd) (decode : Cmd → Bool) {inp : P → Bool}
    (hinit : ∀ p, proto.committedLog (proto.init p) = [])
    {ss : ωSequence (Cslib.FLP.State P (Cmd ⊕ M) S)}
    {xs : ωSequence (Cslib.FLP.Action P (Cmd ⊕ M))}
    (h0 : ss 0 = (toFLPAlgorithm proto encode decode).start inp)
    (hexec : (toFLPAlgorithm proto encode decode).lts.OmegaExecution ss xs) :
    ∀ k p, ((proto.committedLog ((ss k).proc p).state)[0]?).isSome = true →
      ((ss k).proc p).out.isSome = true := by
  intro k
  induction k with
  | zero =>
    intro p hsome
    rw [h0] at hsome
    simp only [Cslib.FLP.Algorithm.start, toFLPAlgorithm, hinit p, List.getElem?_nil,
      Option.isSome_none, Bool.false_eq_true] at hsome
  | succ k ih =>
    intro p hsome
    have htr := hexec k
    cases hact : xs k with
    | none =>
      rw [hact] at htr
      exact htr ▸ ih p (htr ▸ hsome)
    | some m =>
      rw [hact] at htr
      obtain ⟨_, hEq⟩ := htr
      rw [hEq] at hsome ⊢
      rcases eq_or_ne p m.dest with rfl | hne
      · simp only [Cslib.FLP.Algorithm.recvMsg, ↓reduceIte] at hsome ⊢
        cases hout : ((ss k).proc m.dest).out with
        | none =>
          simp only [Option.isNone_none, ↓reduceIte, toFLPAlgorithm, Option.isSome_map]
          exact hsome
        | some b =>
          simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Option.isSome_some]
      · simp only [Cslib.FLP.Algorithm.recvMsg, hne, ↓reduceIte] at hsome ⊢
        exact ih p hsome

/-- Any reachable state of a `Cslib.FLP.Algorithm` lies on a 0-fault admissible infinite execution
(constructed via `Cslib.Distributed.exists_fair_omegaExecution_of_multisetDrain` and
`Cslib.Distributed.exists_fair_append`). -/
private lemma flp_reachable_extends_to_zeroFault_run [Fintype P] [DecidableEq P]
    {M' : Type*} [DecidableEq M']
    (a : Cslib.FLP.Algorithm P M' S) {inp : P → Bool} {s : Cslib.FLP.State P M' S}
    (hreach : a.Reachable inp s) :
    ∃ ss xs k, a.AdmissibleRun inp 0 ss xs ∧ ss k = s := by
  obtain ⟨xl, hmtr⟩ := hreach
  have hpersist : ∀ {u x u' m}, a.lts.Tr u x u' → m ∈ u.msgs → x ≠ some m → m ∈ u'.msgs := by
    intro u x u' m htr hm hne
    cases x with
    | none => exact htr ▸ hm
    | some m' =>
      obtain ⟨_, rfl⟩ := htr
      have hne' : m ≠ m' := fun heq => hne (congrArg some heq.symm)
      exact Multiset.mem_add.mpr (Or.inl ((Multiset.mem_erase_of_ne hne').mpr hm))
  obtain ⟨ss', xs', h0', hexec', hfair', _⟩ :=
    exists_fair_omegaExecution_of_multisetDrain (lts := a.lts)
      (msgs := fun u => u.msgs) (P := fun _ => True)
      some a.recvMsg none (fun _ => True) s
      (fun u m hm _ => ⟨hm, rfl⟩)
      (fun u m => Multiset.le_add_right _ _)
      (fun _ => rfl)
      (fun htr hm hne => hpersist htr hm hne)
      (fun _ _ => trivial) trivial
  obtain ⟨ss, xs, k, ⟨hstart, hω, hfair⟩, hat, _⟩ :=
    exists_fair_append (P := fun _ => True) (Ready := fun m u => m ∈ u.msgs)
      (Serves := fun m x => x = some m) (ActPred := fun _ => True)
      hmtr h0' hexec' (fun m _ j hm => hfair' m trivial j hm) (fun _ => trivial)
      (fun htr hm hne => hpersist htr hm hne)
  refine ⟨ss, xs, k, Cslib.FLP.AdmissibleRun.fault_zero.mpr ⟨hstart, hω, ?_⟩, hat⟩
  intro p m _ j hm
  exact hfair m trivial j hm

private lemma init_committedLog_eq_nil [Fintype P] [DecidableEq P] [DecidableEq Cmd] [DecidableEq M]
    [Nontrivial Cmd] (proto : AsyncSMRProtocol P Cmd M S) (hsol : proto.SolvesSMR 1) (p : P) :
    proto.committedLog (proto.init p) = [] := by
  classical
  obtain ⟨c₀, c₁, hne⟩ := exists_pair_ne Cmd
  let encode : Bool → Cmd := fun b => if b then c₁ else c₀
  let decode : Cmd → Bool := fun c => decide (c = c₁)
  let a := toFLPAlgorithm proto encode decode
  cases hlog : proto.committedLog (proto.init p) with
  | nil => rfl
  | cons c cs =>
    exfalso
    have hvalOf : ∀ b : Bool, c = encode b := by
      intro b
      obtain ⟨ss, xs, _, hadm0, _⟩ :=
        flp_reachable_extends_to_zeroFault_run a (a.reachable_start (inp := fun _ => b))
      have hadm1 := eraseFLPOut_admissible proto encode decode
        (Cslib.FLP.AdmissibleRun.fault_mono (Nat.zero_le 1) hadm0)
      have hpNotF : p ∉ AsyncSMRProtocol.faultyFinset (ss.map (eraseFLPOut encode))
          (xs.map (Option.map (flpMsgToSMR encode))) := by
        rw [AsyncSMRProtocol.mem_faultyFinset_iff, ← eraseFLPOut_procFaulty_iff]
        have hfairAll := (Cslib.FLP.AdmissibleRun.fault_zero.mp hadm0).2.2 p
        exact fun hf => Cslib.FLP.not_procFaulty_and_procFair p ss xs ⟨hf, hfairAll⟩
      have hmem : c ∈ proto.execLog (ss.map (eraseFLPOut encode)) 0 p := by
        simp only [AsyncSMRProtocol.execLog, ωSequence.get_map, hadm0.1, eraseFLPOut,
          Cslib.FLP.Algorithm.start, a, toFLPAlgorithm, hlog, List.mem_cons, true_or]
      obtain ⟨_, hq⟩ := hsol.validity (encode ∘ fun _ => b) _ _ hadm1 0 p hpNotF c hmem
      exact hq.symm
    exact hne ((hvalOf false).symm.trans (hvalOf true))

private lemma toFLPAlgorithm_safeConsensus [Fintype P] [DecidableEq P] [DecidableEq Cmd]
    [DecidableEq M] (proto : AsyncSMRProtocol P Cmd M S) (hsol : proto.SolvesSMR 1)
    (encode : Bool → Cmd) (decode : Cmd → Bool)
    (hdec_enc : ∀ b : Bool, decode (encode b) = b) :
    (toFLPAlgorithm proto encode decode).SafeConsensus := by
  let a := toFLPAlgorithm proto encode decode
  intro inp s hreach
  obtain ⟨ss, xs, K, hadm0, hssK⟩ := flp_reachable_extends_to_zeroFault_run a hreach
  have ⟨h0, hexec, _, _⟩ := hadm0
  have hadm1 := eraseFLPOut_admissible proto encode decode
    (Cslib.FLP.AdmissibleRun.fault_mono (Nat.zero_le 1) hadm0)
  have hnotF : ∀ p, p ∉ AsyncSMRProtocol.faultyFinset (ss.map (eraseFLPOut encode))
      (xs.map (Option.map (flpMsgToSMR encode))) := fun p => by
    rw [AsyncSMRProtocol.mem_faultyFinset_iff, ← eraseFLPOut_procFaulty_iff]
    exact fun hf =>
      Cslib.FLP.not_procFaulty_and_procFair p ss xs
        ⟨hf, (Cslib.FLP.AdmissibleRun.fault_zero.mp hadm0).2.2 p⟩
  have hslotAg := hsol.slotAgreement (encode ∘ inp) _ _ hadm1
  have hval := hsol.validity (encode ∘ inp) _ _ hadm1
  refine ⟨?_, ?_⟩
  · rintro b₁ b₂ ⟨⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩⟩
    obtain ⟨j₁, _, c₁', hc₁', rfl⟩ :=
      flp_out_sound proto encode decode h0 hexec K p₁ b₁ (hssK.symm ▸ hp₁)
    obtain ⟨j₂, _, c₂', hc₂', rfl⟩ :=
      flp_out_sound proto encode decode h0 hexec K p₂ b₂ (hssK.symm ▸ hp₂)
    obtain ⟨hpos₁, hget₁⟩ := List.getElem?_eq_some_iff.mp hc₁'
    obtain ⟨hpos₂, hget₂⟩ := List.getElem?_eq_some_iff.mp hc₂'
    have heq : c₁' = c₂' := by
      rw [← hget₁, ← hget₂]
      exact hslotAg j₁ j₂ p₁ (hnotF p₁) p₂ (hnotF p₂) 0 hpos₁ hpos₂
    rw [heq]
  · rintro b ⟨p, hp⟩
    obtain ⟨j, _, c, hc', rfl⟩ :=
      flp_out_sound proto encode decode h0 hexec K p b (hssK.symm ▸ hp)
    obtain ⟨hpos, hget⟩ := List.getElem?_eq_some_iff.mp hc'
    have hmem : c ∈ proto.execLog (ss.map (eraseFLPOut encode)) j p := by
      simpa only [AsyncSMRProtocol.execLog, ωSequence.get_map, eraseFLPOut, ← hget] using
        List.getElem_mem hpos
    obtain ⟨q, hq⟩ := hval j p (hnotF p) c hmem
    exact ⟨q, by rw [← hq, Function.comp_apply, hdec_enc]⟩

private lemma toFLPAlgorithm_termination [Fintype P] [DecidableEq P] [DecidableEq Cmd]
    [DecidableEq M] (proto : AsyncSMRProtocol P Cmd M S) (hsol : proto.SolvesSMR 1)
    (encode : Bool → Cmd) (decode : Cmd → Bool)
    (hinit : ∀ p, proto.committedLog (proto.init p) = []) :
    (toFLPAlgorithm proto encode decode).Termination 1 := by
  intro inp ss xs hadm p
  have ⟨h0, hexec, _, _⟩ := hadm
  by_cases hf : Cslib.FLP.ProcFaulty p ss xs
  · exact Or.inl hf
  · right
    have hadmSMR := eraseFLPOut_admissible proto encode decode hadm
    have hpNotF : p ∉ AsyncSMRProtocol.faultyFinset (ss.map (eraseFLPOut encode))
        (xs.map (Option.map (flpMsgToSMR encode))) := by
      rwa [AsyncSMRProtocol.mem_faultyFinset_iff, ← eraseFLPOut_procFaulty_iff]
    obtain ⟨t, ht⟩ := hsol.liveness (encode ∘ inp) _ _ hadmSMR (encode (inp p)) ⟨p, rfl⟩ p hpNotF
    have hne_log : proto.committedLog ((ss t).proc p).state ≠ [] := by
      intro hnil
      simp only [AsyncSMRProtocol.execLog, ωSequence.get_map, eraseFLPOut, hnil,
        List.not_mem_nil] at ht
    have hsome0 : ((proto.committedLog ((ss t).proc p).state)[0]?).isSome = true := by
      cases hlst : proto.committedLog ((ss t).proc p).state with
      | nil => exact absurd hlst hne_log
      | cons _ _ => rfl
    have hout := flp_out_complete proto encode decode hinit h0 hexec t p hsome0
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hout
    exact ⟨t, b, hb⟩

/-- **FLP-to-SMR Impossibility Bridge (`not_exists_async_oneCrash_deterministic_smr`):**
over `2 ≤ Fintype.card P` replicas and any nontrivial command domain `[Nontrivial Cmd]`, no
deterministic asynchronous SMR protocol satisfies `SolvesSMR 1` (`SMRSlotAgreement`, `SMRValidity`,
and `SMRLiveness` under at most 1 crash fault).

Proved by compiling any putative protocol into upstream `Cslib.FLP.Algorithm` and invoking
`Cslib.FLP.Consensus.one_not_exists` ([FLP1985]; [Volzer2004]), establishing that partial
synchrony / `GST` (or randomization / failure detectors) is necessary for deterministic SMR. -/
theorem not_exists_async_oneCrash_deterministic_smr [Fintype P] [DecidableEq P] [DecidableEq Cmd]
    [DecidableEq M] [Nontrivial Cmd] (hc : 2 ≤ Fintype.card P) :
    ¬ ∃ proto : AsyncSMRProtocol P Cmd M S, proto.SolvesSMR 1 := by
  classical
  rintro ⟨proto, hsol⟩
  obtain ⟨c₀, c₁, hne⟩ := exists_pair_ne Cmd
  let encode : Bool → Cmd := fun b => if b then c₁ else c₀
  let decode : Cmd → Bool := fun c => decide (c = c₁)
  have hdec_enc : ∀ b : Bool, decode (encode b) = b := by
    intro b
    cases b <;> simp [encode, decode, hne]
  exact Cslib.FLP.Consensus.one_not_exists (M := Cmd ⊕ M) (S := S) hc
    ⟨toFLPAlgorithm proto encode decode,
      toFLPAlgorithm_safeConsensus proto hsol encode decode hdec_enc,
      toFLPAlgorithm_termination proto hsol encode decode (init_committedLog_eq_nil proto hsol)⟩

end FLPBridge

end Cslib.Distributed.Consensus
