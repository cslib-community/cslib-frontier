/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Semantics.LTS.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.Linarith

/-!
# Operational Model and Strong FIFO Confluence for Basic Two-Hop Ring Election

Local processor machine (`TwoHopMsg`, `TwoHopNode`, `twoHopRecv`), asynchronous FIFO unidirectional
ring LTS (`TwoHopConfig`, `twoHopAllActiveInit`, `twoHopStep`, `twoHopLTS`,
`twoHopAllActiveExecMsgs`), one-step weighted FIFO confluence (`twoHopStep_comm`), and the global
confluence / strip theorem (`confluence_of_canonical_terminal`) transferring termination, unique
quiescent state, and exact message counts from any canonical run to every asynchronous FIFO
schedule (steps towards [Peterson][Peterson1982]).

## Main definitions

* `Cslib.Distributed.RingElection.TwoHopMsg`, `TwoHopNode`, `TwoHopLocalOut`, `twoHopRecv`:
  untagged two-hop message payloads, processor states, and local transition handler.
* `Cslib.Distributed.RingElection.TwoHopConfig`, `twoHopAllActiveInit`, `twoHopStep`, `twoHopExec`,
  `twoHopLTS`, `twoHopAllActiveExecMsgs`: global FIFO configurations, all-active initial state,
  asynchronous transitions, LTS, and cumulative edge-message counter.

## Main results

* `Cslib.Distributed.RingElection.twoHopStep_comm`: one-step FIFO confluence step on `Fin n`.
* `Cslib.Distributed.RingElection.confluence_of_canonical_terminal`: global confluence transferring
  termination and exact message conservation from a canonical terminating schedule.

## References

* [G. L. Peterson, *An $O(n \log n)$ Unidirectional Algorithm for the Circular Extrema
  Problem*][Peterson1982]
-/

public section

namespace Cslib.Distributed.RingElection

open Cslib

/-! ### Local processor machine and asynchronous FIFO ring LTS -/

/-- Message payload in the basic two-hop unidirectional ring election protocol. -/
inductive TwoHopMsg (U : Type*) where
  /-- First-hop message carrying an active node's current temporary identifier `tid`. -/
  | hop1 (tid : U)
  /-- Second-hop message carrying the predecessor active node's temporary identifier `ntid`. -/
  | hop2 (ntid : U)
  deriving @[expose] DecidableEq

/-- Local state of a processor in the basic two-hop unidirectional ring election protocol. -/
inductive TwoHopNode (U : Type*) where
  /-- Active node at start of phase holding `tid`, awaiting `hop1` from its predecessor. -/
  | active1 (tid : U)
  /-- Active node holding `tid` and predecessor's `ntid`, awaiting `hop2` (`nnid`). -/
  | active2 (tid ntid : U)
  /-- Passive relay node forwarding every incoming message unchanged. -/
  | relay
  /-- Elected leader node holding the global maximum identifier `maxUid`. -/
  | leader (maxUid : U)
  deriving @[expose] DecidableEq

/-- Whether a `TwoHopNode` is in the elected `.leader` state. -/
@[expose] def TwoHopNode.isLeader {U : Type*} : TwoHopNode U → Bool
  | .leader _ => true
  | _ => false

/-- Output of a single message reception in the basic two-hop protocol: updated processor state and
outgoing FIFO messages appended to `i → i + 1`. -/
structure TwoHopLocalOut (U : Type*) where
  /-- Updated local state of the receiving processor. -/
  nextNode : TwoHopNode U
  /-- Outgoing messages appended to the processor's clockwise channel. -/
  sent : List (TwoHopMsg U)
  deriving @[expose] DecidableEq

/-- Deterministic local transition handler for the basic two-hop protocol upon receiving `msg`. -/
@[expose] def twoHopRecv {U : Type*} [LinearOrder U] (st : TwoHopNode U)
    (msg : TwoHopMsg U) : TwoHopLocalOut U :=
  match st, msg with
  | .active1 tid, .hop1 ntid =>
    if ntid = tid then ⟨.leader tid, []⟩
    else ⟨.active2 tid ntid, [.hop2 ntid]⟩
  | .active2 tid ntid, .hop2 nnid =>
    if nnid < ntid ∧ tid < ntid then ⟨.active1 ntid, [.hop1 ntid]⟩
    else ⟨.relay, []⟩
  | .relay, m => ⟨.relay, [m]⟩
  | st, _ => ⟨st, []⟩

/-- Global configuration of the basic two-hop protocol on an asynchronous FIFO unidirectional
`n`-ring. -/
@[ext]
structure TwoHopConfig (n : ℕ) (U : Type*) where
  /-- Local state of each node `i : Fin n`. -/
  node : Fin n → TwoHopNode U
  /-- Clockwise FIFO channel on directed edge `i → i + 1` (head is oldest, tail is newest). -/
  chan : Fin n → List (TwoHopMsg U)

/-- Whether node `i` has declared leadership in configuration `cfg`. -/
@[expose] def TwoHopConfig.isLeader {n : ℕ} {U : Type*} (cfg : TwoHopConfig n U)
    (i : Fin n) : Bool :=
  (cfg.node i).isLeader

/-- All-initially-active start configuration for the basic two-hop protocol (a step model towards
[Peterson][Peterson1982]): every node `i` starts active with `tid = uid i` and injects
`[.hop1 (uid i)]` onto `i → i + 1`. -/
@[expose] def twoHopAllActiveInit {n : ℕ} {U : Type*} (uid : Fin n → U) : TwoHopConfig n U where
  node i := .active1 (uid i)
  chan i := [.hop1 (uid i)]

/-- Deliver the oldest message on `target - 1 → target` to `target` (no-op if empty). -/
@[expose] def twoHopStep {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    (target : Fin n) (cfg : TwoHopConfig n U) : TwoHopConfig n U :=
  match cfg.chan (target - 1) with
  | [] => cfg
  | msg :: rest =>
    let out := twoHopRecv (cfg.node target) msg
    let chan₁ := Function.update cfg.chan (target - 1) rest
    TwoHopConfig.mk
      (Function.update cfg.node target out.nextNode)
      (Function.update chan₁ target (chan₁ target ++ out.sent))

/-- Number of messages emitted onto `target → target + 1` by a single `twoHopStep`. -/
@[expose] def twoHopStepMsgs {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    (target : Fin n) (cfg : TwoHopConfig n U) : ℕ :=
  match cfg.chan (target - 1) with
  | [] => 0
  | msg :: _ => (twoHopRecv (cfg.node target) msg).sent.length

/-- Execute a finite delivery schedule `sched : List (Fin n)` starting from `cfg`. -/
@[expose] def twoHopExec {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    (cfg : TwoHopConfig n U) (sched : List (Fin n)) : TwoHopConfig n U :=
  sched.foldl (fun c i => twoHopStep i c) cfg

/-- Cumulative messages emitted onto ring edges during `sched` starting from `cfg`. -/
@[expose] def twoHopEmittedMsgs {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    (cfg : TwoHopConfig n U) : List (Fin n) → ℕ
  | [] => 0
  | target :: rest =>
    twoHopStepMsgs target cfg + twoHopEmittedMsgs (twoHopStep target cfg) rest

/-- Total messages transmitted across edges in schedule `sched` from `twoHopAllActiveInit uid`: the
`n` initial `.hop1` injections plus all subsequent emissions. -/
@[expose] def twoHopAllActiveExecMsgs {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    (uid : Fin n → U) (sched : List (Fin n)) : ℕ :=
  n + twoHopEmittedMsgs (twoHopAllActiveInit uid) sched

/-- Labelled transition system of enabled FIFO deliveries in the basic two-hop protocol on
`Fin n`. -/
@[expose] def twoHopLTS (n : ℕ) [NeZero n] (U : Type*) [LinearOrder U] :
    LTS (TwoHopConfig n U) (Fin n) where
  Tr cfg target cfg' := cfg.chan (target - 1) ≠ [] ∧ cfg' = twoHopStep target cfg

/-- Additivity of `twoHopEmittedMsgs` across concatenated schedules. -/
theorem twoHopEmittedMsgs_append {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    (cfg : TwoHopConfig n U) (s₁ s₂ : List (Fin n)) :
    twoHopEmittedMsgs cfg (s₁ ++ s₂) =
      twoHopEmittedMsgs cfg s₁ + twoHopEmittedMsgs (twoHopExec cfg s₁) s₂ := by
  induction s₁ generalizing cfg with
  | nil => simp only [List.nil_append, twoHopEmittedMsgs, twoHopExec, List.foldl_nil, zero_add]
  | cons a rest ih =>
    simp only [List.cons_append, twoHopEmittedMsgs, twoHopExec, List.foldl_cons, ih, add_assoc]

/-- Any valid multi-step trace in `twoHopLTS` agrees with `twoHopExec`. -/
theorem twoHopExec_of_mtr {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    {c₀ c₁ : TwoHopConfig n U} {tr : List (Fin n)}
    (hmtr : (twoHopLTS n U).MTr c₀ tr c₁) :
    twoHopExec c₀ tr = c₁ := by
  induction hmtr with
  | refl => rfl
  | stepL htr _ ih =>
    rw [twoHopExec, List.foldl_cons, ← htr.2]
    exact ih

/-! ### Strong one-step FIFO confluence and strip lemma -/

/-- Node-state update formula for a `twoHopStep` consuming `msg :: rest`. -/
theorem twoHopStep_node_of_cons {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    {target : Fin n} {cfg : TwoHopConfig n U} {msg : TwoHopMsg U} {rest : List (TwoHopMsg U)}
    (hq : cfg.chan (target - 1) = msg :: rest) :
    (twoHopStep target cfg).node =
      Function.update cfg.node target (twoHopRecv (cfg.node target) msg).nextNode := by
  simp only [twoHopStep, hq]

/-- Channel update formula for a `twoHopStep` consuming `msg :: rest`. -/
theorem twoHopStep_chan_apply {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    {target : Fin n} {cfg : TwoHopConfig n U} {msg : TwoHopMsg U} {rest : List (TwoHopMsg U)}
    (hq : cfg.chan (target - 1) = msg :: rest) (e : Fin n) :
    (twoHopStep target cfg).chan e =
      (if e = target - 1 then rest else cfg.chan e) ++
        (if e = target then (twoHopRecv (cfg.node target) msg).sent else []) := by
  by_cases het : e = target <;> simp [twoHopStep, hq, Function.update_apply, het]

private theorem twoHopStep_two_of_ne {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    {cfg : TwoHopConfig n U} {i j : Fin n} (hne : i ≠ j)
    (hi : cfg.chan (i - 1) ≠ []) (hj : cfg.chan (j - 1) ≠ []) :
    (twoHopStep i cfg).chan (j - 1) =
      (cfg.chan (j - 1)).head hj ::
        (if j - 1 = i then
          (cfg.chan (j - 1)).tail ++ (twoHopRecv (cfg.node i) ((cfg.chan (i - 1)).head hi)).sent
        else (cfg.chan (j - 1)).tail) ∧
    (twoHopStep i cfg).node j = cfg.node j ∧
    ∀ e : Fin n, (twoHopStep j (twoHopStep i cfg)).chan e =
      (if e = i - 1 then (cfg.chan (i - 1)).tail
      else if e = j - 1 then (cfg.chan (j - 1)).tail
      else cfg.chan e) ++
      (if e = i then (twoHopRecv (cfg.node i) ((cfg.chan (i - 1)).head hi)).sent else []) ++
      (if e = j then (twoHopRecv (cfg.node j) ((cfg.chan (j - 1)).head hj)).sent else []) := by
  have hpred_ne : j - 1 ≠ i - 1 := fun h => hne.symm (sub_left_injective h)
  have hqi : cfg.chan (i - 1) = (cfg.chan (i - 1)).head hi :: (cfg.chan (i - 1)).tail :=
    (List.cons_head_tail hi).symm
  have hqj : cfg.chan (j - 1) = (cfg.chan (j - 1)).head hj :: (cfg.chan (j - 1)).tail :=
    (List.cons_head_tail hj).symm
  have hstep_i_at_jpred :
      (twoHopStep i cfg).chan (j - 1) =
        (cfg.chan (j - 1)).head hj ::
          (if j - 1 = i then
            (cfg.chan (j - 1)).tail ++ (twoHopRecv (cfg.node i) ((cfg.chan (i - 1)).head hi)).sent
          else (cfg.chan (j - 1)).tail) := by
    rw [twoHopStep_chan_apply hqi, ite_eq_right hpred_ne]
    conv_lhs => rw [hqj]
    by_cases hji : j - 1 = i <;> simp only [hji, ↓reduceIte, List.cons_append, List.append_nil]
  have hnode_i_at_j : (twoHopStep i cfg).node j = cfg.node j := by
    rw [twoHopStep_node_of_cons hqi]
    exact Function.update_of_ne (Ne.symm hne) _ _
  refine ⟨hstep_i_at_jpred, hnode_i_at_j, fun e => ?_⟩
  rw [twoHopStep_chan_apply hstep_i_at_jpred e, hnode_i_at_j]
  by_cases hej : e = j - 1
  · subst hej
    simp only [↓reduceIte, hpred_ne]
    by_cases hji : j - 1 = i <;> simp only [hji, ↓reduceIte, List.append_nil]
  · rw [ite_eq_right hej, twoHopStep_chan_apply hqi e]
    by_cases hei : e = i - 1 <;> simp only [hei, hej, ↓reduceIte]

/-- A one-step FIFO confluence step for the basic two-hop unidirectional ring protocol (a step
towards [Peterson][Peterson1982], not the cited endpoint): whenever two distinct processors `i ≠ j`
both have nonempty incoming channels in `cfg`, each remains enabled after the other steps, the two
delivery orders reach the same global configuration, and their emitted message counts commute. -/
theorem twoHopStep_comm {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    {cfg : TwoHopConfig n U} {i j : Fin n} (hne : i ≠ j)
    (hi : cfg.chan (i - 1) ≠ []) (hj : cfg.chan (j - 1) ≠ []) :
    (twoHopStep i cfg).chan (j - 1) ≠ [] ∧
    (twoHopStep j cfg).chan (i - 1) ≠ [] ∧
    twoHopStep j (twoHopStep i cfg) = twoHopStep i (twoHopStep j cfg) ∧
    twoHopStepMsgs i cfg + twoHopStepMsgs j (twoHopStep i cfg) =
      twoHopStepMsgs j cfg + twoHopStepMsgs i (twoHopStep j cfg) := by
  obtain ⟨hstep_i_at_jpred, hnode_i_at_j, hlhs⟩ := twoHopStep_two_of_ne hne hi hj
  obtain ⟨hstep_j_at_ipred, hnode_j_at_i, hrhs⟩ := twoHopStep_two_of_ne hne.symm hj hi
  have hqi := (List.cons_head_tail hi).symm
  have hqj := (List.cons_head_tail hj).symm
  refine ⟨by rw [hstep_i_at_jpred]; exact List.cons_ne_nil _ _,
    by rw [hstep_j_at_ipred]; exact List.cons_ne_nil _ _, ?_, ?_⟩
  · refine TwoHopConfig.ext (funext fun x => ?_) (funext fun e => ?_)
    · rw [twoHopStep_node_of_cons hstep_i_at_jpred, hnode_i_at_j,
        twoHopStep_node_of_cons hstep_j_at_ipred, hnode_j_at_i,
        twoHopStep_node_of_cons hqi, twoHopStep_node_of_cons hqj]
      by_cases hxj : x = j <;> by_cases hxi : x = i <;> simp [hxj, hxi, hne, hne.symm]
    · rw [hlhs e, hrhs e, List.append_assoc, List.append_assoc]
      have hpred_ne : i - 1 ≠ j - 1 := fun h => hne (sub_left_injective h)
      congr 1
      · by_cases he : e = i - 1 <;> simp only [he, hpred_ne, ↓reduceIte]
      · by_cases hei : e = i <;> simp only [hei, hne, ↓reduceIte, List.nil_append, List.append_nil]
  · have hcons {c : TwoHopConfig n U} {t m r} (hq : c.chan (t - 1) = m :: r) :
        twoHopStepMsgs t c = (twoHopRecv (c.node t) m).sent.length := by simp [twoHopStepMsgs, hq]
    rw [hcons hqi, hcons hstep_i_at_jpred, hnode_i_at_j, hcons hqj, hcons hstep_j_at_ipred,
      hnode_j_at_i, Nat.add_comm]

/-- **Strip lemma (`strip_one_step`).**
Given a terminating trace `MTr cfg tr cfg_term` (`IsTerminal cfg_term`) and any single enabled step
`Tr cfg b cfg'`, pushing `b` across `tr` yields a strictly shorter trace `tr'` from `cfg'` to the
same terminal configuration `cfg_term` with the same total emitted messages. -/
private theorem strip_one_step {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    {cfg cfg' cfg_term : TwoHopConfig n U} {tr : List (Fin n)} {b : Fin n}
    (hmtr : (twoHopLTS n U).MTr cfg tr cfg_term)
    (hterm : (twoHopLTS n U).IsTerminal cfg_term)
    (hstep : (twoHopLTS n U).Tr cfg b cfg') :
    ∃ tr' : List (Fin n),
      (twoHopLTS n U).MTr cfg' tr' cfg_term ∧
      tr'.length + 1 = tr.length ∧
      twoHopStepMsgs b cfg + twoHopEmittedMsgs cfg' tr' = twoHopEmittedMsgs cfg tr := by
  induction tr generalizing cfg cfg' b with
  | nil =>
    cases hmtr
    exact absurd hstep (hterm b cfg')
  | cons a rest ih =>
    rcases LTS.MTr.cons_iff.mp hmtr with ⟨cfg₁, htr_a, hrest⟩
    by_cases hba : b = a
    · subst hba
      obtain ⟨_, rfl⟩ := hstep
      obtain ⟨_, rfl⟩ := htr_a
      exact ⟨rest, hrest, rfl, rfl⟩
    · obtain ⟨ha_en, rfl⟩ := htr_a
      obtain ⟨hb_en, rfl⟩ := hstep
      obtain ⟨hb_after_a, ha_after_b, hcomm, hw_comm⟩ :=
        twoHopStep_comm (Ne.symm hba) ha_en hb_en
      obtain ⟨rest', hmtr_rest', hlen_rest', hw_rest'⟩ := ih hrest ⟨hb_after_a, rfl⟩
      refine ⟨a :: rest', LTS.MTr.stepL ⟨ha_after_b, hcomm⟩ hmtr_rest', by simp [hlen_rest'], ?_⟩
      simp only [twoHopEmittedMsgs, ← hcomm]
      linarith

/-- Global confluence from a canonical terminating run: if `syncSched` reaches a terminal
configuration `cfg_term` from `cfg₀`, then every finite trace `sched` from `cfg₀` can be completed
to `cfg_term` with exact conservation of step length and emitted messages. -/
theorem confluence_of_canonical_terminal {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    {cfg₀ cfg_term cfg : TwoHopConfig n U} {syncSched sched : List (Fin n)}
    (hsync : (twoHopLTS n U).MTr cfg₀ syncSched cfg_term)
    (hterm : (twoHopLTS n U).IsTerminal cfg_term)
    (hmtr : (twoHopLTS n U).MTr cfg₀ sched cfg) :
    ∃ rem : List (Fin n),
      (twoHopLTS n U).MTr cfg rem cfg_term ∧
      sched.length + rem.length = syncSched.length ∧
      twoHopEmittedMsgs cfg₀ sched + twoHopEmittedMsgs cfg rem =
        twoHopEmittedMsgs cfg₀ syncSched := by
  induction hmtr generalizing syncSched with
  | refl =>
    exact ⟨syncSched, hsync, by simp, by simp [twoHopEmittedMsgs]⟩
  | @stepL s1 b s2 tail s3 htr _ ih =>
    obtain ⟨sync', hsync', hlen', hw'⟩ := strip_one_step hsync hterm htr
    obtain ⟨rem, hrem, hlen_rem, hw_rem⟩ := ih hsync'
    obtain ⟨_, rfl⟩ := htr
    refine ⟨rem, hrem, by simp only [List.length_cons]; omega, ?_⟩
    simp only [twoHopEmittedMsgs]
    linarith

/-- Any multi-step trace starting at a terminal configuration of `twoHopLTS` is empty. -/
theorem mtr_eq_nil_of_isTerminal {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    {cfg cfg_term : TwoHopConfig n U} {rem : List (Fin n)}
    (hrem : (twoHopLTS n U).MTr cfg rem cfg_term) (hterm : (twoHopLTS n U).IsTerminal cfg) :
    rem = [] ∧ cfg = cfg_term := by
  cases rem with
  | nil => exact ⟨rfl, LTS.MTr.nil_eq (twoHopLTS n U) hrem⟩
  | cons a _ =>
    rcases LTS.MTr.cons_iff.mp hrem with ⟨c', htr, _⟩
    exact absurd htr (hterm a c')

end Cslib.Distributed.RingElection
