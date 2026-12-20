/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Raft.Defs
import CslibFrontier.Computability.Distributed.Raft.Safety

/-!
# Constructive Sole-Candidate Election and Commit Reachability for Raft

Proves a **constructive finite reachability witness** (`raft_sole_candidate_elects_and_commits`):
from any reachable Raft configuration (`RaftReachable s₀`) in which a strict-majority quorum `Q`
contains a sole candidate `L ∈ Q` whose log is at least as up-to-date as every server in `Q` and
which starts a fresh term `t` strictly above all terms in `Q`, there exists an explicit finite
`raftLts` execution reaching a state `s'` where `L` wins election, appends a new client command
`v`, replicates it across `Q`, advances `commitIndex`, and delivers commit heartbeats so that
every server in `Q` commits (`AppliedAt`) the entry `⟨t, v⟩` at index
`(s₀.servers L).log.length + 1`.

**Scope and limitations:** This is an intermediate fixed-cluster, non-recovery progress witness
(`∃ s', raftLts.CanReach s₀ s' ∧ ...`), **not** a universal fair-execution or timed post-GST
termination theorem. Universal fair-execution / post-GST liveness, dynamic cluster membership
changes (§6, locator not verified), log compaction/snapshots (§7, locator not verified), and
volatile-memory crash-recovery restarts remain open. As documented in
`CslibFrontier.Computability.Distributed.Raft.Defs`, `.startElection p` is enabled in every
`ServerRole` (including `.leader`), which Phase 1 uses to advance `L`'s term from
`(s₀.servers L).currentTerm` to `t`.

## Main results

* `Cslib.Distributed.Raft.raft_sole_candidate_elects_and_commits`: constructive five-phase finite
  `raftLts` reachability witness (term-raising election start, majority vote collection, leader
  transition and client append, per-follower `nextIndex` backtrack and log replication, commit
  advance and heartbeat dissemination).

## References

* [D. Ongaro and J. Ousterhout, *In Search of an Understandable Consensus Algorithm*,
  USENIX ATC 2014][OngaroOusterhout2014], §§5.2–5.3, Figure 2 (locator not verified against
  primary text)
-/

public section

namespace Cslib.Distributed.Raft

open Cslib

section LogMergeHelpers

variable {V : Type*}

private lemma mergeSuffix_append_singleton_getElem? (existing pref : List (LogEntry V))
    (e : LogEntry V) (hne : ∀ x ∈ existing, x.term ≠ e.term) :
    (mergeSuffix existing (pref ++ [e]))[pref.length]? = some e := by
  induction pref generalizing existing with
  | nil =>
    cases existing with
    | nil => simp
    | cons x xs =>
      have hx : x.term ≠ e.term := hne x (List.mem_cons_self ..)
      simp [mergeSuffix, hx]
  | cons n ns ih =>
    cases existing with
    | nil => simp
    | cons x xs =>
      simp only [List.cons_append, mergeSuffix]
      split_ifs
      · simpa using ih xs (fun y hy => hne y (List.mem_cons_of_mem x hy))
      · simp

private lemma logEntry?_mergeLog_fresh_tail {logP logL : List (LogEntry V)} {prevIdx : ℕ}
    {e : LogEntry V} (hprevP : prevIdx ≤ logP.length) (hprevL : prevIdx ≤ logL.length)
    (hlt : ∀ x ∈ logP, x.term < e.term) :
    logEntry? (mergeLog logP prevIdx ((logL ++ [e]).drop prevIdx)) (logL.length + 1) = some e := by
  have hdrop : (logL ++ [e]).drop prevIdx = logL.drop prevIdx ++ [e] :=
    List.drop_append_of_le_length hprevL
  have htake_len : (logP.take prevIdx).length = prevIdx := by simp [hprevP]
  have hdrop_len : (logL.drop prevIdx).length = logL.length - prevIdx := by simp
  have hne : ∀ x ∈ logP.drop prevIdx, x.term ≠ e.term := fun x hx =>
    Nat.ne_of_lt (hlt x (List.mem_of_mem_drop hx))
  rw [logEntry?_succ, mergeLog, hdrop, List.getElem?_append_right (by omega), htake_len,
    ← hdrop_len]
  exact mergeSuffix_append_singleton_getElem? (logP.drop prevIdx) (logL.drop prevIdx) e hne

end LogMergeHelpers

section ReachabilityHelpers

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]

private lemma canReach_step {s₁ : RaftState P V} (act : RaftAction P V)
    (hen : raftEnabled s₁ act) : raftLts.CanReach s₁ (raftStep s₁ act) :=
  ⟨[act], LTS.MTr.stepL ⟨hen, rfl⟩ LTS.MTr.refl⟩

private lemma canReach_trans {s₁ s₂ s₃ : RaftState P V}
    (h₁₂ : raftLts.CanReach s₁ s₂) (h₂₃ : raftLts.CanReach s₂ s₃) : raftLts.CanReach s₁ s₃ :=
  h₁₂.elim fun xl hxl => h₂₃.elim fun yl hyl => ⟨xl ++ yl, LTS.MTr.comp raftLts hxl hyl⟩

omit [Fintype P] in
private lemma raftStep_servers_ne (s : RaftState P V) (act : RaftAction P V) {q : P}
    (hq : act.target? ≠ some q) :
    (raftStep s act).servers q = s.servers q :=
  raftStepCore_servers_ne true s act hq

private lemma send_recv_appendEntries_reach {s : RaftState P V} {L p : P} {t : ℕ}
    (hpL : p ≠ L) (hL_r : (s.servers L).role = .leader)
    (hL_ct : (s.servers L).currentTerm = t) :
    let pi := min ((s.servers L).nextIndex p - 1) (s.servers L).log.length
    let pt := logTerm (s.servers L).log pi
    let es := (s.servers L).log.drop pi
    let lc := (s.servers L).commitIndex
    ∃ s₂, raftLts.CanReach s s₂ ∧
      (∀ q, q ≠ p → s₂.servers q = s.servers q) ∧
      s₂.servers p = ((s.servers p).recvAppendEntriesStep p t L pi pt es lc).1 ∧
      ((s.servers p).recvAppendEntriesStep p t L pi pt es lc).2 ∈ s₂.msgs := by
  intro pi pt es lc
  let s₂ := raftStep (raftStep s (.sendAppendEntries L p))
    (.recvAppendEntries p t L pi pt es lc)
  have hae : RaftMsg.appendEntries t L pi pt es lc ∈
      (raftStep s (.sendAppendEntries L p)).msgs := by
    simp [raftStep, raftStepCore, ServerState.makeAppendEntries, hL_ct, pi, pt, es, lc]
  refine ⟨s₂, canReach_trans (canReach_step (.sendAppendEntries L p) ⟨hL_r, hpL.symm⟩)
      (canReach_step (.recvAppendEntries p t L pi pt es lc) ⟨hpL, hae⟩),
    fun q hq => raftStep_servers_ne _ _ (by simp [RaftAction.target?, hq.symm]),
    by simp [s₂, raftStep, raftStepCore],
    by simp [s₂, raftStep, raftStepCore]⟩

private lemma raft_startElections_reach (s : RaftState P V) (L : P) (n : ℕ) :
    ∃ s₁, raftLts.CanReach s s₁ ∧
      (∀ q, q ≠ L → s₁.servers q = s.servers q) ∧
      (s₁.servers L).currentTerm = (s.servers L).currentTerm + (n + 1) ∧
      (s₁.servers L).role = .candidate ∧
      (s₁.servers L).log = (s.servers L).log ∧
      (s₁.servers L).commitIndex = (s.servers L).commitIndex ∧
      (s₁.servers L).votesGranted = {L} ∧
      RaftMsg.requestVote ((s.servers L).currentTerm + (n + 1)) L
        (lastLogIndex (s.servers L).log) (lastLogTerm (s.servers L).log) ∈ s₁.msgs := by
  induction n with
  | zero =>
    refine ⟨raftStep s (.startElection L), canReach_step (.startElection L) trivial,
      fun q hq => raftStep_servers_ne s _ (by simp [RaftAction.target?, hq.symm]),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [raftStep, raftStepCore, ServerState.startElectionStep]
  | succ k ih =>
    obtain ⟨s', hreach, hother, hterm, _, hlog, hci, _, _⟩ := ih
    have hsucc : (s'.servers L).currentTerm + 1 = (s.servers L).currentTerm + (k + 1 + 1) := by
      omega
    refine ⟨raftStep s' (.startElection L),
      canReach_trans hreach (canReach_step (.startElection L) trivial),
      fun q hq => (raftStep_servers_ne s' _ (by simp [RaftAction.target?, hq.symm])).trans
        (hother q hq), ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [raftStep, raftStepCore, ServerState.startElectionStep, hsucc, hlog, hci]

private lemma raft_collectVotes_reach (L : P) (t : ℕ) (ps : List P) (hnodup : ps.Nodup)
    (hnotL : L ∉ ps) (s : RaftState P V)
    (hL_ct : (s.servers L).currentTerm = t)
    (hL_role : (s.servers L).role = .candidate)
    (hrv : RaftMsg.requestVote t L (lastLogIndex (s.servers L).log)
      (lastLogTerm (s.servers L).log) ∈ s.msgs)
    (hps_ct : ∀ p ∈ ps, (s.servers p).currentTerm < t)
    (hps_utd : ∀ p ∈ ps,
      LogUpToDate (lastLogTerm (s.servers L).log) (lastLogIndex (s.servers L).log)
        (lastLogTerm (s.servers p).log) (lastLogIndex (s.servers p).log)) :
    ∃ s', raftLts.CanReach s s' ∧
      (∀ q, q ≠ L → q ∉ ps → s'.servers q = s.servers q) ∧
      (∀ p ∈ ps, (s'.servers p).currentTerm = t ∧ (s'.servers p).log = (s.servers p).log) ∧
      (s'.servers L).currentTerm = t ∧
      (s'.servers L).role = .candidate ∧
      (s'.servers L).log = (s.servers L).log ∧
      (s'.servers L).commitIndex = (s.servers L).commitIndex ∧
      (s.servers L).votesGranted ⊆ (s'.servers L).votesGranted ∧
      (∀ p ∈ ps, p ∈ (s'.servers L).votesGranted) := by
  induction ps generalizing s with
  | nil =>
    exact ⟨s, LTS.CanReach.refl _ s, fun _ _ _ => rfl, by simp, hL_ct, hL_role, rfl, rfl,
      Finset.Subset.rfl, by simp⟩
  | cons p rest ih =>
    obtain ⟨hp_rest, hnd_rest⟩ := List.nodup_cons.mp hnodup
    have hpL : p ≠ L := fun h => hnotL (h ▸ List.mem_cons_self ..)
    have hnotL' : L ∉ rest := fun h => hnotL (List.mem_cons_of_mem p h)
    have hp_lt := hps_ct p (List.mem_cons_self ..)
    have hp_utd := hps_utd p (List.mem_cons_self ..)
    let act₁ : RaftAction P V :=
      .recvRequestVote p t L (lastLogIndex (s.servers L).log) (lastLogTerm (s.servers L).log)
    let s₁ := raftStep s act₁
    let s₂ := raftStep s₁ (.recvRequestVoteReply L t p true)
    have hs₁_ne : ∀ q, q ≠ p → s₁.servers q = s.servers q := fun q hq =>
      raftStep_servers_ne s act₁ (by simp [act₁, RaftAction.target?, hq.symm])
    have hs₂_ne : ∀ q, q ≠ L → s₂.servers q = s₁.servers q := fun q hq =>
      raftStep_servers_ne s₁ _ (by simp [RaftAction.target?, hq.symm])
    have hs₁_p : s₁.servers p = { s.servers p with
        currentTerm := t, role := .follower, votedFor := some L, votesGranted := ∅ } := by
      simp [s₁, act₁, raftStep, raftStepCore, ServerState.recvRequestVoteStep, hp_lt, hp_utd]
    have hs₂_L : s₂.servers L =
        { s.servers L with votesGranted := insert p (s.servers L).votesGranted } := by
      simp [s₂, raftStep, raftStepCore, hs₁_ne L hpL.symm, ServerState.recvRequestVoteReplyStep,
        hL_ct, hL_role]
    have hreply : RaftMsg.requestVoteReply t p L true ∈ s₁.msgs := by
      simp [s₁, act₁, raftStep, raftStepCore, ServerState.recvRequestVoteStep, hp_lt, hp_utd]
    have hs₂_rest : ∀ q ∈ rest, s₂.servers q = s.servers q := fun q hq => by
      rw [hs₂_ne q fun h => hnotL' (h ▸ hq), hs₁_ne q fun h => hp_rest (h ▸ hq)]
    obtain ⟨s', hr', hoth', hps', hct', hrl', hlog', hci', hsub', hmem'⟩ :=
      ih hnd_rest hnotL' s₂ (by rw [hs₂_L]; exact hL_ct) (by rw [hs₂_L]; exact hL_role)
        (by rw [hs₂_L]; exact Finset.mem_insert_of_mem hrv)
        (fun q hq => by rw [hs₂_rest q hq]; exact hps_ct q (List.mem_cons_of_mem p hq))
        (fun q hq => by rw [hs₂_L, hs₂_rest q hq]; exact hps_utd q (List.mem_cons_of_mem p hq))
    refine ⟨s', canReach_trans (canReach_trans (canReach_step act₁ hrv)
        (canReach_step (.recvRequestVoteReply L t p true) hreply)) hr',
      fun q hqL hq => by
        rw [hoth' q hqL fun h => hq (List.mem_cons_of_mem p h), hs₂_ne q hqL,
          hs₁_ne q fun h => hq (h ▸ List.mem_cons_self ..)],
      fun q hq => ?_, hct', hrl', by simpa [hs₂_L] using hlog', by simpa [hs₂_L] using hci',
      fun x hx => hsub' (by rw [hs₂_L]; exact Finset.mem_insert_of_mem hx), fun q hq => ?_⟩
    · rcases List.mem_cons.mp hq with rfl | hqr
      · rw [hoth' q hpL hp_rest, hs₂_ne q hpL, hs₁_p]
        exact ⟨rfl, rfl⟩
      · simpa [hs₂_rest q hqr] using hps' q hqr
    · rcases List.mem_cons.mp hq with rfl | hqr
      · exact hsub' (by rw [hs₂_L]; exact Finset.mem_insert_self q _)
      · exact hmem' q hqr

private lemma raft_backtrack_nextIndex_reach (L p : P) (t : ℕ) (hpL : p ≠ L) (n : ℕ) :
    ∀ s : RaftState P V,
      (s.servers L).role = .leader →
      (s.servers L).currentTerm = t →
      (s.servers p).currentTerm = t →
      (s.servers L).nextIndex p - 1 = n →
      n ≤ (s.servers L).log.length →
      ∃ s', raftLts.CanReach s s' ∧
        (∀ q, q ≠ L → q ≠ p → s'.servers q = s.servers q) ∧
        (s'.servers p).currentTerm = t ∧
        (s'.servers p).log = (s.servers p).log ∧
        (s'.servers L).role = .leader ∧
        (s'.servers L).currentTerm = t ∧
        (s'.servers L).log = (s.servers L).log ∧
        (s'.servers L).commitIndex = (s.servers L).commitIndex ∧
        (s'.servers L).matchIndex = (s.servers L).matchIndex ∧
        (∀ q, q ≠ p → (s'.servers L).nextIndex q = (s.servers L).nextIndex q) ∧
        (s'.servers L).nextIndex p - 1 ≤ n ∧
        LogMatchAt (s'.servers p).log ((s'.servers L).nextIndex p - 1)
          (logTerm (s'.servers L).log ((s'.servers L).nextIndex p - 1)) := by
  induction n with
  | zero =>
    intro s hL_r hL_ct hp_ct hni _
    exact ⟨s, LTS.CanReach.refl _ s, fun _ _ _ => rfl, hp_ct, rfl, hL_r, hL_ct, rfl, rfl, rfl,
      fun _ _ => rfl, by omega, by simp [hni]⟩
  | succ k ih =>
    intro s hL_r hL_ct hp_ct hni hle
    by_cases hmat : LogMatchAt (s.servers p).log ((s.servers L).nextIndex p - 1)
        (logTerm (s.servers L).log ((s.servers L).nextIndex p - 1))
    · exact ⟨s, LTS.CanReach.refl _ s, fun _ _ _ => rfl, hp_ct, rfl, hL_r, hL_ct, rfl, rfl, rfl,
        fun _ _ => rfl, by omega, hmat⟩
    · have hmin : min ((s.servers L).nextIndex p - 1) (s.servers L).log.length = k + 1 := by omega
      have hmat' : ¬ LogMatchAt (s.servers p).log (k + 1) (logTerm (s.servers L).log (k + 1)) := by
        rwa [← hni]
      obtain ⟨s₂, hr₂, hs₂_ne, hs₂_p, hrep⟩ := send_recv_appendEntries_reach hpL hL_r hL_ct
      simp only [hmin, ServerState.recvAppendEntriesStep, hp_ct, lt_self_iff_false, ↓reduceIte,
        hmat'] at hs₂_p hrep
      let s₃ := raftStep s₂ (.recvAppendEntriesReply L t p false 0)
      have hs₃_L : s₃.servers L = { s.servers L with
          nextIndex := fun q =>
            if q = p then max 1 ((s.servers L).nextIndex p - 1)
            else (s.servers L).nextIndex q } := by
        simp [s₃, raftStep, raftStepCore, hs₂_ne L hpL.symm, ServerState.recvAppendEntriesReplyStep,
          hL_ct, hL_r]
      have hs₃_ne : ∀ q, q ≠ L → s₃.servers q = s₂.servers q := fun q hq =>
        raftStep_servers_ne s₂ _ (by simp [RaftAction.target?, hq.symm])
      have hni₃ : (s₃.servers L).nextIndex p - 1 = k := by
        simp [hs₃_L]
        omega
      have hle₃ : k ≤ (s₃.servers L).log.length := by
        simp [hs₃_L]
        omega
      obtain ⟨s', hr', hoth', hp_ct', hp_log', hL_r', hL_ct', hL_log', hL_ci', hL_mi', hL_ni_ne',
          hni_le', hmat_end⟩ :=
        ih s₃ (hs₃_L ▸ hL_r) (hs₃_L ▸ hL_ct) (by rw [hs₃_ne p hpL, hs₂_p]) hni₃ hle₃
      refine ⟨s', canReach_trans (canReach_trans hr₂
          (canReach_step (.recvAppendEntriesReply L t p false 0) hrep)) hr',
        fun q hqL hqp => by rw [hoth' q hqL hqp, hs₃_ne q hqL, hs₂_ne q hqp],
        hp_ct', by simpa [hs₃_ne p hpL, hs₂_p] using hp_log',
        hL_r', hL_ct', by simpa [hs₃_L] using hL_log', by simpa [hs₃_L] using hL_ci',
        by simpa [hs₃_L] using hL_mi', fun q hqp => by simp [hL_ni_ne' q hqp, hs₃_L, hqp],
        by omega, hmat_end⟩

private lemma raft_replicate_follower_reach (L p : P) (t : ℕ) (v : V) (logL : List (LogEntry V))
    (hpL : p ≠ L) (s : RaftState P V)
    (hL_r : (s.servers L).role = .leader)
    (hL_ct : (s.servers L).currentTerm = t)
    (hL_log : (s.servers L).log = logL ++ [⟨t, v⟩])
    (hp_ct : (s.servers p).currentTerm = t)
    (hp_lt : ∀ x ∈ (s.servers p).log, x.term < t)
    (hni_le : (s.servers L).nextIndex p - 1 ≤ logL.length) :
    ∃ s', raftLts.CanReach s s' ∧
      (∀ q, q ≠ L → q ≠ p → s'.servers q = s.servers q) ∧
      (s'.servers p).currentTerm = t ∧
      logEntry? (s'.servers p).log (logL.length + 1) = some ⟨t, v⟩ ∧
      (s'.servers L).role = .leader ∧
      (s'.servers L).currentTerm = t ∧
      (s'.servers L).log = logL ++ [⟨t, v⟩] ∧
      (s'.servers L).commitIndex = (s.servers L).commitIndex ∧
      logL.length + 1 ≤ (s'.servers L).matchIndex p ∧
      logL.length + 2 ≤ (s'.servers L).nextIndex p ∧
      (∀ q, q ≠ p → (s'.servers L).matchIndex q = (s.servers L).matchIndex q ∧
        (s'.servers L).nextIndex q = (s.servers L).nextIndex q) := by
  obtain ⟨s₁, hr₁, hoth₁, hp_ct₁, hp_log₁, hL_r₁, hL_ct₁, hL_log₁, hL_ci₁, hL_mi₁, hL_ni_ne₁,
      hni_le₁, hmat₁⟩ :=
    raft_backtrack_nextIndex_reach L p t hpL ((s.servers L).nextIndex p - 1) s hL_r hL_ct hp_ct rfl
      (by simp [hL_log]; omega)
  set pi := (s₁.servers L).nextIndex p - 1
  have hpi_le : pi ≤ logL.length := le_trans hni_le₁ hni_le
  have hmin : min pi (s₁.servers L).log.length = pi :=
    Nat.min_eq_left (by simp [hL_log₁, hL_log]; omega)
  have hmatch_eq : pi + ((s₁.servers L).log.drop pi).length = logL.length + 1 := by
    simp [hL_log₁, hL_log]
    omega
  obtain ⟨s₃, hr₂₃, hs₃_ne, hs₃_p, hrep⟩ := send_recv_appendEntries_reach hpL hL_r₁ hL_ct₁
  simp only [show min ((s₁.servers L).nextIndex p - 1) (s₁.servers L).log.length = pi from hmin,
    ServerState.recvAppendEntriesStep, hp_ct₁, lt_self_iff_false, ↓reduceIte,
    hmat₁, hmatch_eq] at hs₃_p hrep
  let s₄ := raftStep s₃ (.recvAppendEntriesReply L t p true (logL.length + 1))
  have hs₄_L : s₄.servers L = { s₁.servers L with
      matchIndex := fun q =>
        if q = p then max ((s₁.servers L).matchIndex p) (logL.length + 1)
        else (s₁.servers L).matchIndex q
      nextIndex := fun q =>
        if q = p then max ((s₁.servers L).nextIndex p) (logL.length + 2)
        else (s₁.servers L).nextIndex q } := by
    simp [s₄, raftStep, raftStepCore, hs₃_ne L hpL.symm, ServerState.recvAppendEntriesReplyStep,
      hL_ct₁, hL_r₁]
  have hs₄_ne : ∀ q, q ≠ L → s₄.servers q = s₃.servers q := fun q hq =>
    raftStep_servers_ne s₃ _ (by simp [RaftAction.target?, hq.symm])
  refine ⟨s₄, canReach_trans hr₁ (canReach_trans hr₂₃
      (canReach_step (.recvAppendEntriesReply L t p true (logL.length + 1)) hrep)),
    fun q hqL hqp => by rw [hs₄_ne q hqL, hs₃_ne q hqp, hoth₁ q hqL hqp],
    by rw [hs₄_ne p hpL, hs₃_p], ?_,
    by rw [hs₄_L]; exact hL_r₁, by rw [hs₄_L]; exact hL_ct₁,
    by rw [hs₄_L, hL_log₁, hL_log], by rw [hs₄_L, hL_ci₁],
    by simp [hs₄_L], by simp [hs₄_L], fun q hqp => by simp [hs₄_L, hqp, hL_mi₁, hL_ni_ne₁ q hqp]⟩
  rw [hs₄_ne p hpL, hs₃_p]
  simpa [hL_log₁, hL_log] using logEntry?_mergeLog_fresh_tail hmat₁.1 hpi_le
    (fun x hx => hp_lt x (hp_log₁ ▸ hx))

private lemma raft_replicate_quorum_reach (L : P) (t : ℕ) (v : V) (logL : List (LogEntry V))
    (ps : List P) (hnodup : ps.Nodup) (hnotL : L ∉ ps) (s : RaftState P V)
    (hL_r : (s.servers L).role = .leader)
    (hL_ct : (s.servers L).currentTerm = t)
    (hL_log : (s.servers L).log = logL ++ [⟨t, v⟩])
    (hps_ct : ∀ p ∈ ps, (s.servers p).currentTerm = t)
    (hps_lt : ∀ p ∈ ps, ∀ x ∈ (s.servers p).log, x.term < t)
    (hps_ni : ∀ p ∈ ps, (s.servers L).nextIndex p - 1 ≤ logL.length) :
    ∃ s', raftLts.CanReach s s' ∧
      (∀ q, q ≠ L → q ∉ ps → s'.servers q = s.servers q) ∧
      (∀ p ∈ ps, (s'.servers p).currentTerm = t ∧
        logEntry? (s'.servers p).log (logL.length + 1) = some ⟨t, v⟩ ∧
        logL.length + 1 ≤ (s'.servers L).matchIndex p ∧
        logL.length + 2 ≤ (s'.servers L).nextIndex p) ∧
      (s'.servers L).role = .leader ∧
      (s'.servers L).currentTerm = t ∧
      (s'.servers L).log = logL ++ [⟨t, v⟩] ∧
      (s'.servers L).commitIndex = (s.servers L).commitIndex ∧
      (∀ q, q ∉ ps → (s'.servers L).matchIndex q = (s.servers L).matchIndex q ∧
        (s'.servers L).nextIndex q = (s.servers L).nextIndex q) := by
  induction ps generalizing s with
  | nil =>
    exact ⟨s, LTS.CanReach.refl _ s, fun _ _ _ => rfl, by simp, hL_r, hL_ct, hL_log, rfl,
      fun _ _ => ⟨rfl, rfl⟩⟩
  | cons p rest ih =>
    obtain ⟨hp_rest, hnd_rest⟩ := List.nodup_cons.mp hnodup
    have hpL : p ≠ L := fun h => hnotL (h ▸ List.mem_cons_self ..)
    have hnotL' : L ∉ rest := fun h => hnotL (List.mem_cons_of_mem p h)
    obtain ⟨s₁, hr₁, hoth₁, hp_ct₁, hp_ent₁, hL_r₁, hL_ct₁, hL_log₁, hL_ci₁, hmi_p₁, hni_p₁,
        hL_ne₁⟩ :=
      raft_replicate_follower_reach L p t v logL hpL s hL_r hL_ct hL_log
        (hps_ct p (List.mem_cons_self ..)) (hps_lt p (List.mem_cons_self ..))
        (hps_ni p (List.mem_cons_self ..))
    have hrest_eq : ∀ q ∈ rest, s₁.servers q = s.servers q := fun q hq =>
      hoth₁ q (fun h => hnotL' (h ▸ hq)) (fun h => hp_rest (h ▸ hq))
    obtain ⟨s', hr', hoth', hps', hL_r', hL_ct', hL_log', hL_ci', hL_ne'⟩ :=
      ih hnd_rest hnotL' s₁ hL_r₁ hL_ct₁ hL_log₁
        (fun q hq => hrest_eq q hq ▸ hps_ct q (List.mem_cons_of_mem p hq))
        (fun q hq => hrest_eq q hq ▸ hps_lt q (List.mem_cons_of_mem p hq))
        (fun q hq => (hL_ne₁ q fun h => hp_rest (h ▸ hq)).2 ▸ hps_ni q (List.mem_cons_of_mem p hq))
    refine ⟨s', canReach_trans hr₁ hr',
      fun q hqL hq => (hoth' q hqL fun h => hq (List.mem_cons_of_mem p h)).trans
        (hoth₁ q hqL fun h => hq (h ▸ List.mem_cons_self ..)),
      fun q hq => ?_, hL_r', hL_ct', hL_log', hL_ci'.trans hL_ci₁,
      fun q hq => ⟨(hL_ne' q fun h => hq (List.mem_cons_of_mem p h)).1.trans
          (hL_ne₁ q fun h => hq (h ▸ List.mem_cons_self ..)).1,
        (hL_ne' q fun h => hq (List.mem_cons_of_mem p h)).2.trans
          (hL_ne₁ q fun h => hq (h ▸ List.mem_cons_self ..)).2⟩⟩
    rcases List.mem_cons.mp hq with rfl | hqr
    · have hsame := hoth' q hpL hp_rest
      obtain ⟨hmi_eq, hni_eq⟩ := hL_ne' q hp_rest
      exact ⟨hsame ▸ hp_ct₁, hsame ▸ hp_ent₁, hmi_eq ▸ hmi_p₁, hni_eq ▸ hni_p₁⟩
    · exact hps' q hqr

private lemma raft_broadcastCommit_reach (L : P) (t : ℕ) (v : V) (logL : List (LogEntry V))
    (ps : List P) (hnodup : ps.Nodup) (hnotL : L ∉ ps) (s : RaftState P V)
    (hL_r : (s.servers L).role = .leader)
    (hL_ct : (s.servers L).currentTerm = t)
    (hL_log : (s.servers L).log = logL ++ [⟨t, v⟩])
    (hL_ci : (s.servers L).commitIndex = logL.length + 1)
    (hps : ∀ p ∈ ps, (s.servers p).currentTerm = t ∧
      logEntry? (s.servers p).log (logL.length + 1) = some ⟨t, v⟩ ∧
      logL.length + 2 ≤ (s.servers L).nextIndex p) :
    ∃ s', raftLts.CanReach s s' ∧
      s'.servers L = s.servers L ∧
      (∀ q, q ≠ L → q ∉ ps → s'.servers q = s.servers q) ∧
      ∀ p ∈ ps, AppliedAt s' p (logL.length + 1) ⟨t, v⟩ := by
  induction ps generalizing s with
  | nil => exact ⟨s, LTS.CanReach.refl _ s, rfl, fun _ _ _ => rfl, by simp⟩
  | cons p rest ih =>
    obtain ⟨hp_rest, hnd_rest⟩ := List.nodup_cons.mp hnodup
    have hpL : p ≠ L := fun h => hnotL (h ▸ List.mem_cons_self ..)
    have hnotL' : L ∉ rest := fun h => hnotL (List.mem_cons_of_mem p h)
    obtain ⟨hp_ct, hp_ent, hni_p⟩ := hps p (List.mem_cons_self ..)
    set idx := logL.length + 1
    have hlen_L : (s.servers L).log.length = idx := by simp [idx, hL_log]
    have hmin : min ((s.servers L).nextIndex p - 1) (s.servers L).log.length = idx := by
      rw [hlen_L]
      omega
    have hterm_L : logTerm (s.servers L).log idx = t := by
      rw [hL_log, logTerm_eq_of_logEntry?_some (logEntry?_append_singleton_last logL ⟨t, v⟩)]
    have hdrop_L : (s.servers L).log.drop idx = [] := List.drop_eq_nil_of_le (by omega)
    have hmat : LogMatchAt (s.servers p).log idx t :=
      ⟨logEntry?_some_le hp_ent, logTerm_eq_of_logEntry?_some hp_ent⟩
    obtain ⟨s₂, hr₂, hs₂_ne, hs₂_p, _⟩ := send_recv_appendEntries_reach hpL hL_r hL_ct
    simp only [hmin, hterm_L, hdrop_L, hL_ci, ServerState.recvAppendEntriesStep, hp_ct,
      lt_self_iff_false, ↓reduceIte, hmat, mergeLog_nil, List.length_nil, Nat.add_zero] at hs₂_p
    obtain ⟨s', hr', hL', hoth', hps'⟩ :=
      ih hnd_rest hnotL' s₂ (hs₂_ne L hpL.symm ▸ hL_r) (hs₂_ne L hpL.symm ▸ hL_ct)
        (hs₂_ne L hpL.symm ▸ hL_log) (hs₂_ne L hpL.symm ▸ hL_ci)
        (fun q hq => by
          rw [hs₂_ne q fun h => hp_rest (h ▸ hq), hs₂_ne L hpL.symm]
          exact hps q (List.mem_cons_of_mem p hq))
    refine ⟨s', canReach_trans hr₂ hr', hL'.trans (hs₂_ne L hpL.symm),
      fun q hqL hq => (hoth' q hqL fun h => hq (List.mem_cons_of_mem p h)).trans
        (hs₂_ne q fun h => hq (h ▸ List.mem_cons_self ..)),
      fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hqr
    · have hsame := hoth' q hpL hp_rest
      refine ⟨by omega, ?_, ?_⟩
      · simp [hsame, hs₂_p]
      · rw [hsame, hs₂_p]
        exact hp_ent
    · exact hps' q hqr

private lemma phase3_becomeLeader_append (L : P) (t : ℕ) (v : V) (logL : List (LogEntry V))
    (Q : Finset P) (hQ : Fintype.card P < 2 * Q.card)
    (s₂ : RaftState P V) (hrole₂ : (s₂.servers L).role = .candidate)
    (hct₂ : (s₂.servers L).currentTerm = t) (hlog₂ : (s₂.servers L).log = logL)
    (hsub : Q ⊆ (s₂.servers L).votesGranted) :
    let s₄ := raftStep (raftStep s₂ (.becomeLeader L)) (.clientRequest L v)
    raftLts.CanReach s₂ s₄ ∧
      (∀ q, q ≠ L → s₄.servers q = s₂.servers q) ∧
      (s₄.servers L).role = .leader ∧
      (s₄.servers L).currentTerm = t ∧
      (s₄.servers L).log = logL ++ [⟨t, v⟩] ∧
      (s₄.servers L).commitIndex = (s₂.servers L).commitIndex ∧
      (s₄.servers L).matchIndex L = logL.length + 1 ∧
      (∀ p, (s₄.servers L).nextIndex p - 1 ≤ logL.length) := by
  have hvg_maj : Fintype.card P < 2 * (s₂.servers L).votesGranted.card := by
    have := Finset.card_le_card hsub
    omega
  refine ⟨canReach_trans (canReach_step (.becomeLeader L) ⟨hrole₂, hvg_maj⟩)
      (canReach_step (.clientRequest L v) (by
        simp [raftEnabled, raftEnabledCore, raftStep, raftStepCore, ServerState.becomeLeaderStep])),
    fun q hq => by
      rw [raftStep_servers_ne _ _ (by simp [RaftAction.target?, hq.symm]),
        raftStep_servers_ne _ _ (by simp [RaftAction.target?, hq.symm])],
    ?_, ?_, ?_, ?_, ?_, fun _ => ?_⟩
  all_goals simp [raftStep, raftStepCore, ServerState.clientRequestStep,
    ServerState.becomeLeaderStep, hct₂, hlog₂]

private lemma phase5_advanceCommit (L : P) (t : ℕ) (v : V) (logL : List (LogEntry V))
    (Q : Finset P) (hQ : Fintype.card P < 2 * Q.card) (s₅ : RaftState P V)
    (hL_r : (s₅.servers L).role = .leader) (hL_ct : (s₅.servers L).currentTerm = t)
    (hL_log : (s₅.servers L).log = logL ++ [⟨t, v⟩])
    (hL_ci : (s₅.servers L).commitIndex ≤ logL.length)
    (hmatch : ∀ q ∈ Q, logL.length + 1 ≤ (s₅.servers L).matchIndex q) :
    let s₆ := raftStep s₅ (.advanceCommitIndex L (logL.length + 1))
    raftLts.CanReach s₅ s₆ ∧
      (∀ q, q ≠ L → s₆.servers q = s₅.servers q) ∧
      (s₆.servers L).role = .leader ∧
      (s₆.servers L).currentTerm = t ∧
      (s₆.servers L).log = logL ++ [⟨t, v⟩] ∧
      (s₆.servers L).commitIndex = logL.length + 1 ∧
      (s₆.servers L).nextIndex = (s₅.servers L).nextIndex := by
  have hadv : raftEnabled s₅ (.advanceCommitIndex L (logL.length + 1)) := by
    refine ⟨hL_r, by omega, by simp [hL_log], fun _ => ?_, ?_⟩
    · rw [hL_log, hL_ct,
        logTerm_eq_of_logEntry?_some (logEntry?_append_singleton_last logL ⟨t, v⟩)]
    · have hsub : Q ⊆ Finset.univ.filter
          fun q => logL.length + 1 ≤ (s₅.servers L).matchIndex q :=
        fun q hq => Finset.mem_filter.mpr ⟨Finset.mem_univ q, hmatch q hq⟩
      have := Finset.card_le_card hsub
      omega
  refine ⟨canReach_step (.advanceCommitIndex L (logL.length + 1)) hadv,
    fun q hq => raftStep_servers_ne s₅ _ (by simp [RaftAction.target?, hq.symm]),
    ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [raftStep, raftStepCore, hL_r, hL_ct, hL_log]

private lemma logEntry_term_lt_of_reachable {s₀ : RaftState P V} (hr₀ : RaftReachable s₀)
    {p : P} {t : ℕ} (ht : (s₀.servers p).currentTerm < t) {x : LogEntry V}
    (hx : x ∈ (s₀.servers p).log) : x.term < t := by
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hx
  exact lt_of_le_of_lt (raft_logEntry_term_le_currentTerm hr₀ p
    (by rw [logEntry?_succ, List.getElem?_eq_getElem hk, hget])) ht

end ReachabilityHelpers

/-- **Constructive Sole-Candidate Election and Commit Reachability Witness**
([OngaroOusterhout2014], §§5.2–5.3, Figure 2, locator not verified): from any reachable Raft state
`s₀` in the fixed-cluster, non-recovery model where a strict-majority quorum `Q` has a sole
candidate `L ∈ Q` whose log is at least as up-to-date as every server in `Q` and which starts a
fresh term `t` strictly above every server's term in `Q`, there exists an explicit finite `raftLts`
execution reaching a state `s'` in which `L` is leader in term `t`, has appended `⟨t, v⟩` at index
`(s₀.servers L).log.length + 1`, and every server in `Q` has committed (`AppliedAt`) that entry.

Note: this proves constructive existential finite reachability, not universal fair-execution or
timed post-GST liveness. -/
theorem raft_sole_candidate_elects_and_commits {P V : Type*}
    [Fintype P] [DecidableEq P] [DecidableEq V]
    {s₀ : RaftState P V} (hr₀ : RaftReachable s₀)
    {Q : Finset P} (hQ : Fintype.card P < 2 * Q.card)
    {L : P} (hLQ : L ∈ Q)
    {t : ℕ} (ht : ∀ p ∈ Q, (s₀.servers p).currentTerm < t)
    (hutd : ∀ p ∈ Q, LogUpToDate (lastLogTerm (s₀.servers L).log) (lastLogIndex (s₀.servers L).log)
      (lastLogTerm (s₀.servers p).log) (lastLogIndex (s₀.servers p).log))
    (v : V) :
    ∃ s' : RaftState P V,
      raftLts.CanReach s₀ s' ∧
      (s'.servers L).role = .leader ∧
      (s'.servers L).currentTerm = t ∧
      ∀ p ∈ Q, AppliedAt s' p ((s₀.servers L).log.length + 1) ⟨t, v⟩ := by
  set logL := (s₀.servers L).log
  set ps := (Q.erase L).toList
  have hnd : ps.Nodup := Finset.nodup_toList _
  have hnotL : L ∉ ps := by simp [ps]
  have hL_lt := ht L hLQ
  have hL_ci_le := raft_commitIndex_le_log_length hr₀ L
  obtain ⟨s₁, hr₁, hoth₁, hct₁, hrole₁, hlog₁, hci₁, hvg₁, hrv₁⟩ :=
    raft_startElections_reach s₀ L (t - (s₀.servers L).currentTerm - 1)
  have hct₁' : (s₁.servers L).currentTerm = t := by omega
  obtain ⟨s₂, hr₂, _, hps₂, hct₂, hrole₂, hlog₂, hci₂, hvg_sub₂, hvg_mem₂⟩ :=
    raft_collectVotes_reach L t ps hnd hnotL s₁ hct₁' hrole₁
      (by simpa [hct₁.symm.trans hct₁', hlog₁] using hrv₁)
      (fun p hp => by
        obtain ⟨hpL, hpQ⟩ := Finset.mem_erase.mp (Finset.mem_toList.mp hp)
        simpa [hoth₁ p hpL] using ht p hpQ)
      (fun p hp => by
        obtain ⟨hpL, hpQ⟩ := Finset.mem_erase.mp (Finset.mem_toList.mp hp)
        simpa [hoth₁ p hpL, hlog₁] using hutd p hpQ)
  set s₄ := raftStep (raftStep s₂ (.becomeLeader L)) (.clientRequest L v)
  obtain ⟨hr₃₄, hs₄_ne, hs₄_r, hs₄_ct, hs₄_log, hs₄_ci, hs₄_mi, hs₄_ni⟩ :=
    phase3_becomeLeader_append L t v logL Q hQ s₂ hrole₂ hct₂ (hlog₂.trans hlog₁) fun p hp => by
      by_cases hpL : p = L
      · subst p
        exact hvg_sub₂ (hvg₁ ▸ Finset.mem_singleton_self L)
      · exact hvg_mem₂ p (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hpL, hp⟩))
  obtain ⟨s₅, hr₅, _, hps₅, hL_r₅, hL_ct₅, hL_log₅, hL_ci₅, hL_ne₅⟩ :=
    raft_replicate_quorum_reach L t v logL ps hnd hnotL s₄ hs₄_r hs₄_ct hs₄_log
      (fun p hp => by
        rw [hs₄_ne p (Finset.mem_erase.mp (Finset.mem_toList.mp hp)).1]
        exact (hps₂ p hp).1)
      (fun p hp x hx => by
        obtain ⟨hpL, hpQ⟩ := Finset.mem_erase.mp (Finset.mem_toList.mp hp)
        rw [hs₄_ne p hpL, (hps₂ p hp).2, hoth₁ p hpL] at hx
        exact logEntry_term_lt_of_reachable hr₀ (ht p hpQ) hx)
      (fun p _ => hs₄_ni p)
  set s₆ := raftStep s₅ (.advanceCommitIndex L (logL.length + 1))
  obtain ⟨hr₅₆, hs₆_ne, hs₆_r, hs₆_ct, hs₆_log, hs₆_ci, hs₆_ni⟩ :=
    phase5_advanceCommit L t v logL Q hQ s₅ hL_r₅ hL_ct₅ hL_log₅
      (by rw [hL_ci₅, show (s₄.servers L).commitIndex = _ from hs₄_ci, hci₂, hci₁]
          exact hL_ci_le) fun q hq => by
      by_cases hqL : q = L
      · subst q
        rw [(hL_ne₅ L hnotL).1, hs₄_mi]
      · obtain ⟨_, _, hmi, _⟩ := hps₅ q (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hqL, hq⟩))
        exact hmi
  obtain ⟨s₇, hr₇, hL₇, _, hps₇⟩ :=
    raft_broadcastCommit_reach L t v logL ps hnd hnotL s₆ hs₆_r hs₆_ct hs₆_log hs₆_ci fun p hp => by
      obtain ⟨h1, h2, _, h4⟩ := hps₅ p hp
      have hpL := (Finset.mem_erase.mp (Finset.mem_toList.mp hp)).1
      exact ⟨by rwa [hs₆_ne p hpL], by rwa [hs₆_ne p hpL], by rwa [hs₆_ni]⟩
  refine ⟨s₇, canReach_trans hr₁ (canReach_trans hr₂ (canReach_trans hr₃₄
    (canReach_trans hr₅ (canReach_trans hr₅₆ hr₇)))), hL₇ ▸ hs₆_r, hL₇ ▸ hs₆_ct, fun p hp => ?_⟩
  by_cases hpL : p = L
  · subst p
    exact ⟨by omega, hL₇ ▸ hs₆_ci ▸ le_refl _, by
      rw [hL₇, hs₆_log]
      simp⟩
  · exact hps₇ p (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hpL, hp⟩))

end Cslib.Distributed.Raft
