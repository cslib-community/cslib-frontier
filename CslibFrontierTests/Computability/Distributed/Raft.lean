/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Distributed.Raft.Basic

/-!
# Raft Consensus Operational Tests

Kernel-checked execution traces and theorem applications for Ongaro–Ousterhout Raft
(`CslibFrontier.Computability.Distributed.Raft.Basic`):

* `Fin 3` computable `decide`-checked election, client append, replication, commit advancement,
  packet drop, and heartbeat dissemination trace.
* Direct instantiations of all five Figure-3 safety theorems (`raft_electionSafety`,
  `raft_leaderAppendOnly`, `raft_logMatching`, `raft_leaderCompleteness`,
  `raft_stateMachineSafety`) on the concrete `Fin 3` trace.
* Instantiations of the `Fin 5` Figure-8 counterexample (`exists_raft_figure8_safety_violation`)
  and post-GST sole-candidate progress theorem (`raft_sole_candidate_elects_and_commits`).
-/
set_option linter.privateModule false

namespace CslibFrontierTests.Distributed.Raft

open Cslib Cslib.Distributed.Raft

/-! ### Normalized computable `Fin 3` trace checker -/

private def normServer3 (sv : ServerState (Fin 3) ℕ) : ServerState (Fin 3) ℕ :=
  let m0 := sv.matchIndex 0
  let m1 := sv.matchIndex 1
  let m2 := sv.matchIndex 2
  let n0 := sv.nextIndex 0
  let n1 := sv.nextIndex 1
  let n2 := sv.nextIndex 2
  { sv with
    matchIndex := fun q =>
      match q.val with
      | 0 => m0 | 1 => m1 | _ => m2
    nextIndex := fun q =>
      match q.val with
      | 0 => n0 | 1 => n1 | _ => n2 }

private def normState3 (s : RaftState (Fin 3) ℕ) : RaftState (Fin 3) ℕ :=
  let s0 := normServer3 (s.servers 0)
  let s1 := normServer3 (s.servers 1)
  let s2 := normServer3 (s.servers 2)
  { msgs := s.msgs
    servers := fun q =>
      match q.val with
      | 0 => s0 | 1 => s1 | _ => s2 }

private lemma normServer3_eq (sv : ServerState (Fin 3) ℕ) : normServer3 sv = sv := by
  ext q
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rcases q with ⟨_ | _ | _ | n, hn⟩ <;> first | rfl | omega
  · rcases q with ⟨_ | _ | _ | n, hn⟩ <;> first | rfl | omega

private lemma normState3_eq (s : RaftState (Fin 3) ℕ) : normState3 s = s := by
  refine RaftState.ext rfl (funext fun q => ?_)
  rcases q with ⟨_ | _ | _ | n, hn⟩ <;> first | exact normServer3_eq _ | omega

private def validRaftTrace3 (s : RaftState (Fin 3) ℕ) :
    List (RaftAction (Fin 3) ℕ) → Bool
  | [] => true
  | act :: rest => decide (raftEnabled s act) && validRaftTrace3 (normState3 (raftStep s act)) rest

private def runRaftTrace3 (s : RaftState (Fin 3) ℕ) :
    List (RaftAction (Fin 3) ℕ) → RaftState (Fin 3) ℕ
  | [] => s
  | act :: rest => runRaftTrace3 (normState3 (raftStep s act)) rest

private def eqServer3 (a b : ServerState (Fin 3) ℕ) : Bool :=
  decide (a.currentTerm = b.currentTerm) &&
  decide (a.votedFor = b.votedFor) &&
  decide (a.log = b.log) &&
  decide (a.role = b.role) &&
  decide (a.votesGranted = b.votesGranted) &&
  decide (a.commitIndex = b.commitIndex) &&
  decide (a.matchIndex 0 = b.matchIndex 0 ∧ a.matchIndex 1 = b.matchIndex 1 ∧
    a.matchIndex 2 = b.matchIndex 2) &&
  decide (a.nextIndex 0 = b.nextIndex 0 ∧ a.nextIndex 1 = b.nextIndex 1 ∧
    a.nextIndex 2 = b.nextIndex 2)

private lemma eqServer3_eq {a b : ServerState (Fin 3) ℕ} (h : eqServer3 a b = true) : a = b := by
  simp only [eqServer3, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, hm0, hm1, hm2⟩, hn0, hn1, hn2⟩ := h
  cases a; cases b
  simp only at h1 h2 h3 h4 h5 h6 hm0 hm1 hm2 hn0 hn1 hn2
  congr 1
  · funext q
    rcases q with ⟨_ | _ | _ | n, hn⟩ <;> first | exact hm0 | exact hm1 | exact hm2 | omega
  · funext q
    rcases q with ⟨_ | _ | _ | n, hn⟩ <;> first | exact hn0 | exact hn1 | exact hn2 | omega

private def eqState3 (a b : RaftState (Fin 3) ℕ) : Bool :=
  decide (a.msgs = b.msgs) &&
  eqServer3 (a.servers 0) (b.servers 0) &&
  eqServer3 (a.servers 1) (b.servers 1) &&
  eqServer3 (a.servers 2) (b.servers 2)

private lemma eqState3_eq {a b : RaftState (Fin 3) ℕ} (h : eqState3 a b = true) : a = b := by
  simp only [eqState3, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hm, h0⟩, h1⟩, h2⟩ := h
  refine RaftState.ext hm (funext fun q => ?_)
  rcases q with ⟨_ | _ | _ | n, hn⟩ <;>
    first | exact eqServer3_eq h0 | exact eqServer3_eq h1 | exact eqServer3_eq h2 | omega

private lemma mTr_of_validRaftTrace3 (s : RaftState (Fin 3) ℕ) (xl : List (RaftAction (Fin 3) ℕ))
    (hv : validRaftTrace3 s xl = true) :
    raftLts.MTr s xl (runRaftTrace3 s xl) := by
  induction xl generalizing s with
  | nil => exact LTS.MTr.refl
  | cons act rest ih =>
    simp only [validRaftTrace3, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact LTS.MTr.stepL ⟨hv.1, normState3_eq (raftStep s act)⟩
      (ih (normState3 (raftStep s act)) hv.2)

/-! ### `Fin 3` election, replication, commit, and second-entry trace -/

/-- Phase A: server `0` wins term `1` from `{0, 1}`, appends `⟨1, 100⟩`, replicates it to server
`1`, advances `commitIndex` to `1`, notifies server `1` via heartbeat, and clears delivered
packets. -/
private def trace3PhaseA : List (RaftAction (Fin 3) ℕ) :=
  [ .startElection 0
  , .recvRequestVote 1 1 0 0 0
  , .recvRequestVoteReply 0 1 1 true
  , .drop (.requestVote 1 0 0 0)
  , .drop (.requestVoteReply 1 1 0 true)
  , .becomeLeader 0
  , .clientRequest 0 100
  , .sendAppendEntries 0 1
  , .recvAppendEntries 1 1 0 0 0 [⟨1, 100⟩] 0
  , .recvAppendEntriesReply 0 1 1 true 1
  , .drop (.appendEntries 1 0 0 0 [⟨1, 100⟩] 0)
  , .advanceCommitIndex 0 1
  , .sendAppendEntries 0 1
  , .recvAppendEntries 1 1 0 1 1 [] 1
  , .drop (.appendEntries 1 0 1 1 [] 1) ]

/-- Phase B: leader `0` appends a second entry `⟨1, 200⟩`, replicates it to server `2`, and commits
index `2`. -/
private def trace3PhaseB : List (RaftAction (Fin 3) ℕ) :=
  [ .clientRequest 0 200
  , .sendAppendEntries 0 2
  , .recvAppendEntries 2 1 0 0 0 [⟨1, 100⟩, ⟨1, 200⟩] 1
  , .recvAppendEntriesReply 0 1 2 true 2
  , .advanceCommitIndex 0 2
  , .sendAppendEntries 0 2
  , .recvAppendEntries 2 1 0 2 1 [] 2 ]

private def trace3Mid : RaftState (Fin 3) ℕ :=
  { msgs := {.appendEntriesReply 1 1 0 true 1}
    servers := fun q =>
      match q.val with
      | 0 =>
        { currentTerm := 1
          votedFor := some 0
          log := [⟨1, 100⟩]
          role := .leader
          votesGranted := {0, 1}
          commitIndex := 1
          matchIndex := fun r => match r.val with | 0 => 1 | 1 => 1 | _ => 0
          nextIndex := fun r => match r.val with | 0 => 1 | 1 => 2 | _ => 1 }
      | 1 =>
        { currentTerm := 1
          votedFor := some 0
          log := [⟨1, 100⟩]
          role := .follower
          votesGranted := ∅
          commitIndex := 1
          matchIndex := fun _ => 0
          nextIndex := fun _ => 1 }
      | _ => raftInitServer }

private def trace3End : RaftState (Fin 3) ℕ :=
  runRaftTrace3 trace3Mid trace3PhaseB

private lemma trace3PhaseA_valid : validRaftTrace3 raftInitState trace3PhaseA = true := by
  decide

private lemma trace3Mid_eq : runRaftTrace3 raftInitState trace3PhaseA = trace3Mid :=
  eqState3_eq (by decide)

private lemma trace3PhaseB_valid : validRaftTrace3 trace3Mid trace3PhaseB = true := by
  decide

private lemma trace3Mid_mTr : raftLts.MTr raftInitState trace3PhaseA trace3Mid :=
  trace3Mid_eq ▸ mTr_of_validRaftTrace3 raftInitState trace3PhaseA trace3PhaseA_valid

private lemma trace3End_mTr_from_mid : raftLts.MTr trace3Mid trace3PhaseB trace3End :=
  mTr_of_validRaftTrace3 trace3Mid trace3PhaseB trace3PhaseB_valid

private lemma trace3Mid_reachable : RaftReachable trace3Mid :=
  ⟨trace3PhaseA, trace3Mid_mTr⟩

private lemma trace3Mid_canReach_end : raftLts.CanReach trace3Mid trace3End :=
  ⟨trace3PhaseB, trace3End_mTr_from_mid⟩

example :
    (trace3Mid.servers 0).role = .leader ∧
      (trace3Mid.servers 0).currentTerm = 1 ∧
      AppliedAt trace3Mid 0 1 ⟨1, 100⟩ ∧
      AppliedAt trace3Mid 1 1 ⟨1, 100⟩ := by
  decide

example :
    (trace3End.servers 0).role = .leader ∧
      (trace3End.servers 0).currentTerm = 1 ∧
      AppliedAt trace3End 0 2 ⟨1, 200⟩ ∧
      AppliedAt trace3End 2 1 ⟨1, 100⟩ ∧
      AppliedAt trace3End 2 2 ⟨1, 200⟩ := by
  decide

/-! ### Exercising all five Figure-3 safety theorems -/

/-- Election Safety instantiated on the `Fin 3` execution. -/
example (p q : Fin 3)
    (hp : (trace3Mid.servers p).role = .leader ∧ (trace3Mid.servers p).currentTerm = 1)
    (hq : (trace3End.servers q).role = .leader ∧ (trace3End.servers q).currentTerm = 1) :
    p = q :=
  raft_electionSafety trace3Mid_reachable trace3Mid_canReach_end hp hq

/-- Leader Append-Only instantiated on the `Fin 3` execution. -/
example : (trace3Mid.servers 0).log <+: (trace3End.servers 0).log :=
  raft_leaderAppendOnly trace3Mid_reachable trace3Mid_canReach_end (t := 1) (by decide) (by decide)

/-- Log Matching instantiated on servers `1` (`trace3Mid`) and `2` (`trace3End`). -/
example : (trace3Mid.servers 1).log.take 1 = (trace3End.servers 2).log.take 1 :=
  raft_logMatching trace3Mid_reachable trace3Mid_canReach_end
    (i := 1) (e₁ := ⟨1, 100⟩) (e₂ := ⟨1, 100⟩) (by decide) (by decide) rfl

/-- Leader Completeness instantiated on `trace3Mid` for any future higher-term leader. -/
example {xl₂ : List (RaftAction (Fin 3) ℕ)} {s₂ : RaftState (Fin 3) ℕ}
    (hmtr₂ : raftLts.MTr trace3Mid xl₂ s₂) {q : Fin 3} {t' : ℕ}
    (hlead : (s₂.servers q).role = .leader ∧ (s₂.servers q).currentTerm = t')
    (hlt : 1 < t') :
    logEntry? (s₂.servers q).log 1 = some ⟨1, 100⟩ := by
  have hcomm : CommittedAt (raftTraceMsgs trace3PhaseA) trace3Mid 1 1 ⟨1, 100⟩ := by
    refine ⟨0, by decide, by decide, 1, le_refl 1, by decide, by decide,
      ⟨{0, 1}, by decide, fun v hv => ?_⟩, by decide⟩
    rcases Finset.mem_insert.mp hv with rfl | hv1
    · exact Or.inl rfl
    · rw [Finset.mem_singleton.mp hv1]
      exact Or.inr ⟨1, le_refl 1, mem_raftTraceMsgs_of_mem_msgs trace3Mid_mTr (by decide)⟩
  exact raft_leaderCompleteness trace3Mid_mTr hmtr₂ hcomm hlead hlt

/-- State Machine Safety instantiated on `trace3Mid` and `trace3End`. -/
example {e₁ e₂ : LogEntry ℕ}
    (h₁ : AppliedAt trace3Mid 1 1 e₁) (h₂ : AppliedAt trace3End 2 1 e₂) :
    e₁ = e₂ :=
  raft_stateMachineSafety trace3Mid_reachable trace3Mid_canReach_end h₁ h₂

/-! ### Exercising Figure-8 counterexample and post-GST liveness -/

/-- Paired `Fin 5` Figure-8 safety violation witness. -/
example :
    ∃ (sPre s₁ s₂ : RaftState (Fin 5) ℕ) (p q : Fin 5) (i : ℕ) (e₁ e₂ : LogEntry ℕ),
      RaftNoCurrentTermReachable sPre ∧
      RaftNoCurrentTermCommit.Tr sPre (.advanceCommitIndex p i) s₁ ∧
      ¬ raftEnabled sPre (.advanceCommitIndex p i) ∧
      RaftNoCurrentTermCommit.CanReach s₁ s₂ ∧
      (s₁.servers p).role = .leader ∧ (s₁.servers p).currentTerm = 4 ∧
      (s₂.servers q).role = .leader ∧ (s₂.servers q).currentTerm = 5 ∧
      AppliedAt s₁ p i e₁ ∧ AppliedAt s₂ q i e₂ ∧ e₁ ≠ e₂ ∧ e₁.cmd ≠ e₂.cmd :=
  exists_raft_figure8_safety_violation

/-- Post-GST sole-candidate election and commit progress from `trace3End` with server `2` taking
over in term `2` on quorum `{0, 2}`. -/
example :
    ∃ s' : RaftState (Fin 3) ℕ,
      raftLts.CanReach trace3End s' ∧
      (s'.servers 2).role = .leader ∧
      (s'.servers 2).currentTerm = 2 ∧
      ∀ p ∈ ({0, 2} : Finset (Fin 3)), AppliedAt s' p 3 ⟨2, 300⟩ :=
  raft_sole_candidate_elects_and_commits
    (trace3Mid_reachable.trans trace3Mid_canReach_end)
    (Q := {0, 2}) (by decide) (by decide)
    (t := 2) (by decide) (by decide) 300

end CslibFrontierTests.Distributed.Raft
