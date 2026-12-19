/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Raft.Shadow

/-!
# Internal Layer-1 Term, Voting, and Election Invariant for Raft Safety

Internal inductive invariant `RaftTermInv` tracking term monotonicity, single-vote-per-term
uniqueness, candidate/voter log snapshots, and leader election uniqueness over the non-dropping
shadow LTS (`CslibFrontier.Computability.Distributed.Raft.Shadow`); not re-exported by
`CslibFrontier.Computability.Distributed.Raft.Basic`.

## Main definitions

* `Cslib.Distributed.Raft.RaftTermInv`: Layer-1 inductive invariant on `RaftShadow`.

## Main results

* `Cslib.Distributed.Raft.becomeLeader_elected_none`: no server has already been elected in a
  candidate's term when it holds a strict-majority quorum of granted votes.
* `Cslib.Distributed.Raft.shadowStep_votedIn_mono`,
  `Cslib.Distributed.Raft.shadowStep_candLog_mono`,
  `Cslib.Distributed.Raft.shadowStep_voterLog_mono`,
  `Cslib.Distributed.Raft.shadowStep_elected_mono`,
  `Cslib.Distributed.Raft.shadowStep_leaderLog_mono`: shadow-history monotonicity lemmas.
* `Cslib.Distributed.Raft.raftTermInv_init`, `Cslib.Distributed.Raft.raftTermInv_step`: inductive
  soundness of `RaftTermInv`.
-/

public section

namespace Cslib.Distributed.Raft

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]

/-- Layer 1 inductive invariant: term bounds, single-vote-per-term uniqueness, candidate and voter
log snapshots, and per-term election uniqueness. -/
structure RaftTermInv (sh : RaftShadow P V) : Prop where
  /-- Recorded vote in term `t` has `0 < t ≤ currentTerm` and matches `votedFor` while in `t`. -/
  votedIn_bound : ∀ t v c, sh.votedIn t v = some c →
    0 < t ∧ t ≤ (sh.state.servers v).currentTerm ∧
      (t = (sh.state.servers v).currentTerm → (sh.state.servers v).votedFor = some c)
  /-- Any non-`none` operational `votedFor` is recorded in `votedIn`. -/
  votedFor_eq : ∀ v c, (sh.state.servers v).votedFor = some c →
    sh.votedIn (sh.state.servers v).currentTerm v = some c
  /-- Every candidate snapshot has positive term `≤ currentTerm`, self-vote, and equals `log`
  while the server remains a candidate in that term. -/
  candLog_inv : ∀ t c L, sh.candLog t c = some L →
    0 < t ∧ t ≤ (sh.state.servers c).currentTerm ∧ sh.votedIn t c = some c ∧
      (t = (sh.state.servers c).currentTerm → (sh.state.servers c).role = .candidate →
        (sh.state.servers c).log = L)
  /-- Every `RequestVote` message carries the exact `(length, lastLogTerm)` of `candLog`. -/
  rv_msg_inv : ∀ t c idx lt, RaftMsg.requestVote t c idx lt ∈ sh.state.msgs →
    ∃ L, sh.candLog t c = some L ∧ idx = L.length ∧ lt = lastLogTerm L
  /-- Every recorded vote witnesses `LogUpToDate` of the candidate's log over the voter's log. -/
  voterLog_inv : ∀ t v c, sh.votedIn t v = some c →
    ∃ Lc Lv, sh.candLog t c = some Lc ∧ sh.voterLog t v = some Lv ∧
      LogUpToDate (lastLogTerm Lc) Lc.length (lastLogTerm Lv) Lv.length
  /-- Every granting `RequestVote` reply witnesses a recorded vote in `votedIn`. -/
  rv_reply_inv : ∀ t v c, RaftMsg.requestVoteReply t v c true ∈ sh.state.msgs →
    sh.votedIn t v = some c
  /-- Active candidates have positive term, self-vote, no prior self-election, a candidate log
  snapshot, and valid recorded votes for every member of `votesGranted`. -/
  cand_inv : ∀ c, (sh.state.servers c).role = .candidate →
    0 < (sh.state.servers c).currentTerm ∧
      (sh.state.servers c).votedFor = some c ∧
      sh.elected (sh.state.servers c).currentTerm ≠ some c ∧
      (∃ L, sh.candLog (sh.state.servers c).currentTerm c = some L) ∧
      (∀ v ∈ (sh.state.servers c).votesGranted,
        sh.votedIn (sh.state.servers c).currentTerm v = some c)
  /-- Active leaders have positive term, match `elected` and `leaderLog`, and self-voted. -/
  leader_inv : ∀ p, (sh.state.servers p).role = .leader →
    0 < (sh.state.servers p).currentTerm ∧
      sh.elected (sh.state.servers p).currentTerm = some p ∧
      sh.leaderLog (sh.state.servers p).currentTerm = some (sh.state.servers p).log ∧
      (sh.state.servers p).votedFor = some p
  /-- Every elected leader has positive term, prefix extension from `candLog` to `leaderLog`, and a
  strict-majority winning vote quorum. -/
  elected_inv : ∀ t p, sh.elected t = some p →
    0 < t ∧ t ≤ (sh.state.servers p).currentTerm ∧
      (∃ L₀ L, sh.candLog t p = some L₀ ∧ sh.leaderLog t = some L ∧ L₀ <+: L) ∧
      Fintype.card P < 2 * (sh.leaderVotes t).card ∧
      (∀ v ∈ sh.leaderVotes t, sh.votedIn t v = some p)
  /-- Every recorded `leaderLog` corresponds to an elected leader for that term. -/
  leaderLog_elected : ∀ t L, sh.leaderLog t = some L → ∃ p, sh.elected t = some p

omit [DecidableEq P] [DecidableEq V] in
/-- A server's term is at least every term in which it has cast a vote. -/
theorem RaftTermInv.votedIn_term_le {sh : RaftShadow P V} (ht : RaftTermInv sh)
    {t : ℕ} {v c : P} (h : sh.votedIn t v = some c) : t ≤ (sh.state.servers v).currentTerm := by
  obtain ⟨_, hle, _⟩ := ht.votedIn_bound t v c h
  exact hle

omit [DecidableEq P] [DecidableEq V] in
/-- An active leader is the unique elected leader for its current term. -/
theorem RaftTermInv.leader_elected {sh : RaftShadow P V} (ht : RaftTermInv sh)
    {p : P} (h : (sh.state.servers p).role = .leader) :
    sh.elected (sh.state.servers p).currentTerm = some p := by
  obtain ⟨_, hel, _, _⟩ := ht.leader_inv p h
  exact hel

omit [DecidableEq P] [DecidableEq V] in
/-- An active leader's log equals the recorded `leaderLog` for its current term. -/
theorem RaftTermInv.leader_log {sh : RaftShadow P V} (ht : RaftTermInv sh)
    {p : P} (h : (sh.state.servers p).role = .leader) :
    sh.leaderLog (sh.state.servers p).currentTerm = some (sh.state.servers p).log := by
  obtain ⟨_, _, hL, _⟩ := ht.leader_inv p h
  exact hL

omit [DecidableEq P] [DecidableEq V] in
/-- An active candidate's log matches its recorded `candLog` snapshot for its current term. -/
theorem RaftTermInv.candLog_eq {sh : RaftShadow P V} (ht : RaftTermInv sh)
    {c : P} {L : List (LogEntry V)} (hrole : (sh.state.servers c).role = .candidate)
    (hL : sh.candLog (sh.state.servers c).currentTerm c = some L) :
    (sh.state.servers c).log = L := by
  obtain ⟨_, _, _, heq⟩ := ht.candLog_inv _ c L hL
  exact heq rfl hrole

/-! ### Shared shadow-history monotonicity lemmas -/

omit [DecidableEq P] [DecidableEq V] in
/-- When candidate `p` holds a strict majority of granted votes, no leader has been elected in `p`'s
term yet. -/
theorem becomeLeader_elected_none {sh : RaftShadow P V} (ht : RaftTermInv sh) {p : P}
    (hen : (sh.state.servers p).role = .candidate ∧
      Fintype.card P < 2 * (sh.state.servers p).votesGranted.card) :
    sh.elected (sh.state.servers p).currentTerm = none := by
  classical
  obtain ⟨_, _, hel_ne, _, hvotes⟩ := ht.cand_inv p hen.1
  cases h : sh.elected (sh.state.servers p).currentTerm with
  | none => rfl
  | some q =>
    exfalso
    obtain ⟨_, _, _, hQq, hvq⟩ := ht.elected_inv _ q h
    obtain ⟨v, hv⟩ := majority_inter_nonempty hen.2 hQq
    obtain ⟨hv1, hv2⟩ := Finset.mem_inter.mp hv
    exact hel_ne ((Option.some.inj ((hvotes v hv1).symm.trans (hvq v hv2))) ▸ h)

/-- Recorded votes in `votedIn` are never overwritten across `shadowStep`. -/
theorem shadowStep_votedIn_mono {sh : RaftShadow P V} (ht : RaftTermInv sh)
    (act : RaftAction P V) {t : ℕ} {v c : P} (h : sh.votedIn t v = some c) :
    (shadowStep sh act).votedIn t v = some c := by
  cases act with
  | startElection p =>
    dsimp only [shadowStep]
    split_ifs with h1
    · obtain ⟨ht_eq, rfl⟩ := h1
      have := ht.votedIn_term_le h
      omega
    · exact h
  | recvRequestVote p term cand idx lt =>
    dsimp only [shadowStep]
    split_ifs with h1
    · dsimp only
      split_ifs with h2
      · obtain ⟨rfl, rfl⟩ := h2
        rw [h1.2] at h
        cases h
      · exact h
    · exact h
  | _ => exact h

/-- Candidate log snapshots in `candLog` are never overwritten across `shadowStep`. -/
theorem shadowStep_candLog_mono {sh : RaftShadow P V} (ht : RaftTermInv sh)
    (act : RaftAction P V) {t : ℕ} {c : P} {L : List (LogEntry V)} (h : sh.candLog t c = some L) :
    (shadowStep sh act).candLog t c = some L := by
  cases act with
  | startElection p =>
    dsimp only [shadowStep]
    split_ifs with h1
    · obtain ⟨ht_eq, rfl⟩ := h1
      obtain ⟨_, hle, _, _⟩ := ht.candLog_inv t c L h
      omega
    · exact h
  | recvRequestVote _ _ _ _ _ =>
    dsimp only [shadowStep]
    split_ifs <;> exact h
  | _ => exact h

/-- Voter log snapshots for already-cast votes are never overwritten across `shadowStep`. -/
theorem shadowStep_voterLog_mono {sh : RaftShadow P V} (ht : RaftTermInv sh)
    (act : RaftAction P V) {t : ℕ} {v c : P} {Lv : List (LogEntry V)}
    (hv : sh.votedIn t v = some c) (h : sh.voterLog t v = some Lv) :
    (shadowStep sh act).voterLog t v = some Lv := by
  cases act with
  | startElection p =>
    dsimp only [shadowStep]
    split_ifs with h1
    · obtain ⟨ht_eq, rfl⟩ := h1
      have := ht.votedIn_term_le hv
      omega
    · exact h
  | recvRequestVote p term cand idx lt =>
    dsimp only [shadowStep]
    split_ifs with h1
    · dsimp only
      split_ifs with h2
      · obtain ⟨rfl, rfl⟩ := h2
        rw [h1.2] at hv
        cases hv
      · exact h
    · exact h
  | _ => exact h

/-- Elected leaders per term are permanent across enabled `shadowStep` transitions. -/
theorem shadowStep_elected_mono {sh : RaftShadow P V} (ht : RaftTermInv sh)
    {act : RaftAction P V} (hen : raftEnabled sh.state act) {t : ℕ} {p : P}
    (h : sh.elected t = some p) : (shadowStep sh act).elected t = some p := by
  cases act with
  | becomeLeader q =>
    have hnone := becomeLeader_elected_none ht hen
    have hne : t ≠ (sh.state.servers q).currentTerm := fun heq => by
      rw [heq, hnone] at h
      cases h
    dsimp only [shadowStep]
    simp [hne, h]
  | recvRequestVote _ _ _ _ _ =>
    dsimp only [shadowStep]
    split_ifs <;> exact h
  | _ => exact h

/-- Leader logs per term only grow by suffix append across enabled `shadowStep` transitions. -/
theorem shadowStep_leaderLog_mono {sh : RaftShadow P V} (ht : RaftTermInv sh)
    {act : RaftAction P V} (hen : raftEnabled sh.state act) {t : ℕ} {L : List (LogEntry V)}
    (h : sh.leaderLog t = some L) :
    ∃ L', (shadowStep sh act).leaderLog t = some L' ∧ L <+: L' := by
  cases act with
  | becomeLeader q =>
    obtain ⟨p, hp⟩ := ht.leaderLog_elected t L h
    have hnone := becomeLeader_elected_none ht hen
    have hne : t ≠ (sh.state.servers q).currentTerm := fun heq => by
      rw [heq, hnone] at hp
      cases hp
    exact ⟨L, by dsimp only [shadowStep]; simp [hne, h], List.prefix_refl _⟩
  | clientRequest q cmd =>
    dsimp only [shadowStep]
    by_cases heq : t = (sh.state.servers q).currentTerm
    · subst heq
      have hEq : L = (sh.state.servers q).log :=
        Option.some.inj (h.symm.trans (ht.leader_log hen))
      subst hEq
      exact ⟨(sh.state.servers q).log ++ [⟨(sh.state.servers q).currentTerm, cmd⟩],
        by simp, List.prefix_append _ _⟩
    · exact ⟨L, by simp [heq, h], List.prefix_refl _⟩
  | recvRequestVote _ _ _ _ _ =>
    exact ⟨L, by dsimp only [shadowStep]; split_ifs <;> exact h, List.prefix_refl _⟩
  | _ => exact ⟨L, h, List.prefix_refl _⟩

/-! ### Preservation of `RaftTermInv` -/

private lemma recvRequestVote_grant_votedIn {sh : RaftShadow P V} (ht : RaftTermInv sh)
    {p : P} {term : ℕ} {cand : P} {idx lt : ℕ}
    (hgr : rvGrantPred (sh.state.servers p) term cand idx lt) :
    (shadowStep sh (.recvRequestVote p term cand idx lt)).votedIn term p = some cand := by
  by_cases h1 : rvGrantPred (sh.state.servers p) term cand idx lt ∧ sh.votedIn term p = none
  · simp [shadowStep, h1]
  · simp only [shadowStep, h1, ↓reduceIte]
    have hne : sh.votedIn term p ≠ none := fun hn => h1 ⟨hgr, hn⟩
    obtain ⟨c₀, hc₀⟩ := Option.ne_none_iff_exists'.mp hne
    obtain ⟨_, hble, hbeq⟩ := ht.votedIn_bound term p c₀ hc₀
    obtain ⟨hgt, hgv, _⟩ := hgr
    have hsd := stepTermDown_eq_self (by omega : ¬ (sh.state.servers p).currentTerm < term)
    have hvf : (sh.state.servers p).votedFor = some c₀ := hbeq (by rw [hsd] at hgt; exact hgt)
    rw [hsd, hvf] at hgv
    rcases hgv with h | h <;> cases h
    exact hc₀

private lemma votedIn_bound_old {sh : RaftShadow P V} (ht : RaftTermInv sh)
    (act : RaftAction P V) {t : ℕ} {v c : P} (hold : sh.votedIn t v = some c) :
    0 < t ∧ t ≤ ((shadowStep sh act).state.servers v).currentTerm ∧
      (t = ((shadowStep sh act).state.servers v).currentTerm →
        ((shadowStep sh act).state.servers v).votedFor = some c) := by
  obtain ⟨h1, h2, h3⟩ := ht.votedIn_bound t v c hold
  refine ⟨h1, le_trans h2 (shadowStep_currentTerm_le sh act v), fun heq => ?_⟩
  have hle := shadowStep_currentTerm_le sh act v
  have hsame :
      ((shadowStep sh act).state.servers v).currentTerm = (sh.state.servers v).currentTerm := by
    omega
  have hvf : (sh.state.servers v).votedFor = some c := h3 (by omega)
  rcases shadowStep_votedFor_of_same_term hsame with
    hkeep | ⟨term, cand, idx, lt, _, hgr, hsd, hnew⟩
  · rw [hkeep, hvf]
  · obtain ⟨_, hgv, _⟩ := hgr
    rw [hsd, hvf] at hgv
    rcases hgv with h | h <;> cases h
    exact hnew

/-- Preservation of `RaftTermInv.votedIn_bound` across an enabled `shadowStep`. -/
theorem votedIn_bound_step {sh : RaftShadow P V} (ht : RaftTermInv sh)
    {act : RaftAction P V} (hen : raftEnabled sh.state act) {t : ℕ} {v c : P}
    (h : (shadowStep sh act).votedIn t v = some c) :
    0 < t ∧ t ≤ ((shadowStep sh act).state.servers v).currentTerm ∧
      (t = ((shadowStep sh act).state.servers v).currentTerm →
        ((shadowStep sh act).state.servers v).votedFor = some c) := by
  cases act with
  | startElection p =>
    dsimp only [shadowStep] at h
    split_ifs at h with h1
    · cases h
      obtain ⟨rfl, rfl⟩ := h1
      rw [shadowStep_state]
      simp [raftStepCore, ServerState.startElectionStep]
    · exact votedIn_bound_old ht _ h
  | recvRequestVote p term cand idx lt =>
    obtain ⟨Lc, hLc, _, _⟩ := ht.rv_msg_inv term cand idx lt hen
    have hpos : 0 < term := (ht.candLog_inv term cand Lc hLc).1
    dsimp only [shadowStep] at h
    split_ifs at h with h1
    · dsimp only at h
      split_ifs at h with h2
      · cases h
        obtain ⟨rfl, rfl⟩ := h2
        rw [shadowStep_state]
        dsimp only [raftStepCore]
        obtain ⟨hgr, _⟩ := h1
        simp only [↓reduceIte, recvRequestVoteStep_def, hgr, ↓reduceIte]
        exact ⟨hpos, by have := hgr.1; omega, fun _ => trivial⟩
      · exact votedIn_bound_old ht _ h
    · exact votedIn_bound_old ht _ h
  | _ => exact votedIn_bound_old ht _ h

private lemma votedFor_eq_step {sh : RaftShadow P V} (ht : RaftTermInv sh)
    (act : RaftAction P V) {v c : P}
    (h : ((shadowStep sh act).state.servers v).votedFor = some c) :
    (shadowStep sh act).votedIn ((shadowStep sh act).state.servers v).currentTerm v = some c := by
  rcases shadowStep_votedFor_eq_some h with
    ⟨rfl, rfl, hct⟩ | ⟨term, idx, lt, rfl, hgr, hct⟩ | ⟨hct, hold⟩
  · rw [hct]
    simp [shadowStep]
  · rw [hct]
    exact recvRequestVote_grant_votedIn ht hgr
  · rw [hct]
    exact shadowStep_votedIn_mono ht act (ht.votedFor_eq v c hold)

/-- Preservation of `RaftTermInv.candLog_inv` across an enabled `shadowStep`. -/
theorem candLog_inv_step {sh : RaftShadow P V} (ht : RaftTermInv sh)
    {act : RaftAction P V} (hen : raftEnabled sh.state act)
    {t : ℕ} {c : P} {L : List (LogEntry V)}
    (h : (shadowStep sh act).candLog t c = some L) :
    0 < t ∧ t ≤ ((shadowStep sh act).state.servers c).currentTerm ∧
      (shadowStep sh act).votedIn t c = some c ∧
      (t = ((shadowStep sh act).state.servers c).currentTerm →
        ((shadowStep sh act).state.servers c).role = .candidate →
        ((shadowStep sh act).state.servers c).log = L) := by
  have hold_case : sh.candLog t c = some L →
      0 < t ∧ t ≤ ((shadowStep sh act).state.servers c).currentTerm ∧
      (shadowStep sh act).votedIn t c = some c ∧
      (t = ((shadowStep sh act).state.servers c).currentTerm →
        ((shadowStep sh act).state.servers c).role = .candidate →
        ((shadowStep sh act).state.servers c).log = L) := fun hold => by
    obtain ⟨h1, h2, h3, h4⟩ := ht.candLog_inv t c L hold
    refine ⟨h1, le_trans h2 (shadowStep_currentTerm_le sh act c),
      shadowStep_votedIn_mono ht act h3, fun hteq hrc => ?_⟩
    rcases shadowStep_role_candidate_cases hen hrc with
      rfl | ⟨_, _, rfl, _, hrc0, hsv⟩ | ⟨hrc0, hct, hlog, _, _⟩
    · rw [shadowStep_state] at hteq
      simp [raftStepCore, ServerState.startElectionStep] at hteq
      omega
    · rw [hsv] at hteq ⊢
      exact h4 hteq hrc0
    · rw [hlog]
      exact h4 (hteq.trans hct) hrc0
  cases act with
  | startElection p =>
    dsimp only [shadowStep] at h
    split_ifs at h with h1
    · cases h
      obtain ⟨rfl, rfl⟩ := h1
      dsimp only [shadowStep, raftStepCore, ServerState.startElectionStep]
      simp
    · exact hold_case h
  | recvRequestVote _ _ _ _ _ =>
    exact hold_case (by dsimp only [shadowStep] at h; split_ifs at h <;> exact h)
  | _ => exact hold_case h

/-- Preservation of `RaftTermInv.voterLog_inv` across an enabled `shadowStep`. -/
theorem voterLog_inv_step {sh : RaftShadow P V} (ht : RaftTermInv sh)
    {act : RaftAction P V} (hen : raftEnabled sh.state act) {t : ℕ} {v c : P}
    (h : (shadowStep sh act).votedIn t v = some c) :
    ∃ Lc Lv, (shadowStep sh act).candLog t c = some Lc ∧
      (shadowStep sh act).voterLog t v = some Lv ∧
      LogUpToDate (lastLogTerm Lc) Lc.length (lastLogTerm Lv) Lv.length := by
  have hold_case : sh.votedIn t v = some c →
      ∃ Lc Lv, (shadowStep sh act).candLog t c = some Lc ∧
      (shadowStep sh act).voterLog t v = some Lv ∧
      LogUpToDate (lastLogTerm Lc) Lc.length (lastLogTerm Lv) Lv.length := fun hold => by
    obtain ⟨Lc, Lv, hLc, hLv, hutd⟩ := ht.voterLog_inv t v c hold
    exact ⟨Lc, Lv, shadowStep_candLog_mono ht act hLc, shadowStep_voterLog_mono ht act hold hLv,
      hutd⟩
  cases act with
  | startElection p =>
    dsimp only [shadowStep] at h
    split_ifs at h with h1
    · cases h
      obtain ⟨rfl, rfl⟩ := h1
      exact ⟨(sh.state.servers v).log, (sh.state.servers v).log,
        by simp [shadowStep], by simp [shadowStep], LogUpToDate.refl _ _⟩
    · exact hold_case h
  | recvRequestVote p term cand idx lt =>
    obtain ⟨Lc_rv, hLc_rv, hidx, hlt⟩ := ht.rv_msg_inv term cand idx lt hen
    dsimp only [shadowStep] at h
    split_ifs at h with h1
    · dsimp only at h
      split_ifs at h with h2
      · cases h
        obtain ⟨rfl, rfl⟩ := h2
        refine ⟨Lc_rv, (sh.state.servers v).log, shadowStep_candLog_mono ht _ hLc_rv,
          by dsimp only [shadowStep]; simp [h1], ?_⟩
        obtain ⟨⟨_, _, hutd⟩, _⟩ := h1
        rw [stepTermDown_log] at hutd
        simpa [hidx, hlt, lastLogIndex] using hutd
      · exact hold_case h
    · exact hold_case h
  | _ => exact hold_case h

/-- Preservation of `RaftTermInv.cand_inv` across an enabled `shadowStep`. -/
theorem cand_inv_step {sh : RaftShadow P V} (ht : RaftTermInv sh)
    {act : RaftAction P V} (hen : raftEnabled sh.state act) {c : P}
    (hrc : ((shadowStep sh act).state.servers c).role = .candidate) :
    0 < ((shadowStep sh act).state.servers c).currentTerm ∧
      ((shadowStep sh act).state.servers c).votedFor = some c ∧
      (shadowStep sh act).elected ((shadowStep sh act).state.servers c).currentTerm ≠ some c ∧
      (∃ L, (shadowStep sh act).candLog ((shadowStep sh act).state.servers c).currentTerm c =
        some L) ∧
      (∀ v ∈ ((shadowStep sh act).state.servers c).votesGranted,
        (shadowStep sh act).votedIn ((shadowStep sh act).state.servers c).currentTerm v =
          some c) := by
  have hel_ne_lift : (sh.state.servers c).role = .candidate →
      sh.elected (sh.state.servers c).currentTerm ≠ some c →
      (shadowStep sh act).elected (sh.state.servers c).currentTerm ≠ some c := by
    intro hrc0 hne hel
    cases act with
    | becomeLeader p =>
      dsimp only [shadowStep] at hel
      split_ifs at hel with hteq
      · cases hel
        rw [shadowStep_state] at hrc
        simp [raftStepCore, ServerState.becomeLeaderStep] at hrc
      · exact hne hel
    | recvRequestVote _ _ _ _ _ =>
      dsimp only [shadowStep] at hel
      split_ifs at hel <;> exact hne hel
    | _ => exact hne hel
  rcases shadowStep_role_candidate_cases hen hrc with
    rfl | ⟨term, voter, rfl, hteq, hrc0, hsv⟩ | ⟨hrc0, hct, _, hvg, hvf_cases⟩
  · have hel_ne : sh.elected ((sh.state.servers c).currentTerm + 1) ≠ some c := fun h => by
      obtain ⟨_, hle, _, _, _⟩ := ht.elected_inv _ c h
      omega
    rw [shadowStep_state]
    dsimp only [shadowStep, raftStepCore, ServerState.startElectionStep]
    refine ⟨by simp, by simp, by simpa using hel_ne, ⟨(sh.state.servers c).log, by simp⟩,
      fun v hv => ?_⟩
    simp only [↓reduceIte, Finset.mem_singleton] at hv
    subst hv
    simp
  · rw [hsv]
    obtain ⟨h1, h2, h3, ⟨L, hL⟩, h5⟩ := ht.cand_inv c hrc0
    refine ⟨h1, h2, h3, ⟨L, hL⟩, fun v hv => ?_⟩
    rcases Finset.mem_insert.mp hv with rfl | hold
    · rw [← hteq]
      exact ht.rv_reply_inv term v c hen
    · exact h5 v hold
  · obtain ⟨h1, h2, h3, ⟨L, hL⟩, h5⟩ := ht.cand_inv c hrc0
    have hvf : ((shadowStep sh act).state.servers c).votedFor = some c := by
      rcases hvf_cases with h | ⟨_, _, _, _, _, hgr, hsd, hnew⟩
      · rw [h, h2]
      · obtain ⟨_, hg, _⟩ := hgr
        rw [hsd, h2] at hg
        rcases hg with hx | hx <;> cases hx
        exact hnew
    rw [hct, hvg]
    exact ⟨h1, hvf, hel_ne_lift hrc0 h3, ⟨L, shadowStep_candLog_mono ht act hL⟩,
      fun v hv => shadowStep_votedIn_mono ht act (h5 v hv)⟩

/-- Preservation of `RaftTermInv.leader_inv` across an enabled `shadowStep`. -/
theorem leader_inv_step {sh : RaftShadow P V} (ht : RaftTermInv sh)
    {act : RaftAction P V} (hen : raftEnabled sh.state act) {q : P}
    (hrl : ((shadowStep sh act).state.servers q).role = .leader) :
    0 < ((shadowStep sh act).state.servers q).currentTerm ∧
      (shadowStep sh act).elected ((shadowStep sh act).state.servers q).currentTerm = some q ∧
      (shadowStep sh act).leaderLog ((shadowStep sh act).state.servers q).currentTerm =
        some ((shadowStep sh act).state.servers q).log ∧
      ((shadowStep sh act).state.servers q).votedFor = some q := by
  rcases shadowStep_role_leader_cases hrl with
    rfl | ⟨cmd, rfl, hrl0⟩ | ⟨term, f, succ, m, rfl, hrl0⟩ | ⟨hrl0, hct, hlog, _, hvf_cases⟩
  · obtain ⟨h1, h2, _, _, _⟩ := ht.cand_inv q hen.1
    rw [shadowStep_state]
    dsimp only [shadowStep, raftStepCore, ServerState.becomeLeaderStep]
    simp [h1, h2]
  · obtain ⟨h1, h2, _, h4⟩ := ht.leader_inv q hrl0
    rw [shadowStep_state]
    dsimp only [shadowStep, raftStepCore, ServerState.clientRequestStep]
    simp [h1, h2, h4]
  · rw [shadowStep_state] at hrl ⊢
    dsimp only [shadowStep, raftStepCore, ServerState.recvAppendEntriesReplyStep] at hrl ⊢
    simp only [↓reduceIte] at hrl ⊢
    split_ifs at hrl ⊢ <;> exact ht.leader_inv q hrl0
  · obtain ⟨h1, h2, h3, h4⟩ := ht.leader_inv q hrl0
    have hvf : ((shadowStep sh act).state.servers q).votedFor = some q := by
      rcases hvf_cases with h | ⟨_, _, _, _, _, hgr, hsd, hnew⟩
      · rw [h, h4]
      · obtain ⟨_, hg, _⟩ := hgr
        rw [hsd, h4] at hg
        rcases hg with hx | hx <;> cases hx
        exact hnew
    have hll : (shadowStep sh act).leaderLog (sh.state.servers q).currentTerm =
        some (sh.state.servers q).log := by
      cases act with
      | clientRequest p _ =>
        have hne : (sh.state.servers q).currentTerm ≠ (sh.state.servers p).currentTerm := by
          intro heq
          have hqp : q = p := Option.some.inj (h2.symm.trans (heq ▸ ht.leader_elected hen))
          subst hqp
          have := congrArg List.length hlog
          rw [shadowStep_state] at this
          simp [raftStepCore, ServerState.clientRequestStep] at this
        dsimp only [shadowStep]
        simp [hne, h3]
      | becomeLeader p =>
        have hnone := becomeLeader_elected_none ht hen
        have hne : (sh.state.servers q).currentTerm ≠ (sh.state.servers p).currentTerm := by
          intro heq
          rw [heq, hnone] at h2
          cases h2
        dsimp only [shadowStep]
        simp [hne, h3]
      | recvRequestVote _ _ _ _ _ =>
        dsimp only [shadowStep]
        split_ifs <;> exact h3
      | _ => exact h3
    rw [hct, hlog]
    exact ⟨h1, shadowStep_elected_mono ht hen h2, hll, hvf⟩

omit [DecidableEq P] [DecidableEq V] in
/-- `RaftTermInv` holds in the initial shadow configuration. -/
theorem raftTermInv_init : RaftTermInv (shadowInit (P := P) (V := V)) where
  votedIn_bound := by simp [shadowInit]
  votedFor_eq := by simp [shadowInit, raftInitState, raftInitServer]
  candLog_inv := by simp [shadowInit]
  rv_msg_inv := by simp [shadowInit, raftInitState]
  voterLog_inv := by simp [shadowInit]
  rv_reply_inv := by simp [shadowInit, raftInitState]
  cand_inv := by simp [shadowInit, raftInitState, raftInitServer]
  leader_inv := by simp [shadowInit, raftInitState, raftInitServer]
  elected_inv := by simp [shadowInit]
  leaderLog_elected := by simp [shadowInit]

private lemma leaderLog_elected_step {sh : RaftShadow P V} (ht : RaftTermInv sh)
    {act : RaftAction P V} (hen : raftEnabled sh.state act) {t : ℕ} {L : List (LogEntry V)}
    (h : (shadowStep sh act).leaderLog t = some L) :
    ∃ p, (shadowStep sh act).elected t = some p := by
  cases act with
  | becomeLeader q =>
    dsimp only [shadowStep] at h ⊢
    split_ifs at h ⊢
    · exact ⟨q, rfl⟩
    · exact ht.leaderLog_elected t L h
  | clientRequest q _ =>
    dsimp only [shadowStep] at h ⊢
    split_ifs at h with hut
    · subst hut
      exact ⟨q, ht.leader_elected hen⟩
    · exact ht.leaderLog_elected t L h
  | recvRequestVote _ _ _ _ _ =>
    dsimp only [shadowStep] at h ⊢
    split_ifs at h ⊢ <;> exact ht.leaderLog_elected t L h
  | _ => exact ht.leaderLog_elected t L h

private lemma elected_inv_old {sh : RaftShadow P V} (ht : RaftTermInv sh)
    {act : RaftAction P V} (hen : raftEnabled sh.state act) {t : ℕ} {p : P}
    (hold : sh.elected t = some p)
    (hv_eq : (shadowStep sh act).leaderVotes t = sh.leaderVotes t) :
    0 < t ∧ t ≤ ((shadowStep sh act).state.servers p).currentTerm ∧
      (∃ L₀ L, (shadowStep sh act).candLog t p = some L₀ ∧
        (shadowStep sh act).leaderLog t = some L ∧ L₀ <+: L) ∧
      Fintype.card P < 2 * ((shadowStep sh act).leaderVotes t).card ∧
      (∀ v ∈ (shadowStep sh act).leaderVotes t, (shadowStep sh act).votedIn t v = some p) := by
  obtain ⟨h1, h2, ⟨L₀, L, hL₀, hL, hp'⟩, h4, h5⟩ := ht.elected_inv t p hold
  obtain ⟨L', hL', hpref⟩ := shadowStep_leaderLog_mono ht hen hL
  exact ⟨h1, le_trans h2 (shadowStep_currentTerm_le sh act p),
    ⟨L₀, L', shadowStep_candLog_mono ht act hL₀, hL', hp'.trans hpref⟩,
    hv_eq ▸ h4, fun v hv => shadowStep_votedIn_mono ht act (h5 v (hv_eq ▸ hv))⟩

/-- `RaftTermInv` is preserved across every enabled `shadowStep`. -/
theorem raftTermInv_step {sh : RaftShadow P V} (ht : RaftTermInv sh)
    {act : RaftAction P V} (hen : raftEnabled sh.state act) :
    RaftTermInv (shadowStep sh act) where
  votedIn_bound _ _ _ h := votedIn_bound_step ht hen h
  votedFor_eq _ _ h := votedFor_eq_step ht act h
  candLog_inv _ _ _ h := candLog_inv_step ht hen h
  rv_msg_inv t c idx lt hm := by
    rcases shadowStep_mem_requestVote hm with hold | ⟨rfl, rfl, rfl, rfl⟩
    · obtain ⟨L, hL, h1, h2⟩ := ht.rv_msg_inv t c idx lt hold
      exact ⟨L, shadowStep_candLog_mono ht act hL, h1, h2⟩
    · exact ⟨(sh.state.servers c).log, by simp [shadowStep], rfl, rfl⟩
  voterLog_inv _ _ _ h := voterLog_inv_step ht hen h
  rv_reply_inv t v c hm := by
    rcases shadowStep_mem_requestVoteReply_true hm with hold | ⟨idx, lt, rfl, hgr⟩
    · exact shadowStep_votedIn_mono ht act (ht.rv_reply_inv t v c hold)
    · exact recvRequestVote_grant_votedIn ht hgr
  cand_inv _ h := cand_inv_step ht hen h
  leader_inv _ h := leader_inv_step ht hen h
  elected_inv t p h := by
    cases act with
    | becomeLeader q =>
      dsimp only [shadowStep] at h
      split_ifs at h with hut
      · subst hut
        cases h
        obtain ⟨h1, _, _, ⟨L₀, hL₀⟩, h5⟩ := ht.cand_inv p hen.1
        exact ⟨h1, shadowStep_currentTerm_le sh _ p,
          ⟨L₀, (sh.state.servers p).log, hL₀, by simp [shadowStep],
            by rw [ht.candLog_eq hen.1 hL₀]⟩,
          by simpa [shadowStep] using hen.2,
          by simpa [shadowStep] using h5⟩
      · exact elected_inv_old ht hen h (by simp [shadowStep, hut])
    | recvRequestVote _ _ _ _ _ =>
      exact elected_inv_old ht hen (by dsimp only [shadowStep] at h; split_ifs at h <;> exact h)
        (by dsimp only [shadowStep]; split_ifs <;> rfl)
    | _ => exact elected_inv_old ht hen h rfl
  leaderLog_elected _ _ h := leaderLog_elected_step ht hen h

end Cslib.Distributed.Raft
