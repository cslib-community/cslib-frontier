/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.AtomicCommit.ThreePhaseCommit.Defs

/-!
# Safety and Survivor-Termination Proofs for Global-Phase Three-Phase Commit

This module proves decision stability, Skeen's non-blocking state invariant, `AC1` Uniform
Agreement, `AC2` Abort Validity, `AC3` fault-free commit, and non-blocking survivor termination
across arbitrary recursive coordinator crashes for the global-phase `3PC` model defined in
`CslibFrontier.Computability.Distributed.AtomicCommit.ThreePhaseCommit.Defs`.

## Main results

* `Cslib.Distributed.AtomicCommit.threePC_decision_stable_globalPhase`: local decisions are
  irreversible in the global-phase `3PC` step.
* `Cslib.Distributed.AtomicCommit.threePC_no_uncertain_and_committed_globalPhase`: global-phase
  `3PC` step toward Skeen's non-blocking state invariant across normal and backup-recovery steps.
* `Cslib.Distributed.AtomicCommit.threePC_agreement_globalPhase`: global-phase `3PC` step toward
  `UniformAgreement` (`AC1`) across operational and crashed sites.
* `Cslib.Distributed.AtomicCommit.threePC_abort_of_vote_no_globalPhase`: global-phase `3PC` step
  toward `AbortValidity` (`AC2`).
* `Cslib.Distributed.AtomicCommit.threePC_failureFree_commit_globalPhase`: crash-free all-`yes`
  execution of the global-phase `3PC` model reaches `AllDecided _ .commit` (`AC3`).
* `Cslib.Distributed.AtomicCommit.threePCTerminate_mTr_globalPhase`: when `s.coord ∉ s.alive` and
  `b ∈ s.alive`, `threePCTerminate b s` is reached by a crash-free `threePCLts` execution and
  decides unanimously across `s.alive` in agreement with crashed sites.
* `Cslib.Distributed.AtomicCommit.threePC_nonblocking_termination_globalPhase`: every reachable
  `ThreePCState` with `s.alive.Nonempty` terminates among `s.alive` across recursive coordinator
  crashes in the global-phase `3PC` model.

## References

* [D. Skeen, *Nonblocking Commit Protocols*][Skeen1981]
-/

public section

namespace Cslib.Distributed.AtomicCommit

open Cslib

/-! ### Global-phase state invariant, safety, and survivor termination steps -/

private theorem threePC_canReach_trans {State Label : Type*} {lts : LTS State Label}
    {s₁ s₂ s₃ : State} (h₁ : lts.CanReach s₁ s₂) (h₂ : lts.CanReach s₂ s₃) :
    lts.CanReach s₁ s₃ :=
  h₁.elim fun _ hm₁ => h₂.elim fun _ hm₂ => ⟨_, hm₁.comp _ hm₂⟩

section ThreePCSafety

variable {P : Type*} [DecidableEq P] [Fintype P] {coord₀ : P} {votes : P → Vote}

omit [Fintype P] in
private theorem threePC_decision_update {st : P → ThreePCLocalState} {q p : P}
    {newSt : ThreePCLocalState} {d : Decision}
    (hq : ∀ d', (st q).decision = some d' → newSt.decision = some d')
    (hd : (st p).decision = some d) :
    (Function.update st q newSt p).decision = some d := by
  rcases eq_or_ne p q with rfl | hp
  · simpa only [Function.update_self] using hq d hd
  · rwa [Function.update_of_ne hp]

private theorem step_threePC_decision_stable {s s' : ThreePCState P} {act : ThreePCAction P}
    (hstep : threePCStep? votes s act = some s') {p : P} {d : Decision}
    (hd : s.decision p = some d) : s'.decision p = some d := by
  cases act <;> dsimp only [threePCStep?] at hstep <;> split_ifs at hstep <;> cases hstep
  all_goals first
    | exact hd
    | refine threePC_decision_update (fun d' hd' => ?_) hd
      cases d' <;> simp_all [ThreePCLocalState.decision_eq_some_commit_iff,
        ThreePCLocalState.decision_eq_some_abort_iff, ThreePCLocalState.isCommittable]

/-- Global-phase FSA step toward [Skeen1981], §5 (pp. 140–141), not the cited message-passing `3PC`
result (#7289): local decisions are irreversible along all reachable transitions of `threePCLts`
(normal phase steps, crashes, and backup coordinator failovers). -/
theorem threePC_decision_stable_globalPhase {s s' : ThreePCState P}
    (hreach : (threePCLts votes).CanReach s s') {p : P} {d : Decision}
    (hd : s.decision p = some d) : s'.decision p = some d :=
  hreach.elim fun _ hmtr => (threePCLts votes).mtrInv_of_trInv
    (fun _ _ _ h => step_threePC_decision_stable h) _ _ _ hmtr hd

/-- Inductive global invariant of Skeen's `3PC` across arbitrary single-site transitions, crashes,
and recursive backup coordinator elections. -/
private structure ThreePCInvariant (votes : P → Vote) (s : ThreePCState P) : Prop where
  noninit_votes : ∀ p, s.localState p ≠ .init → s.localState p = .aborted ∨ votes p = .yes
  committable_all_yes :
    (∃ p, (s.localState p).isCommittable = true) → ∀ q, votes q = .yes ∧ s.localState q ≠ .init
  aborted_disjoint_alive_committable :
    (∃ q, s.localState q = .aborted) → ∀ p ∈ s.alive, (s.localState p).isCommittable = false
  committed_disjoint_aborted :
    ∀ p q, s.localState p = .committed → s.localState q ≠ .aborted
  committed_imp_alive_committable :
    (∃ p, s.localState p = .committed) → ∀ q ∈ s.alive, (s.localState q).isCommittable = true
  phase_collecting :
    s.phase = .collectingVotes → ∀ p, (s.localState p).isCommittable = false
  phase_preCommitting :
    s.phase = .preCommitting →
      (∀ q, votes q = .yes ∧ s.localState q ≠ .init) ∧ (∀ q, s.localState q ≠ .aborted)
  phase_committing :
    s.phase = .committing →
      (∀ q, votes q = .yes ∧ s.localState q ≠ .init) ∧
      (∀ q, s.localState q ≠ .aborted) ∧
      (∀ q ∈ s.alive, (s.localState q).isCommittable = true)
  phase_aborting :
    s.phase = .aborting →
      (∀ q, s.localState q ≠ .committed) ∧
      (∀ q ∈ s.alive, (s.localState q).isCommittable = false)

omit [DecidableEq P] in
private theorem threePCInvariant_start (c : P) :
    ThreePCInvariant votes (threePCStart P c) where
  noninit_votes _ h := absurd rfl h
  committable_all_yes := fun ⟨_, hp⟩ => by
    simp [threePCStart, ThreePCLocalState.isCommittable] at hp
  aborted_disjoint_alive_committable _ _ _ := rfl
  committed_disjoint_aborted _ _ hp := by simp [threePCStart] at hp
  committed_imp_alive_committable := fun ⟨_, hp⟩ => by simp [threePCStart] at hp
  phase_collecting _ _ := rfl
  phase_preCommitting h := by simp [threePCStart] at h
  phase_committing h := by simp [threePCStart] at h
  phase_aborting h := by simp [threePCStart] at h

private theorem not_committed_of_not_committable {st : ThreePCLocalState}
    (h : st.isCommittable = false) : st ≠ .committed := by
  rintro rfl
  simp [ThreePCLocalState.isCommittable] at h

omit [Fintype P] in
private theorem functionUpdate_forall {f : P → ThreePCLocalState} (r : P) (v : ThreePCLocalState)
    (pred : ThreePCLocalState → Prop) (hv : pred v) (hf : ∀ q, pred (f q)) (q : P) :
    pred (Function.update f r v q) := by
  rw [Function.update_apply]
  split_ifs
  · exact hv
  · exact hf q

omit [Fintype P] in
private theorem threePCInvariant_committable_step {s : ThreePCState P} (r : P)
    (v : ThreePCLocalState) {ph : ThreePCPhase}
    (hv_c : v.isCommittable = true) (hph : ph = .preCommitting ∨ ph = .committing)
    (hyes_ni : ∀ q, votes q = .yes ∧ s.localState q ≠ .init)
    (hnab : ∀ q, s.localState q ≠ .aborted)
    (halive_c : (ph = .committing ∨ v = .committed ∨ ∃ p, s.localState p = .committed) →
      ∀ q ∈ s.alive, (s.localState q).isCommittable = true) :
    ThreePCInvariant votes
      { s with phase := ph, localState := Function.update s.localState r v } := by
  have hv_ni : v ≠ .init := by
    rintro rfl
    cases hv_c
  have hv_nab : v ≠ .aborted := by
    rintro rfl
    cases hv_c
  have hnew_ni := functionUpdate_forall r v (· ≠ .init) hv_ni (fun q => (hyes_ni q).2)
  have hnew_nab := functionUpdate_forall r v (· ≠ .aborted) hv_nab hnab
  have hnew_alive : (ph = .committing ∨ v = .committed ∨ ∃ p, s.localState p = .committed) →
      ∀ q ∈ s.alive, (Function.update s.localState r v q).isCommittable = true := fun h q hq => by
    rw [Function.update_apply]
    split_ifs
    · exact hv_c
    · exact halive_c h q hq
  exact
    { noninit_votes := fun p _ => Or.inr (hyes_ni p).1
      committable_all_yes := fun _ q => ⟨(hyes_ni q).1, hnew_ni q⟩
      aborted_disjoint_alive_committable := fun ⟨q, hq⟩ => False.elim (hnew_nab q hq)
      committed_disjoint_aborted := fun _ q _ => hnew_nab q
      committed_imp_alive_committable := fun ⟨p, hp⟩ => hnew_alive (by
        dsimp only at hp
        rw [Function.update_apply] at hp
        split_ifs at hp
        · exact Or.inr (Or.inl hp)
        · exact Or.inr (Or.inr ⟨p, hp⟩))
      phase_collecting := fun h => by rcases hph with rfl | rfl <;> cases h
      phase_preCommitting := fun _ => ⟨fun q => ⟨(hyes_ni q).1, hnew_ni q⟩, hnew_nab⟩
      phase_committing := fun h => ⟨fun q => ⟨(hyes_ni q).1, hnew_ni q⟩, hnew_nab,
        hnew_alive (Or.inl h)⟩
      phase_aborting := fun h => by rcases hph with rfl | rfl <;> cases h }

omit [DecidableEq P] [Fintype P] in
private theorem backupPhase_ne_collectingVotes (al : Finset P) (st : P → ThreePCLocalState) :
    backupPhase al st ≠ .collectingVotes := by
  unfold backupPhase
  split_ifs <;> decide

omit [Fintype P] in
private theorem threePCInvariant_noncommittable_step {s : ThreePCState P}
    {ph : ThreePCPhase} (r : P) (v : ThreePCLocalState) (hinv : ThreePCInvariant votes s)
    (hph : ph = .collectingVotes ∨ ph = .aborting)
    (hv_nc : v.isCommittable = false) (hv_ni : v ≠ .init)
    (hv_vote : v = .aborted ∨ votes r = .yes)
    (hncom : ∀ q, s.localState q ≠ .committed)
    (halive_nc : ∀ q ∈ s.alive, (s.localState q).isCommittable = false)
    (hcoll : ph = .collectingVotes → ∀ q, (s.localState q).isCommittable = false) :
    ThreePCInvariant votes
      { s with phase := ph, localState := Function.update s.localState r v } := by
  have hnew_ncom := functionUpdate_forall r v (· ≠ .committed)
    (not_committed_of_not_committable hv_nc) hncom
  have hnew_alive : ∀ q ∈ s.alive,
      (Function.update s.localState r v q).isCommittable = false := fun q hq => by
    rw [Function.update_apply]
    split_ifs
    · exact hv_nc
    · exact halive_nc q hq
  refine ⟨fun p hp => ?_, fun ⟨p, hp⟩ q => ?_, fun _ => hnew_alive,
    fun p _ hp => False.elim (hnew_ncom p hp), fun ⟨p, hp⟩ => False.elim (hnew_ncom p hp),
    fun h => functionUpdate_forall r v (·.isCommittable = false) hv_nc (hcoll h),
    (fun h => by rcases hph with rfl | rfl <;> cases h),
    (fun h => by rcases hph with rfl | rfl <;> cases h),
    fun _ => ⟨hnew_ncom, hnew_alive⟩⟩
  · dsimp only at hp ⊢
    rw [Function.update_apply] at hp ⊢
    split_ifs at hp ⊢ with hpr
    · exact hpr ▸ hv_vote
    · exact hinv.noninit_votes p hp
  · dsimp only at hp ⊢
    have hp_old : (s.localState p).isCommittable = true := by
      rw [Function.update_apply] at hp
      split_ifs at hp
      · simp [hv_nc] at hp
      · exact hp
    exact ⟨(hinv.committable_all_yes ⟨p, hp_old⟩ q).1,
      functionUpdate_forall r v (· ≠ .init) hv_ni
        (fun x => (hinv.committable_all_yes ⟨p, hp_old⟩ x).2) q⟩

private theorem threePCInvariant_step {s s' : ThreePCState P} {act : ThreePCAction P}
    (hinv : ThreePCInvariant votes s) (hstep : threePCStep? votes s act = some s') :
    ThreePCInvariant votes s' := by
  cases act <;> dsimp only [threePCStep?] at hstep <;> split at hstep <;> cases hstep
  case castVote.isTrue p₀ hg =>
    have hnc := hinv.phase_collecting hg.2.1
    exact threePCInvariant_noncommittable_step (ph := s.phase) p₀ _ hinv (Or.inl hg.2.1)
      (by split <;> rfl) (by split <;> decide) (by cases votes p₀ <;> simp)
      (fun q => not_committed_of_not_committable (hnc q)) (fun q _ => hnc q) (fun _ => hnc)
  case startPreCommit.isTrue hg =>
    have hall_unc : ∀ q : P, s.localState q = .uncertain := fun q =>
      hg.2.2.2 q (hg.2.2.1.symm ▸ Finset.mem_univ q)
    exact threePCInvariant_committable_step s.coord .preCommitted rfl (Or.inl rfl)
      (fun q => ⟨(hinv.noninit_votes q (by simp [hall_unc])).resolve_left (by simp [hall_unc]),
        by simp [hall_unc]⟩)
      (by simp [hall_unc]) fun h => by rcases h with h | h | ⟨p, hp⟩ <;> simp [hall_unc] at *
  case primaryAbort.isTrue hg =>
    have hnc := hinv.phase_collecting hg.2.1
    exact threePCInvariant_noncommittable_step s.coord .aborted hinv (Or.inr rfl)
      rfl (by decide) (Or.inl rfl)
      (fun q => not_committed_of_not_committable (hnc q)) (fun q _ => hnc q) (fun h => by cases h)
  case stepPreCommit.isTrue p₀ hg =>
    obtain ⟨hyes_ni, hnab⟩ := hinv.phase_preCommitting hg.2.2.1
    exact threePCInvariant_committable_step (ph := s.phase) p₀ .preCommitted rfl
      (Or.inl hg.2.2.1) hyes_ni hnab fun h => by
        rcases h with h | h | hcom
        · cases hg.2.2.1.symm.trans h
        · cases h
        · exact hinv.committed_imp_alive_committable hcom
  case finishPreCommit.isTrue hg =>
    obtain ⟨hyes_ni, hnab⟩ := hinv.phase_preCommitting hg.2.1
    exact threePCInvariant_committable_step s.coord .committed rfl (Or.inr rfl)
      hyes_ni hnab fun _ => hg.2.2.2
  case stepCommit.isTrue p₀ hg =>
    obtain ⟨hyes_ni, hnab, halive_c⟩ := hinv.phase_committing hg.2.2.1
    exact threePCInvariant_committable_step (ph := s.phase) p₀ .committed rfl
      (Or.inr hg.2.2.1) hyes_ni hnab fun _ => halive_c
  case stepAbort.isTrue p₀ hg =>
    obtain ⟨hncom, halive_nc⟩ := hinv.phase_aborting hg.2.2.1
    exact threePCInvariant_noncommittable_step (ph := s.phase) p₀ .aborted hinv
      (Or.inr hg.2.2.1) rfl (by decide) (Or.inl rfl) hncom halive_nc
      (fun h => by cases hg.2.2.1.symm.trans h)
  case crash.isTrue p₀ hg =>
    exact { hinv with
      aborted_disjoint_alive_committable := fun hab q hq =>
        hinv.aborted_disjoint_alive_committable hab q (Finset.mem_of_mem_erase hq)
      committed_imp_alive_committable := fun hcom q hq =>
        hinv.committed_imp_alive_committable hcom q (Finset.mem_of_mem_erase hq)
      phase_committing := fun hph => let ⟨h1, h2, h3⟩ := hinv.phase_committing hph
        ⟨h1, h2, fun q hq => h3 q (Finset.mem_of_mem_erase hq)⟩
      phase_aborting := fun hph => let ⟨h1, h2⟩ := hinv.phase_aborting hph
        ⟨h1, fun q hq => h2 q (Finset.mem_of_mem_erase hq)⟩ }
  case electBackup.isTrue b hg =>
    refine { hinv with
      phase_collecting := fun hph => absurd hph (backupPhase_ne_collectingVotes _ _)
      phase_preCommitting := ?_, phase_committing := ?_, phase_aborting := ?_ } <;>
      intro hph <;> unfold backupPhase at hph <;> split_ifs at hph with hab hcom hpre
    · obtain ⟨p, hp_al, hp_eq⟩ := hpre
      have hp_comm : (s.localState p).isCommittable = true := hp_eq ▸ rfl
      exact ⟨hinv.committable_all_yes ⟨p, hp_comm⟩, fun q hqa => by
        simpa [hp_comm] using hinv.aborted_disjoint_alive_committable ⟨q, hqa⟩ p hp_al⟩
    · obtain ⟨p, _, hp_eq⟩ := hcom
      exact ⟨hinv.committable_all_yes ⟨p, hp_eq ▸ rfl⟩,
        fun q => hinv.committed_disjoint_aborted p q hp_eq,
        hinv.committed_imp_alive_committable ⟨p, hp_eq⟩⟩
    · obtain ⟨p, _, hp_eq⟩ := hab
      exact ⟨fun q hqc => hinv.committed_disjoint_aborted q p hqc hp_eq,
        hinv.aborted_disjoint_alive_committable ⟨p, hp_eq⟩⟩
    · have halive_nc : ∀ q ∈ s.alive, (s.localState q).isCommittable = false := fun q hq => by
        cases hst : s.localState q <;>
          first | rfl | exact (hpre ⟨q, hq, hst⟩).elim | exact (hcom ⟨q, hq, hst⟩).elim
      refine ⟨fun q hqc => ?_, halive_nc⟩
      have hb_comm := hinv.committed_imp_alive_committable ⟨q, hqc⟩ b hg.2
      rw [halive_nc b hg.2] at hb_comm
      cases hb_comm

private theorem threePCInvariant_of_reachable {s : ThreePCState P}
    (hreach : ThreePCReachable coord₀ votes s) : ThreePCInvariant votes s :=
  hreach.elim fun _ hmtr => (threePCLts votes).mtrInv_of_trInv
    (fun _ _ _ hstep hinv => threePCInvariant_step hinv hstep) _ _ _ hmtr
    (threePCInvariant_start coord₀)

/-- Global-phase FSA step toward [Skeen1981], §4, Theorem 1 (p. 138), not the cited message-passing
`3PC` result (#7289): in every reachable configuration of `threePCLts` (across single-site phase
steps, fail-stop crashes, and survivor-polling backup failovers), if any operational site is
`.init` or `.uncertain`, then no site—operational or crashed—has decided `.commit`. -/
theorem threePC_no_uncertain_and_committed_globalPhase {s : ThreePCState P}
    (hreach : ThreePCReachable coord₀ votes s)
    (hunc : ∃ q ∈ s.alive, s.localState q = .init ∨ s.localState q = .uncertain) :
    ∀ p, s.decision p ≠ some .commit := by
  rcases hunc with ⟨q, hq_al, hq_st⟩
  intro p hp
  have hcomm := (threePCInvariant_of_reachable hreach).committed_imp_alive_committable
    ⟨p, ThreePCLocalState.decision_eq_some_commit_iff.mp hp⟩ q hq_al
  rcases hq_st with h | h <;> simp [h, ThreePCLocalState.isCommittable] at hcomm

/-- Global-phase FSA step toward [Skeen1981], §§4–5 (pp. 138–141), not the cited message-passing
`3PC` result (#7289): in every reachable configuration of `threePCLts`, all decided sites
(operational or crashed) satisfy `UniformAgreement` (`AC1`). -/
theorem threePC_agreement_globalPhase {s : ThreePCState P}
    (hreach : ThreePCReachable coord₀ votes s) :
    UniformAgreement s.decision := by
  have hinv := threePCInvariant_of_reachable hreach
  intro p q d₁ d₂ hp hq
  cases d₁ <;> cases d₂ <;>
    simp only [ThreePCState.decision, ThreePCLocalState.decision_eq_some_commit_iff,
      ThreePCLocalState.decision_eq_some_abort_iff] at hp hq
  exacts [rfl, (hinv.committed_disjoint_aborted p q hp hq).elim,
    (hinv.committed_disjoint_aborted q p hq hp).elim, rfl]

/-- Global-phase FSA step toward [Skeen1981], §§4–5 (pp. 138–141), not the cited message-passing
`3PC` result (#7289): if any site voted `.no`, no site decides `.commit` in any reachable
configuration of `threePCLts` (`AC2`). -/
theorem threePC_abort_of_vote_no_globalPhase {s : ThreePCState P}
    (hreach : ThreePCReachable coord₀ votes s) :
    AbortValidity votes s.decision := by
  intro ⟨p, hp⟩ q hq
  have hcomm : (s.localState q).isCommittable = true :=
    (ThreePCLocalState.decision_eq_some_commit_iff.mp hq).symm ▸ rfl
  simpa [hp] using ((threePCInvariant_of_reachable hreach).committable_all_yes ⟨q, hcomm⟩ p).1

/-! ### Crash-free batch execution helpers, `AC3`, and non-blocking backup termination -/

private def CrashFreeMTr (votes : P → Vote) (s₁ s₂ : ThreePCState P) : Prop :=
  ∃ tr, (∀ a ∈ tr, a.isCrashFree = true) ∧ (threePCLts votes).MTr s₁ tr s₂

private theorem CrashFreeMTr.refl (s : ThreePCState P) : CrashFreeMTr votes s s :=
  ⟨[], fun _ h => absurd h List.not_mem_nil, .refl⟩

private theorem CrashFreeMTr.step {s₁ s₂ s₃ : ThreePCState P} {a : ThreePCAction P}
    (ha : a.isCrashFree = true) (htr : threePCStep? votes s₁ a = some s₂)
    (hrest : CrashFreeMTr votes s₂ s₃) : CrashFreeMTr votes s₁ s₃ :=
  let ⟨tr, hcf, hmtr⟩ := hrest
  ⟨a :: tr, List.forall_mem_cons.mpr ⟨ha, hcf⟩, .stepL htr hmtr⟩

private theorem CrashFreeMTr.trans {s₁ s₂ s₃ : ThreePCState P}
    (h₁ : CrashFreeMTr votes s₁ s₂) (h₂ : CrashFreeMTr votes s₂ s₃) :
    CrashFreeMTr votes s₁ s₃ :=
  h₁.elim fun _ ⟨hcf₁, hm₁⟩ => h₂.elim fun _ ⟨hcf₂, hm₂⟩ =>
    ⟨_, List.forall_mem_append.mpr ⟨hcf₁, hcf₂⟩, hm₁.comp _ hm₂⟩

private theorem CrashFreeMTr.invariant {s₁ s₂ : ThreePCState P} (h : CrashFreeMTr votes s₁ s₂)
    (hinv : ThreePCInvariant votes s₁) : ThreePCInvariant votes s₂ :=
  let ⟨_, _, hm⟩ := h
  (threePCLts votes).mtrInv_of_trInv (fun _ _ _ hstep hi => threePCInvariant_step hi hstep) _ _ _
    hm hinv

/-- Generic crash-free sweep applying `actOf q` to every site `q ∈ R ⊆ s.alive` whose local state
satisfies `pred`, updating `R`'s local states to `target`. -/
private theorem crashFree_sweep {s : ThreePCState P} {actOf : P → ThreePCAction P}
    {pred : ThreePCLocalState → Prop} {target : P → ThreePCLocalState}
    (hcf_act : ∀ p, (actOf p).isCrashFree = true)
    (hstep_of : ∀ (q : P) (st : P → ThreePCLocalState), q ∈ s.alive → pred (st q) →
      threePCStep? votes { s with localState := st } (actOf q) =
        some { s with localState := Function.update st q (target q) }) :
    ∀ R : Finset P, R ⊆ s.alive →
      ∀ st : P → ThreePCLocalState, (∀ r ∈ R, pred (st r)) →
        CrashFreeMTr votes { s with localState := st }
          { s with localState := fun p => if p ∈ R then target p else st p } := by
  intro R
  induction R using Finset.induction_on with
  | empty =>
    intro _ st _
    simpa using CrashFreeMTr.refl (votes := votes) _
  | @insert q R hqR ih =>
    intro hsub st hst_R
    have hrest := ih (fun r hr => hsub (Finset.mem_insert_of_mem hr))
      (Function.update st q (target q)) fun r hr => by
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hr hqR)]
        exact hst_R r (Finset.mem_insert_of_mem hr)
    have hloc_eq : (fun p => if p ∈ R then target p else Function.update st q (target q) p) =
        (fun p => if p ∈ insert q R then target p else st p) := funext fun p => by
      by_cases hpq : p = q <;> simp [hpq, hqR]
    rw [hloc_eq] at hrest
    exact .step (hcf_act q) (hstep_of q st (hsub (Finset.mem_insert_self q R))
      (hst_R q (Finset.mem_insert_self q R))) hrest

/-- Sweep all operational sites in `s.alive` whose local state satisfies `pred`. -/
private theorem crashFree_sweep_filter {s : ThreePCState P} {actOf : P → ThreePCAction P}
    {pred : ThreePCLocalState → Prop} [DecidablePred pred] {target : P → ThreePCLocalState}
    (hcf_act : ∀ p, (actOf p).isCrashFree = true)
    (hstep_of : ∀ (q : P) (st : P → ThreePCLocalState), q ∈ s.alive → pred (st q) →
      threePCStep? votes { s with localState := st } (actOf q) =
        some { s with localState := Function.update st q (target q) }) :
    CrashFreeMTr votes s
      { s with localState := fun p =>
          if p ∈ s.alive ∧ pred (s.localState p) then target p else s.localState p } := by
  simpa [Finset.mem_filter] using crashFree_sweep (s := s) (votes := votes) hcf_act hstep_of
    (s.alive.filter fun p => pred (s.localState p)) (Finset.filter_subset _ _) s.localState
    fun _ hr => (Finset.mem_filter.mp hr).2

/-- Sweep `{p ∈ s.alive | pred (s.localState p)}` when every operational site outside that filter
already equals `dst`, yielding unanimous `dst` across `s.alive`. -/
private theorem crashFree_sweep_alive_to {s : ThreePCState P} {actOf : P → ThreePCAction P}
    {pred : ThreePCLocalState → Prop} {dst : ThreePCLocalState}
    (hcf_act : ∀ p, (actOf p).isCrashFree = true)
    (hstep_of : ∀ (q : P) (st : P → ThreePCLocalState), q ∈ s.alive → pred (st q) →
      threePCStep? votes { s with localState := st } (actOf q) =
        some { s with localState := Function.update st q dst })
    (halive_exhaust : ∀ p ∈ s.alive, ¬ pred (s.localState p) → s.localState p = dst) :
    CrashFreeMTr votes s
      { s with localState := fun p => if p ∈ s.alive then dst else s.localState p } := by
  classical
  have hcf := crashFree_sweep_filter (votes := votes) (target := fun _ => dst) hcf_act hstep_of
  have hfinal_eq : (fun p => if p ∈ s.alive ∧ pred (s.localState p) then dst else s.localState p) =
      (fun p => if p ∈ s.alive then dst else s.localState p) := funext fun p => by
    by_cases hpal : p ∈ s.alive <;> simp only [hpal, true_and, false_and, ↓reduceIte]
    split_ifs with hp
    exacts [rfl, halive_exhaust p hpal hp]
  rwa [hfinal_eq] at hcf

private theorem crashFree_castVotes {s : ThreePCState P} (hph : s.phase = .collectingVotes) :
    CrashFreeMTr votes s
      { s with localState := fun p =>
          if p ∈ s.alive ∧ s.localState p = .init then
            (if votes p = .yes then .uncertain else .aborted)
          else s.localState p } :=
  crashFree_sweep_filter (actOf := .castVote) (pred := (· = .init)) (fun _ => rfl)
    fun q st hq_al hq_init => by simp [threePCStep?, hq_al, hph, hq_init]

/-- Complete an active `.committing` phase (under `ThreePCInvariant`) into unanimous `.committed`
across `s.alive`. -/
private theorem crashFree_finish_from_committing {s : ThreePCState P}
    (hinv : ThreePCInvariant votes s) (hc : s.coord ∈ s.alive) (hph : s.phase = .committing) :
    CrashFreeMTr votes s
      { s with localState := fun p => if p ∈ s.alive then .committed else s.localState p } :=
  crashFree_sweep_alive_to (actOf := .stepCommit) (pred := (· = .preCommitted)) (fun _ => rfl)
    (fun q st hq_al hq_pre => by rw [threePCStep?, ite_eq_left ⟨hc, hq_al, hph, hq_pre⟩])
    fun p hpal hnpre => by
      have hcomm_p := (hinv.phase_committing hph).2.2 p hpal
      cases hstp : s.localState p <;>
        simp [hstp, ThreePCLocalState.isCommittable] at hcomm_p hnpre ⊢

/-- Complete an active `.aborting` phase (under `ThreePCInvariant`) into unanimous `.aborted`
across `s.alive`. -/
private theorem crashFree_finish_from_aborting {s : ThreePCState P}
    (hinv : ThreePCInvariant votes s) (hc : s.coord ∈ s.alive) (hph : s.phase = .aborting) :
    CrashFreeMTr votes s
      { s with localState := fun p => if p ∈ s.alive then .aborted else s.localState p } :=
  crashFree_sweep_alive_to (actOf := .stepAbort)
    (pred := fun st => st = .init ∨ st = .uncertain) (fun _ => rfl)
    (fun q st hq_al hq_iu => by rw [threePCStep?, ite_eq_left ⟨hc, hq_al, hph, hq_iu⟩])
    fun p hpal hniu => by
      have hnc := (hinv.phase_aborting hph).2 p hpal
      cases hstp : s.localState p <;> simp [hstp, ThreePCLocalState.isCommittable] at hnc hniu ⊢

/-- Complete an active `.preCommitting` phase (under `ThreePCInvariant`) into unanimous `.committed`
across `s.alive` by sweeping `.uncertain` sites to `.preCommitted`, stepping `finishPreCommit`, and
completing Phase 3 via `crashFree_finish_from_committing`. -/
private theorem crashFree_finish_from_preCommitting {s : ThreePCState P}
    (hinv : ThreePCInvariant votes s) (hc : s.coord ∈ s.alive) (hph : s.phase = .preCommitting) :
    CrashFreeMTr votes s
      { s with
        phase := .committing
        localState := fun p => if p ∈ s.alive then .committed else s.localState p } := by
  obtain ⟨hyes_ni, hnab⟩ := hinv.phase_preCommitting hph
  have hcf₁ := crashFree_sweep_filter (votes := votes) (actOf := .stepPreCommit)
    (pred := (· = .uncertain)) (target := fun _ => .preCommitted) (fun _ => rfl)
    fun q st hq_al hq_unc => by rw [threePCStep?, ite_eq_left ⟨hc, hq_al, hph, hq_unc⟩]
  let st₁ : P → ThreePCLocalState := fun p =>
    if p ∈ s.alive ∧ s.localState p = .uncertain then .preCommitted else s.localState p
  have hinv₁ : ThreePCInvariant votes { s with localState := st₁ } := hcf₁.invariant hinv
  have halive_comm₁ : ∀ q ∈ s.alive, (st₁ q).isCommittable = true := fun q hq => by
    have h₁ := (hyes_ni q).2
    have h₂ := hnab q
    cases hstq : s.localState q <;>
      simp [st₁, hstq, hq, ThreePCLocalState.isCommittable] at h₁ h₂ ⊢
  have hstep_fin : threePCStep? votes { s with localState := st₁ } .finishPreCommit =
      some { s with
        phase := .committing
        localState := Function.update st₁ s.coord .committed } := by
    rw [threePCStep?,
      ite_eq_left ⟨hc, hph, (hinv₁.phase_preCommitting hph).2 s.coord, halive_comm₁⟩]
  have hcf₂ := crashFree_finish_from_committing (threePCInvariant_step hinv₁ hstep_fin) hc rfl
  have hfinal_eq : (fun p => if p ∈ s.alive then .committed else
      Function.update st₁ s.coord .committed p) =
      (fun p => if p ∈ s.alive then .committed else s.localState p) := funext fun p => by
    by_cases hpal : p ∈ s.alive
    · simp [hpal]
    · simp [hpal, st₁, (ne_of_mem_of_not_mem hc hpal).symm]
  rw [hfinal_eq] at hcf₂
  exact hcf₁.trans (.step rfl hstep_fin hcf₂)

/-- Complete any non-`.collectingVotes` active phase (`.preCommitting`, `.committing`, or
`.aborting`) across `s.alive`. -/
private theorem crashFree_finish_nonCollecting {s : ThreePCState P}
    (hinv : ThreePCInvariant votes s) (hc : s.coord ∈ s.alive)
    (hph : s.phase ≠ .collectingVotes) :
    CrashFreeMTr votes s
      { s with
        phase := if s.phase = .aborting then .aborting else .committing
        localState := fun p =>
          if p ∈ s.alive then (if s.phase = .aborting then .aborted else .committed)
          else s.localState p } := by
  cases hp : s.phase with
  | collectingVotes => exact absurd hp hph
  | preCommitting => simpa [hp] using crashFree_finish_from_preCommitting hinv hc hp
  | committing => simpa [hp] using crashFree_finish_from_committing hinv hc hp
  | aborting => simpa [hp] using crashFree_finish_from_aborting hinv hc hp

/-- From a `.collectingVotes` state where all sites are alive and `.uncertain`, run
`startPreCommit` and finish into unanimous `.committed`. -/
private theorem crashFree_startPreCommit_finish {s : ThreePCState P}
    (hinv : ThreePCInvariant votes s) (hc : s.coord ∈ s.alive) (hph : s.phase = .collectingVotes)
    (hal : s.alive = Finset.univ) (hunc : ∀ q ∈ s.alive, s.localState q = .uncertain) :
    CrashFreeMTr votes s
      { s with phase := .committing, localState := fun _ => .committed } := by
  have hstep_pre : threePCStep? votes s .startPreCommit =
      some { s with
        phase := .preCommitting
        localState := Function.update s.localState s.coord .preCommitted } := by
    rw [threePCStep?, ite_eq_left ⟨hc, hph, hal, hunc⟩]
  have hcf := crashFree_finish_from_preCommitting (threePCInvariant_step hinv hstep_pre) hc rfl
  simpa [hal] using CrashFreeMTr.step rfl hstep_pre hcf

/-- Global-phase FSA step toward [Skeen1981], §5, Figure 7 (p. 140), not the cited message-passing
`3PC` result (#7289): when all sites vote `.yes`, `threePCLts` admits a crash-free execution from
`threePCStart P coord₀` reaching `AllDecided s.decision .commit` with `s.alive = Finset.univ`
(`AC3`). -/
theorem threePC_failureFree_commit_globalPhase (coord₀ : P) (hyes : ∀ p, votes p = .yes) :
    ∃ tr s, (∀ a ∈ tr, a.isCrashFree = true) ∧
      (threePCLts votes).MTr (threePCStart P coord₀) tr s ∧
      AllDecided s.decision .commit ∧ s.alive = Finset.univ := by
  have hcf₁ : CrashFreeMTr votes (threePCStart P coord₀)
      { threePCStart P coord₀ with localState := fun _ => .uncertain } := by
    simpa [threePCStart, hyes] using
      crashFree_castVotes (votes := votes) (s := threePCStart P coord₀) rfl
  have hcf₂ := crashFree_startPreCommit_finish (hcf₁.invariant (threePCInvariant_start coord₀))
    (Finset.mem_univ _) rfl rfl (fun _ _ => rfl)
  obtain ⟨tr, hcf, hmtr⟩ := hcf₁.trans hcf₂
  exact ⟨tr, _, hcf, hmtr, fun _ => rfl, rfl⟩

/-- Global-phase FSA and survivor-polling step toward [Skeen1981], pp. 140–141, not the cited
message-passing Central Site Termination Protocol result (#7289): from any reachable configuration
`s` with `s.coord ∉ s.alive` and `b ∈ s.alive`, electing `b` via `backupPhase` and sweeping
`s.alive` reaches `threePCTerminate b s` along a crash-free `threePCLts` trace, deciding
unanimously across `s.alive` while preserving `UniformAgreement` and `AbortValidity`. -/
theorem threePCTerminate_mTr_globalPhase {s : ThreePCState P}
    (hreach : ThreePCReachable coord₀ votes s) (hcrashed : s.coord ∉ s.alive) {b : P}
    (hb : b ∈ s.alive) :
    ∃ tr d, (∀ a ∈ tr, a.isCrashFree = true) ∧
      (threePCLts votes).MTr s tr (threePCTerminate b s) ∧
      OperationalDecided s.alive (threePCTerminate b s).decision d ∧
      UniformAgreement (threePCTerminate b s).decision ∧
      AbortValidity votes (threePCTerminate b s).decision := by
  let sB : ThreePCState P := { s with coord := b, phase := backupPhase s.alive s.localState }
  have hstep_el : threePCStep? votes s (.electBackup b) = some sB := by
    rw [threePCStep?, ite_eq_left ⟨hcrashed, hb⟩]
  have hinvB := threePCInvariant_of_reachable
    (hreach.elim fun tr hm =>
      ⟨tr ++ [.electBackup b], LTS.MTr.stepR (μ := .electBackup b) (threePCLts votes) hm hstep_el⟩)
  have hcf_tail : CrashFreeMTr votes sB (threePCTerminate b s) := by
    have hfin := crashFree_finish_nonCollecting hinvB hb (backupPhase_ne_collectingVotes _ _)
    unfold threePCTerminate
    cases h : backupPhase s.alive s.localState <;>
      first | exact absurd h (backupPhase_ne_collectingVotes _ _) | simpa [sB, h] using hfin
  obtain ⟨tr, hcf, hmtr⟩ := CrashFreeMTr.step rfl hstep_el hcf_tail
  have hreach_fin : ThreePCReachable coord₀ votes (threePCTerminate b s) :=
    threePC_canReach_trans hreach ⟨tr, hmtr⟩
  obtain ⟨d, hdec⟩ : ∃ d, OperationalDecided s.alive (threePCTerminate b s).decision d := by
    dsimp only [threePCTerminate]
    cases backupPhase s.alive s.localState <;>
      exact ⟨_, fun p hp => by
        simp only [ThreePCState.decision, hp, ↓reduceIte]
        rfl⟩
  exact ⟨tr, d, hcf, hmtr, hdec, threePC_agreement_globalPhase hreach_fin,
    threePC_abort_of_vote_no_globalPhase hreach_fin⟩

/-- A crash-free run from reachable `s` that keeps `s.alive` and decides `d` on it witnesses
survivor termination. -/
private theorem threePC_termination_of_crashFree {s s' : ThreePCState P}
    (hreach : ThreePCReachable coord₀ votes s) (hcf : CrashFreeMTr votes s s')
    (halive : s'.alive = s.alive) (d : Decision) (hdec : OperationalDecided s.alive s'.decision d) :
    ∃ tr s' d, (∀ a ∈ tr, a.isCrashFree = true) ∧ (threePCLts votes).MTr s tr s' ∧
      s'.alive = s.alive ∧ OperationalDecided s.alive s'.decision d ∧
      UniformAgreement s'.decision ∧ AbortValidity votes s'.decision :=
  let ⟨tr, hcf, hmtr⟩ := hcf
  have hreach' := threePC_canReach_trans hreach ⟨tr, hmtr⟩
  ⟨tr, s', d, hcf, hmtr, halive, hdec, threePC_agreement_globalPhase hreach',
    threePC_abort_of_vote_no_globalPhase hreach'⟩

/-- Global-phase FSA and survivor-polling step toward [Skeen1981], §§4–5 (pp. 138–141), not the
cited message-passing `3PC` result (#7289): from every reachable configuration `s` of `threePCLts`
(after arbitrary recursive primary and backup coordinator crashes) with `s.alive.Nonempty`, there
is a crash-free `threePCLts` execution among `s.alive` reaching unanimous survivor termination
satisfying `UniformAgreement` and `AbortValidity`. -/
theorem threePC_nonblocking_termination_globalPhase {s : ThreePCState P}
    (hreach : ThreePCReachable coord₀ votes s) (halive : s.alive.Nonempty) :
    ∃ tr s' d, (∀ a ∈ tr, a.isCrashFree = true) ∧
      (threePCLts votes).MTr s tr s' ∧
      s'.alive = s.alive ∧
      OperationalDecided s.alive s'.decision d ∧
      UniformAgreement s'.decision ∧
      AbortValidity votes s'.decision := by
  by_cases hc : s.coord ∈ s.alive
  · have hinv := threePCInvariant_of_reachable hreach
    by_cases hph : s.phase = .collectingVotes
    · have hcf₀ := crashFree_castVotes (votes := votes) hph
      let st₁ : P → ThreePCLocalState := fun p =>
        if p ∈ s.alive ∧ s.localState p = .init then
          (if votes p = .yes then .uncertain else .aborted)
        else s.localState p
      let s₁ : ThreePCState P := { s with localState := st₁ }
      have hinv₁ : ThreePCInvariant votes s₁ := hcf₀.invariant hinv
      by_cases hall_ok : s.alive = Finset.univ ∧ ∀ q ∈ s.alive, st₁ q = .uncertain
      · exact threePC_termination_of_crashFree hreach
          (hcf₀.trans (crashFree_startPreCommit_finish hinv₁ hc hph hall_ok.1 hall_ok.2))
          rfl .commit fun _ _ => rfl
      · have hab_guard : s.alive ≠ Finset.univ ∨ ∃ q, st₁ q = .aborted := by
          by_contra! h
          refine hall_ok ⟨h.1, fun q hq => ?_⟩
          have h₁ : (st₁ q).isCommittable = false := hinv₁.phase_collecting hph q
          have h₂ : st₁ q ≠ .init := by
            by_cases hi : s.localState q = .init <;> simp only [st₁, hq, hi, and_self, and_false,
              ↓reduceIte]
            · split <;> decide
            · exact hi
          have h₃ := h.2 q
          cases hst : st₁ q <;> simp [hst, ThreePCLocalState.isCommittable] at h₁ h₂ h₃ ⊢
        have hstep_ab : threePCStep? votes s₁ .primaryAbort =
            some { s₁ with
              phase := .aborting
              localState := Function.update st₁ s.coord .aborted } := by
          have hc_nc : ¬(st₁ s.coord).isCommittable = true := by
            rw [hinv₁.phase_collecting hph s.coord]
            decide
          rw [threePCStep?, ite_eq_left ⟨hc, hph, hc_nc, hab_guard⟩]
        exact threePC_termination_of_crashFree hreach (hcf₀.trans (.step rfl hstep_ab
          (crashFree_finish_from_aborting (threePCInvariant_step hinv₁ hstep_ab) hc rfl)))
          rfl .abort fun p hp => by simp [ThreePCState.decision, s₁, hp]
    · exact threePC_termination_of_crashFree hreach (crashFree_finish_nonCollecting hinv hc hph)
        rfl (if s.phase = .aborting then .abort else .commit) fun p hp => by
          split <;> simp [ThreePCState.decision, hp]
  · obtain ⟨b, hb⟩ := halive
    obtain ⟨tr, d, hcf, hmtr, hdec, hagr, hval⟩ := threePCTerminate_mTr_globalPhase hreach hc hb
    refine ⟨tr, _, d, hcf, hmtr, ?_, hdec, hagr, hval⟩
    dsimp only [threePCTerminate]
    cases backupPhase s.alive s.localState <;> rfl

end ThreePCSafety

end Cslib.Distributed.AtomicCommit
