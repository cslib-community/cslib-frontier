/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Multiset.Basic

/-!
# Distributed Atomic Commitment and Fail-Stop Two-Phase Commit Step

This module specifies the distributed **Atomic Commitment** problem (`AC1` Uniform Agreement across
all deciding processes including crashed ones, `AC2` Abort Validity on any `no` vote, and `AC3`
failure-free Commit Nontriviality) and proves an intermediate **fail-stop register-state Two-Phase
Commit (`2PC`) step** toward [Gray1978], §5.8.3.3.2 (pp. 466–469), [Skeen1981], §§1–3
(pp. 134–137), and [SkeenStonebraker1983], §§II–IV (pp. 220–223), not the cited crash-recovery
log-replay endpoint (#7289).

In this fail-stop `2PC` step, a designated coordinator `coord : P` sends vote requests to all cohort
sites `r ≠ coord` in Phase 1. Each cohort casts its initial `Vote` (`yes` moving to `.uncertain`, or
`no` unilaterally deciding `.aborted`) and replies to `coord`. In Phase 2, `coord` decides
`.committed` and broadcasts `.commit` only if `votes coord = .yes` and every cohort replied `.yes`;
if `votes coord = .no`, any cohort replied `.no`, or a site crashed (timeout), `coord` decides
`.aborted` and broadcasts `.abort`. Stable undo/redo log forces ([Gray1978], §5.8.3.3.2, p. 468)
are abstracted as persistent per-site `TwoPCLocalState` registers retained across permanent
fail-stop crashes rather than crash-recovery log-replay restarts (#7289).

Within this fail-stop model we prove two complementary step families:

1. **Fail-stop safety and fault-free completion:** Across arbitrary fail-stop crashes and message
   omissions, decisions are write-once (`twoPC_decision_stable_failStop`) and every reachable
   configuration satisfies `UniformAgreement` (`twoPC_agreement_failStop`, `AC1`) and
   `AbortValidity` (`twoPC_abort_of_vote_no_failStop`, `AC2`). When no faults occur and all
   processes vote `yes`, `2PC` reaches unanimous `.commit` (`twoPC_failureFree_commit_failStop`,
   `AC3`); when any process votes `no`, a fault-free run reaches unanimous `.abort`
   (`twoPC_failureFree_abort_failStop`).
2. **Survivor uncertainty on coordinator crash (`2 ≤ Fintype.card P`):** Whenever at least two
   processes participate, there exist two reachable crash/omission configurations `sAbort` and
   `sCommit` with the same surviving operational cohort `{q}` (`q ≠ coord`, `votes q = .yes`,
   local state `.uncertain`, empty survivor inbox) such that `coord` voted `.no` and already
   decided `.abort` in `sAbort` whereas `coord` already decided `.commit` in `sCommit`
   (`twoPC_uncertain_bivalent_failStop`; on three or more sites, cohort-vote ambiguity with
   `votes coord = .yes` also arises). Consequently, no termination rule depending only on the
   surviving processes' states, votes, and inbox can safely decide for `q` without violating
   `UniformAgreement` (`twoPC_no_safe_survivor_termination_failStop`).

## Main definitions

* `Cslib.Distributed.AtomicCommit.Vote`: initial transaction vote (`yes` or `no`).
* `Cslib.Distributed.AtomicCommit.Decision`: irreversible outcome (`commit` or `abort`).
* `Cslib.Distributed.AtomicCommit.UniformAgreement`: `AC1` agreement across all deciding sites
  (operational or crashed).
* `Cslib.Distributed.AtomicCommit.AbortValidity`: `AC2` unilateral-abort validity
  (`(∃ p, votes p = .no) → ∀ q, dec q ≠ some .commit`).
* `Cslib.Distributed.AtomicCommit.AllDecided`,
  `Cslib.Distributed.AtomicCommit.OperationalDecided`: unanimous decision predicates.
* `Cslib.Distributed.AtomicCommit.TwoPCLocalState`,
  `Cslib.Distributed.AtomicCommit.TwoPCMsg`,
  `Cslib.Distributed.AtomicCommit.TwoPCState`,
  `Cslib.Distributed.AtomicCommit.TwoPCAction`: local states, network messages, global
  configurations, and transition labels of the fail-stop `2PC` step.
* `Cslib.Distributed.AtomicCommit.twoPCStep?`,
  `Cslib.Distributed.AtomicCommit.twoPCLts`,
  `Cslib.Distributed.AtomicCommit.TwoPCReachable`: operational `Cslib.LTS` semantics of the
  fail-stop `2PC` step with crashes and message omissions.
* `Cslib.Distributed.AtomicCommit.TwoPCSurvivorView`: projection of a `2PC` global state visible to
  the surviving operational sites.

## Main results

* `Cslib.Distributed.AtomicCommit.twoPC_decision_stable_failStop`: local `2PC` decisions are
  irreversible along reachable executions in the fail-stop register-state step.
* `Cslib.Distributed.AtomicCommit.twoPC_agreement_failStop`: fail-stop `2PC` step toward
  `UniformAgreement` (`AC1`) across arbitrary fail-stop crashes and message omissions.
* `Cslib.Distributed.AtomicCommit.twoPC_abort_of_vote_no_failStop`: fail-stop `2PC` step toward
  `AbortValidity` (`AC2`) in every reachable state.
* `Cslib.Distributed.AtomicCommit.twoPC_failureFree_commit_failStop`: fault-free all-`yes`
  execution of the fail-stop `2PC` model reaches `AllDecided _ .commit` (`AC3`).
* `Cslib.Distributed.AtomicCommit.twoPC_failureFree_abort_failStop`: fault-free execution of the
  fail-stop `2PC` model with at least one `no` vote reaches `AllDecided _ .abort`.
* `Cslib.Distributed.AtomicCommit.twoPC_uncertain_bivalent_failStop`: for `2 ≤ Fintype.card P`,
  exhibits reachable `sAbort` and `sCommit` with identical `TwoPCSurvivorView` on a surviving
  `.uncertain` cohort `q` (`votes q = .yes`) where `coord` has already decided `.abort` vs
  `.commit`.
* `Cslib.Distributed.AtomicCommit.twoPC_no_safe_survivor_termination_failStop`: for
  `2 ≤ Fintype.card P`, no survivor-only termination rule for the fail-stop `2PC` model preserves
  `UniformAgreement`.

## References

* [J. Gray, *Notes on Data Base Operating Systems*][Gray1978]
* [D. Skeen, *Nonblocking Commit Protocols*][Skeen1981]
* [D. Skeen, M. Stonebraker, *A Formal Model of Crash Recovery in a Distributed
  System*][SkeenStonebraker1983]
-/

public section

namespace Cslib.Distributed.AtomicCommit

open Cslib

/-! ### Atomic commitment specification -/

/-- Initial vote of a site on whether it is prepared to commit or unilaterally aborts. -/
inductive Vote where
  | yes
  | no
  deriving @[expose] DecidableEq, Repr

/-- Irreversible transaction outcome decided by a site. -/
inductive Decision where
  | commit
  | abort
  deriving @[expose] DecidableEq, Repr

/-- **Uniform Agreement (`AC1`):** any two sites (operational or crashed) that have reached
decisions agree on the same `Decision`. -/
@[expose] def UniformAgreement {P : Type*} (dec : P → Option Decision) : Prop :=
  ∀ p q d₁ d₂, dec p = some d₁ → dec q = some d₂ → d₁ = d₂

/-- **Abort Validity (`AC2`):** if any site initially voted `.no`, no site ever decides
`.commit`. -/
@[expose] def AbortValidity {P : Type*} (votes : P → Vote) (dec : P → Option Decision) : Prop :=
  (∃ p, votes p = .no) → ∀ q, dec q ≠ some .commit

/-- Every site in `P` has reached decision `d`. -/
@[expose] def AllDecided {P : Type*} (dec : P → Option Decision) (d : Decision) : Prop :=
  ∀ p, dec p = some d

/-- Every operational site in `alive` has reached decision `d`. -/
@[expose] def OperationalDecided {P : Type*} (alive : Finset P) (dec : P → Option Decision)
    (d : Decision) : Prop :=
  ∀ p ∈ alive, dec p = some d

/-- Finite-process decidability of `UniformAgreement`. -/
instance instDecidableUniformAgreement {P : Type*} [Fintype P]
    (dec : P → Option Decision) : Decidable (UniformAgreement dec) :=
  decidable_of_iff
    (∀ p q, (dec p).isSome = true → (dec q).isSome = true → dec p = dec q)
    ⟨fun h p q _ _ hp hq => by
       have heq := h p q (by simp [hp]) (by simp [hq])
       exact Option.some.inj (hp.symm.trans (heq.trans hq)),
     fun h p q hp hq => by
       obtain ⟨d₁, hd₁⟩ := Option.isSome_iff_exists.mp hp
       obtain ⟨d₂, hd₂⟩ := Option.isSome_iff_exists.mp hq
       rw [hd₁, hd₂, h p q d₁ d₂ hd₁ hd₂]⟩

/-- Finite-process decidability of `AbortValidity`. -/
instance instDecidableAbortValidity {P : Type*} [Fintype P] (votes : P → Vote)
    (dec : P → Option Decision) : Decidable (AbortValidity votes dec) :=
  inferInstanceAs (Decidable ((∃ p, votes p = .no) → ∀ q, dec q ≠ some .commit))

/-- Finite-process decidability of `AllDecided`. -/
instance instDecidableAllDecided {P : Type*} [Fintype P] (dec : P → Option Decision)
    (d : Decision) : Decidable (AllDecided dec d) :=
  inferInstanceAs (Decidable (∀ p, dec p = some d))

/-- Decidability of `OperationalDecided` over `alive : Finset P`. -/
instance instDecidableOperationalDecided {P : Type*} (alive : Finset P)
    (dec : P → Option Decision) (d : Decision) : Decidable (OperationalDecided alive dec d) :=
  inferInstanceAs (Decidable (∀ p ∈ alive, dec p = some d))

/-- Under `AbortValidity`, if at least one site voted `.no`, any decided outcome is `.abort`. -/
theorem AbortValidity.eq_abort_of_eq_some {P : Type*} {votes : P → Vote}
    {dec : P → Option Decision} (hval : AbortValidity votes dec) (hno : ∃ p, votes p = .no)
    {q : P} {d : Decision} (hq : dec q = some d) : d = .abort := by
  cases d; exacts [(hval hno q hq).elim, rfl]

/-! ### Fail-stop register-state Two-Phase Commit (`2PC`) step -/

/-- Local automaton states of centralized Two-Phase Commit ([Skeen1981], Figure 2, p. 135;
[Gray1978], §5.8.3.3.2, p. 468). -/
inductive TwoPCLocalState where
  /-- Initial state (`q_i`) prior to Phase 1 voting or request broadcast. -/
  | init
  /-- Coordinator Phase 1 state (`w_1`) awaiting cohort vote replies. -/
  | waitVotes
  /-- Cohort Phase 1 state (`w_i`) after voting `.yes` and forcing undo/redo logs, awaiting the
  coordinator's Phase 2 verdict. -/
  | uncertain
  /-- Final committed state (`c_i`). -/
  | committed
  /-- Final aborted state (`a_i`). -/
  | aborted
  deriving @[expose] DecidableEq, Repr

/-- Decision recorded in a `TwoPCLocalState` (`none` until `.committed` or `.aborted`). -/
@[expose] def TwoPCLocalState.decision : TwoPCLocalState → Option Decision
  | .committed => some .commit
  | .aborted => some .abort
  | .init | .waitVotes | .uncertain => none

/-- Final `TwoPCLocalState` corresponding to a `Decision`. -/
@[expose] def Decision.toTwoPCLocal : Decision → TwoPCLocalState
  | .commit => .committed
  | .abort => .aborted

@[simp] theorem TwoPCLocalState.decision_committed :
    TwoPCLocalState.committed.decision = some .commit := rfl

@[simp] theorem TwoPCLocalState.decision_aborted :
    TwoPCLocalState.aborted.decision = some .abort := rfl

@[simp] theorem TwoPCLocalState.decision_init : TwoPCLocalState.init.decision = none := rfl

@[simp] theorem TwoPCLocalState.decision_waitVotes :
    TwoPCLocalState.waitVotes.decision = none := rfl

@[simp] theorem TwoPCLocalState.decision_uncertain :
    TwoPCLocalState.uncertain.decision = none := rfl

@[simp] theorem Decision.decision_toTwoPCLocal (d : Decision) :
    d.toTwoPCLocal.decision = some d := by
  cases d <;> rfl

/-- A `TwoPCLocalState` decides `.commit` iff it is `.committed`. -/
theorem TwoPCLocalState.decision_eq_some_commit_iff {st : TwoPCLocalState} :
    st.decision = some .commit ↔ st = .committed := by
  cases st <;> simp [TwoPCLocalState.decision]

/-- A `TwoPCLocalState` decides `.abort` iff it is `.aborted`. -/
theorem TwoPCLocalState.decision_eq_some_abort_iff {st : TwoPCLocalState} :
    st.decision = some .abort ↔ st = .aborted := by
  cases st <;> simp [TwoPCLocalState.decision]

/-- Point-to-point protocol messages of centralized `2PC`. -/
inductive TwoPCMsg (P : Type*) where
  /-- Phase 1 `REQUEST_COMMIT` sent by the coordinator to cohort `dest`. -/
  | voteRequest (dest : P)
  /-- Phase 1 vote reply sent by cohort `src` to the coordinator. -/
  | voteReply (src : P) (vote : Vote)
  /-- Phase 2 final verdict (`COMMIT` or `ABORT`) sent by the coordinator to cohort `dest`. -/
  | verdict (dest : P) (dec : Decision)
  deriving @[expose] DecidableEq, Repr

/-- Recipient process of a `TwoPCMsg` given the designated coordinator `coord`. -/
@[expose] def TwoPCMsg.recipient {P : Type*} (coord : P) : TwoPCMsg P → P
  | .voteRequest dest => dest
  | .voteReply _ _ => coord
  | .verdict dest _ => dest

/-- Global configuration of centralized `2PC` under fail-stop crashes and message omissions. -/
structure TwoPCState (P : Type*) where
  /-- Local automaton state of each process (retained permanently even if the process crashes). -/
  localState : P → TwoPCLocalState
  /-- Set of cohorts from which the coordinator has received `.yes` replies. -/
  yesVotes : Finset P
  /-- Whether the coordinator has received at least one `.no` reply. -/
  sawNo : Bool
  /-- Currently operational (non-crashed) processes. -/
  alive : Finset P
  /-- Multiset of in-flight messages on the asynchronous network. -/
  msgs : Multiset (TwoPCMsg P)

/-- Decision vector of a global `TwoPCState` across all sites (operational or crashed). -/
@[expose] def TwoPCState.decision {P : Type*} (s : TwoPCState P) (p : P) : Option Decision :=
  (s.localState p).decision

/-- Initial global configuration of `2PC`: all processes operational in `.init` with empty
network. -/
@[expose] def twoPCStart (P : Type*) [Fintype P] : TwoPCState P where
  localState := fun _ => .init
  yesVotes := ∅
  sawNo := false
  alive := Finset.univ
  msgs := 0

/-- Transition labels of the `2PC` operational `LTS`. -/
inductive TwoPCAction (P : Type*) where
  /-- Coordinator initiates Phase 1 by broadcasting `voteRequest` to all cohorts `r ≠ coord`. -/
  | sendRequests
  /-- Cohort `p ≠ coord` processes `voteRequest p` and casts `votes p`. -/
  | recvRequest (p : P)
  /-- Coordinator processes `voteReply p v` in `.waitVotes`. -/
  | recvVote (p : P) (v : Vote)
  /-- Coordinator commits after collecting `.yes` from every cohort and checking its own `.yes`. -/
  | coordCommit
  /-- Coordinator aborts upon `votes coord = .no`, a `.no` reply, or a site crash timeout. -/
  | coordAbort
  /-- Cohort `p ≠ coord` processes `verdict p d` from the coordinator. -/
  | recvVerdict (p : P) (d : Decision)
  /-- Fail-stop crash of operational site `p`. -/
  | crash (p : P)
  /-- Network omission (loss) of an in-flight message `m`. -/
  | dropMsg (m : TwoPCMsg P)
  deriving @[expose] DecidableEq, Repr

/-- Whether a `TwoPCAction` is a normal message-passing step without crashes or message drops. -/
@[expose] def TwoPCAction.isFaultFree {P : Type*} : TwoPCAction P → Bool
  | .crash _ | .dropMsg _ => false
  | _ => true

/-- Partial transition function of centralized `2PC` for designated coordinator `coord` and initial
vote profile `votes`. -/
@[expose] def twoPCStep? {P : Type*} [DecidableEq P] [Fintype P] (coord : P) (votes : P → Vote)
    (s : TwoPCState P) (act : TwoPCAction P) : Option (TwoPCState P) :=
  let cohorts := (Finset.univ.erase coord).val
  match act with
  | .sendRequests =>
    if coord ∈ s.alive ∧ s.localState coord = .init then
      some { s with
        localState := Function.update s.localState coord .waitVotes
        msgs := s.msgs + cohorts.map .voteRequest }
    else none
  | .recvRequest p =>
    if p ≠ coord ∧ p ∈ s.alive ∧ s.localState p = .init ∧ TwoPCMsg.voteRequest p ∈ s.msgs then
      let nextSt : TwoPCLocalState := if votes p = .yes then .uncertain else .aborted
      some { s with
        localState := Function.update s.localState p nextSt
        msgs := s.msgs.erase (.voteRequest p) + {TwoPCMsg.voteReply p (votes p)} }
    else none
  | .recvVote p v =>
    if coord ∈ s.alive ∧ s.localState coord = .waitVotes ∧ TwoPCMsg.voteReply p v ∈ s.msgs then
      some { s with
        yesVotes := if v = .yes then insert p s.yesVotes else s.yesVotes
        sawNo := if v = .no then true else s.sawNo
        msgs := s.msgs.erase (.voteReply p v) }
    else none
  | .coordCommit =>
    if coord ∈ s.alive ∧ s.localState coord = .waitVotes ∧ votes coord = .yes ∧
        s.sawNo = false ∧ Finset.univ.erase coord ⊆ s.yesVotes then
      some { s with
        localState := Function.update s.localState coord .committed
        msgs := s.msgs + cohorts.map (fun r => TwoPCMsg.verdict r .commit) }
    else none
  | .coordAbort =>
    if coord ∈ s.alive ∧ s.localState coord = .waitVotes ∧
        (votes coord = .no ∨ s.sawNo = true ∨ s.alive ≠ Finset.univ) then
      some { s with
        localState := Function.update s.localState coord .aborted
        msgs := s.msgs + cohorts.map (fun r => TwoPCMsg.verdict r .abort) }
    else none
  | .recvVerdict p d =>
    if p ≠ coord ∧ p ∈ s.alive ∧ TwoPCMsg.verdict p d ∈ s.msgs ∧
        (s.localState p = .uncertain ∨ (d = .abort ∧ s.localState p = .init)) then
      some { s with
        localState := Function.update s.localState p d.toTwoPCLocal
        msgs := s.msgs.erase (.verdict p d) }
    else none
  | .crash p =>
    if p ∈ s.alive then
      some { s with alive := s.alive.erase p }
    else none
  | .dropMsg m =>
    if m ∈ s.msgs then
      some { s with msgs := s.msgs.erase m }
    else none

/-- Operational `Cslib.LTS` of the fail-stop register-state `2PC` step with crashes and message
omissions (after [Gray1978], §5.8.3.3.2, pp. 466–469). -/
@[expose] def twoPCLts {P : Type*} [DecidableEq P] [Fintype P] (coord : P) (votes : P → Vote) :
    LTS (TwoPCState P) (TwoPCAction P) where
  Tr s a s' := twoPCStep? coord votes s a = some s'

/-- Reachability of a `2PC` configuration from `twoPCStart P` in the fail-stop register-state
step. -/
@[expose] def TwoPCReachable {P : Type*} [DecidableEq P] [Fintype P] (coord : P) (votes : P → Vote)
    (s : TwoPCState P) : Prop :=
  (twoPCLts coord votes).CanReach (twoPCStart P) s

/-! ### Fail-stop safety (`AC1` and `AC2`) and decision stability of `2PC` -/

section Safety

variable {P : Type*} [DecidableEq P] [Fintype P] {coord : P} {votes : P → Vote}

private theorem twoPC_canReach_trans {s₁ s₂ s₃ : TwoPCState P}
    (h₁ : (twoPCLts coord votes).CanReach s₁ s₂) (h₂ : (twoPCLts coord votes).CanReach s₂ s₃) :
    (twoPCLts coord votes).CanReach s₁ s₃ :=
  h₁.elim fun _ hm₁ => h₂.elim fun _ hm₂ => ⟨_, hm₁.comp _ hm₂⟩

private theorem twoPC_canReach_step {s₁ s₂ s₃ : TwoPCState P} {a : TwoPCAction P}
    (htr : twoPCStep? coord votes s₁ a = some s₂)
    (hrest : (twoPCLts coord votes).CanReach s₂ s₃) :
    (twoPCLts coord votes).CanReach s₁ s₃ :=
  hrest.elim fun tr hm => ⟨a :: tr, .stepL htr hm⟩

omit [Fintype P] in
private theorem decision_update_of_none {st : P → TwoPCLocalState} {q p : P}
    {newSt : TwoPCLocalState} {d : Decision}
    (hq : (st q).decision = none) (hd : (st p).decision = some d) :
    (Function.update st q newSt p).decision = some d := by
  by_cases hp : p = q
  · subst hp; rw [hq] at hd; cases hd
  · rwa [Function.update_of_ne hp]

private theorem step_decision_stable {s s' : TwoPCState P} {act : TwoPCAction P}
    (hstep : twoPCStep? coord votes s act = some s') {p : P} {d : Decision}
    (hd : s.decision p = some d) : s'.decision p = some d := by
  cases act <;> dsimp only [twoPCStep?] at hstep <;> split at hstep <;> cases hstep
  all_goals first
    | exact hd
    | exact decision_update_of_none (by cases h : s.localState _ <;> simp_all) hd

/-- Fail-stop register-state step toward [Gray1978], §5.8.3.3.2 (p. 468), not the cited
crash-recovery log-replay result (#7289): once a site decides `.commit` or `.abort` in `twoPCLts`,
its decision is preserved along all subsequent transitions (including fail-stop crashes and message
drops). -/
theorem twoPC_decision_stable_failStop {s s' : TwoPCState P}
    (hreach : (twoPCLts coord votes).CanReach s s') {p : P} {d : Decision}
    (hd : s.decision p = some d) : s'.decision p = some d := by
  rcases hreach with ⟨tr, hmtr⟩
  exact (twoPCLts coord votes).mtrInv_of_trInv
    (fun _ _ _ hstep hd' => step_decision_stable hstep hd') _ _ _ hmtr hd

/-- Inductive safety invariant for centralized `2PC`. -/
private structure TwoPCInvariant (coord : P) (votes : P → Vote) (s : TwoPCState P) : Prop where
  yesVotes_yes : ∀ p ∈ s.yesVotes, votes p = .yes
  voteReply_yes : ∀ p, TwoPCMsg.voteReply p .yes ∈ s.msgs → votes p = .yes
  committed_imp_coord : ∀ p, s.localState p = .committed → s.localState coord = .committed
  verdict_commit_imp_coord :
    ∀ p, TwoPCMsg.verdict p .commit ∈ s.msgs → s.localState coord = .committed
  coord_committed_all_yes : s.localState coord = .committed → ∀ q, votes q = .yes
  verdict_abort_imp_coord :
    ∀ p, TwoPCMsg.verdict p .abort ∈ s.msgs → s.localState coord = .aborted
  aborted_imp_no_or_coord :
    ∀ p, s.localState p = .aborted → votes p = .no ∨ s.localState coord = .aborted

omit [DecidableEq P] in
private theorem twoPCInvariant_start : TwoPCInvariant coord votes (twoPCStart P) where
  yesVotes_yes _ hp := absurd hp (Finset.notMem_empty _)
  voteReply_yes _ hm := absurd hm (Multiset.notMem_zero _)
  committed_imp_coord _ h := by simp [twoPCStart] at h
  verdict_commit_imp_coord _ hm := absurd hm (Multiset.notMem_zero _)
  coord_committed_all_yes h := by simp [twoPCStart] at h
  verdict_abort_imp_coord _ hm := absurd hm (Multiset.notMem_zero _)
  aborted_imp_no_or_coord _ h := by simp [twoPCStart] at h

private theorem mem_of_mem_add_map_ne {α β : Type*} {ms : Multiset β} {xs : Multiset α}
    {f : α → β} {m : β} (hne : ∀ x, f x ≠ m) (hm : m ∈ ms + xs.map f) : m ∈ ms :=
  (Multiset.mem_add.mp hm).resolve_right fun h =>
    let ⟨x, _, hx⟩ := Multiset.mem_map.mp h
    hne x hx

omit [Fintype P] in
private theorem twoPCInvariant_coord_broadcast {s : TwoPCState P} {newSt : TwoPCLocalState}
    {xs : Multiset P} {f : P → TwoPCMsg P} (hinv : TwoPCInvariant coord votes s)
    (hnc : s.localState coord ≠ .committed) (hna : s.localState coord ≠ .aborted)
    (hnot_rep : ∀ p r, f r ≠ .voteReply p .yes)
    (hnot_vcom : newSt ≠ .committed → ∀ p r, f r ≠ .verdict p .commit)
    (hnot_vab : newSt ≠ .aborted → ∀ p r, f r ≠ .verdict p .abort)
    (hall_yes : newSt = .committed → ∀ q, votes q = .yes) :
    TwoPCInvariant coord votes
      { s with
        localState := Function.update s.localState coord newSt
        msgs := s.msgs + xs.map f } := by
  refine ⟨hinv.yesVotes_yes,
    fun p hm => hinv.voteReply_yes p (mem_of_mem_add_map_ne (hnot_rep p) hm),
    fun p hp => ?_, fun p hm => ?_, fun hc => hall_yes (by simpa using hc),
    fun p hm => ?_, fun p hp => ?_⟩
  · by_cases h : newSt = .committed
    · simp [h]
    · rcases eq_or_ne p coord with rfl | hpc
      · exact absurd (by simpa using hp) h
      · exact absurd (hinv.committed_imp_coord p (by simpa [hpc] using hp)) hnc
  · by_cases h : newSt = .committed
    · simp [h]
    · exact absurd (hinv.verdict_commit_imp_coord p (mem_of_mem_add_map_ne (hnot_vcom h p) hm)) hnc
  · by_cases h : newSt = .aborted
    · simp [h]
    · exact absurd (hinv.verdict_abort_imp_coord p (mem_of_mem_add_map_ne (hnot_vab h p) hm)) hna
  · by_cases h : newSt = .aborted
    · exact Or.inr (by simp [h])
    · rcases eq_or_ne p coord with rfl | hpc
      · exact absurd (by simpa using hp) h
      · exact Or.inl ((hinv.aborted_imp_no_or_coord p (by simpa [hpc] using hp)).resolve_right hna)

omit [Fintype P] in
private theorem twoPCInvariant_cohort_step {s : TwoPCState P} {q : P}
    {newSt : TwoPCLocalState} {msgs' : Multiset (TwoPCMsg P)}
    (hinv : TwoPCInvariant coord votes s) (hqc : q ≠ coord)
    (hrep : ∀ p, TwoPCMsg.voteReply p .yes ∈ msgs' →
      TwoPCMsg.voteReply p .yes ∈ s.msgs ∨ votes p = .yes)
    (hsub_v : ∀ p d, TwoPCMsg.verdict p d ∈ msgs' → TwoPCMsg.verdict p d ∈ s.msgs)
    (hcom_q : newSt = .committed → s.localState coord = .committed)
    (hab_q : newSt = .aborted → votes q = .no ∨ s.localState coord = .aborted) :
    TwoPCInvariant coord votes
      { s with localState := Function.update s.localState q newSt, msgs := msgs' } := by
  have hcoord : Function.update s.localState q newSt coord = s.localState coord :=
    Function.update_of_ne hqc.symm _ _
  refine ⟨hinv.yesVotes_yes,
    fun p hm => (hrep p hm).elim (hinv.voteReply_yes p) id, ?_,
    fun p hm => hcoord.trans (hinv.verdict_commit_imp_coord p (hsub_v p .commit hm)),
    fun hc => hinv.coord_committed_all_yes (hcoord ▸ hc),
    fun p hm => hcoord.trans (hinv.verdict_abort_imp_coord p (hsub_v p .abort hm)), ?_⟩
  · intro p hp; dsimp only at hp ⊢
    rw [hcoord, Function.update_apply] at *; split_ifs at hp with hpq
    exacts [hcom_q hp, hinv.committed_imp_coord p hp]
  · intro p hp; dsimp only at hp ⊢
    rw [hcoord, Function.update_apply] at *; split_ifs at hp with hpq
    exacts [hpq ▸ hab_q hp, hinv.aborted_imp_no_or_coord p hp]

private theorem twoPCInvariant_step {s s' : TwoPCState P} {act : TwoPCAction P}
    (hinv : TwoPCInvariant coord votes s) (hstep : twoPCStep? coord votes s act = some s') :
    TwoPCInvariant coord votes s' := by
  cases act <;> dsimp only [twoPCStep?] at hstep <;> split at hstep <;> cases hstep
  case sendRequests.isTrue hg =>
    exact twoPCInvariant_coord_broadcast hinv (by rw [hg.2]; decide) (by rw [hg.2]; decide)
      (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
      (fun h => by cases h)
  case recvRequest.isTrue q hg =>
    refine twoPCInvariant_cohort_step hinv hg.1
      (fun p hm => ?_) (fun p d hm => ?_)
      (fun hp => by split at hp <;> cases hp)
      (fun hp => by cases hv : votes q <;> [simp only [hv, ↓reduceIte, reduceCtorEq] at hp;
        exact Or.inl rfl])
    · rcases Multiset.mem_add.mp hm with hm | heq
      · exact Or.inl (Multiset.mem_of_mem_erase hm)
      · obtain ⟨rfl, hv⟩ := TwoPCMsg.voteReply.inj (Multiset.mem_singleton.mp heq)
        exact Or.inr hv.symm
    · rcases Multiset.mem_add.mp hm with hm | heq
      · exact Multiset.mem_of_mem_erase hm
      · cases Multiset.mem_singleton.mp heq
  case recvVote.isTrue q v hg =>
    have he := @Multiset.mem_of_mem_erase
    refine { hinv with
      yesVotes_yes := fun p hp => ?_
      voteReply_yes := fun p hm => hinv.voteReply_yes p (he hm)
      verdict_commit_imp_coord := fun p hm => hinv.verdict_commit_imp_coord p (he hm)
      verdict_abort_imp_coord := fun p hm => hinv.verdict_abort_imp_coord p (he hm) }
    dsimp only at hp
    cases v
    · rcases Finset.mem_insert.mp hp with rfl | hp
      exacts [hinv.voteReply_yes p hg.2.2, hinv.yesVotes_yes p hp]
    · exact hinv.yesVotes_yes p hp
  case coordCommit.isTrue hg =>
    exact twoPCInvariant_coord_broadcast hinv (by rw [hg.2.1]; decide) (by rw [hg.2.1]; decide)
      (fun _ _ h => by cases h) (fun h => absurd rfl h) (fun _ _ _ h => by cases h) fun _ r =>
        if hrc : r = coord then hrc ▸ hg.2.2.1
        else hinv.yesVotes_yes r (hg.2.2.2.2 (Finset.mem_erase.mpr ⟨hrc, Finset.mem_univ r⟩))
  case coordAbort.isTrue hg =>
    exact twoPCInvariant_coord_broadcast hinv (by rw [hg.2.1]; decide) (by rw [hg.2.1]; decide)
      (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) (fun h => absurd rfl h)
      (fun h => by cases h)
  case recvVerdict.isTrue q d hg =>
    exact twoPCInvariant_cohort_step hinv hg.1
      (fun _ hm => Or.inl (Multiset.mem_of_mem_erase hm))
      (fun _ _ hm => Multiset.mem_of_mem_erase hm)
      (fun hp => by cases d <;> [exact hinv.verdict_commit_imp_coord q hg.2.2.1; cases hp])
      (fun hp => by cases d <;> [cases hp; exact Or.inr (hinv.verdict_abort_imp_coord q hg.2.2.1)])
  case crash.isTrue => exact { hinv with }
  case dropMsg.isTrue =>
    have he := @Multiset.mem_of_mem_erase
    exact { hinv with
      voteReply_yes := fun p hm => hinv.voteReply_yes p (he hm)
      verdict_commit_imp_coord := fun p hm => hinv.verdict_commit_imp_coord p (he hm)
      verdict_abort_imp_coord := fun p hm => hinv.verdict_abort_imp_coord p (he hm) }

private theorem twoPCInvariant_of_reachable {s : TwoPCState P}
    (hreach : TwoPCReachable coord votes s) : TwoPCInvariant coord votes s := by
  rcases hreach with ⟨tr, hmtr⟩
  exact (twoPCLts coord votes).mtrInv_of_trInv
    (fun _ _ _ hstep hinv => twoPCInvariant_step hinv hstep) _ _ _ hmtr twoPCInvariant_start

omit [DecidableEq P] [Fintype P] in
private theorem TwoPCInvariant.not_commit_and_abort {s : TwoPCState P}
    (hinv : TwoPCInvariant coord votes s) {p q : P}
    (hp : s.decision p = some .commit) (hq : s.decision q = some .abort) : False := by
  have hc := hinv.committed_imp_coord p (TwoPCLocalState.decision_eq_some_commit_iff.mp hp)
  rcases hinv.aborted_imp_no_or_coord q (TwoPCLocalState.decision_eq_some_abort_iff.mp hq) with
    hno | hca
  · exact absurd (hinv.coord_committed_all_yes hc q) (by rw [hno]; decide)
  · exact absurd (hc.symm.trans hca) (by decide)

/-- Fail-stop register-state step toward [Gray1978], §5.8.3.3.2 (p. 469) and [Skeen1981], §2
(p. 136), not the cited crash-recovery log-replay result (#7289): in every reachable configuration
of `twoPCLts` (across arbitrary fail-stop site crashes and message omissions), all decided
sites—operational or crashed—satisfy `UniformAgreement` (`AC1`). -/
theorem twoPC_agreement_failStop {s : TwoPCState P} (hreach : TwoPCReachable coord votes s) :
    UniformAgreement s.decision := by
  have hinv := twoPCInvariant_of_reachable hreach
  intro p q d₁ d₂ hp hq
  cases d₁ <;> cases d₂
  exacts [rfl, (hinv.not_commit_and_abort hp hq).elim, (hinv.not_commit_and_abort hq hp).elim, rfl]

/-- Fail-stop register-state step toward [Gray1978], §5.8.3.3.2 (p. 468) and [Skeen1981], §2
(p. 136), not the cited crash-recovery log-replay result (#7289): if any site voted `.no`, no site
decides `.commit` in any reachable configuration of `twoPCLts` (`AC2`). -/
theorem twoPC_abort_of_vote_no_failStop {s : TwoPCState P}
    (hreach : TwoPCReachable coord votes s) :
    AbortValidity votes s.decision := by
  have hinv := twoPCInvariant_of_reachable hreach
  intro ⟨p, hp⟩ q hq
  simpa [hp] using hinv.coord_committed_all_yes
    (hinv.committed_imp_coord q (TwoPCLocalState.decision_eq_some_commit_iff.mp hq)) p

/-! ### Failure-free execution (`AC3` and abort completion) -/

private def FaultFreeMTr (coord : P) (votes : P → Vote) (s₁ s₂ : TwoPCState P) : Prop :=
  ∃ tr, (∀ a ∈ tr, a.isFaultFree = true) ∧ (twoPCLts coord votes).MTr s₁ tr s₂

private theorem FaultFreeMTr.refl (s : TwoPCState P) : FaultFreeMTr coord votes s s :=
  ⟨[], fun _ h => absurd h List.not_mem_nil, .refl⟩

private theorem FaultFreeMTr.step {s₁ s₂ s₃ : TwoPCState P} {a : TwoPCAction P}
    (ha : a.isFaultFree = true) (htr : twoPCStep? coord votes s₁ a = some s₂)
    (hrest : FaultFreeMTr coord votes s₂ s₃) : FaultFreeMTr coord votes s₁ s₃ :=
  hrest.elim fun _ ⟨hff, hm⟩ => ⟨_, List.forall_mem_cons.mpr ⟨ha, hff⟩, .stepL htr hm⟩

private theorem FaultFreeMTr.trans {s₁ s₂ s₃ : TwoPCState P}
    (h₁ : FaultFreeMTr coord votes s₁ s₂) (h₂ : FaultFreeMTr coord votes s₂ s₃) :
    FaultFreeMTr coord votes s₁ s₃ :=
  h₁.elim fun _ ⟨hff₁, hm₁⟩ => h₂.elim fun _ ⟨hff₂, hm₂⟩ =>
    ⟨_, List.forall_mem_append.mpr ⟨hff₁, hff₂⟩, hm₁.comp _ hm₂⟩

/-- Generic fault-free sweep over cohorts `R` (`coord ∉ R`), consuming `R.val.map msgOf` from
`msgs`, updating each `r ∈ R`'s local state to `dst`, and optionally adding `R` to `yesVotes`. -/
private theorem faultFree_cohort_sweep
    {msgOf : P → TwoPCMsg P} {dst : TwoPCLocalState}
    {pred coordPred : TwoPCLocalState → Prop} {addYes : Bool} {sn : Bool}
    (hstep_q : ∀ (q : P) (st : P → TwoPCLocalState) (yv : Finset P)
      (ms : Multiset (TwoPCMsg P)),
      q ≠ coord → coordPred (st coord) → pred (st q) →
      FaultFreeMTr coord votes
        { localState := st, yesVotes := yv, sawNo := sn, alive := Finset.univ,
          msgs := ms + {msgOf q} }
        { localState := Function.update st q dst
          yesVotes := if addYes then insert q yv else yv
          sawNo := sn, alive := Finset.univ, msgs := ms }) :
    ∀ R : Finset P, coord ∉ R →
      ∀ (st : P → TwoPCLocalState) (yv : Finset P) (rest : Multiset (TwoPCMsg P)),
        coordPred (st coord) → (∀ r ∈ R, pred (st r)) →
        FaultFreeMTr coord votes
          { localState := st, yesVotes := yv, sawNo := sn, alive := Finset.univ,
            msgs := rest + R.val.map msgOf }
          { localState := fun p => if p ∈ R then dst else st p
            yesVotes := if addYes then yv ∪ R else yv
            sawNo := sn, alive := Finset.univ, msgs := rest } := by
  intro R
  induction R using Finset.induction_on with
  | empty =>
    intro _ st yv rest _ _
    cases addYes <;> simpa using FaultFreeMTr.refl (coord := coord) (votes := votes) _
  | @insert q R hqR ih =>
    intro hcoord st yv rest hst_c hst_R
    have hqc : q ≠ coord := fun h => hcoord (h ▸ Finset.mem_insert_self q R)
    have hstep := hstep_q q st yv (rest + R.val.map msgOf) hqc hst_c
      (hst_R q (Finset.mem_insert_self q R))
    have hrest := ih (fun h => hcoord (Finset.mem_insert_of_mem h))
      (Function.update st q dst) (if addYes then insert q yv else yv) rest
      (by rwa [Function.update_of_ne hqc.symm]) fun r hr => by
        simpa [ne_of_mem_of_not_mem hr hqR] using hst_R r (Finset.mem_insert_of_mem hr)
    have hmsgs : rest + (insert q R).val.map msgOf = rest + R.val.map msgOf + {msgOf q} := by
      rw [Finset.insert_val_of_notMem hqR, Multiset.map_cons, ← Multiset.singleton_add,
        Multiset.add_comm {msgOf q}, ← Multiset.add_assoc]
    have hloc : (fun p => if p ∈ R then dst else Function.update st q dst p) =
        (fun p => if p ∈ insert q R then dst else st p) := funext fun p => by
      by_cases hpq : p = q <;> simp [hpq]
    have hyv : (if addYes then (if addYes then insert q yv else yv) ∪ R
        else if addYes then insert q yv else yv) =
        (if addYes then yv ∪ insert q R else yv) := by
      cases addYes <;> simp [Finset.union_insert, Finset.insert_union]
    rw [hmsgs]
    simpa only [hloc, hyv] using hstep.trans hrest

/-- Deliver Phase 2 verdicts `d` to every cohort in `R`. -/
private theorem faultFree_deliver_verdicts (d : Decision) (R : Finset P) (hcoord : coord ∉ R)
    (st : P → TwoPCLocalState) (yv : Finset P) (sn : Bool) (rest : Multiset (TwoPCMsg P))
    (hst_R : ∀ r ∈ R, st r = .uncertain ∨ (d = .abort ∧ st r = .init)) :
    FaultFreeMTr coord votes
      { localState := st, yesVotes := yv, sawNo := sn, alive := Finset.univ,
        msgs := rest + R.val.map (fun r => TwoPCMsg.verdict r d) }
      { localState := fun p => if p ∈ R then d.toTwoPCLocal else st p
        yesVotes := yv, sawNo := sn, alive := Finset.univ, msgs := rest } :=
  faultFree_cohort_sweep (addYes := false) (coordPred := fun _ => True)
    (pred := fun s => s = .uncertain ∨ (d = .abort ∧ s = .init))
    (fun q st yv ms hqc _ hq => .step (a := .recvVerdict q d) rfl
      (by simp [twoPCStep?, hqc, hq,
        Multiset.erase_add_right_pos _ (Multiset.mem_singleton_self _)]) (.refl _))
    R hcoord st yv rest trivial hst_R

private abbrev twoPCAfterRequests (coord : P) : TwoPCState P where
  localState := Function.update (fun _ => .init) coord .waitVotes
  yesVotes := ∅
  sawNo := false
  alive := Finset.univ
  msgs := 0 + (Finset.univ.erase coord).val.map .voteRequest

private theorem twoPCStep?_sendRequests_start (coord : P) (votes : P → Vote) :
    twoPCStep? coord votes (twoPCStart P) .sendRequests = some (twoPCAfterRequests coord) := by
  simp [twoPCStep?, twoPCStart, twoPCAfterRequests]

private abbrev twoPCAfterRecvRequest (coord : P) (votes : P → Vote) (q : P) : TwoPCState P where
  localState := Function.update (twoPCAfterRequests coord).localState q
    (if votes q = .yes then .uncertain else .aborted)
  yesVotes := ∅
  sawNo := false
  alive := Finset.univ
  msgs := (twoPCAfterRequests coord).msgs.erase (.voteRequest q) + {.voteReply q (votes q)}

private theorem twoPCStep?_recvRequest_after {q : P} (hqc : q ≠ coord) :
    twoPCStep? coord votes (twoPCAfterRequests coord) (.recvRequest q) =
      some (twoPCAfterRecvRequest coord votes q) := by
  simp [twoPCStep?, hqc, Multiset.mem_erase_of_ne hqc]

private theorem twoPCStep?_coordAbort {s : TwoPCState P} (halive : s.alive = Finset.univ)
    (hwait : s.localState coord = .waitVotes) (hcond : votes coord = .no ∨ s.sawNo = true) :
    twoPCStep? coord votes s .coordAbort =
      some { s with
        localState := Function.update s.localState coord .aborted
        msgs := s.msgs + (Finset.univ.erase coord).val.map (fun r => .verdict r .abort) } := by
  simp [twoPCStep?, halive, hwait, hcond]

/-- Shared all-`.yes` execution prefix from `twoPCStart P` through Phase 1 vote collection and
`coordCommit`, used by both `twoPC_failureFree_commit_failStop` and
`twoPC_uncertain_bivalent_failStop`. -/
private theorem faultFree_to_coordCommit (coord : P) (hyes : ∀ p, votes p = .yes) :
    FaultFreeMTr coord votes (twoPCStart P)
      { localState := fun p => if p = coord then .committed else .uncertain
        yesVotes := Finset.univ.erase coord
        sawNo := false
        alive := Finset.univ
        msgs := 0 + (Finset.univ.erase coord).val.map (fun r => TwoPCMsg.verdict r .commit) } := by
  let C := Finset.univ.erase coord
  have hff₂ := faultFree_cohort_sweep (coord := coord) (votes := votes) (msgOf := .voteRequest)
    (dst := .uncertain) (pred := (· = .init)) (coordPred := (· = .waitVotes))
    (addYes := true) (sn := false)
    (fun q st yv ms hqc hst_c hq =>
      .step (a := .recvRequest q) (s₂ :=
        { localState := Function.update st q .uncertain, yesVotes := yv, sawNo := false
          alive := Finset.univ, msgs := ms + {.voteReply q .yes} }) rfl
        (by simp [twoPCStep?, hqc, hq, hyes q,
          Multiset.erase_add_right_pos _ (Multiset.mem_singleton_self _)])
        (.step (a := .recvVote q .yes) rfl (by simp [twoPCStep?, hqc.symm, hst_c,
          Multiset.erase_add_right_pos _ (Multiset.mem_singleton_self _)]) (.refl _)))
    C (Finset.notMem_erase coord _) (twoPCAfterRequests coord).localState ∅ 0
    (by simp) fun r hr => by simp [Finset.ne_of_mem_erase hr]
  have hstep_com : twoPCStep? coord votes
      { localState := fun p => if p ∈ C then .uncertain else (twoPCAfterRequests coord).localState p
        yesVotes := ∅ ∪ C, sawNo := false, alive := Finset.univ, msgs := 0 } .coordCommit =
      some { localState := fun p => if p = coord then .committed else .uncertain
             yesVotes := C, sawNo := false, alive := Finset.univ
             msgs := 0 + C.val.map (fun r => TwoPCMsg.verdict r .commit) } := by
    simp only [twoPCStep?, C, hyes coord, Finset.mem_univ, Finset.notMem_erase, ↓reduceIte,
      Function.update_self, Finset.empty_union, Finset.Subset.rfl, and_self, Option.some.injEq,
      TwoPCState.mk.injEq, and_true]
    funext p; by_cases hpc : p = coord <;> simp [hpc]
  exact .step rfl (twoPCStep?_sendRequests_start coord votes)
    (hff₂.trans (.step rfl hstep_com (.refl _)))

/-- Fail-stop register-state step toward [Gray1978], §5.8.3.3.2 (pp. 467–468), not the cited
crash-recovery log-replay result (#7289): when all sites vote `.yes`, `twoPCLts` admits a
crash-free, omission-free execution from `twoPCStart P` reaching `AllDecided s.decision .commit`
with all sites operational and an empty network (`AC3`). -/
theorem twoPC_failureFree_commit_failStop (coord : P) (hyes : ∀ p, votes p = .yes) :
    ∃ tr s, (∀ a ∈ tr, a.isFaultFree = true) ∧
      (twoPCLts coord votes).MTr (twoPCStart P) tr s ∧
      AllDecided s.decision .commit ∧ s.alive = Finset.univ ∧ s.msgs = 0 := by
  let C := Finset.univ.erase coord
  have hff₄ := faultFree_deliver_verdicts (coord := coord) (votes := votes) .commit C
    (Finset.notMem_erase coord _) (fun p => if p = coord then .committed else .uncertain) C false 0
    fun r hr => Or.inl (by simp [Finset.ne_of_mem_erase hr])
  obtain ⟨tr, hff, hmtr⟩ := (faultFree_to_coordCommit coord hyes).trans hff₄
  refine ⟨tr, _, hff, hmtr, fun p => ?_, rfl, rfl⟩
  by_cases hpc : p = coord <;> simp [TwoPCState.decision, C, hpc]

/-- Fail-stop register-state step toward [Gray1978], §5.8.3.3.2 (pp. 467–468), not the cited
crash-recovery log-replay result (#7289): when at least one site votes `.no`, `twoPCLts` admits a
crash-free, omission-free execution from `twoPCStart P` reaching `AllDecided s.decision .abort`. -/
theorem twoPC_failureFree_abort_failStop (coord : P) (hno : ∃ p, votes p = .no) :
    ∃ tr s, (∀ a ∈ tr, a.isFaultFree = true) ∧
      (twoPCLts coord votes).MTr (twoPCStart P) tr s ∧
      AllDecided s.decision .abort ∧ s.alive = Finset.univ := by
  let C := Finset.univ.erase coord
  have hstep_req := twoPCStep?_sendRequests_start coord votes
  have ⟨s, hff_s, halive_s, hwait_s, hcond_s, hcoh_s⟩ :
      ∃ s : TwoPCState P, FaultFreeMTr coord votes (twoPCStart P) s ∧
        s.alive = Finset.univ ∧ s.localState coord = .waitVotes ∧
        (votes coord = .no ∨ s.sawNo = true) ∧
        ∀ p ≠ coord, s.localState p = .init ∨ s.localState p = .aborted := by
    by_cases hcno : votes coord = .no
    · exact ⟨twoPCAfterRequests coord, .step rfl hstep_req (.refl _), rfl, by simp,
        Or.inl hcno, fun p hp => Or.inl (by simp [hp])⟩
    · rcases hno with ⟨p₀, hp₀⟩
      have hp₀c : p₀ ≠ coord := fun h => hcno (h ▸ hp₀)
      let s₂ := twoPCAfterRecvRequest coord votes p₀
      have hstep_v : twoPCStep? coord votes s₂ (.recvVote p₀ .no) =
          some { s₂ with sawNo := true, msgs := s₂.msgs.erase (.voteReply p₀ .no) } := by
        simp [twoPCStep?, s₂, hp₀c.symm, hp₀]
      refine ⟨_, .step rfl hstep_req (.step rfl (twoPCStep?_recvRequest_after hp₀c)
        (.step rfl hstep_v (.refl _))), rfl, by simp [s₂, hp₀c.symm], Or.inr rfl, fun p hp => ?_⟩
      by_cases hpp₀ : p = p₀ <;> simp [s₂, hp, hpp₀, hp₀]
  have hstep_ab := twoPCStep?_coordAbort halive_s hwait_s hcond_s
  let R := C.filter (fun r => s.localState r = .init)
  have hCval : C.val = (C \ R).val + R.val := by
    rw [← Finset.disjUnion_val _ _ Finset.sdiff_disjoint, Finset.disjUnion_eq_union,
      Finset.sdiff_union_of_subset (Finset.filter_subset _ C)]
  have hff_del := faultFree_deliver_verdicts (coord := coord) (votes := votes) .abort R
    (fun h => Finset.notMem_erase coord _ (Finset.filter_subset _ C h))
    (Function.update s.localState coord .aborted) s.yesVotes s.sawNo
    (s.msgs + (C \ R).val.map (fun r => .verdict r .abort)) fun r hr =>
      Or.inr ⟨rfl, by rw [Function.update_of_ne (Finset.ne_of_mem_erase
        (Finset.filter_subset _ C hr))]; exact (Finset.mem_filter.mp hr).2⟩
  rw [Multiset.add_assoc, ← Multiset.map_add, ← hCval, ← halive_s] at hff_del
  obtain ⟨tr, hff, hmtr⟩ := hff_s.trans (.step rfl hstep_ab hff_del)
  refine ⟨tr, _, hff, hmtr, fun p => ?_, halive_s⟩
  rcases eq_or_ne p coord with rfl | hpc
  · simp [TwoPCState.decision, R, C]
  · rcases hcoh_s p hpc with h | h <;> simp [TwoPCState.decision, R, C, hpc, h]

/-! ### Coordinator-crash uncertainty and inherent blocking of `2PC` -/

/-- Projection of a `2PC` global configuration visible to the surviving operational processes:
the operational survivor set `alive`, each survivor's local state (masked to `.init` outside
`alive`), each survivor's initial vote (masked to `.yes` outside `alive`), and all in-flight
messages addressed to survivors. -/
structure TwoPCSurvivorView (P : Type*) where
  /-- Currently operational sites. -/
  alive : Finset P
  /-- Local states of operational sites (`.init` outside `alive`). -/
  survivorState : P → TwoPCLocalState
  /-- Initial votes of operational sites (`.yes` outside `alive`). -/
  survivorVote : P → Vote
  /-- In-flight messages addressed to operational sites. -/
  inbox : Multiset (TwoPCMsg P)

/-- Extract the survivor-visible projection of a `2PC` configuration `s`. -/
@[expose] def TwoPCState.survivorView {P : Type*} [DecidableEq P] (coord : P) (votes : P → Vote)
    (s : TwoPCState P) : TwoPCSurvivorView P where
  alive := s.alive
  survivorState := fun p => if p ∈ s.alive then s.localState p else .init
  survivorVote := fun p => if p ∈ s.alive then votes p else .yes
  inbox := s.msgs.filter (fun m => m.recipient coord ∈ s.alive)

private theorem canReach_drop_all_msgs (s : TwoPCState P) :
    (twoPCLts coord votes).CanReach s { s with msgs := 0 } := by
  obtain ⟨st, yv, sn, al, ms⟩ := s
  induction ms using Multiset.induction_on with
  | empty => exact LTS.CanReach.refl _ _
  | @cons m ms ih => exact twoPC_canReach_step (a := .dropMsg m) (by simp [twoPCStep?]) ih

private theorem canReach_crash_set :
    ∀ (dead : Finset P) (s : TwoPCState P), dead ⊆ s.alive →
      (twoPCLts coord votes).CanReach s { s with alive := s.alive \ dead } := by
  intro dead s hsub
  induction dead using Finset.induction_on generalizing s with
  | empty => simpa using LTS.CanReach.refl (twoPCLts coord votes) s
  | @insert p dead hp ih =>
    have hstep : twoPCStep? coord votes s (.crash p) = some { s with alive := s.alive.erase p } :=
      by simp [twoPCStep?, hsub (Finset.mem_insert_self p dead)]
    convert twoPC_canReach_step hstep
      (ih { s with alive := s.alive.erase p } fun r hr => Finset.mem_erase.mpr
        ⟨ne_of_mem_of_not_mem hr hp, hsub (Finset.mem_insert_of_mem hr)⟩) using 2
    exact Finset.ext fun _ => by simp [and_assoc, and_comm, and_left_comm]

private theorem canReach_isolate_survivor {s : TwoPCState P} (halive : s.alive = Finset.univ)
    (q : P) : (twoPCLts coord votes).CanReach s { s with alive := {q}, msgs := 0 } := by
  have hq : s.alive \ Finset.univ.erase q = {q} := by ext; simp [halive]
  simpa [hq] using twoPC_canReach_trans (canReach_drop_all_msgs s)
    (canReach_crash_set (Finset.univ.erase q) { s with msgs := 0 } (by simp [halive]))

/-- Fail-stop register-state step toward [Skeen1981], §1 (p. 134) and [SkeenStonebraker1983],
§IV-C, Lemma 1 (p. 223), not the cited crash-recovery result (#7289): for `2 ≤ Fintype.card P` and
any coordinator `coord : P`, there exist a surviving cohort `q ≠ coord`, vote profile `votesAbort`
(`votesAbort coord = .no`, `votesAbort q = .yes`), and `twoPCLts`-reachable configurations `sAbort`
and `sCommit` such that:
1. in both configurations `q` is the sole operational survivor (`alive = {q}`), is `.uncertain`,
   and has an empty network (`msgs = 0`),
2. `sAbort` and `sCommit` induce the exact same `TwoPCSurvivorView`,
3. `coord` has already decided `.abort` in `sAbort` whereas `coord` has already decided `.commit`
   in `sCommit`. -/
theorem twoPC_uncertain_bivalent_failStop (hcard : 2 ≤ Fintype.card P) (coord : P) :
    ∃ (q : P) (votesAbort : P → Vote) (sAbort sCommit : TwoPCState P),
      q ≠ coord ∧
      votesAbort coord = .no ∧
      votesAbort q = .yes ∧
      TwoPCReachable coord votesAbort sAbort ∧
      TwoPCReachable coord (fun _ => .yes) sCommit ∧
      sAbort.alive = {q} ∧
      sAbort.localState q = .uncertain ∧
      sAbort.msgs = 0 ∧
      sAbort.decision coord = some .abort ∧
      sCommit.decision coord = some .commit ∧
      sAbort.survivorView coord votesAbort =
        sCommit.survivorView coord (fun _ => .yes) := by
  obtain ⟨q, hqC⟩ : (Finset.univ.erase coord).Nonempty :=
    (Finset.erase_nonempty (Finset.mem_univ coord)).mpr
      (Finset.univ_nontrivial_iff.mpr (Fintype.one_lt_card_iff_nontrivial.mp (by omega)))
  have hqc : q ≠ coord := Finset.ne_of_mem_erase hqC
  let votesAbort : P → Vote := fun p => if p = coord then .no else .yes
  -- 1. Construct `sAbort`: `sendRequests`, `recvRequest q`, `coordAbort`, drop all msgs, crash
  --    `univ.erase q`.
  have hsa_step₃ := twoPCStep?_coordAbort (coord := coord) (votes := votesAbort)
    (s := twoPCAfterRecvRequest coord votesAbort q) rfl (by simp [hqc.symm])
    (Or.inl (by simp [votesAbort]))
  have hreach_abort : TwoPCReachable coord votesAbort _ :=
    twoPC_canReach_step (twoPCStep?_sendRequests_start coord votesAbort)
      (twoPC_canReach_step (twoPCStep?_recvRequest_after hqc)
        (twoPC_canReach_step hsa_step₃ (canReach_isolate_survivor rfl q)))
  -- 2. Construct `sCommit` under all-`.yes`: reuse `faultFree_to_coordCommit`, then drop all msgs
  --    and crash `univ.erase q`.
  obtain ⟨tr_c, _, hmtr_c⟩ := faultFree_to_coordCommit (votes := fun _ => .yes) coord (fun _ => rfl)
  have hreach_commit : TwoPCReachable coord (fun _ => .yes) _ :=
    twoPC_canReach_trans ⟨tr_c, hmtr_c⟩ (canReach_isolate_survivor rfl q)
  refine ⟨q, votesAbort, _, _, hqc, by simp [votesAbort], by simp [votesAbort, hqc],
    hreach_abort, hreach_commit, rfl, by simp [hqc, votesAbort], rfl,
    by simp [TwoPCState.decision], by simp [TwoPCState.decision], ?_⟩
  dsimp only [TwoPCState.survivorView]
  congr 1 <;> funext r <;> by_cases hrq : r = q <;> simp [hrq, votesAbort, hqc]

/-- Fail-stop register-state step toward [Gray1978], §5.8.3.3.2 (p. 469), [Skeen1981], §1
(p. 134), and [SkeenStonebraker1983], §IV-C, Lemma 1 (p. 223), not the cited crash-recovery result
(#7289): for `2 ≤ Fintype.card P`, no termination rule `term` depending only on the surviving
processes' `TwoPCSurvivorView` can assign decisions to undecided survivors in a way that preserves
`UniformAgreement` across all reachable configurations of `twoPCLts`. -/
theorem twoPC_no_safe_survivor_termination_failStop (hcard : 2 ≤ Fintype.card P) (coord : P)
    (term : TwoPCSurvivorView P → Decision) :
    ∃ (votes : P → Vote) (s : TwoPCState P),
      TwoPCReachable coord votes s ∧ s.alive.Nonempty ∧
      ¬ UniformAgreement (fun p =>
        match s.decision p with
        | some d => some d
        | none => if p ∈ s.alive then some (term (s.survivorView coord votes)) else none) := by
  obtain ⟨q, votesAbort, sAbort, sCommit, _, _, _, hrA, hrC, haliveA, hlocA, _, hdecA, hdecC,
    hview⟩ := twoPC_uncertain_bivalent_failStop hcard coord
  have haliveC : sCommit.alive = {q} := by
    simpa [TwoPCState.survivorView, haliveA] using (congrArg TwoPCSurvivorView.alive hview).symm
  cases hd : term (sAbort.survivorView coord votesAbort) with
  | commit =>
    refine ⟨votesAbort, sAbort, hrA, ⟨q, by simp [haliveA]⟩, fun hagr => ?_⟩
    cases hagr q coord .commit .abort (by simp [TwoPCState.decision, hlocA, haliveA, hd])
      (by simp [hdecA])
  | abort =>
    have hlocC : sCommit.localState q = .uncertain := by
      simpa [TwoPCState.survivorView, haliveA, haliveC, hlocA] using
        (congrFun (congrArg TwoPCSurvivorView.survivorState hview) q).symm
    refine ⟨fun _ => .yes, sCommit, hrC, ⟨q, by simp [haliveC]⟩, fun hagr => ?_⟩
    cases hagr q coord .abort .commit
      (by simp [TwoPCState.decision, hlocC, haliveC, ← hview, hd]) (by simp [hdecC])

end Safety

end Cslib.Distributed.AtomicCommit
