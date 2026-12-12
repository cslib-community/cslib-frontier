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
# Atomic Commitment Specification and Fail-Stop Two-Phase Commit Definitions

This module defines the distributed **Atomic Commitment** specification (`Vote`, `Decision`,
`UniformAgreement` (`AC1`), `AbortValidity` (`AC2`), `AllDecided`, `OperationalDecided` with
kernel-reducible `Decidable` instances) and the operational fail-stop register-state
**Two-Phase Commit (`2PC`)** model (`TwoPCLocalState`, `TwoPCMsg`, `TwoPCState`, `TwoPCAction`,
`twoPCStep?`, `twoPCLts`, `TwoPCReachable`, and `TwoPCSurvivorView`) as an intermediate step toward
[Gray1978], §5.8.3.3.2 (pp. 466–469), [Skeen1981], §§1–3 (pp. 134–137), and
[SkeenStonebraker1983], §§II–IV (pp. 220–223), not the cited crash-recovery log-replay endpoint
(#7289).

## Main definitions

* `Cslib.Distributed.AtomicCommit.Vote`, `Cslib.Distributed.AtomicCommit.Decision`: initial vote
  and irreversible decision types.
* `Cslib.Distributed.AtomicCommit.UniformAgreement`,
  `Cslib.Distributed.AtomicCommit.AbortValidity`,
  `Cslib.Distributed.AtomicCommit.AllDecided`,
  `Cslib.Distributed.AtomicCommit.OperationalDecided`: atomic commitment safety and termination
  predicates with exposed `Decidable` instances.
* `Cslib.Distributed.AtomicCommit.TwoPCLocalState`, `Cslib.Distributed.AtomicCommit.TwoPCMsg`,
  `Cslib.Distributed.AtomicCommit.TwoPCState`, `Cslib.Distributed.AtomicCommit.TwoPCAction`,
  `Cslib.Distributed.AtomicCommit.twoPCStep?`, `Cslib.Distributed.AtomicCommit.twoPCLts`,
  `Cslib.Distributed.AtomicCommit.TwoPCReachable`: operational `Cslib.LTS` semantics of the
  fail-stop `2PC` step.
* `Cslib.Distributed.AtomicCommit.TwoPCSurvivorView`,
  `Cslib.Distributed.AtomicCommit.TwoPCState.survivorView`: survivor-visible projection of a `2PC`
  configuration.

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
  cases d with
  | commit => exact (hval hno q hq).elim
  | abort => rfl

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

end Cslib.Distributed.AtomicCommit
