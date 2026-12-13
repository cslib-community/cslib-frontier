/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Paxos.Defs
import CslibFrontier.Computability.Distributed.Paxos.CoreInvariant

/-!
# Crash-Stop Single-Decree Synod Safety Theorems

Proves the crash-stop Single-Decree Synod safety results over the operational model of
`CslibFrontier.Computability.Distributed.Paxos.Defs`, keeping the non-dropping shadow simulation
and inductive invariant (`CoreInvariant`) internal:

* `phase2a_unique_of_ballot_crashStop`: at most one value is ever proposed in `Phase2a` per ballot.
* `chosenAt_implies_higher_phase2a_eq_crashStop`: Lamport's inductive ballot-choice invariant.
* `paxos_agreement_crashStop`: global learner agreement across all reachable states.
* `Reachable.learned_eq_some_iff`: operational `learned` register characterization.
* `paxos_validity_crashStop`: every learned value equals some proposer's initial input.

## Main results

* `Cslib.Distributed.Paxos.mem_traceMsgs_of_mem_msgs`: live packets belong to `traceMsgs`.
* `Cslib.Distributed.Paxos.phase2a_unique_of_ballot_crashStop`: crash-stop step showing at most one
  value is ever proposed in `Phase2a` for any ballot `b`.
* `Cslib.Distributed.Paxos.chosenAt_implies_higher_phase2a_eq_crashStop`: crash-stop step for
  Lamport's inductive ballot-choice invariant.
* `Cslib.Distributed.Paxos.paxos_agreement_crashStop`: crash-stop global learner agreement step
  across any two learners and any two ballots in any reachable state.
* `Cslib.Distributed.Paxos.Reachable.learned_eq_some_iff`: crash-stop learner-register
  characterization.
* `Cslib.Distributed.Paxos.paxos_validity_crashStop`: crash-stop nontriviality/validity step.

## References

* [L. Lamport, *The Part-Time Parliament*][Lamport1998]
* [L. Lamport, *Paxos Made Simple*][Lamport2001]
* [H. Howard, D. Malkhi, and A. Spiegelman, *Flexible Paxos*][HowardMalkhiSpiegelman2017]
-/

public section

namespace Cslib.Distributed.Paxos

open Cslib

section Safety

variable {Proposer Acceptor Learner V : Type*}
  [LinearOrder Proposer] [DecidableEq Acceptor] [DecidableEq Learner] [DecidableEq V]
  (qs : QuorumSystem Acceptor)

/-- Every packet currently in `s.msgs` along a valid trace `xl` belongs to `traceMsgs qs s₀ xl`. -/
theorem mem_traceMsgs_of_mem_msgs {s₀ s : SynodState Proposer Acceptor Learner V}
    {xl : List (SynodAction Proposer Acceptor Learner V)}
    (hmtr : (synodLts qs).MTr s₀ xl s) {m : Msg Proposer Acceptor V} (hm : m ∈ s.msgs) :
    m ∈ traceMsgs qs s₀ xl :=
  mTr_sim_noDrop_msgs qs hmtr hm

/-- Crash-stop helper step towards single-proposal per ballot in [Lamport1998] §2.1 (`B1`),
§2.2–§2.3 and [Lamport2001] §2.2, §2.5 (not the crash-recovery cited protocol): along any execution
trace of `synodLts`, at most one value is ever proposed in `Phase2a` for any given ballot `b`. -/
theorem phase2a_unique_of_ballot_crashStop {inputs : Proposer → V}
    {xl : List (SynodAction Proposer Acceptor Learner V)}
    {s : SynodState Proposer Acceptor Learner V}
    (hmtr : (synodLts qs).MTr (initState inputs) xl s)
    {b : Ballot Proposer} {v₁ v₂ : V}
    (h₁ : Msg.phase2a b v₁ ∈ traceMsgs qs (initState inputs) xl)
    (h₂ : Msg.phase2a b v₂ ∈ traceMsgs qs (initState inputs) xl) :
    v₁ = v₂ :=
  (synodCoreInv_of_mTr qs hmtr).phase2a_unique b v₁ v₂ h₁ h₂

private def isPhase2aBelow (b' : Ballot Proposer) : Msg Proposer Acceptor V → Bool
  | .phase2a b'' _ => decide (b'' < b')
  | _ => false

private def phase2aBelow (msgs : Finset (Msg Proposer Acceptor V))
    (b' : Ballot Proposer) : Finset (Msg Proposer Acceptor V) :=
  msgs.filter fun m => isPhase2aBelow b' m = true

omit [DecidableEq Acceptor] [DecidableEq V] in
private lemma phase2aBelow_card_lt {msgs : Finset (Msg Proposer Acceptor V)}
    {b₁ b₂ : Ballot Proposer} {v₁ : V} (hm₁ : Msg.phase2a b₁ v₁ ∈ msgs) (hlt : b₁ < b₂) :
    (phase2aBelow msgs b₁).card < (phase2aBelow msgs b₂).card := by
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun m hm => ?_).2
    ⟨Msg.phase2a b₁ v₁, Finset.mem_filter.2 ⟨hm₁, decide_eq_true hlt⟩,
      fun h => lt_irrefl b₁ (of_decide_eq_true (Finset.mem_filter.1 h).2)⟩)
  rw [phase2aBelow, Finset.mem_filter] at hm ⊢
  cases m <;>
    first | cases hm.2 | exact ⟨hm.1, decide_eq_true ((of_decide_eq_true hm.2).trans hlt)⟩

/-- Crash-stop intermediate step towards the inductive ballot-choice invariant of [Lamport1998]
§2.1 (Lemma) and [Lamport2001] §2.2 (`P2^b`–`P2^c`), and **not** the crash-recovery cited result:
along any crash-stop `synodLts` execution, if an accept quorum `Q ∈ qs.acceptQuorums` has voted
`(b, v)` in Phase 2b, then every `Phase2a(b', v')` emitted in the trace with `b ≤ b'`
satisfies `v' = v`. -/
theorem chosenAt_implies_higher_phase2a_eq_crashStop {inputs : Proposer → V}
    {xl : List (SynodAction Proposer Acceptor Learner V)}
    {s : SynodState Proposer Acceptor Learner V}
    (hmtr : (synodLts qs).MTr (initState inputs) xl s)
    {b b' : Ballot Proposer} {v v' : V}
    (hchosen : ChosenAt qs (traceMsgs qs (initState inputs) xl) b v)
    (h2a : Msg.phase2a b' v' ∈ traceMsgs qs (initState inputs) xl)
    (hle : b ≤ b') :
    v' = v := by
  have hinv := synodCoreInv_of_mTr qs hmtr
  set msgs := traceMsgs qs (initState inputs) xl
  suffices hstrong : ∀ (n : ℕ) (b' : Ballot Proposer) (v' : V),
      (phase2aBelow msgs b').card = n →
      Msg.phase2a b' v' ∈ msgs → b ≤ b' → v' = v from
    hstrong (phase2aBelow msgs b').card b' v' rfl h2a hle
  obtain ⟨Q₀, hQ₀, hall₀⟩ := hchosen
  refine fun n => Nat.strong_induction_on n fun n ih b' v' hcard h2a' hle' => ?_
  rcases eq_or_lt_of_le hle' with rfl | hlt
  · obtain ⟨a₀, ha₀⟩ := qs.acceptQuorum_nonempty hQ₀
    exact hinv.phase2a_unique b v' v h2a' (hinv.phase2b_inv a₀ b v (hall₀ a₀ ha₀)).2
  · obtain ⟨Q, hQ, hcases⟩ := hinv.phase2a_witness b' v' h2a'
    obtain ⟨a_star, haQ, ha₀⟩ := (qs.inter_nonempty Q hQ Q₀ hQ₀).imp fun _ => Finset.mem_inter.mp
    rcases hcases with hnone | ⟨vt, rfl, hvt_lt, hvt_2a, hall_p⟩
    · obtain ⟨_, ⟨⟩, _⟩ :=
        hinv.promise_vote a_star b v b' none (hall₀ a_star ha₀) (hnone a_star haQ) hlt
    · obtain ⟨mv, h1b_star, hmv_le⟩ := hall_p a_star haQ
      obtain ⟨vt', hmv_eq, hb_le_vt'⟩ :=
        hinv.promise_vote a_star b v b' mv (hall₀ a_star ha₀) h1b_star hlt
      exact ih _ (hcard ▸ phase2aBelow_card_lt hvt_2a hvt_lt) vt.ballot vt.value rfl hvt_2a
        (hb_le_vt'.trans (hmv_le vt' hmv_eq))

private lemma chosenAt_and_phase2a_of_learnedAt {inputs : Proposer → V}
    {xl : List (SynodAction Proposer Acceptor Learner V)}
    {s : SynodState Proposer Acceptor Learner V}
    (hmtr : (synodLts qs).MTr (initState inputs) xl s)
    {l : Learner} {b : Ballot Proposer} {v : V}
    (hl : s.LearnedAt qs l b v) :
    ChosenAt qs (traceMsgs qs (initState inputs) xl) b v ∧
      Msg.phase2a b v ∈ traceMsgs qs (initState inputs) xl := by
  have hinv := synodCoreInv_of_mTr qs hmtr
  have hl_eq := mTr_sim_noDrop_learners qs hmtr
  obtain ⟨Q, hQ, hall⟩ := hl
  have h2b : ∀ a ∈ Q, Msg.phase2b a b v ∈ traceMsgs qs (initState inputs) xl :=
    fun a ha => hinv.learner_recv l ⟨a, b, v⟩ (hl_eq ▸ hall a ha)
  obtain ⟨a₀, ha₀⟩ := qs.acceptQuorum_nonempty hQ
  exact ⟨⟨Q, hQ, h2b⟩, (hinv.phase2b_inv a₀ b v (h2b a₀ ha₀)).2⟩

/-- Crash-stop intermediate step towards Single-Decree Synod agreement in [Lamport1998] §2.1
(Theorem 1, Appendix A2) and [Lamport2001] §2.2 (`P2`), §2.3, and **not** the crash-recovery cited
result: in any reachable crash-stop Synod state, any two values `v₁, v₂` learned by any two
learners `l₁, l₂` at any two ballots `b₁, b₂` satisfy `v₁ = v₂`. -/
theorem paxos_agreement_crashStop {inputs : Proposer → V}
    {s : SynodState Proposer Acceptor Learner V}
    (hr : Reachable qs inputs s)
    {l₁ l₂ : Learner} {b₁ b₂ : Ballot Proposer} {v₁ v₂ : V}
    (h₁ : s.LearnedAt qs l₁ b₁ v₁)
    (h₂ : s.LearnedAt qs l₂ b₂ v₂) :
    v₁ = v₂ := by
  obtain ⟨xl, hmtr⟩ := hr
  obtain ⟨hc₁, h2a₁⟩ := chosenAt_and_phase2a_of_learnedAt qs hmtr h₁
  obtain ⟨hc₂, h2a₂⟩ := chosenAt_and_phase2a_of_learnedAt qs hmtr h₂
  rcases le_total b₁ b₂ with hle | hle
  · exact (chosenAt_implies_higher_phase2a_eq_crashStop qs hmtr hc₁ h2a₂ hle).symm
  · exact chosenAt_implies_higher_phase2a_eq_crashStop qs hmtr hc₂ h2a₁ hle

private def LearnerRegInv (s : SynodState Proposer Acceptor Learner V) : Prop :=
  ∀ l : Learner,
    (∀ v, (s.learners l).learned = some v → ∃ b, s.LearnedAt qs l b v) ∧
      ((s.learners l).learned = none → ∀ b w, ¬ s.LearnedAt qs l b w)

omit [LinearOrder Proposer] [DecidableEq Learner] [DecidableEq V] in
private lemma learnerRegInv_init (inputs : Proposer → V) :
    LearnerRegInv qs (initState (Learner := Learner) inputs) := fun _ =>
  ⟨nofun, fun _ _ _ ⟨_, hQ, hall⟩ =>
    let ⟨a, ha⟩ := qs.acceptQuorum_nonempty hQ
    Finset.notMem_empty _ (hall a ha)⟩

private lemma learnerRegInv_tr :
    (synodLts qs (Proposer := Proposer) (Learner := Learner) (V := V)).TrInv
      (LearnerRegInv qs) := by
  rintro s act _ ⟨_, rfl⟩ hinv l
  cases act with
  | crashLearner l₀ =>
    by_cases hll : l = l₀ <;>
      simpa only [SynodState.LearnedAt, synodStep, synodStepCore, hll, ↓reduceIte] using hinv l
  | recvPhase2b l₀ a b v =>
    dsimp only [synodStep, synodStepCore, LearnerState.recvPhase2bStep]
    by_cases hll : l = l₀
    · subst hll
      obtain ⟨hsome, hnone⟩ := hinv l
      simp only [SynodState.LearnedAt, ↓reduceIte]
      cases hcur : (s.learners l).learned with
      | some v₀ =>
        obtain ⟨b₀, Q₀, hQ₀, hall₀⟩ := hsome v₀ hcur
        exact ⟨fun _ hw => Option.some.inj hw ▸
          ⟨b₀, Q₀, hQ₀, fun _ h => Finset.mem_insert_of_mem (hall₀ _ h)⟩, nofun⟩
      | none =>
        split_ifs with hq <;> simp only [Option.isNone_none, Bool.true_and, decide_eq_true_eq] at hq
        · exact ⟨fun _ hw => Option.some.inj hw ▸ ⟨b, hq⟩, nofun⟩
        · refine ⟨nofun, fun _ b' w' ⟨Q, hQ, hall⟩ => hnone hcur b' w' ⟨Q, hQ, fun a' ha' => ?_⟩⟩
          rcases Finset.mem_insert.mp (hall a' ha') with h | hold
          · cases h
            exact absurd ⟨Q, hQ, hall⟩ hq
          · exact hold
    · simpa only [SynodState.LearnedAt, hll, ↓reduceIte] using hinv l
  | _ => exact hinv l

/-- Crash-stop Synod learner-register characterization: in any reachable crash-stop Synod state,
learner `l`'s operational `learned` register holds `some v` if and only if `l` has learned `v` at
some ballot `b`. -/
theorem Reachable.learned_eq_some_iff {qs : QuorumSystem Acceptor} {inputs : Proposer → V}
    {s : SynodState Proposer Acceptor Learner V} (hr : Reachable qs inputs s)
    {l : Learner} {v : V} :
    (s.learners l).learned = some v ↔ ∃ b, s.LearnedAt qs l b v := by
  obtain ⟨xl, hmtr⟩ := hr
  have hreg :=
    (LTS.mtrInv_of_trInv (learnerRegInv_tr qs) _ _ _ hmtr (learnerRegInv_init qs inputs)) l
  refine ⟨hreg.1 v, fun ⟨b, hlearn⟩ => ?_⟩
  cases hcur : (s.learners l).learned with
  | none => exact absurd hlearn (hreg.2 hcur b v)
  | some v₀ =>
    obtain ⟨b₀, hlearn₀⟩ := hreg.1 v₀ hcur
    exact congrArg some (paxos_agreement_crashStop qs ⟨xl, hmtr⟩ hlearn₀ hlearn)

/-- Crash-stop intermediate step towards Single-Decree Synod nontriviality/validity in
[Lamport1998] §1.2 and [Lamport2001] §2.1, and **not** the crash-recovery cited result: in any
reachable crash-stop Synod state, any value `v` learned by any learner `l` equals some proposer's
initial input. -/
theorem paxos_validity_crashStop {inputs : Proposer → V}
    {s : SynodState Proposer Acceptor Learner V}
    (hr : Reachable qs inputs s)
    {l : Learner} {v : V}
    (hl : (s.learners l).learned = some v) :
    ∃ p : Proposer, inputs p = v := by
  obtain ⟨b, hlearn⟩ := hr.learned_eq_some_iff.mp hl
  obtain ⟨xl, hmtr⟩ := hr
  exact (synodCoreInv_of_mTr qs hmtr).phase2a_valid b v
    (chosenAt_and_phase2a_of_learnedAt qs hmtr hlearn).2

end Safety

end Cslib.Distributed.Paxos
