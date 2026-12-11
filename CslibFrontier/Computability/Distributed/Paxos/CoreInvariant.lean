/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Paxos.Defs

/-!
# Internal Shadow Simulation and Inductive Invariant for Crash-Stop Synod

Internal non-dropping shadow execution and inductive invariant (`SynodCoreInv`) used only by
`CslibFrontier.Computability.Distributed.Paxos.Safety`; never re-exported through
`CslibFrontier.Computability.Distributed.Paxos.Basic`.

## Main definitions

* `Cslib.Distributed.Paxos.ProposerPromiseInv`: proposer promise-buffer invariant for active ballot.
* `Cslib.Distributed.Paxos.Phase2aQuorumWitness`: Lamport's condition `P2^c` on emitted `Phase2a`.
* `Cslib.Distributed.Paxos.SynodCoreInv`: combined inductive invariant over the non-dropping trace.

## Main results

* `Cslib.Distributed.Paxos.mTr_sim_noDrop_msgs`,
  `Cslib.Distributed.Paxos.mTr_sim_noDrop_learners`: network monotonicity and learner-state
  agreement between `synodLts` and the non-dropping shadow execution.
* `Cslib.Distributed.Paxos.synodCoreInv_of_mTr`: inductive soundness of `SynodCoreInv` along every
  finite `synodLts` execution from `initState`.
-/

public section

namespace Cslib.Distributed.Paxos

open Cslib

section CoreInvariant

variable {Proposer Acceptor Learner V : Type*}
  [LinearOrder Proposer] [DecidableEq Acceptor] [DecidableEq Learner] [DecidableEq V]
  (qs : QuorumSystem Acceptor)

/-! ### Shadow non-dropping simulation -/

private def synodLtsNoDrop :
    LTS (SynodState Proposer Acceptor Learner V) (SynodAction Proposer Acceptor Learner V) where
  Tr s act s' := synodEnabled s act ∧ s' = synodStepCore false qs s act

omit [LinearOrder Proposer] [DecidableEq Acceptor] [DecidableEq Learner] [DecidableEq V] in
private lemma enabled_mono_msgs {s₁ s₂ : SynodState Proposer Acceptor Learner V}
    {act : SynodAction Proposer Acceptor Learner V}
    (hen : synodEnabled s₁ act) (hsub : s₁.msgs ⊆ s₂.msgs)
    (hp : s₁.proposers = s₂.proposers) (ha : s₁.acceptors = s₂.acceptors)
    (hl : s₁.learners = s₂.learners) : synodEnabled s₂ act := by
  rcases s₁, s₂ with ⟨⟨m₁, _, _, _⟩, ⟨m₂, _, _, _⟩⟩
  subst hp ha hl
  cases act <;> simp only [synodEnabled] at hen ⊢ <;>
    first | exact hen | exact ⟨hen.1, hsub hen.2⟩ | exact hsub hen

omit [LinearOrder Proposer] [DecidableEq Acceptor] [DecidableEq Learner] [DecidableEq V] in
private lemma option_elim_insert_subset {α : Type*} [DecidableEq α] {m₁ m₂ : Finset α}
    (hsub : m₁ ⊆ m₂) (o : Option α) :
    (o.elim m₁ fun m => insert m m₁) ⊆ (o.elim m₂ fun m => insert m m₂) := by
  cases o with
  | none => exact hsub
  | some m => exact Finset.insert_subset_insert m hsub

private lemma stepCore_sim {s₁ s₂ : SynodState Proposer Acceptor Learner V}
    (act : SynodAction Proposer Acceptor Learner V)
    (hsub : s₁.msgs ⊆ s₂.msgs)
    (hp : s₁.proposers = s₂.proposers) (ha : s₁.acceptors = s₂.acceptors)
    (hl : s₁.learners = s₂.learners) :
    (synodStep qs s₁ act).msgs ⊆ (synodStepCore false qs s₂ act).msgs ∧
      (synodStep qs s₁ act).proposers = (synodStepCore false qs s₂ act).proposers ∧
      (synodStep qs s₁ act).acceptors = (synodStepCore false qs s₂ act).acceptors ∧
      (synodStep qs s₁ act).learners = (synodStepCore false qs s₂ act).learners := by
  rcases s₁, s₂ with ⟨⟨m₁, _, _, _⟩, ⟨m₂, _, _, _⟩⟩
  subst hp ha hl
  cases act <;> dsimp only [synodStep, synodStepCore]
  case drop m => exact ⟨(Finset.erase_subset m _).trans hsub, rfl, rfl, rfl⟩
  all_goals
    refine ⟨?_, rfl, rfl, rfl⟩
    first
    | exact hsub
    | exact Finset.insert_subset_insert _ hsub
    | exact option_elim_insert_subset hsub _

private structure ShadowSim (s s_nd : SynodState Proposer Acceptor Learner V) : Prop where
  msgs_sub : s.msgs ⊆ s_nd.msgs
  proposers_eq : s.proposers = s_nd.proposers
  acceptors_eq : s.acceptors = s_nd.acceptors
  learners_eq : s.learners = s_nd.learners

private lemma mTr_sim_noDrop {s₀ s : SynodState Proposer Acceptor Learner V}
    {xl : List (SynodAction Proposer Acceptor Learner V)}
    (hmtr : (synodLts qs).MTr s₀ xl s) :
    let s_nd := xl.foldl (synodStepCore false qs) s₀
    (synodLtsNoDrop qs).MTr s₀ xl s_nd ∧ ShadowSim s s_nd := by
  have hgen : ∀ (u₀ : SynodState Proposer Acceptor Learner V), ShadowSim s₀ u₀ →
      let s_nd := xl.foldl (synodStepCore false qs) u₀
      (synodLtsNoDrop qs).MTr u₀ xl s_nd ∧ ShadowSim s s_nd := by
    induction hmtr with
    | refl => exact fun u₀ h => ⟨LTS.MTr.refl, h⟩
    | @stepL s₁ act s₂ rest s₃ htr _ ih =>
      intro u₀ hsim
      obtain ⟨hen, rfl⟩ := htr
      obtain ⟨hsub', hp', ha', hl'⟩ :=
        stepCore_sim qs act hsim.msgs_sub hsim.proposers_eq hsim.acceptors_eq hsim.learners_eq
      obtain ⟨hmtr', h⟩ := ih (synodStepCore false qs u₀ act) ⟨hsub', hp', ha', hl'⟩
      exact ⟨LTS.MTr.stepL ⟨enabled_mono_msgs hen hsim.msgs_sub hsim.proposers_eq
        hsim.acceptors_eq hsim.learners_eq, rfl⟩ hmtr', h⟩
  exact hgen s₀ ⟨Finset.Subset.rfl, rfl, rfl, rfl⟩

/-- Live packets along a `synodLts` trace are a subset of the non-dropping `traceMsgs`. -/
lemma mTr_sim_noDrop_msgs {s₀ s : SynodState Proposer Acceptor Learner V}
    {xl : List (SynodAction Proposer Acceptor Learner V)}
    (hmtr : (synodLts qs).MTr s₀ xl s) :
    s.msgs ⊆ traceMsgs qs s₀ xl :=
  (mTr_sim_noDrop qs hmtr).2.msgs_sub

/-- Learner local states along a `synodLts` trace match the non-dropping shadow trace. -/
lemma mTr_sim_noDrop_learners {s₀ s : SynodState Proposer Acceptor Learner V}
    {xl : List (SynodAction Proposer Acceptor Learner V)}
    (hmtr : (synodLts qs).MTr s₀ xl s) :
    s.learners = (xl.foldl (synodStepCore false qs) s₀).learners :=
  (mTr_sim_noDrop qs hmtr).2.learners_eq

/-! ### Global inductive invariant over `synodLtsNoDrop` -/

/-- Proposer promise-buffer predicate for active ballot `b`. -/
def ProposerPromiseInv (msgs : Finset (Msg Proposer Acceptor V))
    (b : Ballot Proposer) (promised : Finset Acceptor)
    (maxVote : Option (Vote Proposer V)) : Prop :=
  match maxVote with
  | none => ∀ a ∈ promised, Msg.phase1b a b none ∈ msgs
  | some vt =>
    vt.ballot < b ∧ Msg.phase2a vt.ballot vt.value ∈ msgs ∧
      ∀ a ∈ promised, ∃ mv, Msg.phase1b a b mv ∈ msgs ∧
        ∀ vt', mv = some vt' → vt'.ballot ≤ vt.ballot

omit [DecidableEq Acceptor] [DecidableEq V] in
private lemma proposerPromiseInv_mono {m₁ m₂ : Finset (Msg Proposer Acceptor V)}
    (hsub : m₁ ⊆ m₂) {b : Ballot Proposer} {promised : Finset Acceptor}
    {maxVote : Option (Vote Proposer V)}
    (hp : ProposerPromiseInv m₁ b promised maxVote) :
    ProposerPromiseInv m₂ b promised maxVote := by
  cases maxVote with
  | none => exact fun a ha => hsub (hp a ha)
  | some vt =>
    obtain ⟨hlt, h2a, hall⟩ := hp
    exact ⟨hlt, hsub h2a, fun a ha =>
      let ⟨mv, hm, hb⟩ := hall a ha
      ⟨mv, hsub hm, hb⟩⟩

/-- Lamport's condition P2c: every emitted `Phase2a(b, v)` is backed by a prepare quorum
`Q ∈ qs.prepareQuorums` of `Phase1b` promises for `b`, either all carrying `none` or bounded by a
prior vote `(vt.ballot, v)` at `vt.ballot < b`. -/
@[expose] def Phase2aQuorumWitness (msgs : Finset (Msg Proposer Acceptor V))
    (b : Ballot Proposer) (v : V) : Prop :=
  ∃ Q ∈ qs.prepareQuorums,
    (∀ a ∈ Q, Msg.phase1b a b none ∈ msgs) ∨
      ∃ vt : Vote Proposer V, vt.value = v ∧ vt.ballot < b ∧
        Msg.phase2a vt.ballot vt.value ∈ msgs ∧
        ∀ a ∈ Q, ∃ mv, Msg.phase1b a b mv ∈ msgs ∧
          ∀ vt', mv = some vt' → vt'.ballot ≤ vt.ballot

omit [DecidableEq V] in
private lemma phase2aQuorumWitness_mono {m₁ m₂ : Finset (Msg Proposer Acceptor V)}
    (hsub : m₁ ⊆ m₂) {b : Ballot Proposer} {v : V}
    (hw : Phase2aQuorumWitness qs m₁ b v) : Phase2aQuorumWitness qs m₂ b v := by
  obtain ⟨Q, hQ, hnone | ⟨vt, hval, hlt, h2a, hall⟩⟩ := hw
  · exact ⟨Q, hQ, Or.inl fun a ha => hsub (hnone a ha)⟩
  · exact ⟨Q, hQ, Or.inr ⟨vt, hval, hlt, hsub h2a, fun a ha =>
      let ⟨mv, hm, hb⟩ := hall a ha
      ⟨mv, hsub hm, hb⟩⟩⟩

omit [DecidableEq V] in
private lemma ProposerPromiseInv.to_phase2aQuorumWitness
    {msgs : Finset (Msg Proposer Acceptor V)} {b : Ballot Proposer}
    {promised Q : Finset Acceptor} {maxVote : Option (Vote Proposer V)} {input : V}
    (hprom : ProposerPromiseInv msgs b promised maxVote)
    (hQ : Q ∈ qs.prepareQuorums) (hQsub : Q ⊆ promised) :
    Phase2aQuorumWitness qs msgs b (maxVote.elim input Vote.value) :=
  match maxVote, hprom with
  | none, hprom => ⟨Q, hQ, Or.inl fun a ha => hprom a (hQsub ha)⟩
  | some vt, ⟨hlt, h2a, hall⟩ =>
    ⟨Q, hQ, Or.inr ⟨vt, rfl, hlt, h2a, fun a ha => hall a (hQsub ha)⟩⟩

/-- Combined single-state inductive invariant over the non-dropping network packet set and
ghost-free node states. -/
structure SynodCoreInv (inputs : Proposer → V)
    (s : SynodState Proposer Acceptor Learner V) : Prop where
  /-- Proposer inputs remain equal to `inputs`. -/
  prop_input : ∀ p, (s.proposers p).input = inputs p
  /-- Any emitted `Phase2a(⟨r, p⟩, v)` lies strictly below `p`'s current round, or at `p`'s current
  round with `proposed = true`. -/
  prop_phase2a_round : ∀ r p v, Msg.phase2a ⟨r, p⟩ v ∈ s.msgs →
    ∃ r_cur, (s.proposers p).round = some r_cur ∧
      (r < r_cur ∨ (r = r_cur ∧ (s.proposers p).proposed = true))
  /-- Single-proposal per ballot: at most one value is ever proposed in `Phase2a` for ballot `b`. -/
  phase2a_unique : ∀ b v₁ v₂,
    Msg.phase2a b v₁ ∈ s.msgs → Msg.phase2a b v₂ ∈ s.msgs → v₁ = v₂
  /-- Validity of `Phase2a`: every proposed value equals some proposer's initial input. -/
  phase2a_valid : ∀ b v, Msg.phase2a b v ∈ s.msgs → ∃ p, inputs p = v
  /-- Active proposer promise invariant. -/
  prop_promises : ∀ p r, (s.proposers p).round = some r →
    ProposerPromiseInv s.msgs ⟨r, p⟩ (s.proposers p).promised (s.proposers p).maxVote
  /-- Lamport's condition P2c on every emitted `Phase2a(b, v)`. -/
  phase2a_witness : ∀ b v, Msg.phase2a b v ∈ s.msgs → Phase2aQuorumWitness qs s.msgs b v
  /-- Local acceptor state consistency: `maxVoted` is bounded by `maxBal` and backed by
  `Phase2a`. -/
  acc_local : ∀ a vt, (s.acceptors a).maxVoted = some vt →
    (∃ mb, (s.acceptors a).maxBal = some mb ∧ vt.ballot ≤ mb) ∧
      Msg.phase2a vt.ballot vt.value ∈ s.msgs
  /-- Emitted `Phase1b(a, b, mv)` implies `a.maxBal ≥ b` and any reported vote `vt` satisfies
  `vt.ballot < b` and is backed by `Phase2a`. -/
  phase1b_inv : ∀ a b mv, Msg.phase1b a b mv ∈ s.msgs →
    (∃ mb, (s.acceptors a).maxBal = some mb ∧ b ≤ mb) ∧
      ∀ vt, mv = some vt → vt.ballot < b ∧ Msg.phase2a vt.ballot vt.value ∈ s.msgs
  /-- Emitted `Phase2b(a, b, v)` implies `a.maxVoted` has ballot `≥ b` and `Phase2a(b, v)` was
  emitted. -/
  phase2b_inv : ∀ a b v, Msg.phase2b a b v ∈ s.msgs →
    (∃ vt, (s.acceptors a).maxVoted = some vt ∧ b ≤ vt.ballot) ∧ Msg.phase2a b v ∈ s.msgs
  /-- Lamport's promise–vote invariant: if acceptor `a` voted `(b₀, v₀)` and promised `b > b₀`, then
  `a`'s `Phase1b` for `b` reported a vote at ballot `≥ b₀`. -/
  promise_vote : ∀ a b₀ v₀ b mv,
    Msg.phase2b a b₀ v₀ ∈ s.msgs → Msg.phase1b a b mv ∈ s.msgs → b₀ < b →
    ∃ vt, mv = some vt ∧ b₀ ≤ vt.ballot
  /-- Learner received buffer contains only authentic `Phase2b` packets. -/
  learner_recv : ∀ l av, av ∈ (s.learners l).received →
    Msg.phase2b av.acceptor av.ballot av.value ∈ s.msgs

omit [DecidableEq Learner] [DecidableEq V] in
private lemma synodCoreInv_init (inputs : Proposer → V) :
    SynodCoreInv qs inputs (initState (Learner := Learner) inputs) where
  prop_input _ := rfl
  prop_phase2a_round _ _ _ hm := absurd hm (Finset.notMem_empty _)
  phase2a_unique _ _ _ hm := absurd hm (Finset.notMem_empty _)
  phase2a_valid _ _ hm := absurd hm (Finset.notMem_empty _)
  prop_promises _ _ hr := by simp only [initState] at hr; cases hr
  phase2a_witness _ _ hm := absurd hm (Finset.notMem_empty _)
  acc_local _ _ hv := by simp only [initState] at hv; cases hv
  phase1b_inv _ _ _ hm := absurd hm (Finset.notMem_empty _)
  phase2b_inv _ _ _ hm := absurd hm (Finset.notMem_empty _)
  promise_vote _ _ _ _ _ hm := absurd hm (Finset.notMem_empty _)
  learner_recv _ _ hm := absurd hm (Finset.notMem_empty _)

omit [DecidableEq Learner] [DecidableEq V] in
private lemma mergeVote_promises_inv {inputs : Proposer → V}
    {s : SynodState Proposer Acceptor Learner V} (hinv : SynodCoreInv qs inputs s)
    {p : Proposer} {r : ℕ} (hround : (s.proposers p).round = some r)
    {a : Acceptor} {mv : Option (Vote Proposer V)}
    (h1b : Msg.phase1b a ⟨r, p⟩ mv ∈ s.msgs) :
    ProposerPromiseInv s.msgs ⟨r, p⟩
      (insert a (s.proposers p).promised) (mergeVote (s.proposers p).maxVote mv) := by
  have h1b_prop := (hinv.phase1b_inv a ⟨r, p⟩ mv h1b).2
  match (s.proposers p).maxVote, hinv.prop_promises p r hround with
  | none, hcur =>
    cases mv with
    | none => exact (Finset.forall_mem_insert _ _ _).2 ⟨h1b, hcur⟩
    | some vt₂ =>
      obtain ⟨hvt₂_lt, hvt₂_2a⟩ := h1b_prop vt₂ rfl
      exact ⟨hvt₂_lt, hvt₂_2a, (Finset.forall_mem_insert _ _ _).2
        ⟨⟨_, h1b, fun _ h => Option.some.inj h ▸ le_rfl⟩, fun a' ha' => ⟨none, hcur a' ha', nofun⟩⟩⟩
  | some vt₁, ⟨hvt₁_lt, hvt₁_2a, hall_cur⟩ =>
    cases mv with
    | none =>
      exact ⟨hvt₁_lt, hvt₁_2a, (Finset.forall_mem_insert _ _ _).2 ⟨⟨_, h1b, nofun⟩, hall_cur⟩⟩
    | some vt₂ =>
      obtain ⟨hvt₂_lt, hvt₂_2a⟩ := h1b_prop vt₂ rfl
      dsimp only [ProposerPromiseInv, mergeVote]
      split_ifs with hlt
      · refine ⟨hvt₂_lt, hvt₂_2a, (Finset.forall_mem_insert _ _ _).2
          ⟨⟨_, h1b, fun _ h => Option.some.inj h ▸ le_rfl⟩, fun a' ha' => ?_⟩⟩
        exact (hall_cur a' ha').imp fun _ ⟨hm', hle'⟩ => ⟨hm', fun v h => (hle' v h).trans hlt.le⟩
      · exact ⟨hvt₁_lt, hvt₁_2a, (Finset.forall_mem_insert _ _ _).2
          ⟨⟨_, h1b, fun _ h => Option.some.inj h ▸ not_lt.mp hlt⟩, hall_cur⟩⟩

omit [DecidableEq Learner] [DecidableEq V] in
private lemma SynodCoreInv.of_proposer_update {inputs : Proposer → V}
    {s : SynodState Proposer Acceptor Learner V} (hinv : SynodCoreInv qs inputs s)
    {p : Proposer} {pst' : ProposerState Proposer Acceptor V}
    {msgs' : Finset (Msg Proposer Acceptor V)}
    (hsub : s.msgs ⊆ msgs')
    (hno1b : ∀ a b mv, Msg.phase1b a b mv ∈ msgs' → Msg.phase1b a b mv ∈ s.msgs)
    (hno2b : ∀ a b v, Msg.phase2b a b v ∈ msgs' → Msg.phase2b a b v ∈ s.msgs)
    (hinp : pst'.input = (s.proposers p).input)
    (h2a_round : ∀ r' q v, Msg.phase2a ⟨r', q⟩ v ∈ msgs' →
      if q = p then
        ∃ r_cur, pst'.round = some r_cur ∧ (r' < r_cur ∨ (r' = r_cur ∧ pst'.proposed = true))
      else
        ∃ r_cur, (s.proposers q).round = some r_cur ∧
          (r' < r_cur ∨ (r' = r_cur ∧ (s.proposers q).proposed = true)))
    (h2a_unique : ∀ b v₁ v₂, Msg.phase2a b v₁ ∈ msgs' → Msg.phase2a b v₂ ∈ msgs' → v₁ = v₂)
    (h2a_valid : ∀ b v, Msg.phase2a b v ∈ msgs' → ∃ p₀, inputs p₀ = v)
    (hprom : ∀ r', pst'.round = some r' →
      ProposerPromiseInv msgs' ⟨r', p⟩ pst'.promised pst'.maxVote)
    (h2a_wit : ∀ b v, Msg.phase2a b v ∈ msgs' → Phase2aQuorumWitness qs msgs' b v) :
    SynodCoreInv qs inputs
      { s with
        msgs := msgs'
        proposers := fun q => if q = p then pst' else s.proposers q } where
  prop_input q := by by_cases hqp : q = p <;> simp [hqp, hinp, hinv.prop_input]
  prop_phase2a_round r' q v hm := by
    dsimp only []
    split_ifs <;> simpa [*] using h2a_round r' q v hm
  phase2a_unique := h2a_unique
  phase2a_valid := h2a_valid
  prop_promises q r' hq := by
    dsimp only [] at hq ⊢
    split_ifs at hq ⊢ with hqp
    exacts [hqp ▸ hprom r' hq, proposerPromiseInv_mono hsub (hinv.prop_promises q r' hq)]
  phase2a_witness := h2a_wit
  acc_local a vt hvt := (hinv.acc_local a vt hvt).imp_right fun h => hsub h
  phase1b_inv a b mv hm :=
    let ⟨hmb, hvt⟩ := hinv.phase1b_inv a b mv (hno1b a b mv hm)
    ⟨hmb, fun vt hv => (hvt vt hv).imp_right fun h => hsub h⟩
  phase2b_inv a b v hm := (hinv.phase2b_inv a b v (hno2b a b v hm)).imp_right fun h => hsub h
  promise_vote a b₀ v₀ b mv h2b h1b hlt :=
    hinv.promise_vote a b₀ v₀ b mv (hno2b a b₀ v₀ h2b) (hno1b a b mv h1b) hlt
  learner_recv l av hav := hsub (hinv.learner_recv l av hav)

omit [DecidableEq Learner] [DecidableEq V] in
private lemma SynodCoreInv.of_proposer_update_no2a {inputs : Proposer → V}
    {s : SynodState Proposer Acceptor Learner V} (hinv : SynodCoreInv qs inputs s)
    {p : Proposer} {pst' : ProposerState Proposer Acceptor V}
    {msgs' : Finset (Msg Proposer Acceptor V)}
    (hsub : s.msgs ⊆ msgs')
    (hno1b : ∀ a b mv, Msg.phase1b a b mv ∈ msgs' → Msg.phase1b a b mv ∈ s.msgs)
    (hno2b : ∀ a b v, Msg.phase2b a b v ∈ msgs' → Msg.phase2b a b v ∈ s.msgs)
    (hno2a : ∀ b v, Msg.phase2a b v ∈ msgs' → Msg.phase2a b v ∈ s.msgs)
    (hinp : pst'.input = (s.proposers p).input)
    (hround_p : ∀ r' r_cur, (s.proposers p).round = some r_cur →
      (r' < r_cur ∨ (r' = r_cur ∧ (s.proposers p).proposed = true)) →
      ∃ r_new, pst'.round = some r_new ∧ (r' < r_new ∨ (r' = r_new ∧ pst'.proposed = true)))
    (hprom : ∀ r', pst'.round = some r' →
      ProposerPromiseInv msgs' ⟨r', p⟩ pst'.promised pst'.maxVote) :
    SynodCoreInv qs inputs
      { s with
        msgs := msgs'
        proposers := fun q => if q = p then pst' else s.proposers q } :=
  hinv.of_proposer_update qs hsub hno1b hno2b hinp
    (fun r' q v hm => by
      obtain ⟨r_cur, hr_cur, hrel⟩ := hinv.prop_phase2a_round r' q v (hno2a ⟨r', q⟩ v hm)
      split_ifs with hqp
      · subst hqp
        exact hround_p r' r_cur hr_cur hrel
      · exact ⟨r_cur, hr_cur, hrel⟩)
    (fun b v₁ v₂ h₁ h₂ => hinv.phase2a_unique b v₁ v₂ (hno2a b v₁ h₁) (hno2a b v₂ h₂))
    (fun b v hm => hinv.phase2a_valid b v (hno2a b v hm))
    hprom
    (fun b v hm => phase2aQuorumWitness_mono qs hsub (hinv.phase2a_witness b v (hno2a b v hm)))

omit [LinearOrder Proposer] [DecidableEq Learner] [DecidableEq V] in
private lemma acc_field_mono {α β : Type*} [Preorder β]
    (sel : AcceptorState Proposer V → Option α) (k : α → β)
    (acc : Acceptor → AcceptorState Proposer V) (a : Acceptor) (ast' : AcceptorState Proposer V)
    (hmono : ∀ x, sel (acc a) = some x → ∃ x', sel ast' = some x' ∧ k x ≤ k x')
    {a' : Acceptor} {b₀ : β} (h : ∃ x, sel (acc a') = some x ∧ b₀ ≤ k x) :
    ∃ x', sel (if a' = a then ast' else acc a') = some x' ∧ b₀ ≤ k x' := by
  obtain ⟨x, hx, hle⟩ := h
  split_ifs with ha
  · obtain ⟨x', hx', hxx'⟩ := hmono x (ha ▸ hx)
    exact ⟨x', hx', hle.trans hxx'⟩
  · exact ⟨x, hx, hle⟩

omit [DecidableEq Learner] [DecidableEq V] in
private lemma SynodCoreInv.of_acceptor_update {inputs : Proposer → V}
    {s : SynodState Proposer Acceptor Learner V} (hinv : SynodCoreInv qs inputs s)
    {a : Acceptor} {ast' : AcceptorState Proposer V}
    {msgs' : Finset (Msg Proposer Acceptor V)}
    (hsub : s.msgs ⊆ msgs')
    (hno2a : ∀ b v, Msg.phase2a b v ∈ msgs' → Msg.phase2a b v ∈ s.msgs)
    (hmb_mono : ∀ mb, (s.acceptors a).maxBal = some mb → ∃ mb', ast'.maxBal = some mb' ∧ mb ≤ mb')
    (hmv_mono : ∀ vt, (s.acceptors a).maxVoted = some vt →
      ∃ vt', ast'.maxVoted = some vt' ∧ vt.ballot ≤ vt'.ballot)
    (hacc_local : ∀ vt, ast'.maxVoted = some vt →
      (∃ mb, ast'.maxBal = some mb ∧ vt.ballot ≤ mb) ∧ Msg.phase2a vt.ballot vt.value ∈ s.msgs)
    (h1b_new : ∀ a' b' mv, Msg.phase1b a' b' mv ∈ msgs' →
      Msg.phase1b a' b' mv ∈ s.msgs ∨
        (a' = a ∧ (∃ mb, ast'.maxBal = some mb ∧ b' ≤ mb) ∧
          ∀ vt, mv = some vt → vt.ballot < b' ∧ Msg.phase2a vt.ballot vt.value ∈ s.msgs))
    (h2b_new : ∀ a' b' v, Msg.phase2b a' b' v ∈ msgs' →
      Msg.phase2b a' b' v ∈ s.msgs ∨
        (a' = a ∧ (∃ vt, ast'.maxVoted = some vt ∧ b' ≤ vt.ballot) ∧ Msg.phase2a b' v ∈ s.msgs))
    (hpv : ∀ a' b₀ v₀ b' mv,
      Msg.phase2b a' b₀ v₀ ∈ msgs' → Msg.phase1b a' b' mv ∈ msgs' → b₀ < b' →
      ∃ vt, mv = some vt ∧ b₀ ≤ vt.ballot) :
    SynodCoreInv qs inputs
      { s with
        msgs := msgs'
        acceptors := fun q => if q = a then ast' else s.acceptors q } where
  prop_input := hinv.prop_input
  prop_phase2a_round r' q v hm := hinv.prop_phase2a_round r' q v (hno2a ⟨r', q⟩ v hm)
  phase2a_unique b v₁ v₂ h₁ h₂ := hinv.phase2a_unique b v₁ v₂ (hno2a b v₁ h₁) (hno2a b v₂ h₂)
  phase2a_valid b v hm := hinv.phase2a_valid b v (hno2a b v hm)
  prop_promises q r' hq := proposerPromiseInv_mono hsub (hinv.prop_promises q r' hq)
  phase2a_witness b v hm :=
    phase2aQuorumWitness_mono qs hsub (hinv.phase2a_witness b v (hno2a b v hm))
  acc_local a' vt hvt := by
    dsimp only [] at hvt ⊢
    split_ifs at hvt ⊢
    exacts [(hacc_local vt hvt).imp_right fun h => hsub h,
      (hinv.acc_local a' vt hvt).imp_right fun h => hsub h]
  phase1b_inv a' b' mv hm := by
    rcases h1b_new a' b' mv hm with hold | ⟨rfl, hmb, hvt⟩
    · obtain ⟨hmb, hvt⟩ := hinv.phase1b_inv a' b' mv hold
      exact ⟨acc_field_mono AcceptorState.maxBal id s.acceptors a ast' hmb_mono hmb,
        fun vt hv => (hvt vt hv).imp_right fun h => hsub h⟩
    · exact ⟨by simpa only [↓reduceIte] using hmb,
        fun vt hv => (hvt vt hv).imp_right fun h => hsub h⟩
  phase2b_inv a' b' v hm := by
    rcases h2b_new a' b' v hm with hold | ⟨rfl, hvt, h2a⟩
    · obtain ⟨hvt, h2a⟩ := hinv.phase2b_inv a' b' v hold
      exact ⟨acc_field_mono AcceptorState.maxVoted Vote.ballot s.acceptors a ast' hmv_mono hvt,
        hsub h2a⟩
    · exact ⟨by simpa only [↓reduceIte] using hvt, hsub h2a⟩
  promise_vote := hpv
  learner_recv l av hav := hsub (hinv.learner_recv l av hav)

omit [DecidableEq V] in
private lemma SynodCoreInv.of_learner_update {inputs : Proposer → V}
    {s : SynodState Proposer Acceptor Learner V} (hinv : SynodCoreInv qs inputs s)
    {l : Learner} {lst' : LearnerState Proposer Acceptor V}
    (hrecv : ∀ av ∈ lst'.received, Msg.phase2b av.acceptor av.ballot av.value ∈ s.msgs) :
    SynodCoreInv qs inputs
      { s with learners := fun q => if q = l then lst' else s.learners q } :=
  { hinv with
    learner_recv := fun l' av hav => by
      dsimp only [] at hav
      split_ifs at hav
      exacts [hrecv av hav, hinv.learner_recv l' av hav] }

omit [LinearOrder Proposer] [DecidableEq Acceptor] [DecidableEq Learner] [DecidableEq V] in
private lemma ite_eq_self {α β : Type*} [DecidableEq α] (f : α → β) (x : α) :
    (fun q => if q = x then f x else f q) = f := by
  funext q
  by_cases h : q = x <;> simp only [h, ↓reduceIte]

omit [LinearOrder Proposer] [DecidableEq Acceptor] [DecidableEq Learner] [DecidableEq V] in
private lemma ite_proj_eq {α β γ : Type*} [DecidableEq α] (f : α → β) (g : β → γ)
    (a : α) (b : β) (hb : g b = g (f a)) (q : α) :
    g (if q = a then b else f q) = g (f q) := by
  by_cases h : q = a <;> simp only [h, ↓reduceIte, hb]

private structure SameNonCrashed (s' s : SynodState Proposer Acceptor Learner V) : Prop where
  msgs : s'.msgs = s.msgs
  prop_input : ∀ q, (s'.proposers q).input = (s.proposers q).input
  prop_round : ∀ q, (s'.proposers q).round = (s.proposers q).round
  prop_proposed : ∀ q, (s'.proposers q).proposed = (s.proposers q).proposed
  prop_promised : ∀ q, (s'.proposers q).promised = (s.proposers q).promised
  prop_maxVote : ∀ q, (s'.proposers q).maxVote = (s.proposers q).maxVote
  acc_maxBal : ∀ q, (s'.acceptors q).maxBal = (s.acceptors q).maxBal
  acc_maxVoted : ∀ q, (s'.acceptors q).maxVoted = (s.acceptors q).maxVoted
  learn_received : ∀ q, (s'.learners q).received = (s.learners q).received

omit [DecidableEq Learner] [DecidableEq V] in
private lemma SynodCoreInv.of_sameNonCrashed {inputs : Proposer → V}
    {s s' : SynodState Proposer Acceptor Learner V} (hinv : SynodCoreInv qs inputs s)
    (heq : SameNonCrashed s' s) :
    SynodCoreInv qs inputs s' where
  prop_input q := (heq.prop_input q).trans (hinv.prop_input q)
  prop_phase2a_round r q v h := by
    simpa only [heq.prop_round q, heq.prop_proposed q] using
      hinv.prop_phase2a_round r q v (heq.msgs ▸ h)
  phase2a_unique b v₁ v₂ h₁ h₂ := hinv.phase2a_unique b v₁ v₂ (heq.msgs ▸ h₁) (heq.msgs ▸ h₂)
  phase2a_valid b v h := hinv.phase2a_valid b v (heq.msgs ▸ h)
  prop_promises q r h := by
    simpa only [heq.msgs, heq.prop_promised q, heq.prop_maxVote q] using
      hinv.prop_promises q r (heq.prop_round q ▸ h)
  phase2a_witness b v h := heq.msgs ▸ hinv.phase2a_witness b v (heq.msgs ▸ h)
  acc_local a vt h := by
    simpa only [heq.msgs, heq.acc_maxBal a] using hinv.acc_local a vt (heq.acc_maxVoted a ▸ h)
  phase1b_inv a b mv h := by
    simpa only [heq.msgs, heq.acc_maxBal a] using hinv.phase1b_inv a b mv (heq.msgs ▸ h)
  phase2b_inv a b v h := by
    simpa only [heq.msgs, heq.acc_maxVoted a] using hinv.phase2b_inv a b v (heq.msgs ▸ h)
  promise_vote a b₀ v₀ b mv h₁ h₂ hlt :=
    hinv.promise_vote a b₀ v₀ b mv (heq.msgs ▸ h₁) (heq.msgs ▸ h₂) hlt
  learner_recv l av h := heq.msgs ▸ hinv.learner_recv l av (heq.learn_received l ▸ h)

private lemma synodCoreInv_tr (inputs : Proposer → V) :
    (synodLtsNoDrop qs (Learner := Learner)).TrInv (SynodCoreInv qs inputs) := by
  rintro s act _ ⟨hen, rfl⟩ hinv
  cases act with
  | prepare p r =>
    dsimp only [synodStepCore, ProposerState.prepareStep]
    refine hinv.of_proposer_update_no2a qs (Finset.subset_insert _ _)
      (fun _ _ _ hm => Finset.mem_of_mem_insert_of_ne hm nofun)
      (fun _ _ _ hm => Finset.mem_of_mem_insert_of_ne hm nofun)
      (fun _ _ hm => Finset.mem_of_mem_insert_of_ne hm nofun) rfl
      (fun r' r_cur hr_cur hrel => ⟨r, rfl, Or.inl ?_⟩)
      (fun _ _ _ ha => absurd ha (Finset.notMem_empty _))
    have hround_lt := hr_cur ▸ hen.2
    rcases hrel with hlt | ⟨rfl, _⟩ <;> omega
  | recvPhase1a a b =>
    dsimp only [synodStepCore, AcceptorState.recvPhase1aStep]
    split_ifs with habove
    · have hmb_lt : ∀ mb, (s.acceptors a).maxBal = some mb → mb < b := fun mb hmb => by
        simpa only [aboveMaxBal, hmb, decide_eq_true_eq] using habove
      have hvt_lt : ∀ vt, (s.acceptors a).maxVoted = some vt →
          vt.ballot < b ∧ Msg.phase2a vt.ballot vt.value ∈ s.msgs := fun vt hvt =>
        let ⟨⟨mb, hmb, hle_mb⟩, h2a⟩ := hinv.acc_local a vt hvt
        ⟨hle_mb.trans_lt (hmb_lt mb hmb), h2a⟩
      refine hinv.of_acceptor_update qs (Finset.subset_insert _ _)
        (fun _ _ hm => Finset.mem_of_mem_insert_of_ne hm nofun)
        (fun mb hmb => ⟨b, rfl, (hmb_lt mb hmb).le⟩)
        (fun vt hvt => ⟨vt, hvt, le_rfl⟩)
        (fun vt hvt => ⟨⟨b, rfl, (hvt_lt vt hvt).1.le⟩, (hvt_lt vt hvt).2⟩)
        (fun a' b' mv hm => (Finset.mem_insert.mp hm).symm.imp_right fun h => by
          cases h; exact ⟨rfl, ⟨_, rfl, le_rfl⟩, hvt_lt⟩)
        (fun _ _ _ hm => Or.inl (Finset.mem_of_mem_insert_of_ne hm nofun))
        (fun a' b₀ v₀ b' mv h2b h1b hlt => ?_)
      have h2b' := Finset.mem_of_mem_insert_of_ne h2b nofun
      rcases Finset.mem_insert.mp h1b with h | h1b'
      · cases h
        exact (hinv.phase2b_inv _ _ _ h2b').1
      · exact hinv.promise_vote _ _ _ _ _ h2b' h1b' hlt
    · simpa only [Option.elim_none, ite_eq_self] using hinv
  | recvPhase1b p a b mv =>
    dsimp only [synodStepCore, ProposerState.recvPhase1bStep]
    cases hround : (s.proposers p).round with
    | none => simpa only [Option.elim_none, ite_eq_self] using hinv
    | some r =>
      dsimp only []
      split_ifs with hguard hprop_q
      · obtain ⟨rfl, _⟩ := hguard
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hprop_q
        obtain ⟨hnot_prop, Q, hQ, hQsub⟩ := hprop_q
        have hprom' := mergeVote_promises_inv qs hinv hround hen.2
        have hno_prior_2a : ∀ v_old, Msg.phase2a ⟨r, p⟩ v_old ∉ s.msgs := fun v_old hm_old => by
          obtain ⟨r_cur, hr_cur, hrel⟩ := hinv.prop_phase2a_round r p v_old hm_old
          obtain rfl := Option.some.inj (hround.symm.trans hr_cur)
          exact hrel.elim (lt_irrefl _) fun h => Bool.false_ne_true (hnot_prop ▸ h.2)
        have hval_valid : ∃ p₀, inputs p₀ =
            (mergeVote (s.proposers p).maxVote mv).elim (s.proposers p).input Vote.value :=
          match mergeVote (s.proposers p).maxVote mv, hprom' with
          | none, _ => ⟨p, (hinv.prop_input p).symm⟩
          | some _, ⟨_, h2a, _⟩ => hinv.phase2a_valid _ _ h2a
        have hwit_s := hprom'.to_phase2aQuorumWitness qs hQ hQsub (input := (s.proposers p).input)
        refine hinv.of_proposer_update qs (Finset.subset_insert _ _)
          (fun _ _ _ hm => Finset.mem_of_mem_insert_of_ne hm nofun)
          (fun _ _ _ hm => Finset.mem_of_mem_insert_of_ne hm nofun) rfl
          (fun r' q v hm => ?_) (fun b' v₁ v₂ h₁ h₂ => ?_)
          (fun b' v hm => (Finset.mem_insert.mp hm).elim
            (fun h => (Msg.phase2a.inj h).2.symm ▸ hval_valid) (hinv.phase2a_valid b' v))
          (fun _ hr' => Option.some.inj hr' ▸
            proposerPromiseInv_mono (Finset.subset_insert _ _) hprom')
          (fun b' v hm => phase2aQuorumWitness_mono qs (Finset.subset_insert _ _)
            ((Finset.mem_insert.mp hm).elim
              (fun h => (Msg.phase2a.inj h).1.symm ▸ (Msg.phase2a.inj h).2.symm ▸ hwit_s)
              (hinv.phase2a_witness b' v)))
        · rcases Finset.mem_insert.mp hm with h | hm'
          · cases h
            simp only [↓reduceIte]
            exact ⟨r, rfl, Or.inr ⟨rfl, trivial⟩⟩
          · obtain ⟨r_cur, hr_cur, hrel⟩ := hinv.prop_phase2a_round r' q v hm'
            split_ifs with hqp
            · subst hqp
              obtain rfl := Option.some.inj (hround.symm.trans hr_cur)
              exact ⟨_, rfl, hrel.imp_right fun h => ⟨h.1, rfl⟩⟩
            · exact ⟨r_cur, hr_cur, hrel⟩
        · rcases Finset.mem_insert.mp h₁ with h | h₁' <;>
            rcases Finset.mem_insert.mp h₂ with h' | h₂'
          · exact (Msg.phase2a.inj h).2.trans (Msg.phase2a.inj h').2.symm
          · exact absurd ((Msg.phase2a.inj h).1 ▸ h₂') (hno_prior_2a _)
          · exact absurd ((Msg.phase2a.inj h').1 ▸ h₁') (hno_prior_2a _)
          · exact hinv.phase2a_unique b' v₁ v₂ h₁' h₂'
      · obtain ⟨rfl, _⟩ := hguard
        exact hinv.of_proposer_update_no2a qs Finset.Subset.rfl
          (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ h => h) rfl
          (fun _ r_cur hr_cur hrel => ⟨r, rfl, Option.some.inj (hround.symm.trans hr_cur) ▸ hrel⟩)
          (fun _ hr' => Option.some.inj hr' ▸ mergeVote_promises_inv qs hinv hround hen.2)
      · simpa only [Option.elim_none, ite_eq_self] using hinv
  | recvPhase2a a b v =>
    dsimp only [synodStepCore, AcceptorState.recvPhase2aStep]
    split_ifs with hallows
    · have hmb_le : ∀ mb, (s.acceptors a).maxBal = some mb → mb ≤ b := fun mb hmb => by
        simpa only [allowsVote, hmb, decide_eq_true_eq] using hallows
      refine hinv.of_acceptor_update qs (Finset.subset_insert _ _)
        (fun _ _ hm => Finset.mem_of_mem_insert_of_ne hm nofun)
        (fun mb hmb => ⟨b, rfl, hmb_le mb hmb⟩)
        (fun vt hvt =>
          let ⟨⟨mb, hmb, hvt_le⟩, _⟩ := hinv.acc_local a vt hvt
          ⟨⟨b, v⟩, rfl, hvt_le.trans (hmb_le mb hmb)⟩)
        (fun _ hvt => Option.some.inj hvt ▸ ⟨⟨b, rfl, le_rfl⟩, hen.2⟩)
        (fun _ _ _ hm => Or.inl (Finset.mem_of_mem_insert_of_ne hm nofun))
        (fun a' b' v' hm => (Finset.mem_insert.mp hm).symm.imp_right fun h => by
          cases h; exact ⟨rfl, ⟨⟨_, _⟩, rfl, le_rfl⟩, hen.2⟩)
        (fun a' b₀ v₀ b' mv h2b h1b hlt => ?_)
      have h1b' := Finset.mem_of_mem_insert_of_ne h1b nofun
      rcases Finset.mem_insert.mp h2b with h | h2b'
      · cases h
        obtain ⟨⟨mb, hmb, hb'_le_mb⟩, _⟩ := hinv.phase1b_inv _ _ mv h1b'
        exact absurd (hlt.trans_le (hb'_le_mb.trans (hmb_le mb hmb))) (lt_irrefl _)
      · exact hinv.promise_vote a' b₀ v₀ b' mv h2b' h1b' hlt
    · simpa only [Option.elim_none, ite_eq_self] using hinv
  | recvPhase2b l a b v =>
    exact hinv.of_learner_update qs
      ((Finset.forall_mem_insert _ _ _).2 ⟨hen.2, hinv.learner_recv l⟩)
  | drop _ | stutter => exact hinv
  | crashProposer p =>
    exact hinv.of_sameNonCrashed qs
      ⟨rfl, ite_proj_eq _ _ p _ rfl, ite_proj_eq _ _ p _ rfl, ite_proj_eq _ _ p _ rfl,
        ite_proj_eq _ _ p _ rfl, ite_proj_eq _ _ p _ rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | crashAcceptor a =>
    exact hinv.of_sameNonCrashed qs
      ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
        ite_proj_eq _ _ a _ rfl, ite_proj_eq _ _ a _ rfl, fun _ => rfl⟩
  | crashLearner l =>
    exact hinv.of_sameNonCrashed qs
      ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
        fun _ => rfl, fun _ => rfl, ite_proj_eq _ _ l _ rfl⟩

/-- Every finite execution from `initState inputs` preserves `SynodCoreInv` on its non-dropping
shadow state. -/
lemma synodCoreInv_of_mTr {inputs : Proposer → V}
    {xl : List (SynodAction Proposer Acceptor Learner V)}
    {s : SynodState Proposer Acceptor Learner V}
    (hmtr : (synodLts qs).MTr (initState inputs) xl s) :
    SynodCoreInv qs inputs (xl.foldl (synodStepCore false qs) (initState inputs)) :=
  LTS.mtrInv_of_trInv (synodCoreInv_tr qs inputs) _ _ _
    (mTr_sim_noDrop qs hmtr).1 (synodCoreInv_init qs inputs)

end CoreInvariant

end Cslib.Distributed.Paxos
