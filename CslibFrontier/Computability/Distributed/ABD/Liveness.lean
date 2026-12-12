/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.ABD.Defs
import CslibFrontier.Computability.Distributed.ABD.InvariantSteps
import CslibFrontier.Tactic.FinsetCard

/-!
# Wait-free fair-crash termination for the ABD protocol

This module proves wait-free termination (`abd_terminates`) for `abdProtocol` against up to `t`
crash faults when `2 * t < Fintype.card P`: in any `Protocol.Fair F` admissible execution with
`F.card ≤ t`, every operation invoked by a non-faulty process (`caller ∉ F`) eventually completes.

`ABD.InvariantSteps` is imported privately so `ABDGood` remains hidden from downstream callers.

## Main results

* `Cslib.Distributed.ABD.abd_terminates`: every operation invoked by a non-faulty process
  completes in every `t`-fault admissible run of `abdProtocol` when `2 * t < Fintype.card P`.

## References

* [H. Attiya, A. Bar-Noy, D. Dolev, *Sharing memory robustly in message-passing
  systems*][AttiyaBarNoyDolev1995]
* [N. A. Lynch, A. A. Shvartsman, *Robust emulation of shared memory using dynamic
  quorum-acknowledged broadcasts*][LynchShvartsman1997]
-/

public section

namespace Cslib.Distributed.ABD

open Cslib Cslib.ωSequence

section Liveness

variable {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder P] [DecidableEq V]

omit [DecidableEq P] [DecidableEq V] in
private lemma abdGood_phase_card_lt {v₀ : V} {t : ℕ}
    {s : State P (ABDState P V) (ABDMsg P V) V} {opTag : ℕ → Option (Tag P)}
    (hg : ABDGood v₀ t s opTag) {c₀ : P} {i reqId : ℕ} {kind : OpKind V} {S : Finset P}
    (hpend : (s.proc c₀).pending = some ⟨i, kind⟩)
    (hph : (∃ bt bv, (s.proc c₀).state.phase = .phase1 reqId kind S bt bv) ∨
      (∃ ct cv, (s.proc c₀).state.phase = .phase2 reqId kind ct cv S)) :
    S.card < Fintype.card P - t := by
  have h := hg.proc_sync c₀
  rw [hpend] at h
  rcases hph with ⟨bt, bv, hph⟩ | ⟨ct, cv, hph⟩ <;> rw [hph] at h <;> exact h.2.2.2.2.2.2.2.1

/-- Whether message `body` is a matching reply that can advance `ph` (`queryResp` for `.phase1`,
`ack` for `.phase2`). -/
private def matchesPhaseReply {P V : Type*} : ClientPhase P V → ABDMsg P V → Prop
  | .phase1 reqId _ _ _ _, .queryResp rId _ _ => rId = reqId
  | .phase2 reqId _ _ _ _, .ack rId => rId = reqId
  | _, _ => False

/-- Unified phase-frame lemma for both Phase 1 and Phase 2: while `c₀` has a pending operation, any
transition that does not deliver a matching reply for `(u.proc c₀).state.phase` to `c₀` leaves
`c₀`'s `.phase` unchanged. -/
private lemma phase_unchanged_of_not_reply {v₀ : V} {t : ℕ}
    {u u' : State P (ABDState P V) (ABDMsg P V) V} {act : Action P (ABDMsg P V) V}
    (htr : (abdProtocol P V v₀ t).lts.Tr u act u')
    {c₀ : P} {pend : PendingOp V} (hp : (u.proc c₀).pending = some pend)
    (hnot : ∀ src body, act = .deliver ⟨src, c₀, body⟩ →
      ¬ matchesPhaseReply (u.proc c₀).state.phase body) :
    (u'.proc c₀).state.phase = (u.proc c₀).state.phase := by
  cases act with
  | stutter => exact congrArg (fun s => (s.proc c₀).state.phase) htr
  | invoke cm _ =>
    obtain ⟨hp_cm, rfl⟩ := htr
    have hne : c₀ ≠ cm := fun h => nomatch (h ▸ hp).symm.trans hp_cm
    simp [Protocol.doInvoke, Function.update_of_ne hne]
  | deliver e =>
    obtain ⟨_, rfl⟩ := htr
    rcases eq_or_ne e.dest c₀ with rfl | hed
    · have hnr := hnot e.src e.body rfl
      simp only [Protocol.doDeliver, abdProtocol, Function.update_self]
      cases hbody : e.body <;> cases hph : (u.proc e.dest).state.phase <;>
        simp only [hbody, hph, matchesPhaseReply] at hnr <;>
        simp [abdOnRecv, hph, hnr] <;> split_ifs <;> simp [hph]
    · simp [Protocol.doDeliver, Function.update_of_ne (Ne.symm hed)]

/-- Shared two-hop quorum-exit lemma for both ABD phases: if non-faulty `c₀ ∉ F` starts in
`InPhase` at step `k₀` with every request `⟨c₀, q, req⟩` in flight and stays pending forever,
delivering `⟨c₀, q, req⟩` emits a reply satisfying `IsReply`, and any non-quorum matching reply
stays in `InPhase` while inserting its sender into `phaseSet`, then fairness eventually delivers a
quorum-completing matching reply. -/
private lemma exists_quorum_reply_of_fair {t : ℕ} (v₀ : V)
    {F : Finset P} (hF : F.card ≤ t)
    {ss : ωSequence (State P (ABDState P V) (ABDMsg P V) V)}
    {xs : ωSequence (Action P (ABDMsg P V) V)}
    (hexec : (abdProtocol P V v₀ t).lts.OmegaExecution ss xs)
    (hfair : Protocol.Fair F ss xs)
    (hgood : ∀ k, ∃ opTag, ABDGood v₀ t (ss k) opTag)
    {c₀ : P} (hc₀ : c₀ ∉ F) {k₀ i reqId : ℕ} {kind : OpKind V}
    (hpend_c₀ : ∀ j, k₀ ≤ j → ((ss j).proc c₀).pending = some ⟨i, kind⟩)
    {InPhase : ClientPhase P V → Prop} {phaseSet : ClientPhase P V → Finset P}
    {req : ABDMsg P V} {IsReply : ABDMsg P V → Prop}
    (hinit_ph : InPhase ((ss k₀).proc c₀).state.phase)
    (hinit_msgs : ∀ q : P, ⟨c₀, q, req⟩ ∈ (ss k₀).msgs)
    (hreq_emit : ∀ q j, k₀ ≤ j → xs j = .deliver ⟨c₀, q, req⟩ →
      ∃ m, ⟨q, c₀, m⟩ ∈ (ss (j + 1)).msgs ∧ IsReply m)
    (hmatch : ∀ ph b, InPhase ph → (matchesPhaseReply ph b ↔ IsReply b))
    (hshape : ∀ ph, InPhase ph →
      (∃ bt bv, ph = .phase1 reqId kind (phaseSet ph) bt bv) ∨
      (∃ ct cv, ph = .phase2 reqId kind ct cv (phaseSet ph)))
    (hsub_step : ∀ j src body, k₀ ≤ j → InPhase ((ss j).proc c₀).state.phase →
      xs j = .deliver ⟨src, c₀, body⟩ → IsReply body →
      ¬ Fintype.card P - t ≤ (insert src (phaseSet ((ss j).proc c₀).state.phase)).card →
      InPhase ((ss (j + 1)).proc c₀).state.phase ∧
      phaseSet ((ss (j + 1)).proc c₀).state.phase =
        insert src (phaseSet ((ss j).proc c₀).state.phase)) :
    ∃ j src body, k₀ ≤ j ∧ InPhase ((ss j).proc c₀).state.phase ∧
      xs j = .deliver ⟨src, c₀, body⟩ ∧ IsReply body ∧
      Fintype.card P - t ≤ (insert src (phaseSet ((ss j).proc c₀).state.phase)).card := by
  by_contra! hno
  let coll (j : ℕ) : Finset P := phaseSet ((ss j).proc c₀).state.phase
  have hstep : ∀ j, k₀ ≤ j → InPhase ((ss j).proc c₀).state.phase →
      InPhase ((ss (j + 1)).proc c₀).state.phase ∧ coll j ⊆ coll (j + 1) := by
    intro j hj hph
    by_cases hr : ∃ src body, xs j = .deliver ⟨src, c₀, body⟩ ∧ IsReply body
    · obtain ⟨src, body, hxs, his⟩ := hr
      obtain ⟨hph', hset⟩ :=
        hsub_step j src body hj hph hxs his (Nat.not_le.mpr (hno j src body hj hph hxs his))
      exact ⟨hph', by simp [coll, hset]⟩
    · have heq := phase_unchanged_of_not_reply (hexec j) (hpend_c₀ j hj) fun src body hact hm =>
        hr ⟨src, body, hact, (hmatch _ body hph).mp hm⟩
      exact ⟨heq ▸ hph, by simp [coll, heq]⟩
  have hall : ∀ j, k₀ ≤ j → InPhase ((ss j).proc c₀).state.phase := fun j hj => by
    induction j, hj using Nat.le_induction with
    | base => exact hinit_ph
    | succ m hm ih => exact (hstep m hm ih).1
  have hcoll_le : ∀ j₁ j₂, k₀ ≤ j₁ → j₁ ≤ j₂ → coll j₁ ⊆ coll j₂ := by
    intro j₁ j₂ hj₁ hle
    induction j₂, hle using Nat.le_induction with
    | base => exact Finset.Subset.refl _
    | succ m hm ih => exact ih.trans (hstep m (hj₁.trans hm) (hall m (hj₁.trans hm))).2
  have hex_q : ∀ q ∈ Finset.univ \ F, ∃ m, k₀ ≤ m ∧ q ∈ coll m := fun q hq => by
    obtain ⟨j₁, hj₁, hdel₁⟩ := hfair ⟨c₀, q, req⟩ (Finset.mem_sdiff.mp hq).2 k₀ (hinit_msgs q)
    obtain ⟨m, hm_mem, hm_is⟩ := hreq_emit q j₁ hj₁ hdel₁
    obtain ⟨j₂, hj₂, hdel₂⟩ := hfair ⟨q, c₀, m⟩ hc₀ (j₁ + 1) hm_mem
    have hph₂ := hall j₂ (by omega)
    have hset := (hsub_step j₂ q m (by omega) hph₂ hdel₂ hm_is
      (Nat.not_le.mpr (hno j₂ q m (by omega) hph₂ hdel₂ hm_is))).2
    exact ⟨j₂ + 1, by omega, by simp [coll, hset]⟩
  choose stepOf hstep_ge hstep_mem using
    fun (q : {x // x ∈ Finset.univ \ F}) => hex_q q.val q.property
  let M := max k₀ ((Finset.univ \ F).attach.sup stepOf)
  have hsub : Finset.univ \ F ⊆ coll M := fun q hq =>
    hcoll_le _ M (hstep_ge ⟨q, hq⟩)
      ((Finset.le_sup (f := stepOf) (Finset.mem_attach _ ⟨q, hq⟩)).trans (le_max_right _ _))
      (hstep_mem ⟨q, hq⟩)
  obtain ⟨_, hg⟩ := hgood M
  have hlt := abdGood_phase_card_lt hg (hpend_c₀ M (le_max_left _ _))
    (hshape _ (hall M (le_max_left _ _)))
  finset_card

/-- Phase-1 liveness step: if non-faulty `c₀ ∉ F` enters `.phase1 reqId kind ∅ (initTag P) v₀` at
step `k₁` with all `.query reqId` envelopes in flight and remains `pending` forever from `k₁`,
fairness drives `c₀` into `.phase2 reqId kind cTag cVal ∅` at some step `k₂ ≥ k₁` with all
`.store reqId cTag cVal` envelopes in flight. -/
private lemma abd_phase1_eventually_phase2 {t : ℕ} (v₀ : V)
    {F : Finset P} (hF : F.card ≤ t)
    {ss : ωSequence (State P (ABDState P V) (ABDMsg P V) V)}
    {xs : ωSequence (Action P (ABDMsg P V) V)}
    (hexec : (abdProtocol P V v₀ t).lts.OmegaExecution ss xs)
    (hfair : Protocol.Fair F ss xs)
    (hgood : ∀ k, ∃ opTag, ABDGood v₀ t (ss k) opTag)
    {c₀ : P} (hc₀ : c₀ ∉ F) {k₁ i reqId : ℕ} {kind : OpKind V}
    (hpend_c₀ : ∀ j, k₁ ≤ j → ((ss j).proc c₀).pending = some ⟨i, kind⟩)
    (hinit_ph : ((ss k₁).proc c₀).state.phase = .phase1 reqId kind ∅ (initTag P) v₀)
    (hinit_msgs : ∀ q : P, ⟨c₀, q, .query reqId⟩ ∈ (ss k₁).msgs) :
    ∃ k₂ cTag cVal, k₁ ≤ k₂ ∧
      ((ss k₂).proc c₀).state.phase = .phase2 reqId kind cTag cVal ∅ ∧
      ∀ q : P, ⟨c₀, q, .store reqId cTag cVal⟩ ∈ (ss k₂).msgs := by
  obtain ⟨j, src, _, hj, ⟨resp, bt, bv, hph⟩, hxs, ⟨rTag, rVal, rfl⟩, hq⟩ :=
    exists_quorum_reply_of_fair v₀ hF hexec hfair hgood hc₀ hpend_c₀
      (InPhase := fun ph => ∃ resp bt bv, ph = .phase1 reqId kind resp bt bv)
      (phaseSet := fun | .phase1 _ _ resp _ _ => resp | _ => ∅)
      (req := .query reqId) (IsReply := fun m => ∃ rt rv, m = .queryResp reqId rt rv)
      ⟨∅, initTag P, v₀, hinit_ph⟩ hinit_msgs
      (fun q j _ hdel =>
        let ⟨_, heq⟩ := hdel ▸ hexec j
        ⟨.queryResp reqId ((ss j).proc q).state.repTag ((ss j).proc q).state.repVal,
          by simp [heq, Protocol.doDeliver, abdProtocol, abdOnRecv, tagSender], _, _, rfl⟩)
      (fun _ b ⟨_, _, _, h⟩ => h ▸ by cases b <;> simp [matchesPhaseReply])
      (fun | _, ⟨_, bt, bv, rfl⟩ => Or.inl ⟨bt, bv, rfl⟩)
      (by
        rintro j src _ _ ⟨resp, bt, bv, hph⟩ hxs ⟨rt, rv, rfl⟩ hlt
        simp only [hph] at hlt
        obtain ⟨_, heq⟩ := hxs ▸ hexec j
        simp [heq, Protocol.doDeliver, abdProtocol, abdOnRecv, hph, hlt])
  simp only [hph] at hq
  obtain ⟨_, heq⟩ := hxs ▸ hexec j
  let cv := phase2Choice c₀ kind (if bt < rTag then rTag else bt) (if bt < rTag then rVal else bv)
  refine ⟨j + 1, cv.1, cv.2, by omega, ?_, fun q => ?_⟩
  · cases kind <;> simp [heq, Protocol.doDeliver, abdProtocol, abdOnRecv, hph, hq, cv, phase2Choice]
  · cases kind <;>
      (simp only [heq, Protocol.doDeliver, abdProtocol, abdOnRecv, hph, ↓reduceIte, hq, cv,
        phase2Choice, Multiset.mem_add]
       exact Or.inr (mem_broadcastAll_tag c₀ q _))

/-- Phase-2 liveness contradiction: non-faulty `c₀ ∉ F` cannot remain `pending` forever after
entering `.phase2 reqId kind cTag cVal ∅` with all `.store reqId cTag cVal` envelopes in flight. -/
private lemma abd_phase2_contradiction {t : ℕ} (v₀ : V)
    {F : Finset P} (hF : F.card ≤ t)
    {ss : ωSequence (State P (ABDState P V) (ABDMsg P V) V)}
    {xs : ωSequence (Action P (ABDMsg P V) V)}
    (hexec : (abdProtocol P V v₀ t).lts.OmegaExecution ss xs)
    (hfair : Protocol.Fair F ss xs)
    (hgood : ∀ k, ∃ opTag, ABDGood v₀ t (ss k) opTag)
    {c₀ : P} (hc₀ : c₀ ∉ F) {k₂ i reqId : ℕ} {kind : OpKind V} {cTag : Tag P} {cVal : V}
    (hpend_c₀ : ∀ j, k₂ ≤ j → ((ss j).proc c₀).pending = some ⟨i, kind⟩)
    (hinit_ph : ((ss k₂).proc c₀).state.phase = .phase2 reqId kind cTag cVal ∅)
    (hinit_msgs : ∀ q : P, ⟨c₀, q, .store reqId cTag cVal⟩ ∈ (ss k₂).msgs) : False := by
  obtain ⟨j, src, _, hj, ⟨acks, hph⟩, hxs, rfl, hq⟩ :=
    exists_quorum_reply_of_fair v₀ hF hexec hfair hgood hc₀ hpend_c₀
      (InPhase := fun ph => ∃ acks, ph = .phase2 reqId kind cTag cVal acks)
      (phaseSet := fun | .phase2 _ _ _ _ acks => acks | _ => ∅)
      (req := .store reqId cTag cVal) (IsReply := fun m => m = .ack reqId)
      ⟨∅, hinit_ph⟩ hinit_msgs
      (fun q j _ hdel =>
        let ⟨_, heq⟩ := hdel ▸ hexec j
        ⟨.ack reqId, by simp [heq, Protocol.doDeliver, abdProtocol, abdOnRecv, tagSender], rfl⟩)
      (fun _ b ⟨_, h⟩ => h ▸ by cases b <;> simp [matchesPhaseReply])
      (fun | _, ⟨_, rfl⟩ => Or.inr ⟨cTag, cVal, rfl⟩)
      (by
        rintro j src _ _ ⟨acks, hph⟩ hxs rfl hlt
        simp only [hph] at hlt
        obtain ⟨_, heq⟩ := hxs ▸ hexec j
        simp [heq, Protocol.doDeliver, abdProtocol, abdOnRecv, hph, hlt])
  simp only [hph] at hq
  obtain ⟨_, heq⟩ := hxs ▸ hexec j
  have hp_next := hpend_c₀ (j + 1) (Nat.le_succ_of_le hj)
  simp only [heq, Protocol.doDeliver, abdProtocol, abdOnRecv, hph, ↓reduceIte, hq,
    Function.update_self, hpend_c₀ j hj, deliverPending] at hp_next
  cases kind <;> simp [matchCompletion] at hp_next

/-- Fair-crash termination (`abd_terminates`) for the cardinality-quorum envelope protocol
`abdProtocol`: when `2 * t < Fintype.card P` and `F.card ≤ t`, every operation invoked by a
non-faulty process (`caller ∉ F`) eventually completes in every `Protocol.Fair F` execution (a
separate envelope-liveness property accompanying `abd_linearizable`, without message or time cost
bounds). -/
theorem abd_terminates {t : ℕ} (h2t : 2 * t < Fintype.card P) (v₀ : V)
    {F : Finset P} (hF : F.card ≤ t)
    {ss : ωSequence (State P (ABDState P V) (ABDMsg P V) V)}
    {xs : ωSequence (Action P (ABDMsg P V) V)}
    (ha : (abdProtocol P V v₀ t).AdmissibleRun F ss xs)
    (k₀ i : ℕ) (hi₀ : i < (ss k₀).history.length)
    (hc : (ss k₀).history[i].caller ∉ F) :
    ∃ (j : ℕ) (hij : i < (ss j).history.length),
      k₀ ≤ j ∧ (ss j).history[i].status.isCompleted = true := by
  let π := abdProtocol P V v₀ t
  obtain ⟨hstart, hexec, hfair⟩ := ha
  have hgood : ∀ k, ∃ opTag, ABDGood v₀ t (ss k) opTag :=
    fun k => reachable_abdGood h2t (π.admissibleRun_reachable ⟨hstart, hexec, hfair⟩ k)
  by_contra! hnever
  have hnot_comp : ∀ j (hij : i < (ss j).history.length),
      (ss j).history[i].status = .pending := by
    intro j hij
    cases hst : (ss j).history[i].status with
    | pending => rfl
    | doneRead _ _ | doneWrite _ =>
      have hcj : (ss j).history[i].status.isCompleted = true := by simp [hst]
      have hstable : ∀ m, j ≤ m → ∃ hm : i < (ss m).history.length,
          (ss m).history[i] = (ss j).history[i] := fun m hjm => by
        induction m, hjm using Nat.le_induction with
        | base => exact ⟨hij, rfl⟩
        | succ m _ ih =>
          obtain ⟨hm, heq⟩ := ih
          obtain ⟨hm', heq'⟩ := π.tr_history_completed_stable (hexec m) hm (heq ▸ hcj)
            fun _ _ hp => ((hgood m).choose_spec.pending_info hp).imp fun _ h => h.2.2
          exact ⟨hm', heq'.trans heq⟩
      obtain ⟨hM, heqM⟩ := hstable (max k₀ j) (le_max_right k₀ j)
      exact False.elim (hnever (max k₀ j) hM (le_max_left k₀ j) (heqM ▸ hcj))
  have hex_lt : ∃ k, i < (ss k).history.length := ⟨k₀, hi₀⟩
  let k₁ := Nat.find hex_lt
  have hk₁_lt : i < (ss k₁).history.length := Nat.find_spec hex_lt
  have hk₁_pos : 0 < k₁ :=
    Nat.pos_of_ne_zero fun hk0 => by simp [hk0, hstart, Protocol.start] at hk₁_lt
  have hnot_before : ¬ i < (ss (k₁ - 1)).history.length := Nat.find_min hex_lt (by omega)
  have htr_inv := Nat.sub_add_cancel hk₁_pos ▸ hexec (k₁ - 1)
  obtain ⟨c₀, kind, hlen_kinv, hss_k₁⟩ : ∃ c₀ kind,
      (ss (k₁ - 1)).history.length = i ∧ ss k₁ = π.doInvoke c₀ kind (ss (k₁ - 1)) := by
    cases hxs : xs (k₁ - 1) <;> rw [hxs] at htr_inv
    · obtain ⟨_, heq⟩ := htr_inv
      have hlen : (ss k₁).history.length = (ss (k₁ - 1)).history.length + 1 := by
        simp [heq, Protocol.doInvoke]
      exact ⟨_, _, by omega, heq⟩
    · exact absurd (by simpa [htr_inv.2, Protocol.doDeliver] using hk₁_lt) hnot_before
    · exact absurd (htr_inv ▸ hk₁_lt) hnot_before
  have hk₁_ck : (ss k₁).history[i].caller = c₀ ∧ (ss k₁).history[i].kind = kind := by
    simp [hss_k₁, Protocol.doInvoke, ← hlen_kinv]
  have hck_const : ∀ j (hij : i < (ss j).history.length),
      (ss j).history[i].caller = c₀ ∧ (ss j).history[i].kind = kind := fun j hij =>
    let ⟨hcj, hkj, _⟩ :=
      π.mTr_history_entry_preserves (hexec.extract_mTr (Nat.find_min' hex_lt hij)) hk₁_lt hij
    ⟨hcj.trans hk₁_ck.1, hkj.trans hk₁_ck.2⟩
  have hpend_c₀ : ∀ j, k₁ ≤ j → ((ss j).proc c₀).pending = some ⟨i, kind⟩ := fun j hj => by
    have hij := lt_of_lt_of_le hk₁_lt (π.mTr_history_length_le (hexec.extract_mTr hj))
    obtain ⟨hcj, hkj⟩ := hck_const j hij
    simpa [hcj, hkj] using ((hgood j).choose_spec.hist_wf i hij).2.2.2.2 (hnot_comp j hij)
  let reqId := ((ss (k₁ - 1)).proc c₀).state.nextReqId
  obtain ⟨k₂, cTag, cVal, hk₁_k₂, hinit_p2_ph, hinit_p2_msgs⟩ :=
    abd_phase1_eventually_phase2 (reqId := reqId) v₀ hF hexec hfair hgood
      ((hck_const k₀ hi₀).1 ▸ hc) hpend_c₀
      (by simp [π, hss_k₁, Protocol.doInvoke, abdProtocol, abdOnInvoke, reqId])
      fun q => by
        simp only [π, hss_k₁, Protocol.doInvoke, abdProtocol, abdOnInvoke, Multiset.mem_add]
        exact Or.inr (mem_broadcastAll_tag c₀ q (ABDMsg.query reqId))
  exact abd_phase2_contradiction v₀ hF hexec hfair hgood ((hck_const k₀ hi₀).1 ▸ hc)
    (fun j hj => hpend_c₀ j (hk₁_k₂.trans hj)) hinit_p2_ph hinit_p2_msgs

end Liveness

end Cslib.Distributed.ABD
