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

omit [Fintype P] [DecidableEq P] [LinearOrder P] [DecidableEq V] in
/-- Shared two-hop quorum progress argument: if at step `k₀` every server `q ∈ live` (with
`∀ q ∈ live, q ∉ F`) has an in-flight request `req q`, delivering `req q` emits a response
satisfying `IsResp q`, and for all `j ≥ k₀`, `coll j : Finset P` grows monotonically, stays
strictly smaller than `live.card`, and absorbs `q` upon delivering any `IsResp q` envelope, then a
contradiction ensues under fairness. -/
private lemma not_forall_stay_of_fair
    {F live : Finset P} (hlive : ∀ q ∈ live, q ∉ F)
    {ss : ωSequence (State P (ABDState P V) (ABDMsg P V) V)}
    {xs : ωSequence (Action P (ABDMsg P V) V)}
    (hfair : Protocol.Fair F ss xs)
    {c : P} (hc : c ∉ F) (k₀ : ℕ)
    (req : P → Envelope P (ABDMsg P V))
    (IsResp : P → Envelope P (ABDMsg P V) → Prop)
    (coll : ℕ → Finset P)
    (hreq_dest : ∀ q, (req q).dest = q)
    (hreq_init : ∀ q : P, req q ∈ (ss k₀).msgs)
    (hreq_emit : ∀ q j, k₀ ≤ j → xs j = .deliver (req q) →
      ∃ r, r ∈ (ss (j + 1)).msgs ∧ r.dest = c ∧ IsResp q r)
    (hcoll_mono : ∀ j, k₀ ≤ j → coll j ⊆ coll (j + 1))
    (hcoll_lt : ∀ j, k₀ ≤ j → (coll j).card < live.card)
    (hresp_absorb : ∀ q r j, k₀ ≤ j → xs j = .deliver r → IsResp q r → q ∈ coll (j + 1)) :
    False := by
  have hcoll_le : ∀ j₁ j₂, k₀ ≤ j₁ → j₁ ≤ j₂ → coll j₁ ⊆ coll j₂ := by
    intro j₁ j₂ hj₁ hle
    induction j₂, hle using Nat.le_induction with
    | base => exact Finset.Subset.refl _
    | succ m hm ih => exact ih.trans (hcoll_mono m (hj₁.trans hm))
  have hex_q : ∀ q ∈ live, ∃ m, k₀ ≤ m ∧ q ∈ coll m := fun q hq => by
    have hqF := hlive q hq
    obtain ⟨j₁, hj₁, hdel₁⟩ := hfair (req q) (by rwa [hreq_dest q]) k₀ (hreq_init q)
    obtain ⟨r, hr_mem, hr_dest, hr_is⟩ := hreq_emit q j₁ hj₁ hdel₁
    obtain ⟨j₂, hj₂, hdel₂⟩ := hfair r (by rwa [hr_dest]) (j₁ + 1) hr_mem
    exact ⟨j₂ + 1, by omega, hresp_absorb q r j₂ (by omega) hdel₂ hr_is⟩
  choose stepOf hstep_ge hstep_mem using fun (q : {x // x ∈ live}) => hex_q q.val q.property
  let M := max k₀ (live.attach.sup stepOf)
  have hsub : live ⊆ coll M := fun q hq =>
    hcoll_le _ M (hstep_ge ⟨q, hq⟩)
      ((Finset.le_sup (f := stepOf) (Finset.mem_attach live ⟨q, hq⟩)).trans (le_max_right _ _))
      (hstep_mem ⟨q, hq⟩)
  exact Nat.not_lt.mpr (Finset.card_le_card hsub) (hcoll_lt M (le_max_left _ _))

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
  rcases hph with ⟨bt, bv, hph⟩ | ⟨ct, cv, hph⟩
  · rw [hph] at h
    exact h.2.2.2.2.2.2.2.1
  · rw [hph] at h
    exact h.2.2.2.2.2.2.2.1

/-- Whether message `body` is a matching reply that can advance `ph` (`queryResp` for `.phase1`,
`ack` for `.phase2`). -/
private def matchesPhaseReply : ClientPhase P V → ABDMsg P V → Prop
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
  | stutter =>
    obtain rfl := htr
    rfl
  | invoke cm _ =>
    obtain ⟨hp_cm, rfl⟩ := htr
    have hne : c₀ ≠ cm := fun heq => by
      subst heq
      rw [hp] at hp_cm
      cases hp_cm
    simp [Protocol.doInvoke, Function.update_of_ne hne]
  | deliver e =>
    obtain ⟨_, rfl⟩ := htr
    by_cases hed : e.dest = c₀
    · subst hed
      have hnr := hnot e.src e.body (congrArg Action.deliver (by ext <;> rfl))
      simp only [Protocol.doDeliver, abdProtocol, Function.update_self]
      cases hbody : e.body with
      | query _ => rfl
      | store _ _ _ =>
        dsimp only [abdOnRecv]
        split_ifs <;> rfl
      | queryResp rId _ _ =>
        rw [hbody] at hnr
        cases hph : (u.proc e.dest).state.phase with
        | idle | phase2 _ _ _ _ _ => simp [abdOnRecv, hph]
        | phase1 reqId _ _ _ _ =>
          rw [hph] at hnr
          simp [abdOnRecv, hph, show rId ≠ reqId from hnr]
      | ack rId =>
        rw [hbody] at hnr
        cases hph : (u.proc e.dest).state.phase with
        | idle | phase1 _ _ _ _ _ => simp [abdOnRecv, hph]
        | phase2 reqId _ _ _ _ =>
          rw [hph] at hnr
          simp [abdOnRecv, hph, show rId ≠ reqId from hnr]
    · simp [Protocol.doDeliver, Function.update_of_ne (Ne.symm hed)]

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
  classical
  let p1Set (j : ℕ) : Finset P := match ((ss j).proc c₀).state.phase with
    | .phase1 _ _ resp _ _ => resp
    | _ => ∅
  let IsP1 (j : ℕ) : Prop :=
    ∃ resp bt bv, ((ss j).proc c₀).state.phase = .phase1 reqId kind resp bt bv
  have hp1_step : ∀ j, k₁ ≤ j → IsP1 j → (IsP1 (j + 1) ∧ p1Set j ⊆ p1Set (j + 1)) ∨
      ∃ cTag cVal, ((ss (j + 1)).proc c₀).state.phase = .phase2 reqId kind cTag cVal ∅ ∧
        ∀ q : P, ⟨c₀, q, .store reqId cTag cVal⟩ ∈ (ss (j + 1)).msgs := by
    intro j hj ⟨resp, bt, bv, hph⟩
    by_cases hqr : ∃ src rTag rVal, xs j = .deliver ⟨src, c₀, .queryResp reqId rTag rVal⟩
    · obtain ⟨src, rTag, rVal, hxs⟩ := hqr
      obtain ⟨_, heq⟩ := hxs ▸ hexec j
      by_cases hq_card : Fintype.card P - t ≤ (insert src resp).card
      · right
        let cv := phase2Choice c₀ kind
          (if bt < rTag then rTag else bt) (if bt < rTag then rVal else bv)
        refine ⟨cv.1, cv.2, ?_, fun q => ?_⟩
        · cases kind <;> simp [heq, Protocol.doDeliver, abdProtocol, abdOnRecv, hph, hq_card,
            cv, phase2Choice]
        · cases kind <;>
            (simp only [heq, Protocol.doDeliver, abdProtocol, abdOnRecv, hph, ↓reduceIte,
              hq_card, cv, phase2Choice, Multiset.mem_add]
             exact Or.inr (mem_broadcastAll_tag c₀ q _))
      · left
        have hph' : ((ss (j + 1)).proc c₀).state.phase = .phase1 reqId kind (insert src resp)
            (if bt < rTag then rTag else bt) (if bt < rTag then rVal else bv) := by
          simp [heq, Protocol.doDeliver, abdProtocol, abdOnRecv, hph, hq_card]
        exact ⟨⟨insert src resp, _, _, hph'⟩, by simp [p1Set, hph, hph', Finset.subset_insert]⟩
    · have hph' : ((ss (j + 1)).proc c₀).state.phase = .phase1 reqId kind resp bt bv :=
        (phase_unchanged_of_not_reply (hexec j) (hpend_c₀ j hj) fun src body hact hm => by
          rw [hph] at hm
          cases body with
          | queryResp rId rt rv => exact hqr ⟨src, rt, rv, hm ▸ hact⟩
          | _ => exact hm).trans hph
      exact Or.inl ⟨⟨resp, bt, bv, hph'⟩, by simp [p1Set, hph, hph']⟩
  have hex_gt : ∃ d, ¬ IsP1 (k₁ + d) := by
    by_contra! hall_d
    have hall_p1 : ∀ j, k₁ ≤ j → IsP1 j := fun j hj =>
      let ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
      hd ▸ hall_d d
    have hlive_card : Fintype.card P - t ≤ (Finset.univ \ F).card := by finset_card
    refine not_forall_stay_of_fair (live := Finset.univ \ F)
      (fun _ hq => (Finset.mem_sdiff.mp hq).2)
      hfair hc₀ k₁ (fun q => ⟨c₀, q, .query reqId⟩)
      (fun q r => ∃ rt rv, r = ⟨q, c₀, .queryResp reqId rt rv⟩) p1Set (fun _ => rfl) hinit_msgs
      (fun q j _ hdel =>
        let ⟨_, heq⟩ := hdel ▸ hexec j
        ⟨⟨q, c₀, .queryResp reqId ((ss j).proc q).state.repTag ((ss j).proc q).state.repVal⟩,
          by simp [heq, Protocol.doDeliver, abdProtocol, abdOnRecv, tagSender], rfl, _, _, rfl⟩)
      (fun j hj => by
        rcases hp1_step j hj (hall_p1 j hj) with ⟨_, hsub⟩ | ⟨_, _, hph2, _⟩
        · exact hsub
        · obtain ⟨_, _, _, hph1⟩ := hall_p1 (j + 1) (Nat.le_succ_of_le hj)
          rw [hph2] at hph1
          cases hph1)
      (fun j hj =>
        let ⟨resp, bt, bv, hph⟩ := hall_p1 j hj
        let ⟨_, hg⟩ := hgood j
        lt_of_lt_of_le (by simpa [p1Set, hph] using
          abdGood_phase_card_lt hg (hpend_c₀ j hj) (Or.inl ⟨bt, bv, hph⟩)) hlive_card)
      (by
        rintro q r j hj hdel ⟨rt, rv, rfl⟩
        obtain ⟨resp, bt, bv, hph⟩ := hall_p1 j hj
        obtain ⟨_, _, _, hph1⟩ := hall_p1 (j + 1) (Nat.le_succ_of_le hj)
        obtain ⟨_, heq⟩ := hdel ▸ hexec j
        by_cases hq_card : Fintype.card P - t ≤ (insert q resp).card
        · simp [heq, Protocol.doDeliver, abdProtocol, abdOnRecv, hph, hq_card] at hph1
        · simp [p1Set, heq, Protocol.doDeliver, abdProtocol, abdOnRecv, hph, hq_card])
  let d₂ := Nat.find hex_gt
  have hd₂_not : ¬ IsP1 (k₁ + d₂) := Nat.find_spec hex_gt
  have hd₂_pos : 0 < d₂ :=
    Nat.pos_of_ne_zero fun hd0 => hd₂_not (hd0 ▸ ⟨∅, initTag P, v₀, hinit_ph⟩)
  have hd₂_prev : IsP1 (k₁ + (d₂ - 1)) := by
    by_contra hnot
    exact Nat.find_min hex_gt (by omega) hnot
  have hk₂_eq : k₁ + (d₂ - 1) + 1 = k₁ + d₂ := by omega
  rcases hp1_step (k₁ + (d₂ - 1)) (Nat.le_add_right k₁ _) hd₂_prev with ⟨hp1', _⟩ | ⟨cT, cV, hp2⟩
  · exact False.elim (hd₂_not (hk₂_eq ▸ hp1'))
  · exact ⟨k₁ + d₂, cT, cV, Nat.le_add_right k₁ d₂, hk₂_eq ▸ hp2⟩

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
  let p2Set (j : ℕ) : Finset P := match ((ss j).proc c₀).state.phase with
    | .phase2 _ _ _ _ acks => acks
    | _ => ∅
  let IsP2 (j : ℕ) : Prop :=
    ∃ acks, ((ss j).proc c₀).state.phase = .phase2 reqId kind cTag cVal acks
  have hp2_not_quorum : ∀ j src acks, k₂ ≤ j →
      ((ss j).proc c₀).state.phase = .phase2 reqId kind cTag cVal acks →
      xs j = .deliver ⟨src, c₀, .ack reqId⟩ → ¬ Fintype.card P - t ≤ (insert src acks).card := by
    intro j src acks hj hph hxs hq_card
    obtain ⟨_, heq⟩ := hxs ▸ hexec j
    have hp_next := hpend_c₀ (j + 1) (Nat.le_succ_of_le hj)
    simp only [heq, Protocol.doDeliver, abdProtocol, abdOnRecv, hph, ↓reduceIte, hq_card,
      Function.update_self, hpend_c₀ j hj, deliverPending] at hp_next
    cases kind <;> simp [matchCompletion] at hp_next
  have hp2_step : ∀ j, k₂ ≤ j → IsP2 j → IsP2 (j + 1) ∧ p2Set j ⊆ p2Set (j + 1) := by
    intro j hj ⟨acks, hph⟩
    by_cases hack : ∃ src, xs j = .deliver ⟨src, c₀, .ack reqId⟩
    · obtain ⟨src, hxs⟩ := hack
      have hq_card := hp2_not_quorum j src acks hj hph hxs
      obtain ⟨_, heq⟩ := hxs ▸ hexec j
      have hph' : ((ss (j + 1)).proc c₀).state.phase =
          .phase2 reqId kind cTag cVal (insert src acks) := by
        simp [heq, Protocol.doDeliver, abdProtocol, abdOnRecv, hph, hq_card]
      exact ⟨⟨insert src acks, hph'⟩, by simp [p2Set, hph, hph', Finset.subset_insert]⟩
    · have hph' : ((ss (j + 1)).proc c₀).state.phase = .phase2 reqId kind cTag cVal acks :=
        (phase_unchanged_of_not_reply (hexec j) (hpend_c₀ j hj) fun src body hact hm => by
          rw [hph] at hm
          cases body with
          | ack rId => exact hack ⟨src, hm ▸ hact⟩
          | _ => exact hm).trans hph
      exact ⟨⟨acks, hph'⟩, by simp [p2Set, hph, hph']⟩
  have hall_p2 : ∀ j, k₂ ≤ j → IsP2 j := fun j hj => by
    induction j, hj using Nat.le_induction with
    | base => exact ⟨∅, hinit_ph⟩
    | succ m hm ih => exact (hp2_step m hm ih).1
  have hlive_card : Fintype.card P - t ≤ (Finset.univ \ F).card := by finset_card
  refine not_forall_stay_of_fair (live := Finset.univ \ F) (fun _ hq => (Finset.mem_sdiff.mp hq).2)
    hfair hc₀ k₂
    (fun q => ⟨c₀, q, .store reqId cTag cVal⟩) (fun q r => r = ⟨q, c₀, .ack reqId⟩)
    p2Set (fun _ => rfl) hinit_msgs
    (fun q j _ hdel =>
      let ⟨_, heq⟩ := hdel ▸ hexec j
      ⟨⟨q, c₀, .ack reqId⟩, by simp [heq, Protocol.doDeliver, abdProtocol, abdOnRecv, tagSender],
        rfl, rfl⟩)
    (fun j hj => (hp2_step j hj (hall_p2 j hj)).2)
    (fun j hj =>
      let ⟨acks, hph⟩ := hall_p2 j hj
      let ⟨_, hg⟩ := hgood j
      lt_of_lt_of_le (by simpa [p2Set, hph] using
        abdGood_phase_card_lt hg (hpend_c₀ j hj) (Or.inr ⟨cTag, cVal, hph⟩)) hlive_card)
    (by
      rintro q r j hj hdel rfl
      obtain ⟨acks, hph⟩ := hall_p2 j hj
      have hq_card := hp2_not_quorum j q acks hj hph hdel
      obtain ⟨_, heq⟩ := hdel ▸ hexec j
      simp [p2Set, heq, Protocol.doDeliver, abdProtocol, abdOnRecv, hph, hq_card])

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
  by_cases hdone₀ : (ss k₀).history[i].status.isCompleted = true
  · exact ⟨k₀, hi₀, le_rfl, hdone₀⟩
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
            fun p pend hp =>
              let h := (hgood m).choose_spec.pending_info hp
              ⟨h.1, h.2.2.2⟩
          exact ⟨hm', heq'.trans heq⟩
      obtain ⟨hM, heqM⟩ := hstable (max k₀ j) (le_max_right k₀ j)
      exact False.elim (hnever (max k₀ j) hM (le_max_left k₀ j) (heqM ▸ hcj))
  classical
  have hex_lt : ∃ k, i < (ss k).history.length := ⟨k₀, hi₀⟩
  let k₁ := Nat.find hex_lt
  have hk₁_lt : i < (ss k₁).history.length := Nat.find_spec hex_lt
  have hk₁_pos : 0 < k₁ := Nat.pos_of_ne_zero fun hk0 => by
    rw [hk0, hstart] at hk₁_lt
    simp [Protocol.start] at hk₁_lt
  have hnot_before : ¬ i < (ss (k₁ - 1)).history.length := Nat.find_min hex_lt (by omega)
  have htr_inv := hexec (k₁ - 1)
  rw [Nat.sub_add_cancel hk₁_pos] at htr_inv
  obtain ⟨c₀, kind, hlen_kinv, hss_k₁⟩ : ∃ c₀ kind,
      (ss (k₁ - 1)).history.length = i ∧ ss k₁ = π.doInvoke c₀ kind (ss (k₁ - 1)) := by
    cases hxs : xs (k₁ - 1) <;> rw [hxs] at htr_inv
    · obtain ⟨_, heq⟩ := htr_inv
      have hlen : (ss k₁).history.length = (ss (k₁ - 1)).history.length + 1 := by
        simp [heq, Protocol.doInvoke]
      exact ⟨_, _, by omega, heq⟩
    · obtain ⟨_, heq⟩ := htr_inv
      exact False.elim (hnot_before (by simpa [heq, Protocol.doDeliver] using hk₁_lt))
    · exact False.elim (hnot_before (htr_inv ▸ hk₁_lt))
  have hck_const : ∀ j (hij : i < (ss j).history.length),
      (ss j).history[i].caller = c₀ ∧ (ss j).history[i].kind = kind := fun j hij => by
    obtain ⟨hcj, hkj, _⟩ :=
      π.mTr_history_entry_preserves (hexec.extract_mTr (Nat.find_min' hex_lt hij)) hk₁_lt hij
    have hk₁_ck : (ss k₁).history[i].caller = c₀ ∧ (ss k₁).history[i].kind = kind := by
      simp [hss_k₁, Protocol.doInvoke, ← hlen_kinv]
    exact ⟨hcj.trans hk₁_ck.1, hkj.trans hk₁_ck.2⟩
  have hpend_c₀ : ∀ j, k₁ ≤ j → ((ss j).proc c₀).pending = some ⟨i, kind⟩ := fun j hj => by
    have hij := lt_of_lt_of_le hk₁_lt (π.mTr_history_length_le (hexec.extract_mTr hj))
    obtain ⟨hcj, hkj⟩ := hck_const j hij
    simpa [hcj, hkj] using ((hgood j).choose_spec.hist_wf i hij).2.2.2.2 (hnot_comp j hij)
  let reqId := ((ss (k₁ - 1)).proc c₀).state.nextReqId
  obtain ⟨k₂, cTag, cVal, hk₁_k₂, hinit_p2_ph, hinit_p2_msgs⟩ :=
    abd_phase1_eventually_phase2 (reqId := reqId) v₀ hF hexec hfair hgood
      ((hck_const k₀ hi₀).1 ▸ hc) hpend_c₀
      (by simp [π, hss_k₁, Protocol.doInvoke, abdProtocol, abdOnInvoke, reqId]) fun q => by
        simp only [π, hss_k₁, Protocol.doInvoke, abdProtocol, abdOnInvoke, Multiset.mem_add]
        exact Or.inr (mem_broadcastAll_tag c₀ q (ABDMsg.query reqId))
  exact abd_phase2_contradiction v₀ hF hexec hfair hgood ((hck_const k₀ hi₀).1 ▸ hc)
    (fun j hj => hpend_c₀ j (hk₁_k₂.trans hj)) hinit_p2_ph hinit_p2_msgs

end Liveness

end Cslib.Distributed.ABD
