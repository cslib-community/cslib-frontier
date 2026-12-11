/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.ABD.InvariantFrame

/-!
# Internal safety-invariant step proofs for the ABD protocol

This internal module proves transition preservation of `ABDGood` across client invocations,
replica `.query` / `.store` handling, Phase-1 `.queryResp` accumulation and quorum transition,
Phase-2 `.ack` accumulation and completion, and derives `reachable_abdGood`.

Downstream modules (`ABD.Liveness`, `ABD.Protocol`) import this module privately so `ABDGood`
stays hidden from external clients.

## Main results

* `Cslib.Distributed.ABD.reachable_abdGood`: every state reachable under `abdProtocol P V v₀ t`
  satisfies `∃ opTag, ABDGood v₀ t s opTag` when `2 * t < Fintype.card P`.
-/

public section

namespace Cslib.Distributed.ABD

open Cslib

section StepProofs

variable {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder P] [DecidableEq V]

/-- Specialization of `abdGood_step` to deliveries with `resp = none` keeping `history` and `opTag`
intact across the transition. -/
private lemma abdGood_deliver_same_opTag {v₀ : V} {t : ℕ}
    {s : State P (ABDState P V) (ABDMsg P V) V} {opTag : ℕ → Option (Tag P)}
    (hg : ABDGood v₀ t s opTag) {e : Envelope P (ABDMsg P V)}
    (nextSt : ABDState P V) (outMsgs : Multiset (P × ABDMsg P V))
    (hout : (abdProtocol P V v₀ t).onRecv e.dest (s.proc e.dest).state e.src e.body =
      ⟨nextSt, outMsgs, none⟩)
    (ad : ActorDelta hg e.dest nextSt (s.proc e.dest).pending (s.msgs.erase e) outMsgs
      s.history opTag) :
    ABDGood v₀ t ((abdProtocol P V v₀ t).doDeliver e s) opTag := by
  rw [(abdProtocol P V v₀ t).doDeliver_of_resp_eq_none hout]
  exact abdGood_step hg (HistDelta.unchanged hg e.dest) ad

/-- Shared preservation helper for deliveries that emit zero messages (`outMsgs = 0`, `resp = none`)
and update only `phase` at `e.dest` (leaving `repTag`, `repVal`, and `nextReqId` unchanged). -/
private lemma abdGood_deliver_phase_update {v₀ : V} {t : ℕ}
    {s : State P (ABDState P V) (ABDMsg P V) V} {opTag : ℕ → Option (Tag P)}
    (hg : ABDGood v₀ t s opTag) {e : Envelope P (ABDMsg P V)}
    (newPhase : ClientPhase P V)
    (hout : (abdProtocol P V v₀ t).onRecv e.dest (s.proc e.dest).state e.src e.body =
      ⟨{ (s.proc e.dest).state with phase := newPhase }, 0, none⟩)
    (hps_dest : ProcSync t s.history (s.proc e.dest).state.nextReqId
      (fun q => (Function.update s.proc e.dest
        ⟨{ (s.proc e.dest).state with phase := newPhase }, (s.proc e.dest).pending⟩ q).state.repTag)
      opTag e.dest (s.proc e.dest).pending newPhase)
    (hp1_dest : ∀ rId < (s.proc e.dest).state.nextReqId,
      (∀ knd resp bt bv, (s.proc e.dest).state.phase = .phase1 rId knd resp bt bv → False) →
      ∀ knd resp bt bv, newPhase = .phase1 rId knd resp bt bv → False)
    (hp2_dest : ∀ rId < (s.proc e.dest).state.nextReqId,
      (∀ knd resp bt bv, (s.proc e.dest).state.phase = .phase1 rId knd resp bt bv → False) →
      ∀ knd cT cV acks, newPhase = .phase2 rId knd cT cV acks →
        ∃ acks₀, (s.proc e.dest).state.phase = .phase2 rId knd cT cV acks₀)
    (hphase_val_dest : PhaseValValid v₀ s.history opTag newPhase)
    (hp1_dest_prec : ∀ pend rId knd resp' bt' bv',
      (s.proc e.dest).pending = some pend → newPhase = .phase1 rId knd resp' bt' bv' →
      ∀ a τ_a, prec s.history a pend.opId → opTag a = some τ_a →
      ∃ Q : Finset P, Fintype.card P - t ≤ Q.card ∧ (∀ q ∈ Q, τ_a ≤ (s.proc q).state.repTag) ∧
        (∀ q ∈ Q, ∀ rt rv,
          ⟨q, e.dest, .queryResp rId rt rv⟩ ∈
            s.msgs.erase e + (0 : Multiset _).map (tagSender e.dest) →
            τ_a ≤ rt) ∧
        (∀ q ∈ Q, q ∈ resp' → τ_a ≤ bt')) :
    ABDGood v₀ t ((abdProtocol P V v₀ t).doDeliver e s) opTag :=
  abdGood_deliver_same_opTag hg { (s.proc e.dest).state with phase := newPhase } 0 hout
    { rep_actor := le_rfl
      base_sub := fun _ => Multiset.mem_of_mem_erase
      out_qresp := fun _ _ _ _ hm => nomatch hm
      ps_actor := hps_dest
      next_actor := le_rfl
      p1_actor := hp1_dest
      p2_actor := hp2_dest
      out_wf := fun _ hm => nomatch hm
      rep_val_actor := hg.val_valid.1 e.dest
      phase_val_actor := hphase_val_dest
      p1_actor_prec := hp1_dest_prec }

/-- Preservation of `ABDGood` for any delivery with `resp = none` that leaves `phase` and
`nextReqId` at `e.dest` unchanged (stale messages and replica `.query` / `.store` handlers). -/
private lemma abdGood_deliver_keep_phase {v₀ : V} {t : ℕ}
    {s : State P (ABDState P V) (ABDMsg P V) V} {opTag : ℕ → Option (Tag P)}
    (hg : ABDGood v₀ t s opTag) {e : Envelope P (ABDMsg P V)}
    (nextSt : ABDState P V) (outMsgs : Multiset (P × ABDMsg P V))
    (hout : (abdProtocol P V v₀ t).onRecv e.dest (s.proc e.dest).state e.src e.body =
      ⟨nextSt, outMsgs, none⟩)
    (hphase_eq : nextSt.phase = (s.proc e.dest).state.phase)
    (hnext_eq : nextSt.nextReqId = (s.proc e.dest).state.nextReqId)
    (hout_wf : ∀ pm ∈ outMsgs, MsgWF v₀
      ⟨s.msgs.erase e + outMsgs.map (tagSender e.dest),
        Function.update s.proc e.dest ⟨nextSt, (s.proc e.dest).pending⟩, s.history, s.step + 1⟩
      opTag e.dest pm.1 pm.2)
    (hout_qresp : ∀ d rId rt rv,
      (d, .queryResp rId rt rv) ∈ outMsgs → (s.proc e.dest).state.repTag ≤ rt)
    (hrep_val_dest : TagValidVal v₀ s.history opTag nextSt.repTag nextSt.repVal) :
    ABDGood v₀ t ((abdProtocol P V v₀ t).doDeliver e s) opTag :=
  abdGood_deliver_same_opTag hg nextSt outMsgs hout
    { rep_actor := repTag_le_of_onRecv_eq hout
      base_sub := fun _ => Multiset.mem_of_mem_erase
      out_qresp := hout_qresp
      ps_actor := hnext_eq.symm ▸ hphase_eq.symm ▸ procSync_transport le_rfl le_rfl
        (update_proc_repTag_le s.proc (repTag_le_of_onRecv_eq hout))
        (fun _ _ _ hc => ⟨hc, rfl, rfl, rfl, id⟩) (hg.proc_sync e.dest)
      next_actor := hnext_eq.symm.le
      p1_actor := fun _ _ hp1 knd resp bt bv hph => hp1 knd resp bt bv (hphase_eq.symm.trans hph)
      p2_actor := fun _ _ _ _ _ _ acks hph => ⟨acks, hphase_eq.symm.trans hph⟩
      out_wf := hout_wf
      rep_val_actor := hrep_val_dest
      phase_val_actor := hphase_eq ▸ hg.val_valid.2.1 e.dest
      p1_actor_prec := fun _ _ _ _ _ _ hp1 hp2 _ _ hpr hτ =>
        prec_phase1_step_of_old hg (fun _ => Multiset.mem_of_mem_erase) hout_qresp
          hp1 (hphase_eq.symm.trans hp2) hpr hτ }

/-- Helper for a message delivery that leaves local states, `pending`, and `history` unchanged and
emits zero messages (stale or out-of-phase messages). -/
private lemma abdGood_deliver_noop {v₀ : V} {t : ℕ}
    {s : State P (ABDState P V) (ABDMsg P V) V} {opTag : ℕ → Option (Tag P)}
    (hg : ABDGood v₀ t s opTag) {e : Envelope P (ABDMsg P V)}
    (hnoop : abdOnRecv t e.dest (s.proc e.dest).state e.src e.body =
      ⟨(s.proc e.dest).state, 0, none⟩) :
    ABDGood v₀ t ((abdProtocol P V v₀ t).doDeliver e s) opTag :=
  abdGood_deliver_keep_phase hg (s.proc e.dest).state 0 hnoop rfl rfl (fun _ hm => nomatch hm)
    (fun _ _ _ _ hm => nomatch hm) (hg.val_valid.1 e.dest)

/-- Helper preserving `ABDGood` when a replica handles `.query` or `.store`. -/
private lemma abdGood_deliver_replica {v₀ : V} {t : ℕ}
    {s : State P (ABDState P V) (ABDMsg P V) V} {opTag : ℕ → Option (Tag P)}
    (hg : ABDGood v₀ t s opTag) {e : Envelope P (ABDMsg P V)} (he : e ∈ s.msgs)
    (hrep : (∃ reqId, e.body = .query reqId) ∨ (∃ reqId τ v, e.body = .store reqId τ v)) :
    ABDGood v₀ t ((abdProtocol P V v₀ t).doDeliver e s) opTag := by
  have he_wf := hg.msg_wf e he
  rcases hrep with ⟨reqId, hb⟩ | ⟨reqId, inTag, inVal, hb⟩
  · rw [hb] at he_wf
    dsimp only [MsgWF] at he_wf
    refine abdGood_deliver_keep_phase hg (s.proc e.dest).state
      {(e.src, .queryResp reqId (s.proc e.dest).state.repTag (s.proc e.dest).state.repVal)}
      (by simp [abdProtocol, hb, abdOnRecv]) rfl rfl ?_ ?_ (hg.val_valid.1 e.dest)
    · intro pm hpm
      rw [Multiset.mem_singleton] at hpm
      subst hpm
      refine ⟨?_, hg.val_valid.1 e.dest⟩
      rcases eq_or_ne e.src e.dest with hs | hs
      · rw [hs]
        simpa [hs] using he_wf
      · simpa [hs] using he_wf
    · intro _ _ _ _ hm
      simp only [Multiset.mem_singleton, Prod.mk.injEq, ABDMsg.queryResp.injEq] at hm
      exact hm.2.2.1 ▸ le_rfl
  · rw [hb] at he_wf
    obtain ⟨hreq, htv, hp1, hp2⟩ := he_wf
    let nextSt := (abdOnRecv t e.dest (s.proc e.dest).state e.src e.body).nextState
    have hph_nr : nextSt.phase = (s.proc e.dest).state.phase ∧
        nextSt.nextReqId = (s.proc e.dest).state.nextReqId := by
      simp only [nextSt, hb, abdOnRecv]
      split_ifs <;> exact ⟨rfl, rfl⟩
    have hsrc :
        let st' := (Function.update s.proc e.dest
          ⟨nextSt, (s.proc e.dest).pending⟩ e.src).state
        st'.phase = (s.proc e.src).state.phase ∧
          st'.nextReqId = (s.proc e.src).state.nextReqId := by
      dsimp only
      rcases eq_or_ne e.src e.dest with hs | hs
      · rw [hs, Function.update_self]
        exact hph_nr
      · simp [hs]
    refine abdGood_deliver_keep_phase hg nextSt {(e.src, .ack reqId)}
      (by simp [abdProtocol, hb, abdOnRecv, nextSt]) hph_nr.1 hph_nr.2 ?_
      (fun _ _ _ _ hm => by simp at hm) ?_
    · intro pm hpm
      rw [Multiset.mem_singleton] at hpm
      subst hpm
      refine ⟨hsrc.2.symm ▸ hreq,
        fun knd resp bt bv hph => hp1 knd resp bt bv (hsrc.1.symm.trans hph),
        fun knd cTag cVal acks hph => ?_⟩
      obtain ⟨hcT, _⟩ := hp2 knd cTag cVal acks (hsrc.1.symm.trans hph)
      simp only [Function.update_self, nextSt, hb]
      exact hcT ▸ abdOnRecv_store_le_repTag t e.dest (s.proc e.dest).state e.src reqId inTag inVal
    · simp only [nextSt, hb, abdOnRecv]
      split_ifs
      · exact htv
      · exact hg.val_valid.1 e.dest

omit [DecidableEq V] in
private lemma abdGood_invoke {v₀ : V} {t : ℕ} (h2t : 2 * t < Fintype.card P)
    {s : State P (ABDState P V) (ABDMsg P V) V} {opTag : ℕ → Option (Tag P)}
    (hg : ABDGood v₀ t s opTag) {caller : P} (kind : OpKind V)
    (hpend_none : (s.proc caller).pending = none) :
    ABDGood v₀ t ((abdProtocol P V v₀ t).doInvoke caller kind s) opTag := by
  let reqId := (s.proc caller).state.nextReqId
  let nextSt : ABDState P V :=
    { (s.proc caller).state with
      nextReqId := reqId + 1, phase := .phase1 reqId kind ∅ (initTag P) v₀ }
  let outMsgs : Multiset (P × ABDMsg P V) := broadcastAll P (.query reqId)
  rw [(abdProtocol P V v₀ t).doInvoke_of_resp_eq_none (nextSt := nextSt) (outMsgs := outMsgs) rfl]
  let rec' : OpRecord P V := ⟨caller, kind, s.step, .pending⟩
  have hprec_to_new := (abdGood_prec_append hg rec' rfl rfl).2
  refine abdGood_step hg (HistDelta.appendPending hg caller kind hpend_none)
    { rep_actor := le_rfl
      base_sub := fun _ hm => hm
      out_qresp := by simp [outMsgs, broadcastAll]
      ps_actor := ?_
      next_actor := Nat.le_succ _
      p1_actor := fun _ hreq _ _ _ _ _ hph' => by
        simp only [nextSt, ClientPhase.phase1.injEq] at hph'
        exact Nat.lt_irrefl _ (hph'.1 ▸ hreq)
      p2_actor := fun _ _ _ _ _ _ _ h => nomatch h
      out_wf := fun pm hpm => by
        obtain ⟨q, rfl⟩ := by simpa [outMsgs, broadcastAll] using hpm
        simp [MsgWF, nextSt, reqId]
      rep_val_actor := tagValidVal_mono (by simp)
        (fun i hi _ hτ => ⟨by simp [List.getElem_append_left hi], hτ⟩) (hg.val_valid.1 caller)
      phase_val_actor := Or.inl ⟨rfl, rfl⟩
      p1_actor_prec := ?_ }
  · refine ⟨by simp, by simp, by simp, rfl, by simp,
      hg.tag_out s.history.length le_rfl, Nat.lt_succ_self _,
      by simpa using (by omega : 0 < Fintype.card P - t), fun j hj hjne hjc => ?_⟩
    dsimp only at hjne
    have hj_len : j < s.history.length + 1 := by simpa using hj
    have hjl : j < s.history.length := by omega
    rw [List.getElem_append_left hjl] at hjc
    refine (hprec_to_new j).mpr ⟨hjl, ?_⟩
    cases hst : s.history[j].status with
    | doneRead _ _ | doneWrite _ => rfl
    | pending =>
      have hpnd := (hg.hist_wf j hjl).2.2.2.2 hst
      rw [hjc, hpend_none] at hpnd
      cases hpnd
  · intro pend rId knd responses bt bv hp_pend hp_ph a τ_a hprec hτ_a
    simp only [nextSt, Option.some.injEq, ClientPhase.phase1.injEq] at hp_pend hp_ph
    subst hp_pend
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hp_ph
    obtain ⟨hal, hcomp_a⟩ := (hprec_to_new a).mp hprec
    obtain ⟨Q, hQcard, hQtag⟩ := hg.completed_quorum a hal τ_a hcomp_a hτ_a
    refine ⟨Q, hQcard, hQtag, fun q _ rTag rVal hmem => ?_, fun _ _ hm => nomatch hm⟩
    rcases Multiset.mem_add.mp hmem with hold | hnew
    · exact False.elim (Nat.lt_irrefl _ (hg.msg_wf _ hold).1)
    · obtain ⟨_, ⟨⟩⟩ := mem_map_tagSender_broadcastAll.mp hnew

/-- Phase-1 quorum transition (`.phase1 → .phase2`): assigns `chosenTag` at `pend.opId`, checks
write-tag freshness across same-caller writes, and converts `prec_phase1` into `prec_tag` via
`quorum_inter_nonempty`. -/
private lemma abdGood_phase1_to_phase2 {v₀ : V} {t : ℕ}
    (h2t : 2 * t < Fintype.card P) {s : State P (ABDState P V) (ABDMsg P V) V}
    {opTag : ℕ → Option (Tag P)} (hg : ABDGood v₀ t s opTag)
    {e : Envelope P (ABDMsg P V)} {rId : ℕ} {rTag : Tag P} {rVal : V}
    (hb : e.body = .queryResp rId rTag rVal)
    {pend : PendingOp V} (hp_dest : (s.proc e.dest).pending = some pend)
    {kind : OpKind V} {responses : Finset P} {bestTag : Tag P} {bestVal : V}
    (hph_dest : (s.proc e.dest).state.phase = .phase1 rId kind responses bestTag bestVal)
    (hquorum : Fintype.card P - t ≤ (insert e.src responses).card)
    (hbestVal' : TagValidVal v₀ s.history opTag
      (if bestTag < rTag then rTag else bestTag)
      (if bestTag < rTag then rVal else bestVal))
    (hresp'_le : ∀ {Q : Finset P} {τ_a : Tag P},
      (∀ q ∈ Q, ∀ rt rv, ⟨q, e.dest, .queryResp rId rt rv⟩ ∈ s.msgs → τ_a ≤ rt) →
      (∀ q ∈ Q, q ∈ responses → τ_a ≤ bestTag) →
      ∀ q ∈ Q, q ∈ insert e.src responses →
        τ_a ≤ (if bestTag < rTag then rTag else bestTag)) :
    ∃ opTag', ABDGood v₀ t ((abdProtocol P V v₀ t).doDeliver e s) opTag' := by
  have hps_dest := hg.proc_sync e.dest
  rw [hph_dest, hp_dest] at hps_dest
  obtain ⟨hi_pend, hc_pend, hk_pend, hpk_pend, hst_pend, htag_pend, hreq_lt, _,
    hprev_pend⟩ := hps_dest
  let bestTag' := if bestTag < rTag then rTag else bestTag
  let bestVal' := if bestTag < rTag then rVal else bestVal
  let cv := phase2Choice e.dest kind bestTag' bestVal'
  let chosenTag := cv.1
  let chosenVal := cv.2
  let opTag' := Function.update opTag pend.opId (some chosenTag)
  let nextSt : ABDState P V :=
    { (s.proc e.dest).state with phase := .phase2 rId kind chosenTag chosenVal ∅ }
  let outMsgs : Multiset (P × ABDMsg P V) := broadcastAll P (.store rId chosenTag chosenVal)
  have hout : (abdProtocol P V v₀ t).onRecv e.dest (s.proc e.dest).state e.src e.body =
      ⟨nextSt, outMsgs, none⟩ := by
    cases kind <;> simp only [abdProtocol, hb, abdOnRecv, hph_dest, ↓reduceIte, hquorum,
      bestTag', bestVal', cv, phase2Choice, chosenTag, chosenVal, nextSt, outMsgs]
  have heq_pend_of_new : ∀ {i τ}, opTag i = none → opTag' i = some τ →
      i = pend.opId ∧ τ = chosenTag := fun {i _} h0 h1 => by
    by_cases hip : i = pend.opId
    · subst hip
      simp only [opTag', Function.update_self, Option.some.injEq] at h1
      exact ⟨rfl, h1.symm⟩
    · simp only [opTag', Function.update_of_ne hip, h0] at h1
      cases h1
  have hprec_all_a : ∀ a τ_a, prec s.history a pend.opId → opTag a = some τ_a → τ_a ≤ bestTag' := by
    intro a τ_a hprec hτ_a
    obtain ⟨Q, hQcard, _, hQmsg, hQresp⟩ := hg.prec_phase1 e.dest pend rId kind responses
      bestTag bestVal hp_dest hph_dest a τ_a hprec hτ_a
    obtain ⟨hqQ, hqR'⟩ := Finset.mem_inter.mp (quorum_inter_nonempty h2t hQcard hquorum).choose_spec
    exact hresp'_le hQmsg hQresp _ hqQ hqR'
  have hhd : HistDelta hg e.dest (s.proc e.dest).pending s.history opTag' :=
    HistDelta.updateTag hg e.dest pend hi_pend hc_pend hst_pend htag_pend chosenTag
      (fun i _ v τ h0 h1 hk => by
        obtain ⟨rfl, rfl⟩ := heq_pend_of_new h0 h1
        have hc_eq : chosenTag = nextWriteTag bestTag'.seq e.dest := by
          simp [chosenTag, cv, phase2Choice, hk_pend.symm.trans hk]
        refine ⟨⟨bestTag'.seq, hc_pend ▸ hc_eq⟩, fun k hk_lt vk hkw hτk => ?_,
          fun _ _ _ hj0 hj1 => (heq_pend_of_new hj0 hj1).1⟩
        have hkne : k ≠ pend.opId := fun heq => by
          subst heq
          rw [htag_pend] at hτk
          cases hτk
        obtain ⟨seq_k, hτk_eq⟩ := hg.write_unique.1 k hk_lt vk chosenTag hkw hτk
        have hwriter := congrArg Tag.writer (hτk_eq.symm.trans hc_eq)
        simp only [nextWriteTag_writer, WithBot.coe_inj] at hwriter
        exact lt_irrefl chosenTag (hc_eq ▸ lt_nextWriteTag_of_seq_le
          (seq_le_of_le (hprec_all_a k chosenTag (hprev_pend k hk_lt hkne hwriter) hτk)) e.dest))
      (fun a b _ _ _ hpr hτ_a hb0 hb1 => by
        obtain ⟨rfl, rfl⟩ := heq_pend_of_new hb0 hb1
        have hle := hprec_all_a a _ hpr hτ_a
        rw [hk_pend]
        cases kind
        · exact hle
        · exact lt_nextWriteTag_of_seq_le (seq_le_of_le hle) e.dest)
  have hchosen_valid : TagValidVal v₀ s.history opTag' chosenTag chosenVal := by
    cases kind with
    | read => exact tagValidVal_mono le_rfl hhd.tv_pres hbestVal'
    | write _ => exact Or.inr ⟨pend.opId, hi_pend, hk_pend, Function.update_self ..⟩
  rw [(abdProtocol P V v₀ t).doDeliver_of_resp_eq_none hout]
  refine ⟨opTag', abdGood_step hg hhd
    { rep_actor := repTag_le_of_onRecv_eq hout
      base_sub := fun _ => Multiset.mem_of_mem_erase
      out_qresp := by simp [outMsgs, broadcastAll]
      ps_actor := by
        rw [hp_dest]
        exact ⟨hi_pend, hc_pend, hk_pend, hpk_pend, hst_pend, Function.update_self .., hreq_lt,
          by simpa using (by omega : 0 < Fintype.card P - t),
          fun _ hm => False.elim (Finset.notMem_empty _ hm), hprev_pend⟩
      next_actor := le_rfl
      p1_actor := fun _ _ _ _ _ _ _ h => nomatch h
      p2_actor := fun _ _ hp1 _ _ _ _ hph' =>
        False.elim (hp1 kind responses bestTag bestVal ((ClientPhase.phase2.inj hph').1 ▸ hph_dest))
      out_wf := fun pm hpm => by
        obtain ⟨q, rfl⟩ := by simpa [outMsgs, broadcastAll] using hpm
        dsimp only [MsgWF, nextSt]
        rw [Function.update_self]
        refine ⟨hreq_lt, hchosen_valid, (fun _ _ _ _ h => nomatch h), fun _ _ _ _ hph => ?_⟩
        injection hph with _ _ hcT hcV _
        exact ⟨hcT, hcV⟩
      rep_val_actor := tagValidVal_mono le_rfl hhd.tv_pres (hg.val_valid.1 e.dest)
      phase_val_actor := hchosen_valid
      p1_actor_prec := fun _ _ _ _ _ _ _ h => nomatch h }⟩

/-- Helper preserving `ABDGood` when a client receives `.queryResp`. -/
private lemma abdGood_deliver_queryResp {v₀ : V} {t : ℕ}
    (h2t : 2 * t < Fintype.card P) {s : State P (ABDState P V) (ABDMsg P V) V}
    {opTag : ℕ → Option (Tag P)} (hg : ABDGood v₀ t s opTag)
    {e : Envelope P (ABDMsg P V)} (he : e ∈ s.msgs) {rId : ℕ} {rTag : Tag P} {rVal : V}
    (hb : e.body = .queryResp rId rTag rVal) :
    ∃ opTag', ABDGood v₀ t ((abdProtocol P V v₀ t).doDeliver e s) opTag' := by
  have he_wf := hg.msg_wf e he
  rw [hb] at he_wf
  cases hph_dest : (s.proc e.dest).state.phase with
  | idle | phase2 _ _ _ _ _ =>
    exact ⟨opTag, abdGood_deliver_noop hg (by simp [hb, abdOnRecv, hph_dest])⟩
  | phase1 reqId kind responses bestTag bestVal =>
    by_cases hmatch : rId = reqId
    · subst hmatch
      obtain ⟨pend, hp_dest⟩ := hg.pending_of_phase_ne_idle e.dest (by simp [hph_dest])
      let responses' := insert e.src responses
      let bestTag' := if bestTag < rTag then rTag else bestTag
      let bestVal' := if bestTag < rTag then rVal else bestVal
      have hbestVal' : TagValidVal v₀ s.history opTag bestTag' bestVal' := by
        dsimp only [bestTag', bestVal']
        split_ifs
        · exact he_wf.2
        · have hv := hg.val_valid.2.1 e.dest
          rwa [hph_dest] at hv
      have hresp'_le : ∀ {Q : Finset P} {τ_a : Tag P},
          (∀ q ∈ Q, ∀ rt rv, ⟨q, e.dest, .queryResp rId rt rv⟩ ∈ s.msgs → τ_a ≤ rt) →
          (∀ q ∈ Q, q ∈ responses → τ_a ≤ bestTag) →
          ∀ q ∈ Q, q ∈ responses' → τ_a ≤ bestTag' := by
        intro Q τ_a hQm hQresp q hq hqR'
        rcases Finset.mem_insert.mp hqR' with rfl | hqR
        · have he_eq : (⟨e.src, e.dest, .queryResp rId rTag rVal⟩ :
              Envelope P (ABDMsg P V)) = e := by ext <;> simp [hb]
          refine (hQm e.src hq rTag rVal (he_eq ▸ he)).trans ?_
          dsimp only [bestTag']
          split_ifs with h
          · exact le_rfl
          · exact le_of_not_gt h
        · refine (hQresp q hq hqR).trans ?_
          dsimp only [bestTag']
          split_ifs with h
          · exact le_of_lt h
          · exact le_rfl
      by_cases hquorum : Fintype.card P - t ≤ responses'.card
      · exact abdGood_phase1_to_phase2 h2t hg hb hp_dest hph_dest hquorum hbestVal' hresp'_le
      · have hps_dest := hg.proc_sync e.dest
        rw [hph_dest, hp_dest] at hps_dest
        obtain ⟨hi_pend, hc_pend, hk_pend, hpk_pend, hst_pend, htag_pend, hreq_lt, _,
          hprev_pend⟩ := hps_dest
        refine ⟨opTag, abdGood_deliver_phase_update hg
          (.phase1 rId kind responses' bestTag' bestVal')
          (by simp [abdProtocol, hb, abdOnRecv, hph_dest, responses', bestTag', bestVal', hquorum])
          ?_ ?_ (fun _ _ _ _ _ _ _ h => nomatch h) hbestVal' ?_⟩
        · rw [hp_dest]
          exact ⟨hi_pend, hc_pend, hk_pend, hpk_pend, hst_pend, htag_pend, hreq_lt,
            Nat.lt_of_not_le hquorum, hprev_pend⟩
        · intro _ _ hp1 _ _ _ _ hph'
          simp only [ClientPhase.phase1.injEq] at hph'
          exact hp1 kind responses bestTag bestVal (hph'.1 ▸ hph_dest)
        · intro pnd reqId' knd resp' bt' bv' hp1 hp2 a τ_a hpr hτ_a
          rw [hp_dest, Option.some.injEq] at hp1
          subst hp1
          simp only [ClientPhase.phase1.injEq] at hp2
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hp2
          obtain ⟨Q, hQc, hQr, hQm, hQresp⟩ := hg.prec_phase1 e.dest pend rId kind responses
            bestTag bestVal hp_dest hph_dest a τ_a hpr hτ_a
          exact ⟨Q, hQc, hQr,
            fun q hq rt rv hm => hQm q hq rt rv (Multiset.mem_of_mem_erase (by simpa using hm)),
            hresp'_le hQm hQresp⟩
    · exact ⟨opTag, abdGood_deliver_noop hg (by simp [hb, abdOnRecv, hph_dest, hmatch])⟩

/-- Phase-2 quorum completion (`.phase2 → .idle`): marks `pend.opId` completed in `history`,
records its acknowledged replica quorum in `completed_quorum`, and resets `e.dest` to `.idle`. -/
private lemma abdGood_phase2_complete {v₀ : V} {t : ℕ}
    {s : State P (ABDState P V) (ABDMsg P V) V} {opTag : ℕ → Option (Tag P)}
    (hg : ABDGood v₀ t s opTag) {e : Envelope P (ABDMsg P V)} {rId : ℕ}
    (hb : e.body = .ack rId)
    {pend : PendingOp V} (hp_dest : (s.proc e.dest).pending = some pend)
    {kind : OpKind V} {chosenTag : Tag P} {chosenVal : V} {acks : Finset P}
    (hph_dest : (s.proc e.dest).state.phase = .phase2 rId kind chosenTag chosenVal acks)
    (hquorum : Fintype.card P - t ≤ (insert e.src acks).card)
    (hacks'_le : ∀ q ∈ insert e.src acks, chosenTag ≤ (s.proc q).state.repTag)
    (hchosen_valid : TagValidVal v₀ s.history opTag chosenTag chosenVal) :
    ABDGood v₀ t ((abdProtocol P V v₀ t).doDeliver e s) opTag := by
  have hps_dest := hg.proc_sync e.dest
  rw [hph_dest, hp_dest] at hps_dest
  obtain ⟨hi_pend, hc_pend, hk_pend, hpk_pend, hst_pend, htag_pend, _, _, _, _⟩ := hps_dest
  let outResp := match kind with
    | .read => OpResp.readRet chosenVal
    | .write _ => OpResp.writeAck
  let stDone := match kind with
    | .read => OpStatus.doneRead s.step chosenVal
    | .write _ => .doneWrite s.step
  let nextSt : ABDState P V := { (s.proc e.dest).state with phase := .idle }
  have hmatch_comp : matchCompletion pend.kind (some outResp) s.step = some stDone := by
    rw [hpk_pend]
    cases kind <;> rfl
  have hout_step : (abdProtocol P V v₀ t).onRecv e.dest (s.proc e.dest).state e.src e.body =
      ⟨nextSt, 0, some outResp⟩ := by
    cases kind <;> simp [abdProtocol, hb, abdOnRecv, hph_dest, hquorum, outResp, nextSt]
  rw [(abdProtocol P V v₀ t).doDeliver_of_complete hout_step hp_dest hmatch_comp hi_pend]
  set hist' := s.history.set pend.opId { s.history[pend.opId] with status := stDone }
  have hlen_eq : hist'.length = s.history.length := List.length_set
  have htv_pres : ∀ (j : ℕ) (hj : j < s.history.length) τ, opTag j = some τ →
      (hist'[j]'(hlen_eq.symm ▸ hj)).kind = s.history[j].kind ∧ opTag j = some τ := by
    intro j _ _ hτ'
    refine ⟨?_, hτ'⟩
    by_cases hjp : j = pend.opId
    · subst hjp
      simp [hist']
    · simp [hist', List.getElem_set_ne (Ne.symm hjp)]
  have hhd : HistDelta hg e.dest none hist' opTag :=
    HistDelta.complete hg e.dest pend hp_dest hi_pend hc_pend (hk_pend.trans hpk_pend.symm)
      hst_pend htag_pend outResp stDone hmatch_comp
      (by cases kind <;> rfl) (by cases kind <;> simp [stDone])
      (fun stp r hst => by
        dsimp only [stDone] at hst
        cases kind with
        | write _ => cases hst
        | read =>
          injection hst with _ hr_eq
          subst hr_eq
          exact tagValidVal_mono hlen_eq.symm.le htv_pres hchosen_valid)
      ⟨insert e.src acks, hquorum, hacks'_le⟩
  exact abdGood_step hg hhd
    { rep_actor := le_rfl
      base_sub := fun _ => Multiset.mem_of_mem_erase
      out_qresp := fun _ _ _ _ hm => nomatch hm
      ps_actor := trivial
      next_actor := le_rfl
      p1_actor := fun _ _ _ _ _ _ _ h => nomatch h
      p2_actor := fun _ _ _ _ _ _ _ h => nomatch h
      out_wf := fun _ hm => nomatch hm
      rep_val_actor := tagValidVal_mono hlen_eq.symm.le htv_pres (hg.val_valid.1 e.dest)
      phase_val_actor := trivial
      p1_actor_prec := fun _ _ _ _ _ _ _ h => nomatch h }

/-- Helper preserving `ABDGood` when a client receives `.ack`. -/
private lemma abdGood_deliver_ack {v₀ : V} {t : ℕ}
    {s : State P (ABDState P V) (ABDMsg P V) V} {opTag : ℕ → Option (Tag P)}
    (hg : ABDGood v₀ t s opTag) {e : Envelope P (ABDMsg P V)} (he : e ∈ s.msgs)
    {rId : ℕ} (hb : e.body = .ack rId) :
    ABDGood v₀ t ((abdProtocol P V v₀ t).doDeliver e s) opTag := by
  cases hph_dest : (s.proc e.dest).state.phase with
  | idle | phase1 _ _ _ _ _ =>
    exact abdGood_deliver_noop hg (by simp [hb, abdOnRecv, hph_dest])
  | phase2 reqId kind chosenTag chosenVal acks =>
    by_cases hmatch : rId = reqId
    · subst hmatch
      obtain ⟨pend, hp_dest⟩ := hg.pending_of_phase_ne_idle e.dest (by simp [hph_dest])
      have hps_dest := hg.proc_sync e.dest
      rw [hph_dest, hp_dest] at hps_dest
      obtain ⟨hi_pend, hc_pend, hk_pend, hpk_pend, hst_pend, htag_pend, hreq_lt, _,
        hacks_le, hprev_pend⟩ := hps_dest
      have he_wf := hg.msg_wf e he
      rw [hb] at he_wf
      let acks' := insert e.src acks
      have hacks'_le : ∀ q ∈ acks', chosenTag ≤ (s.proc q).state.repTag := fun q hq =>
        (Finset.mem_insert.mp hq).elim
          (fun h => h ▸ he_wf.2.2 kind chosenTag chosenVal acks hph_dest) (hacks_le q)
      have hchosen_valid : TagValidVal v₀ s.history opTag chosenTag chosenVal := by
        have hv := hg.val_valid.2.1 e.dest
        rwa [hph_dest] at hv
      by_cases hquorum : Fintype.card P - t ≤ acks'.card
      · exact abdGood_phase2_complete hg hb hp_dest hph_dest hquorum hacks'_le hchosen_valid
      · refine abdGood_deliver_phase_update hg
          (.phase2 rId kind chosenTag chosenVal acks')
          (by simp [abdProtocol, hb, abdOnRecv, hph_dest, acks', hquorum])
          ?_ (fun _ _ _ _ _ _ _ h => nomatch h) ?_ hchosen_valid
          (fun _ _ _ _ _ _ _ h => nomatch h)
        · rw [hp_dest]
          exact ⟨hi_pend, hc_pend, hk_pend, hpk_pend, hst_pend, htag_pend, hreq_lt,
            Nat.lt_of_not_le hquorum,
            fun q hq => (hacks'_le q hq).trans
              (update_proc_repTag_le s.proc
                (nextSt := { (s.proc e.dest).state with
                  phase := .phase2 rId kind chosenTag chosenVal acks' })
                (newPend := some pend) le_rfl q),
            hprev_pend⟩
        · intro _ _ _ _ _ _ _ hph'
          simp only [ClientPhase.phase2.injEq] at hph'
          obtain ⟨rfl, rfl, rfl, rfl, _⟩ := hph'
          exact ⟨acks, hph_dest⟩
    · exact abdGood_deliver_noop hg (by simp [hb, abdOnRecv, hph_dest, hmatch])

/-- Every reachable state of `abdProtocol P V v₀ t` satisfies `ABDGood` for some tag map `opTag`
when `2 * t < Fintype.card P`. -/
theorem reachable_abdGood {v₀ : V} {t : ℕ} (h2t : 2 * t < Fintype.card P)
    {s : State P (ABDState P V) (ABDMsg P V) V} (hr : (abdProtocol P V v₀ t).Reachable s) :
    ∃ opTag, ABDGood v₀ t s opTag := by
  obtain ⟨xl, hxl⟩ := hr
  have hinv : (abdProtocol P V v₀ t).lts.TrInv (fun st => ∃ opTag, ABDGood v₀ t st opTag) := by
    rintro u a u' htr ⟨opTag, hg⟩
    cases a with
    | stutter =>
      obtain rfl := htr
      exact ⟨opTag, hg⟩
    | invoke caller kind =>
      obtain ⟨hp, rfl⟩ := htr
      exact ⟨opTag, abdGood_invoke h2t hg kind hp⟩
    | deliver e =>
      obtain ⟨he, rfl⟩ := htr
      cases hb : e.body with
      | query reqId =>
        exact ⟨opTag, abdGood_deliver_replica hg he (Or.inl ⟨reqId, hb⟩)⟩
      | store reqId τ v =>
        exact ⟨opTag, abdGood_deliver_replica hg he (Or.inr ⟨reqId, τ, v, hb⟩)⟩
      | queryResp rId rTag rVal =>
        exact abdGood_deliver_queryResp h2t hg he hb
      | ack rId =>
        exact ⟨opTag, abdGood_deliver_ack hg he hb⟩
  exact LTS.mtrInv_of_trInv hinv _ _ _ hxl ⟨fun _ => none, abdGood_start⟩

end StepProofs

end Cslib.Distributed.ABD
