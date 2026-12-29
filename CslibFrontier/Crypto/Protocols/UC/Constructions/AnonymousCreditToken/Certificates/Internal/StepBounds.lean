/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Constructions.AnonymousCreditToken.Certificates.Internal.StateBounds
public import CslibFrontier.Crypto.Protocols.UC.PPT.RepliesFitPost
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.QueriesSatisfy
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.SuppCases

/-!
# Internal Step-Preservation, Polynomial State Bound, and `fnizk` Bounds for VOLE-ACT

Per-operation `StateBounded` preservation across `voleACTOnInput`, `voleACTOnNet`, and
`routeCorrupt C (hybridWrap (voleACTHybrid cfg n κ C))`, the packaged polynomial encoded-state
invariant `exists_voleACT_state_inv`, the `1`-external-query bounds `voleACTOnInput_extQB` and
`voleACTOnNet_extQB`, and the lightweight `NIZKStateBounded` invariant bounding `fnizk` party-port
replies after at most `B` activations.

Lives under `Cslib.Crypto.Protocols.UC.VOLEACT.Internal` (privately imported by
`Certificates.lean`, not part of the public `VOLEACT` API). Uses no `Prop`-valued structures.

## Main definitions

* `NIZKStateBounded`: step-indexed queue-length and delivered-proof-length invariant on
  `NIZKState n`.

## Main results

* `stateBounded_onInput`, `stateBounded_onNet`, `stateBounded_routedHybrid`: single-activation
  `StateBounded` preservation.
* `exists_voleACT_state_inv`: polynomial encoded-state bound `cS * (κ + rb + B + 1) ^ dS` and
  step-indexed reachable-state invariant for `voleACTHybrid cfg n`.
* `voleACTOnInput_extQB`, `voleACTOnNet_extQB`: at most `1` external `fnizk` party-port query per
  activation (excluding private coin draws).
* `nizkStateBounded_init`, `nizkStateBounded_onInput`, `nizkStateBounded_onBackdoor`: `fnizk`
  invariant preservation and party-port reply-length bound `max (proofBound κ) B + 5`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.VOLEACT.Internal

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open Cslib.Crypto.AnonymousToken Cslib.Crypto.AnonymousToken.Unlinkability
open Turing.MultiTapeTM

/-! ### 1. Lowered `fnizk` reply and sample support helpers -/

private theorem nizk_reply_le {cfg : VOLEACTConfig} {n : ℕ} {certA : AnonCert cfg n}
    {bp : BoundParams} (hbp : BoundParamsOK cfg certA bp)
    {q : Fin (n + 1) × NIZKInput} {out : Option NIZKOutput}
    (h : out ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (nizkPartyPort n)) bp.rb
      (ProbOracleComp.query (spec := partySpec (n + 1) NIZKInput NIZKOutput) q))) :
    ((nizkPartyPort n).reply out).length ≤ bp.rbDec := by
  obtain ⟨u, hu, rfl⟩ :=
    (WordInterface.net (nizkPartyPort n)).exists_word_of_mem_support_lowerWith_query bp.rb q h
  exact hbp.rbDec_le hu

private theorem nizk_proveHandle_le {n m L : ℕ}
    (h : ((nizkPartyPort n).reply (some (.proveHandle m))).length ≤ L) :
    (encNat m).length ≤ L := by
  enc_len [nizkPartyPort, WordPort.party, nizkInputPort, WordPort.ofEquiv, WordPort.ofDecoder,
    nizkOutputEquiv, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk] at h

private theorem nizk_proof_le {n L : ℕ} {π : List Bool}
    (h : ((nizkPartyPort n).reply (some (.proof π))).length ≤ L) : π.length ≤ L := by
  enc_len [nizkPartyPort, WordPort.party, nizkInputPort, WordPort.ofEquiv, WordPort.ofDecoder,
    nizkOutputEquiv, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk] at h

private theorem nizk_verifyHandle_le {n m L : ℕ}
    (h : ((nizkPartyPort n).reply (some (.verifyHandle m))).length ≤ L) :
    (encNat m).length ≤ L := by
  enc_len [nizkPartyPort, WordPort.party, nizkInputPort, WordPort.ofEquiv, WordPort.ofDecoder,
    nizkOutputEquiv, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk] at h

private theorem mem_lowerWith_sample {n : ℕ} {α : Type} {rb : ℕ} {p : ProbComp α} {a : α}
    (h : a ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (nizkPartyPort n)) rb (ProbOracleComp.sample p))) :
    a ∈ p.eval.support := by
  rwa [ProbOracleComp.lowerWith_sample, ProbOracleComp.support_sample] at h

private theorem replaySpent_map_bounded {cfg : VOLEACTConfig} {n : ℕ} {certA : AnonCert cfg n}
    {bp : BoundParams} (hbp : BoundParamsOK cfg certA bp) {k : ℕ} (hk : k ≤ bp.B)
    {s : VOLEACTState n} (hs : StateBounded certA bp k s) (sid : ℕ) (d : IssuerSpendData)
    {rec : SpentRecord} (hrec : srOK bp rec) :
    StateBounded certA bp (k + 1)
      { s with
        anon := anonSendReply cfg d.hAnon
          (encSpendRepWire (spentReplyFor rec d.debit d.changeCom)) s.anon
        issuerSpends := s.issuerSpends.set sid
          (.decided ((spentReplyFor rec d.debit d.changeCom).map Prod.fst)) } := by
  have heq : (spentReplyFor rec d.debit d.changeCom).map Prod.fst =
      (spentReplyFor rec d.debit d.changeCom).elim none (fun p => some p.1) := by
    cases spentReplyFor rec d.debit d.changeCom <;> rfl
  rw [heq]
  exact replaySpent_bounded hbp hk hs sid d hrec

/-! ### 2. `StateBounded` preservation for `voleACTOnInput` -/

/-- `StateBounded` preservation for issuer `spendRefund`. -/
theorem stateBounded_spendRefund {cfg : VOLEACTConfig} {n : ℕ} {certA : AnonCert cfg n}
    {bp : BoundParams} (hbp : BoundParamsOK cfg certA bp) {k : ℕ} (hk : k < bp.B)
    {s : VOLEACTState n} (hs : StateBounded certA bp k s) (sid : ℕ) (r? : Option ℕ)
    {y : PartyOut n}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (nizkPartyPort n)) bp.rb
      ((voleACTOnInput cfg 0 (.spendRefund sid r?)).run s))) :
    StateBounded certA bp (k + 1) y.2 := by
  dsimp only [voleACTOnInput, StateT.run] at hy
  simp only [↓reduceIte] at hy
  rcases hget : s.issuerSpends[sid]? with _ | (_ | _ | d | _) <;> rw [hget] at hy <;>
    try exact hs.succ.of_pure hy
  have hd : isdOK bp d := hs.isp.2 _ (List.mem_of_getElem? hget)
  dsimp only at hy
  cases hfs : s.findSpentRecord d.ctx d.nf with
  | some rec =>
    rw [hfs] at hy
    rw [WordInterface.eq_of_mem_lowerWith_pure hy]
    exact replaySpent_map_bounded hbp hk.le hs sid d (hs.sr.2 rec (List.mem_of_find?_eq_some hfs))
  | none =>
    rw [hfs] at hy
    dsimp only at hy
    by_cases hrej : s.isRejectedSpend d.ctx d.nf d.debit d.changeCom = true
    · simp only [hrej, ↓reduceIte] at hy
      rw [WordInterface.eq_of_mem_lowerWith_pure hy]
      exact rejectSpend_bounded hbp hk.le hs sid hd false
    · simp only [hrej] at hy
      cases r? with
      | none =>
        rw [WordInterface.eq_of_mem_lowerWith_pure hy]
        exact rejectSpend_bounded hbp hk.le hs sid hd true
      | some r =>
        dsimp only at hy
        by_cases hr : r < cfg.maxCredit s.secParam
        · simp only [hr, decide_true, ↓reduceIte] at hy
          cases hsk : s.issuerSK with
          | none =>
            rw [hsk] at hy
            exact hs.succ.of_pure hy
          | some sk =>
            rw [hsk] at hy
            dsimp only at hy
            simp only [← hsk] at hy
            obtain ⟨σ', hσ', hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
            rw [WordInterface.eq_of_mem_lowerWith_pure hret]
            split_ifs
            · have hs0 := hs
              have hd0 := hd
              rcases hs with ⟨hsec, _, _, hskB, _⟩
              rcases hd with ⟨_, _, _, _, hcc⟩
              have hrL := encNat_len_le_of_lt (hsec ▸ hr) hbp.maxLen_le
              have hσL := hbp.sign_le (hskB sk hsk) hcc hrL (mem_lowerWith_sample hσ')
              exact acceptSpend_bounded hbp hk.le hs0 sid hd0
                (hrL.trans bp.maxLen_le_W) (hσL.trans bp.sigB_le_W)
            · exact hs.succ
        · simp only [hr, decide_false, Bool.false_eq_true, ↓reduceIte] at hy
          exact hs.succ.of_pure hy

/-- `StateBounded` preservation for issuer `issueDecide`. -/
theorem stateBounded_issueDecide {cfg : VOLEACTConfig} {n : ℕ} {certA : AnonCert cfg n}
    {bp : BoundParams} (hbp : BoundParamsOK cfg certA bp) {k : ℕ}
    {s : VOLEACTState n} (hs : StateBounded certA bp k s) (idx : ℕ) (acc : Bool)
    {y : PartyOut n}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (nizkPartyPort n)) bp.rb
      ((voleACTOnInput cfg 0 (.issueDecide idx acc)).run s))) :
    StateBounded certA bp (k + 1) y.2 := by
  dsimp only [voleACTOnInput, StateT.run] at hy
  simp only [↓reduceIte] at hy
  rcases hget : s.issuerIssues[idx]? with _ | ⟨_, _, _, _, _, _ | _ | _⟩ <;>
    rw [hget] at hy <;> try exact hs.succ.of_pure hy
  dsimp only at hy
  have hs0 := hs
  rcases hs with ⟨hsec, hck, hpk, hskB, ha, hci, hii, hcs, his, hsn, hw, hsr, hrs⟩
  rcases hii.2 _ (List.mem_of_getElem? hget) with ⟨hrid, hctx, hamt, hcom, _⟩
  cases acc
  · rw [WordInterface.eq_of_mem_lowerWith_pure hy]
    refine ⟨hsec, hck, hpk, hskB, ha.succ, hci.succ, (hii.set ?_).succ,
      hcs.succ, his.succ, hsn.succ, fun j => (hw j).succ, hsr.succ, hrs.succ⟩
    exact ⟨hrid, hctx, hamt, hcom, forall_mem_none⟩
  · cases hsk : s.issuerSK with
    | none =>
      rw [hsk] at hy
      exact hs0.succ.of_pure hy
    | some sk =>
      rw [hsk] at hy
      obtain ⟨σ, hσ, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
      rw [WordInterface.eq_of_mem_lowerWith_pure hret]
      have hσL := hbp.sign_le (hskB sk hsk) hcom
        ((length_encNat_le_self 0).trans (Nat.zero_le _)) (mem_lowerWith_sample hσ)
      refine ⟨hsec, hck, hpk, hsk ▸ hskB, ha.succ, hci.succ, (hii.set ?_).succ,
        hcs.succ, his.succ, hsn.succ, fun j => (hw j).succ, hsr.succ, hrs.succ⟩
      exact ⟨hrid, hctx, hamt, hcom, forall_mem_some (hσL.trans bp.sigB_le_W)⟩

/-- `StateBounded` preservation for client `issueReq`. -/
theorem stateBounded_issueReq {cfg : VOLEACTConfig} {n : ℕ} {certA : AnonCert cfg n}
    {bp : BoundParams} (hbp : BoundParamsOK cfg certA bp) {k : ℕ}
    {i : Fin (n + 1)} (hi : i ≠ 0) (ctx : List Bool) (amt : ℕ)
    (hq : ((actPartyPort n).query (i, .issueReq ctx amt)).length ≤ bp.B)
    {s : VOLEACTState n} (hs : StateBounded certA bp k s) {y : PartyOut n}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (nizkPartyPort n)) bp.rb
      ((voleACTOnInput cfg i (.issueReq ctx amt)).run s))) :
    StateBounded certA bp (k + 1) y.2 := by
  dsimp only [voleACTOnInput, StateT.run] at hy
  simp only [hi, ↓reduceIte] at hy
  split_ifs at hy with hcond
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    rcases hcond with ⟨_, _, hamtLt⟩
    obtain ⟨nf, hnf, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
    obtain ⟨r, hr, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
    obtain ⟨out, hout, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
    rw [WordInterface.eq_of_mem_lowerWith_pure hret]
    rcases out with _ | (hP | _ | _ | _) <;> try exact hs.succ
    have hctxL : ctx.length ≤ bp.B := by
      enc_len [actPartyPort, WordPort.party, actInputPort, actInputEquiv, encACTInSum,
        Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk] at hq
    have hhP := nizk_proveHandle_le (nizk_reply_le hbp hout)
    rcases hs with ⟨hsec, hck, hpk, hskB, ha, hci, hii, hcs, his, hsn, hw, hsr, hrs⟩
    rcases hbp with ⟨_, _, hmaxL, _, _, _, hnfB, hopB, hcomB, _, _, _⟩
    have hamtL := encNat_len_le_of_lt (hsec ▸ hamtLt) hmaxL
    have hnfL := hnfB nf (hsec ▸ mem_lowerWith_sample hnf)
    have hrL := hopB r (hsec ▸ mem_lowerWith_sample hr)
    have hcL := hcomB s.ck nf ctx amt r hck hnfL hctxL hamtL hrL
    rw [← hsec] at hcL
    refine ⟨hsec, hck, hpk, hskB, ha.succ, hci.snoc ?_,
      hii.succ, hcs.succ, his.succ, hsn.succ, fun j => (hw j).succ, hsr.succ, hrs.succ⟩
    dsimp only [ciOK, BoundParams.W, BoundParams.comAll]
    omega
  · exact hs.succ.of_pure hy

/-- `StateBounded` preservation for client `spendReq`. -/
theorem stateBounded_spendReq {cfg : VOLEACTConfig} {n : ℕ} {certA : AnonCert cfg n}
    {bp : BoundParams} (hbp : BoundParamsOK cfg certA bp) {k : ℕ}
    {i : Fin (n + 1)} (hi : i ≠ 0) (nid : ℕ) (ctx : List Bool) (d : ℕ)
    (hq : ((actPartyPort n).query (i, .spendReq nid ctx d)).length ≤ bp.B)
    {s : VOLEACTState n} (hs : StateBounded certA bp k s) {y : PartyOut n}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (nizkPartyPort n)) bp.rb
      ((voleACTOnInput cfg i (.spendReq nid ctx d)).run s))) :
    StateBounded certA bp (k + 1) y.2 := by
  dsimp only [voleACTOnInput, StateT.run] at hy
  simp only [hi, ↓reduceIte] at hy
  split_ifs at hy
  · rcases hpk0 : s.issuerPK with _ | pk <;>
      rcases hf : findVOLEACTNoteIdx (s.wallets i) nid ctx with _ | ⟨old, _⟩ <;>
      simp only [hpk0, hf] at hy <;> try exact hs.succ.of_pure hy
    split_ifs at hy with hcan
    · obtain ⟨nf', hnf, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
      obtain ⟨r', hr, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
      obtain ⟨out, hout, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
      rw [WordInterface.eq_of_mem_lowerWith_pure hret]
      rcases out with _ | (hP | _ | _ | _) <;> try exact hs.succ
      have hqL : (encNat nid).length ≤ bp.B ∧ ctx.length ≤ bp.B := by
        enc_len [actPartyPort, WordPort.party, actInputPort, actInputEquiv, encACTInSum,
          Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk] at hq
      have hhP := nizk_proveHandle_le (nizk_reply_le hbp hout)
      simp only [VOLEACTNote.canSpend, decide_eq_true_eq] at hcan
      rcases hcan with ⟨hdLt, _, _, _, htLt⟩
      rcases hs with ⟨hsec, hck, hpk, hskB, ha, hci, hii, hcs, his, hsn, hw, hsr, hrs⟩
      have hold := (hw i).2 old (List.fst_mem_of_mem_zipIdx (List.mem_of_find?_eq_some hf))
      rcases hbp with ⟨_, _, hmaxL, _, _, _, hnfB, hopB, hcomB, _, _, _⟩
      have hdL := encNat_len_le_of_lt (hsec ▸ hdLt) hmaxL
      have htL := encNat_len_le_of_lt (hsec ▸ htLt) hmaxL
      have hnfL := hnfB nf' (hsec ▸ mem_lowerWith_sample hnf)
      have hrL := hopB r' (hsec ▸ mem_lowerWith_sample hr)
      have hcL := hcomB s.ck nf' ctx (old.balance - d) r' hck hnfL hqL.2 htL hrL
      rw [← hsec] at hcL
      refine ⟨hsec, hck, hpk0 ▸ hpk, hskB, ha.succ, hci.succ, hii.succ, hcs.snoc ?_,
        his.succ, hsn.succ, fun j => (hw j).succ, hsr.succ, hrs.succ⟩
      dsimp only [csOK, noteOK, BoundParams.W, BoundParams.comAll] at hold ⊢
      omega
    · exact hs.succ.of_pure hy
  · exact hs.succ.of_pure hy

/-- `StateBounded` preservation for `voleACTOnInput`. -/
theorem stateBounded_onInput {cfg : VOLEACTConfig} {n : ℕ} {certA : AnonCert cfg n}
    {bp : BoundParams} (hbp : BoundParamsOK cfg certA bp) {k : ℕ} (hk : k < bp.B)
    (i : Fin (n + 1)) (x : ACTInput) (hq : ((actPartyPort n).query (i, x)).length ≤ bp.B)
    {s : VOLEACTState n} (hs : StateBounded certA bp k s) {y : PartyOut n}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (nizkPartyPort n)) bp.rb ((voleACTOnInput cfg i x).run s))) :
    StateBounded certA bp (k + 1) y.2 := by
  by_cases hi : i = 0
  · subst hi
    cases x with
    | spendRefund sid r? => exact stateBounded_spendRefund hbp hk hs sid r? hy
    | issueDecide idx acc => exact stateBounded_issueDecide hbp hs idx acc hy
    | _ =>
      simp only [voleACTOnInput, StateT.run, ↓reduceIte] at hy
      exact hs.succ.of_pure hy
  · cases x with
    | issueReq ctx amt => exact stateBounded_issueReq hbp hi ctx amt hq hs hy
    | spendReq nid ctx d => exact stateBounded_spendReq hbp hi nid ctx d hq hs hy
    | _ =>
      simp only [voleACTOnInput, StateT.run, hi, ↓reduceIte] at hy
      exact hs.succ.of_pure hy

/-! ### 3. `StateBounded` preservation for `voleACTOnNet` -/

/-- `StateBounded` preservation for `voleACTOnNet` on `.clientSendIssue`. -/
theorem stateBounded_clientSendIssue {cfg : VOLEACTConfig} {n : ℕ} {certA : AnonCert cfg n}
    {bp : BoundParams} (hbp : BoundParamsOK cfg certA bp) {k : ℕ} (rid : ℕ)
    {s : VOLEACTState n} (hs : StateBounded certA bp k s) {y : NetOut n}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (nizkPartyPort n)) bp.rb
      ((voleACTOnNet cfg (.clientSendIssue rid)).run s))) :
    StateBounded certA bp (k + 1) y.2 := by
  dsimp only [voleACTOnNet, StateT.run] at hy
  rcases hget : s.clientIssues[rid]? with _ | ⟨cl, _ | _ | _ | _⟩ <;> rw [hget] at hy <;>
    try exact hs.succ.of_pure hy
  obtain ⟨out, hout, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
  rw [WordInterface.eq_of_mem_lowerWith_pure hret]
  rcases out with _ | (_ | pf | _ | _) <;> try exact hs.succ
  have hpf := (nizk_proof_le (nizk_reply_le hbp hout)).trans bp.rbDec_le_W
  rcases hs with ⟨hsec, hck, hpk, hsk, ha, hci, hii, hcs, his, hsn, hw, hsr, hrs⟩
  rcases hci.2 _ (List.mem_of_getElem? hget) with ⟨_, hctx, hamt, hnf, hop, hcom⟩
  refine ⟨hsec, hck, hpk, hsk, ha.succ, (hci.set ?_).succ,
    hii.succ, hcs.succ, his.succ, hsn.succ, fun j => (hw j).succ, hsr.succ, hrs.succ⟩
  exact ⟨hctx, hamt, hnf, hop, hcom, hpf⟩

/-- `StateBounded` preservation for `voleACTOnNet` on `.deliverIssueReq`. -/
theorem stateBounded_deliverIssueReq {cfg : VOLEACTConfig} {n : ℕ} {certA : AnonCert cfg n}
    {bp : BoundParams} (hbp : BoundParamsOK cfg certA bp) {k : ℕ} (hk : k < bp.B) (rid : ℕ)
    {s : VOLEACTState n} (hs : StateBounded certA bp k s) {y : NetOut n}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (nizkPartyPort n)) bp.rb
      ((voleACTOnNet cfg (.deliverIssueReq rid)).run s))) :
    StateBounded certA bp (k + 1) y.2 := by
  dsimp only [voleACTOnNet, StateT.run] at hy
  split_ifs at hy
  · exact hs.succ.of_pure hy
  · rcases hget : s.clientIssues[rid]? with _ | ⟨cl, _ | _ | _ | _⟩ <;> rw [hget] at hy <;>
      try exact hs.succ.of_pure hy
    obtain ⟨out, hout, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
    rw [WordInterface.eq_of_mem_lowerWith_pure hret]
    rcases out with _ | (_ | _ | hV | _) <;> try exact hs.succ
    have hhV := (nizk_verifyHandle_le (nizk_reply_le hbp hout)).trans bp.rbDec_le_W
    have hlt := (List.getElem?_eq_some_iff.mp hget).1
    rcases hs with ⟨hsec, hck, hpk, hsk, ha, hci, hii, hcs, his, hsn, hw, hsr, hrs⟩
    rcases hci.2 _ (List.mem_of_getElem? hget) with ⟨hctx, hamt, hnf, hop, hcom, _⟩
    have hciL := hci.1
    have hridW : (encNat rid).length ≤ bp.W := bp.encNat_le_W (by omega)
    refine ⟨hsec, hck, hpk, hsk, ha.succ, (hci.set ?_).succ, hii.snoc ?_,
      hcs.succ, his.succ, hsn.succ, fun j => (hw j).succ, hsr.succ, hrs.succ⟩
    · exact ⟨hctx, hamt, hnf, hop, hcom⟩
    · exact ⟨forall_mem_some hridW, hctx, hamt, hcom, hhV⟩

/-- `StateBounded` preservation for `voleACTOnNet` on `.corruptIssueReq`. -/
theorem stateBounded_corruptIssueReq {cfg : VOLEACTConfig} {n : ℕ} {certA : AnonCert cfg n}
    {bp : BoundParams} (hbp : BoundParamsOK cfg certA bp) {k : ℕ}
    (cl : Fin (n + 1)) (ctx : List Bool) (amt : ℕ) (com pf : List Bool)
    (hq : ((actNetPort n).query (.corruptIssueReq cl ctx amt com pf)).length ≤ bp.B)
    {s : VOLEACTState n} (hs : StateBounded certA bp k s) {y : NetOut n}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (nizkPartyPort n)) bp.rb
      ((voleACTOnNet cfg (.corruptIssueReq cl ctx amt com pf)).run s))) :
    StateBounded certA bp (k + 1) y.2 := by
  dsimp only [voleACTOnNet, StateT.run] at hy
  split_ifs at hy with hcond
  · rcases hcond with ⟨_, _, _, _, _, hamtLt⟩
    obtain ⟨out, hout, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
    rw [WordInterface.eq_of_mem_lowerWith_pure hret]
    rcases out with _ | (_ | _ | hV | _) <;> try exact hs.succ
    have hhV := (nizk_verifyHandle_le (nizk_reply_le hbp hout)).trans bp.rbDec_le_W
    have hqL : ctx.length ≤ bp.B ∧ com.length ≤ bp.B := by
      enc_len [actNetPort, WordPort.ofEquiv, WordPort.ofDecoder, actNetQEquiv, encACTNetQSum,
        encIssueReqWire_apply, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
        Equiv.coe_fn_mk] at hq
    rcases hs with ⟨hsec, hck, hpk, hsk, ha, hci, hii, hcs, his, hsn, hw, hsr, hrs⟩
    have hamtL := (encNat_len_le_of_lt (hsec ▸ hamtLt) hbp.maxLen_le).trans bp.maxLen_le_W
    exact ⟨hsec, hck, hpk, hsk, ha.succ, hci.succ,
      hii.snoc ⟨forall_mem_none, hqL.1.trans bp.B_le_W, hamtL, hqL.2.trans bp.B_le_comAll, hhV⟩,
      hcs.succ, his.succ, hsn.succ, fun j => (hw j).succ, hsr.succ, hrs.succ⟩
  · exact hs.succ.of_pure hy

/-- `StateBounded` preservation for `voleACTOnNet` on `.issuerFinishVerifyIssue`. -/
theorem stateBounded_issuerFinishVerifyIssue {cfg : VOLEACTConfig} {n : ℕ} {certA : AnonCert cfg n}
    {bp : BoundParams} {k : ℕ} (idx : ℕ)
    {s : VOLEACTState n} (hs : StateBounded certA bp k s) {y : NetOut n}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (nizkPartyPort n)) bp.rb
      ((voleACTOnNet cfg (.issuerFinishVerifyIssue idx)).run s))) :
    StateBounded certA bp (k + 1) y.2 := by
  dsimp only [voleACTOnNet, StateT.run] at hy
  rcases hget : s.issuerIssues[idx]? with _ | ⟨_, _, _, _, _, _ | _ | _⟩ <;>
    rw [hget] at hy <;> try exact hs.succ.of_pure hy
  dsimp only at hy
  obtain ⟨out, _, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
  rw [WordInterface.eq_of_mem_lowerWith_pure hret]
  rcases out with _ | (_ | _ | _ | (_ | _)) <;> try exact hs.succ
  all_goals
    rcases hs with ⟨hsec, hck, hpk, hsk, ha, hci, hii, hcs, his, hsn, hw, hsr, hrs⟩
    rcases hii.2 _ (List.mem_of_getElem? hget) with ⟨hrid, hctx, hamt, hcom, _⟩
    refine ⟨hsec, hck, hpk, hsk, ha.succ, hci.succ, (hii.set ?_).succ,
      hcs.succ, his.succ, hsn.succ, fun j => (hw j).succ, hsr.succ, hrs.succ⟩
    exact ⟨hrid, hctx, hamt, hcom, by first | trivial | exact forall_mem_none⟩

/-- `StateBounded` preservation for `voleACTOnNet` on `.deliverIssueReply`. -/
theorem stateBounded_deliverIssueReply {cfg : VOLEACTConfig} {n : ℕ} {certA : AnonCert cfg n}
    {bp : BoundParams} {k : ℕ} (hk : k < bp.B) (rid idx : ℕ) (csig? : Option (List Bool))
    (hq : ((actNetPort n).query (.deliverIssueReply rid idx csig?)).length ≤ bp.B)
    {s : VOLEACTState n} (hs : StateBounded certA bp k s) {y : NetOut n}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (nizkPartyPort n)) bp.rb
      ((voleACTOnNet cfg (.deliverIssueReply rid idx csig?)).run s))) :
    StateBounded certA bp (k + 1) y.2 := by
  rw [WordInterface.eq_of_mem_lowerWith_pure hy]
  have hcsig : ∀ σ ∈ csig?, σ.length ≤ bp.W := fun σ hσ => by
    cases hσ
    have hL : σ.length ≤ bp.B := by
      enc_len [actNetPort, WordPort.ofEquiv, WordPort.ofDecoder, actNetQEquiv, encACTNetQSum,
        Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk] at hq
    exact hL.trans bp.B_le_W
  dsimp only
  rcases hget : s.clientIssues[rid]? with _ | ⟨cl, _ | _ | _ | _⟩ <;> try exact hs.succ
  · split_ifs
    · rcases hs.ci.2 _ (List.mem_of_getElem? hget) with ⟨hctx, hamt, hnf, hop, hcom, _⟩
      exact settleClientIssue_bounded hk hs (List.getElem?_eq_some_iff.mp hget).1 cl
        ⟨hctx, hamt, hnf, hop, hcom⟩ hcsig
    · exact hs.succ
  · have he := hs.ci.2 _ (List.mem_of_getElem? hget)
    split_ifs
    · exact settleClientIssue_bounded hk hs (List.getElem?_eq_some_iff.mp hget).1 cl he hcsig
    · rcases hgi : s.issuerIssues[idx]? with _ | ⟨_ | _, _, _, _, _, _ | _ | sig?⟩ <;>
        try exact hs.succ
      dsimp only
      split_ifs
      · rcases hs.ii.2 _ (List.mem_of_getElem? hgi) with ⟨_, _, _, _, hsig⟩
        exact settleClientIssue_bounded hk hs (List.getElem?_eq_some_iff.mp hget).1 cl he hsig
      · exact hs.succ

/-- `StateBounded` preservation for `voleACTOnNet` on `.clientSendSpend`. -/
theorem stateBounded_clientSendSpend {cfg : VOLEACTConfig} {n : ℕ} {certA : AnonCert cfg n}
    {bp : BoundParams} (hbp : BoundParamsOK cfg certA bp) {k : ℕ} (hk : k < bp.B) (sid : ℕ)
    {s : VOLEACTState n} (hs : StateBounded certA bp k s) {y : NetOut n}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (nizkPartyPort n)) bp.rb
      ((voleACTOnNet cfg (.clientSendSpend sid)).run s))) :
    StateBounded certA bp (k + 1) y.2 := by
  dsimp only [voleACTOnNet, StateT.run] at hy
  rcases hget : s.clientSpends[sid]? with
    _ | ⟨cl, ⟨_, _, ctx, d, nf, _, _, _, ncom⟩ | _ | _⟩ <;> rw [hget] at hy <;>
    try exact hs.succ.of_pure hy
  obtain ⟨out, _, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
  rw [WordInterface.eq_of_mem_lowerWith_pure hret]
  rcases out with _ | (_ | pf | _ | _) <;> try exact hs.succ
  rcases hs with ⟨hsec, hck, hpk, hsk, ha, hci, hii, hcs, his, hsn, hw, hsr, hrs⟩
  let reqW := encSpendReqWire ⟨ctx, nf, d, ncom, pf⟩
  have ha' := fanonOnInput_anonBounded hbp hk.le ha cl (.sendReq reqW)
  dsimp only
  rcases hr1 : (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) cl
    (.sendReq reqW) s.anon).1 with _ | (hA | _ | _) <;>
    try exact ⟨hsec, hck, hpk, hsk, ha', hci.succ, hii.succ, hcs.succ, his.succ, hsn.succ,
      fun j => (hw j).succ, hsr.succ, hrs.succ⟩
  have hhA : hA = s.anon.entries.length := by
    dsimp only [fanonOnInput] at hr1
    split_ifs at hr1
    simp only [Option.some.injEq, AnonOutput.handle.injEq] at hr1
    exact hr1.symm
  rcases ha with ⟨_, hal, _⟩
  have hhAW : (encNat hA).length ≤ bp.W := bp.encNat_le_W (by omega)
  rcases hcs.2 _ (List.mem_of_getElem? hget) with ⟨_, hnid, hctx, hd, _, hnnf, hnc, hno, hncom⟩
  refine ⟨hsec, hck, hpk, hsk, ha', hci.succ, hii.succ, (hcs.set ?_).succ,
    his.succ, hsn.succ, fun j => (hw j).succ, hsr.succ, hrs.succ⟩
  exact ⟨hhAW, hnid, hctx, hd, hnnf, hnc, hno, hncom⟩

/-- `StateBounded` preservation for `voleACTOnNet` on `.issuerPollSpend`. -/
theorem stateBounded_issuerPollSpend {cfg : VOLEACTConfig} {n : ℕ} {certA : AnonCert cfg n}
    {bp : BoundParams} (hbp : BoundParamsOK cfg certA bp) {k : ℕ} (hk : k < bp.B)
    {s : VOLEACTState n} (hs : StateBounded certA bp k s) {y : NetOut n}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (nizkPartyPort n)) bp.rb ((voleACTOnNet cfg .issuerPollSpend).run s))) :
    StateBounded certA bp (k + 1) y.2 := by
  dsimp only [voleACTOnNet, StateT.run] at hy
  split_ifs at hy
  · exact hs.succ.of_pure hy
  · cases hpk : s.issuerPK with
    | none =>
      rw [hpk] at hy
      exact hs.succ.of_pure hy
    | some pk =>
      rw [hpk] at hy
      dsimp only at hy
      simp only [← hpk] at hy
      have hp2 : (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0 .pollReq s.anon).2 =
          s.anon := rfl
      rcases hp1 : (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0 .pollReq s.anon).1 with
        _ | (_ | ⟨hA, pl⟩ | _) <;> simp only [hp1, hp2] at hy <;>
        try exact hs.succ.of_pure hy
      rcases hs.anon with ⟨⟨_, hent⟩, hal, _⟩
      have hpoll : hA < s.anon.entries.length ∧ pl.length ≤ bp.reqB := by
        simp only [fanonOnInput, ↓reduceIte, AnonState.nextDeliveredReq, Option.map_eq_some_iff]
          at hp1
        rcases hp1 with ⟨⟨_, _⟩, ⟨⟨e, _⟩, hf, heq1⟩, heq2⟩
        simp only [Prod.mk.injEq, AnonOutput.req.injEq] at heq1 heq2
        have hmem := List.mem_of_find?_eq_some hf
        have hlt := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hmem)).1
        exact ⟨heq2.1 ▸ heq1.1 ▸ hlt,
          heq2.2 ▸ heq1.2 ▸ (hent e (List.fst_mem_of_mem_zipIdx hmem)).1⟩
      have hhAW : (encNat hA).length ≤ bp.W := bp.encNat_le_W (by omega)
      have hrepS : ∀ rw, StateBounded certA bp (k + 1)
          { s with anon := anonSendReply cfg hA rw s.anon,
                   seenAnonHandles := hA :: s.seenAnonHandles } := fun _ => by
        rcases hs with ⟨hsec, hck, hpkB, hskB, ha, hci, hii, hcs, his, hsn, hw, hsr, hrs⟩
        exact ⟨hsec, hck, hpkB, hskB, fanonOnInput_anonBounded hbp hk.le ha 0 _,
          hci.succ, hii.succ, hcs.succ, his.succ, hsn.cons hhAW, fun j => (hw j).succ,
          hsr.succ, hrs.succ⟩
      by_cases hseen : s.seenAnonHandles.contains hA = true <;>
        simp only [hseen, ↓reduceIte] at hy
      · exact hs.succ.of_pure hy
      · set w := spendReqWireDecoder.decode pl
        by_cases hval : encSpendReqWire w = pl ∧ w.ctx.length ≤ cfg.ctxBound s.secParam ∧
            w.debit < cfg.maxCredit s.secParam <;>
          simp only [hval, and_self, decide_true, decide_false, Bool.false_eq_true,
            ↓reduceIte] at hy
        · cases hfs : s.findSpentRecord w.ctx w.nf <;> rw [hfs] at hy <;> dsimp only at hy
          · split_ifs at hy
            · exact (hrepS _).of_pure hy
            · obtain ⟨out, hout, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
              rw [WordInterface.eq_of_mem_lowerWith_pure hret]
              rcases out with _ | (_ | _ | hV | _) <;> try exact hrepS _
              have hhV := nizk_verifyHandle_le (nizk_reply_le hbp hout)
              have hwL : (encSpendReqWire w).length ≤ bp.reqB := hval.1 ▸ hpoll.2
              have hwf : w.ctx.length ≤ bp.reqB ∧ w.nf.length ≤ bp.reqB ∧
                  (encNat w.debit).length ≤ bp.reqB ∧ w.changeCom.length ≤ bp.reqB := by
                enc_len [encSpendReqWire_apply] at hwL
              rcases hs with ⟨hsec, hck, hpkB, hskB, ha, hci, hii, hcs, his, hsn, hw, hsr, hrs⟩
              refine ⟨hsec, hck, hpkB, hskB, ha.succ, hci.succ, hii.succ, hcs.succ,
                his.snoc ?_, hsn.cons hhAW, fun j => (hw j).succ, hsr.succ, hrs.succ⟩
              dsimp only [isOK, isdOK, BoundParams.W, BoundParams.comAll] at hhAW ⊢
              omega
          · exact (hrepS _).of_pure hy
        · exact (hrepS _).of_pure hy

/-- `StateBounded` preservation for `voleACTOnNet` on `.issuerFinishVerifySpend`. -/
theorem stateBounded_issuerFinishVerifySpend {cfg : VOLEACTConfig} {n : ℕ} {certA : AnonCert cfg n}
    {bp : BoundParams} (hbp : BoundParamsOK cfg certA bp) {k : ℕ} (hk : k < bp.B) (sid : ℕ)
    {s : VOLEACTState n} (hs : StateBounded certA bp k s) {y : NetOut n}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (nizkPartyPort n)) bp.rb
      ((voleACTOnNet cfg (.issuerFinishVerifySpend sid)).run s))) :
    StateBounded certA bp (k + 1) y.2 := by
  dsimp only [voleACTOnNet, StateT.run] at hy
  rcases hget : s.issuerSpends[sid]? with _ | (⟨_, d⟩ | _ | _ | _) <;> rw [hget] at hy <;>
    try exact hs.succ.of_pure hy
  obtain ⟨out, _, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
  rw [WordInterface.eq_of_mem_lowerWith_pure hret]
  have hd : isdOK bp d := (hs.isp.2 _ (List.mem_of_getElem? hget)).2
  have hrejS : StateBounded certA bp (k + 1)
      { s with anon := anonSendReply cfg d.hAnon (encSpendRepWire none) s.anon,
               issuerSpends := s.issuerSpends.set sid (.decided none) } := by
    rcases hs with ⟨hsec, hck, hpk, hsk, ha, hci, hii, hcs, his, hsn, hw, hsr, hrs⟩
    exact ⟨hsec, hck, hpk, hsk, fanonOnInput_anonBounded hbp hk.le ha 0 _, hci.succ, hii.succ,
      hcs.succ, (his.set (show isOK bp (.decided none) from forall_mem_none)).succ, hsn.succ,
      fun j => (hw j).succ, hsr.succ, hrs.succ⟩
  rcases out with _ | (_ | _ | _ | (_ | _)) <;> try exact hs.succ
  · exact hrejS
  · dsimp only
    cases hfs : s.findSpentRecord d.ctx d.nf with
    | some rec =>
      exact replaySpent_map_bounded hbp hk.le hs sid d
        (hs.sr.2 rec (List.mem_of_find?_eq_some hfs))
    | none =>
      split_ifs
      · exact hrejS
      all_goals
        rcases hs with ⟨hsec, hck, hpk, hsk, ha, hci, hii, hcs, his, hsn, hw, hsr, hrs⟩
        refine ⟨hsec, hck, hpk, hsk, ha.succ, hci.succ, hii.succ, hcs.succ,
          (his.set ?_).succ, hsn.succ, fun j => (hw j).succ, hsr.succ, hrs.succ⟩
        exact hd

/-- `StateBounded` preservation for `voleACTOnNet` on `.clientFinishSpend`. -/
theorem stateBounded_clientFinishSpend {cfg : VOLEACTConfig} {n : ℕ} {certA : AnonCert cfg n}
    {bp : BoundParams} {k : ℕ} (hk : k < bp.B) (sid : ℕ)
    {s : VOLEACTState n} (hs : StateBounded certA bp k s) {y : NetOut n}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (nizkPartyPort n)) bp.rb
      ((voleACTOnNet cfg (.clientFinishSpend sid)).run s))) :
    StateBounded certA bp (k + 1) y.2 := by
  rw [WordInterface.eq_of_mem_lowerWith_pure hy]
  dsimp only
  rcases hget : s.clientSpends[sid]? with _ | ⟨cl, _ | ⟨hA, _, _, _, _, _, _, _⟩ | _⟩ <;>
    try exact hs.succ
  have hp2 : (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) cl (.pollReply hA) s.anon).2 =
      s.anon := by
    dsimp only [fanonOnInput]
    split_ifs <;> try rfl
    cases s.anon.entries[hA]? with
    | none => rfl
    | some _ =>
      dsimp only
      split_ifs <;> rfl
  dsimp only
  rw [hp2]
  rcases hp1 : (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) cl
    (.pollReply hA) s.anon).1 with _ | (_ | _ | repW) <;> try exact hs.succ
  rcases hs.anon with ⟨⟨_, hent⟩, _, _⟩
  have hrwL : repW.length ≤ bp.repB := by
    dsimp only [fanonOnInput] at hp1
    split_ifs at hp1
    cases hge : s.anon.entries[hA]? with
    | none => simp [hge] at hp1
    | some e =>
      simp only [hge] at hp1
      split_ifs at hp1
      obtain ⟨r0, hr0, heq⟩ := Option.map_eq_some_iff.mp hp1
      cases heq
      exact (hent e (List.mem_of_getElem? hge)).2 repW hr0
  rcases hs.cs.2 _ (List.mem_of_getElem? hget) with ⟨_, _, hctx, _, hnnf, hnc, hno, hncom⟩
  refine settleClientSpend_bounded hk hs (List.getElem?_eq_some_iff.mp hget).1 cl _
    ⟨hctx, hnnf, hnc, hno, hncom⟩ fun r σ hrv => ?_
  split_ifs at hrv with hcan
  rw [hrv] at hcan
  have hL : (encSpendRepWire (some (r, σ))).length ≤ bp.repB := hcan ▸ hrwL
  have hpair : (encNat r).length ≤ bp.repB ∧ σ.length ≤ bp.repB := by
    enc_len [encSpendRepWire] at hL
  exact ⟨hpair.1.trans bp.repB_le_W, hpair.2.trans bp.repB_le_W⟩

/-- `StateBounded` preservation for `voleACTOnNet`. -/
theorem stateBounded_onNet {cfg : VOLEACTConfig} {n : ℕ} {certA : AnonCert cfg n}
    {bp : BoundParams} (hbp : BoundParamsOK cfg certA bp) {k : ℕ} (hk : k < bp.B)
    (q : ACTNetQ n) (hq : ((actNetPort n).query q).length ≤ bp.B)
    {s : VOLEACTState n} (hs : StateBounded certA bp k s) {y : NetOut n}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (nizkPartyPort n)) bp.rb ((voleACTOnNet cfg q).run s))) :
    StateBounded certA bp (k + 1) y.2 := by
  cases q with
  | getParams | readIssueReply _ => exact hs.succ.of_pure hy
  | setCorruptPK pk =>
    rw [WordInterface.eq_of_mem_lowerWith_pure hy]
    dsimp only
    split_ifs
    · have hpkL : pk.length ≤ bp.B := by
        enc_len [actNetPort, WordPort.ofEquiv, WordPort.ofDecoder, actNetQEquiv, encACTNetQSum,
          Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk] at hq
      rcases hs with ⟨hsec, hck, _, hsk, ha, hci, hii, hcs, his, hsn, hw, hsr, hrs⟩
      exact ⟨hsec, hck, forall_mem_some (hpkL.trans bp.B_le_W), hsk, ha.succ, hci.succ, hii.succ,
        hcs.succ, his.succ, hsn.succ, fun j => (hw j).succ, hsr.succ, hrs.succ⟩
    · exact hs.succ
  | clientSendIssue rid => exact stateBounded_clientSendIssue hbp rid hs hy
  | deliverIssueReq rid => exact stateBounded_deliverIssueReq hbp hk rid hs hy
  | corruptIssueReq cl ctx amt com pf =>
    exact stateBounded_corruptIssueReq hbp cl ctx amt com pf hq hs hy
  | issuerFinishVerifyIssue idx => exact stateBounded_issuerFinishVerifyIssue idx hs hy
  | deliverIssueReply rid idx csig? =>
    exact stateBounded_deliverIssueReply hk rid idx csig? hq hs hy
  | clientSendSpend sid => exact stateBounded_clientSendSpend hbp hk sid hs hy
  | issuerPollSpend => exact stateBounded_issuerPollSpend hbp hk hs hy
  | issuerFinishVerifySpend sid => exact stateBounded_issuerFinishVerifySpend hbp hk sid hs hy
  | clientFinishSpend sid => exact stateBounded_clientFinishSpend hk sid hs hy
  | anon qA =>
    rw [WordInterface.eq_of_mem_lowerWith_pure hy]
    rcases hs with ⟨hsec, hck, hpk, hsk, ha, hci, hii, hcs, his, hsn, hw, hsr, hrs⟩
    refine ⟨hsec, hck, hpk, hsk, ?_, hci.succ, hii.succ, hcs.succ, his.succ, hsn.succ,
      fun j => (hw j).succ, hsr.succ, hrs.succ⟩
    rcases qA with ⟨i, x⟩ | b
    · dsimp only [routedPure, routeNet]
      split_ifs
      · exact fanonOnInput_anonBounded hbp hk.le ha i x
      · exact ha.succ
    · have hbL : (anonBackPort.query b).length ≤ bp.B := by
        enc_len [actNetPort, WordPort.ofEquiv, WordPort.ofDecoder, actNetQEquiv, encACTNetQSum,
          anonRoutedNetPort, WordPort.sum, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
          Equiv.coe_fn_mk] at hq
      exact fanonOnBackdoor_anonBounded hbp ha b hbL

/-- `StateBounded` preservation across one lowered activation of
`routeCorrupt C (hybridWrap (voleACTHybrid cfg n bp.κ C))`. -/
theorem stateBounded_routedHybrid {cfg : VOLEACTConfig} {n : ℕ} {certA : AnonCert cfg n}
    {bp : BoundParams} (hbp : BoundParamsOK cfg certA bp) {k : ℕ} (hk : k < bp.B)
    (C : Finset (Fin (n + 1))) {XQ XR : Type} (subNet : WordPort XQ XR)
    (q : (Fin (n + 1) × ACTInput) ⊕
      RoutedNetQ (n + 1) ACTInput (ACTNetQ n ⊕ RoutedNetQ (n + 1) NIZKInput XQ))
    (hq : ((WordInterface.exec (actPartyPort n)
      (Computational.outerNetPort (actPartyPort n) (actNetPort n)
        (nizkPartyPort n) subNet)).request q).length ≤ bp.B)
    {s : VOLEACTState n} (hs : StateBounded certA bp k s) {y}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.exec (nizkPartyPort n) (WordPort.sum (nizkPartyPort n) subNet)) bp.rb
      (((routeCorrupt C (hybridWrap (voleACTHybrid cfg n bp.κ C))).handle q).run s))) :
    StateBounded certA bp (k + 1) y.2 := by
  let subR := WordPort.sum (nizkPartyPort n) subNet
  have hsec : s.secParam = bp.κ := hs.1
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | oq | sq
  · dsimp only [routeCorrupt, hybridWrap, hybridWrapWith, voleACTHybrid] at hy
    split_ifs at hy
    · exact hs.succ.of_pure hy
    · simp only [StateT.run, hsec, ↓reduceIte] at hy
      rw [show WordInterface.exec (nizkPartyPort n) subR =
        WordInterface.protocol (nizkPartyPort n) subR from rfl,
        support_lowerWith_liftParty] at hy
      exact stateBounded_onInput hbp hk i x hq hs hy
  · dsimp only [routeCorrupt, routeNet, hybridWrap, hybridWrapWith, voleACTHybrid] at hy
    split_ifs at hy
    · rw [StateT.run_map, ProbOracleComp.lowerWith_map] at hy
      obtain ⟨z, hz, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
      change z ∈ OracleComp.support (ProbOracleComp.lowerWith
        (WordInterface.protocol (nizkPartyPort n) subR) bp.rb
        (liftParty (if s.secParam = bp.κ then (voleACTOnInput cfg i x).run s
          else pure (none, s)))) at hz
      rw [support_lowerWith_liftParty, ite_eq_left hsec] at hz
      have hq' : ((actPartyPort n).query (i, x)).length ≤ bp.B := by
        enc_len [WordInterface.exec, WordInterface.sum, WordInterface.net,
          Computational.outerNetPort, WordPort.sum, Sum.elim_inr] at hq
      exact stateBounded_onInput hbp hk i x hq' hs hz
    · exact hs.succ.of_pure hy
  · dsimp only [routeCorrupt, routeNet, hybridWrap, hybridWrapWith, voleACTHybrid] at hy
    rw [StateT.run_map, ProbOracleComp.lowerWith_map] at hy
    supp_cases hy with ⟨z, hz, rfl⟩
    change z ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.protocol (nizkPartyPort n) subR) bp.rb (liftParty _)) at hz
    rw [support_lowerWith_liftParty, StateT.run_map, ProbOracleComp.lowerWith_map] at hz
    supp_cases hz with ⟨w, hw, rfl⟩
    simp only [StateT.run, hsec, ↓reduceIte] at hw
    have hq' : ((actNetPort n).query oq).length ≤ bp.B := by
      enc_len [WordInterface.exec, WordInterface.sum, WordInterface.net,
        Computational.outerNetPort, WordPort.sum, Sum.elim_inr] at hq
    exact stateBounded_onNet hbp hk oq hq' hs hw
  · change y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.exec (nizkPartyPort n) subR) bp.rb
      ((fun r => (Sum.inr (Sum.inr r), s)) <$> ProbOracleComp.query (Sum.inr sq))) at hy
    rw [ProbOracleComp.lowerWith_map] at hy
    obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
    exact hs.succ

/-! ### 4. Packaged polynomial state-bound invariant and `1`-query external budget -/

/-- Polynomial family of valid `BoundParams` envelopes indexed by `(κ, rb, B)`, with `W`, `anon0`,
and `anonG` uniformly bounded by a single polynomial in `κ + rb + B`. -/
theorem exists_boundParams_schedule (cfg : VOLEACTConfig) (n : ℕ) (certA : AnonCert cfg n)
    (hnull : IsPPTOn encUnary encBits cfg.nullifierSample)
    (hmax : ComputableInPolyTime cfg.maxCredit encUnary encNat)
    (hreq : ComputableInPolyTime cfg.anonReqBound encUnary encUnary)
    (hrep : ComputableInPolyTime cfg.anonRepBound encUnary encUnary) :
    ∃ (cU dU : ℕ) (mkBP : ℕ → ℕ → ℕ → BoundParams),
      ∀ κ rb B, (mkBP κ rb B).κ = κ ∧ (mkBP κ rb B).rb = rb ∧ (mkBP κ rb B).B = B ∧
        BoundParamsOK cfg certA (mkBP κ rb B) ∧
        (mkBP κ rb B).W + (mkBP κ rb B).anon0 + (mkBP κ rb B).anonG ≤
          cU * (κ + rb + B + 1) ^ dU := by
  obtain ⟨cRb, dRb, hRb⟩ := (nizkPartyPort n).exists_decodeReply_length_bound
  obtain ⟨cCk, dCk, hCk⟩ := cfg.com.keyGen_ppt.length_le
  obtain ⟨cKg, dKg, hKg⟩ := cfg.sig.keyGen_ppt.length_le
  obtain ⟨cNf, dNf, hNf⟩ := hnull.length_le
  obtain ⟨cOp, dOp, hOp⟩ := cfg.com.openSample_ppt.length_le
  obtain ⟨cMx, dMx, hMx⟩ := hmax.polyBounded_length.exists_le
  obtain ⟨cCm, dCm, hCm⟩ := cfg.com.eval_polyTime.polyBounded_length.exists_le
  obtain ⟨cTg, dTg, hTg⟩ := Conservation.computableInPolyTime_wordTag.polyBounded_length.exists_le
  obtain ⟨cSg, dSg, hSg⟩ := cfg.sig.sign_ppt.length_le
  obtain ⟨cA0, dA0, hA0⟩ := (computable_fanonInit certA).polyBounded_length.exists_le
  obtain ⟨cAG, dAG, hAG⟩ := certA.growth_poly.exists_le
  obtain ⟨cRq, dRq, hRq⟩ := hreq.polyBounded_length.exists_le
  obtain ⟨cRp, dRp, hRp⟩ := hrep.polyBounded_length.exists_le
  let p (c d m : ℕ) : ℕ := c * (m + 1) ^ d
  let comU (m : ℕ) := p cCm dCm (6 * m + 2 * p cCk dCk m + 4 * p cNf dNf m +
    2 * p cMx dMx m + p cOp dOp m + 7)
  let cAllU (m : ℕ) := comU m + m + p cRq dRq m
  let sigU (m : ℕ) := p cSg dSg (2 * p cKg dKg m + p cTg dTg (2 * cAllU m + p cMx dMx m + 1) + 1)
  let aGU (m : ℕ) := p cAG dAG (2 * n + 2 * m + p cRq dRq m + p cRp dRp m + 5)
  let raw (m : ℕ) := p cCk dCk m + p cKg dKg m + p cNf dNf m + p cOp dOp m + p cMx dMx m +
    cAllU m + sigU m + p cRb dRb m + 2 * m + p cRq dRq m + p cRp dRp m + 2 + p cA0 dA0 m + aGU m
  have hraw : PolyBounded (fun m : ℕ => m) raw := by growth_poly
  obtain ⟨cU, dU, hcU⟩ := hraw.exists_le
  have hpm : ∀ {c d a b : ℕ}, a ≤ b → p c d a ≤ p c d b := fun h =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) _)
  refine ⟨cU, dU, fun κ rb B => let m := κ + rb + B
    ⟨κ, B, rb, p cRb dRb m, p cCk dCk m, p cKg dKg m, p cNf dNf m, p cOp dOp m, p cMx dMx m,
      comU m, sigU m, cfg.anonReqBound κ, cfg.anonRepBound κ, p cA0 dA0 m, aGU m⟩,
    fun κ rb B => ?_⟩
  dsimp only [BoundParamsOK, BoundParams.W, BoundParams.comAll, BoundParams.anonQB]
  set m := κ + rb + B
  have hκ : κ ≤ m := by omega
  have hreqL : cfg.anonReqBound κ ≤ p cRq dRq m :=
    (by simpa [p] using hRq κ : _ ≤ p cRq dRq κ).trans (hpm hκ)
  have hrepL : cfg.anonRepBound κ ≤ p cRp dRp m :=
    (by simpa [p] using hRp κ : _ ≤ p cRp dRp κ).trans (hpm hκ)
  have hcAll : max (comU m) (max B (cfg.anonReqBound κ)) ≤ cAllU m := by
    dsimp only [cAllU]
    omega
  refine ⟨rfl, rfl, rfl, ⟨rfl, rfl,
    (by simpa [p] using hMx κ : _ ≤ p cMx dMx κ).trans (hpm hκ),
    fun u hu => (hRb rb u hu).trans (hpm (by omega)),
    fun ck h => (by simpa [p] using hCk κ ck h : _ ≤ p cCk dCk κ).trans (hpm hκ),
    fun ks h => ?_,
    fun nf h => (by simpa [p] using hNf κ nf h : _ ≤ p cNf dNf κ).trans (hpm hκ),
    fun r h => (by simpa [p] using hOp κ r h : _ ≤ p cOp dOp κ).trans (hpm hκ),
    fun ck nf ctx bal r h1 h2 h3 h4 h5 => (hCm (κ, ck, encCommitMsg ⟨nf, ctx, bal⟩, r)).trans
      (hpm (by enc_len [encSecWordTriple, encCommitMsg_apply])),
    fun sk c r σ h1 h2 h3 h4 => ?_,
    (by simpa [p] using hA0 κ : _ ≤ p cA0 dA0 κ).trans (hpm hκ),
    fun w hw => (hAG w).trans (hpm (by omega))⟩, ?_⟩
  · have hk := (by simpa [p] using hKg κ ks h : _ ≤ p cKg dKg κ).trans (hpm hκ)
    omega
  · have ht : (Conservation.wordTag c r).length ≤ p cTg dTg (2 * cAllU m + p cMx dMx m + 1) :=
      (hTg (c, r)).trans (hpm (by enc_len [Conservation.encTagPair]))
    exact (hSg (sk, Conservation.wordTag c r) σ h4).trans (hpm (by enc_len))
  · refine le_trans ?_ (hcU m)
    dsimp only [raw]
    omega

/-- Existence of a polynomial encoded-state bound `cS * (κ + rb + B + 1) ^ dS` and step-indexed
reachable-state invariant for `voleACTHybrid cfg n`. -/
theorem exists_voleACT_state_inv (cfg : VOLEACTConfig) (n : ℕ) (certA : AnonCert cfg n)
    (hnull : IsPPTOn encUnary encBits cfg.nullifierSample)
    (hmax : ComputableInPolyTime cfg.maxCredit encUnary encNat)
    (hreq : ComputableInPolyTime cfg.anonReqBound encUnary encUnary)
    (hrep : ComputableInPolyTime cfg.anonRepBound encUnary encUnary) :
    ∃ (cS dS : ℕ) (inv : ℕ → ℕ → ℕ → ℕ → VOLEACTState n → Prop),
      (∀ κ rb B C s, s ∈ (voleACTInit cfg n κ C).eval.support → inv κ rb B 0 s) ∧
      (∀ κ rb B k s, inv κ rb B k s → inv κ rb B (k + 1) s) ∧
      (∀ κ rb B k s, k ≤ B → inv κ rb B k s →
        (encVOLEACTState cfg n certA s).length ≤ cS * (κ + rb + B + 1) ^ dS) ∧
      (∀ κ rb B k C {XQ XR : Type} (subNet : WordPort XQ XR) q s y,
        k < B →
        ((WordInterface.exec (actPartyPort n)
          (Computational.outerNetPort (actPartyPort n) (actNetPort n)
            (nizkPartyPort n) subNet)).request q).length ≤ B →
        inv κ rb B k s →
        y ∈ OracleComp.support (ProbOracleComp.lowerWith
          (WordInterface.exec (nizkPartyPort n) (WordPort.sum (nizkPartyPort n) subNet)) rb
          (((routeCorrupt C (hybridWrap (voleACTHybrid cfg n κ C))).handle q).run s)) →
        inv κ rb B (k + 1) y.2) := by
  obtain ⟨cU, dU, mkBP, hmk⟩ := exists_boundParams_schedule cfg n certA hnull hmax hreq hrep
  let C0 := 16 * n + 4 * Nat.card (Finset (Fin (n + 1))) + 128
  let tot (m : ℕ) : ℕ :=
    let U := cU * (m + 1) ^ dU
    C0 * (m + 3 * U + (n + 8) * (m * (10 * U)) + (U + m * ((m + 1) * U)) + 1)
  have htot : PolyBounded (fun m : ℕ => m) tot := by growth_poly
  obtain ⟨cS, dS, hcS⟩ := htot.exists_le
  refine ⟨cS, dS, fun κ rb B k s => StateBounded certA (mkBP κ rb B) k s,
    fun κ rb B C s hs => ?_, fun _ _ _ _ _ hs => hs.succ,
    fun κ rb B k s hk hs => ?_, fun κ rb B k C _ _ subNet q s y hk hq hs hy => ?_⟩
  · obtain ⟨hκ, _, _, hok, _⟩ := hmk κ rb B
    exact stateBounded_init hok C (hκ.symm ▸ hs)
  · obtain ⟨hκ, _, hB, _, hU⟩ := hmk κ rb B
    set m := κ + rb + B
    set U := cU * (m + 1) ^ dU
    have hbits := voleACTStateBits_le (hB.symm ▸ hk) hs
    rcases hs.anon with ⟨_, _, hae⟩
    have hW : (mkBP κ rb B).W ≤ U := by omega
    have ha0 : (mkBP κ rb B).anon0 ≤ U := by omega
    have haG : (mkBP κ rb B).anonG ≤ U := by omega
    have hκm : κ ≤ m := by omega
    have hBm : B ≤ m := by omega
    have hkm : k ≤ m := hk.trans hBm
    rw [hκ, hB] at hbits
    dsimp only [BoundParams.anonStep] at hae
    rw [hB] at hae
    refine (length_encVOLEACTState_le certA s).trans (le_trans ?_ (hcS m))
    refine Nat.mul_le_mul_left C0 ?_
    have h1 : (n + 8) * (B * (10 * (mkBP κ rb B).W)) ≤ (n + 8) * (m * (10 * U)) := by gcongr
    have h2 : k * ((B + 1) * (mkBP κ rb B).anonG) ≤ m * ((m + 1) * U) := by gcongr
    dsimp only [U] at h1 h2 hW ha0 haG
    omega
  · obtain ⟨hκ, hrb, hB, hok, _⟩ := hmk κ rb B
    exact stateBounded_routedHybrid hok (hB.symm ▸ hk) C subNet q (hB.symm ▸ hq) hs
      (by rwa [hκ, hrb])

/-- Every `voleACTOnInput` activation makes at most `1` external `fnizk` party-port query
(excluding private coin draws). -/
theorem voleACTOnInput_extQB (cfg : VOLEACTConfig) {n : ℕ} (i : Fin (n + 1)) (x : ACTInput)
    (s : VOLEACTState n) :
    ((voleACTOnInput cfg i x).run s).IsQueryBounded 1 := by
  have hsamp : ∀ {α β : Type} (p : ProbComp α)
      (f : α → ProbOracleComp (partySpec (n + 1) NIZKInput NIZKOutput) β),
      (∀ a, (f a).IsQueryBounded 1) → (ProbOracleComp.sample p >>= f).IsQueryBounded 1 :=
    fun p f hf => ((ProbOracleComp.IsQueryBounded.sample p).bind hf).mono (by omega)
  have hqp : ∀ (q : Fin (n + 1) × NIZKInput) (f : Option NIZKOutput → PartyOut n),
      (ProbOracleComp.query (spec := partySpec (n + 1) NIZKInput NIZKOutput) q >>=
        fun a => pure (f a)).IsQueryBounded 1 :=
    fun q _ => (ProbOracleComp.IsQueryBounded.query q).bind_pure
  dsimp only [voleACTOnInput, StateT.run]
  by_cases hi : i = 0 <;> simp only [hi, ↓reduceIte] <;> cases x
  all_goals repeat' (first
    | exact .pure _ _
    | exact hsamp _ _ fun _ => .pure _ _
    | exact hsamp _ _ fun _ => hsamp _ _ fun _ => hqp _ _
    | split)

/-- Every `voleACTOnNet` activation makes at most `1` external `fnizk` party-port query
(excluding private coin draws). -/
theorem voleACTOnNet_extQB (cfg : VOLEACTConfig) {n : ℕ} (q : ACTNetQ n) (s : VOLEACTState n) :
    ((voleACTOnNet cfg q).run s).IsQueryBounded 1 := by
  have hqp : ∀ (qN : Fin (n + 1) × NIZKInput) (f : Option NIZKOutput → NetOut n),
      (ProbOracleComp.query (spec := partySpec (n + 1) NIZKInput NIZKOutput) qN >>=
        fun a => pure (f a)).IsQueryBounded 1 :=
    fun qN _ => (ProbOracleComp.IsQueryBounded.query qN).bind_pure
  dsimp only [voleACTOnNet, StateT.run]
  cases q
  all_goals repeat' (first | exact .pure _ _ | exact hqp _ _ | split)

/-! ### 5. Step-indexed `fnizk` party-port reply-length invariant -/

/-- Step-indexed invariant on `NIZKState n` bounding queue lengths by `k` and delivered proofs by
`proofBound κ` (a `def`, not a structure). -/
@[expose] def NIZKStateBounded {n : ℕ} (proofBound : ℕ → ℕ) (κ k : ℕ) (s : NIZKState n) : Prop :=
  s.secParam = κ ∧ s.proveEntries.length ≤ k ∧ s.verifyEntries.length ≤ k ∧
    ∀ e ∈ s.proveEntries, ∀ π, e.phase = .delivered π → π.length ≤ proofBound κ

/-- `NIZKStateBounded` is monotone from `k` to `k + 1`. -/
theorem NIZKStateBounded.succ {n : ℕ} {proofBound : ℕ → ℕ} {κ k : ℕ} {s : NIZKState n}
    (h : NIZKStateBounded proofBound κ k s) : NIZKStateBounded proofBound κ (k + 1) s := by
  rcases h with ⟨hsec, hp, hv, hdel⟩
  exact ⟨hsec, Nat.le_succ_of_le hp, Nat.le_succ_of_le hv, hdel⟩

/-- Initial `fnizk` state satisfies `NIZKStateBounded proofBound κ 0`. -/
theorem nizkStateBounded_init {n : ℕ} (proofBound : ℕ → ℕ) (κ : ℕ) :
    NIZKStateBounded proofBound κ 0 ({ secParam := κ } : NIZKState n) :=
  ⟨rfl, le_rfl, le_rfl, fun _ h => by cases h⟩

/-- Every `fnizkOnInput` step from `NIZKStateBounded proofBound κ k s` (`k ≤ B`) returns a
party-port reply of encoded length at most `max (proofBound κ) B + 5` and advances the invariant
to `k + 1`. -/
theorem nizkStateBounded_onInput {n : ℕ} (R : ℕ → List Bool → List Bool → Bool)
    (stmtBound witBound proofBound : ℕ → ℕ) {κ k B : ℕ} (hk : k ≤ B)
    (i : Fin (n + 1)) (x : NIZKInput) {s : NIZKState n}
    (hs : NIZKStateBounded proofBound κ k s) :
    let res := fnizkOnInput R stmtBound witBound proofBound i x s
    ((nizkPartyPort n).reply res.1).length ≤ max (proofBound κ) B + 5 ∧
      NIZKStateBounded proofBound κ (k + 1) res.2 := by
  have hnone : ((nizkPartyPort n).reply none).length ≤ max (proofBound κ) B + 5 := by
    enc_len [nizkPartyPort, WordPort.party]
  have hs0 := hs
  rcases hs with ⟨hsec, hp, hv, hdel⟩
  cases x with
  | prove stmt wit =>
    dsimp only [fnizkOnInput]
    split_ifs
    · have hh : (encNat (s.partyProveEntries i).length).length ≤ B :=
        (length_encNat_le_self _).trans ((List.length_filter_le _ _).trans (hp.trans hk))
      refine ⟨?_, hsec, by simpa using Nat.succ_le_succ hp, Nat.le_succ_of_le hv,
        fun e he π hπ => ?_⟩
      · enc_len [nizkPartyPort, WordPort.party, nizkInputPort, WordPort.ofEquiv, WordPort.ofDecoder,
          nizkOutputEquiv, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
      · rcases List.mem_append.mp he with hm | hr
        · exact hdel e hm π hπ
        · rw [List.mem_singleton.mp hr] at hπ
          cases hπ
    · exact ⟨hnone, hs0.succ⟩
  | pollProof h =>
    dsimp only [fnizkOnInput]
    cases hg : (s.partyProveEntries i)[h]? with
    | none => exact ⟨hnone, hs0.succ⟩
    | some e =>
      rcases e with ⟨_, _ | π⟩
      · exact ⟨hnone, hs0.succ⟩
      · have hπ := hdel _ (List.mem_of_mem_filter (List.mem_of_getElem? hg)) π rfl
        refine ⟨?_, hs0.succ⟩
        enc_len [nizkPartyPort, WordPort.party, nizkInputPort, WordPort.ofEquiv, WordPort.ofDecoder,
          nizkOutputEquiv, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
  | verify stmt proof =>
    dsimp only [fnizkOnInput]
    split_ifs
    · have hh : (encNat (s.partyVerifyEntries i).length).length ≤ B :=
        (length_encNat_le_self _).trans ((List.length_filter_le _ _).trans (hv.trans hk))
      refine ⟨?_, hsec, Nat.le_succ_of_le hp, by simpa using Nat.succ_le_succ hv, hdel⟩
      enc_len [nizkPartyPort, WordPort.party, nizkInputPort, WordPort.ofEquiv, WordPort.ofDecoder,
        nizkOutputEquiv, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
    · exact ⟨hnone, hs0.succ⟩
  | pollVerify h =>
    dsimp only [fnizkOnInput]
    rcases (s.partyVerifyEntries i)[h]? with _ | ⟨_, _ | ok⟩ <;> try exact ⟨hnone, hs0.succ⟩
    refine ⟨?_, hs0.succ⟩
    enc_len [nizkPartyPort, WordPort.party, nizkInputPort, WordPort.ofEquiv, WordPort.ofDecoder,
      nizkOutputEquiv, encBool_apply, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
      Equiv.coe_fn_mk]

/-- Every `fnizkOnBackdoor` step advances `NIZKStateBounded` from `k` to `k + 1`. -/
theorem nizkStateBounded_onBackdoor {n : ℕ} (R : ℕ → List Bool → List Bool → Bool)
    (witBound proofBound : ℕ → ℕ) {κ k : ℕ} (q : NIZKBackQ) {s : NIZKState n}
    (hs : NIZKStateBounded proofBound κ k s) :
    NIZKStateBounded proofBound κ (k + 1) (fnizkOnBackdoor R witBound proofBound q s).2 := by
  have hs0 := hs
  rcases hs with ⟨hsec, hp, hv, hdel⟩
  cases q with
  | poll => exact hs0.succ
  | deliverProof h pf =>
    dsimp only [fnizkOnBackdoor]
    rcases hg : s.proveEntries[h]? with _ | ⟨_, _ | _⟩ <;> try exact hs0.succ
    dsimp only
    split_ifs with hacc
    · simp only [NIZKState.acceptsProof, Bool.and_eq_true, decide_eq_true_eq, hsec] at hacc
      refine ⟨hsec, by simpa using Nat.le_succ_of_le hp, Nat.le_succ_of_le hv,
        fun e' he' π hπ => ?_⟩
      rcases List.mem_or_eq_of_mem_set he' with hm | rfl
      · exact hdel e' hm π hπ
      · cases hπ
        exact hacc.1
    · exact hs0.succ
  | deliverVerify h wit? =>
    dsimp only [fnizkOnBackdoor]
    rcases s.verifyEntries[h]? with _ | ⟨_, _ | _⟩ <;> try exact hs0.succ
    exact ⟨hsec, Nat.le_succ_of_le hp, by simpa using Nat.le_succ_of_le hv, hdel⟩

/-- `NIZKStateBounded` is monotone in the step counter. -/
theorem NIZKStateBounded.mono {n : ℕ} {proofBound : ℕ → ℕ} {κ k k' : ℕ} {s : NIZKState n}
    (hle : k ≤ k') (h : NIZKStateBounded proofBound κ k s) :
    NIZKStateBounded proofBound κ k' s := by
  rcases h with ⟨hsec, hp, hv, hdel⟩
  exact ⟨hsec, hp.trans hle, hv.trans hle, hdel⟩

/-- `NIZKStateBounded` preservation (and party-port reply bound) across one activation of
`corruptRouter C ((fnizk n R stmtBound witBound proofBound).toProtocol κ C)`. -/
theorem nizkStateBounded_routed {n : ℕ} (R : ℕ → List Bool → List Bool → Bool)
    (stmtBound witBound proofBound : ℕ → ℕ) (C : Finset (Fin (n + 1)))
    {κ k B b : ℕ} (hk : k ≤ B) {s : NIZKState n} (hs : NIZKStateBounded proofBound κ k s)
    (jq : (Fin (n + 1) × NIZKInput) ⊕ RoutedNetQ (n + 1) NIZKInput NIZKBackQ) {y}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
      (((corruptRouter C ((fnizk n R stmtBound witBound proofBound).toProtocol κ C)).handle
        jq).run s))) :
    NIZKStateBounded proofBound κ (k + 1) y.2 ∧
      (∀ pq, jq = .inl pq →
        ((WordInterface.exec (nizkPartyPort n) (nizkRoutedNetPort n)).reply jq y.1).length ≤
          max (proofBound κ) B + 5) := by
  rcases jq with ⟨i, x⟩ | ⟨i, x⟩ | bq
  · dsimp only [corruptRouter, routeCorrupt, IdealFunctionality.toProtocol, fnizk] at hy
    split_ifs at hy
    · rw [WordInterface.eq_of_mem_lowerWith_pure hy]
      refine ⟨hs.succ, fun _ _ => ?_⟩
      enc_len [WordInterface.exec, WordInterface.sum, WordInterface.net, nizkPartyPort,
        WordPort.party]
    · rw [WordInterface.eq_of_mem_lowerWith_pure hy]
      obtain ⟨hr, hs'⟩ := nizkStateBounded_onInput R stmtBound witBound proofBound hk i x hs
      exact ⟨hs', fun _ _ => hr⟩
  · dsimp only [corruptRouter, routeCorrupt, routeNet, IdealFunctionality.toProtocol, fnizk] at hy
    split_ifs at hy
    · rw [StateT.run_map, ProbOracleComp.lowerWith_map] at hy
      obtain ⟨z, hz, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
      rw [WordInterface.eq_of_mem_lowerWith_pure hz]
      exact ⟨(nizkStateBounded_onInput R stmtBound witBound proofBound hk i x hs).2,
        fun _ h => by cases h⟩
    · rw [WordInterface.eq_of_mem_lowerWith_pure hy]
      exact ⟨hs.succ, fun _ h => by cases h⟩
  · dsimp only [corruptRouter, routeCorrupt, routeNet, IdealFunctionality.toProtocol, fnizk] at hy
    rw [StateT.run_map, ProbOracleComp.lowerWith_map] at hy
    obtain ⟨z, hz, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
    rw [WordInterface.eq_of_mem_lowerWith_pure hz]
    exact ⟨nizkStateBounded_onBackdoor R witBound proofBound bq hs, fun _ h => by cases h⟩

private theorem liftParty_qb_and_partyOnly {n : ℕ} {NQ NR α : Type}
    (prog : ProbOracleComp (partySpec (n + 1) NIZKInput NIZKOutput) α) {m : ℕ}
    (hm : prog.IsQueryBounded m) :
    (liftParty (NetQ := NQ) (NetR := NR) prog).IsQueryBounded m ∧
      (liftParty (NetQ := NQ) (NetR := NR) prog).QueriesSatisfy (fun jq => ∃ pq, jq = .inl pq) := by
  induction hm with
  | pure a m => exact ⟨.pure a m, .pure a⟩
  | liftBind op cont k _ ih =>
    cases op with
    | inl j =>
      refine ⟨?_, OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨trivial, fun u => (ih u).2⟩⟩
      change OracleComp.IsCostBounded _ (OracleComp.query (Sum.inl j) >>= fun u =>
        liftParty (cont u)) _
      exact OracleComp.IsCostBounded.liftBind (Sum.inl j) _ k fun u => (ih u).1
    | inr pq =>
      refine ⟨?_, OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨⟨pq, rfl⟩, fun u => (ih u).2⟩⟩
      change OracleComp.IsCostBounded _ (OracleComp.query (Sum.inr (Sum.inl pq)) >>= fun u =>
        liftParty (cont u)) _
      exact OracleComp.IsCostBounded.liftBind (Sum.inr (Sum.inl pq)) _ k fun u => (ih u).1

/-- Every non-subroutine-forwarding activation of
`routeCorrupt C (hybridWrap (voleACTHybrid cfg n κ C))` makes at most `1` external query, and every
such query targets `fnizk`'s party port `.inl`. -/
theorem routedHybrid_nonSub_qb (cfg : VOLEACTConfig) {n : ℕ} (κ : ℕ)
    (C : Finset (Fin (n + 1))) {XQ XR : Type}
    (q : (Fin (n + 1) × ACTInput) ⊕
      RoutedNetQ (n + 1) ACTInput (ACTNetQ n ⊕ RoutedNetQ (n + 1) NIZKInput XQ))
    (hq : ∀ sq, q ≠ .inr (.inr (.inr sq))) (s : VOLEACTState n) :
    let prog := ((routeCorrupt C (hybridWrap (NR := RoutedNetR NIZKOutput XR)
      (voleACTHybrid cfg n κ C))).handle q).run s
    prog.IsQueryBounded 1 ∧ prog.QueriesSatisfy (fun jq => ∃ pq, jq = .inl pq) := by
  have hmap : ∀ {α β : Type}
      (p : ProbOracleComp (execSpec (n + 1) NIZKInput NIZKOutput
        (RoutedNetQ (n + 1) NIZKInput XQ) (RoutedNetR NIZKOutput XR)) α) (f : α → β),
      p.IsQueryBounded 1 ∧ p.QueriesSatisfy (fun jq => ∃ pq, jq = .inl pq) →
      (f <$> p).IsQueryBounded 1 ∧ (f <$> p).QueriesSatisfy (fun jq => ∃ pq, jq = .inl pq) :=
    fun p f ⟨h1, h2⟩ => ⟨by
        rw [← bind_pure_comp]
        exact h1.bind_pure,
      (OracleComp.queriesSatisfy_map_iff _ _).mpr h2⟩
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | oq | sq
  · dsimp only [routeCorrupt, hybridWrap, hybridWrapWith, voleACTHybrid]
    split_ifs
    · exact ⟨.pure _ 1, .pure _⟩
    · dsimp only [StateT.run]
      split_ifs
      · exact liftParty_qb_and_partyOnly _ (voleACTOnInput_extQB cfg i x s)
      · exact ⟨.pure _ 1, .pure _⟩
  · dsimp only [routeCorrupt, routeNet, hybridWrap, hybridWrapWith, voleACTHybrid]
    split_ifs
    · rw [StateT.run_map]
      dsimp only [StateT.run]
      split_ifs
      · exact hmap _ _ (liftParty_qb_and_partyOnly _ (voleACTOnInput_extQB cfg i x s))
      · exact ⟨.pure _ 1, .pure _⟩
    · exact ⟨.pure _ 1, .pure _⟩
  · dsimp only [routeCorrupt, routeNet, hybridWrap, hybridWrapWith, voleACTHybrid]
    rw [StateT.run_map]
    refine hmap _ _ (liftParty_qb_and_partyOnly _ ?_)
    rw [StateT.run_map, ← bind_pure_comp]
    dsimp only [StateT.run]
    split_ifs
    · exact (voleACTOnNet_extQB cfg oq s).bind_pure
    · exact .pure _ 1
  · exact absurd rfl (hq sq)

/-! ### 6. `RepliesFitPost` lifting and single-activation joint step -/

/-- Lifts a per-call `fnizk` party-port reply/invariant/size bound to `RepliesFitPost` for any
`m`-query-bounded party-only `ProbOracleComp` starting at step `j` with `j + m ≤ B`. -/
theorem repliesFitPost_of_party_qb {n : ℕ} {α : Type}
    {P : Machine OracleSpec.empty (execSpec (n + 1) NIZKInput NIZKOutput
      (RoutedNetQ (n + 1) NIZKInput NIZKBackQ) (RoutedNetR NIZKOutput NIZKBackR))}
    {b rb B QP GN L : ℕ} (hrbL : rb ≤ L) (size : P.State → ℕ) (invN : ℕ → P.State → Prop)
    (hmono : ∀ {j j' s}, j ≤ j' → invN j s → invN j' s)
    (hcall : ∀ j (pq : Fin (n + 1) × NIZKInput) s, j < B → invN j s →
      ((WordInterface.exec (nizkPartyPort n) (nizkRoutedNetPort n)).request (.inl pq)).length ≤
        QP →
      ∀ y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
        ((P.handle (.inl pq)).run s)),
        ((WordInterface.exec (nizkPartyPort n) (nizkRoutedNetPort n)).reply (.inl pq) y.1).length ≤
          rb ∧ invN (j + 1) y.2 ∧ size y.2 ≤ size s + GN)
    (prog : ProbOracleComp (execSpec (n + 1) NIZKInput NIZKOutput
      (RoutedNetQ (n + 1) NIZKInput NIZKBackQ) (RoutedNetR NIZKOutput NIZKBackR)) α) :
    let iJ := WordInterface.exec (nizkPartyPort n) (nizkRoutedNetPort n)
    ∀ {m j : ℕ} {s : P.State}, j + m ≤ B → prog.IsQueryBounded m →
      prog.QueriesSatisfy (fun jq => ∃ pq, jq = .inl pq) →
      (ProbOracleComp.lowerWith iJ rb prog).QueriesSatisfy (fun cw => cw.2.length ≤ QP) →
      invN j s →
      RepliesFitPost P WordInterface.empty iJ b L prog s fun y s' =>
        y ∈ OracleComp.support (ProbOracleComp.lowerWith iJ rb prog) ∧
          invN (j + m) s' ∧ size s' ≤ size s + m * GN := by
  intro iJ
  induction prog using ProbOracleComp.induction with
  | pure a =>
    intro m j s _ _ _ _ hs
    refine .pure ⟨?_, hmono (Nat.le_add_right j m) hs, Nat.le_add_right _ _⟩
    simp [ProbOracleComp.lowerWith_pure]
  | sample_bind u cont ih =>
    intro m j s hjm hqb hpo hqs hs
    have hqb' := (OracleComp.IsCostBounded.liftBind_iff.mp hqb).2
    have hpo' := (OracleComp.QueriesSatisfy.liftBind_iff.mp hpo).2
    rw [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_sample] at hqs
    have hqs' := (OracleComp.QueriesSatisfy.bind_iff.mp hqs).2
    refine RepliesFitPost.sample_bind fun a ha => ?_
    have haS : a ∈ OracleComp.support
        (ProbOracleComp.sample (spec := fun _ : iJ.Channel × List Bool => List Bool)
          (ProbComp.unifFin u)) := by rwa [ProbOracleComp.support_sample]
    refine (ih a hjm (by simpa using hqb' a) (hpo' a) (hqs' a haS) hs).mono
      fun y s' ⟨hy, h1, h2⟩ =>
        ⟨WordInterface.mem_lowerWith_bind_iff.mpr
          ⟨a, by rwa [ProbOracleComp.lowerWith_sample], hy⟩, h1, h2⟩
  | query_bind jq cont ih =>
    intro m j s hjm hqb hpo hqs hs
    obtain ⟨h1m, hqb'⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hqb
    obtain ⟨⟨pq, rfl⟩, hpo'⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hpo
    dsimp only [Sum.elim_inr] at h1m hqb'
    have hm1 : 1 ≤ m := h1m
    have hqs0 := hqs
    rw [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_query] at hqs0
    obtain ⟨hroot0, hqs'⟩ := OracleComp.QueriesSatisfy.bind_iff.mp hqs0
    have hroot : (iJ.request (.inl pq)).length ≤ QP :=
      (OracleComp.QueriesSatisfy.liftBind_iff.mp
        ((OracleComp.queriesSatisfy_map_iff _ _).mp
          ((OracleComp.queriesSatisfy_map_iff _ _).mp hroot0))).1
    refine (RepliesFitPost.query (post := fun r s1 =>
        (iJ.reply (.inl pq) r).length ≤ rb ∧ invN (j + 1) s1 ∧ size s1 ≤ size s + GN)
      fun y hy => by
        obtain ⟨hr, hi, hsz⟩ := hcall j pq s (by omega) hs hroot y hy
        exact ⟨hr.trans hrbL, hr, hi, hsz⟩).bind fun r s1 ⟨hr, hi, hsz⟩ => ?_
    have hrS : r ∈ OracleComp.support (ProbOracleComp.lowerWith iJ rb
        (ProbOracleComp.query (.inl pq))) := by
      rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_query]
      exact WordInterface.mem_support_decodeReply_query iJ (.inl pq) r hr _
    refine (ih r (by omega) (hqb' r) (hpo' r) (hqs' r (by
        rwa [ProbOracleComp.lowerWith, ProbOracleComp.simulate_query] at hrS)) hi).mono
      fun y s' ⟨hy, hi', hsz'⟩ => ⟨WordInterface.mem_lowerWith_bind_iff.mpr ⟨r, hrS, hy⟩,
        hmono (by omega) hi', ?_⟩
    have hmul : (m - 1) * GN + GN = m * GN := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hm1]
    omega

/-- Single-activation joint `(VOLEACTState, NIZKState)` `RepliesFitPost` step for
`RepliesFitPost.runFrom_comp_of_inv`. -/
theorem voleACT_joint_step (cfg : VOLEACTConfig) {n : ℕ} (C : Finset (Fin (n + 1)))
    {κ b B rb QP SN0 GN RN cap rem : ℕ} (hrb : max (cfg.proofBound κ) B + 5 ≤ rb)
    (hcap : QP + RN + rb + 2 ≤ cap) (invP : ℕ → VOLEACTState n → Prop) (sz : NIZKState n → ℕ)
    (hsuccP : ∀ j s, invP j s → invP (j + 1) s)
    (hstepP : ∀ j q s y, j < B →
      ((WordInterface.exec (actPartyPort n) (actRealNetPort n)).request q).length ≤ B →
      invP j s →
      y ∈ OracleComp.support (ProbOracleComp.lowerWith
        (WordInterface.exec (nizkPartyPort n) (nizkRoutedNetPort n)) rb
        (((routeCorrupt C (hybridWrap (voleACTHybrid cfg n κ C))).handle q).run s)) →
      invP (j + 1) y.2)
    (hactP : ∀ j q s, j ≤ B →
      ((WordInterface.exec (actPartyPort n) (actRealNetPort n)).request q).length ≤ B →
      invP j s →
      let prog := ProbOracleComp.lowerWith
        (WordInterface.exec (nizkPartyPort n) (nizkRoutedNetPort n)) rb
        (((routeCorrupt C (hybridWrap (voleACTHybrid cfg n κ C))).handle q).run s)
      prog.QueriesSatisfy (fun cw => cw.2.length ≤ QP) ∧
        ∀ y ∈ OracleComp.support prog,
          ((WordInterface.exec (actPartyPort n) (actRealNetPort n)).reply q y.1).length ≤ QP)
    (hNstep : ∀ jq (s : NIZKState n) y,
      ((WordInterface.exec (nizkPartyPort n) (nizkRoutedNetPort n)).request jq).length ≤ QP + B →
      y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
        (((corruptRouter C ((fnizk n (actNIZKRel cfg.toVOLEACTRelConfig) cfg.stmtBound cfg.witBound
          cfg.proofBound).toProtocol κ C)).handle jq).run s)) →
      sz y.2 ≤ sz s + GN ∧ (sz s ≤ SN0 + B * GN →
        ((WordInterface.exec (nizkPartyPort n) (nizkRoutedNetPort n)).reply jq y.1).length ≤ RN))
    (q : (Fin (n + 1) × ACTInput) ⊕ RoutedNetQ (n + 1) ACTInput (ACTFullNetQ n))
    (sP : VOLEACTState n) (sN : NIZKState n) {j : ℕ}
    (hj : j + ((WordInterface.exec (actPartyPort n) (actRealNetPort n)).requestCost (.inr q) +
      rem) ≤ B)
    (hP : invP j sP) (hN : NIZKStateBounded cfg.proofBound κ j sN) (hsz : sz sN ≤ SN0 + j * GN) :
    let iJ := WordInterface.exec (nizkPartyPort n) (nizkRoutedNetPort n)
    let iE := WordInterface.exec (actPartyPort n) (actRealNetPort n)
    let P := corruptRouter C ((fnizk n (actNIZKRel cfg.toVOLEACTRelConfig) cfg.stmtBound
      cfg.witBound cfg.proofBound).toProtocol κ C)
    RepliesFitPost P WordInterface.empty iJ b cap
      (((routeCorrupt C (hybridWrap (voleACTHybrid cfg n κ C))).handle q).run sP) sN
      fun y sN' => (iE.reply q y.1).length ≤ cap ∧
        ∃ j', j' + rem ≤ B ∧ invP j' y.2 ∧ NIZKStateBounded cfg.proofBound κ j' sN' ∧
          sz sN' ≤ SN0 + j' * GN := by
  intro iJ iE P
  dsimp only [WordInterface.requestCost, Sum.elim_inr] at hj
  by_cases hsub : ∃ sq, q = .inr (.inr (.inr sq))
  · rcases hsub with ⟨sq, rfl⟩
    have hsqL : (iJ.request (.inr sq)).length ≤ B := by
      have hq : ((WordInterface.exec (actPartyPort n) (actRealNetPort n)).request
          (.inr (.inr (.inr sq)))).length ≤ B := by omega
      enc_len [iJ, WordInterface.exec, WordInterface.sum, WordInterface.net,
        actRealNetPort, actFullNetPort, WordPort.sum, Sum.elim_inr] at hq ⊢
    have hszB : sz sN ≤ SN0 + B * GN :=
      hsz.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
    have hprog : ((routeCorrupt C (hybridWrap (NR := RoutedNetR NIZKOutput NIZKBackR)
        (voleACTHybrid cfg n κ C))).handle (.inr (.inr (.inr sq)))).run sP =
        (fun r => (Sum.inr (Sum.inr r), sP)) <$> ProbOracleComp.query (Sum.inr sq) := rfl
    rw [hprog]
    refine RepliesFitPost.map (RepliesFitPost.query fun y hy => ?_)
    obtain ⟨hg, hrep⟩ := hNstep (.inr sq) sN y (hsqL.trans (Nat.le_add_left B QP)) hy
    have hr := hrep hszB
    have hN' := (nizkStateBounded_routed _ _ _ _ C (by omega : j ≤ B) hN (.inr sq) hy).1
    have houtL : (iE.reply (.inr (.inr (.inr sq))) (.inr (.inr y.1))).length ≤ cap := by
      enc_len [iE, iJ, WordInterface.exec, WordInterface.sum, WordInterface.net,
        actRealNetPort, actFullNetPort, WordPort.sum] at hr ⊢
    refine ⟨hr.trans (by omega), houtL, j + 1, by omega, hsuccP j sP hP, hN', ?_⟩
    rw [Nat.add_mul j 1, one_mul]
    omega
  · obtain ⟨hqs, hrep⟩ := hactP j q sP (by omega) (by omega) hP
    obtain ⟨hqb, hpo⟩ := routedHybrid_nonSub_qb cfg κ C q (fun sq h => hsub ⟨sq, h⟩) sP
    refine (repliesFitPost_of_party_qb (rb := rb) (B := B) (QP := QP) (GN := GN) (by omega) sz
      (NIZKStateBounded cfg.proofBound κ) (fun hle ht => ht.mono hle)
      (fun t pq s htB ht hqL y hy => ?_) _ (by omega) hqb hpo hqs hN).mono
      fun y sN' ⟨hy, hN', hsz'⟩ => ?_
    · have hnr := nizkStateBounded_routed _ _ _ _ C (le_of_lt htB) ht (.inl pq) hy
      exact ⟨(hnr.2 pq rfl).trans hrb, hnr.1, (hNstep (.inl pq) s y (by omega) hy).1⟩
    · refine ⟨(hrep y hy).trans (by omega), j + 1, by omega,
        hstepP j q sP y (by omega) (by omega) hP hy, hN', ?_⟩
      rw [Nat.add_mul j 1, one_mul]
      rw [one_mul] at hsz'
      omega

end Cslib.Crypto.Protocols.UC.VOLEACT.Internal
