/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.AnonymousCreditToken.Protocol

/-!
# Soundness Invariant and Concurrency/Replay Lemmas for `voleACTProtocol`

This module defines `VOLEACTState.Inv` for the VOLE-ACT hybrid/composed protocol machine of
`CslibFrontier/Crypto/Protocols/UC/Constructions/AnonymousCreditToken/Protocol.lean` and proves:

* initialization and per-activation invariant preservation (`VOLEACTState.Inv.init`,
  `voleACTOnInput_preserves_inv`, `voleACTOnNet_preserves_inv`) across all `fnizk` replies and
  private coin draws;
* `actNIZKRel` spend witness validity for admissible live wallet notes
  (`VOLEACTState.Inv.spend_witness_valid`);
* phase closure of `resolveSpentEntries` (`resolveSpentEntries_no_open_nullifier`) and handler-level
  interface lemmas for concurrent nullifier queuing, rejection promotion, already-spent
  resolution, and cached replay / conflict rejection.

## Main definitions

* `Cslib.Crypto.Protocols.UC.VOLEACT.VOLEACTState.Inv`: wallet `(V4)`/opening/signature soundness,
  pending-entry validity, empty-wallet-before-PK, and `spentNullifiers.Nodup` invariant.

## Main results

* `Cslib.Crypto.Protocols.UC.VOLEACT.VOLEACTState.Inv.init`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.voleACTOnInput_preserves_inv`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.voleACTOnNet_preserves_inv`: `VOLEACTState.Inv` holds at
  initialization and is preserved across every party and network activation (for all `fnizk`
  replies and private coin outcomes).
* `Cslib.Crypto.Protocols.UC.VOLEACT.VOLEACTState.Inv.spend_witness_valid`: every admissible live
  wallet note produces an `actNIZKRel`-valid spend witness.
* `Cslib.Crypto.Protocols.UC.VOLEACT.resolveSpentEntries_no_open_nullifier`: after
  `resolveSpentEntries`, no entry in the resulting spend list remains open for
  `(record.ctx, record.nf)`.

## Interface lemmas

* `Cslib.Crypto.Protocols.UC.VOLEACT.voleACTOnInput_spendRefund_resolves_spent`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.voleACTOnInput_spendRefund_reject_promotes_queued`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.voleACTOnNet_issuerFinishVerifySpend_queues_concurrent`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.voleACTOnNet_issuerPollSpend_spent`: one-step handler
  unfolding specifications for already-spent resolution, rejection promotion, concurrent nullifier
  queuing, and `issuerPollSpend` cached-reply replay / conflict rejection via `spentReplyFor`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.VOLEACT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open Cslib.Crypto.AnonymousToken Cslib.Crypto.AnonymousToken.Unlinkability

/-! ### Wallet soundness, `(V4)` range, nullifier uniqueness, and handler preservation -/

/-- Structural soundness invariant on `VOLEACTState`: every live wallet note satisfies `(V4)` range
bounds, has a valid `actCom` opening, and carries a verified signature under `issuerPK`; every
pending client issuance/spend carries a valid commitment opening and `< maxCredit` credit; wallets
are empty while `issuerPK = none`; and `s.spentNullifiers` has no duplicates. -/
structure VOLEACTState.Inv (cfg : VOLEACTConfig) {n : ℕ} (s : VOLEACTState n) : Prop where
  /-- Every live wallet note satisfies `(V4)` bounds, valid commitment, and valid signature. -/
  wallet_ok : ∀ i, ∀ note ∈ s.wallets i,
    note.credit < cfg.maxCredit s.secParam ∧ note.refund < cfg.maxCredit s.secParam ∧
      actCom cfg.toVOLEACTRelConfig s.secParam s.ck note.nf note.ctx note.credit note.opening =
        note.com ∧
      ∀ pk, s.issuerPK = some pk →
        cfg.sig.verify pk (Conservation.wordTag note.com note.refund) note.sig = true
  /-- Pending client issuance entries hold positive `< maxCredit` amounts and valid openings. -/
  clientIssues_ok : ∀ e ∈ s.clientIssues,
    match e.phase with
    | .awaitProof _ ctx amt nf opening com =>
      1 ≤ amt ∧ amt < cfg.maxCredit s.secParam ∧
        actCom cfg.toVOLEACTRelConfig s.secParam s.ck nf ctx amt opening = com
    | .sentWire ctx amt nf opening com _ =>
      1 ≤ amt ∧ amt < cfg.maxCredit s.secParam ∧
        actCom cfg.toVOLEACTRelConfig s.secParam s.ck nf ctx amt opening = com
    | .deliveredWire ctx amt nf opening com =>
      1 ≤ amt ∧ amt < cfg.maxCredit s.secParam ∧
        actCom cfg.toVOLEACTRelConfig s.secParam s.ck nf ctx amt opening = com
    | .finalized _ => True
  /-- Pending client spend entries hold `< maxCredit` change credit and valid change openings. -/
  clientSpends_ok : ∀ e ∈ s.clientSpends,
    match e.phase with
    | .awaitProof _ _ ctx _ _ newNf newC newO newCom =>
      newC < cfg.maxCredit s.secParam ∧
        actCom cfg.toVOLEACTRelConfig s.secParam s.ck newNf ctx newC newO = newCom
    | .awaitReply _ _ ctx _ newNf newC newO newCom =>
      newC < cfg.maxCredit s.secParam ∧
        actCom cfg.toVOLEACTRelConfig s.secParam s.ck newNf ctx newC newO = newCom
    | .finalized _ => True
  /-- Wallets remain empty while no issuer public key is installed. -/
  pk_none_empty : s.issuerPK = none → ∀ i, s.wallets i = []
  /-- The issuer's recorded `(ctx, nf)` nullifier list has no duplicates. -/
  spent_nodup : s.spentNullifiers.Nodup

private theorem not_mem_spentNullifiers_of_findSpentRecord_eq_none {n : ℕ}
    {s : VOLEACTState n} {ctx nf : List Bool} (h : s.findSpentRecord ctx nf = none) :
    (ctx, nf) ∉ s.spentNullifiers := by
  intro hmem
  rw [VOLEACTState.spentNullifiers, List.mem_map] at hmem
  obtain ⟨r, hr, heq⟩ := hmem
  rw [Prod.mk.injEq] at heq
  have hpred : (r.ctx == ctx && r.nf == nf) = true := by
    simp only [heq.1, heq.2, beq_self_eq_true, Bool.and_self]
  have hne := List.find?_eq_none.mp h r hr
  rw [hpred] at hne
  exact hne rfl

/-- Every supported initial state of `voleACTInit` satisfies `VOLEACTState.Inv`. -/
theorem VOLEACTState.Inv.init (cfg : VOLEACTConfig) (n κ : ℕ) (C : Finset (Fin (n + 1)))
    {s : VOLEACTState n} (hs : s ∈ (ProbComp.eval (voleACTInit cfg n κ C)).support) :
    s.Inv cfg := by
  dsimp only [voleACTInit] at hs
  rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hs
  obtain ⟨ck, _, hs⟩ := hs
  split_ifs at hs
  · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hs
    subst hs
    exact ⟨fun _ _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim,
      fun _ h => (List.not_mem_nil h).elim, fun _ _ => rfl, List.nodup_nil⟩
  · rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hs
    obtain ⟨keys, _, hs⟩ := hs
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hs
    subst hs
    exact ⟨fun _ _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim,
      fun _ h => (List.not_mem_nil h).elim, fun h => (by cases h), List.nodup_nil⟩

private theorem VOLEACTState.Inv.with_nonWallet {cfg : VOLEACTConfig} {n : ℕ}
    {s : VOLEACTState n} (hinv : s.Inv cfg) (an : AnonState n)
    (iss : List (IssuerIssueEntry n)) (sp : List IssuerSpendPhase) (seen : List ℕ) :
    ({ s with
      anon := an, issuerIssues := iss, issuerSpends := sp,
      seenAnonHandles := seen } : VOLEACTState n).Inv cfg :=
  ⟨hinv.wallet_ok, hinv.clientIssues_ok, hinv.clientSpends_ok, hinv.pk_none_empty, hinv.spent_nodup⟩

private theorem VOLEACTState.Inv.wallet_ok_of_pk {cfg : VOLEACTConfig} {n : ℕ}
    {s : VOLEACTState n} (hinv : s.Inv cfg) {pk : List Bool} (hpk : s.issuerPK = some pk)
    (j : Fin (n + 1)) (note : VOLEACTNote) (hm : note ∈ s.wallets j) :
    note.credit < cfg.maxCredit s.secParam ∧ note.refund < cfg.maxCredit s.secParam ∧
      actCom cfg.toVOLEACTRelConfig s.secParam s.ck note.nf note.ctx note.credit note.opening =
        note.com ∧
      ∀ pk', some pk = some pk' →
        cfg.sig.verify pk' (Conservation.wordTag note.com note.refund) note.sig = true := by
  have hw := hinv.wallet_ok j note hm
  exact ⟨hw.1, hw.2.1, hw.2.2.1, fun pk' hpk' => hw.2.2.2 pk' (hpk.trans hpk')⟩

private theorem VOLEACTState.Inv.with_pk_nonWallet {cfg : VOLEACTConfig} {n : ℕ}
    {s : VOLEACTState n} (hinv : s.Inv cfg) {pk : List Bool} (hpk : s.issuerPK = some pk)
    (an : AnonState n) (sp : List IssuerSpendPhase) (seen : List ℕ) :
    ({ s with
      issuerPK := some pk, anon := an, issuerSpends := sp,
      seenAnonHandles := seen } : VOLEACTState n).Inv cfg :=
  ⟨fun j note hm => hinv.wallet_ok_of_pk hpk j note hm, hinv.clientIssues_ok,
    hinv.clientSpends_ok, fun h => (by cases h), hinv.spent_nodup⟩

private theorem VOLEACTState.Inv.set_clientIssues {cfg : VOLEACTConfig} {n : ℕ}
    {s : VOLEACTState n} (hinv : s.Inv cfg) {reqId : ℕ} {eNew : ClientIssueEntry n}
    (heNew : match eNew.phase with
      | .awaitProof _ ctx amt nf opening com =>
        1 ≤ amt ∧ amt < cfg.maxCredit s.secParam ∧
          actCom cfg.toVOLEACTRelConfig s.secParam s.ck nf ctx amt opening = com
      | .sentWire ctx amt nf opening com _ =>
        1 ≤ amt ∧ amt < cfg.maxCredit s.secParam ∧
          actCom cfg.toVOLEACTRelConfig s.secParam s.ck nf ctx amt opening = com
      | .deliveredWire ctx amt nf opening com =>
        1 ≤ amt ∧ amt < cfg.maxCredit s.secParam ∧
          actCom cfg.toVOLEACTRelConfig s.secParam s.ck nf ctx amt opening = com
      | .finalized _ => True)
    (iss' : List (IssuerIssueEntry n)) :
    ({ s with clientIssues := s.clientIssues.set reqId eNew, issuerIssues := iss' }).Inv cfg :=
  ⟨hinv.wallet_ok,
    fun e he => (List.mem_or_eq_of_mem_set he).elim
      (hinv.clientIssues_ok e) (fun heq => heq ▸ heNew),
    hinv.clientSpends_ok, hinv.pk_none_empty, hinv.spent_nodup⟩

private theorem VOLEACTState.Inv.set_clientSpends {cfg : VOLEACTConfig} {n : ℕ}
    {s : VOLEACTState n} (hinv : s.Inv cfg) {sid : ℕ} {eNew : ClientSpendEntry n}
    (heNew : match eNew.phase with
      | .awaitProof _ _ ctx _ _ newNf newC newO newCom =>
        newC < cfg.maxCredit s.secParam ∧
          actCom cfg.toVOLEACTRelConfig s.secParam s.ck newNf ctx newC newO = newCom
      | .awaitReply _ _ ctx _ newNf newC newO newCom =>
        newC < cfg.maxCredit s.secParam ∧
          actCom cfg.toVOLEACTRelConfig s.secParam s.ck newNf ctx newC newO = newCom
      | .finalized _ => True)
    (an' : AnonState n) :
    ({ s with anon := an', clientSpends := s.clientSpends.set sid eNew }).Inv cfg :=
  ⟨hinv.wallet_ok, hinv.clientIssues_ok,
    fun e he => (List.mem_or_eq_of_mem_set he).elim
      (hinv.clientSpends_ok e) (fun heq => heq ▸ heNew),
    hinv.pk_none_empty, hinv.spent_nodup⟩

private theorem inv_wallet_update {cfg : VOLEACTConfig} {n : ℕ} {s : VOLEACTState n}
    (hinv : s.Inv cfg) {pk : List Bool} (hpk : s.issuerPK = some pk) (client : Fin (n + 1))
    {l : List VOLEACTNote}
    (hl : ∀ note ∈ l, note.credit < cfg.maxCredit s.secParam ∧
      note.refund < cfg.maxCredit s.secParam ∧
      actCom cfg.toVOLEACTRelConfig s.secParam s.ck note.nf note.ctx note.credit note.opening =
        note.com ∧
      cfg.sig.verify pk (Conservation.wordTag note.com note.refund) note.sig = true) :
    ∀ j note, note ∈ Function.update s.wallets client l j →
      note.credit < cfg.maxCredit s.secParam ∧ note.refund < cfg.maxCredit s.secParam ∧
        actCom cfg.toVOLEACTRelConfig s.secParam s.ck note.nf note.ctx note.credit note.opening =
          note.com ∧
        ∀ pk', some pk = some pk' →
          cfg.sig.verify pk' (Conservation.wordTag note.com note.refund) note.sig = true := by
  intro j note hnote
  rcases eq_or_ne j client with rfl | hne
  · rw [Function.update_self] at hnote
    obtain ⟨hc, hr, hco, hs⟩ := hl note hnote
    exact ⟨hc, hr, hco, fun pk' hpk' => by cases hpk'; exact hs⟩
  · rw [Function.update_of_ne hne] at hnote
    exact hinv.wallet_ok_of_pk hpk j note hnote

private theorem inv_settleClientIssue {cfg : VOLEACTConfig} {n : ℕ}
    {s : VOLEACTState n} (hinv : s.Inv cfg) (reqId : ℕ) (client : Fin (n + 1))
    (ctx : List Bool) (amt : ℕ) (nf opening com : List Bool) (sig? : Option (List Bool))
    (hamt : amt < cfg.maxCredit s.secParam)
    (hcom : actCom cfg.toVOLEACTRelConfig s.secParam s.ck nf ctx amt opening = com) :
    (settleClientIssue cfg s reqId client ctx amt nf opening com sig?).Inv cfg := by
  dsimp only [VOLEACT.settleClientIssue]
  have hfin := hinv.set_clientIssues (reqId := reqId)
    (eNew := { client, phase := .finalized none }) trivial s.issuerIssues
  cases hpk : s.issuerPK
  · dsimp only
    rw [← hpk]
    exact hfin
  · cases sig?
    · dsimp only
      rw [← hpk]
      exact hfin
    · dsimp only
      split_ifs with hv
      · rename_i pk σ
        refine ⟨inv_wallet_update hinv hpk client fun note hm => ?_,
          (hinv.set_clientIssues (reqId := reqId)
            (eNew := { client, phase := .finalized (some (2 * reqId)) }) trivial
            s.issuerIssues).clientIssues_ok,
          hinv.clientSpends_ok, fun h => (by cases h), hinv.spent_nodup⟩
        rw [List.mem_cons] at hm
        rcases hm with rfl | hmem
        · exact ⟨hamt, by dsimp only; omega, hcom, hv⟩
        · have hw := hinv.wallet_ok client note hmem
          exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2 pk hpk⟩
      · rw [← hpk]
        exact hfin

private theorem inv_settleClientSpend {cfg : VOLEACTConfig} {n : ℕ}
    {s : VOLEACTState n} (hinv : s.Inv cfg) (sid : ℕ) (client : Fin (n + 1)) (noteId : ℕ)
    (ctx newNf : List Bool) (newC : ℕ) (newO newCom : List Bool) (rep? : Option (ℕ × List Bool))
    (hc : newC < cfg.maxCredit s.secParam)
    (hcom : actCom cfg.toVOLEACTRelConfig s.secParam s.ck newNf ctx newC newO = newCom) :
    (settleClientSpend cfg s sid client noteId ctx newNf newC newO newCom rep?).Inv cfg := by
  dsimp only [VOLEACT.settleClientSpend]
  have hfin := hinv.set_clientSpends (sid := sid)
    (eNew := { client, phase := .finalized none }) trivial s.anon
  cases hpk : s.issuerPK
  · dsimp only
    rw [← hpk]
    exact hfin
  · cases rep?
    · dsimp only
      rw [← hpk]
      exact hfin
    · cases findVOLEACTNoteIdx (s.wallets client) noteId ctx
      · dsimp only
        rw [← hpk]
        exact hfin
      · dsimp only
        split_ifs with hv
        · rename_i pk p q
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
          refine ⟨inv_wallet_update hinv hpk client fun note hm => ?_,
            hinv.clientIssues_ok,
            (hinv.set_clientSpends (sid := sid)
              (eNew := { client, phase := .finalized (some ⟨2 * sid + 1, p.1⟩) }) trivial
              s.anon).clientSpends_ok,
            fun h => (by cases h), hinv.spent_nodup⟩
          rcases (List.mem_or_eq_of_mem_set hm).symm with rfl | hmem
          · exact ⟨hc, hv.1, hcom, hv.2⟩
          · have hw := hinv.wallet_ok client note hmem
            exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2 pk hpk⟩
        · rw [← hpk]
          exact hfin

private theorem inv_of_pure_support {cfg : VOLEACTConfig} {n : ℕ} {α : Type}
    {spec : (Fin (n + 1) × NIZKInput) → Type} {a : α} {s' : VOLEACTState n}
    (hinv : s'.Inv cfg) {y : α × VOLEACTState n}
    (hy : y ∈ OracleComp.support (pure (a, s') : ProbOracleComp spec (α × VOLEACTState n))) :
    y.2.Inv cfg := by
  rw [OracleComp.eq_of_mem_supportWith_pure hy]
  exact hinv

private theorem inv_of_bind_support {cfg : VOLEACTConfig} {n : ℕ} {α β : Type}
    {spec : (Fin (n + 1) × NIZKInput) → Type}
    {p : ProbOracleComp spec α} {k : α → ProbOracleComp spec (β × VOLEACTState n)}
    (hk : ∀ a y, y ∈ OracleComp.support (k a) → y.2.Inv cfg)
    {y : β × VOLEACTState n} (hy : y ∈ OracleComp.support (p >>= k)) :
    y.2.Inv cfg := by
  obtain ⟨a, _, ha⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
  exact hk a y ha

private theorem inv_of_query_support {cfg : VOLEACTConfig} {n : ℕ} {α : Type}
    {q : Fin (n + 1) × NIZKInput}
    {k : partySpec (n + 1) NIZKInput NIZKOutput q → α × VOLEACTState n}
    (hk : ∀ out, (k out).2.Inv cfg) {y : α × VOLEACTState n}
    (hy : y ∈ OracleComp.support
      (ProbOracleComp.query (spec := partySpec (n + 1) NIZKInput NIZKOutput) q >>=
        fun out => pure (k out))) :
    y.2.Inv cfg :=
  inv_of_bind_support (fun out _ hy' => inv_of_pure_support (hk out) hy') hy


private theorem inv_onInput_issuer_spendRefund (cfg : VOLEACTConfig) {n : ℕ}
    (sid : ℕ) (refund? : Option ℕ) {s : VOLEACTState n} (hinv : s.Inv cfg)
    {y : Option (ACTOutput n) × VOLEACTState n}
    (hy : y ∈ OracleComp.support ((voleACTOnInput cfg 0 (.spendRefund sid refund?)).run s)) :
    y.2.Inv cfg := by
  dsimp only [voleACTOnInput, StateT.run] at hy
  simp only [↓reduceIte] at hy
  cases hget : s.issuerSpends[sid]? with
  | none => simp only [hget] at hy; exact inv_of_pure_support hinv hy
  | some ph =>
    cases ph with
    | pending d =>
      simp only [hget] at hy
      cases hfound : s.findSpentRecord d.ctx d.nf with
      | some _ =>
        simp only [hfound] at hy
        exact inv_of_pure_support
          (hinv.with_nonWallet _ s.issuerIssues _ s.seenAnonHandles) hy
      | none =>
        simp only [hfound] at hy
        cases refund? with
        | none =>
          exact inv_of_pure_support
            (hinv.with_nonWallet _ s.issuerIssues _ s.seenAnonHandles) hy
        | some r =>
          dsimp only at hy
          split_ifs at hy
          · have hfresh := not_mem_spentNullifiers_of_findSpentRecord_eq_none hfound
            cases hsk : s.issuerSK with
            | none => simp only [hsk] at hy; exact inv_of_pure_support hinv hy
            | some _ =>
              simp only [hsk] at hy
              refine inv_of_bind_support (fun σ _ hy' => ?_) hy
              by_cases hfan : fanonCanSendReply cfg d.hAnon
                  (encSpendRepWire (some (r, σ))) s.anon = true
              · simp only [hfan, ↓reduceIte] at hy'
                refine inv_of_pure_support ?_ hy'
                exact ⟨hinv.wallet_ok, hinv.clientIssues_ok, hinv.clientSpends_ok,
                  hinv.pk_none_empty, by
                    simpa only [VOLEACTState.spentNullifiers, List.map_cons] using
                      List.nodup_cons.mpr ⟨hfresh, hinv.spent_nodup⟩⟩
              · simp only [hfan, Bool.false_eq_true, ↓reduceIte] at hy'
                exact inv_of_pure_support hinv hy'
          · exact inv_of_pure_support hinv hy
    | _ => simp only [hget] at hy; exact inv_of_pure_support hinv hy

private theorem inv_onInput_issuer (cfg : VOLEACTConfig) {n : ℕ} (x : ACTInput)
    {s : VOLEACTState n} (hinv : s.Inv cfg) {y : Option (ACTOutput n) × VOLEACTState n}
    (hy : y ∈ OracleComp.support ((voleACTOnInput cfg 0 x).run s)) :
    y.2.Inv cfg := by
  cases x with
  | issueDecide idx accept =>
    dsimp only [voleACTOnInput, StateT.run] at hy
    simp only [↓reduceIte] at hy
    cases hget : s.issuerIssues[idx]? with
    | none => simp only [hget] at hy; exact inv_of_pure_support hinv hy
    | some e =>
      cases hph : e.phase with
      | pending =>
        simp only [hget, hph] at hy
        split_ifs at hy
        · cases hsk : s.issuerSK with
          | none => simp only [hsk] at hy; exact inv_of_pure_support hinv hy
          | some _ =>
            simp only [hsk] at hy
            refine inv_of_bind_support (fun _ _ hy' => ?_) hy
            rw [← hsk] at hy'
            exact inv_of_pure_support
              (hinv.with_nonWallet s.anon _ s.issuerSpends s.seenAnonHandles) hy'
        · exact inv_of_pure_support
            (hinv.with_nonWallet s.anon _ s.issuerSpends s.seenAnonHandles) hy
      | _ => simp only [hget, hph] at hy; exact inv_of_pure_support hinv hy
  | spendRefund sid refund? => exact inv_onInput_issuer_spendRefund cfg sid refund? hinv hy
  | _ =>
    dsimp only [voleACTOnInput, StateT.run] at hy
    simp only [↓reduceIte] at hy
    exact inv_of_pure_support hinv hy

private theorem inv_onInput_client_spendReq (cfg : VOLEACTConfig) {n : ℕ} {i : Fin (n + 1)}
    (hi : i ≠ 0) (noteId : ℕ) (ctx : List Bool) (debit : ℕ)
    {s : VOLEACTState n} (hinv : s.Inv cfg) {y : Option (ACTOutput n) × VOLEACTState n}
    (hy : y ∈ OracleComp.support ((voleACTOnInput cfg i (.spendReq noteId ctx debit)).run s)) :
    y.2.Inv cfg := by
  dsimp only [voleACTOnInput, StateT.run] at hy
  simp only [hi, ↓reduceIte] at hy
  split_ifs at hy
  · cases hpk : s.issuerPK with
    | none => simp only [hpk] at hy; exact inv_of_pure_support hinv hy
    | some pk =>
      cases hfind : findVOLEACTNoteIdx (s.wallets i) noteId ctx with
      | none => simp only [hpk, hfind] at hy; exact inv_of_pure_support hinv hy
      | some p =>
        simp only [hpk, hfind] at hy
        by_cases hcan : p.1.canSpend (cfg.maxCredit s.secParam) debit = true
        · simp only [hcan, ↓reduceIte] at hy
          have hlt : p.1.balance - debit < cfg.maxCredit s.secParam := by
            rw [VOLEACTNote.canSpend, decide_eq_true_eq] at hcan
            exact hcan.2.2.2.2
          refine inv_of_bind_support (fun nf' _ hy1 =>
            inv_of_bind_support (fun r' _ hy2 =>
              inv_of_query_support (fun out => ?_) hy2) hy1) hy
          cases out with
          | none => exact hinv
          | some o =>
            cases o with
            | proveHandle hP =>
              refine ⟨fun j note hm => hinv.wallet_ok_of_pk hpk j note hm,
                hinv.clientIssues_ok,
                fun e he => (List.mem_append.mp he).elim (hinv.clientSpends_ok e)
                  (fun heq => ?_),
                fun h => (by cases h), hinv.spent_nodup⟩
              rw [List.mem_singleton] at heq
              subst heq
              exact ⟨hlt, rfl⟩
            | _ => exact hinv
        · simp only [hcan] at hy
          exact inv_of_pure_support hinv hy
  · exact inv_of_pure_support hinv hy

private theorem inv_onInput_client (cfg : VOLEACTConfig) {n : ℕ} {i : Fin (n + 1)}
    (hi : i ≠ 0) (x : ACTInput) {s : VOLEACTState n} (hinv : s.Inv cfg)
    {y : Option (ACTOutput n) × VOLEACTState n}
    (hy : y ∈ OracleComp.support ((voleACTOnInput cfg i x).run s)) :
    y.2.Inv cfg := by
  cases x with
  | issueReq ctx amt =>
    dsimp only [voleACTOnInput, StateT.run] at hy
    simp only [hi, ↓reduceIte] at hy
    by_cases hg : (decide (ctx.length ≤ cfg.ctxBound s.secParam) &&
        decide (1 ≤ amt ∧ amt < cfg.maxCredit s.secParam)) = true
    · simp only [hg, ↓reduceIte] at hy
      obtain ⟨_, hpos, hamt⟩ := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
        exact hg
      refine inv_of_bind_support (fun nf _ hy1 =>
        inv_of_bind_support (fun r _ hy2 =>
          inv_of_query_support (fun out => ?_) hy2) hy1) hy
      cases out with
      | none => exact hinv
      | some o =>
        cases o with
        | proveHandle hP =>
          refine ⟨hinv.wallet_ok, fun e he => (List.mem_append.mp he).elim
            (hinv.clientIssues_ok e) (fun heq => ?_),
            hinv.clientSpends_ok, hinv.pk_none_empty, hinv.spent_nodup⟩
          rw [List.mem_singleton] at heq
          subst heq
          exact ⟨hpos, hamt, rfl⟩
        | _ => exact hinv
    · simp only [hg] at hy
      exact inv_of_pure_support hinv hy
  | spendReq noteId ctx debit => exact inv_onInput_client_spendReq cfg hi noteId ctx debit hinv hy
  | _ =>
    dsimp only [voleACTOnInput, StateT.run] at hy
    simp only [hi, ↓reduceIte] at hy
    exact inv_of_pure_support hinv hy

/-- Handler-level invariant preservation for `voleACTOnInput`: every state in the support of any
party-port activation (across all `fnizk` replies and private coins) preserves `VOLEACTState.Inv`.
-/
theorem voleACTOnInput_preserves_inv (cfg : VOLEACTConfig) {n : ℕ} (i : Fin (n + 1))
    (x : ACTInput) {s : VOLEACTState n} (hinv : s.Inv cfg)
    {y : Option (ACTOutput n) × VOLEACTState n}
    (hy : y ∈ OracleComp.support ((voleACTOnInput cfg i x).run s)) :
    y.2.Inv cfg := by
  by_cases hi : i = 0
  · subst hi; exact inv_onInput_issuer cfg x hinv hy
  · exact inv_onInput_client cfg hi x hinv hy

private theorem inv_onNet_clientSendIssue {cfg : VOLEACTConfig} {n : ℕ} (reqId : ℕ)
    {s : VOLEACTState n} (hinv : s.Inv cfg) {y : ACTNetR n × VOLEACTState n}
    (hy : y ∈ OracleComp.support ((voleACTOnNet cfg (.clientSendIssue reqId)).run s)) :
    y.2.Inv cfg := by
  dsimp only [voleACTOnNet, StateT.run] at hy
  cases hget : s.clientIssues[reqId]? with
  | none => simp only [hget] at hy; exact inv_of_pure_support hinv hy
  | some e =>
    have hok := hinv.clientIssues_ok e (List.mem_of_getElem? hget)
    rcases e with ⟨_, ph⟩
    cases ph with
    | awaitProof =>
      simp only [hget] at hy
      refine inv_of_query_support (fun out => ?_) hy
      cases out with
      | some o => cases o <;> first | exact hinv.set_clientIssues hok s.issuerIssues | exact hinv
      | none => exact hinv
    | _ => simp only [hget] at hy; exact inv_of_pure_support hinv hy

private theorem inv_onNet_deliverIssueReq {cfg : VOLEACTConfig} {n : ℕ} (reqId : ℕ)
    {s : VOLEACTState n} (hinv : s.Inv cfg) {y : ACTNetR n × VOLEACTState n}
    (hy : y ∈ OracleComp.support ((voleACTOnNet cfg (.deliverIssueReq reqId)).run s)) :
    y.2.Inv cfg := by
  dsimp only [voleACTOnNet, StateT.run] at hy
  by_cases h0 : (0 : Fin (n + 1)) ∉ s.corrupt <;>
    simp only [h0, not_false_eq_true, ↓reduceIte] at hy
  · cases hget : s.clientIssues[reqId]? with
    | none => simp only [hget] at hy; exact inv_of_pure_support hinv hy
    | some e =>
      have hok := hinv.clientIssues_ok e (List.mem_of_getElem? hget)
      rcases e with ⟨_, ph⟩
      cases ph with
      | sentWire =>
        simp only [hget] at hy
        refine inv_of_query_support (fun out => ?_) hy
        cases out with
        | some o => cases o <;> first | exact hinv.set_clientIssues hok _ | exact hinv
        | none => exact hinv
      | _ => simp only [hget] at hy; exact inv_of_pure_support hinv hy
  · exact inv_of_pure_support hinv hy

private theorem inv_onNet_deliverIssueReply {cfg : VOLEACTConfig} {n : ℕ}
    (reqId idx : ℕ) (cs : Option (List Bool)) {s : VOLEACTState n} (hinv : s.Inv cfg)
    {y : ACTNetR n × VOLEACTState n}
    (hy : y ∈ OracleComp.support ((voleACTOnNet cfg (.deliverIssueReply reqId idx cs)).run s)) :
    y.2.Inv cfg := by
  dsimp only [voleACTOnNet, StateT.run] at hy
  rw [OracleComp.eq_of_mem_supportWith_pure hy]
  dsimp only
  cases hget : s.clientIssues[reqId]? with
  | none => exact hinv
  | some e =>
    have hok := hinv.clientIssues_ok e (List.mem_of_getElem? hget)
    rcases e with ⟨_, ph⟩
    cases ph with
    | awaitProof => exact hinv
    | finalized => exact hinv
    | sentWire =>
      dsimp only
      split_ifs
      · exact inv_settleClientIssue hinv _ _ _ _ _ _ _ _ hok.2.1 hok.2.2
      · exact hinv
    | deliveredWire =>
      dsimp only
      split_ifs
      · exact inv_settleClientIssue hinv _ _ _ _ _ _ _ _ hok.2.1 hok.2.2
      · cases s.issuerIssues[idx]? with
        | none => exact hinv
        | some ie =>
          rcases ie with ⟨rid?, _, _, _, _, iph⟩
          cases rid? <;> cases iph <;> dsimp only
          all_goals
            first
            | (split_ifs <;>
                first
                | exact inv_settleClientIssue hinv _ _ _ _ _ _ _ _ hok.2.1 hok.2.2
                | exact hinv)
            | exact hinv

private theorem inv_onNet_clientSendSpend {cfg : VOLEACTConfig} {n : ℕ} (sid : ℕ)
    {s : VOLEACTState n} (hinv : s.Inv cfg) {y : ACTNetR n × VOLEACTState n}
    (hy : y ∈ OracleComp.support ((voleACTOnNet cfg (.clientSendSpend sid)).run s)) :
    y.2.Inv cfg := by
  dsimp only [voleACTOnNet, StateT.run] at hy
  cases hget : s.clientSpends[sid]? with
  | none => simp only [hget] at hy; exact inv_of_pure_support hinv hy
  | some e =>
    have hok := hinv.clientSpends_ok e (List.mem_of_getElem? hget)
    rcases e with ⟨client, ph⟩
    cases ph with
    | awaitProof hP nId ctx d oldNf newNf newC newO newCom =>
      simp only [hget] at hy
      refine inv_of_query_support (fun out => ?_) hy
      cases out with
      | none => exact hinv
      | some o =>
        cases o with
        | proof π =>
          dsimp only
          cases (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) client
              (.sendReq (encSpendReqWire ⟨ctx, oldNf, d, newCom, π⟩)) s.anon).1 with
          | none => exact hinv.with_nonWallet _ s.issuerIssues s.issuerSpends s.seenAnonHandles
          | some ao =>
            cases ao with
            | handle hA => exact hinv.set_clientSpends hok _
            | _ => exact hinv.with_nonWallet _ s.issuerIssues s.issuerSpends s.seenAnonHandles
        | _ => exact hinv
    | _ => simp only [hget] at hy; exact inv_of_pure_support hinv hy

private theorem inv_onNet_issuerPollSpend {cfg : VOLEACTConfig} {n : ℕ} {s : VOLEACTState n}
    (hinv : s.Inv cfg) {y : ACTNetR n × VOLEACTState n}
    (hy : y ∈ OracleComp.support ((voleACTOnNet cfg .issuerPollSpend).run s)) :
    y.2.Inv cfg := by
  dsimp only [voleACTOnNet, StateT.run] at hy
  by_cases h0 : (0 : Fin (n + 1)) ∉ s.corrupt <;>
    simp only [h0, not_false_eq_true, ↓reduceIte] at hy
  · cases hpk : s.issuerPK with
    | none => simp only [hpk] at hy; exact inv_of_pure_support hinv hy
    | some pk =>
      have hpkInv := hinv.with_pk_nonWallet hpk
      cases han : (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0 .pollReq s.anon).1 with
      | none => simp only [hpk, han] at hy; exact inv_of_pure_support (hpkInv _ _ _) hy
      | some r =>
        cases r with
        | req hA payload =>
          simp only [hpk, han] at hy
          by_cases hseen : s.seenAnonHandles.contains hA = true <;>
            simp only [hseen, ↓reduceIte] at hy
          · exact inv_of_pure_support (hpkInv _ _ _) hy
          · by_cases hdom : decide (encSpendReqWire (spendReqWireDecoder.decode payload) =
                payload ∧ (spendReqWireDecoder.decode payload).ctx.length ≤
                  cfg.ctxBound s.secParam ∧
                (spendReqWireDecoder.decode payload).debit < cfg.maxCredit s.secParam) = true <;>
              simp only [hdom, Bool.false_eq_true, ↓reduceIte] at hy
            · cases hrec : VOLEACTState.findSpentRecord (spendReqWireDecoder.decode payload).ctx
                  (spendReqWireDecoder.decode payload).nf s with
              | some _ => simp only [hrec] at hy; exact inv_of_pure_support (hpkInv _ _ _) hy
              | none =>
                simp only [hrec] at hy
                refine inv_of_query_support (fun out => ?_) hy
                cases out with
                | some o => cases o <;> exact hpkInv _ _ _
                | none => exact hpkInv _ _ _
            · exact inv_of_pure_support (hpkInv _ _ _) hy
        | _ => simp only [hpk, han] at hy; exact inv_of_pure_support (hpkInv _ _ _) hy
  · exact inv_of_pure_support hinv hy

private theorem inv_onNet_issuerFinishVerifyIssue {cfg : VOLEACTConfig} {n : ℕ} (idx : ℕ)
    {s : VOLEACTState n} (hinv : s.Inv cfg) {y : ACTNetR n × VOLEACTState n}
    (hy : y ∈ OracleComp.support ((voleACTOnNet cfg (.issuerFinishVerifyIssue idx)).run s)) :
    y.2.Inv cfg := by
  dsimp only [voleACTOnNet, StateT.run] at hy
  cases hget : s.issuerIssues[idx]? with
  | none => simp only [hget] at hy; exact inv_of_pure_support hinv hy
  | some e =>
    cases hph : e.phase with
    | verifying _ =>
      simp only [hget, hph] at hy
      refine inv_of_query_support (fun out => ?_) hy
      cases out with
      | some o =>
        cases o with
        | verified b => cases b <;> exact hinv.with_nonWallet _ _ _ _
        | _ => exact hinv
      | none => exact hinv
    | _ => simp only [hget, hph] at hy; exact inv_of_pure_support hinv hy

private theorem inv_onNet_issuerFinishVerifySpend {cfg : VOLEACTConfig} {n : ℕ} (sid : ℕ)
    {s : VOLEACTState n} (hinv : s.Inv cfg) {y : ACTNetR n × VOLEACTState n}
    (hy : y ∈ OracleComp.support ((voleACTOnNet cfg (.issuerFinishVerifySpend sid)).run s)) :
    y.2.Inv cfg := by
  dsimp only [voleACTOnNet, StateT.run] at hy
  cases hget : s.issuerSpends[sid]? with
  | none => simp only [hget] at hy; exact inv_of_pure_support hinv hy
  | some ph =>
    cases ph with
    | verifying _ d =>
      simp only [hget] at hy
      refine inv_of_query_support (fun out => ?_) hy
      cases out with
      | some o =>
        cases o with
        | verified b =>
          cases b
          · exact hinv.with_nonWallet _ _ _ _
          · dsimp only
            cases s.findSpentRecord d.ctx d.nf <;> exact hinv.with_nonWallet _ _ _ _
        | _ => exact hinv
      | none => exact hinv
    | _ => simp only [hget] at hy; exact inv_of_pure_support hinv hy

private theorem inv_onNet_clientFinishSpend {cfg : VOLEACTConfig} {n : ℕ} (sid : ℕ)
    {s : VOLEACTState n} (hinv : s.Inv cfg) {y : ACTNetR n × VOLEACTState n}
    (hy : y ∈ OracleComp.support ((voleACTOnNet cfg (.clientFinishSpend sid)).run s)) :
    y.2.Inv cfg := by
  dsimp only [voleACTOnNet, StateT.run] at hy
  rw [OracleComp.eq_of_mem_supportWith_pure hy]
  dsimp only
  cases hget : s.clientSpends[sid]? with
  | none => exact hinv
  | some e =>
    have hok := hinv.clientSpends_ok e (List.mem_of_getElem? hget)
    rcases e with ⟨client, ph⟩
    cases ph with
    | awaitReply hA nId ctx _ newNf newC newO newCom =>
      dsimp only
      cases (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) client
          (.pollReply hA) s.anon).1 with
      | none => exact hinv.with_nonWallet _ s.issuerIssues s.issuerSpends s.seenAnonHandles
      | some r =>
        cases r with
        | reply _ =>
          dsimp only
          exact inv_settleClientSpend (hinv.with_nonWallet _ s.issuerIssues s.issuerSpends
            s.seenAnonHandles) _ _ _ _ _ _ _ _ _ hok.1 hok.2
        | _ => exact hinv.with_nonWallet _ s.issuerIssues s.issuerSpends s.seenAnonHandles
    | _ => exact hinv

/-- Handler-level invariant preservation for `voleACTOnNet`: every state in the support of any
network activation preserves `VOLEACTState.Inv`. -/
theorem voleACTOnNet_preserves_inv (cfg : VOLEACTConfig) {n : ℕ} (q : ACTNetQ n)
    {s : VOLEACTState n} (hinv : s.Inv cfg)
    {y : ACTNetR n × VOLEACTState n}
    (hy : y ∈ OracleComp.support ((voleACTOnNet cfg q).run s)) :
    y.2.Inv cfg := by
  cases q with
  | getParams | readIssueReply _ => exact inv_of_pure_support hinv hy
  | anon _ =>
    exact inv_of_pure_support
      (hinv.with_nonWallet _ s.issuerIssues s.issuerSpends s.seenAnonHandles) hy
  | setCorruptPK pk =>
    dsimp only [voleACTOnNet, StateT.run] at hy
    rw [OracleComp.eq_of_mem_supportWith_pure hy]
    dsimp only
    split_ifs with hg
    · have hnone := Option.isNone_iff_eq_none.mp hg.2
      exact ⟨fun j note hm => (by rw [hinv.pk_none_empty hnone j] at hm; cases hm),
        hinv.clientIssues_ok, hinv.clientSpends_ok, fun h => (by cases h), hinv.spent_nodup⟩
    · exact hinv
  | clientSendIssue reqId => exact inv_onNet_clientSendIssue reqId hinv hy
  | deliverIssueReq reqId => exact inv_onNet_deliverIssueReq reqId hinv hy
  | corruptIssueReq _ _ _ _ _ =>
    dsimp only [voleACTOnNet, StateT.run] at hy
    split_ifs at hy
    · refine inv_of_query_support (fun out => ?_) hy
      cases out with
      | some o => cases o <;> exact hinv.with_nonWallet _ _ _ _
      | none => exact hinv
    · exact inv_of_pure_support hinv hy
  | issuerFinishVerifyIssue idx => exact inv_onNet_issuerFinishVerifyIssue idx hinv hy
  | deliverIssueReply reqId idx cs => exact inv_onNet_deliverIssueReply reqId idx cs hinv hy
  | clientSendSpend sid => exact inv_onNet_clientSendSpend sid hinv hy
  | issuerPollSpend => exact inv_onNet_issuerPollSpend hinv hy
  | issuerFinishVerifySpend sid => exact inv_onNet_issuerFinishVerifySpend sid hinv hy
  | clientFinishSpend sid => exact inv_onNet_clientFinishSpend sid hinv hy

/-- Every live wallet note in a `VOLEACTState.Inv` state that passes `VOLEACTNote.canSpend` yields
a valid `actNIZKRel` spend statement and witness for any fresh change nullifier and opening. -/
theorem VOLEACTState.Inv.spend_witness_valid {cfg : VOLEACTConfig} {n : ℕ} {s : VOLEACTState n}
    (hinv : s.Inv cfg) {i : Fin (n + 1)} {old : VOLEACTNote} (hold : old ∈ s.wallets i)
    {pk : List Bool} (hpk : s.issuerPK = some pk) {debit : ℕ}
    (hcan : old.canSpend (cfg.maxCredit s.secParam) debit = true)
    (nf' r' : List Bool) :
    let t' := old.balance - debit
    let c' := actCom cfg.toVOLEACTRelConfig s.secParam s.ck nf' old.ctx t' r'
    actNIZKRel cfg.toVOLEACTRelConfig s.secParam
      (encActNIZKStmt (s.ck, .spend ⟨pk, old.ctx, old.nf, debit, c'⟩))
      (encProofWitness (.spend ⟨old.credit, old.opening, old.refund, old.sig, nf', t', r'⟩)) =
        true := by
  obtain ⟨hcred, href, hcom, hsig⟩ := hinv.wallet_ok i old hold
  rw [VOLEACTNote.canSpend, decide_eq_true_eq, VOLEACTNote.balance] at hcan
  rw [actNIZKRel_spend_iff]
  exact ⟨by rw [hcom]; exact hsig pk hpk, rfl, hcan.2.2.2.1, rfl, hcred, href, hcan.2.2.2.2, hcan.1⟩

/-! ### Concurrent nullifier queuing and phase closure -/

/-- After `resolveSpentEntries cfg record anon l`, no entry in the resulting spend list remains
open (`.verifying`, `.queued`, or `.pending`) for `(record.ctx, record.nf)`. -/
theorem resolveSpentEntries_no_open_nullifier (cfg : VOLEACTConfig) {n : ℕ}
    (record : SpentRecord) (anon : AnonState n) (l : List IssuerSpendPhase) :
    ∀ ph ∈ (resolveSpentEntries cfg record anon l).2,
      ∀ d, ph.openData? = some d → d.ctx ≠ record.ctx ∨ d.nf ≠ record.nf := by
  induction l generalizing anon with
  | nil => intro _ hm; exact (List.not_mem_nil hm).elim
  | cons hd tl ih =>
    intro ph hm d hopen
    simp only [resolveSpentEntries, List.mem_cons] at hm
    rcases hm with rfl | htl
    · cases hd with
      | decided _ =>
        simp only [IssuerSpendPhase.openData?] at hopen
        cases hopen
      | verifying _ d' | queued d' | pending d' =>
        by_cases hmatch : (d'.ctx == record.ctx && d'.nf == record.nf) = true <;>
          simp only [IssuerSpendPhase.openData?, hmatch, Bool.false_eq_true, ↓reduceIte] at hopen
        · cases hopen
        · cases hopen
          simp only [Bool.and_eq_true, beq_iff_eq, not_and] at hmatch
          by_cases hctx : d.ctx = record.ctx
          · exact Or.inr (hmatch hctx)
          · exact Or.inl hctx
    · exact ih _ ph htl d hopen

/-! ### Interface lemmas -/

/-- When `spendRefund sid refund?` runs on a `.pending` spend whose `(ctx, nf)` already has a
recorded `SpentRecord`, it answers `d.hAnon` on `fanon` with
`spentReplyFor record d.debit d.changeCom` (replaying `(record.refund, record.sig)` on a match or
`none` on a conflict) and marks `sid` `.decided`. -/
theorem voleACTOnInput_spendRefund_resolves_spent (cfg : VOLEACTConfig) {n : ℕ}
    (s : VOLEACTState n) (sid : ℕ) (d : IssuerSpendData) (refund? : Option ℕ)
    (hpend : s.issuerSpends[sid]? = some (.pending d))
    {record : SpentRecord} (hfound : s.findSpentRecord d.ctx d.nf = some record) :
    let rep? := spentReplyFor record d.debit d.changeCom
    (voleACTOnInput cfg 0 (.spendRefund sid refund?)).run s =
      pure (none, { s with
        anon := (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0
          (.sendReply d.hAnon (encSpendRepWire rep?)) s.anon).2
        issuerSpends := s.issuerSpends.set sid (.decided (rep?.map Prod.fst)) }) := by
  simp only [voleACTOnInput, StateT.run, ↓reduceIte, hpend, hfound]

/-- When `spendRefund sid none` rejects a `.pending` spend for a fresh `(ctx, nf)`, it answers
`d.hAnon` on `fanon` with `encSpendRepWire none`, marks `sid` `.decided none`, and promotes the
first `.queued` spend for `(d.ctx, d.nf)` via `promoteQueuedNullifier`. -/
theorem voleACTOnInput_spendRefund_reject_promotes_queued (cfg : VOLEACTConfig) {n : ℕ}
    (s : VOLEACTState n) (sid : ℕ) (d : IssuerSpendData)
    (hpend : s.issuerSpends[sid]? = some (.pending d))
    (hfresh : s.findSpentRecord d.ctx d.nf = none) :
    (voleACTOnInput cfg 0 (.spendRefund sid none)).run s =
      pure (none, { s with
        anon := (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0
          (.sendReply d.hAnon (encSpendRepWire none)) s.anon).2
        issuerSpends := promoteQueuedNullifier d.ctx d.nf
          (s.issuerSpends.set sid (.decided none)) }) := by
  simp only [voleACTOnInput, StateT.run, ↓reduceIte, hpend, hfresh]

/-- When `issuerFinishVerifySpend sid` receives a `true` verification verdict for a fresh
`(d.ctx, d.nf)` that already has a `.pending` entry (`s.hasPendingNullifier d.ctx d.nf = true`),
it holds `sid` in `.queued` so the issuer sees at most one `pendingSpend` per `(ctx, nf)`. -/
theorem voleACTOnNet_issuerFinishVerifySpend_queues_concurrent (cfg : VOLEACTConfig) {n : ℕ}
    (s : VOLEACTState n) (sid hVer : ℕ) (d : IssuerSpendData)
    (hver : s.issuerSpends[sid]? = some (.verifying hVer d))
    (hfresh : s.findSpentRecord d.ctx d.nf = none)
    (hhas : s.hasPendingNullifier d.ctx d.nf = true) :
    (voleACTOnNet cfg (.issuerFinishVerifySpend sid)).run s =
      (ProbOracleComp.query (spec := partySpec (n + 1) NIZKInput NIZKOutput)
        (0, .pollVerify hVer) >>= fun out =>
        pure (match out with
          | some (.verified true) =>
            (.ack, { s with issuerSpends := s.issuerSpends.set sid (.queued d) })
          | some (.verified false) =>
            let anon' := (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0
              (.sendReply d.hAnon (encSpendRepWire none)) s.anon).2
            (.ack, { s with
              anon := anon', issuerSpends := s.issuerSpends.set sid (.decided none) })
          | _ => (.ack, s))) := by
  simp only [voleACTOnNet, StateT.run, hver, hfresh, hhas, ↓reduceIte]
  rfl

/-- When `issuerPollSpend` reads an unseen `fanon` handle carrying a valid `SpendReqWire` whose
`(ctx, nf)` already has a recorded `SpentRecord`, it replies immediately on `fanon` with
`spentReplyFor record w.debit w.changeCom` (replaying `some (record.refund, record.sig)` when
`(debit, changeCom)` match or `none` on a conflicting double-spend) without modifying `issuerSpends`
or `spentLedger`. -/
theorem voleACTOnNet_issuerPollSpend_spent (cfg : VOLEACTConfig) {n : ℕ}
    (s : VOLEACTState n) (h0 : (0 : Fin (n + 1)) ∉ s.corrupt) {pk : List Bool}
    (hpk : s.issuerPK = some pk) {hAnon : ℕ} {w : SpendReqWire}
    (hpoll : s.anon.nextDeliveredReq = some (hAnon, encSpendReqWire w))
    (hunseen : hAnon ∉ s.seenAnonHandles)
    (hctx : w.ctx.length ≤ cfg.ctxBound s.secParam)
    (hdeb : w.debit < cfg.maxCredit s.secParam)
    {record : SpentRecord} (hfound : s.findSpentRecord w.ctx w.nf = some record) :
    (voleACTOnNet cfg .issuerPollSpend).run s =
      pure (.ack, { s with
        anon := (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0
          (.sendReply hAnon (encSpendRepWire (spentReplyFor record w.debit w.changeCom))) s.anon).2
        seenAnonHandles := hAnon :: s.seenAnonHandles }) := by
  have hnotc : s.seenAnonHandles.contains hAnon = false :=
    Bool.eq_false_iff.mpr fun hc => hunseen (List.contains_iff_mem.mp hc)
  have hdec : spendReqWireDecoder.decode (encSpendReqWire w) = w :=
    spendReqWireDecoder.decode_enc w
  simp only [voleACTOnNet, StateT.run, h0, hpk, fanonOnInput, hpoll, Option.map_some, hnotc,
    Bool.false_eq_true, hdec, hctx, hdeb, and_self, decide_true, hfound, not_false_eq_true,
    ↓reduceIte]

end Cslib.Crypto.Protocols.UC.VOLEACT
