/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.ACT.PolyTimeEncoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Word-Level `ACT-CONS` Transcript Encoding, Handlers, and Local Runner

Provides the shared field-ordered `ActConsTranscript` encoding, invariant-free additive
state-growth bounds, open and local `ACT-CONS` stateful word handlers (`actConsSignHandlerWord`,
`actConsLocalHandlerWord`), and the uniform strict-PPT local transcript runner
`runActConsTranscriptWord` together with its exact `PMF` law equality against
`runActConsTranscript`.

Ordering `pendingRef` before `refunds` inside `encActConsTranscript` gives `pendingRef` frame
weight `2` and `refunds` weight `1`, so clearing a one-shot handle `pendingRef.set rid none`
while prepending the resulting `ActRefundRecord` to `refunds` strictly cancels the `ctxIss` and
`cNext` terms and bounds per-call encoded state growth solely by the caller input and query word.

## Main definitions

* `Cslib.Crypto.AnonymousToken.MintPresent.encActIssueRecord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.encActSpendRecord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.encActRefundRecord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.encActPendingRefEntry`,
  `Cslib.Crypto.AnonymousToken.MintPresent.encActConsTranscript`: transcript record encodings.
* `Cslib.Crypto.AnonymousToken.MintPresent.actConsSignHandlerWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.actConsLocalHandlerWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.runActConsTranscriptWord`: open and local word-level
  `ACT-CONS` handlers and transcript runner.

## Main results

* `Cslib.Crypto.AnonymousToken.MintPresent.isOraclePPTOn_actConsSignHandlerWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.isPPTOn_actConsLocalHandlerWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.isPPTOn_runActConsTranscriptWord`: uniform strict-PPT
  and strict oracle-PPT certificates.
* `Cslib.Crypto.AnonymousToken.MintPresent.eval_runActConsTranscriptWord_eq`: exact `PMF` law
  equality between `runActConsTranscriptWord` and `runActConsTranscript`.
-/

@[expose] public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 1. Transcript encodings and additive state-growth bounds -/

section TranscriptEncodings

/-- Framed encoding of `ActIssueRecord wordActCarriers`. -/
enc_structure encActIssueRecord : ActIssueRecord wordActCarriers where
  ctxIss : encBits, amount : encNat, c : encBits, proof : encBits

attribute [fun_prop] encActIssueRecord_ctxIss_polyTime encActIssueRecord_amount_polyTime
  encActIssueRecord_c_polyTime encActIssueRecord_proof_polyTime encActIssueRecord_mk_polyTime

/-- Framed encoding of `ActSpendRecord wordActCarriers`. -/
enc_structure encActSpendRecord : ActSpendRecord wordActCarriers where
  stmt : encActSpendStmt, proof : encBits

attribute [fun_prop] encActSpendRecord_stmt_polyTime encActSpendRecord_proof_polyTime
  encActSpendRecord_mk_polyTime

/-- Framed encoding of `ActRefundRecord wordActCarriers`. -/
enc_structure encActRefundRecord : ActRefundRecord wordActCarriers where
  rid : encNat, ctxIss : encBits, cNext : encBits, amount : encNat

attribute [fun_prop] encActRefundRecord_rid_polyTime encActRefundRecord_ctxIss_polyTime
  encActRefundRecord_cNext_polyTime encActRefundRecord_amount_polyTime
  encActRefundRecord_mk_polyTime

/-- Framed encoding of one `pendingRef` slot in `ActConsTranscript wordActCarriers`. -/
abbrev encActPendingRefEntry :
    Option (List Bool × ActRefundState (List Bool) (List Bool)) ↪ List Bool :=
  encSilentOption (encProd encBits encActRefundState)

/-- Equivalence reordering `ActConsTranscript` fields so `pendingRef` precedes `refunds`,
giving `pendingRef` frame weight `2` and `refunds` weight `1` for invariant-free state growth. -/
def actConsTranscriptEquiv :
    ActConsTranscript wordActCarriers ≃
      List (ActIssueRecord wordActCarriers) ×
      List (ActSpendRecord wordActCarriers) ×
      List (Option (List Bool × ActRefundState (List Bool) (List Bool))) ×
      List (ActRefundRecord wordActCarriers) where
  toFun tr := (tr.issues, tr.spends, tr.pendingRef, tr.refunds)
  invFun := fun (issues, spends, pendingRef, refunds) => ⟨issues, spends, refunds, pendingRef⟩
  left_inv _ := rfl
  right_inv := fun (_, _, _, _) => rfl

/-- Field-ordered framed encoding of `ActConsTranscript wordActCarriers`. -/
abbrev encActConsTranscript : ActConsTranscript wordActCarriers ↪ List Bool :=
  encOfEquiv actConsTranscriptEquiv
    (encProd (encList encActIssueRecord)
      (encProd (encList encActSpendRecord)
        (encProd (encList encActPendingRefEntry) (encList encActRefundRecord))))

/-- Unfolding equation for `encActConsTranscript`. -/
theorem encActConsTranscript_apply (tr : ActConsTranscript wordActCarriers) :
    encActConsTranscript tr =
      encProd (encList encActIssueRecord)
        (encProd (encList encActSpendRecord)
          (encProd (encList encActPendingRefEntry) (encList encActRefundRecord)))
        (tr.issues, tr.spends, tr.pendingRef, tr.refunds) := rfl

/-- Unfolding equation for `encActConsQuery`. -/
theorem encActConsQuery_apply (q : ACT.ConsQuery wordActTypes) :
    encActConsQuery q = encActConsQuerySum (actConsQueryEquiv q) := rfl

private theorem computableInPolyTime_actConsTranscript_toFun :
    ComputableInPolyTime actConsTranscriptEquiv encActConsTranscript
      (encProd (encList encActIssueRecord)
        (encProd (encList encActSpendRecord)
          (encProd (encList encActPendingRefEntry) (encList encActRefundRecord)))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computableInPolyTime_actConsTranscript_invFun :
    ComputableInPolyTime actConsTranscriptEquiv.symm
      (encProd (encList encActIssueRecord)
        (encProd (encList encActSpendRecord)
          (encProd (encList encActPendingRefEntry) (encList encActRefundRecord))))
      encActConsTranscript :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Polynomial-time projection `ActConsTranscript.issues`. -/
@[fun_prop]
theorem encActConsTranscript_issues_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → ActConsTranscript wordActCarriers}
    (hf : ComputableInPolyTime f encIn encActConsTranscript) :
    ComputableInPolyTime (fun a => (f a).issues) encIn (encList encActIssueRecord) :=
  (ComputableInPolyTime.fst _ _).comp (computableInPolyTime_actConsTranscript_toFun.comp hf)

/-- Polynomial-time projection `ActConsTranscript.spends`. -/
@[fun_prop]
theorem encActConsTranscript_spends_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → ActConsTranscript wordActCarriers}
    (hf : ComputableInPolyTime f encIn encActConsTranscript) :
    ComputableInPolyTime (fun a => (f a).spends) encIn (encList encActSpendRecord) :=
  ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).comp
    (computableInPolyTime_actConsTranscript_toFun.comp hf)

/-- Polynomial-time projection `ActConsTranscript.pendingRef`. -/
@[fun_prop]
theorem encActConsTranscript_pendingRef_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → ActConsTranscript wordActCarriers}
    (hf : ComputableInPolyTime f encIn encActConsTranscript) :
    ComputableInPolyTime (fun a => (f a).pendingRef) encIn (encList encActPendingRefEntry) :=
  ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    (ComputableInPolyTime.snd _ _))).comp (computableInPolyTime_actConsTranscript_toFun.comp hf)

/-- Polynomial-time projection `ActConsTranscript.refunds`. -/
@[fun_prop]
theorem encActConsTranscript_refunds_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → ActConsTranscript wordActCarriers}
    (hf : ComputableInPolyTime f encIn encActConsTranscript) :
    ComputableInPolyTime (fun a => (f a).refunds) encIn (encList encActRefundRecord) :=
  ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
    (ComputableInPolyTime.snd _ _))).comp (computableInPolyTime_actConsTranscript_toFun.comp hf)

/-- Polynomial-time constructor `ActConsTranscript.mk`. -/
@[fun_prop]
theorem encActConsTranscript_mk_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {fIss : γ → List (ActIssueRecord wordActCarriers)}
    {fSp : γ → List (ActSpendRecord wordActCarriers)}
    {fRef : γ → List (ActRefundRecord wordActCarriers)}
    {fPend : γ → List (Option (List Bool × ActRefundState (List Bool) (List Bool)))}
    (hIss : ComputableInPolyTime fIss encIn (encList encActIssueRecord))
    (hSp : ComputableInPolyTime fSp encIn (encList encActSpendRecord))
    (hRef : ComputableInPolyTime fRef encIn (encList encActRefundRecord))
    (hPend : ComputableInPolyTime fPend encIn (encList encActPendingRefEntry)) :
    ComputableInPolyTime (fun a => (⟨fIss a, fSp a, fRef a, fPend a⟩ :
      ActConsTranscript wordActCarriers)) encIn encActConsTranscript :=
  computableInPolyTime_actConsTranscript_invFun.comp
    (hIss.prod (hSp.prod (hPend.prod hRef)))

/-- `ActConsTranscript.signedPairs` is computable in plain polynomial time. -/
theorem computableInPolyTime_signedPairs (proofFreeIssue : Bool) :
    ComputableInPolyTime
      (fun tr : ActConsTranscript wordActCarriers => tr.signedPairs proofFreeIssue)
      encActConsTranscript (encList encActTagPair) := by
  have h1 : ComputableInPolyTime
      (fun tr : ActConsTranscript wordActCarriers =>
        tr.issues.map fun i => (⟨i.c, actIssueAttr proofFreeIssue i.amount i.ctxIss⟩ :
          ActTagPair (List Bool) (List Bool)))
      encActConsTranscript (encList encActTagPair) :=
    ComputableInPolyTime.mapWith (encP := encBool) (encA := encActIssueRecord)
      (encB := encActTagPair)
      (f := fun p : Bool × ActIssueRecord wordActCarriers =>
        ⟨p.2.c, actIssueAttr proofFreeIssue p.2.amount p.2.ctxIss⟩)
      (by realize_ppt) (ComputableInPolyTime.const true) (by fun_prop)
  have h2 : ComputableInPolyTime
      (fun tr : ActConsTranscript wordActCarriers =>
        tr.refunds.map fun r => (⟨r.cNext, ⟨false, r.amount, r.ctxIss⟩⟩ :
          ActTagPair (List Bool) (List Bool)))
      encActConsTranscript (encList encActTagPair) :=
    ComputableInPolyTime.mapWith (encP := encBool) (encA := encActRefundRecord)
      (encB := encActTagPair)
      (f := fun p : Bool × ActRefundRecord wordActCarriers =>
        ⟨p.2.cNext, ⟨false, p.2.amount, p.2.ctxIss⟩⟩)
      (by realize_ppt) (ComputableInPolyTime.const true) (by fun_prop)
  exact ComputableInPolyTime.listAppend' h1 h2

private theorem length_encActConsTranscript_issue
    (tr : ActConsTranscript wordActCarriers) (rec : ActIssueRecord wordActCarriers) :
    (encActConsTranscript { tr with issues := rec :: tr.issues }).length ≤
      (encActConsTranscript tr).length + 4 * (encActIssueRecord rec).length + 2 := by
  enc_len [encActConsTranscript_apply]

private theorem length_encActConsTranscript_spend
    (tr : ActConsTranscript wordActCarriers) (rec : ActSpendRecord wordActCarriers)
    (ctxIss cNext : List Bool) :
    (encActConsTranscript { tr with
      spends := tr.spends ++ [rec]
      pendingRef := tr.pendingRef ++ [some (ctxIss, ⟨cNext, ctxIss⟩)] }).length ≤
      (encActConsTranscript tr).length +
        4 * (encActSpendRecord rec).length +
        4 * (encActPendingRefEntry (some (ctxIss, ⟨cNext, ctxIss⟩))).length + 4 := by
  have hsp := AnonymousToken.length_encList_append_singleton encActSpendRecord tr.spends rec
  have hpr := AnonymousToken.length_encList_append_singleton encActPendingRefEntry tr.pendingRef
    (some (ctxIss, ⟨cNext, ctxIss⟩))
  enc_len [encActConsTranscript_apply, hsp, hpr]

private theorem length_encActConsTranscript_clearPending
    (tr : ActConsTranscript wordActCarriers) (rid : ℕ)
    (ctxIss : List Bool) (refSt : ActRefundState (List Bool) (List Bool))
    (hget : tr.pendingRef[rid]? = some (some (ctxIss, refSt))) :
    (encActConsTranscript { tr with pendingRef := tr.pendingRef.set rid none }).length ≤
      (encActConsTranscript tr).length := by
  have hset := length_encList_set_eq encActPendingRefEntry tr.pendingRef rid
    (some (ctxIss, refSt)) none hget
  have h1 : (encActPendingRefEntry none).length = 0 := by
    simp [encActPendingRefEntry, encSilentOption_none]
  have h2 : 0 ≤ (encActPendingRefEntry (some (ctxIss, refSt))).length := Nat.zero_le _
  enc_len [encActConsTranscript_apply]

private theorem length_encActConsTranscript_refund
    (tr : ActConsTranscript wordActCarriers) (rid amount : ℕ)
    (ctxIss : List Bool) (refSt : ActRefundState (List Bool) (List Bool))
    (hget : tr.pendingRef[rid]? = some (some (ctxIss, refSt))) :
    (encActConsTranscript { tr with
      pendingRef := tr.pendingRef.set rid none
      refunds := ⟨rid, ctxIss, refSt.cNext, amount⟩ :: tr.refunds }).length ≤
      (encActConsTranscript tr).length +
        4 * (encNat rid).length + 2 * (encNat amount).length := by
  have hset := length_encList_set_eq encActPendingRefEntry tr.pendingRef rid
    (some (ctxIss, refSt)) none hget
  have hnone : (encActPendingRefEntry none).length = 0 := by
    simp [encActPendingRefEntry, encSilentOption_none]
  have hsome : 2 * ctxIss.length + 2 * refSt.cNext.length + 3 ≤
      (encActPendingRefEntry (some (ctxIss, refSt))).length := by
    change 2 * ctxIss.length + 2 * refSt.cNext.length + 3 ≤
      (encSilentOption (encProd encBits encActRefundState) (some (ctxIss, refSt))).length
    rw [encSilentOption_some, List.length_cons]
    enc_len [encActRefundState_apply]
  have href : (encActRefundRecord ⟨rid, ctxIss, refSt.cNext, amount⟩).length =
      2 * (encNat rid).length + 2 * ctxIss.length + 2 * refSt.cNext.length +
        (encNat amount).length + 3 := by
    enc_len [encActRefundRecord_apply]
  enc_len [encActConsTranscript_apply]

/-- Unified per-query encoded transcript-length growth bound covering every branch of both
`actConsSignHandlerWord` and `actConsLocalHandlerWord` with no transcript invariant. -/
theorem actConsTranscript_growth_of_query
    (pk : List Bool) (q : ACT.ConsQuery wordActTypes)
    (tr tr' : ActConsTranscript wordActCarriers) (D : ℕ)
    (hD : (encActConsQuery q).length ≤ D)
    (hstep :
      tr' = tr ∨
      (∃ ireq c₀ ctxIss, q = .issue ireq c₀ ctxIss ∧
        tr' = { tr with issues := ⟨ctxIss, c₀, ireq.c, ireq.proof⟩ :: tr.issues }) ∨
      (∃ sreq ctxIss chal, q = .spend sreq ctxIss chal ∧
        tr' = { tr with
          spends := tr.spends ++ [⟨⟨pk, ctxIss, chal, sreq.nf, sreq.debit, sreq.cNext⟩,
            sreq.proof⟩]
          pendingRef := tr.pendingRef ++ [some (ctxIss, ⟨sreq.cNext, ctxIss⟩)] }) ∨
      (∃ rid amount ctxIss refSt, q = .refund rid amount ∧
        tr.pendingRef[rid]? = some (some (ctxIss, refSt)) ∧
        (tr' = { tr with pendingRef := tr.pendingRef.set rid none } ∨
         tr' = { tr with
           pendingRef := tr.pendingRef.set rid none
           refunds := ⟨rid, ctxIss, refSt.cNext, amount⟩ :: tr.refunds }))) :
    (encActConsTranscript tr').length ≤
      (encActConsTranscript tr).length + 16 * pk.length + 32 * D + 100 := by
  rcases hstep with rfl | ⟨ireq, c₀, ctxIss, rfl, rfl⟩ |
    ⟨sreq, ctxIss, chal, rfl, rfl⟩ | ⟨rid, amount, ctxIss, refSt, rfl, hget, href⟩
  · omega
  · have hlen := length_encActConsTranscript_issue tr ⟨ctxIss, c₀, ireq.c, ireq.proof⟩
    change (encActConsQuerySum (.inl (ireq, c₀, ctxIss))).length ≤ D at hD
    enc_len [encActConsQuerySum, encActIssueRequest_apply, encActIssueRecord_apply] at hD hlen ⊢
  · have hlen := length_encActConsTranscript_spend tr
      ⟨⟨pk, ctxIss, chal, sreq.nf, sreq.debit, sreq.cNext⟩, sreq.proof⟩ ctxIss sreq.cNext
    have hpe : (encActPendingRefEntry (some (ctxIss, ⟨sreq.cNext, ctxIss⟩))).length =
        (encProd encBits encActRefundState (ctxIss, ⟨sreq.cNext, ctxIss⟩)).length + 1 := by
      simp [encActPendingRefEntry, encSilentOption_some]
    change (encActConsQuerySum (.inr (.inl (sreq, ctxIss, chal)))).length ≤ D at hD
    enc_len [encActConsQuerySum, encActSpendRequest_apply, encActSpendRecord_apply,
      encActSpendStmt_apply, encActRefundState_apply] at hD hpe hlen ⊢
  · rcases href with rfl | rfl
    · have hlen := length_encActConsTranscript_clearPending tr rid ctxIss refSt hget
      omega
    · have hlen := length_encActConsTranscript_refund tr rid amount ctxIss refSt hget
      change (encActConsQuerySum (.inr (.inr (rid, amount)))).length ≤ D at hD
      enc_len [encActConsQuerySum] at hD hlen ⊢

private theorem isOraclePPTOn_actConsQueryCases {Caller β Op : Type} [DecidableEq Op]
    {encIn : Caller ↪ List Bool} {encOut : β ↪ List Bool}
    {q : Caller → ACT.ConsQuery wordActTypes}
    (hq : ComputableInPolyTime q encIn encActConsQuery)
    {onIssue : Caller → ActIssueRequest (List Bool) (List Bool) → ℕ → List Bool →
      FunctionOracleComp Op β}
    {onSpend : Caller → ActSpendRequest (List Bool) (List Bool) (List Bool) →
      List Bool → List Bool → FunctionOracleComp Op β}
    {onRefund : Caller → ℕ → ℕ → FunctionOracleComp Op β}
    (hIssue : IsOraclePPTOn
      (encProd encIn (encProd encActIssueRequest (encProd encNat encBits))) encOut
      (fun p => onIssue p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hSpend : IsOraclePPTOn
      (encProd encIn (encProd encActSpendRequest (encProd encBits encBits))) encOut
      (fun p => onSpend p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hRefund : IsOraclePPTOn (encProd encIn (encProd encNat encNat)) encOut
      (fun p => onRefund p.1 p.2.1 p.2.2)) :
    IsOraclePPTOn encIn encOut fun a => match q a with
      | .issue req c₀ ctxIss => onIssue a req c₀ ctxIss
      | .spend req ctxIss chal => onSpend a req ctxIss chal
      | .refund rid amount => onRefund a rid amount := by
  have hsum : ComputableInPolyTime (fun a => actConsQueryEquiv (q a)) encIn encActConsQuerySum :=
    (ComputableInPolyTime.of_eq (f := actConsQueryEquiv) (encOut := encActConsQuerySum)
      fun _ => rfl).comp hq
  exact (IsOraclePPTOn.sumElim hsum hIssue (IsOraclePPTOn.sumElimSnd hSpend hRefund)).of_eq
    fun a => by cases q a <;> rfl

private theorem isPPTOn_actConsQueryCases {Caller β : Type}
    {encIn : Caller ↪ List Bool} {encOut : β ↪ List Bool}
    {q : Caller → ACT.ConsQuery wordActTypes}
    (hq : ComputableInPolyTime q encIn encActConsQuery)
    {onIssue : Caller → ActIssueRequest (List Bool) (List Bool) → ℕ → List Bool → ProbComp β}
    {onSpend : Caller → ActSpendRequest (List Bool) (List Bool) (List Bool) →
      List Bool → List Bool → ProbComp β}
    {onRefund : Caller → ℕ → ℕ → ProbComp β}
    (hIssue : IsPPTOn
      (encProd encIn (encProd encActIssueRequest (encProd encNat encBits))) encOut
      (fun p => onIssue p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hSpend : IsPPTOn
      (encProd encIn (encProd encActSpendRequest (encProd encBits encBits))) encOut
      (fun p => onSpend p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hRefund : IsPPTOn (encProd encIn (encProd encNat encNat)) encOut
      (fun p => onRefund p.1 p.2.1 p.2.2)) :
    IsPPTOn encIn encOut fun a => match q a with
      | .issue req c₀ ctxIss => onIssue a req c₀ ctxIss
      | .spend req ctxIss chal => onSpend a req ctxIss chal
      | .refund rid amount => onRefund a rid amount := by
  apply IsOraclePPTOn.isPPTOn
  exact (isOraclePPTOn_actConsQueryCases (Op := Empty) hq
    hIssue.isOraclePPTOn hSpend.isOraclePPTOn hRefund.isOraclePPTOn).of_eq
    fun a => by cases q a <;> rfl

end TranscriptEncodings

/-! ### 2. Word-level `ACT-CONS` handlers and local transcript runner -/

section Handlers

/-- Open word-level stateful `ACT-CONS` handler forwarding every accepted `.issue` and `.refund`
signing query to the external `Unit` signing oracle with `sigBound` truncation while maintaining
the exact `ActConsTranscript wordActCarriers`. -/
def actConsSignHandlerWord (cfg : WordActConfig) (sigBound : ℕ → ℕ → ℕ)
    (n : ℕ) (ck pk : List Bool) (req : Unit × List Bool)
    (tr : ActConsTranscript wordActCarriers) :
    FunctionOracleComp Unit (List Bool × ActConsTranscript wordActCarriers) :=
  match actConsQueryDecoder.decode req.2 with
  | .issue ireq c₀ ctxIss =>
    if !(decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit n) && actValidInitCredit (cfg.toTyped n ck) c₀ &&
        cfg.issueSys.verify n ck (encActIssueStmt ⟨ctxIss, c₀, ireq.c⟩) ireq.proof) then
      pure (encSilentOption encActIssueResponse none, tr)
    else do
      let tgt := cfg.tag n ck ireq.c (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)
      let σ ← List.take (sigBound n tgt.length) <$> ProbOracleComp.query ((), tgt)
      return (encSilentOption encActIssueResponse (some ⟨c₀, σ⟩),
        { tr with issues := ⟨ctxIss, c₀, ireq.c, ireq.proof⟩ :: tr.issues })
  | .spend sreq ctxIss chal =>
    let stmt : ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
      ⟨pk, ctxIss, chal, sreq.nf, sreq.debit, sreq.cNext⟩
    if !(decide (sreq.debit ≤ cfg.maxCredit n) &&
        cfg.spendSys.verify n ck (encActSpendStmt stmt) sreq.proof) then
      pure (encSilentOption encActSpendReply none, tr)
    else if decide ((ctxIss, sreq.nf) ∈ tr.spends.map fun s => (s.stmt.ctxIss, s.stmt.nf)) then
      pure (encSilentOption encActSpendReply none, tr)
    else
      let rid := tr.pendingRef.length
      pure (encSilentOption encActSpendReply (some ⟨sreq.nf, sreq.debit, rid⟩),
        { tr with
          spends := tr.spends ++ [⟨stmt, sreq.proof⟩]
          pendingRef := tr.pendingRef ++ [some (ctxIss, ⟨sreq.cNext, ctxIss⟩)] })
  | .refund rid amount =>
    match tr.pendingRef[rid]? with
    | none => pure (encSilentOption encActSpendResponse none, tr)
    | some slot =>
      match slot with
      | none => pure (encSilentOption encActSpendResponse none, tr)
      | some entry =>
        let (ctxIss, refSt) := entry
        let tr' := { tr with pendingRef := tr.pendingRef.set rid none }
        if !decide (amount ≤ cfg.maxCredit n) then
          pure (encSilentOption encActSpendResponse none, tr')
        else do
          let tgt := cfg.tag n ck refSt.cNext ⟨false, amount, refSt.ctxIss⟩
          let σ ← List.take (sigBound n tgt.length) <$> ProbOracleComp.query ((), tgt)
          return (encSilentOption encActSpendResponse (some ⟨amount, σ⟩),
            { tr' with refunds := ⟨rid, ctxIss, refSt.cNext, amount⟩ :: tr'.refunds })

/-- Closed `ProbComp` word-level stateful `ACT-CONS` handler signing locally under `sk` via
`cfg.sig.sign sk` (no `sigBound` needed). -/
def actConsLocalHandlerWord (cfg : WordActConfig)
    (n : ℕ) (ck pk sk : List Bool) (req : Unit × List Bool)
    (tr : ActConsTranscript wordActCarriers) :
    ProbComp (List Bool × ActConsTranscript wordActCarriers) :=
  match actConsQueryDecoder.decode req.2 with
  | .issue ireq c₀ ctxIss =>
    if !(decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit n) && actValidInitCredit (cfg.toTyped n ck) c₀ &&
        cfg.issueSys.verify n ck (encActIssueStmt ⟨ctxIss, c₀, ireq.c⟩) ireq.proof) then
      pure (encSilentOption encActIssueResponse none, tr)
    else do
      let tgt := cfg.tag n ck ireq.c (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)
      let σ ← cfg.sig.sign sk tgt
      return (encSilentOption encActIssueResponse (some ⟨c₀, σ⟩),
        { tr with issues := ⟨ctxIss, c₀, ireq.c, ireq.proof⟩ :: tr.issues })
  | .spend sreq ctxIss chal =>
    let stmt : ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
      ⟨pk, ctxIss, chal, sreq.nf, sreq.debit, sreq.cNext⟩
    if !(decide (sreq.debit ≤ cfg.maxCredit n) &&
        cfg.spendSys.verify n ck (encActSpendStmt stmt) sreq.proof) then
      pure (encSilentOption encActSpendReply none, tr)
    else if decide ((ctxIss, sreq.nf) ∈ tr.spends.map fun s => (s.stmt.ctxIss, s.stmt.nf)) then
      pure (encSilentOption encActSpendReply none, tr)
    else
      let rid := tr.pendingRef.length
      pure (encSilentOption encActSpendReply (some ⟨sreq.nf, sreq.debit, rid⟩),
        { tr with
          spends := tr.spends ++ [⟨stmt, sreq.proof⟩]
          pendingRef := tr.pendingRef ++ [some (ctxIss, ⟨sreq.cNext, ctxIss⟩)] })
  | .refund rid amount =>
    match tr.pendingRef[rid]? with
    | none => pure (encSilentOption encActSpendResponse none, tr)
    | some slot =>
      match slot with
      | none => pure (encSilentOption encActSpendResponse none, tr)
      | some entry =>
        let (ctxIss, refSt) := entry
        let tr' := { tr with pendingRef := tr.pendingRef.set rid none }
        if !decide (amount ≤ cfg.maxCredit n) then
          pure (encSilentOption encActSpendResponse none, tr')
        else do
          let tgt := cfg.tag n ck refSt.cNext ⟨false, amount, refSt.ctxIss⟩
          let σ ← cfg.sig.sign sk tgt
          return (encSilentOption encActSpendResponse (some ⟨amount, σ⟩),
            { tr' with refunds := ⟨rid, ctxIss, refSt.cNext, amount⟩ :: tr'.refunds })

/-- Local word-level `ACT-CONS` transcript runner sampling `(pk, sk) ← cfg.sig.keyGen n` and
executing `A` against `actConsLocalHandlerWord`. -/
def runActConsTranscriptWord (cfg : WordActConfig) (mode : ACT.VerifiabilityMode)
    (A : WordActConsAdversary) (n : ℕ) (ck : List Bool) :
    ProbComp (List Bool × ActConsTranscript wordActCarriers) := do
  let kp ← cfg.sig.keyGen n
  let vk? : Option (List Bool) := match mode with | .pub => some kp.1 | .priv => none
  let (_, tr) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (actConsLocalHandlerWord cfg n ck kp.1 kp.2))
    (A n (encActKeyInput (ck, kp.1, vk?)))).run ⟨[], [], [], []⟩
  return (kp.1, tr)

private theorem computableInPolyTime_spentNfMem {γ : Type} {encIn : γ ↪ List Bool}
    {fTr : γ → ActConsTranscript wordActCarriers} {fCtx fNf : γ → List Bool}
    (hTr : ComputableInPolyTime fTr encIn encActConsTranscript)
    (hCtx : ComputableInPolyTime fCtx encIn encBits)
    (hNf : ComputableInPolyTime fNf encIn encBits) :
    ComputableInPolyTime
      (fun a => decide ((fCtx a, fNf a) ∈ (fTr a).spends.map fun s => (s.stmt.ctxIss, s.stmt.nf)))
      encIn encBool := by
  have hmap : ComputableInPolyTime
      (fun a => (fTr a).spends.map fun s => (s.stmt.ctxIss, s.stmt.nf))
      encIn (encList (encProd encBits encBits)) :=
    ComputableInPolyTime.mapWith (encP := encBool) (encA := encActSpendRecord)
      (encB := encProd encBits encBits)
      (f := fun p : Bool × ActSpendRecord wordActCarriers => (p.2.stmt.ctxIss, p.2.stmt.nf))
      (by realize_ppt) (ComputableInPolyTime.const true) (by fun_prop)
  exact ComputableInPolyTime.decide_mem hmap (hCtx.prod hNf)

/-- `actConsSignHandlerWord` is uniform strict oracle PPT whenever `sigBound` is unary
polynomial-time. -/
theorem isOraclePPTOn_actConsSignHandlerWord (cfg : WordActConfig)
    {sigBound : ℕ → ℕ → ℕ}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      (encProd encUnary encUnary) encUnary) :
    IsOraclePPTOn
      (encHandlerCall (encProd (encProd encUnary encBits) encBits)
        encUnit encActConsTranscript)
      (encProd encBits encActConsTranscript)
      (fun ⟨caller, req, tr⟩ =>
        actConsSignHandlerWord cfg sigBound caller.1.1 caller.2 caller.1.2 req tr) := by
  dsimp only [actConsSignHandlerWord, encHandlerCall]
  refine isOraclePPTOn_actConsQueryCases
    (q := fun p : ((ℕ × List Bool) × List Bool) × (Unit × List Bool) ×
        ActConsTranscript wordActCarriers => actConsQueryDecoder.decode p.2.1.2)
    (by fun_prop) ?_ ?_ ?_
  · realize_ppt
  · let ESpend := encProd
      (encProd (encProd (encProd encUnary encBits) encBits)
        (encProd (encProd encUnit encBits) encActConsTranscript))
      (encProd encActSpendRequest (encProd encBits encBits))
    have hmem : ComputableInPolyTime
        (fun p : (((ℕ × List Bool) × List Bool) × (Unit × List Bool) ×
            ActConsTranscript wordActCarriers) ×
            (ActSpendRequest (List Bool) (List Bool) (List Bool) × List Bool × List Bool) =>
          decide ((p.2.2.1, p.2.1.nf) ∈ p.1.2.2.spends.map fun s => (s.stmt.ctxIss, s.stmt.nf)))
        ESpend encBool :=
      computableInPolyTime_spentNfMem (by fun_prop) (by fun_prop) (by fun_prop)
    have hlen : ComputableInPolyTime
        (fun p : (((ℕ × List Bool) × List Bool) × (Unit × List Bool) ×
            ActConsTranscript wordActCarriers) ×
            (ActSpendRequest (List Bool) (List Bool) (List Bool) × List Bool × List Bool) =>
          p.1.2.2.pendingRef.length)
        ESpend encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length_list encActPendingRefEntry).comp (by fun_prop))
    realize_ppt
  · realize_ppt

/-- `actConsLocalHandlerWord` is uniform strict PPT. -/
theorem isPPTOn_actConsLocalHandlerWord (cfg : WordActConfig) :
    IsPPTOn
      (encHandlerCall (encProd (encProd encUnary encBits) (encProd encBits encBits))
        encUnit encActConsTranscript)
      (encProd encBits encActConsTranscript)
      (fun ⟨caller, req, tr⟩ =>
        actConsLocalHandlerWord cfg caller.1.1 caller.1.2 caller.2.1 caller.2.2 req tr) := by
  dsimp only [actConsLocalHandlerWord, encHandlerCall]
  refine isPPTOn_actConsQueryCases
    (q := fun p : ((ℕ × List Bool) × List Bool × List Bool) × (Unit × List Bool) ×
        ActConsTranscript wordActCarriers => actConsQueryDecoder.decode p.2.1.2)
    (by fun_prop) ?_ ?_ ?_
  · realize_ppt
  · let ESpend := encProd
      (encProd (encProd (encProd encUnary encBits) (encProd encBits encBits))
        (encProd (encProd encUnit encBits) encActConsTranscript))
      (encProd encActSpendRequest (encProd encBits encBits))
    have hmem : ComputableInPolyTime
        (fun p : (((ℕ × List Bool) × List Bool × List Bool) × (Unit × List Bool) ×
            ActConsTranscript wordActCarriers) ×
            (ActSpendRequest (List Bool) (List Bool) (List Bool) × List Bool × List Bool) =>
          decide ((p.2.2.1, p.2.1.nf) ∈ p.1.2.2.spends.map fun s => (s.stmt.ctxIss, s.stmt.nf)))
        ESpend encBool :=
      computableInPolyTime_spentNfMem (by fun_prop) (by fun_prop) (by fun_prop)
    have hlen : ComputableInPolyTime
        (fun p : (((ℕ × List Bool) × List Bool × List Bool) × (Unit × List Bool) ×
            ActConsTranscript wordActCarriers) ×
            (ActSpendRequest (List Bool) (List Bool) (List Bool) × List Bool × List Bool) =>
          p.1.2.2.pendingRef.length)
        ESpend encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length_list encActPendingRefEntry).comp (by fun_prop))
    realize_ppt
  · realize_ppt

/-- `runActConsTranscriptWord` is uniform strict PPT in `(n, ck)` for every uniform strict
oracle-PPT `WordActConsAdversary`. -/
@[program_certificate]
theorem isPPTOn_runActConsTranscriptWord (cfg : WordActConfig) (mode : ACT.VerifiabilityMode)
    {A : WordActConsAdversary} (hA : IsOraclePPT encUnit A) :
    IsPPTOn (encProd encUnary encBits) (encProd encBits encActConsTranscript)
      (fun p => runActConsTranscriptWord cfg mode A p.1 p.2) := by
  obtain ⟨dc, dd, hdec⟩ := actConsQueryDecoder.computableInPolyTime.polyBounded_length.exists_le
  simp only [encBits_apply] at hdec
  let encCaller : ((ℕ × List Bool) × (List Bool × List Bool)) ↪ List Bool :=
    encProd (encProd encUnary encBits) (encProd encBits encBits)
  let growth (c : (ℕ × List Bool) × (List Bool × List Bool)) (w : List Bool) : ℕ :=
    let B := (encProd encCaller encBits (c, w)).length
    16 * B + 32 * (dc * (B + 1) ^ dd) + 100
  have hrun := hA.run_interpret_preprocess_of_bounded_growth
    (input := encCaller) (operationEncoding := encUnit)
    (stateEncoding := encActConsTranscript)
    (handler := fun c req tr => actConsLocalHandlerWord cfg c.1.1 c.1.2 c.2.1 c.2.2 req tr)
    (prepare := fun c =>
      let vk? : Option (List Bool) := match mode with | .pub => some c.2.1 | .priv => none
      (c.1.1, encActKeyInput (c.1.2, c.2.1, vk?)))
    (initial := fun _ => (⟨[], [], [], []⟩ : ActConsTranscript wordActCarriers))
    (growth := growth)
    (by cases mode <;> (dsimp only [encCaller]; realize_ppt))
    (isPPTOn_actConsLocalHandlerWord cfg)
    (ComputableInPolyTime.const _)
    (fun _ _ => True) (fun _ => trivial)
    (by dsimp only [growth]; growth_poly)
    (fun c req tr _ res hres => by
      refine ⟨trivial, ?_⟩
      let B := (encProd encCaller encBits (c, req.2)).length
      have hB : req.2.length ≤ B ∧ c.2.1.length ≤ B := by
        dsimp only [B, encCaller]
        constructor <;> enc_len
      have hD : (encActConsQuery (actConsQueryDecoder.decode req.2)).length ≤
          dc * (B + 1) ^ dd :=
        (hdec req.2).trans (Nat.mul_le_mul_left dc (Nat.pow_le_pow_left (by omega) dd))
      have htr := actConsTranscript_growth_of_query c.2.1 (actConsQueryDecoder.decode req.2)
        tr res.2 (dc * (B + 1) ^ dd) hD ?_
      · dsimp only [growth, B] at htr ⊢
        omega
      · dsimp only [actConsLocalHandlerWord] at hres
        cases hq : actConsQueryDecoder.decode req.2 with
        | issue ireq c₀ ctxIss =>
          simp only [hq] at hres
          split_ifs at hres
          · supp_cases hres; exact Or.inl rfl
          · supp_cases hres with ⟨σ, _, rfl⟩
            exact Or.inr (Or.inl ⟨ireq, c₀, ctxIss, rfl, rfl⟩)
        | spend sreq ctxIss chal =>
          simp only [hq] at hres
          split_ifs at hres
          · supp_cases hres; exact Or.inl rfl
          · supp_cases hres; exact Or.inl rfl
          · supp_cases hres
            exact Or.inr (Or.inr (Or.inl ⟨sreq, ctxIss, chal, rfl, rfl⟩))
        | refund rid amount =>
          simp only [hq] at hres
          cases hget : tr.pendingRef[rid]? with
          | none =>
            simp only [hget] at hres; supp_cases hres; exact Or.inl rfl
          | some slot =>
            cases slot with
            | none =>
              simp only [hget] at hres; supp_cases hres; exact Or.inl rfl
            | some entry =>
              rcases entry with ⟨ctxIss, refSt⟩
              simp only [hget] at hres
              split_ifs at hres
              · supp_cases hres
                exact Or.inr (Or.inr (Or.inr ⟨rid, amount, ctxIss, refSt, rfl, hget, Or.inl rfl⟩))
              · supp_cases hres with ⟨σ, _, rfl⟩
                exact Or.inr (Or.inr (Or.inr ⟨rid, amount, ctxIss, refSt, rfl, hget, Or.inr rfl⟩)))
  have _ := cfg.sig.keyGen_ppt
  cases mode <;> realize_ppt [runActConsTranscriptWord]

/-- Exact `PMF` law equality between `runActConsTranscriptWord` and `runActConsTranscript` at
`cfg.toTyped n ck` and `A.toTyped n ck`. -/
theorem eval_runActConsTranscriptWord_eq (cfg : WordActConfig) (mode : ACT.VerifiabilityMode)
    (A : WordActConsAdversary) (n : ℕ) (ck : List Bool) :
    ProbComp.eval (runActConsTranscriptWord cfg mode A n ck) =
      ProbComp.eval (runActConsTranscript (cfg.toTyped n ck) mode (A.toTyped n ck)) := by
  have hsig : (cfg.toTyped n ck).mint.sig = cfg.sig.toScheme n := rfl
  simp only [runActConsTranscriptWord, runActConsTranscript, hsig,
    WordSignatureScheme.toScheme_keyGen, WordSignatureScheme.toScheme_sign,
    WordActConsAdversary.toTyped, ProbOracleComp.eval_run_interpret_eq_runWith,
    ProbOracleComp.run_simulateState, ProbOracleComp.eval_runState,
    ProbOracleComp.runWith_simulate, pmf_norm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ _ => ?_
  have hstep :
      (fun (req : Unit × List Bool) (tr : ActConsTranscript wordActCarriers) =>
        ProbComp.eval (actConsLocalHandlerWord cfg n ck pk sk req tr)) =
      (fun (req : Unit × List Bool) (tr : ActConsTranscript wordActCarriers) =>
        ProbOracleComp.runWith
          (fun q t => ProbComp.eval
            (((actConsSignHandler (cfg.toTyped n ck) pk q).run t).run (cfg.sig.sign sk)))
          (encodeActConsReply (actConsQueryDecoder.decode req.2) <$>
            ProbOracleComp.query (actConsQueryDecoder.decode req.2)) tr) := by
    funext req tr
    simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, actConsLocalHandlerWord,
      actConsSignHandler, StateT.run]
    cases hq : actConsQueryDecoder.decode req.2 with
    | issue ireq c₀ ctxIss =>
      dsimp only
      split_ifs <;> first
        | (simp only [WordActConfig.toTyped] at *; contradiction)
        | (simp only [ProbOracleComp.run_pure, pmf_norm, PMF.pure_map, Prod.map_apply, id_eq,
            encodeActConsReply]; done)
        | simp only [ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_pure,
            pmf_norm, PMF.map_bind, PMF.pure_map, Prod.map_apply, id_eq, encodeActConsReply,
            WordActConfig.toTyped]
    | spend sreq ctxIss chal =>
      dsimp only
      split_ifs <;> first
        | (simp only [WordActConfig.toTyped, decide_eq_true_eq] at *; contradiction)
        | simp only [ProbOracleComp.run_pure, pmf_norm, PMF.pure_map, Prod.map_apply, id_eq,
            encodeActConsReply]
    | refund rid amount =>
      dsimp only
      rcases tr.pendingRef[rid]? with _ | _ | ⟨ctxIss, refSt⟩
      · simp only [ProbOracleComp.run_pure, pmf_norm, PMF.pure_map, Prod.map_apply, id_eq,
          encodeActConsReply]
      · simp only [ProbOracleComp.run_pure, pmf_norm, PMF.pure_map, Prod.map_apply, id_eq,
          encodeActConsReply]
      · dsimp only
        split_ifs <;> first
          | (simp only [WordActConfig.toTyped] at *; contradiction)
          | (simp only [ProbOracleComp.run_pure, pmf_norm, PMF.pure_map, Prod.map_apply, id_eq,
              encodeActConsReply]; done)
          | simp only [ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_pure,
              pmf_norm, PMF.map_bind, PMF.pure_map, Prod.map_apply, id_eq, encodeActConsReply,
              WordActConfig.toTyped]
  simp only [hstep]
  rfl

end Handlers

end Cslib.Crypto.AnonymousToken.MintPresent
