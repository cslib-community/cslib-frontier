/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.ACT.ChallengeBindingNoReissue.Hops
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.ACT.ChallengeBindingPolyTime.State
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.ACT.PolyTimeEncoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Word-Level Latched State, Handlers, and Local Runner for `ACT-ChalBind-NoReissue`

Provides the framed bit-string encodings of `ActChalBindSimState` and `ActNoReissueState`, the
word-level no-colluding-issuance query predicate (`isNotColludingIssueWord`), polynomial-time
`ActNoReissueState.pickFresh`, entry-size invariants and unified additive state-growth bounds,
the three latched word handlers (`actNoReissueSimExtHandlerWord`, `actNoReissueSigHandlerWord`,
`actNoReissueLocalHandlerWord`), and the uniform strict-PPT local runner
`runActNoReissueLocalWord` (supporting both unplanted runs for tag-collision/commitment-binding and
planted challenge commitments for opening inversion).

## Main definitions

* `Cslib.Crypto.AnonymousToken.MintPresent.encActChalBindSimState`,
  `Cslib.Crypto.AnonymousToken.MintPresent.encActNoReissueState`: framed bit-string encodings of
  the simulated challenge-binding and latched non-reissue state structures.
* `Cslib.Crypto.AnonymousToken.MintPresent.isNotColludingIssueWord`: word-level predicate ruling
  out colluding `.issue` oracle requests.
* `Cslib.Crypto.AnonymousToken.MintPresent.ActNoReissueEntryBound`: element-size invariant for
  bounded additive state growth under `IsOraclePPTOn.run_interpret_preprocess_open_of_budget`.
* `Cslib.Crypto.AnonymousToken.MintPresent.actNoReissueSimExtHandlerWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.actNoReissueSigHandlerWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.actNoReissueLocalHandlerWord`: open Sim-Ext, open
  EUF-CMA, and closed local (optionally commitment-planted) latched word handlers.
* `Cslib.Crypto.AnonymousToken.MintPresent.runActNoReissueLocalWord`: uniform strict-PPT local
  latched runner shared by tag-collision, commitment-binding, and opening-inversion reductions.

## Main results

* `Cslib.Crypto.AnonymousToken.MintPresent.queriesSatisfy_toTyped_of_isNotColludingIssueWord`:
  transfers `isNotColludingIssueWord` to `A.toTyped`.
* `Cslib.Crypto.AnonymousToken.MintPresent.computableInPolyTime_actNoReissuePickFresh`:
  polynomial-time certificate for `ActNoReissueState.pickFresh`.
* `Cslib.Crypto.AnonymousToken.MintPresent.isOraclePPTOn_actNoReissueSimExtHandlerWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.isOraclePPTOn_actNoReissueSigHandlerWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.isPPTOn_actNoReissueLocalHandlerWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.isPPTOn_runActNoReissueLocalWord`: uniform strict-PPT
  and strict oracle-PPT certificates.
* `Cslib.Crypto.AnonymousToken.MintPresent.eval_runActNoReissueLocalWord_none_eq`,
  `Cslib.Crypto.AnonymousToken.MintPresent.eval_runActNoReissueLocalWord_some_eq`: exact `PMF`
  law equalities against `actNoReissueRun` and the planted latched execution.

## References

* [*VOLE-ACT*][VOLEACT2026], Protocol Specification (`#issuance`, `#spending`).
* [C. Patton, T. Zhang, *vole-mole*][VoleMole2026], generic commit-and-prove ACT challenge binding.
-/

@[expose] public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 1. State encodings, query case-splitting, and `pickFresh` certificate -/

section StateEncodings

@[fun_prop, local program_certificate hf]
private theorem computableInPolyTime_listLength_nat {γ α : Type}
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool} {f : γ → List α}
    (hf : ComputableInPolyTime f encIn (encList encA)) :
    ComputableInPolyTime (fun a => (f a).length) encIn encNat :=
  ComputableInPolyTime.unary_to_binary.comp ((ComputableInPolyTime.length_list encA).comp hf)

/-- Framed encoding of `ActNoReissueState wordActCarriers`. -/
enc_structure encActNoReissueState : ActNoReissueState wordActCarriers where
  base : encActChalBindSimState,
  simStmts : (encList encActSpendStmt),
  honestComs : (encList (encProd encBits encBits)),
  signed : (encList encActTagPair),
  firstFresh : (encSilentOption (encProd encActSpendStmt encBits))

attribute [fun_prop] encActNoReissueState_base_polyTime encActNoReissueState_simStmts_polyTime
  encActNoReissueState_honestComs_polyTime encActNoReissueState_signed_polyTime
  encActNoReissueState_firstFresh_polyTime encActNoReissueState_mk_polyTime

/-- Initial empty latched state for `ACT-ChalBind-NoReissue`. -/
abbrev actNoReissueInitState : ActNoReissueState wordActCarriers :=
  ⟨⟨[], [], [], [], []⟩, [], [], [], none⟩

/-- Word-level no-colluding-issuance predicate on encoded `ACT.ChalBindQuery` requests: the decoded
query is not a colluding `.issue` query. -/
def isNotColludingIssueWord (req : Unit × List Bool) : Prop :=
  isNotColludingIssue (actChalBindQueryDecoder.decode req.2)

/-- Every word adversary satisfying `isNotColludingIssueWord` adapts via `toTyped` to a typed
adversary satisfying `isNotColludingIssue`. -/
theorem queriesSatisfy_toTyped_of_isNotColludingIssueWord
    {A : WordActChalBindAdversary} {n : ℕ} {ck pk : List Bool} {vk? : Option (List Bool)}
    (h : (A n (encActKeyInput (ck, pk, vk?))).QueriesSatisfy isNotColludingIssueWord) :
    (A.toTyped n ck pk vk?).QueriesSatisfy isNotColludingIssue := by
  dsimp only [WordActChalBindAdversary.toTyped]
  refine ProbOracleComp.QueriesSatisfy.simulate h fun req hreq => ?_
  rw [map_eq_bind_pure_comp]
  exact OracleComp.QueriesSatisfy.liftBind_iff.mpr
    ⟨hreq, fun _ => OracleComp.QueriesSatisfy.pure _⟩

/-- `ActNoReissueState.pickFresh` at `cfg.toTyped n ck` is computable in plain polynomial time. -/
@[fun_prop, program_certificate]
theorem computableInPolyTime_actNoReissuePickFresh (cfg : WordActConfig) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool × ActNoReissueState wordActCarriers ×
          ACT.ChalBindOutput wordActTypes =>
        p.2.2.2.1.pickFresh (cfg.toTyped p.1 p.2.1) p.2.2.1 p.2.2.2.2)
      (encProd encUnary (encProd encBits (encProd encBits
        (encProd encActNoReissueState encActChalBindOutput))))
      (encSilentOption (encProd encActSpendStmt encBits)) := by
  let encP := encProd encUnary (encProd encBits (encProd encBits
    (encProd encActNoReissueState encActChalBindOutput)))
  have hmem : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool × ActNoReissueState wordActCarriers ×
          ACT.ChalBindOutput wordActTypes =>
        decide ((⟨p.2.2.1, p.2.2.2.2.ctxIss, p.2.2.2.2.chal, p.2.2.2.2.req.nf,
          p.2.2.2.2.req.debit, p.2.2.2.2.req.cNext⟩ :
          ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) ∈
          p.2.2.2.1.simStmts))
      encP encBool :=
    ComputableInPolyTime.decide_mem (by fun_prop) (by fun_prop)
  have hnotMem : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool × ActNoReissueState wordActCarriers ×
          ACT.ChalBindOutput wordActTypes =>
        decide ((⟨p.2.2.1, p.2.2.2.2.ctxIss, p.2.2.2.2.chal, p.2.2.2.2.req.nf,
          p.2.2.2.2.req.debit, p.2.2.2.2.req.cNext⟩ :
          ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) ∉
          p.2.2.2.1.simStmts))
      encP encBool :=
    (ComputableInPolyTime.bool_not.comp hmem).of_enc_eq fun p => by
      by_cases h : (⟨p.2.2.1, p.2.2.2.2.ctxIss, p.2.2.2.2.chal, p.2.2.2.2.req.nf,
          p.2.2.2.2.req.debit, p.2.2.2.2.req.cNext⟩ :
          ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) ∈
          p.2.2.2.1.simStmts
      · simp only [Function.comp_apply, decide_eq_true h, decide_eq_false (not_not.mpr h),
          Bool.not_true]
      · simp only [Function.comp_apply, decide_eq_false h, decide_eq_true h, Bool.not_false]
  realize_ppt [ActNoReissueState.pickFresh, WordActConfig.toTyped]

end StateEncodings

/-! ### 2. Element-size invariant and unified additive state-growth bound -/

section GrowthBounds

/-- Element-size invariant for `ActNoReissueState wordActCarriers`: bounds the word lengths and
credit values of every live entry in `pendingRef`, `tokens`, and `pendingSpends` (the only state
fields ever copied into new state entries). -/
structure ActNoReissueEntryBound (B_ctx B_com B_nf B_max : ℕ)
    (st : ActNoReissueState wordActCarriers) : Prop where
  /-- Every live `pendingRef` entry has bounded commitment and issuance context. -/
  pendingRef_le : ∀ refSt, some refSt ∈ st.base.pendingRef →
    refSt.cNext.length ≤ B_com ∧ refSt.ctxIss.length ≤ B_ctx
  /-- Every live honest token has zero handle ID, bounded context/seed/commitment, and credits
  bounded by `B_max`. -/
  tokens_le : ∀ ht, some ht ∈ st.base.tokens →
    ht.cid = 0 ∧ ht.ctxIss.length ≤ B_ctx ∧ ht.nfSec.length ≤ B_nf ∧
    ht.t ≤ B_max ∧ ht.x ≤ B_max ∧ ht.c.length ≤ B_com
  /-- Every live pending spend has zero handle ID, bounded context/seed/commitment, and residual
  credit bounded by `B_max`. -/
  pendingSpends_le : ∀ hps, some hps ∈ st.base.pendingSpends →
    hps.cidNext = 0 ∧ hps.ctxIss.length ≤ B_ctx ∧ hps.nfSecNext.length ≤ B_nf ∧
    hps.tNext ≤ B_max ∧ hps.cNext.length ≤ B_com

/-- The empty initial state satisfies `ActNoReissueEntryBound` for all bounds. -/
theorem actNoReissueEntryBound_init (B_ctx B_com B_nf B_max : ℕ) :
    ActNoReissueEntryBound B_ctx B_com B_nf B_max actNoReissueInitState :=
  ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩

private theorem length_encList_set_none_le {α : Type} (enc : α ↪ List Bool)
    (xs : List (Option α)) (idx : ℕ) (x : α) (hget : xs[idx]? = some (some x)) :
    (encList (encSilentOption enc) (xs.set idx none)).length ≤
      (encList (encSilentOption enc) xs).length := by
  have hset := length_encList_set_eq (encSilentOption enc) xs idx (some x) none hget
  have h0 : (encSilentOption enc none).length = 0 := by simp [encSilentOption_none]
  omega

private theorem encActNoReissueState_length_spend_ref
    (st : ActNoReissueState wordActCarriers) (refSt : ActRefundState (List Bool) (List Bool)) :
    (encActNoReissueState { st with base := { st.base with
        pendingRef := st.base.pendingRef ++ [some refSt] } }).length ≤
      (encActNoReissueState st).length + 8 * (encActRefundState refSt).length + 12 := by
  have hpr := AnonymousToken.length_encList_append_singleton (encSilentOption encActRefundState)
    st.base.pendingRef (some refSt)
  have hsome : (encSilentOption encActRefundState (some refSt)).length =
      (encActRefundState refSt).length + 1 := by simp [encSilentOption_some]
  enc_len [encActNoReissueState_apply, encActChalBindSimState_apply, hpr, hsome]

private theorem encActNoReissueState_length_firstFresh
    (st : ActNoReissueState wordActCarriers)
    (stmt : ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (pf : List Bool) :
    (encActNoReissueState { st with firstFresh := some (stmt, pf) }).length ≤
      (encActNoReissueState st).length + 2 * (encActSpendStmt stmt).length + pf.length + 4 := by
  have hsome : (encSilentOption (encProd encActSpendStmt encBits) (some (stmt, pf))).length =
      (encProd encActSpendStmt encBits (stmt, pf)).length + 1 := by simp [encSilentOption_some]
  enc_len [encActNoReissueState_apply, hsome]

private theorem encActNoReissueState_length_refund_clear
    (st : ActNoReissueState wordActCarriers) (rid : ℕ)
    (refSt : ActRefundState (List Bool) (List Bool))
    (hget : st.base.pendingRef[rid]? = some (some refSt)) :
    (encActNoReissueState { st with base := { st.base with
        pendingRef := st.base.pendingRef.set rid none } }).length ≤
      (encActNoReissueState st).length := by
  have hset := length_encList_set_none_le encActRefundState st.base.pendingRef rid refSt hget
  enc_len [encActNoReissueState_apply, encActChalBindSimState_apply]

private theorem encActNoReissueState_length_refund_sign
    (st : ActNoReissueState wordActCarriers) (rid : ℕ)
    (refSt : ActRefundState (List Bool) (List Bool))
    (hget : st.base.pendingRef[rid]? = some (some refSt))
    (p : ActTagPair (List Bool) (List Bool)) :
    (encActNoReissueState { st with
        base := { st.base with pendingRef := st.base.pendingRef.set rid none }
        signed := p :: st.signed }).length ≤
      (encActNoReissueState st).length + 4 * (encActTagPair p).length + 4 := by
  have hset := length_encList_set_none_le encActRefundState st.base.pendingRef rid refSt hget
  enc_len [encActNoReissueState_apply, encActChalBindSimState_apply]

private theorem encActNoReissueState_length_clientIssue
    (st : ActNoReissueState wordActCarriers) (c r : List Bool)
    (p? : Option (ActTagPair (List Bool) (List Bool)))
    (tok? : Option (ActSimToken wordActCarriers)) :
    let stC := { st with honestComs := st.honestComs ++ [(c, r)] }
    let stS := match p? with | none => stC | some p => { stC with signed := p :: stC.signed }
    let stT := match tok? with
      | none => stS
      | some tok => { stS with base := { stS.base with tokens := stS.base.tokens ++ [some tok] } }
    (encActNoReissueState stT).length ≤
      (encActNoReissueState st).length +
        8 * c.length + 4 * r.length +
        (match p? with | none => 0 | some p => 4 * (encActTagPair p).length + 4) +
        (match tok? with | none => 0 | some tok => 8 * (encActSimToken tok).length + 12) + 16 := by
  have hhc := AnonymousToken.length_encList_append_singleton (encProd encBits encBits)
    st.honestComs (c, r)
  cases p? with
  | none =>
    cases tok? with
    | none =>
      dsimp only
      enc_len [encActNoReissueState_apply, encActChalBindSimState_apply, hhc]
    | some tok =>
      dsimp only
      have htok := AnonymousToken.length_encList_append_singleton
        (encSilentOption encActSimToken) st.base.tokens (some tok)
      have hts : (encSilentOption encActSimToken (some tok)).length =
          (encActSimToken tok).length + 1 := by simp [encSilentOption_some]
      enc_len [encActNoReissueState_apply, encActChalBindSimState_apply, hhc, htok, hts]
  | some p =>
    cases tok? with
    | none =>
      dsimp only
      enc_len [encActNoReissueState_apply, encActChalBindSimState_apply, hhc]
    | some tok =>
      dsimp only
      have htok := AnonymousToken.length_encList_append_singleton
        (encSilentOption encActSimToken) st.base.tokens (some tok)
      have hts : (encSilentOption encActSimToken (some tok)).length =
          (encActSimToken tok).length + 1 := by simp [encSilentOption_some]
      enc_len [encActNoReissueState_apply, encActChalBindSimState_apply, hhc, htok, hts]

private theorem encActNoReissueState_length_clientSpend
    (st : ActNoReissueState wordActCarriers) (tid : ℕ) (ht : ActSimToken wordActCarriers)
    (hget : st.base.tokens[tid]? = some (some ht))
    (cNext rNext nf : List Bool)
    (stmt : ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (hps : ActSimPending wordActCarriers)
    (entry : ACT.ChalBindEntry wordActTypes) :
    (encActNoReissueState { st with
        honestComs := st.honestComs ++ [(cNext, rNext)]
        simStmts := stmt :: st.simStmts
        base := { st.base with
          tokens := st.base.tokens.set tid none
          pendingSpends := st.base.pendingSpends ++ [some hps]
          honestNullifiers := nf :: st.base.honestNullifiers
          logged := entry :: st.base.logged } }).length ≤
      (encActNoReissueState st).length +
        8 * cNext.length + 4 * rNext.length +
        4 * (encActSpendStmt stmt).length +
        8 * (encActSimPending hps).length +
        8 * nf.length +
        4 * (encActChalBindEntry entry).length + 40 := by
  have hset := length_encList_set_none_le encActSimToken st.base.tokens tid ht hget
  have hhc := AnonymousToken.length_encList_append_singleton (encProd encBits encBits)
    st.honestComs (cNext, rNext)
  have hpsLen := AnonymousToken.length_encList_append_singleton
    (encSilentOption encActSimPending) st.base.pendingSpends (some hps)
  have hpsS : (encSilentOption encActSimPending (some hps)).length =
      (encActSimPending hps).length + 1 := by simp [encSilentOption_some]
  enc_len [encActNoReissueState_apply, encActChalBindSimState_apply, hhc, hpsLen, hpsS]

private theorem encActNoReissueState_length_clientFinalize
    (st : ActNoReissueState wordActCarriers) (psid : ℕ) (hps : ActSimPending wordActCarriers)
    (hget : st.base.pendingSpends[psid]? = some (some hps))
    (tok : ActSimToken wordActCarriers) :
    (encActNoReissueState { st with base := { st.base with
        pendingSpends := st.base.pendingSpends.set psid none
        tokens := st.base.tokens ++ [some tok] } }).length ≤
      (encActNoReissueState st).length + 8 * (encActSimToken tok).length + 12 := by
  have hset := length_encList_set_none_le encActSimPending st.base.pendingSpends psid hps hget
  have htok := AnonymousToken.length_encList_append_singleton
    (encSilentOption encActSimToken) st.base.tokens (some tok)
  have hts : (encSilentOption encActSimToken (some tok)).length =
      (encActSimToken tok).length + 1 := by simp [encSilentOption_some]
  enc_len [encActNoReissueState_apply, encActChalBindSimState_apply, htok, hts]

private theorem length_encActSimToken_le (tok : ActSimToken wordActCarriers)
    {B_ctx B_nf B_max B_com B_sig : ℕ}
    (hcid : tok.cid = 0) (hctx : tok.ctxIss.length ≤ B_ctx)
    (hnf : tok.nfSec.length ≤ B_nf) (ht : tok.t ≤ B_max) (hx : tok.x ≤ B_max)
    (hc : tok.c.length ≤ B_com) (hs : tok.s.length ≤ B_sig) :
    (encActSimToken tok).length ≤
      2 * B_ctx + 2 * B_nf + 4 * (encNat B_max).length + 2 * B_com + B_sig + 16 := by
  have h0 : (encNat tok.cid).length ≤ 1 := by rw [hcid]; decide
  have htL : (encNat tok.t).length ≤ (encNat B_max).length := length_encNat_mono ht
  have hxL : (encNat tok.x).length ≤ (encNat B_max).length := length_encNat_mono hx
  enc_len [encActSimToken_apply]

private theorem length_encActSimPending_le (hps : ActSimPending wordActCarriers)
    {B_ctx B_nf B_max B_com : ℕ}
    (hcid : hps.cidNext = 0) (hctx : hps.ctxIss.length ≤ B_ctx)
    (hnf : hps.nfSecNext.length ≤ B_nf) (ht : hps.tNext ≤ B_max)
    (hc : hps.cNext.length ≤ B_com) :
    (encActSimPending hps).length ≤
      2 * B_ctx + 2 * B_nf + 2 * (encNat B_max).length + B_com + 12 := by
  have h0 : (encNat hps.cidNext).length ≤ 1 := by rw [hcid]; decide
  have htL : (encNat hps.tNext).length ≤ (encNat B_max).length := length_encNat_mono ht
  enc_len [encActSimPending_apply]

private theorem length_encActTagPair_le (p : ActTagPair (List Bool) (List Bool))
    {B_com B_max B_ctx : ℕ}
    (hc : p.c.length ≤ B_com) (hd : p.attr.delta ≤ B_max) (hctx : p.attr.ctxIss.length ≤ B_ctx) :
    (encActTagPair p).length ≤ 2 * B_com + 2 * (encNat B_max).length + B_ctx + 8 := by
  have hdL : (encNat p.attr.delta).length ≤ (encNat B_max).length := length_encNat_mono hd
  enc_len [encActTagPair_apply, encActTagAttr_apply]

private theorem length_encActSpendStmt_le
    (stmt : ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    {B_pk B_ctx B_chal B_nf B_max B_com : ℕ}
    (hpk : stmt.pk.length ≤ B_pk) (hctx : stmt.ctxIss.length ≤ B_ctx)
    (hchal : stmt.chal.length ≤ B_chal) (hnf : stmt.nf.length ≤ B_nf)
    (hdeb : stmt.debit ≤ B_max) (hc : stmt.cNext.length ≤ B_com) :
    (encActSpendStmt stmt).length ≤
      2 * B_pk + 2 * B_ctx + 2 * B_chal + 2 * B_nf + 2 * (encNat B_max).length + B_com + 12 := by
  have hdL : (encNat stmt.debit).length ≤ (encNat B_max).length := length_encNat_mono hdeb
  enc_len [encActSpendStmt_apply]

/-- Unified per-query invariant preservation and additive state-growth bound covering every branch
of `actNoReissueSimExtHandlerWord`, `actNoReissueSigHandlerWord`, and
`actNoReissueLocalHandlerWord`. -/
theorem actNoReissueState_growth_of_step
    {B_ctx B_com B_nf B_max B_sig B_r B_der B_pk D : ℕ}
    (hD_ctx : D ≤ B_ctx) (hD_com : D ≤ B_com) (hD_sig : D ≤ B_sig)
    (q : ACT.ChalBindQuery wordActTypes) (hD : (encActChalBindQuery q).length ≤ D)
    (pk : List Bool) (hpk : pk.length ≤ B_pk)
    (dmNfSec : List Bool) (hdmNf : dmNfSec.length ≤ B_nf)
    (proofFreeIssue : Bool)
    (st st' : ActNoReissueState wordActCarriers)
    (hinv : ActNoReissueEntryBound B_ctx B_com B_nf B_max st)
    (hstep :
      st' = st ∨
      (∃ req ctxIss chal, q = .spend req ctxIss chal ∧
        (st' = { st with base := { st.base with
            pendingRef := st.base.pendingRef ++ [some ⟨req.cNext, ctxIss⟩] } } ∨
         (req.debit ≤ B_max ∧
          st' = { st with
            firstFresh := some (⟨pk, ctxIss, chal, req.nf, req.debit, req.cNext⟩, req.proof) }))) ∨
      (∃ rid amount refSt, q = .refund rid amount ∧
        st.base.pendingRef[rid]? = some (some refSt) ∧
        (st' = { st with base := { st.base with
            pendingRef := st.base.pendingRef.set rid none } } ∨
         (amount ≤ B_max ∧
          st' = { st with
            base := { st.base with pendingRef := st.base.pendingRef.set rid none }
            signed := ⟨refSt.cNext, ⟨false, amount, refSt.ctxIss⟩⟩ :: st.signed }))) ∨
      (∃ c₀ ctxIss c r, q = .clientIssue c₀ ctxIss ∧
        c₀ ≤ B_max ∧ c.length ≤ B_com ∧ r.length ≤ B_r ∧
        (st' = { st with honestComs := st.honestComs ++ [(c, r)] } ∨
         st' = { st with
           honestComs := st.honestComs ++ [(c, r)]
           signed := ⟨c, actIssueAttr proofFreeIssue c₀ ctxIss⟩ :: st.signed } ∨
         (∃ σ, σ.length ≤ B_sig ∧
          st' = { st with
            honestComs := st.honestComs ++ [(c, r)]
            signed := ⟨c, actIssueAttr proofFreeIssue c₀ ctxIss⟩ :: st.signed
            base := { st.base with tokens := st.base.tokens ++
              [some ⟨0, ctxIss, dmNfSec, if proofFreeIssue then 0 else c₀,
                if proofFreeIssue then c₀ else 0, proofFreeIssue, c, σ⟩] } }))) ∨
      (∃ tid chal debit ht nf cNext rNext, q = .clientSpend tid chal debit ∧
        st.base.tokens[tid]? = some (some ht) ∧
        debit ≤ B_max ∧ ht.t + ht.x - debit ≤ B_max ∧
        nf.length ≤ B_der ∧ cNext.length ≤ B_com ∧ rNext.length ≤ B_r ∧
        st' = { st with
          honestComs := st.honestComs ++ [(cNext, rNext)]
          simStmts := ⟨pk, ht.ctxIss, chal, nf, debit, cNext⟩ :: st.simStmts
          base := { st.base with
            tokens := st.base.tokens.set tid none
            pendingSpends := st.base.pendingSpends ++
              [some ⟨0, ht.ctxIss, dmNfSec, ht.t + ht.x - debit, cNext⟩]
            honestNullifiers := nf :: st.base.honestNullifiers
            logged := ⟨nf, ht.ctxIss, chal, debit⟩ :: st.base.logged } }) ∨
      (∃ psid resp hps, q = .clientFinalize psid resp ∧
        st.base.pendingSpends[psid]? = some (some hps) ∧
        resp.refund ≤ B_max ∧
        st' = { st with base := { st.base with
            pendingSpends := st.base.pendingSpends.set psid none
            tokens := st.base.tokens ++
              [some ⟨0, hps.ctxIss, dmNfSec, hps.tNext, resp.refund, false,
                hps.cNext, resp.sig⟩] } })) :
    ActNoReissueEntryBound B_ctx B_com B_nf B_max st' ∧
    (encActNoReissueState st').length ≤
      (encActNoReissueState st).length +
        64 * (B_ctx + B_com + B_nf + (encNat B_max).length +
          B_sig + B_r + B_der + B_pk + D + 8) := by
  rcases hstep with rfl |
    ⟨req, ctxIss, chal, rfl, hsp⟩ |
    ⟨rid, amount, refSt, rfl, hget, href⟩ |
    ⟨c₀, ctxIss, c, r, rfl, hc₀, hc, hr, hci⟩ |
    ⟨tid, chal, debit, ht, nf, cNext, rNext, rfl, hget, hdeb, htNext, hnf, hcNext, hrNext, rfl⟩ |
    ⟨psid, resp, hps, rfl, hget, hrefund, rfl⟩
  · exact ⟨hinv, by omega⟩
  · change (encActChalBindQuerySum (.inr (.inl (req, ctxIss, chal)))).length ≤ D at hD
    have hqLen : req.nf.length ≤ D ∧ req.cNext.length ≤ D ∧ req.proof.length ≤ D ∧
        ctxIss.length ≤ D ∧ chal.length ≤ D := by
      enc_len [encActChalBindQuerySum, encActSpendRequest_apply] at hD
    rcases hsp with rfl | ⟨hdeb, rfl⟩
    · refine ⟨⟨fun x hx => ?_, hinv.tokens_le, hinv.pendingSpends_le⟩, ?_⟩
      · rcases List.mem_append.mp hx with h1 | h2
        · exact hinv.pendingRef_le x h1
        · cases Option.some.inj (List.mem_singleton.mp h2)
          exact ⟨hqLen.2.1.trans hD_com, hqLen.2.2.2.1.trans hD_ctx⟩
      · have hlen := encActNoReissueState_length_spend_ref st ⟨req.cNext, ctxIss⟩
        enc_len [encActRefundState_apply] at hlen ⊢
    · refine ⟨⟨hinv.pendingRef_le, hinv.tokens_le, hinv.pendingSpends_le⟩, ?_⟩
      have hlen := encActNoReissueState_length_firstFresh st
        ⟨pk, ctxIss, chal, req.nf, req.debit, req.cNext⟩ req.proof
      have hstmt := length_encActSpendStmt_le ⟨pk, ctxIss, chal, req.nf, req.debit, req.cNext⟩
        hpk (hqLen.2.2.2.1.trans hD_ctx) hqLen.2.2.2.2 hqLen.1 hdeb (hqLen.2.1.trans hD_com)
      omega
  · have hrefInv := hinv.pendingRef_le refSt (List.mem_of_getElem? hget)
    have hprInv : ∀ x, some x ∈ st.base.pendingRef.set rid none →
        x.cNext.length ≤ B_com ∧ x.ctxIss.length ≤ B_ctx := fun x hx =>
      hinv.pendingRef_le x (mem_of_mem_set_none hx)
    rcases href with rfl | ⟨hamt, rfl⟩
    · exact ⟨⟨hprInv, hinv.tokens_le, hinv.pendingSpends_le⟩,
        (encActNoReissueState_length_refund_clear st rid refSt hget).trans (by omega)⟩
    · refine ⟨⟨hprInv, hinv.tokens_le, hinv.pendingSpends_le⟩, ?_⟩
      have hlen := encActNoReissueState_length_refund_sign st rid refSt hget
        ⟨refSt.cNext, ⟨false, amount, refSt.ctxIss⟩⟩
      have hp := length_encActTagPair_le ⟨refSt.cNext, ⟨false, amount, refSt.ctxIss⟩⟩
        hrefInv.1 hamt hrefInv.2
      omega
  · change (encActChalBindQuerySum (.inr (.inr (.inr (.inl (c₀, ctxIss)))))).length ≤ D at hD
    have hctx : ctxIss.length ≤ D := by enc_len [encActChalBindQuerySum] at hD
    have hctx' : (actIssueAttr proofFreeIssue c₀ ctxIss).ctxIss = ctxIss := by
      cases proofFreeIssue <;> rfl
    have hdelta : (actIssueAttr proofFreeIssue c₀ ctxIss).delta ≤ B_max := by
      cases proofFreeIssue
      · exact Nat.zero_le _
      · exact hc₀
    have htInit : (if proofFreeIssue then 0 else c₀) ≤ B_max := by
      cases proofFreeIssue <;> simp [hc₀]
    have hxInit : (if proofFreeIssue then c₀ else 0) ≤ B_max := by
      cases proofFreeIssue <;> simp [hc₀]
    rcases hci with rfl | rfl | ⟨σ, hσ, rfl⟩
    · refine ⟨⟨hinv.pendingRef_le, hinv.tokens_le, hinv.pendingSpends_le⟩, ?_⟩
      have hlen := encActNoReissueState_length_clientIssue st c r none none
      dsimp only at hlen; omega
    · refine ⟨⟨hinv.pendingRef_le, hinv.tokens_le, hinv.pendingSpends_le⟩, ?_⟩
      have hlen := encActNoReissueState_length_clientIssue st c r
        (some ⟨c, actIssueAttr proofFreeIssue c₀ ctxIss⟩) none
      dsimp only at hlen
      have hp := length_encActTagPair_le (B_ctx := B_ctx) ⟨c, actIssueAttr proofFreeIssue c₀ ctxIss⟩
        hc hdelta (by rw [hctx']; exact hctx.trans hD_ctx)
      omega
    · refine ⟨⟨hinv.pendingRef_le, fun x hx => ?_, hinv.pendingSpends_le⟩, ?_⟩
      · rcases List.mem_append.mp hx with h1 | h2
        · exact hinv.tokens_le x h1
        · cases Option.some.inj (List.mem_singleton.mp h2)
          exact ⟨rfl, hctx.trans hD_ctx, hdmNf, htInit, hxInit, hc⟩
      · have hlen := encActNoReissueState_length_clientIssue st c r
          (some ⟨c, actIssueAttr proofFreeIssue c₀ ctxIss⟩)
          (some ⟨0, ctxIss, dmNfSec, if proofFreeIssue then 0 else c₀,
            if proofFreeIssue then c₀ else 0, proofFreeIssue, c, σ⟩)
        dsimp only at hlen ⊢
        have hp := length_encActTagPair_le (B_ctx := B_ctx)
          ⟨c, actIssueAttr proofFreeIssue c₀ ctxIss⟩
          hc hdelta (by rw [hctx']; exact hctx.trans hD_ctx)
        have htok := length_encActSimToken_le
          ⟨0, ctxIss, dmNfSec, if proofFreeIssue then 0 else c₀,
            if proofFreeIssue then c₀ else 0, proofFreeIssue, c, σ⟩
          rfl (hctx.trans hD_ctx) hdmNf htInit hxInit hc hσ
        omega
  · change (encActChalBindQuerySum (.inr (.inr (.inr (.inr (.inl (tid, chal, debit))))))).length ≤
      D at hD
    have hchal : chal.length ≤ D := by enc_len [encActChalBindQuerySum] at hD
    have hht := hinv.tokens_le ht (List.mem_of_getElem? hget)
    refine ⟨⟨hinv.pendingRef_le, fun x hx => hinv.tokens_le x (mem_of_mem_set_none hx),
      fun x hx => ?_⟩, ?_⟩
    · rcases List.mem_append.mp hx with h1 | h2
      · exact hinv.pendingSpends_le x h1
      · cases Option.some.inj (List.mem_singleton.mp h2)
        exact ⟨rfl, hht.2.1, hdmNf, htNext, hcNext⟩
    · have hlen := encActNoReissueState_length_clientSpend st tid ht hget cNext rNext nf
        ⟨pk, ht.ctxIss, chal, nf, debit, cNext⟩
        ⟨0, ht.ctxIss, dmNfSec, ht.t + ht.x - debit, cNext⟩
        ⟨nf, ht.ctxIss, chal, debit⟩
      have hstmt := length_encActSpendStmt_le ⟨pk, ht.ctxIss, chal, nf, debit, cNext⟩
        hpk hht.2.1 hchal hnf hdeb hcNext
      have hpsL := length_encActSimPending_le ⟨0, ht.ctxIss, dmNfSec, ht.t + ht.x - debit, cNext⟩
        rfl hht.2.1 hdmNf htNext hcNext
      have hdebL : (encNat debit).length ≤ (encNat B_max).length := length_encNat_mono hdeb
      have hentL : (encActChalBindEntry ⟨nf, ht.ctxIss, chal, debit⟩).length ≤
          2 * B_der + 2 * B_ctx + 2 * D + (encNat B_max).length + 6 := by
        enc_len [encActChalBindEntry_apply]
      omega
  · change (encActChalBindQuerySum (.inr (.inr (.inr (.inr (.inr (psid, resp))))))).length ≤
      D at hD
    have hsig : resp.sig.length ≤ D := by
      enc_len [encActChalBindQuerySum, encActSpendResponse_apply] at hD
    have hhps := hinv.pendingSpends_le hps (List.mem_of_getElem? hget)
    refine ⟨⟨hinv.pendingRef_le, fun x hx => ?_,
      fun x hx => hinv.pendingSpends_le x (mem_of_mem_set_none hx)⟩, ?_⟩
    · rcases List.mem_append.mp hx with h1 | h2
      · exact hinv.tokens_le x h1
      · cases Option.some.inj (List.mem_singleton.mp h2)
        exact ⟨rfl, hhps.2.1, hdmNf, hhps.2.2.2.1, hrefund, hhps.2.2.2.2⟩
    · have hlen := encActNoReissueState_length_clientFinalize st psid hps hget
        ⟨0, hps.ctxIss, dmNfSec, hps.tNext, resp.refund, false, hps.cNext, resp.sig⟩
      have htok := length_encActSimToken_le
        ⟨0, hps.ctxIss, dmNfSec, hps.tNext, resp.refund, false, hps.cNext, resp.sig⟩
        rfl hhps.2.1 hdmNf hhps.2.2.2.1 hrefund hhps.2.2.2.2 (hsig.trans hD_sig)
      omega

end GrowthBounds

/-! ### 3. Latched word handlers and local runner -/

section Handlers

/-- Open word-level latched handler for `actNoReissueSimExtAdvWord`: signs locally under `sk` and
forwards `.clientSpend` proof simulations to the external `Unit` oracle with `proofBound`
truncation. -/
def actNoReissueSimExtHandlerWord (cfg : WordActConfig) (proofBound : ℕ → ℕ → ℕ)
    (n : ℕ) (ck : List Bool) (dm : ActComMsg (List Bool) (List Bool)) (pk sk : List Bool)
    (req : Unit × List Bool) (st : ActNoReissueState wordActCarriers) :
    FunctionOracleComp Unit (List Bool × ActNoReissueState wordActCarriers) :=
  if st.firstFresh.isSome then
    pure ([], st)
  else match actChalBindQueryDecoder.decode req.2 with
  | .issue _ _ _ => pure ([], st)
  | .spend sreq ctxIss chal =>
    let stmt : ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
      ⟨pk, ctxIss, chal, sreq.nf, sreq.debit, sreq.cNext⟩
    if !(decide (sreq.debit ≤ cfg.maxCredit n) &&
        cfg.spendSys.verify n ck (encActSpendStmt stmt) sreq.proof) then
      pure ([], st)
    else if decide (stmt ∈ st.simStmts) then
      let rid := st.base.pendingRef.length
      pure (encSilentOption encActSpendReply (some ⟨sreq.nf, sreq.debit, rid⟩),
        { st with base := { st.base with
            pendingRef := st.base.pendingRef ++ [some ⟨sreq.cNext, ctxIss⟩] } })
    else
      pure ([], { st with firstFresh := some (stmt, sreq.proof) })
  | .refund rid amount =>
    match st.base.pendingRef[rid]? with
    | none => pure ([], st)
    | some slot =>
      match slot with
      | none => pure ([], st)
      | some refSt =>
        let st' :=
          { st with base := { st.base with pendingRef := st.base.pendingRef.set rid none } }
        if !decide (amount ≤ cfg.maxCredit n) then pure ([], st')
        else do
          let attr : ActTagAttr (List Bool) := ⟨false, amount, refSt.ctxIss⟩
          let σ ← ProbOracleComp.sample (cfg.sig.sign sk (cfg.tag n ck refSt.cNext attr))
          return (encSilentOption encActSpendResponse (some ⟨amount, σ⟩),
            { st' with signed := ⟨refSt.cNext, attr⟩ :: st'.signed })
  | .clientIssue c₀ ctxIss =>
    if !(decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit n) && actValidInitCredit (cfg.toTyped n ck) c₀) then
      pure ([], st)
    else do
      let r ← ProbOracleComp.sample (cfg.com.openSample n)
      let c := cfg.com.eval n ck (encActComMsg dm) r
      let stC := { st with honestComs := st.honestComs ++ [(c, r)] }
      let pf ← ProbOracleComp.sample (cfg.issueSys.simulate n ck (encActIssueStmt ⟨ctxIss, c₀, c⟩))
      if !cfg.issueSys.verify n ck (encActIssueStmt ⟨ctxIss, c₀, c⟩) pf then return ([], stC)
      let attr := actIssueAttr cfg.proofFreeIssue c₀ ctxIss
      let σ ← ProbOracleComp.sample (cfg.sig.sign sk (cfg.tag n ck c attr))
      let stS := { stC with signed := ⟨c, attr⟩ :: stC.signed }
      if !cfg.sig.verify pk (cfg.tag n ck c attr) σ then return ([], stS)
      let tInit := if cfg.proofFreeIssue then 0 else c₀
      let xInit := if cfg.proofFreeIssue then c₀ else 0
      let tid := stS.base.tokens.length
      return (encSilentOption encActClientIssueReply (some ⟨tid, ⟨c, pf⟩, ⟨c₀, σ⟩⟩),
        { stS with base := { stS.base with tokens := stS.base.tokens ++
            [some ⟨0, ctxIss, dm.nfSec, tInit, xInit, cfg.proofFreeIssue, c, σ⟩] } })
  | .clientSpend tid chal debit =>
    match st.base.tokens[tid]? with
    | none => pure ([], st)
    | some slot =>
      match slot with
      | none => pure ([], st)
      | some ht =>
        if !decide (debit ≤ cfg.maxCredit n ∧ debit ≤ ht.t + ht.x ∧
            ht.t + ht.x - debit ≤ cfg.maxCredit n) then pure ([], st)
        else do
          let nfSec ← ProbOracleComp.sample (cfg.nfSecretGen n)
          let rNext ← ProbOracleComp.sample (cfg.com.openSample n)
          let cNext := cfg.com.eval n ck (encActComMsg dm) rNext
          let tNext := ht.t + ht.x - debit
          let nf := cfg.deriveNf n nfSec
          let stmt : ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
            ⟨pk, ht.ctxIss, chal, nf, debit, cNext⟩
          let stmtW := encActSpendStmt stmt
          let pf ← List.take (proofBound n (ck.length + stmtW.length)) <$>
            ProbOracleComp.query ((), stmtW)
          let psid := st.base.pendingSpends.length
          return (encSilentOption (encProd encNat encActSpendRequest)
              (some (psid, ⟨nf, debit, cNext, pf⟩)),
            { st with
              honestComs := st.honestComs ++ [(cNext, rNext)]
              simStmts := stmt :: st.simStmts
              base := { st.base with
                tokens := st.base.tokens.set tid none
                pendingSpends := st.base.pendingSpends ++
                  [some ⟨0, ht.ctxIss, dm.nfSec, tNext, cNext⟩]
                honestNullifiers := nf :: st.base.honestNullifiers
                logged := ⟨nf, ht.ctxIss, chal, debit⟩ :: st.base.logged } })
  | .clientFinalize psid resp =>
    match st.base.pendingSpends[psid]? with
    | none => pure ([], st)
    | some slot =>
      match slot with
      | none => pure ([], st)
      | some hps =>
        if decide (resp.refund ≤ cfg.maxCredit n) &&
            cfg.sig.verify pk
              (cfg.tag n ck hps.cNext ⟨false, resp.refund, hps.ctxIss⟩) resp.sig then
          let tid := st.base.tokens.length
          pure (encSilentOption encNat (some tid),
            { st with base := { st.base with
                pendingSpends := st.base.pendingSpends.set psid none
                tokens := st.base.tokens ++ [some ⟨0, hps.ctxIss, dm.nfSec, hps.tNext,
                  resp.refund, false, hps.cNext, resp.sig⟩] } })
        else pure ([], st)

/-- Open word-level latched handler for `actNoReissueSigForgerWord`: simulates spend proofs locally
and forwards `.refund`/`.clientIssue` signing calls to the external `Unit` oracle with `sigBound`
truncation. -/
def actNoReissueSigHandlerWord (cfg : WordActConfig) (sigBound : ℕ → ℕ → ℕ)
    (n : ℕ) (ck : List Bool) (dm : ActComMsg (List Bool) (List Bool)) (pk : List Bool)
    (req : Unit × List Bool) (st : ActNoReissueState wordActCarriers) :
    FunctionOracleComp Unit (List Bool × ActNoReissueState wordActCarriers) :=
  if st.firstFresh.isSome then
    pure ([], st)
  else match actChalBindQueryDecoder.decode req.2 with
  | .issue _ _ _ => pure ([], st)
  | .spend sreq ctxIss chal =>
    let stmt : ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
      ⟨pk, ctxIss, chal, sreq.nf, sreq.debit, sreq.cNext⟩
    if !(decide (sreq.debit ≤ cfg.maxCredit n) &&
        cfg.spendSys.verify n ck (encActSpendStmt stmt) sreq.proof) then
      pure ([], st)
    else if decide (stmt ∈ st.simStmts) then
      let rid := st.base.pendingRef.length
      pure (encSilentOption encActSpendReply (some ⟨sreq.nf, sreq.debit, rid⟩),
        { st with base := { st.base with
            pendingRef := st.base.pendingRef ++ [some ⟨sreq.cNext, ctxIss⟩] } })
    else
      pure ([], { st with firstFresh := some (stmt, sreq.proof) })
  | .refund rid amount =>
    match st.base.pendingRef[rid]? with
    | none => pure ([], st)
    | some slot =>
      match slot with
      | none => pure ([], st)
      | some refSt =>
        let st' :=
          { st with base := { st.base with pendingRef := st.base.pendingRef.set rid none } }
        if !decide (amount ≤ cfg.maxCredit n) then pure ([], st')
        else do
          let attr : ActTagAttr (List Bool) := ⟨false, amount, refSt.ctxIss⟩
          let tgt := cfg.tag n ck refSt.cNext attr
          let σ ← List.take (sigBound n tgt.length) <$> ProbOracleComp.query ((), tgt)
          return (encSilentOption encActSpendResponse (some ⟨amount, σ⟩),
            { st' with signed := ⟨refSt.cNext, attr⟩ :: st'.signed })
  | .clientIssue c₀ ctxIss =>
    if !(decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit n) && actValidInitCredit (cfg.toTyped n ck) c₀) then
      pure ([], st)
    else do
      let r ← ProbOracleComp.sample (cfg.com.openSample n)
      let c := cfg.com.eval n ck (encActComMsg dm) r
      let stC := { st with honestComs := st.honestComs ++ [(c, r)] }
      let pf ← ProbOracleComp.sample (cfg.issueSys.simulate n ck (encActIssueStmt ⟨ctxIss, c₀, c⟩))
      if !cfg.issueSys.verify n ck (encActIssueStmt ⟨ctxIss, c₀, c⟩) pf then return ([], stC)
      let attr := actIssueAttr cfg.proofFreeIssue c₀ ctxIss
      let tgt := cfg.tag n ck c attr
      let σ ← List.take (sigBound n tgt.length) <$> ProbOracleComp.query ((), tgt)
      let stS := { stC with signed := ⟨c, attr⟩ :: stC.signed }
      if !cfg.sig.verify pk tgt σ then return ([], stS)
      let tInit := if cfg.proofFreeIssue then 0 else c₀
      let xInit := if cfg.proofFreeIssue then c₀ else 0
      let tid := stS.base.tokens.length
      return (encSilentOption encActClientIssueReply (some ⟨tid, ⟨c, pf⟩, ⟨c₀, σ⟩⟩),
        { stS with base := { stS.base with tokens := stS.base.tokens ++
            [some ⟨0, ctxIss, dm.nfSec, tInit, xInit, cfg.proofFreeIssue, c, σ⟩] } })
  | .clientSpend tid chal debit =>
    match st.base.tokens[tid]? with
    | none => pure ([], st)
    | some slot =>
      match slot with
      | none => pure ([], st)
      | some ht =>
        if !decide (debit ≤ cfg.maxCredit n ∧ debit ≤ ht.t + ht.x ∧
            ht.t + ht.x - debit ≤ cfg.maxCredit n) then pure ([], st)
        else do
          let nfSec ← ProbOracleComp.sample (cfg.nfSecretGen n)
          let rNext ← ProbOracleComp.sample (cfg.com.openSample n)
          let cNext := cfg.com.eval n ck (encActComMsg dm) rNext
          let tNext := ht.t + ht.x - debit
          let nf := cfg.deriveNf n nfSec
          let stmt : ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
            ⟨pk, ht.ctxIss, chal, nf, debit, cNext⟩
          let pf ← ProbOracleComp.sample (cfg.spendSys.simulate n ck (encActSpendStmt stmt))
          let psid := st.base.pendingSpends.length
          return (encSilentOption (encProd encNat encActSpendRequest)
              (some (psid, ⟨nf, debit, cNext, pf⟩)),
            { st with
              honestComs := st.honestComs ++ [(cNext, rNext)]
              simStmts := stmt :: st.simStmts
              base := { st.base with
                tokens := st.base.tokens.set tid none
                pendingSpends := st.base.pendingSpends ++
                  [some ⟨0, ht.ctxIss, dm.nfSec, tNext, cNext⟩]
                honestNullifiers := nf :: st.base.honestNullifiers
                logged := ⟨nf, ht.ctxIss, chal, debit⟩ :: st.base.logged } })
  | .clientFinalize psid resp =>
    match st.base.pendingSpends[psid]? with
    | none => pure ([], st)
    | some slot =>
      match slot with
      | none => pure ([], st)
      | some hps =>
        if decide (resp.refund ≤ cfg.maxCredit n) &&
            cfg.sig.verify pk
              (cfg.tag n ck hps.cNext ⟨false, resp.refund, hps.ctxIss⟩) resp.sig then
          let tid := st.base.tokens.length
          pure (encSilentOption encNat (some tid),
            { st with base := { st.base with
                pendingSpends := st.base.pendingSpends.set psid none
                tokens := st.base.tokens ++ [some ⟨0, hps.ctxIss, dm.nfSec, hps.tNext,
                  resp.refund, false, hps.cNext, resp.sig⟩] } })
        else pure ([], st)

/-- Closed `ProbComp` latched word handler signing locally under `sk`, simulating spend proofs
locally, and optionally planting a challenge commitment `cStar` at honest-commitment slot `jStar`
when `plant? = some (jStar, cStar)`. -/
def actNoReissueLocalHandlerWord (cfg : WordActConfig)
    (n : ℕ) (ck : List Bool) (dm : ActComMsg (List Bool) (List Bool)) (pk sk : List Bool)
    (plant? : Option (ℕ × List Bool))
    (req : Unit × List Bool) (st : ActNoReissueState wordActCarriers) :
    ProbComp (List Bool × ActNoReissueState wordActCarriers) :=
  if st.firstFresh.isSome then
    pure ([], st)
  else match actChalBindQueryDecoder.decode req.2 with
  | .issue _ _ _ => pure ([], st)
  | .spend sreq ctxIss chal =>
    let stmt : ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
      ⟨pk, ctxIss, chal, sreq.nf, sreq.debit, sreq.cNext⟩
    if !(decide (sreq.debit ≤ cfg.maxCredit n) &&
        cfg.spendSys.verify n ck (encActSpendStmt stmt) sreq.proof) then
      pure ([], st)
    else if decide (stmt ∈ st.simStmts) then
      let rid := st.base.pendingRef.length
      pure (encSilentOption encActSpendReply (some ⟨sreq.nf, sreq.debit, rid⟩),
        { st with base := { st.base with
            pendingRef := st.base.pendingRef ++ [some ⟨sreq.cNext, ctxIss⟩] } })
    else
      pure ([], { st with firstFresh := some (stmt, sreq.proof) })
  | .refund rid amount =>
    match st.base.pendingRef[rid]? with
    | none => pure ([], st)
    | some slot =>
      match slot with
      | none => pure ([], st)
      | some refSt =>
        let st' :=
          { st with base := { st.base with pendingRef := st.base.pendingRef.set rid none } }
        if !decide (amount ≤ cfg.maxCredit n) then pure ([], st')
        else do
          let attr : ActTagAttr (List Bool) := ⟨false, amount, refSt.ctxIss⟩
          let σ ← cfg.sig.sign sk (cfg.tag n ck refSt.cNext attr)
          return (encSilentOption encActSpendResponse (some ⟨amount, σ⟩),
            { st' with signed := ⟨refSt.cNext, attr⟩ :: st'.signed })
  | .clientIssue c₀ ctxIss =>
    if !(decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit n) && actValidInitCredit (cfg.toTyped n ck) c₀) then
      pure ([], st)
    else do
      let r ← cfg.com.openSample n
      let c := match plant? with
        | none => cfg.com.eval n ck (encActComMsg dm) r
        | some (jStar, cStar) =>
          if decide (st.honestComs.length = jStar) then cStar
          else cfg.com.eval n ck (encActComMsg dm) r
      let stC := { st with honestComs := st.honestComs ++ [(c, r)] }
      let pf ← cfg.issueSys.simulate n ck (encActIssueStmt ⟨ctxIss, c₀, c⟩)
      if !cfg.issueSys.verify n ck (encActIssueStmt ⟨ctxIss, c₀, c⟩) pf then return ([], stC)
      let attr := actIssueAttr cfg.proofFreeIssue c₀ ctxIss
      let σ ← cfg.sig.sign sk (cfg.tag n ck c attr)
      let stS := { stC with signed := ⟨c, attr⟩ :: stC.signed }
      if !cfg.sig.verify pk (cfg.tag n ck c attr) σ then return ([], stS)
      let tInit := if cfg.proofFreeIssue then 0 else c₀
      let xInit := if cfg.proofFreeIssue then c₀ else 0
      let tid := stS.base.tokens.length
      return (encSilentOption encActClientIssueReply (some ⟨tid, ⟨c, pf⟩, ⟨c₀, σ⟩⟩),
        { stS with base := { stS.base with tokens := stS.base.tokens ++
            [some ⟨0, ctxIss, dm.nfSec, tInit, xInit, cfg.proofFreeIssue, c, σ⟩] } })
  | .clientSpend tid chal debit =>
    match st.base.tokens[tid]? with
    | none => pure ([], st)
    | some slot =>
      match slot with
      | none => pure ([], st)
      | some ht =>
        if !decide (debit ≤ cfg.maxCredit n ∧ debit ≤ ht.t + ht.x ∧
            ht.t + ht.x - debit ≤ cfg.maxCredit n) then pure ([], st)
        else do
          let nfSec ← cfg.nfSecretGen n
          let rNext ← cfg.com.openSample n
          let cNext := match plant? with
            | none => cfg.com.eval n ck (encActComMsg dm) rNext
            | some (jStar, cStar) =>
              if decide (st.honestComs.length = jStar) then cStar
              else cfg.com.eval n ck (encActComMsg dm) rNext
          let tNext := ht.t + ht.x - debit
          let nf := cfg.deriveNf n nfSec
          let stmt : ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
            ⟨pk, ht.ctxIss, chal, nf, debit, cNext⟩
          let pf ← cfg.spendSys.simulate n ck (encActSpendStmt stmt)
          let psid := st.base.pendingSpends.length
          return (encSilentOption (encProd encNat encActSpendRequest)
              (some (psid, ⟨nf, debit, cNext, pf⟩)),
            { st with
              honestComs := st.honestComs ++ [(cNext, rNext)]
              simStmts := stmt :: st.simStmts
              base := { st.base with
                tokens := st.base.tokens.set tid none
                pendingSpends := st.base.pendingSpends ++
                  [some ⟨0, ht.ctxIss, dm.nfSec, tNext, cNext⟩]
                honestNullifiers := nf :: st.base.honestNullifiers
                logged := ⟨nf, ht.ctxIss, chal, debit⟩ :: st.base.logged } })
  | .clientFinalize psid resp =>
    match st.base.pendingSpends[psid]? with
    | none => pure ([], st)
    | some slot =>
      match slot with
      | none => pure ([], st)
      | some hps =>
        if decide (resp.refund ≤ cfg.maxCredit n) &&
            cfg.sig.verify pk
              (cfg.tag n ck hps.cNext ⟨false, resp.refund, hps.ctxIss⟩) resp.sig then
          let tid := st.base.tokens.length
          pure (encSilentOption encNat (some tid),
            { st with base := { st.base with
                pendingSpends := st.base.pendingSpends.set psid none
                tokens := st.base.tokens ++ [some ⟨0, hps.ctxIss, dm.nfSec, hps.tNext,
                  resp.refund, false, hps.cNext, resp.sig⟩] } })
        else pure ([], st)

/-- Local latched runner sampling `(pk, sk) ← cfg.sig.keyGen n` and running `A` against
`actNoReissueLocalHandlerWord` with optional planted commitment `plant?`. -/
def runActNoReissueLocalWord (cfg : WordActConfig) (mode : ACT.VerifiabilityMode)
    (dummyNfSec dummyCtx : ℕ → List Bool)
    (A : WordActChalBindAdversary) (n : ℕ) (ck : List Bool)
    (plant? : Option (ℕ × List Bool)) :
    ProbComp (List Bool × ACT.ChalBindOutput wordActTypes × ActNoReissueState wordActCarriers) := do
  let kp ← cfg.sig.keyGen n
  let vk? : Option (List Bool) := match mode with | .pub => some kp.1 | .priv => none
  let dm : ActComMsg (List Bool) (List Bool) := ⟨dummyNfSec n, dummyCtx n, 0⟩
  let (out, st) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (actNoReissueLocalHandlerWord cfg n ck dm kp.1 kp.2 plant?))
    (A n (encActKeyInput (ck, kp.1, vk?)))).run actNoReissueInitState
  return (kp.1, out, st)

private structure ActNoReissueClientSpendInput where
  n : ℕ
  ck : List Bool
  plant? : Option (ℕ × List Bool)
  dm : ActComMsg (List Bool) (List Bool)
  pk : List Bool
  st : ActNoReissueState wordActCarriers
  tid : ℕ
  chal : List Bool
  debit : ℕ

private enc_structure encActNoReissueClientSpendInput : ActNoReissueClientSpendInput where
  n : encUnary, ck : encBits, plant? : (encSilentOption (encProd encUnary encBits)),
  dm : encActComMsg, pk : encBits, st : encActNoReissueState,
  tid : encNat, chal : encBits, debit : encNat

attribute [fun_prop] encActNoReissueClientSpendInput_n_polyTime
  encActNoReissueClientSpendInput_ck_polyTime encActNoReissueClientSpendInput_plant?_polyTime
  encActNoReissueClientSpendInput_dm_polyTime encActNoReissueClientSpendInput_pk_polyTime
  encActNoReissueClientSpendInput_st_polyTime encActNoReissueClientSpendInput_tid_polyTime
  encActNoReissueClientSpendInput_chal_polyTime encActNoReissueClientSpendInput_debit_polyTime
  encActNoReissueClientSpendInput_mk_polyTime

private theorem isOraclePPTOn_actNoReissueClientSpendSimExt (cfg : WordActConfig)
    {proofBound : ℕ → ℕ → ℕ}
    (hproofBound : ComputableInPolyTime (fun p : ℕ × ℕ => proofBound p.1 p.2)
      (encProd encUnary encUnary) encUnary) :
    IsOraclePPTOn encActNoReissueClientSpendInput (encProd encBits encActNoReissueState)
      (fun a =>
        match a.st.base.tokens[a.tid]? with
        | none => pure ([], a.st)
        | some slot =>
          match slot with
          | none => pure ([], a.st)
          | some ht =>
            if !decide (a.debit ≤ cfg.maxCredit a.n ∧ a.debit ≤ ht.t + ht.x ∧
                ht.t + ht.x - a.debit ≤ cfg.maxCredit a.n) then pure ([], a.st)
            else do
              let nfSec ← ProbOracleComp.sample (cfg.nfSecretGen a.n)
              let rNext ← ProbOracleComp.sample (cfg.com.openSample a.n)
              let cNext := cfg.com.eval a.n a.ck (encActComMsg a.dm) rNext
              let tNext := ht.t + ht.x - a.debit
              let nf := cfg.deriveNf a.n nfSec
              let stmt : ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
                ⟨a.pk, ht.ctxIss, a.chal, nf, a.debit, cNext⟩
              let stmtW := encActSpendStmt stmt
              let pf ← List.take (proofBound a.n (a.ck.length + stmtW.length)) <$>
                ProbOracleComp.query ((), stmtW)
              let psid := a.st.base.pendingSpends.length
              return (encSilentOption (encProd encNat encActSpendRequest)
                  (some (psid, ⟨nf, a.debit, cNext, pf⟩)),
                { a.st with
                  honestComs := a.st.honestComs ++ [(cNext, rNext)]
                  simStmts := stmt :: a.st.simStmts
                  base := { a.st.base with
                    tokens := a.st.base.tokens.set a.tid none
                    pendingSpends := a.st.base.pendingSpends ++
                      [some ⟨0, ht.ctxIss, a.dm.nfSec, tNext, cNext⟩]
                    honestNullifiers := nf :: a.st.base.honestNullifiers
                    logged := ⟨nf, ht.ctxIss, a.chal, a.debit⟩ :: a.st.base.logged } })) := by
  realize_ppt

private theorem isPPTOn_actNoReissueClientSpendLocal (cfg : WordActConfig) :
    IsPPTOn encActNoReissueClientSpendInput (encProd encBits encActNoReissueState)
      (fun a =>
        match a.st.base.tokens[a.tid]? with
        | none => pure ([], a.st)
        | some slot =>
          match slot with
          | none => pure ([], a.st)
          | some ht =>
            if !decide (a.debit ≤ cfg.maxCredit a.n ∧ a.debit ≤ ht.t + ht.x ∧
                ht.t + ht.x - a.debit ≤ cfg.maxCredit a.n) then pure ([], a.st)
            else do
              let nfSec ← cfg.nfSecretGen a.n
              let rNext ← cfg.com.openSample a.n
              let cNext := match a.plant? with
                | none => cfg.com.eval a.n a.ck (encActComMsg a.dm) rNext
                | some (jStar, cStar) =>
                  if decide (a.st.honestComs.length = jStar) then cStar
                  else cfg.com.eval a.n a.ck (encActComMsg a.dm) rNext
              let tNext := ht.t + ht.x - a.debit
              let nf := cfg.deriveNf a.n nfSec
              let stmt : ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
                ⟨a.pk, ht.ctxIss, a.chal, nf, a.debit, cNext⟩
              let pf ← cfg.spendSys.simulate a.n a.ck (encActSpendStmt stmt)
              let psid := a.st.base.pendingSpends.length
              return (encSilentOption (encProd encNat encActSpendRequest)
                  (some (psid, ⟨nf, a.debit, cNext, pf⟩)),
                { a.st with
                  honestComs := a.st.honestComs ++ [(cNext, rNext)]
                  simStmts := stmt :: a.st.simStmts
                  base := { a.st.base with
                    tokens := a.st.base.tokens.set a.tid none
                    pendingSpends := a.st.base.pendingSpends ++
                      [some ⟨0, ht.ctxIss, a.dm.nfSec, tNext, cNext⟩]
                    honestNullifiers := nf :: a.st.base.honestNullifiers
                    logged := ⟨nf, ht.ctxIss, a.chal, a.debit⟩ :: a.st.base.logged } })) := by
  realize_ppt

/-- `actNoReissueSimExtHandlerWord` is uniform strict oracle PPT whenever `proofBound` is unary
polynomial-time. -/
theorem isOraclePPTOn_actNoReissueSimExtHandlerWord (cfg : WordActConfig)
    {proofBound : ℕ → ℕ → ℕ}
    (hproofBound : ComputableInPolyTime (fun p : ℕ × ℕ => proofBound p.1 p.2)
      (encProd encUnary encUnary) encUnary) :
    IsOraclePPTOn
      (encHandlerCall
        (encProd (encProd encUnary encBits) (encProd encActComMsg (encProd encBits encBits)))
        encUnit encActNoReissueState)
      (encProd encBits encActNoReissueState)
      (fun ⟨caller, req, st⟩ =>
        actNoReissueSimExtHandlerWord cfg proofBound caller.1.1 caller.1.2 caller.2.1
          caller.2.2.1 caller.2.2.2 req st) := by
  let encC := encProd (encProd encUnary encBits) (encProd encActComMsg (encProd encBits encBits))
  let encH := encHandlerCall encC encUnit encActNoReissueState
  have hcond : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × ActComMsg (List Bool) (List Bool) × List Bool × List Bool) ×
          (Unit × List Bool) × ActNoReissueState wordActCarriers =>
        decide (p.2.2.firstFresh.isSome = true))
      encH encBool := by
    dsimp only [encH, encHandlerCall, encC]
    realize_ppt
  have hthen : IsOraclePPTOn encH (encProd encBits encActNoReissueState)
      (fun p : ((ℕ × List Bool) × ActComMsg (List Bool) (List Bool) × List Bool × List Bool) ×
          (Unit × List Bool) × ActNoReissueState wordActCarriers =>
        (pure ([], p.2.2) :
          FunctionOracleComp Unit (List Bool × ActNoReissueState wordActCarriers))) := by
    dsimp only [encH, encHandlerCall, encC]
    realize_ppt
  dsimp only [actNoReissueSimExtHandlerWord]
  refine IsOraclePPTOn.ite hcond hthen ?_
  refine isOraclePPTOn_actChalBindQueryCases
    (q := fun p : ((ℕ × List Bool) × ActComMsg (List Bool) (List Bool) × List Bool × List Bool) ×
        (Unit × List Bool) × ActNoReissueState wordActCarriers =>
      actChalBindQueryDecoder.decode p.2.1.2)
    (by dsimp only [encH, encHandlerCall, encC]; fun_prop) ?_ ?_ ?_ ?_ ?_ ?_
  · dsimp only [encH, encHandlerCall, encC]; realize_ppt
  · let ESp := encProd encH (encProd encActSpendRequest (encProd encBits encBits))
    have hmem : ComputableInPolyTime
        (fun p : (((ℕ × List Bool) × ActComMsg (List Bool) (List Bool) × List Bool × List Bool) ×
            (Unit × List Bool) × ActNoReissueState wordActCarriers) ×
            (ActSpendRequest (List Bool) (List Bool) (List Bool) × List Bool × List Bool) =>
          decide ((⟨p.1.1.2.2.1, p.2.2.1, p.2.2.2, p.2.1.nf, p.2.1.debit, p.2.1.cNext⟩ :
            ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) ∈
            p.1.2.2.simStmts))
        ESp encBool :=
      ComputableInPolyTime.decide_mem (by dsimp only [ESp, encH, encHandlerCall, encC]; fun_prop)
        (by dsimp only [ESp, encH, encHandlerCall, encC]; fun_prop)
    have hlen : ComputableInPolyTime
        (fun p : (((ℕ × List Bool) × ActComMsg (List Bool) (List Bool) × List Bool × List Bool) ×
            (Unit × List Bool) × ActNoReissueState wordActCarriers) ×
            (ActSpendRequest (List Bool) (List Bool) (List Bool) × List Bool × List Bool) =>
          p.1.2.2.base.pendingRef.length)
        ESp encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length_list _).comp
          (by dsimp only [ESp, encH, encHandlerCall, encC]; fun_prop))
    dsimp only [ESp, encH, encHandlerCall, encC] at hmem hlen ⊢
    realize_ppt
  · dsimp only [encH, encHandlerCall, encC]; realize_ppt
  · let ECI := encProd encH (encProd encNat encBits)
    have hlen : ComputableInPolyTime
        (fun p : (((ℕ × List Bool) × ActComMsg (List Bool) (List Bool) × List Bool × List Bool) ×
            (Unit × List Bool) × ActNoReissueState wordActCarriers) × (ℕ × List Bool) =>
          p.1.2.2.base.tokens.length)
        ECI encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length_list _).comp
          (by dsimp only [ECI, encH, encHandlerCall, encC]; fun_prop))
    dsimp only [ECI, encH, encHandlerCall, encC] at hlen ⊢
    realize_ppt
  · exact (isOraclePPTOn_actNoReissueClientSpendSimExt cfg hproofBound).preprocess
      (prepare := fun p : (((ℕ × List Bool) × ActComMsg (List Bool) (List Bool) ×
          List Bool × List Bool) × (Unit × List Bool) × ActNoReissueState wordActCarriers) ×
          (ℕ × List Bool × ℕ) =>
        ⟨p.1.1.1.1, p.1.1.1.2, none, p.1.1.2.1, p.1.1.2.2.1, p.1.2.2, p.2.1, p.2.2.1, p.2.2.2⟩)
      (by realize_ppt)
  · let ECF := encProd encH (encProd encNat encActSpendResponse)
    have hlen : ComputableInPolyTime
        (fun p : (((ℕ × List Bool) × ActComMsg (List Bool) (List Bool) × List Bool × List Bool) ×
            (Unit × List Bool) × ActNoReissueState wordActCarriers) ×
            (ℕ × ActSpendResponse (List Bool)) =>
          p.1.2.2.base.tokens.length)
        ECF encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length_list _).comp
          (by dsimp only [ECF, encH, encHandlerCall, encC]; fun_prop))
    dsimp only [ECF, encH, encHandlerCall, encC] at hlen ⊢
    realize_ppt

/-- `actNoReissueSigHandlerWord` is uniform strict oracle PPT whenever `sigBound` is unary
polynomial-time. -/
theorem isOraclePPTOn_actNoReissueSigHandlerWord (cfg : WordActConfig)
    {sigBound : ℕ → ℕ → ℕ}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      (encProd encUnary encUnary) encUnary) :
    IsOraclePPTOn
      (encHandlerCall
        (encProd (encProd encUnary encBits) (encProd encBits encActComMsg))
        encUnit encActNoReissueState)
      (encProd encBits encActNoReissueState)
      (fun ⟨caller, req, st⟩ =>
        actNoReissueSigHandlerWord cfg sigBound caller.1.1 caller.2.1 caller.2.2 caller.1.2
          req st) := by
  let encC := encProd (encProd encUnary encBits) (encProd encBits encActComMsg)
  let encH := encHandlerCall encC encUnit encActNoReissueState
  have hcond : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool × ActComMsg (List Bool) (List Bool)) ×
          (Unit × List Bool) × ActNoReissueState wordActCarriers =>
        decide (p.2.2.firstFresh.isSome = true))
      encH encBool := by
    dsimp only [encH, encHandlerCall, encC]
    realize_ppt
  have hthen : IsOraclePPTOn encH (encProd encBits encActNoReissueState)
      (fun p : ((ℕ × List Bool) × List Bool × ActComMsg (List Bool) (List Bool)) ×
          (Unit × List Bool) × ActNoReissueState wordActCarriers =>
        (pure ([], p.2.2) :
          FunctionOracleComp Unit (List Bool × ActNoReissueState wordActCarriers))) := by
    dsimp only [encH, encHandlerCall, encC]
    realize_ppt
  dsimp only [actNoReissueSigHandlerWord]
  refine IsOraclePPTOn.ite hcond hthen ?_
  refine isOraclePPTOn_actChalBindQueryCases
    (q := fun p : ((ℕ × List Bool) × List Bool × ActComMsg (List Bool) (List Bool)) ×
        (Unit × List Bool) × ActNoReissueState wordActCarriers =>
      actChalBindQueryDecoder.decode p.2.1.2)
    (by dsimp only [encH, encHandlerCall, encC]; fun_prop) ?_ ?_ ?_ ?_ ?_ ?_
  · dsimp only [encH, encHandlerCall, encC]; realize_ppt
  · let ESp := encProd encH (encProd encActSpendRequest (encProd encBits encBits))
    have hmem : ComputableInPolyTime
        (fun p : (((ℕ × List Bool) × List Bool × ActComMsg (List Bool) (List Bool)) ×
            (Unit × List Bool) × ActNoReissueState wordActCarriers) ×
            (ActSpendRequest (List Bool) (List Bool) (List Bool) × List Bool × List Bool) =>
          decide ((⟨p.1.1.1.2, p.2.2.1, p.2.2.2, p.2.1.nf, p.2.1.debit, p.2.1.cNext⟩ :
            ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) ∈
            p.1.2.2.simStmts))
        ESp encBool :=
      ComputableInPolyTime.decide_mem (by dsimp only [ESp, encH, encHandlerCall, encC]; fun_prop)
        (by dsimp only [ESp, encH, encHandlerCall, encC]; fun_prop)
    have hlen : ComputableInPolyTime
        (fun p : (((ℕ × List Bool) × List Bool × ActComMsg (List Bool) (List Bool)) ×
            (Unit × List Bool) × ActNoReissueState wordActCarriers) ×
            (ActSpendRequest (List Bool) (List Bool) (List Bool) × List Bool × List Bool) =>
          p.1.2.2.base.pendingRef.length)
        ESp encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length_list _).comp
          (by dsimp only [ESp, encH, encHandlerCall, encC]; fun_prop))
    dsimp only [ESp, encH, encHandlerCall, encC] at hmem hlen ⊢
    realize_ppt
  · dsimp only [encH, encHandlerCall, encC]; realize_ppt
  · let ECI := encProd encH (encProd encNat encBits)
    have hlen : ComputableInPolyTime
        (fun p : (((ℕ × List Bool) × List Bool × ActComMsg (List Bool) (List Bool)) ×
            (Unit × List Bool) × ActNoReissueState wordActCarriers) × (ℕ × List Bool) =>
          p.1.2.2.base.tokens.length)
        ECI encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length_list _).comp
          (by dsimp only [ECI, encH, encHandlerCall, encC]; fun_prop))
    dsimp only [ECI, encH, encHandlerCall, encC] at hlen ⊢
    realize_ppt
  · refine ((isPPTOn_actNoReissueClientSpendLocal cfg).isOraclePPTOn.preprocess
      (prepare := fun p : (((ℕ × List Bool) × List Bool × ActComMsg (List Bool) (List Bool)) ×
          (Unit × List Bool) × ActNoReissueState wordActCarriers) × (ℕ × List Bool × ℕ) =>
        ⟨p.1.1.1.1, p.1.1.2.1, none, p.1.1.2.2, p.1.1.1.2, p.1.2.2, p.2.1, p.2.2.1, p.2.2.2⟩)
      (by realize_ppt)).of_eq fun p => ?_
    rcases p.1.2.2.base.tokens[p.2.1]? with _ | _ | ht
    · simp only [ProbOracleComp.sample_pure]
    · simp only [ProbOracleComp.sample_pure]
    · dsimp only
      split_ifs
      · simp only [ProbOracleComp.sample_pure]
      · simp only [ProbOracleComp.sample_bind, ProbOracleComp.sample_pure]
  · let ECF := encProd encH (encProd encNat encActSpendResponse)
    have hlen : ComputableInPolyTime
        (fun p : (((ℕ × List Bool) × List Bool × ActComMsg (List Bool) (List Bool)) ×
            (Unit × List Bool) × ActNoReissueState wordActCarriers) ×
            (ℕ × ActSpendResponse (List Bool)) =>
          p.1.2.2.base.tokens.length)
        ECF encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length_list _).comp
          (by dsimp only [ECF, encH, encHandlerCall, encC]; fun_prop))
    dsimp only [ECF, encH, encHandlerCall, encC] at hlen ⊢
    realize_ppt

/-- `actNoReissueLocalHandlerWord` is uniform strict PPT. -/
theorem isPPTOn_actNoReissueLocalHandlerWord (cfg : WordActConfig) :
    IsPPTOn
      (encHandlerCall
        (encProd (encProd encUnary (encProd encBits (encSilentOption (encProd encUnary encBits))))
          (encProd encActComMsg (encProd encBits encBits)))
        encUnit encActNoReissueState)
      (encProd encBits encActNoReissueState)
      (fun ⟨caller, req, st⟩ =>
        actNoReissueLocalHandlerWord cfg caller.1.1 caller.1.2.1 caller.2.1 caller.2.2.1
          caller.2.2.2 caller.1.2.2 req st) := by
  let encC := encProd
    (encProd encUnary (encProd encBits (encSilentOption (encProd encUnary encBits))))
    (encProd encActComMsg (encProd encBits encBits))
  let encH := encHandlerCall encC encUnit encActNoReissueState
  have hcond : ComputableInPolyTime
      (fun p : ((ℕ × List Bool × Option (ℕ × List Bool)) ×
          ActComMsg (List Bool) (List Bool) × List Bool × List Bool) ×
          (Unit × List Bool) × ActNoReissueState wordActCarriers =>
        decide (p.2.2.firstFresh.isSome = true))
      encH encBool := by
    dsimp only [encH, encHandlerCall, encC]
    realize_ppt
  have hthen : IsPPTOn encH (encProd encBits encActNoReissueState)
      (fun p : ((ℕ × List Bool × Option (ℕ × List Bool)) ×
          ActComMsg (List Bool) (List Bool) × List Bool × List Bool) ×
          (Unit × List Bool) × ActNoReissueState wordActCarriers =>
        (pure ([], p.2.2) : ProbComp (List Bool × ActNoReissueState wordActCarriers))) := by
    dsimp only [encH, encHandlerCall, encC]
    realize_ppt
  dsimp only [actNoReissueLocalHandlerWord]
  refine IsPPTOn.ite hcond hthen ?_
  refine isPPTOn_actChalBindQueryCases
    (q := fun p : ((ℕ × List Bool × Option (ℕ × List Bool)) ×
        ActComMsg (List Bool) (List Bool) × List Bool × List Bool) ×
        (Unit × List Bool) × ActNoReissueState wordActCarriers =>
      actChalBindQueryDecoder.decode p.2.1.2)
    (by dsimp only [encH, encHandlerCall, encC]; fun_prop) ?_ ?_ ?_ ?_ ?_ ?_
  · dsimp only [encH, encHandlerCall, encC]; realize_ppt
  · let ESp := encProd encH (encProd encActSpendRequest (encProd encBits encBits))
    have hmem : ComputableInPolyTime
        (fun p : (((ℕ × List Bool × Option (ℕ × List Bool)) ×
            ActComMsg (List Bool) (List Bool) × List Bool × List Bool) ×
            (Unit × List Bool) × ActNoReissueState wordActCarriers) ×
            (ActSpendRequest (List Bool) (List Bool) (List Bool) × List Bool × List Bool) =>
          decide ((⟨p.1.1.2.2.1, p.2.2.1, p.2.2.2, p.2.1.nf, p.2.1.debit, p.2.1.cNext⟩ :
            ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) ∈
            p.1.2.2.simStmts))
        ESp encBool :=
      ComputableInPolyTime.decide_mem (by dsimp only [ESp, encH, encHandlerCall, encC]; fun_prop)
        (by dsimp only [ESp, encH, encHandlerCall, encC]; fun_prop)
    have hlen : ComputableInPolyTime
        (fun p : (((ℕ × List Bool × Option (ℕ × List Bool)) ×
            ActComMsg (List Bool) (List Bool) × List Bool × List Bool) ×
            (Unit × List Bool) × ActNoReissueState wordActCarriers) ×
            (ActSpendRequest (List Bool) (List Bool) (List Bool) × List Bool × List Bool) =>
          p.1.2.2.base.pendingRef.length)
        ESp encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length_list _).comp
          (by dsimp only [ESp, encH, encHandlerCall, encC]; fun_prop))
    dsimp only [ESp, encH, encHandlerCall, encC] at hmem hlen ⊢
    realize_ppt
  · dsimp only [encH, encHandlerCall, encC]; realize_ppt
  · let ECI := encProd encH (encProd encNat encBits)
    have hlen : ComputableInPolyTime
        (fun p : (((ℕ × List Bool × Option (ℕ × List Bool)) ×
            ActComMsg (List Bool) (List Bool) × List Bool × List Bool) ×
            (Unit × List Bool) × ActNoReissueState wordActCarriers) × (ℕ × List Bool) =>
          p.1.2.2.base.tokens.length)
        ECI encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length_list _).comp
          (by dsimp only [ECI, encH, encHandlerCall, encC]; fun_prop))
    have hhcLen : ComputableInPolyTime
        (fun p : (((ℕ × List Bool × Option (ℕ × List Bool)) ×
            ActComMsg (List Bool) (List Bool) × List Bool × List Bool) ×
            (Unit × List Bool) × ActNoReissueState wordActCarriers) × (ℕ × List Bool) =>
          p.1.2.2.honestComs.length)
        ECI encUnary :=
      (ComputableInPolyTime.length_list _).comp
        (by dsimp only [ECI, encH, encHandlerCall, encC]; fun_prop)
    dsimp only [ECI, encH, encHandlerCall, encC] at hlen hhcLen ⊢
    realize_ppt
  · exact (isPPTOn_actNoReissueClientSpendLocal cfg).preprocess
      (prepare := fun p : (((ℕ × List Bool × Option (ℕ × List Bool)) ×
          ActComMsg (List Bool) (List Bool) × List Bool × List Bool) ×
          (Unit × List Bool) × ActNoReissueState wordActCarriers) × (ℕ × List Bool × ℕ) =>
        ⟨p.1.1.1.1, p.1.1.1.2.1, p.1.1.1.2.2, p.1.1.2.1, p.1.1.2.2.1, p.1.2.2,
          p.2.1, p.2.2.1, p.2.2.2⟩)
      (by realize_ppt)
  · let ECF := encProd encH (encProd encNat encActSpendResponse)
    have hlen : ComputableInPolyTime
        (fun p : (((ℕ × List Bool × Option (ℕ × List Bool)) ×
            ActComMsg (List Bool) (List Bool) × List Bool × List Bool) ×
            (Unit × List Bool) × ActNoReissueState wordActCarriers) ×
            (ℕ × ActSpendResponse (List Bool)) =>
          p.1.2.2.base.tokens.length)
        ECF encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length_list _).comp
          (by dsimp only [ECF, encH, encHandlerCall, encC]; fun_prop))
    dsimp only [ECF, encH, encHandlerCall, encC] at hlen ⊢
    realize_ppt

/-- Helper deriving polynomial upper bounds on primitive lengths used in latched-state growth. -/
theorem wordActConfig_primitive_length_bounds (cfg : WordActConfig) :
    ∃ (cR dR cCom dCom cNf dNf cDer dDer cTag dTag cSign dSign cMax dMax : ℕ),
      (∀ n r, r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
        r.length ≤ cR * (n + 1) ^ dR) ∧
      (∀ n ck msg r, (cfg.com.eval n ck msg r).length ≤
        cCom * (2 * n + 2 * ck.length + 2 * msg.length + r.length + 7) ^ dCom) ∧
      (∀ n nfSec, nfSec ∈ (ProbComp.eval (cfg.nfSecretGen n)).support →
        nfSec.length ≤ cNf * (n + 1) ^ dNf) ∧
      (∀ n nfSec, (cfg.deriveNf n nfSec).length ≤
        cDer * (2 * n + nfSec.length + 3) ^ dDer) ∧
      (∀ n ck c attr, (cfg.tag n ck c attr).length ≤
        cTag * (2 * n + 2 * ck.length + 2 * c.length + (encActTagAttr attr).length + 7) ^ dTag) ∧
      (∀ sk msg σ, σ ∈ (ProbComp.eval (cfg.sig.sign sk msg)).support →
        σ.length ≤ cSign * (2 * sk.length + msg.length + 3) ^ dSign) ∧
      (∀ n, (encNat (cfg.maxCredit n)).length ≤ cMax * (n + 1) ^ dMax) := by
  obtain ⟨cR, dR, hR⟩ := cfg.com.openSample_ppt.length_le
  obtain ⟨cCom, dCom, hCom⟩ := cfg.com.eval_polyTime.polyBounded_length.exists_le
  obtain ⟨cNf, dNf, hNf⟩ := cfg.nfSecretGen_ppt.length_le
  obtain ⟨cDer, dDer, hDer⟩ := cfg.deriveNf_polyTime.polyBounded_length.exists_le
  obtain ⟨cTag, dTag, hTag⟩ := cfg.tag_polyTime.polyBounded_length.exists_le
  obtain ⟨cSign, dSign, hSign⟩ := cfg.sig.sign_ppt.length_le
  obtain ⟨cMax, dMax, hMax⟩ := cfg.maxCredit_polyTime.polyBounded_length.exists_le
  refine ⟨cR, dR, cCom, dCom, cNf, dNf, cDer, dDer, cTag, dTag, cSign, dSign, cMax, dMax,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n r hr; simpa [encUnary_apply, encBits_apply] using hR n r hr
  · intro n ck msg r
    refine (hCom (n, ck, msg, r)).trans
      (Nat.mul_le_mul_left cCom (Nat.pow_le_pow_left ?_ dCom))
    enc_len [Unlinkability.encSecWordTriple]
  · intro n nfSec hnf; simpa [encUnary_apply, encBits_apply] using hNf n nfSec hnf
  · intro n nfSec
    refine (hDer (n, nfSec)).trans (Nat.mul_le_mul_left cDer (Nat.pow_le_pow_left ?_ dDer))
    enc_len
  · intro n ck c attr
    refine (hTag (n, ck, c, attr)).trans
      (Nat.mul_le_mul_left cTag (Nat.pow_le_pow_left ?_ dTag))
    enc_len
  · intro sk msg σ hσ
    refine (hSign (sk, msg) σ hσ).trans
      (Nat.mul_le_mul_left cSign (Nat.pow_le_pow_left ?_ dSign))
    enc_len
  · intro n; simpa [encUnary_apply] using hMax n

/-- `runActNoReissueLocalWord` is uniform strict PPT in `(n, ck, plant?)` whenever `dummyNfSec`,
`dummyCtx` are polynomial-time in unary `n` and `A` is uniform strict oracle PPT. -/
@[program_certificate]
theorem isPPTOn_runActNoReissueLocalWord (cfg : WordActConfig) (mode : ACT.VerifiabilityMode)
    {dummyNfSec dummyCtx : ℕ → List Bool}
    (hdummyNf : ComputableInPolyTime dummyNfSec encUnary encBits)
    (hdummyCtx : ComputableInPolyTime dummyCtx encUnary encBits)
    {A : WordActChalBindAdversary} (hA : IsOraclePPT encActChalBindOutput A) :
    IsPPTOn
      (encProd encUnary (encProd encBits (encSilentOption (encProd encUnary encBits))))
      (encProd encBits (encProd encActChalBindOutput encActNoReissueState))
      (fun p => runActNoReissueLocalWord cfg mode dummyNfSec dummyCtx A p.1 p.2.1 p.2.2) := by
  obtain ⟨dc, dd, hdec⟩ := actChalBindQueryDecoder.computableInPolyTime.polyBounded_length.exists_le
  simp only [encBits_apply] at hdec
  obtain ⟨qC, qD, hqb⟩ := hA.on.query_bounds
  obtain ⟨cR, dR, cCom, dCom, cNf, dNf, cDer, dDer, cTag, dTag, cSign, dSign, cMax, dMax,
    hR, hCom, hNf, hDer, hTag, hSign, hMax⟩ := wordActConfig_primitive_length_bounds cfg
  let encCaller := encProd
    (encProd encUnary (encProd encBits (encSilentOption (encProd encUnary encBits))))
    (encProd encActComMsg (encProd encBits encBits))
  let prepare (a : (ℕ × List Bool × Option (ℕ × List Bool)) ×
      ActComMsg (List Bool) (List Bool) × List Bool × List Bool) : ℕ × List Bool :=
    let vk? : Option (List Bool) := match mode with | .pub => some a.2.2.1 | .priv => none
    (a.1.1, encActKeyInput (a.1.2.1, a.2.2.1, vk?))
  have hprep : ComputableInPolyTime prepare encCaller (encProd encUnary encBits) := by
    cases mode <;> (dsimp only [prepare, encCaller]; realize_ppt)
  let Q (a : (ℕ × List Bool × Option (ℕ × List Bool)) ×
      ActComMsg (List Bool) (List Bool) × List Bool × List Bool) : ℕ :=
    qC * ((encProd encUnary encBits (prepare a)).length + 1) ^ qD
  have hQ_poly : ComputableInPolyTime Q encCaller encUnary := by
    have hw : ComputableInPolyTime (fun a => encProd encUnary encBits (prepare a))
        encCaller encBits := hprep.of_enc_eq fun _ => rfl
    dsimp only [Q]
    fun_prop
  let B (a : (ℕ × List Bool × Option (ℕ × List Bool)) ×
      ActComMsg (List Bool) (List Bool) × List Bool × List Bool) : ℕ :=
    (encCaller a).length
  let D (a : (ℕ × List Bool × Option (ℕ × List Bool)) ×
      ActComMsg (List Bool) (List Bool) × List Bool × List Bool) : ℕ :=
    dc * (Q a + 1) ^ dd
  let B_r (a : (ℕ × List Bool × Option (ℕ × List Bool)) ×
      ActComMsg (List Bool) (List Bool) × List Bool × List Bool) : ℕ :=
    cR * (B a + 1) ^ dR
  let B_com (a : (ℕ × List Bool × Option (ℕ × List Bool)) ×
      ActComMsg (List Bool) (List Bool) × List Bool × List Bool) : ℕ :=
    D a + B a + cCom * (2 * B a + 2 * B a + 2 * B a + B_r a + 7) ^ dCom
  let B_der (a : (ℕ × List Bool × Option (ℕ × List Bool)) ×
      ActComMsg (List Bool) (List Bool) × List Bool × List Bool) : ℕ :=
    cDer * (2 * B a + cNf * (B a + 1) ^ dNf + 3) ^ dDer
  let B_maxL (a : (ℕ × List Bool × Option (ℕ × List Bool)) ×
      ActComMsg (List Bool) (List Bool) × List Bool × List Bool) : ℕ :=
    cMax * (B a + 1) ^ dMax
  let B_tag (a : (ℕ × List Bool × Option (ℕ × List Bool)) ×
      ActComMsg (List Bool) (List Bool) × List Bool × List Bool) : ℕ :=
    cTag * (2 * B a + 2 * B a + 2 * B_com a + (2 * B_maxL a + D a + 5) + 7) ^ dTag
  let B_sig (a : (ℕ × List Bool × Option (ℕ × List Bool)) ×
      ActComMsg (List Bool) (List Bool) × List Bool × List Bool) : ℕ :=
    D a + cSign * (2 * B a + B_tag a + 3) ^ dSign
  let growth (a : (ℕ × List Bool × Option (ℕ × List Bool)) ×
      ActComMsg (List Bool) (List Bool) × List Bool × List Bool) : ℕ :=
    64 * (D a + B_com a + B a + B_maxL a + B_sig a + B_r a + B_der a + B a + D a + 8)
  have hQ_pb : PolyBounded (fun a => (encCaller a).length) Q := by
    have hw : ComputableInPolyTime (fun a => encProd encUnary encBits (prepare a))
        encCaller encBits := hprep.of_enc_eq fun _ => rfl
    have hwl := hw.polyBounded_length
    dsimp only [Q]
    growth_poly
  have hgrowth_pb : PolyBounded (fun a => (encCaller a).length) growth := by
    dsimp only [growth, B_sig, B_tag, B_maxL, B_der, B_com, B_r, D, B]
    growth_poly
  have hrunOpen := hA.on.run_interpret_preprocess_open_of_budget (External := Empty)
    (input := encCaller) (operationEncoding := encUnit) (stateEncoding := encActNoReissueState)
    (handler := fun a req st =>
      ProbOracleComp.sample (actNoReissueLocalHandlerWord cfg a.1.1 a.1.2.1 a.2.1
        a.2.2.1 a.2.2.2 a.1.2.2 req st))
    (prepare := prepare) (initial := fun _ => actNoReissueInitState)
    (budget := Q) (growth := growth)
    hprep (isPPTOn_actNoReissueLocalHandlerWord cfg).isOraclePPTOn
    (ComputableInPolyTime.const _) hQ_poly
    (fun a => (hqb (prepare a)).1) (fun a => (hqb (prepare a)).2)
    (fun a _ st => ActNoReissueEntryBound (D a) (B_com a) (B a) (cfg.maxCredit a.1.1) st)
    (fun a => actNoReissueEntryBound_init _ _ _ _) hgrowth_pb
    (fun a _ req st _ hw hinv res hres => by
      have hmem := (ProbOracleComp.support_sample _).subset hres
      have hB_n : a.1.1 ≤ B a := by dsimp only [B, encCaller]; enc_len
      have hB_ck : a.1.2.1.length ≤ B a := by dsimp only [B, encCaller]; enc_len
      have hB_dm : (encActComMsg a.2.1).length ≤ B a := by dsimp only [B, encCaller]; enc_len
      have hB_dmNf : a.2.1.nfSec.length ≤ B a := by
        dsimp only [B, encCaller]; enc_len [encActComMsg_apply]
      have hB_pk : a.2.2.1.length ≤ B a := by dsimp only [B, encCaller]; enc_len
      have hB_sk : a.2.2.2.length ≤ B a := by dsimp only [B, encCaller]; enc_len
      have hD_q : (encActChalBindQuery (actChalBindQueryDecoder.decode req.2)).length ≤ D a :=
        (hdec req.2).trans (Nat.mul_le_mul_left dc (Nat.pow_le_pow_left (by omega) dd))
      have hmax_le : (encNat (cfg.maxCredit a.1.1)).length ≤ B_maxL a :=
        (hMax a.1.1).trans (Nat.mul_le_mul_left cMax (Nat.pow_le_pow_left (by omega) dMax))
      have halloc : ∀ r, r ∈ (ProbComp.eval (cfg.com.openSample a.1.1)).support →
          r.length ≤ B_r a ∧
          (match a.1.2.2 with
            | none => cfg.com.eval a.1.1 a.1.2.1 (encActComMsg a.2.1) r
            | some (jStar, cStar) =>
              if decide (st.honestComs.length = jStar) then cStar
              else cfg.com.eval a.1.1 a.1.2.1 (encActComMsg a.2.1) r).length ≤ B_com a := by
        intro r hr
        have hrL : r.length ≤ B_r a :=
          (hR a.1.1 r hr).trans (Nat.mul_le_mul_left cR (Nat.pow_le_pow_left (by omega) dR))
        have hce : (cfg.com.eval a.1.1 a.1.2.1 (encActComMsg a.2.1) r).length ≤ B_com a :=
          ((hCom a.1.1 a.1.2.1 (encActComMsg a.2.1) r).trans
            (Nat.mul_le_mul_left cCom (Nat.pow_le_pow_left (by omega) dCom))).trans
            (Nat.le_add_left _ _)
        refine ⟨hrL, ?_⟩
        cases hpl : a.1.2.2 with
        | none => exact hce
        | some jc =>
          dsimp only
          split_ifs
          · have hcS : jc.2.length ≤ B a := by
              have ha : a = ((a.1.1, a.1.2.1, some jc), a.2) := by
                rcases a with ⟨⟨an, ack, apl⟩, adm, apk, ask⟩
                dsimp only at hpl
                subst hpl
                rfl
              dsimp only [B, encCaller]; rw [ha]; enc_len [encSilentOption_some]
            dsimp only [B_com]; omega
          · exact hce
      have hstep := actNoReissueState_growth_of_step
        (B_ctx := D a) (B_com := B_com a) (B_nf := B a) (B_max := cfg.maxCredit a.1.1)
        (B_sig := B_sig a) (B_r := B_r a) (B_der := B_der a) (B_pk := B a) (D := D a)
        le_rfl (by dsimp only [B_com]; omega) (by dsimp only [B_sig]; omega)
        (actChalBindQueryDecoder.decode req.2) hD_q a.2.2.1 hB_pk a.2.1.nfSec hB_dmNf
        cfg.proofFreeIssue st res.2 hinv ?_
      · refine ⟨hstep.1, hstep.2.trans ?_⟩
        dsimp only [growth]; omega
      · dsimp only [actNoReissueLocalHandlerWord] at hmem
        cases hff : st.firstFresh.isSome
        swap
        · simp only [hff, ↓reduceIte] at hmem
          supp_cases hmem; exact Or.inl rfl
        · simp only [hff, Bool.false_eq_true, ↓reduceIte] at hmem
          cases hq : actChalBindQueryDecoder.decode req.2 with
          | issue _ _ _ =>
            simp only [hq] at hmem; supp_cases hmem; exact Or.inl rfl
          | spend sreq ctxIss chal =>
            simp only [hq] at hmem
            split_ifs at hmem with h1 h2
            · supp_cases hmem; exact Or.inl rfl
            · supp_cases hmem; exact Or.inr (Or.inl ⟨sreq, ctxIss, chal, rfl, Or.inl rfl⟩)
            · supp_cases hmem
              have hdeb : sreq.debit ≤ cfg.maxCredit a.1.1 := by
                by_contra h
                exact h1 (by simp only [h, decide_false, Bool.false_and, Bool.not_false])
              exact Or.inr (Or.inl ⟨sreq, ctxIss, chal, rfl, Or.inr ⟨hdeb, rfl⟩⟩)
          | refund rid amount =>
            simp only [hq] at hmem
            rcases hget : st.base.pendingRef[rid]? with _ | _ | refSt <;>
              simp only [hget] at hmem
            · supp_cases hmem; exact Or.inl rfl
            · supp_cases hmem; exact Or.inl rfl
            · split_ifs at hmem with ha
              · supp_cases hmem
                exact Or.inr (Or.inr (Or.inl ⟨rid, amount, refSt, rfl, hget, Or.inl rfl⟩))
              · supp_cases hmem with ⟨σ, _, rfl⟩
                have hamt : amount ≤ cfg.maxCredit a.1.1 := by
                  by_contra h
                  exact ha (by simp only [h, decide_false, Bool.not_false])
                exact Or.inr (Or.inr (Or.inl ⟨rid, amount, refSt, rfl, hget,
                  Or.inr ⟨hamt, rfl⟩⟩))
          | clientIssue c₀ ctxIss =>
            simp only [hq] at hmem
            by_cases hg : (decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit a.1.1) &&
                actValidInitCredit (cfg.toTyped a.1.1 a.1.2.1) c₀) = true
            · simp only [hg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmem
              have hc₀ : c₀ ≤ cfg.maxCredit a.1.1 := by
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
                exact hg.1.2
              have hctxL : ctxIss.length ≤ D a := by
                rw [hq] at hD_q
                change (encActChalBindQuerySum (.inr (.inr (.inr (.inl (c₀, ctxIss)))))).length ≤
                  D a at hD_q
                enc_len [encActChalBindQuerySum] at hD_q
              supp_cases hmem with ⟨r, hr, pf, _, hmem⟩
              obtain ⟨hrL, hcL⟩ := halloc r hr
              set c := match a.1.2.2 with
                | none => cfg.com.eval a.1.1 a.1.2.1 (encActComMsg a.2.1) r
                | some (jStar, cStar) =>
                  if decide (st.honestComs.length = jStar) then cStar
                  else cfg.com.eval a.1.1 a.1.2.1 (encActComMsg a.2.1) r
              by_cases hv1 :
                  cfg.issueSys.verify a.1.1 a.1.2.1 (encActIssueStmt ⟨ctxIss, c₀, c⟩) pf = true
              · simp only [hv1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmem
                supp_cases hmem with ⟨σ, hσ, hmem⟩
                by_cases hv2 : cfg.sig.verify a.2.2.1
                    (cfg.tag a.1.1 a.1.2.1 c (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)) σ = true
                · simp only [hv2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmem
                  supp_cases hmem
                  have hdL : (encNat (actIssueAttr cfg.proofFreeIssue c₀ ctxIss).delta).length ≤
                      B_maxL a := by
                    refine (length_encNat_mono ?_).trans hmax_le
                    cases cfg.proofFreeIssue
                    · exact Nat.zero_le _
                    · exact hc₀
                  have hattr : (encActTagAttr (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)).length ≤
                      2 * B_maxL a + D a + 5 := by
                    have hctx' : (actIssueAttr cfg.proofFreeIssue c₀ ctxIss).ctxIss = ctxIss := by
                      cases cfg.proofFreeIssue <;> rfl
                    enc_len [encActTagAttr_apply, hctx']
                  have htgt : (cfg.tag a.1.1 a.1.2.1 c
                      (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)).length ≤ B_tag a := by
                    dsimp only [B_tag]
                    exact (hTag a.1.1 a.1.2.1 c _).trans
                      (Nat.mul_le_mul_left cTag (Nat.pow_le_pow_left (by omega) dTag))
                  have hσL : σ.length ≤ B_sig a := by
                    dsimp only [B_sig]
                    exact ((hSign a.2.2.2 _ σ hσ).trans
                      (Nat.mul_le_mul_left cSign (Nat.pow_le_pow_left (by omega) dSign))).trans
                      (Nat.le_add_left _ _)
                  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c₀, ctxIss, c, r, rfl, hc₀, hcL, hrL,
                    Or.inr (Or.inr ⟨σ, hσL, rfl⟩)⟩)))
                · simp only [hv2, Bool.not_false, ↓reduceIte] at hmem
                  supp_cases hmem
                  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c₀, ctxIss, c, r, rfl, hc₀, hcL, hrL,
                    Or.inr (Or.inl rfl)⟩)))
              · simp only [hv1, Bool.not_false, ↓reduceIte] at hmem
                supp_cases hmem
                exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c₀, ctxIss, c, r, rfl, hc₀, hcL, hrL,
                  Or.inl rfl⟩)))
            · simp only [hg, Bool.not_false, ↓reduceIte] at hmem
              supp_cases hmem; exact Or.inl rfl
          | clientSpend tid chal debit =>
            simp only [hq] at hmem
            rcases hget : st.base.tokens[tid]? with _ | _ | ht <;> simp only [hget] at hmem
            · supp_cases hmem; exact Or.inl rfl
            · supp_cases hmem; exact Or.inl rfl
            · split_ifs at hmem with hg
              · supp_cases hmem; exact Or.inl rfl
              · have hgd : debit ≤ cfg.maxCredit a.1.1 ∧
                    ht.t + ht.x - debit ≤ cfg.maxCredit a.1.1 := by
                  have hall : debit ≤ cfg.maxCredit a.1.1 ∧ debit ≤ ht.t + ht.x ∧
                      ht.t + ht.x - debit ≤ cfg.maxCredit a.1.1 := by
                    by_contra h
                    exact hg (by simp only [h, decide_false, Bool.not_false])
                  exact ⟨hall.1, hall.2.2⟩
                supp_cases hmem with ⟨nfSec, hnfSec, rNext, hrNext, pf, _, rfl⟩
                obtain ⟨hrL, hcL⟩ := halloc rNext hrNext
                have hnfSecL : nfSec.length ≤ cNf * (B a + 1) ^ dNf :=
                  (hNf a.1.1 nfSec hnfSec).trans
                    (Nat.mul_le_mul_left cNf (Nat.pow_le_pow_left (by omega) dNf))
                have hderL : (cfg.deriveNf a.1.1 nfSec).length ≤ B_der a :=
                  (hDer a.1.1 nfSec).trans
                    (Nat.mul_le_mul_left cDer (Nat.pow_le_pow_left (by omega) dDer))
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨tid, chal, debit, ht,
                  cfg.deriveNf a.1.1 nfSec, _, rNext, rfl, hget, hgd.1, hgd.2,
                  hderL, hcL, hrL, rfl⟩))))
          | clientFinalize psid resp =>
            simp only [hq] at hmem
            rcases hget : st.base.pendingSpends[psid]? with _ | _ | hps <;>
              simp only [hget] at hmem
            · supp_cases hmem; exact Or.inl rfl
            · supp_cases hmem; exact Or.inl rfl
            · split_ifs at hmem with hg
              · supp_cases hmem
                have hrefund : resp.refund ≤ cfg.maxCredit a.1.1 := by
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
                  exact hg.1
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨psid, resp, hps, rfl, hget,
                  hrefund, rfl⟩))))
              · supp_cases hmem; exact Or.inl rfl)
  have hrunClosed : IsPPTOn encCaller (encProd encActChalBindOutput encActNoReissueState)
      (fun a => (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (actNoReissueLocalHandlerWord cfg a.1.1 a.1.2.1 a.2.1 a.2.2.1 a.2.2.2 a.1.2.2))
        (A (prepare a).1 (prepare a).2)).run actNoReissueInitState) :=
    (hrunOpen.congr fun _ _ _ _ => by rw [ProbOracleComp.sample_run_interpret]).isPPTOn
  have _ := cfg.sig.keyGen_ppt
  cases mode <;>
    (dsimp only [prepare, encCaller] at hrunClosed ⊢
     realize_ppt [runActNoReissueLocalWord])

private theorem eval_actNoReissueLocalHandlerWord_eq (cfg : WordActConfig)
    (n : ℕ) (ck : List Bool) (dm : ActComMsg (List Bool) (List Bool)) (pk sk : List Bool)
    (plant? : Option (ℕ × List Bool)) (req : Unit × List Bool)
    (st : ActNoReissueState wordActCarriers) :
    ProbComp.eval (actNoReissueLocalHandlerWord cfg n ck dm pk sk plant? req st) =
      ProbOracleComp.runWith
        (fun q s => ProbComp.eval (actNoReissueStep (cfg.toTyped n ck) dm pk id
          ((cfg.toTyped n ck).mint.sig.sign sk) (cfg.toTyped n ck).spendSys.simProve
          (fun idx => match plant? with
            | none => (fun r => ((cfg.toTyped n ck).mint.com.eval dm r, r)) <$>
                (cfg.toTyped n ck).mint.com.openSample
            | some (jStar, cStar) => do
                let r ← (cfg.toTyped n ck).mint.com.openSample
                return (if idx = jStar then cStar else (cfg.toTyped n ck).mint.com.eval dm r, r))
          q s))
        (encodeActChalBindReply (actChalBindQueryDecoder.decode req.2) <$>
          ProbOracleComp.query (actChalBindQueryDecoder.decode req.2)) st := by
  simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    actNoReissueLocalHandlerWord, actNoReissueStep]
  cases hff : st.firstFresh.isSome
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hq : actChalBindQueryDecoder.decode req.2 with
    | issue _ _ _ =>
      simp only [encodeActChalBindReply, encSilentOption_none, Prod.map_apply, id_eq,
        pmf_norm, PMF.pure_map]
    | spend sreq ctxIss chal =>
      dsimp only
      split_ifs <;> first
        | (simp only [WordActConfig.toTyped] at *; contradiction)
        | simp only [encodeActChalBindReply, encSilentOption_none, Prod.map_apply, id_eq,
            pmf_norm, PMF.pure_map]
    | refund rid amount =>
      dsimp only
      rcases st.base.pendingRef[rid]? with _ | _ | refSt
      · simp only [encodeActChalBindReply, encSilentOption_none, Prod.map_apply, id_eq,
          pmf_norm, PMF.pure_map]
      · simp only [encodeActChalBindReply, encSilentOption_none, Prod.map_apply, id_eq,
          pmf_norm, PMF.pure_map]
      · dsimp only
        split_ifs <;> first
          | (simp only [WordActConfig.toTyped] at *; contradiction)
          | (simp only [encodeActChalBindReply, encSilentOption_none, Prod.map_apply, id_eq,
              pmf_norm, PMF.pure_map]; done)
          | simp only [WordActConfig.toTyped, WordSignatureScheme.toScheme_sign,
              encodeActChalBindReply, Prod.map_apply, id_eq, pmf_norm, PMF.map_bind, PMF.pure_map]
    | clientIssue c₀ ctxIss =>
      dsimp only
      cases hg : (decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit n) &&
          actValidInitCredit (cfg.toTyped n ck) c₀)
      · have hg' : (decide (0 < c₀ ∧ c₀ ≤ (cfg.toTyped n ck).maxCredit) &&
            actValidInitCredit (cfg.toTyped n ck) c₀) = false := hg
        simp only [hg', Bool.not_false, ↓reduceIte, encodeActChalBindReply,
          encSilentOption_none, Prod.map_apply, id_eq, pmf_norm, PMF.pure_map]
      · have hg' : (decide (0 < c₀ ∧ c₀ ≤ (cfg.toTyped n ck).maxCredit) &&
            actValidInitCredit (cfg.toTyped n ck) c₀) = true := hg
        simp only [hg', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases plant? with
        | none =>
          simp only [WordActConfig.toTyped, actBlindComOfWord, blindComOfWord,
            WordSignatureScheme.toScheme_sign, WordSignatureScheme.toScheme_verify,
            id_eq, pmf_norm, PMF.bind_map, Function.comp_def]
          refine Probability.PMF.bind_congr_on_support _ _ _ fun r _ =>
            Probability.PMF.bind_congr_on_support _ _ _ fun pf _ => ?_
          by_cases hv1 : cfg.issueSys.verify n ck (encActIssueStmt ⟨ctxIss, c₀,
              cfg.com.eval n ck (encActComMsg dm) r⟩) pf = true
          · simp only [hv1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pmf_norm]
            refine Probability.PMF.bind_congr_on_support _ _ _ fun σ _ => ?_
            by_cases hv2 : cfg.sig.verify pk (cfg.tag n ck (cfg.com.eval n ck (encActComMsg dm) r)
                (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)) σ = true
            · simp only [hv2, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                encodeActChalBindReply, Prod.map_apply, id_eq, pmf_norm, PMF.pure_map]
              rfl
            · simp only [hv2, Bool.not_false, ↓reduceIte, encodeActChalBindReply,
                encSilentOption_none, Prod.map_apply, id_eq, pmf_norm, PMF.pure_map]
          · simp only [hv1, Bool.not_false, ↓reduceIte, encodeActChalBindReply,
              encSilentOption_none, Prod.map_apply, id_eq, pmf_norm, PMF.pure_map]
        | some jc =>
          simp only [WordActConfig.toTyped, actBlindComOfWord, blindComOfWord,
            WordSignatureScheme.toScheme_sign, WordSignatureScheme.toScheme_verify,
            id_eq, pmf_norm, decide_eq_true_eq]
          refine Probability.PMF.bind_congr_on_support _ _ _ fun r _ =>
            Probability.PMF.bind_congr_on_support _ _ _ fun pf _ => ?_
          set c : List Bool := if st.honestComs.length = jc.1 then jc.2
            else cfg.com.eval n ck (encActComMsg dm) r
          by_cases hv1 : cfg.issueSys.verify n ck (encActIssueStmt ⟨ctxIss, c₀, c⟩) pf = true
          · simp only [hv1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pmf_norm]
            refine Probability.PMF.bind_congr_on_support _ _ _ fun σ _ => ?_
            by_cases hv2 : cfg.sig.verify pk (cfg.tag n ck c
                (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)) σ = true
            · simp only [hv2, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                encodeActChalBindReply, Prod.map_apply, id_eq, pmf_norm, PMF.pure_map]
              rfl
            · simp only [hv2, Bool.not_false, ↓reduceIte, encodeActChalBindReply,
                encSilentOption_none, Prod.map_apply, id_eq, pmf_norm, PMF.pure_map]
          · simp only [hv1, Bool.not_false, ↓reduceIte, encodeActChalBindReply,
              encSilentOption_none, Prod.map_apply, id_eq, pmf_norm, PMF.pure_map]
    | clientSpend tid chal debit =>
      dsimp only
      rcases st.base.tokens[tid]? with _ | _ | ht
      · simp only [encodeActChalBindReply, encSilentOption_none, Prod.map_apply, id_eq,
          pmf_norm, PMF.pure_map]
      · simp only [encodeActChalBindReply, encSilentOption_none, Prod.map_apply, id_eq,
          pmf_norm, PMF.pure_map]
      · dsimp only
        split_ifs <;> first
          | (simp only [WordActConfig.toTyped] at *; contradiction)
          | (simp only [encodeActChalBindReply, encSilentOption_none, Prod.map_apply, id_eq,
              pmf_norm, PMF.pure_map]; done)
          | (cases plant? with
             | none =>
               simp only [WordActConfig.toTyped, actBlindComOfWord, blindComOfWord,
                 encodeActChalBindReply, Prod.map_apply, id_eq, pmf_norm, PMF.map_bind,
                 PMF.pure_map]
             | some jc =>
               simp only [WordActConfig.toTyped, actBlindComOfWord, blindComOfWord,
                 encodeActChalBindReply, Prod.map_apply, id_eq, pmf_norm, PMF.map_bind,
                 PMF.pure_map]
               refine Probability.PMF.bind_congr_on_support _ _ _ fun nfSec _ =>
                 Probability.PMF.bind_congr_on_support _ _ _ fun rNext _ => ?_
               by_cases hij : st.honestComs.length = jc.1 <;>
                 simp only [hij, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte])
    | clientFinalize psid resp =>
      dsimp only
      rcases st.base.pendingSpends[psid]? with _ | _ | hps
      · simp only [encodeActChalBindReply, encSilentOption_none, Prod.map_apply, id_eq,
          pmf_norm, PMF.pure_map]
      · simp only [encodeActChalBindReply, encSilentOption_none, Prod.map_apply, id_eq,
          pmf_norm, PMF.pure_map]
      · dsimp only
        split_ifs <;> first
          | (simp only [WordActConfig.toTyped, WordSignatureScheme.toScheme_verify] at *;
              contradiction)
          | simp only [encodeActChalBindReply, encSilentOption_none, Prod.map_apply, id_eq,
              pmf_norm, PMF.pure_map]
  · simp only [↓reduceIte]
    cases actChalBindQueryDecoder.decode req.2 <;>
      simp only [encodeActChalBindReply, encSilentOption_none, Prod.map_apply, id_eq,
        pmf_norm, PMF.pure_map]

/-- Exact `PMF` law equality between unplanted `runActNoReissueLocalWord` (`plant? = none`) and
`actNoReissueRun` (forgetting the secret key `sk`). -/
theorem eval_runActNoReissueLocalWord_none_eq (cfg : WordActConfig) (mode : ACT.VerifiabilityMode)
    (dummyNfSec dummyCtx : ℕ → List Bool) (A : WordActChalBindAdversary) (n : ℕ) (ck : List Bool) :
    ProbComp.eval (runActNoReissueLocalWord cfg mode dummyNfSec dummyCtx A n ck none) =
      (actNoReissueRun (cfg.toTyped n ck) mode (dummyNfSec n) (dummyCtx n) (A.toTyped n ck)).map
        fun ⟨kp, out, st⟩ => (kp.1, out, st) := by
  simp only [runActNoReissueLocalWord, actNoReissueRun,
    WordActChalBindAdversary.toTyped, WordActConfig.toTyped, WordSignatureScheme.toScheme_keyGen,
    ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.runWith_simulate,
    PMF.map_bind, PMF.map_comp, Function.comp_def, pmf_norm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ _ => ?_
  have hstep :
      (fun (req : Unit × List Bool) (st : ActNoReissueState wordActCarriers) =>
        ProbComp.eval (actNoReissueLocalHandlerWord cfg n ck ⟨dummyNfSec n, dummyCtx n, 0⟩ pk sk
          none req st)) =
      (fun (req : Unit × List Bool) (st : ActNoReissueState wordActCarriers) =>
        ProbOracleComp.runWith
          (fun q s => ProbComp.eval (actNoReissueStep (cfg.toTyped n ck)
            ⟨dummyNfSec n, dummyCtx n, 0⟩ pk id ((cfg.toTyped n ck).mint.sig.sign sk)
            (cfg.toTyped n ck).spendSys.simProve
            (fun _ => (fun r => ((cfg.toTyped n ck).mint.com.eval ⟨dummyNfSec n, dummyCtx n, 0⟩ r,
              r)) <$> (cfg.toTyped n ck).mint.com.openSample) q s))
          (encodeActChalBindReply (actChalBindQueryDecoder.decode req.2) <$>
            ProbOracleComp.query (actChalBindQueryDecoder.decode req.2)) st) := by
    funext req st
    exact eval_actNoReissueLocalHandlerWord_eq cfg n ck ⟨dummyNfSec n, dummyCtx n, 0⟩ pk sk none
      req st
  rw [hstep]
  rfl

/-- Exact `PMF` law equality between planted `runActNoReissueLocalWord` (`plant? = some (jStar,
cStar)`) and the planted latched execution inside `actNoReissueOpenInverter`. -/
theorem eval_runActNoReissueLocalWord_some_eq (cfg : WordActConfig) (mode : ACT.VerifiabilityMode)
    (dummyNfSec dummyCtx : ℕ → List Bool) (A : WordActChalBindAdversary) (n : ℕ)
    (ck cStar : List Bool) (jStar : ℕ) :
    ProbComp.eval
        (runActNoReissueLocalWord cfg mode dummyNfSec dummyCtx A n ck (some (jStar, cStar))) =
      (ProbComp.eval (cfg.sig.keyGen n)).bind fun kp =>
        let vk? : Option (List Bool) := match mode with | .pub => some kp.1 | .priv => none
        let dm : ActComMsg (List Bool) (List Bool) := ⟨dummyNfSec n, dummyCtx n, 0⟩
        (ProbComp.eval (((A.toTyped n ck kp.1 vk?).runState
          (actNoReissueStep (cfg.toTyped n ck) dm kp.1 id
            ((cfg.toTyped n ck).mint.sig.sign kp.2) (cfg.toTyped n ck).spendSys.simProve
            (fun idx => do
              let r ← (cfg.toTyped n ck).mint.com.openSample
              return (if idx = jStar then cStar
                else (cfg.toTyped n ck).mint.com.eval dm r, r)))).run
          actNoReissueInitState)).map fun ⟨out, st⟩ => (kp.1, out, st) := by
  simp only [runActNoReissueLocalWord, WordActChalBindAdversary.toTyped,
    ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.eval_runState,
    ProbOracleComp.runWith_simulate, PMF.map, Function.comp_def, pmf_norm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ _ => ?_
  have hstep :
      (fun (req : Unit × List Bool) (st : ActNoReissueState wordActCarriers) =>
        ProbComp.eval (actNoReissueLocalHandlerWord cfg n ck ⟨dummyNfSec n, dummyCtx n, 0⟩ pk sk
          (some (jStar, cStar)) req st)) =
      (fun (req : Unit × List Bool) (st : ActNoReissueState wordActCarriers) =>
        ProbOracleComp.runWith
          (fun q s => ProbComp.eval (actNoReissueStep (cfg.toTyped n ck)
            ⟨dummyNfSec n, dummyCtx n, 0⟩ pk id ((cfg.toTyped n ck).mint.sig.sign sk)
            (cfg.toTyped n ck).spendSys.simProve
            (fun idx => do
              let r ← (cfg.toTyped n ck).mint.com.openSample
              return (if idx = jStar then cStar
                else (cfg.toTyped n ck).mint.com.eval ⟨dummyNfSec n, dummyCtx n, 0⟩ r, r)) q s))
          (encodeActChalBindReply (actChalBindQueryDecoder.decode req.2) <$>
            ProbOracleComp.query (actChalBindQueryDecoder.decode req.2)) st) := by
    funext req st
    exact eval_actNoReissueLocalHandlerWord_eq cfg n ck ⟨dummyNfSec n, dummyCtx n, 0⟩ pk sk
      (some (jStar, cStar)) req st
  rw [hstep]

end Handlers

end Cslib.Crypto.AnonymousToken.MintPresent
