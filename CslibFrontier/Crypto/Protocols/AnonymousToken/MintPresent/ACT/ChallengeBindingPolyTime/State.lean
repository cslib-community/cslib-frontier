/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Commitment.MultiHidingPolyTime
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.ACT.ChallengeBinding.Hops
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.ACT.PolyTimeEncoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Shared State Encoding, Query Branching, and Growth Bounds for `ACT-ChalBind`

Provides the shared polynomial-time building blocks for all four word-level `ACT-ChalBind`
reductions:

* `Cslib.Crypto.AnonymousToken.MintPresent.encActChalBindSimState`: framed encoding of
  `ActChalBindSimState wordActCarriers`.
* `Cslib.Crypto.AnonymousToken.MintPresent.wordActCommit`: uniform strict-PPT commitment sampler
  matching `WordOpeningCommitment.toCommitmentScheme.commitDist` on every key `(n, ck)`.
* `Cslib.Crypto.AnonymousToken.MintPresent.isOraclePPTOn_actChalBindQueryCases` and
  `Cslib.Crypto.AnonymousToken.MintPresent.isPPTOn_actChalBindQueryCases`: 6-case query branching
  combinators for `ACT.ChalBindQuery wordActTypes`.
* `Cslib.Crypto.AnonymousToken.MintPresent.ActChalBindStateBounded` and per-query encoded state
  length growth lemmas used by budget-bounded stateful substitution.
-/

@[expose] public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.AnonymousToken.Unlinkability (WordOpeningCommitment)
open scoped NNReal ENNReal

/-- Framed encoding of `ActChalBindSimState wordActCarriers`. -/
enc_structure encActChalBindSimState : ActChalBindSimState wordActCarriers where
  pendingRef : (encList (encSilentOption encActRefundState)),
  tokens : (encList (encSilentOption encActSimToken)),
  pendingSpends : (encList (encSilentOption encActSimPending)),
  honestNullifiers : (encList encBits),
  logged : (encList encActChalBindEntry)

attribute [fun_prop] encActChalBindSimState_pendingRef_polyTime
  encActChalBindSimState_tokens_polyTime encActChalBindSimState_pendingSpends_polyTime
  encActChalBindSimState_honestNullifiers_polyTime encActChalBindSimState_logged_polyTime
  encActChalBindSimState_mk_polyTime

/-- Polynomial-time constructor `SecretOpeningZKQuery.commit` into `encActZKQuery`. -/
@[fun_prop]
theorem encActZKQuery_commit_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → ActComMsg (List Bool) (List Bool)}
    (hf : ComputableInPolyTime f encIn encActComMsg) :
    ComputableInPolyTime (fun a => SecretOpeningZKQuery.commit (Stmt := ActZKStmt wordActCarriers)
      (AuxWit := ActZKAux wordActCarriers) (f a)) encIn encActZKQuery :=
  (ComputableInPolyTime.of_eq (f := actZKQueryEquiv.symm)
    (encIn := encSum encActComMsg (encProd (encList encNat) (encProd encActZKStmt encActZKAux)))
    (encOut := encActZKQuery) (fun s => by cases s <;> rfl)).comp
    ((ComputableInPolyTime.sumInl encActComMsg _).comp hf)

/-- Polynomial-time constructor `SecretOpeningZKQuery.prove` into `encActZKQuery`. -/
@[fun_prop]
theorem encActZKQuery_prove_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {fh : γ → List ℕ} {fs : γ → ActZKStmt wordActCarriers} {fa : γ → ActZKAux wordActCarriers}
    (hh : ComputableInPolyTime fh encIn (encList encNat))
    (hs : ComputableInPolyTime fs encIn encActZKStmt)
    (ha : ComputableInPolyTime fa encIn encActZKAux) :
    ComputableInPolyTime (fun a => SecretOpeningZKQuery.prove
      (Msg := ActComMsg (List Bool) (List Bool)) (fh a) (fs a) (fa a)) encIn encActZKQuery :=
  (ComputableInPolyTime.of_eq (f := actZKQueryEquiv.symm)
    (encIn := encSum encActComMsg (encProd (encList encNat) (encProd encActZKStmt encActZKAux)))
    (encOut := encActZKQuery) (fun s => by cases s <;> rfl)).comp
    ((ComputableInPolyTime.sumInr encActComMsg _).comp (hh.prod (hs.prod ha)))

/-- Polynomial-time certificate for the binary-arithmetic `.clientSpend` credit guard. -/
@[fun_prop, program_certificate]
theorem computableInPolyTime_actClientSpendGuard {γ : Type} {encIn : γ ↪ List Bool}
    {fMax fDeb fT fX : γ → ℕ}
    (hMax : ComputableInPolyTime fMax encIn encNat)
    (hDeb : ComputableInPolyTime fDeb encIn encNat)
    (hT : ComputableInPolyTime fT encIn encNat)
    (hX : ComputableInPolyTime fX encIn encNat) :
    ComputableInPolyTime
      (fun a => decide (fDeb a ≤ fMax a ∧ fDeb a ≤ fT a + fX a ∧ fT a + fX a - fDeb a ≤ fMax a))
      encIn encBool := by
  have hsum := ComputableInPolyTime.binary_add' hT hX
  have hsub := ComputableInPolyTime.binary_sub' hsum hDeb
  have h1 := ComputableInPolyTime.binary_le' hDeb hMax
  have h2 := ComputableInPolyTime.binary_le' hDeb hsum
  have h3 := ComputableInPolyTime.binary_le' hsub hMax
  have hand := ComputableInPolyTime.bool_and' h1 (ComputableInPolyTime.bool_and' h2 h3)
  exact hand.of_enc_eq fun a => by
    by_cases h1 : fDeb a ≤ fMax a <;> by_cases h2 : fDeb a ≤ fT a + fX a <;>
      by_cases h3 : fT a + fX a - fDeb a ≤ fMax a <;> simp [h1, h2, h3]

/-- Polynomial-time `Option.some` wrapper for `.clientSpend` replies (`ℕ × ActSpendRequest`). -/
@[fun_prop]
theorem encActClientSpendReply_some_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → ℕ × ActSpendRequest (List Bool) (List Bool) (List Bool)}
    (hf : ComputableInPolyTime f encIn (encProd encNat encActSpendRequest)) :
    ComputableInPolyTime (fun a => some (f a)) encIn
      (encSilentOption (encProd encNat encActSpendRequest)) :=
  (ComputableInPolyTime.optionSome (encProd encNat encActSpendRequest)).comp hf

/-- Uniform strict-PPT commitment sampler matching `Com.toCommitmentScheme.commitDist` on every
encoded key word `Com.toCommitmentScheme.encodeKey (m, ck) = encProd encUnary encBits (m, ck)`. -/
def wordActCommit (Com : WordOpeningCommitment)
    (_ : ℕ) (ckWord msg : List Bool) : ProbComp (List Bool × List Bool) := do
  let k := (Decoder.pair Decoder.unary Decoder.bits).decode ckWord
  let r ← Com.openSample k.1
  return (Com.eval k.1 k.2 msg r, r)

/-- `wordActCommit Com` is uniform strict PPT on `Commitment.encWordCommitInput`. -/
@[program_certificate]
theorem isPPTOn_wordActCommit (Com : WordOpeningCommitment) :
    IsPPTOn Commitment.encWordCommitInput (encProd encBits encBits)
      (fun p => wordActCommit Com p.1 p.2.1 p.2.2) := by
  have _ := Com.openSample_ppt
  realize_ppt [wordActCommit, Commitment.encWordCommitInput]

/-- Exact distribution equality between `wordActCommit Com` and
`Com.toCommitmentScheme.commitDist` for every `n`, key `k = (m, ck)`, and message word `msg`. -/
theorem eval_wordActCommit_eq (Com : WordOpeningCommitment) (n : ℕ) (k : ℕ × List Bool)
    (msg : List Bool) :
    ProbComp.eval (wordActCommit Com n (Com.toCommitmentScheme.encodeKey k) msg) =
      Com.toCommitmentScheme.commitDist n k msg := by
  simp only [wordActCommit, WordOpeningCommitment.toCommitmentScheme,
    (Decoder.pair Decoder.unary Decoder.bits).decode_enc, pmf_norm, PMF.map]

/-- Open oracle-PPT 6-way case split on an encoded `ACT.ChalBindQuery wordActTypes`. -/
theorem isOraclePPTOn_actChalBindQueryCases {Caller β Op : Type} [DecidableEq Op]
    {encIn : Caller ↪ List Bool} {encOut : β ↪ List Bool}
    {q : Caller → ACT.ChalBindQuery wordActTypes}
    (hq : ComputableInPolyTime q encIn encActChalBindQuery)
    {onIssue : Caller → ActIssueRequest (List Bool) (List Bool) → ℕ → List Bool →
      FunctionOracleComp Op β}
    {onSpend : Caller → ActSpendRequest (List Bool) (List Bool) (List Bool) →
      List Bool → List Bool → FunctionOracleComp Op β}
    {onRefund : Caller → ℕ → ℕ → FunctionOracleComp Op β}
    {onClientIssue : Caller → ℕ → List Bool → FunctionOracleComp Op β}
    {onClientSpend : Caller → ℕ → List Bool → ℕ → FunctionOracleComp Op β}
    {onClientFinalize : Caller → ℕ → ActSpendResponse (List Bool) → FunctionOracleComp Op β}
    (hIssue : IsOraclePPTOn
      (encProd encIn (encProd encActIssueRequest (encProd encNat encBits))) encOut
      (fun p => onIssue p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hSpend : IsOraclePPTOn
      (encProd encIn (encProd encActSpendRequest (encProd encBits encBits))) encOut
      (fun p => onSpend p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hRefund : IsOraclePPTOn (encProd encIn (encProd encNat encNat)) encOut
      (fun p => onRefund p.1 p.2.1 p.2.2))
    (hCI : IsOraclePPTOn (encProd encIn (encProd encNat encBits)) encOut
      (fun p => onClientIssue p.1 p.2.1 p.2.2))
    (hCS : IsOraclePPTOn (encProd encIn (encProd encNat (encProd encBits encNat))) encOut
      (fun p => onClientSpend p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hCF : IsOraclePPTOn (encProd encIn (encProd encNat encActSpendResponse)) encOut
      (fun p => onClientFinalize p.1 p.2.1 p.2.2)) :
    IsOraclePPTOn encIn encOut fun a => match q a with
      | .issue req c₀ ctxIss => onIssue a req c₀ ctxIss
      | .spend req ctxIss chal => onSpend a req ctxIss chal
      | .refund rid amount => onRefund a rid amount
      | .clientIssue c₀ ctxIss => onClientIssue a c₀ ctxIss
      | .clientSpend tid chal debit => onClientSpend a tid chal debit
      | .clientFinalize psid resp => onClientFinalize a psid resp := by
  have hsum : ComputableInPolyTime (fun a => actChalBindQueryEquiv (q a)) encIn
      encActChalBindQuerySum :=
    (ComputableInPolyTime.of_eq (f := actChalBindQueryEquiv) (encOut := encActChalBindQuerySum)
      fun _ => rfl).comp hq
  exact (IsOraclePPTOn.sumElim hsum hIssue
    (IsOraclePPTOn.sumElimSnd hSpend
      (IsOraclePPTOn.sumElimSnd hRefund
        (IsOraclePPTOn.sumElimSnd hCI
          (IsOraclePPTOn.sumElimSnd hCS hCF))))).of_eq fun a => by
    cases q a <;> rfl

/-- Closed strict-PPT 6-way case split on an encoded `ACT.ChalBindQuery wordActTypes`. -/
theorem isPPTOn_actChalBindQueryCases {Caller β : Type}
    {encIn : Caller ↪ List Bool} {encOut : β ↪ List Bool}
    {q : Caller → ACT.ChalBindQuery wordActTypes}
    (hq : ComputableInPolyTime q encIn encActChalBindQuery)
    {onIssue : Caller → ActIssueRequest (List Bool) (List Bool) → ℕ → List Bool → ProbComp β}
    {onSpend : Caller → ActSpendRequest (List Bool) (List Bool) (List Bool) →
      List Bool → List Bool → ProbComp β}
    {onRefund : Caller → ℕ → ℕ → ProbComp β}
    {onClientIssue : Caller → ℕ → List Bool → ProbComp β}
    {onClientSpend : Caller → ℕ → List Bool → ℕ → ProbComp β}
    {onClientFinalize : Caller → ℕ → ActSpendResponse (List Bool) → ProbComp β}
    (hIssue : IsPPTOn
      (encProd encIn (encProd encActIssueRequest (encProd encNat encBits))) encOut
      (fun p => onIssue p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hSpend : IsPPTOn
      (encProd encIn (encProd encActSpendRequest (encProd encBits encBits))) encOut
      (fun p => onSpend p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hRefund : IsPPTOn (encProd encIn (encProd encNat encNat)) encOut
      (fun p => onRefund p.1 p.2.1 p.2.2))
    (hCI : IsPPTOn (encProd encIn (encProd encNat encBits)) encOut
      (fun p => onClientIssue p.1 p.2.1 p.2.2))
    (hCS : IsPPTOn (encProd encIn (encProd encNat (encProd encBits encNat))) encOut
      (fun p => onClientSpend p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hCF : IsPPTOn (encProd encIn (encProd encNat encActSpendResponse)) encOut
      (fun p => onClientFinalize p.1 p.2.1 p.2.2)) :
    IsPPTOn encIn encOut fun a => match q a with
      | .issue req c₀ ctxIss => onIssue a req c₀ ctxIss
      | .spend req ctxIss chal => onSpend a req ctxIss chal
      | .refund rid amount => onRefund a rid amount
      | .clientIssue c₀ ctxIss => onClientIssue a c₀ ctxIss
      | .clientSpend tid chal debit => onClientSpend a tid chal debit
      | .clientFinalize psid resp => onClientFinalize a psid resp := by
  apply IsOraclePPTOn.isPPTOn
  exact (isOraclePPTOn_actChalBindQueryCases (Op := Empty) hq
    hIssue.isOraclePPTOn hSpend.isOraclePPTOn hRefund.isOraclePPTOn
    hCI.isOraclePPTOn hCS.isOraclePPTOn hCF.isOraclePPTOn).of_eq fun a => by
    cases q a <;> rfl

/-- Closed `ProbComp` stateful substitution under a caller-supplied query and request budget. -/
theorem isPPTOn_run_interpret_preprocess_of_budget
    {Operation α β Caller State : Type} [DecidableEq Operation]
    {source : α ↪ List Bool} {input : Caller ↪ List Bool} {output : β ↪ List Bool}
    {operationEncoding : Operation ↪ List Bool} {stateEncoding : State ↪ List Bool}
    {program : α → FunctionOracleComp Operation β}
    {handler : Caller → Operation × List Bool → State → ProbComp (List Bool × State)}
    {prepare : Caller → α} {initial : Caller → State} {budget growth : Caller → ℕ}
    (hprogram : IsOraclePPTOn source output program)
    (hprepare : ComputableInPolyTime prepare input source)
    (hhandler : IsPPTOn (encHandlerCall input operationEncoding stateEncoding)
      (encProd encBits stateEncoding) fun ⟨caller, req, state⟩ => handler caller req state)
    (hinitial : ComputableInPolyTime initial input stateEncoding)
    (hbudget : ComputableInPolyTime budget input encUnary)
    (hbounded : ∀ a, (program (prepare a)).IsQueryBounded (budget a))
    (hsatisfy : ∀ a, (program (prepare a)).QueriesSatisfy fun request =>
      request.2.length ≤ budget a)
    (invariant : Caller → ℕ → State → Prop) (hinit : ∀ a, invariant a 0 (initial a))
    (hgrowth : PolyBounded (fun a => (input a).length) growth)
    (hpreserve : ∀ a k req state, k < budget a → req.2.length ≤ budget a →
      invariant a k state → ∀ result ∈ (ProbComp.eval (handler a req state)).support,
        invariant a (k + 1) result.2 ∧
        (stateEncoding result.2).length ≤ (stateEncoding state).length + growth a) :
    IsPPTOn input (encProd output stateEncoding) (fun a =>
      (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m)) (handler a))
        (program (prepare a))).run (initial a)) :=
  ((hprogram.run_interpret_preprocess_open_of_budget (External := Empty)
    (handler := fun a req state => ProbOracleComp.sample (handler a req state))
    hprepare hhandler.isOraclePPTOn hinitial hbudget hbounded hsatisfy invariant hinit hgrowth
    fun a k req state hk hreq hinv result hresult =>
      hpreserve a k req state hk hreq hinv result
        ((ProbOracleComp.support_sample _).subset hresult)).congr
    fun _ _ _ _ => by rw [ProbOracleComp.sample_run_interpret]).isPPTOn

private theorem length_encList_set_none_le {α : Type} (enc : α ↪ List Bool)
    (l : List (Option α)) (i : ℕ) (a : α) (hget : l[i]? = some (some a)) :
    (encList (encSilentOption enc) (l.set i none)).length ≤
      (encList (encSilentOption enc) l).length := by
  have hset := length_encList_set_eq (encSilentOption enc) l i (some a) none hget
  have h0 : (encSilentOption enc none).length = 0 := by simp [encSilentOption_none]
  omega

/-- Static field-length invariant on `ActChalBindSimState wordActCarriers`, bounding every stored
`ActSimToken` and `ActSimPending` field uniformly by caller-only polynomial caps. -/
structure ActChalBindStateBounded (D nfCap cidCap comCap sigCap maxC : ℕ)
    (st : ActChalBindSimState wordActCarriers) : Prop where
  /-- Every stored honest token respects the uniform field-length caps. -/
  tokens_ok : ∀ ht, some ht ∈ st.tokens →
    (encNat ht.cid).length ≤ cidCap ∧
    ht.ctxIss.length ≤ D ∧
    ht.nfSec.length ≤ nfCap ∧
    (encNat ht.t).length ≤ maxC ∧
    (encNat ht.x).length ≤ maxC ∧
    ht.c.length ≤ comCap ∧
    ht.s.length ≤ sigCap
  /-- Every stored pending honest spend respects the uniform field-length caps. -/
  pending_ok : ∀ hps, some hps ∈ st.pendingSpends →
    (encNat hps.cidNext).length ≤ cidCap ∧
    hps.ctxIss.length ≤ D ∧
    hps.nfSecNext.length ≤ nfCap ∧
    (encNat hps.tNext).length ≤ maxC ∧
    hps.cNext.length ≤ comCap

/-- The empty simulation state satisfies `ActChalBindStateBounded` for every cap tuple. -/
theorem actChalBindStateBounded_empty (D nfCap cidCap comCap sigCap maxC : ℕ) :
    ActChalBindStateBounded D nfCap cidCap comCap sigCap maxC ⟨[], [], [], [], []⟩ :=
  ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩

/-- Encoded state-length bound for appending a pending refund entry on `.spend`. -/
theorem length_encActChalBindSimState_spend
    (st : ActChalBindSimState wordActCarriers) (cNext ctxIss : List Bool) (D : ℕ)
    (hc : cNext.length ≤ D) (hctx : ctxIss.length ≤ D) :
    (encActChalBindSimState
        { st with pendingRef := st.pendingRef ++ [some ⟨cNext, ctxIss⟩] }).length ≤
      (encActChalBindSimState st).length + 32 * D + 32 := by
  have hpr := AnonymousToken.length_encList_append_singleton
    (encSilentOption encActRefundState) st.pendingRef (some ⟨cNext, ctxIss⟩)
  have hsome : (encSilentOption encActRefundState (some ⟨cNext, ctxIss⟩)).length ≤
      3 * D + 4 := by
    rw [encSilentOption_some, List.length_cons]
    enc_len [encActRefundState_apply]
  enc_len [encActChalBindSimState_apply]

/-- Clearing an active pending refund slot does not increase encoded state length. -/
theorem length_encActChalBindSimState_clearRef
    (st : ActChalBindSimState wordActCarriers) (rid : ℕ)
    (refSt : ActRefundState (List Bool) (List Bool))
    (hget : st.pendingRef[rid]? = some (some refSt)) :
    (encActChalBindSimState
        { st with pendingRef := st.pendingRef.set rid none }).length ≤
      (encActChalBindSimState st).length := by
  have hset := length_encList_set_none_le encActRefundState st.pendingRef rid refSt hget
  enc_len [encActChalBindSimState_apply]

/-- Encoded state-length bound for appending a newly issued honest token on `.clientIssue`. -/
theorem length_encActChalBindSimState_addToken
    (st : ActChalBindSimState wordActCarriers) (tok : ActSimToken wordActCarriers)
    (D nfCap cidCap comCap sigCap maxC : ℕ)
    (hcid : (encNat tok.cid).length ≤ cidCap) (hctx : tok.ctxIss.length ≤ D)
    (hnf : tok.nfSec.length ≤ nfCap) (ht : (encNat tok.t).length ≤ maxC)
    (hx : (encNat tok.x).length ≤ maxC) (hc : tok.c.length ≤ comCap)
    (hs : tok.s.length ≤ sigCap) :
    (encActChalBindSimState
        { st with tokens := st.tokens ++ [some tok] }).length ≤
      (encActChalBindSimState st).length +
        32 * (D + nfCap + cidCap + comCap + sigCap + maxC) + 128 := by
  have htok := AnonymousToken.length_encList_append_singleton
    (encSilentOption encActSimToken) st.tokens (some tok)
  have hsome : (encSilentOption encActSimToken (some tok)).length ≤
      2 * cidCap + 2 * D + 2 * nfCap + 2 * maxC + 2 * maxC + 2 * comCap + sigCap + 16 := by
    rw [encSilentOption_some, List.length_cons]
    have hbool : (encBool tok.isInit).length ≤ 2 := by cases tok.isInit <;> decide
    enc_len [encActSimToken_apply]
  enc_len [encActChalBindSimState_apply]

/-- Encoded state-length bound for consuming a token and logging a pending spend on
`.clientSpend`. -/
theorem length_encActChalBindSimState_clientSpend
    (st : ActChalBindSimState wordActCarriers) (tid : ℕ) (ht : ActSimToken wordActCarriers)
    (hget : st.tokens[tid]? = some (some ht))
    (hps : ActSimPending wordActCarriers) (nf chal : List Bool) (debit : ℕ)
    (D nfCap nfOutCap cidCap comCap maxC : ℕ)
    (hcid : (encNat hps.cidNext).length ≤ cidCap) (hctx : hps.ctxIss.length ≤ D)
    (hnfS : hps.nfSecNext.length ≤ nfCap) (htN : (encNat hps.tNext).length ≤ maxC)
    (hcN : hps.cNext.length ≤ comCap)
    (hnf : nf.length ≤ nfOutCap) (hctxH : ht.ctxIss.length ≤ D)
    (hchal : chal.length ≤ D) (hdeb : (encNat debit).length ≤ maxC) :
    (encActChalBindSimState
        { st with
          tokens := st.tokens.set tid none
          pendingSpends := st.pendingSpends ++ [some hps]
          honestNullifiers := nf :: st.honestNullifiers
          logged := ⟨nf, ht.ctxIss, chal, debit⟩ :: st.logged }).length ≤
      (encActChalBindSimState st).length +
        32 * (D + nfCap + nfOutCap + cidCap + comCap + maxC) + 128 := by
  have hset := length_encList_set_none_le encActSimToken st.tokens tid ht hget
  have hpsApp := AnonymousToken.length_encList_append_singleton
    (encSilentOption encActSimPending) st.pendingSpends (some hps)
  have hsome : (encSilentOption encActSimPending (some hps)).length ≤
      2 * cidCap + 2 * D + 2 * nfCap + 2 * maxC + comCap + 12 := by
    rw [encSilentOption_some, List.length_cons]
    enc_len [encActSimPending_apply]
  have hlog : (encActChalBindEntry ⟨nf, ht.ctxIss, chal, debit⟩).length ≤
      2 * nfOutCap + 2 * D + 2 * D + maxC + 6 := by
    enc_len [encActChalBindEntry_apply]
  enc_len [encActChalBindSimState_apply]

/-- Encoded state-length bound for consuming a pending spend and appending a finalized token on
`.clientFinalize`. -/
theorem length_encActChalBindSimState_clientFinalize
    (st : ActChalBindSimState wordActCarriers) (psid : ℕ) (hps : ActSimPending wordActCarriers)
    (hget : st.pendingSpends[psid]? = some (some hps))
    (tok' : ActSimToken wordActCarriers)
    (D nfCap cidCap comCap sigCap maxC : ℕ)
    (hcid : (encNat tok'.cid).length ≤ cidCap) (hctx : tok'.ctxIss.length ≤ D)
    (hnf : tok'.nfSec.length ≤ nfCap) (ht : (encNat tok'.t).length ≤ maxC)
    (hx : (encNat tok'.x).length ≤ maxC) (hc : tok'.c.length ≤ comCap)
    (hs : tok'.s.length ≤ sigCap) :
    (encActChalBindSimState
        { st with
          pendingSpends := st.pendingSpends.set psid none
          tokens := st.tokens ++ [some tok'] }).length ≤
      (encActChalBindSimState st).length +
        32 * (D + nfCap + cidCap + comCap + sigCap + maxC) + 128 := by
  have hset := length_encList_set_none_le encActSimPending st.pendingSpends psid hps hget
  have htok := AnonymousToken.length_encList_append_singleton
    (encSilentOption encActSimToken) st.tokens (some tok')
  have hsome : (encSilentOption encActSimToken (some tok')).length ≤
      2 * cidCap + 2 * D + 2 * nfCap + 2 * maxC + 2 * maxC + 2 * comCap + sigCap + 16 := by
    rw [encSilentOption_some, List.length_cons]
    have hbool : (encBool tok'.isInit).length ≤ 2 := by cases tok'.isInit <;> decide
    enc_len [encActSimToken_apply]
  enc_len [encActChalBindSimState_apply]

/-- Component length bounds for an encoded `.spend` query. -/
theorem length_spend_of_encActChalBindQuery_le
    {sreq : ActSpendRequest (List Bool) (List Bool) (List Bool)} {ctxIss chal : List Bool} {D : ℕ}
    (hD : (encActChalBindQuery (.spend sreq ctxIss chal)).length ≤ D) :
    sreq.cNext.length ≤ D ∧ ctxIss.length ≤ D := by
  change (encActChalBindQuerySum (.inr (.inl (sreq, ctxIss, chal)))).length ≤ D at hD
  constructor <;> enc_len [encActChalBindQuerySum, encActSpendRequest_apply] at hD ⊢

/-- Context length bound for an encoded `.clientIssue` query. -/
theorem length_clientIssue_of_encActChalBindQuery_le
    {c₀ : ℕ} {ctxIss : List Bool} {D : ℕ}
    (hD : (encActChalBindQuery (.clientIssue c₀ ctxIss)).length ≤ D) :
    ctxIss.length ≤ D := by
  change (encActChalBindQuerySum (.inr (.inr (.inr (.inl (c₀, ctxIss)))))).length ≤ D at hD
  enc_len [encActChalBindQuerySum] at hD ⊢

/-- Challenge length bound for an encoded `.clientSpend` query. -/
theorem length_clientSpend_of_encActChalBindQuery_le
    {tid debit : ℕ} {chal : List Bool} {D : ℕ}
    (hD : (encActChalBindQuery (.clientSpend tid chal debit)).length ≤ D) :
    chal.length ≤ D := by
  change (encActChalBindQuerySum
    (.inr (.inr (.inr (.inr (.inl (tid, chal, debit))))))).length ≤ D at hD
  enc_len [encActChalBindQuerySum] at hD ⊢

/-- Signature length bound for an encoded `.clientFinalize` query. -/
theorem length_clientFinalize_of_encActChalBindQuery_le
    {psid : ℕ} {resp : ActSpendResponse (List Bool)} {D : ℕ}
    (hD : (encActChalBindQuery (.clientFinalize psid resp)).length ≤ D) :
    resp.sig.length ≤ D := by
  change (encActChalBindQuerySum
    (.inr (.inr (.inr (.inr (.inr (psid, resp))))))).length ≤ D at hD
  enc_len [encActChalBindQuerySum, encActSpendResponse_apply] at hD ⊢

end Cslib.Crypto.AnonymousToken.MintPresent
