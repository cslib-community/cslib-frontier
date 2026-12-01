/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate


public import CslibFrontier.Crypto.Protocols.AnonymousToken.UnlinkabilityPolyTime.Encoding
-- `import all`: reads private `Encoding` query/branch/length helpers (`computableInPolyTime_*`,
-- `isOraclePPTOn_*`, `run_queryProofWord_proofWordOracle`,
-- `mem_support_queryProofWord_length_le`, `length_enc*`, `WordSimContinuation.toTyped`).
import all CslibFrontier.Crypto.Protocols.AnonymousToken.UnlinkabilityPolyTime.Encoding
-- `import all`: reads private `Unlinkability` simulator hybrids (`runPause`, `resumeAfterCom`,
-- `preLoopSim`, `challengeLoopSim`) for exact law equalities.
import all CslibFrontier.Crypto.Protocols.AnonymousToken.Unlinkability
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Adaptive
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Game.Statistical
import CslibFrontier.Crypto.Negligible
import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime


/-!
# Uniform strict oracle-PPT ZK distinguisher `zkDistinguisherWord`

Certifies `zkDistinguisherWord`, its uniform strict oracle-PPT certificate
`isOraclePPT_zkDistinguisherWord`, and its exact law equivalence `eval_multiProofZKWordGame_eq`
against `multiProofZKRealGame` and `multiProofZKSimGame`.
-/

@[expose] public section

namespace Cslib.Crypto.AnonymousToken.Unlinkability

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

section ZKDistinguisher

/-- Loop state for the challenge-spend loop of `zkDistinguisherWord`. -/
structure WordZKChalState where
  /-- Issuer public signature verification key `pk`. -/
  pk : List Bool
  /-- Context `ctx`. -/
  ctx : List Bool
  /-- Active client note on challenge branch `b`. -/
  noteAct : ClientNote (List Bool) (List Bool) (List Bool) (List Bool)
  /-- Tracked balance on the opposite branch. -/
  balOther : ℕ
  /-- Tracked refund on the opposite branch. -/
  refOther : ℕ
  /-- Adversary state word `st`. -/
  st : List Bool
  /-- Challenge round index `j` (unary). -/
  j : ℕ

/-- Word encoding of `WordZKChalState`. -/
enc_structure encWordZKChalState : WordZKChalState where
  pk : encBits, ctx : encBits, noteAct : encClientNote, balOther : encNat, refOther : encNat,
  st : encBits, j : encUnary

attribute [fun_prop] encWordZKChalState_pk_polyTime encWordZKChalState_ctx_polyTime
  encWordZKChalState_noteAct_polyTime encWordZKChalState_balOther_polyTime
  encWordZKChalState_refOther_polyTime encWordZKChalState_st_polyTime
  encWordZKChalState_j_polyTime encWordZKChalState_mk_polyTime

/-- Captured initial inputs for the standalone challenge-spend loop of `zkDistinguisherWord`. -/
structure WordZKChalArgs where
  /-- Security parameter `n`. -/
  n : ℕ
  /-- Commitment key `ck`. -/
  ck : List Bool
  /-- Initial challenge loop state. -/
  init : WordZKChalState

/-- Word encoding of `WordZKChalArgs`. -/
enc_structure encWordZKChalArgs : WordZKChalArgs where
  n : encUnary, ck : encBits, init : encWordZKChalState

attribute [fun_prop] encWordZKChalArgs_n_polyTime encWordZKChalArgs_ck_polyTime
  encWordZKChalArgs_init_polyTime encWordZKChalArgs_mk_polyTime

/-- Loop state for the pre-challenge spend loop of `zkDistinguisherWord`. -/
structure WordZKPreState where
  /-- Issuer public signature verification key `pk`. -/
  pk : List Bool
  /-- Context `ctx`. -/
  ctx : List Bool
  /-- Client `0` note state. -/
  note0 : ClientNote (List Bool) (List Bool) (List Bool) (List Bool)
  /-- Client `1` note state. -/
  note1 : ClientNote (List Bool) (List Bool) (List Bool) (List Bool)
  /-- Adversary state word `st`. -/
  st : List Bool
  /-- Pre-challenge round index `i` (unary). -/
  i : ℕ

/-- Word encoding of `WordZKPreState`. -/
enc_structure encWordZKPreState : WordZKPreState where
  pk : encBits, ctx : encBits, note0 : encClientNote, note1 : encClientNote,
  st : encBits, i : encUnary

attribute [fun_prop] encWordZKPreState_pk_polyTime encWordZKPreState_ctx_polyTime
  encWordZKPreState_note0_polyTime encWordZKPreState_note1_polyTime
  encWordZKPreState_st_polyTime encWordZKPreState_i_polyTime encWordZKPreState_mk_polyTime

/-- Captured initial inputs for the standalone pre-challenge spend loop of `zkDistinguisherWord`. -/
structure WordZKPreArgs where
  /-- Security parameter `n`. -/
  n : ℕ
  /-- Commitment key `ck`. -/
  ck : List Bool
  /-- Challenge bit `b`. -/
  b : Bool
  /-- Initial pre-challenge loop state. -/
  init : WordZKPreState

/-- Word encoding of `WordZKPreArgs`. -/
enc_structure encWordZKPreArgs : WordZKPreArgs where
  n : encUnary, ck : encBits, b : encBool, init : encWordZKPreState

attribute [fun_prop] encWordZKPreArgs_n_polyTime encWordZKPreArgs_ck_polyTime
  encWordZKPreArgs_b_polyTime encWordZKPreArgs_init_polyTime encWordZKPreArgs_mk_polyTime

/-- Post-opening context for one step of `chalLoopStepBody`. -/
structure WordChalCtx where
  /-- Security parameter `n`. -/
  n : ℕ
  /-- Commitment key `ck`. -/
  ck : List Bool
  /-- Challenge loop state `cs`. -/
  cs : WordZKChalState
  /-- Spend debit amount. -/
  debit : ℕ
  /-- Saved adversary state after `chooseChallenge`. -/
  choiceSt : List Bool
  /-- Fresh spend nullifier `nf'`. -/
  nfPrime : List Bool
  /-- Fresh commitment opening `r'`. -/
  rPrime : List Bool
  /-- Remaining balance `t'`. -/
  tPrime : ℕ
  /-- Output commitment `c'`. -/
  cPrime : List Bool

/-- Word encoding of `WordChalCtx`. -/
enc_structure encWordChalCtx : WordChalCtx where
  n : encUnary, ck : encBits, cs : encWordZKChalState, debit : encNat, choiceSt : encBits,
  nfPrime : encBits, rPrime : encBits, tPrime : encNat, cPrime : encBits

attribute [fun_prop] encWordChalCtx_n_polyTime encWordChalCtx_ck_polyTime
  encWordChalCtx_cs_polyTime encWordChalCtx_debit_polyTime encWordChalCtx_choiceSt_polyTime
  encWordChalCtx_nfPrime_polyTime encWordChalCtx_rPrime_polyTime encWordChalCtx_tPrime_polyTime
  encWordChalCtx_cPrime_polyTime encWordChalCtx_mk_polyTime

/-- Proof-query and finalization stage of one challenge-spend step in `zkDistinguisherWord`. -/
noncomputable def chalStepAfterOpen
    (tag : ℕ → List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (bound : ℕ → ℕ) (proofBound : ℕ → ℕ → ℕ) (adv : WordUnlinkAdversary)
    (ctx : WordChalCtx) : WordOracleComp Unit (Option WordZKChalState) := do
  let stmt : ProofStatement (List Bool) (List Bool) (List Bool) (List Bool) :=
    .spend ⟨ctx.cs.pk, ctx.cs.ctx, ctx.cs.noteAct.nf, ctx.debit, ctx.cPrime⟩
  let wit : ProofWitness (List Bool) (List Bool) (List Bool) :=
    .spend ⟨ctx.cs.noteAct.bal, ctx.cs.noteAct.r, ctx.cs.noteAct.ref, ctx.cs.noteAct.sig,
      ctx.nfPrime, ctx.tPrime, ctx.rPrime⟩
  let pi? ← queryProofWord proofBound ctx.n ctx.ck stmt wit
  match pi? with
  | none => return none
  | some pi =>
    let rawResp ← ProbOracleComp.sample
      (adv.finalizeChallenge ctx.n ctx.cs.j ctx.choiceSt ctx.cs.noteAct.nf ctx.debit
        ctx.cPrime pi)
    let resp := spendRespDecoder.decode rawResp
    if !(resp.refund < bound ctx.n &&
        S.verify ctx.cs.pk (tag ctx.n ctx.cPrime resp.refund) resp.sig) then
      return none
    else
      let noteNext : ClientNote (List Bool) (List Bool) (List Bool) (List Bool) :=
        ⟨ctx.nfPrime, ctx.tPrime, ctx.rPrime, ctx.cPrime, resp.refund, resp.sig⟩
      return some ⟨ctx.cs.pk, ctx.cs.ctx, noteNext,
        ctx.cs.balOther + ctx.cs.refOther - ctx.debit, resp.refund, resp.st, ctx.cs.j + 1⟩

private theorem isOraclePPTOn_zkSpendAfterOpen {Ctx State : Type}
    {encCtx : Ctx ↪ List Bool} {encState : State ↪ List Bool}
    (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      encSecParamKeyBound encBits)
    (S : WordSignatureScheme) {bound : ℕ → ℕ}
    (hbound : ComputableInPolyTime bound encUnary encNat)
    {proofBound : ℕ → ℕ → ℕ}
    (hproofBound : ComputableInPolyTime (fun p : ℕ × ℕ => proofBound p.1 p.2)
      encNatPair encUnary)
    {nFn : Ctx → ℕ} {ckFn pkFn cPrimeFn : Ctx → List Bool}
    {stmtFn : Ctx → ProofStatement (List Bool) (List Bool) (List Bool) (List Bool)}
    {witFn : Ctx → ProofWitness (List Bool) (List Bool) (List Bool)}
    (hn : ComputableInPolyTime nFn encCtx encUnary)
    (hck : ComputableInPolyTime ckFn encCtx encBits)
    (hpk : ComputableInPolyTime pkFn encCtx encBits)
    (hcPrime : ComputableInPolyTime cPrimeFn encCtx encBits)
    (hstmt : ComputableInPolyTime stmtFn encCtx encProofStatement)
    (hwit : ComputableInPolyTime witFn encCtx encProofWitness)
    {finWord : Ctx → List Bool → ProbComp (List Bool)}
    (hfin : IsOraclePPTOn (Operation := Unit) (encPair encCtx encBits) encBits
      (fun p => ProbOracleComp.sample (finWord p.1 p.2)))
    {mkNext : Ctx → SpendResp (List Bool) (List Bool) → State}
    (hmk : ComputableInPolyTime (fun q : (Ctx × List Bool) × List Bool =>
      mkNext q.1.1 (spendRespDecoder.decode q.2)) (encPair (encPair encCtx encBits) encBits)
      encState) :
    IsOraclePPTOn (Operation := Unit) encCtx (encOption encState) fun ctx => do
      let pi? ← queryProofWord proofBound (nFn ctx) (ckFn ctx) (stmtFn ctx) (witFn ctx)
      match pi? with
      | none => return none
      | some pi =>
        let rawResp ← ProbOracleComp.sample (finWord ctx pi)
        let resp := spendRespDecoder.decode rawResp
        if !(resp.refund < bound (nFn ctx) &&
            S.verify (pkFn ctx) (tag (nFn ctx) (cPrimeFn ctx) resp.refund) resp.sig) then
          return none
        else
          return some (mkNext ctx resp) := by
  have hq := isOraclePPTOn_queryProofWord hproofBound hn hck hstmt hwit
  let EIn := encPair encCtx encBits
  let EOut := encPair EIn encBits
  have hq1 : ComputableInPolyTime (fun q : (Ctx × List Bool) × List Bool => q.1.1) EOut encCtx :=
    (ComputableInPolyTime.fst _ _).fst'
  have hcond := computableInPolyTime_spendRespReject htag S hbound (hn.comp hq1) (hpk.comp hq1)
    (hcPrime.comp hq1) (ComputableInPolyTime.snd _ _)
  have hsomeVal : ComputableInPolyTime (fun q : (Ctx × List Bool) × List Bool =>
      some (mkNext q.1.1 (spendRespDecoder.decode q.2))) EOut (encOption encState) :=
    (ComputableInPolyTime.optionSome encState).comp hmk
  have hSome : IsOraclePPTOn EIn (encOption encState) fun p => do
      let rawResp ← ProbOracleComp.sample (finWord p.1 p.2)
      let resp := spendRespDecoder.decode rawResp
      if !(resp.refund < bound (nFn p.1) &&
          S.verify (pkFn p.1) (tag (nFn p.1) (cPrimeFn p.1) resp.refund) resp.sig) then
        return none
      else
        return some (mkNext p.1 resp) :=
    IsOraclePPTOn.bind_with hfin
      (IsOraclePPTOn.cond hcond
        (ComputableInPolyTime.isOraclePPTOn (Operation := Unit) (ComputableInPolyTime.const none))
        (ComputableInPolyTime.isOraclePPTOn hsomeVal))
  have hafter := isOraclePPTOn_optionPairBranch ([] : List Bool)
    (hSome.preprocess
      (((ComputableInPolyTime.fst _ _).fst').prod (ComputableInPolyTime.snd _ _)))
    (ComputableInPolyTime.isOraclePPTOn (Operation := Unit) (ComputableInPolyTime.const none))
    (fun ctx pi? => match pi? with
      | none => pure none
      | some pi => do
        let rawResp ← ProbOracleComp.sample (finWord ctx pi)
        let resp := spendRespDecoder.decode rawResp
        if !(resp.refund < bound (nFn ctx) &&
            S.verify (pkFn ctx) (tag (nFn ctx) (cPrimeFn ctx) resp.refund) resp.sig) then
          return none
        else
          return some (mkNext ctx resp))
    (fun _ => rfl) (fun _ _ => rfl)
  exact (IsOraclePPTOn.bind_pair hq hafter).congr fun _ _ _ _ => rfl

private theorem isOraclePPTOn_chalStepAfterOpen
    (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      encSecParamKeyBound encBits)
    (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (proofBound : ℕ → ℕ → ℕ)
    (hproofBound : ComputableInPolyTime (fun p : ℕ × ℕ => proofBound p.1 p.2)
      encNatPair encUnary)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    IsOraclePPTOn encWordChalCtx (encOption encWordZKChalState)
      (chalStepAfterOpen tag S bound proofBound adv) := by
  have hstmt : ComputableInPolyTime
      (fun ctx : WordChalCtx =>
        (ProofStatement.spend ⟨ctx.cs.pk, ctx.cs.ctx, ctx.cs.noteAct.nf, ctx.debit,
          ctx.cPrime⟩ : ProofStatement (List Bool) (List Bool) (List Bool) (List Bool)))
      encWordChalCtx encProofStatement := by
    fun_prop
  have hwit : ComputableInPolyTime
      (fun ctx : WordChalCtx =>
        (ProofWitness.spend ⟨ctx.cs.noteAct.bal, ctx.cs.noteAct.r, ctx.cs.noteAct.ref,
          ctx.cs.noteAct.sig, ctx.nfPrime, ctx.tPrime, ctx.rPrime⟩ :
          ProofWitness (List Bool) (List Bool) (List Bool)))
      encWordChalCtx encProofWitness := by
    fun_prop
  let EIn := encPair encWordChalCtx encBits
  have hctx : ComputableInPolyTime (fun p : WordChalCtx × List Bool => p.1)
      EIn encWordChalCtx := ComputableInPolyTime.fst _ _
  have hpi : ComputableInPolyTime (fun p : WordChalCtx × List Bool => p.2) EIn encBits :=
    ComputableInPolyTime.snd _ _
  have hcs := encWordChalCtx_cs_polyTime hctx
  have hfin : IsOraclePPTOn (Operation := Unit) EIn encBits (fun p =>
      ProbOracleComp.sample (adv.finalizeChallenge p.1.n p.1.cs.j p.1.choiceSt
        p.1.cs.noteAct.nf p.1.debit p.1.cPrime p.2)) :=
    (hadv.finalizeChallenge.isOraclePPTOn (Operation := Unit)).preprocess
      ((encWordChalCtx_n_polyTime hctx).prod
        ((encWordZKChalState_j_polyTime hcs).prod
          ((encWordChalCtx_choiceSt_polyTime hctx).prod
            ((encClientNote_nf_polyTime (encWordZKChalState_noteAct_polyTime hcs)).prod
              ((encWordChalCtx_debit_polyTime hctx).prod
                ((encWordChalCtx_cPrime_polyTime hctx).prod hpi))))))
  have hq1 : ComputableInPolyTime (fun q : (WordChalCtx × List Bool) × List Bool => q.1.1)
      (encPair EIn encBits) encWordChalCtx := (ComputableInPolyTime.fst _ _).fst'
  have hqcs := encWordChalCtx_cs_polyTime hq1
  have hresp : ComputableInPolyTime
      (fun q : (WordChalCtx × List Bool) × List Bool => spendRespDecoder.decode q.2)
      (encPair EIn encBits) encSpendResp :=
    spendRespDecoder.computableInPolyTime.comp (ComputableInPolyTime.snd _ _)
  let mkNext : WordChalCtx → SpendResp (List Bool) (List Bool) → WordZKChalState :=
    fun ctx resp =>
      let noteNext : ClientNote (List Bool) (List Bool) (List Bool) (List Bool) :=
        ⟨ctx.nfPrime, ctx.tPrime, ctx.rPrime, ctx.cPrime, resp.refund, resp.sig⟩
      WordZKChalState.mk ctx.cs.pk ctx.cs.ctx noteNext
        (ctx.cs.balOther + ctx.cs.refOther - ctx.debit) resp.refund resp.st (ctx.cs.j + 1)
  have hmk : ComputableInPolyTime
      (fun q : (WordChalCtx × List Bool) × List Bool =>
        mkNext q.1.1 (spendRespDecoder.decode q.2))
      (encPair EIn encBits) encWordZKChalState :=
    encWordZKChalState_mk_polyTime
      (encWordZKChalState_pk_polyTime hqcs) (encWordZKChalState_ctx_polyTime hqcs)
      (encClientNote_mk_polyTime (encWordChalCtx_nfPrime_polyTime hq1)
        (encWordChalCtx_tPrime_polyTime hq1) (encWordChalCtx_rPrime_polyTime hq1)
        (encWordChalCtx_cPrime_polyTime hq1) (encSpendResp_refund_polyTime hresp)
        (encSpendResp_sig_polyTime hresp))
      (ComputableInPolyTime.binary_sub'
        (ComputableInPolyTime.binary_add'
          (encWordZKChalState_balOther_polyTime hqcs)
          (encWordZKChalState_refOther_polyTime hqcs))
        (encWordChalCtx_debit_polyTime hq1))
      (encSpendResp_refund_polyTime hresp) (encSpendResp_st_polyTime hresp)
      (ComputableInPolyTime.unary_add' (encWordZKChalState_j_polyTime hqcs)
        (ComputableInPolyTime.const 1))
  exact (isOraclePPTOn_zkSpendAfterOpen
    (nFn := fun ctx : WordChalCtx => ctx.n)
    (ckFn := fun ctx : WordChalCtx => ctx.ck)
    (pkFn := fun ctx : WordChalCtx => ctx.cs.pk)
    (cPrimeFn := fun ctx : WordChalCtx => ctx.cPrime)
    (mkNext := mkNext)
    tag htag S hbound hproofBound
    (encWordChalCtx_n_polyTime .id') (encWordChalCtx_ck_polyTime .id')
    (encWordZKChalState_pk_polyTime (encWordChalCtx_cs_polyTime .id'))
    (encWordChalCtx_cPrime_polyTime .id') hstmt hwit hfin hmk).congr
    fun _ _ _ _ => rfl

/-- Body of one active challenge-spend iteration in `zkDistinguisherWord`. -/
noncomputable def chalLoopStepBody
    (Com : WordOpeningCommitment) (nfGen : ℕ → ProbComp (List Bool))
    (tag : ℕ → List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (bound : ℕ → ℕ) (proofBound : ℕ → ℕ → ℕ) (adv : WordUnlinkAdversary)
    (n : ℕ) (ck : List Bool) (cs : WordZKChalState) :
    WordOracleComp Unit (Option WordZKChalState) := do
  let rawChoice ← ProbOracleComp.sample (adv.chooseChallenge n cs.j cs.st)
  if !(spendAdmissible (bound n) cs.noteAct.bal cs.noteAct.ref
        (challengeChoiceDecoder.decode rawChoice).debit &&
      spendAdmissible (bound n) cs.balOther cs.refOther
        (challengeChoiceDecoder.decode rawChoice).debit) then
    return none
  else
    let nfPrime ← ProbOracleComp.sample (nfGen n)
    let rPrime ← ProbOracleComp.sample (Com.openSample n)
    let choice := challengeChoiceDecoder.decode rawChoice
    let tPrime := cs.noteAct.bal + cs.noteAct.ref - choice.debit
    let cPrime := Com.eval n ck (encCommitMsg ⟨nfPrime, cs.ctx, tPrime⟩) rPrime
    chalStepAfterOpen tag S bound proofBound adv
      ⟨n, ck, cs, choice.debit, choice.st, nfPrime, rPrime, tPrime, cPrime⟩

/-- Option-lifted step for the challenge-spend loop of `zkDistinguisherWord`. -/
noncomputable def chalLoopStepWord
    (Com : WordOpeningCommitment) (nfGen : ℕ → ProbComp (List Bool))
    (tag : ℕ → List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (bound : ℕ → ℕ) (proofBound : ℕ → ℕ → ℕ) (adv : WordUnlinkAdversary)
    (n : ℕ) (ck : List Bool) (state? : Option WordZKChalState) :
    WordOracleComp Unit (Option WordZKChalState) :=
  match state? with
  | none => pure none
  | some cs => chalLoopStepBody Com nfGen tag S bound proofBound adv n ck cs

private theorem isOraclePPTOn_spendLoopShell {State : Type} {encState : State ↪ List Bool}
    (Com : WordOpeningCommitment) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    {choiceComp : (ℕ × List Bool) × State → ProbComp (List Bool)}
    (hchoice : IsOraclePPTOn (Operation := Unit) (encPair encParamInput encState) encBits
      (fun p => ProbOracleComp.sample (choiceComp p)))
    {condFn : ((ℕ × List Bool) × State) × List Bool → Bool}
    (hcond : ComputableInPolyTime condFn (encPair (encPair encParamInput encState) encBits)
      encBool)
    {afterFn : ((((ℕ × List Bool) × State) × List Bool) × List Bool) × List Bool →
      WordOracleComp Unit (Option State)}
    (hafter : IsOraclePPTOn (Operation := Unit)
      (encPair (encPair (encPair (encPair encParamInput encState) encBits) encBits) encBits)
      (encOption encState) afterFn) :
    IsOraclePPTOn (Operation := Unit) (encPair encParamInput encState) (encOption encState)
      (fun p => do
      let rawChoice ← ProbOracleComp.sample (choiceComp p)
      if condFn (p, rawChoice) then
        return none
      else do
        let nfPrime ← ProbOracleComp.sample (nfGen p.1.1)
        let rPrime ← ProbOracleComp.sample (Com.openSample p.1.1)
        afterFn (((p, rawChoice), nfPrime), rPrime)) := by
  let E0 := encPair encParamInput encState
  let E1 := encPair E0 encBits
  let E2 := encPair E1 encBits
  have hn1 : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × State) × List Bool => q.1.1.1) E1 encUnary :=
    (ComputableInPolyTime.fst _ _).fst'.fst'
  have hq2 : ComputableInPolyTime
      (fun r : (((ℕ × List Bool) × State) × List Bool) × List Bool => r.1) E2 E1 :=
    ComputableInPolyTime.fst _ _
  have hopen2 : IsOraclePPTOn E2 encBits
      (fun r => ProbOracleComp.sample (Com.openSample r.1.1.1.1)) :=
    (Com.openSample_ppt.isOraclePPTOn (Operation := Unit)).preprocess (hn1.comp hq2)
  have hnf1 : IsOraclePPTOn E1 encBits (fun q => ProbOracleComp.sample (nfGen q.1.1.1)) :=
    (hnfGen.isOraclePPTOn (Operation := Unit)).preprocess hn1
  have hcont2 := IsOraclePPTOn.bind_pair hopen2 hafter
  have hcont1 := IsOraclePPTOn.bind_pair hnf1 hcont2
  have hcondStep := IsOraclePPTOn.cond hcond
    (ComputableInPolyTime.isOraclePPTOn (Operation := Unit) (ComputableInPolyTime.const none))
    hcont1
  exact (IsOraclePPTOn.bind_pair hchoice hcondStep).congr fun _ _ _ _ => rfl

private theorem isOraclePPTOn_chalLoopStepBody
    (Com : WordOpeningCommitment) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      encSecParamKeyBound encBits)
    (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (proofBound : ℕ → ℕ → ℕ)
    (hproofBound : ComputableInPolyTime (fun p : ℕ × ℕ => proofBound p.1 p.2)
      encNatPair encUnary)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    IsOraclePPTOn (encPair encParamInput encWordZKChalState) (encOption encWordZKChalState)
      (fun p => chalLoopStepBody Com nfGen tag S bound proofBound adv p.1.1 p.1.2 p.2) := by
  let E0 := encPair encParamInput encWordZKChalState
  let hn0 : ComputableInPolyTime (fun p : (ℕ × List Bool) × WordZKChalState => p.1.1)
      E0 encUnary := (ComputableInPolyTime.fst _ _).fst'
  let hck0 : ComputableInPolyTime (fun p : (ℕ × List Bool) × WordZKChalState => p.1.2)
      E0 encBits := (ComputableInPolyTime.fst _ _).snd'
  let hcs0 : ComputableInPolyTime (fun p : (ℕ × List Bool) × WordZKChalState => p.2)
      E0 encWordZKChalState := ComputableInPolyTime.snd _ _
  have hchoice : IsOraclePPTOn E0 encBits (fun p =>
      ProbOracleComp.sample (adv.chooseChallenge p.1.1 p.2.j p.2.st)) :=
    (hadv.chooseChallenge.isOraclePPTOn (Operation := Unit)).preprocess
      (hn0.prod ((encWordZKChalState_j_polyTime hcs0).prod (encWordZKChalState_st_polyTime hcs0)))
  let E1 := encPair E0 encBits
  have hp1 : ComputableInPolyTime (fun q : ((ℕ × List Bool) × WordZKChalState) × List Bool => q.1)
      E1 E0 := ComputableInPolyTime.fst _ _
  have hrc1 : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × WordZKChalState) × List Bool =>
        challengeChoiceDecoder.decode q.2) E1 encChallengeChoice :=
    challengeChoiceDecoder.computableInPolyTime.comp (ComputableInPolyTime.snd _ _)
  have hn1 := hn0.comp hp1
  have hck1 := hck0.comp hp1
  have hcs1 := hcs0.comp hp1
  have hnote1 := encWordZKChalState_noteAct_polyTime hcs1
  have hdeb1 := encChallengeChoice_debit_polyTime hrc1
  have hcond1 : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × WordZKChalState) × List Bool =>
        !(spendAdmissible (bound q.1.1.1) q.1.2.noteAct.bal q.1.2.noteAct.ref
            (challengeChoiceDecoder.decode q.2).debit &&
          spendAdmissible (bound q.1.1.1) q.1.2.balOther q.1.2.refOther
            (challengeChoiceDecoder.decode q.2).debit))
      E1 encBool := by
    have hokAct := computableInPolyTime_spendAdmissible (hbound.comp hn1)
      (encClientNote_bal_polyTime hnote1) (encClientNote_ref_polyTime hnote1) hdeb1
    have hokOther := computableInPolyTime_spendAdmissible (hbound.comp hn1)
      (encWordZKChalState_balOther_polyTime hcs1)
      (encWordZKChalState_refOther_polyTime hcs1) hdeb1
    exact ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.bool_and.comp
      (hokAct.prod hokOther))
  have hafterOpen := isOraclePPTOn_chalStepAfterOpen tag htag S bound hbound proofBound
    hproofBound adv hadv
  let E2 := encPair E1 encBits
  have hq2 : ComputableInPolyTime
      (fun r : (((ℕ × List Bool) × WordZKChalState) × List Bool) × List Bool => r.1) E2 E1 :=
    ComputableInPolyTime.fst _ _
  let E3 := encPair E2 encBits
  have hr3 : ComputableInPolyTime
      (fun s : ((((ℕ × List Bool) × WordZKChalState) × List Bool) × List Bool) × List Bool => s.1)
      E3 E2 := ComputableInPolyTime.fst _ _
  have hctx3 : ComputableInPolyTime
      (fun s : ((((ℕ × List Bool) × WordZKChalState) × List Bool) × List Bool) × List Bool =>
        let q := s.1.1
        let choice := challengeChoiceDecoder.decode q.2
        let tPrime := q.1.2.noteAct.bal + q.1.2.noteAct.ref - choice.debit
        let cPrime := Com.eval q.1.1.1 q.1.1.2 (encCommitMsg ⟨s.1.2, q.1.2.ctx, tPrime⟩) s.2
        WordChalCtx.mk q.1.1.1 q.1.1.2 q.1.2 choice.debit choice.st s.1.2 s.2 tPrime cPrime)
      E3 encWordChalCtx := by
    have hq3 := hq2.comp hr3
    have hn3 := hn1.comp hq3
    have hck3 := hck1.comp hq3
    have hcs3 := hcs1.comp hq3
    have hrc3 := hrc1.comp hq3
    have hnote3 := encWordZKChalState_noteAct_polyTime hcs3
    have hdeb3 := encChallengeChoice_debit_polyTime hrc3
    have hnf3 : ComputableInPolyTime
        (fun s : ((((ℕ × List Bool) × WordZKChalState) × List Bool) × List Bool) × List Bool =>
          s.1.2) E3 encBits := (ComputableInPolyTime.snd _ _).comp hr3
    have hopen3 : ComputableInPolyTime
        (fun s : ((((ℕ × List Bool) × WordZKChalState) × List Bool) × List Bool) × List Bool =>
          s.2) E3 encBits := ComputableInPolyTime.snd _ _
    have htP3 := ComputableInPolyTime.binary_sub'
      (ComputableInPolyTime.binary_add' (encClientNote_bal_polyTime hnote3)
        (encClientNote_ref_polyTime hnote3)) hdeb3
    have hm3 : ComputableInPolyTime
        (fun s : ((((ℕ × List Bool) × WordZKChalState) × List Bool) × List Bool) × List Bool =>
          encCommitMsg ⟨s.1.2, s.1.1.1.2.ctx,
            s.1.1.1.2.noteAct.bal + s.1.1.1.2.noteAct.ref -
              (challengeChoiceDecoder.decode s.1.1.2).debit⟩) E3 encBits :=
      (ComputableInPolyTime.of_eq (f := encCommitMsg) (encIn := encCommitMsg)
        (encOut := encBits) fun _ => rfl).comp (encCommitMsg_mk_polyTime hnf3
          (encWordZKChalState_ctx_polyTime hcs3) htP3)
    have hcP3 := Com.eval_polyTime.comp (hn3.prod (hck3.prod (hm3.prod hopen3)))
    exact encWordChalCtx_mk_polyTime hn3 hck3 hcs3 hdeb3 (encChallengeChoice_st_polyTime hrc3)
      hnf3 hopen3 htP3 hcP3
  have hrun3 : IsOraclePPTOn E3 (encOption encWordZKChalState) (fun s =>
      let q := s.1.1
      let choice := challengeChoiceDecoder.decode q.2
      let tPrime := q.1.2.noteAct.bal + q.1.2.noteAct.ref - choice.debit
      let cPrime := Com.eval q.1.1.1 q.1.1.2 (encCommitMsg ⟨s.1.2, q.1.2.ctx, tPrime⟩) s.2
      chalStepAfterOpen tag S bound proofBound adv
        ⟨q.1.1.1, q.1.1.2, q.1.2, choice.debit, choice.st, s.1.2, s.2, tPrime, cPrime⟩) :=
    hafterOpen.preprocess hctx3
  exact (isOraclePPTOn_spendLoopShell Com nfGen hnfGen hchoice hcond1 hrun3).congr
    fun _ _ _ _ => rfl

private def defaultZKChalState : WordZKChalState :=
  ⟨[], [], ⟨[], 0, [], [], 0, []⟩, 0, 0, [], 0⟩

private theorem isOraclePPTOn_chalLoopStepWord
    (Com : WordOpeningCommitment) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      encSecParamKeyBound encBits)
    (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (proofBound : ℕ → ℕ → ℕ)
    (hproofBound : ComputableInPolyTime (fun p : ℕ × ℕ => proofBound p.1 p.2)
      encNatPair encUnary)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    IsOraclePPTOn (encPair encWordZKChalArgs (encOption encWordZKChalState))
      (encOption encWordZKChalState)
      (fun p => chalLoopStepWord Com nfGen tag S bound proofBound adv p.1.n p.1.ck p.2) := by
  have hbody := isOraclePPTOn_chalLoopStepBody Com nfGen hnfGen tag htag S bound hbound
    proofBound hproofBound adv hadv
  have hSome : IsOraclePPTOn
      (encPair (encPair encWordZKChalArgs (encOption encWordZKChalState)) encWordZKChalState)
      (encOption encWordZKChalState)
      (fun q => chalLoopStepBody Com nfGen tag S bound proofBound adv q.1.1.n q.1.1.ck q.2) :=
    hbody.preprocess
      (((encWordZKChalArgs_n_polyTime (ComputableInPolyTime.fst _ _).fst').prod
        (encWordZKChalArgs_ck_polyTime (ComputableInPolyTime.fst _ _).fst')).prod
        (ComputableInPolyTime.snd _ _))
  exact isOraclePPTOn_optionPairBranch defaultZKChalState hSome
    (ComputableInPolyTime.isOraclePPTOn (Operation := Unit) (ComputableInPolyTime.const none))
    (fun args s? => chalLoopStepWord Com nfGen tag S bound proofBound adv args.n args.ck s?)
    (fun _ => rfl) (fun _ _ => rfl)

/-- Standalone PPT challenge-spend loop of `zkDistinguisherWord`. -/
noncomputable def runChalLoopWord
    (Com : WordOpeningCommitment) (nfGen : ℕ → ProbComp (List Bool))
    (tag : ℕ → List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (bound : ℕ → ℕ) (proofBound : ℕ → ℕ → ℕ) (challengeSpends : ℕ → ℕ)
    (adv : WordUnlinkAdversary) (args : WordZKChalArgs) : WordOracleComp Unit Bool := do
  let res? ← OracleComp.iterate (challengeSpends args.n)
    (chalLoopStepWord Com nfGen tag S bound proofBound adv args.n args.ck) (some args.init)
  match res? with
  | none => return false
  | some cs => ProbOracleComp.sample (adv.guess args.n cs.st)

private def zkComL (ceval deval n ckLen nfL ctxLen bndBitsL openL : ℕ) : ℕ :=
  ceval * (2 * n + 2 * ckLen + 4 * nfL + 4 * ctxLen + 2 * bndBitsL + openL + 10) ^ deval

private def zkTagL (ctag dtag n comLen bndBitsL : ℕ) : ℕ :=
  ctag * (2 * n + 2 * comLen + bndBitsL + 4) ^ dtag

private def zkSigL (csig dsig n pkLen tagVal : ℕ) : ℕ :=
  csig * (2 * n + pkLen + tagVal + 2) ^ dsig

private def zkQMax (pkLen ctxLen nfCap bndBitsL comCap balCap openCap refCap sigCap
    nfL openL : ℕ) : ℕ :=
  4 * pkLen + 4 * ctxLen + 4 * nfCap + 4 * bndBitsL + 2 * comCap + 2 * balCap +
    2 * openCap + 2 * refCap + 2 * sigCap + 2 * nfL + 2 * bndBitsL + openL + 21

private def zkPiMax (cp dp n ckLen qMax : ℕ) : ℕ :=
  1 + cp * (2 * n + ckLen + qMax + 2) ^ dp

private def zkStepMax (cg dg n roundMax nfCap bndBitsL comCap piMax : ℕ) : ℕ :=
  cg * (n + roundMax + 1) ^ dg +
    cg * (n + roundMax + nfCap + bndBitsL + comCap + piMax + 1) ^ dg

private def zkNoteMax (nfCap balCap openCap comCap refCap sigCap : ℕ) : ℕ :=
  2 * nfCap + 2 * balCap + 2 * openCap + 2 * comCap + 2 * refCap + sigCap + 5

private theorem zkComL_poly {γ : Type} {eg : γ ↪ List Bool} (ceval deval : ℕ)
    {n ckLen nfL ctxLen bndBitsL openL : γ → ℕ}
    (hn : ComputableInPolyTime n eg encUnary)
    (hck : ComputableInPolyTime ckLen eg encUnary)
    (hnfL : ComputableInPolyTime nfL eg encUnary)
    (hctx : ComputableInPolyTime ctxLen eg encUnary)
    (hb : ComputableInPolyTime bndBitsL eg encUnary)
    (hopenL : ComputableInPolyTime openL eg encUnary) :
    ComputableInPolyTime
      (fun x => zkComL ceval deval (n x) (ckLen x) (nfL x) (ctxLen x) (bndBitsL x)
        (openL x)) eg encUnary := by
  dsimp only [zkComL]; fun_prop

private theorem zkSigL_poly {γ : Type} {eg : γ ↪ List Bool} (ctag dtag csig dsig : ℕ)
    {n pkLen comCap bndBitsL : γ → ℕ}
    (hn : ComputableInPolyTime n eg encUnary)
    (hpk : ComputableInPolyTime pkLen eg encUnary)
    (hcom : ComputableInPolyTime comCap eg encUnary)
    (hb : ComputableInPolyTime bndBitsL eg encUnary) :
    ComputableInPolyTime
      (fun x => zkSigL csig dsig (n x) (pkLen x)
        (zkTagL ctag dtag (n x) (comCap x) (bndBitsL x))) eg encUnary := by
  dsimp only [zkSigL, zkTagL]; fun_prop

private theorem zkStepMax_and_noteMax_poly {γ : Type} {eg : γ ↪ List Bool}
    (cp dp cg dg : ℕ)
    {n ckLen pkLen ctxLen roundMax nfL openL bndBitsL nfCap openCap comCap sigCap
      balCap refCap : γ → ℕ}
    (hn : ComputableInPolyTime n eg encUnary)
    (hck : ComputableInPolyTime ckLen eg encUnary)
    (hpk : ComputableInPolyTime pkLen eg encUnary)
    (hctx : ComputableInPolyTime ctxLen eg encUnary)
    (hround : ComputableInPolyTime roundMax eg encUnary)
    (hnfL : ComputableInPolyTime nfL eg encUnary)
    (hopenL : ComputableInPolyTime openL eg encUnary)
    (hb : ComputableInPolyTime bndBitsL eg encUnary)
    (hnf : ComputableInPolyTime nfCap eg encUnary)
    (hopen : ComputableInPolyTime openCap eg encUnary)
    (hcom : ComputableInPolyTime comCap eg encUnary)
    (hsig : ComputableInPolyTime sigCap eg encUnary)
    (hbal : ComputableInPolyTime balCap eg encUnary)
    (href : ComputableInPolyTime refCap eg encUnary) :
    ComputableInPolyTime
      (fun x => zkStepMax cg dg (n x) (roundMax x) (nfCap x) (bndBitsL x) (comCap x)
        (zkPiMax cp dp (n x) (ckLen x)
          (zkQMax (pkLen x) (ctxLen x) (nfCap x) (bndBitsL x) (comCap x) (balCap x)
            (openCap x) (refCap x) (sigCap x) (nfL x) (openL x)))) eg encUnary ∧
    ComputableInPolyTime
      (fun x => zkNoteMax (nfCap x) (balCap x) (openCap x) (comCap x) (refCap x) (sigCap x))
      eg encUnary := by
  have hq : ComputableInPolyTime
      (fun x => zkQMax (pkLen x) (ctxLen x) (nfCap x) (bndBitsL x) (comCap x) (balCap x)
        (openCap x) (refCap x) (sigCap x) (nfL x) (openL x)) eg encUnary := by
    dsimp only [zkQMax]
    fun_prop
  have hpi : ComputableInPolyTime
      (fun x => zkPiMax cp dp (n x) (ckLen x)
        (zkQMax (pkLen x) (ctxLen x) (nfCap x) (bndBitsL x) (comCap x) (balCap x)
          (openCap x) (refCap x) (sigCap x) (nfL x) (openL x))) eg encUnary := by
    dsimp only [zkPiMax]
    fun_prop
  refine ⟨?_, ?_⟩
  · dsimp only [zkStepMax]
    fun_prop
  · dsimp only [zkNoteMax]
    fun_prop

private def zkNoteOk (nfCap balCap openCap comCap refCap sigCap : ℕ)
    (note : ClientNote (List Bool) (List Bool) (List Bool) (List Bool)) : Prop :=
  note.nf.length ≤ nfCap ∧ (encNat note.bal).length ≤ balCap ∧
    note.r.length ≤ openCap ∧ note.com.length ≤ comCap ∧
    (encNat note.ref).length ≤ refCap ∧ note.sig.length ≤ sigCap

private theorem length_encClientNote_le_of_zkNoteOk
    {nfCap balCap openCap comCap refCap sigCap : ℕ}
    {note : ClientNote (List Bool) (List Bool) (List Bool) (List Bool)}
    (h : zkNoteOk nfCap balCap openCap comCap refCap sigCap note) :
    (encClientNote note).length ≤ zkNoteMax nfCap balCap openCap comCap refCap sigCap := by
  simp only [encClientNote_apply, length_encPair, encBits_apply]
  obtain ⟨hnf, hbal, hopen, hcom, href, hsig⟩ := h
  dsimp only [zkNoteMax]
  omega

private theorem clientNote_fieldLengths_poly {γ : Type} {eg : γ ↪ List Bool}
    {note : γ → ClientNote (List Bool) (List Bool) (List Bool) (List Bool)}
    (hnote : ComputableInPolyTime note eg encClientNote) :
    ComputableInPolyTime (fun x => (note x).nf.length) eg encUnary ∧
    ComputableInPolyTime (fun x => (encNat (note x).bal).length) eg encUnary ∧
    ComputableInPolyTime (fun x => (note x).r.length) eg encUnary ∧
    ComputableInPolyTime (fun x => (note x).com.length) eg encUnary ∧
    ComputableInPolyTime (fun x => (encNat (note x).ref).length) eg encUnary ∧
    ComputableInPolyTime (fun x => (note x).sig.length) eg encUnary :=
  ⟨ComputableInPolyTime.length_bits.comp (encClientNote_nf_polyTime hnote),
   ComputableInPolyTime.length_bits.comp
     (ComputableInPolyTime.encoding_comp (encClientNote_bal_polyTime hnote)),
   ComputableInPolyTime.length_bits.comp (encClientNote_r_polyTime hnote),
   ComputableInPolyTime.length_bits.comp (encClientNote_com_polyTime hnote),
   ComputableInPolyTime.length_bits.comp
     (ComputableInPolyTime.encoding_comp (encClientNote_ref_polyTime hnote)),
   ComputableInPolyTime.length_bits.comp (encClientNote_sig_polyTime hnote)⟩

private structure ZKLoopConsts where
  cnf : ℕ
  dnf : ℕ
  copen : ℕ
  dopen : ℕ
  cb : ℕ
  db : ℕ
  ceval : ℕ
  deval : ℕ
  ctag : ℕ
  dtag : ℕ
  csig : ℕ
  dsig : ℕ
  cp : ℕ
  dp : ℕ
  cg : ℕ
  dg : ℕ
  cr : ℕ
  dr : ℕ

private def ZKLoopConsts.nfL (k : ZKLoopConsts) (n : ℕ) : ℕ := k.cnf * (n + 1) ^ k.dnf

private def ZKLoopConsts.openL (k : ZKLoopConsts) (n : ℕ) : ℕ := k.copen * (n + 1) ^ k.dopen

private def ZKLoopConsts.bndBitsL (k : ZKLoopConsts) (n : ℕ) : ℕ := k.cb * (n + 1) ^ k.db

private def ZKLoopConsts.comL (k : ZKLoopConsts) (n ckLen ctxLen : ℕ) : ℕ :=
  zkComL k.ceval k.deval n ckLen (k.nfL n) ctxLen (k.bndBitsL n) (k.openL n)

private def ZKLoopConsts.tagL (k : ZKLoopConsts) (n comLen : ℕ) : ℕ :=
  zkTagL k.ctag k.dtag n comLen (k.bndBitsL n)

private def ZKLoopConsts.sigL (k : ZKLoopConsts) (n pkLen comLen : ℕ) : ℕ :=
  zkSigL k.csig k.dsig n pkLen (k.tagL n comLen)

private structure ZKLoopCaps where
  nfCap : ℕ
  openCap : ℕ
  comCap : ℕ
  sigCap : ℕ
  balCap : ℕ
  refCap : ℕ
  roundMax : ℕ
  qMax : ℕ
  piMax : ℕ
  stepMax : ℕ
  stMax : ℕ
  noteMax : ℕ

private def zkLoopCaps (k : ZKLoopConsts)
    (n ckLen pkLen ctxLen initStLen initRound nf0 open0 com0 sig0 bal0 ref0 : ℕ) :
    ZKLoopCaps :=
  let nfCap := max nf0 (k.nfL n)
  let openCap := max open0 (k.openL n)
  let comCap := max com0 (k.comL n ckLen ctxLen)
  let sigCap := max sig0 (k.sigL n pkLen comCap)
  let balCap := max bal0 (k.bndBitsL n)
  let refCap := max ref0 (k.bndBitsL n)
  let roundMax := initRound + k.cr * (n + 1) ^ k.dr
  let qMax := zkQMax pkLen ctxLen nfCap (k.bndBitsL n) comCap balCap openCap refCap sigCap
    (k.nfL n) (k.openL n)
  let piMax := zkPiMax k.cp k.dp n ckLen qMax
  let stepMax := zkStepMax k.cg k.dg n roundMax nfCap (k.bndBitsL n) comCap piMax
  let stMax := initStLen + k.cr * (n + 1) ^ k.dr * stepMax
  let noteMax := zkNoteMax nfCap balCap openCap comCap refCap sigCap
  ⟨nfCap, openCap, comCap, sigCap, balCap, refCap, roundMax, qMax, piMax, stepMax, stMax, noteMax⟩

private theorem zkLoopCaps_poly {γ : Type} {eg : γ ↪ List Bool} (k : ZKLoopConsts)
    {n ckLen pkLen ctxLen initStLen initRound nf0 open0 com0 sig0 bal0 ref0 : γ → ℕ}
    (hn : ComputableInPolyTime n eg encUnary)
    (hck : ComputableInPolyTime ckLen eg encUnary)
    (hpk : ComputableInPolyTime pkLen eg encUnary)
    (hctx : ComputableInPolyTime ctxLen eg encUnary)
    (hst : ComputableInPolyTime initStLen eg encUnary)
    (hround0 : ComputableInPolyTime initRound eg encUnary)
    (hnf0 : ComputableInPolyTime nf0 eg encUnary)
    (hopen0 : ComputableInPolyTime open0 eg encUnary)
    (hcom0 : ComputableInPolyTime com0 eg encUnary)
    (hsig0 : ComputableInPolyTime sig0 eg encUnary)
    (hbal0 : ComputableInPolyTime bal0 eg encUnary)
    (href0 : ComputableInPolyTime ref0 eg encUnary) :
    let caps := fun x => zkLoopCaps k (n x) (ckLen x) (pkLen x) (ctxLen x) (initStLen x)
      (initRound x) (nf0 x) (open0 x) (com0 x) (sig0 x) (bal0 x) (ref0 x)
    ComputableInPolyTime (fun x => (caps x).balCap) eg encUnary ∧
    ComputableInPolyTime (fun x => (caps x).refCap) eg encUnary ∧
    ComputableInPolyTime (fun x => (caps x).roundMax) eg encUnary ∧
    ComputableInPolyTime (fun x => (caps x).stMax) eg encUnary ∧
    ComputableInPolyTime (fun x => (caps x).noteMax) eg encUnary := by
  have hnfL : ComputableInPolyTime (fun x => k.nfL (n x)) eg encUnary := by
    dsimp only [ZKLoopConsts.nfL]; fun_prop
  have hopenL : ComputableInPolyTime (fun x => k.openL (n x)) eg encUnary := by
    dsimp only [ZKLoopConsts.openL]; fun_prop
  have hbndL : ComputableInPolyTime (fun x => k.bndBitsL (n x)) eg encUnary := by
    dsimp only [ZKLoopConsts.bndBitsL]; fun_prop
  have hnfCap : ComputableInPolyTime (fun x => max (nf0 x) (k.nfL (n x))) eg encUnary :=
    hnf0.unary_max' hnfL
  have hopenCap : ComputableInPolyTime (fun x => max (open0 x) (k.openL (n x))) eg encUnary :=
    hopen0.unary_max' hopenL
  have hcomCap : ComputableInPolyTime
      (fun x => max (com0 x) (k.comL (n x) (ckLen x) (ctxLen x))) eg encUnary :=
    hcom0.unary_max' (zkComL_poly k.ceval k.deval hn hck hnfL hctx hbndL hopenL)
  have hsigCap : ComputableInPolyTime
      (fun x => max (sig0 x)
        (k.sigL (n x) (pkLen x) (max (com0 x) (k.comL (n x) (ckLen x) (ctxLen x)))))
      eg encUnary :=
    hsig0.unary_max' (zkSigL_poly k.ctag k.dtag k.csig k.dsig hn hpk hcomCap hbndL)
  have hbalCap : ComputableInPolyTime (fun x => max (bal0 x) (k.bndBitsL (n x))) eg encUnary :=
    hbal0.unary_max' hbndL
  have hrefCap : ComputableInPolyTime (fun x => max (ref0 x) (k.bndBitsL (n x))) eg encUnary :=
    href0.unary_max' hbndL
  have hroundMax : ComputableInPolyTime
      (fun x => initRound x + k.cr * (n x + 1) ^ k.dr) eg encUnary := by
    fun_prop
  obtain ⟨hstepMax, hnoteMax⟩ := zkStepMax_and_noteMax_poly k.cp k.dp k.cg k.dg hn hck hpk hctx
    hroundMax hnfL hopenL hbndL hnfCap hopenCap hcomCap hsigCap hbalCap hrefCap
  have hstMax : ComputableInPolyTime
      (fun x => initStLen x + k.cr * (n x + 1) ^ k.dr *
        zkStepMax k.cg k.dg (n x) (initRound x + k.cr * (n x + 1) ^ k.dr)
          (max (nf0 x) (k.nfL (n x))) (k.bndBitsL (n x))
          (max (com0 x) (k.comL (n x) (ckLen x) (ctxLen x)))
          (zkPiMax k.cp k.dp (n x) (ckLen x)
            (zkQMax (pkLen x) (ctxLen x) (max (nf0 x) (k.nfL (n x))) (k.bndBitsL (n x))
              (max (com0 x) (k.comL (n x) (ckLen x) (ctxLen x)))
              (max (bal0 x) (k.bndBitsL (n x))) (max (open0 x) (k.openL (n x)))
              (max (ref0 x) (k.bndBitsL (n x)))
              (max (sig0 x)
                (k.sigL (n x) (pkLen x) (max (com0 x) (k.comL (n x) (ckLen x) (ctxLen x)))))
              (k.nfL (n x)) (k.openL (n x))))) eg encUnary := by
    fun_prop
  exact ⟨hbalCap, hrefCap, hroundMax, hstMax, hnoteMax⟩

private structure ZKSpendPolyWitness
    (Com : WordOpeningCommitment) (nfGen : ℕ → ProbComp (List Bool))
    (tag : ℕ → List Bool → ℕ → List Bool)
    (sigVerifyBound : ℕ → ℕ → ℕ) (bound : ℕ → ℕ) (proofBound : ℕ → ℕ → ℕ)
    (adv : WordUnlinkAdversary) where
  cnf : ℕ
  dnf : ℕ
  hnfLen : ∀ n x, x ∈ (ProbComp.eval (nfGen n)).support →
    x.length ≤ cnf * ((encUnary n).length + 1) ^ dnf
  copen : ℕ
  dopen : ℕ
  hopenLen : ∀ n x, x ∈ (ProbComp.eval (Com.openSample n)).support →
    x.length ≤ copen * ((encUnary n).length + 1) ^ dopen
  cb : ℕ
  db : ℕ
  hbLen : ∀ n, (encNat (bound n)).length ≤ cb * ((encUnary n).length + 1) ^ db
  ceval : ℕ
  deval : ℕ
  hevalLen : ∀ p : ℕ × List Bool × List Bool × List Bool,
    (Com.eval p.1 p.2.1 p.2.2.1 p.2.2.2).length ≤
      ceval * ((encPair encUnary (encPair encBits (encPair encBits encBits)) p).length + 1) ^ deval
  ctag : ℕ
  dtag : ℕ
  htagLen : ∀ p : ℕ × List Bool × ℕ,
    (tag p.1 p.2.1 p.2.2).length ≤
      ctag * ((encPair encUnary (encPair encBits encNat) p).length + 1) ^ dtag
  csig : ℕ
  dsig : ℕ
  hsigLen : ∀ p : ℕ × ℕ,
    (encUnary (sigVerifyBound p.1 p.2)).length ≤ csig * ((encNatPair p).length + 1) ^ dsig
  cp : ℕ
  dp : ℕ
  hpLen : ∀ p : ℕ × ℕ,
    (encUnary (proofBound p.1 p.2)).length ≤ cp * ((encNatPair p).length + 1) ^ dp
  cg : ℕ
  dg : ℕ
  hpreGrow : ∀ n i st out, out ∈ (ProbComp.eval (adv.choosePre n i st)).support →
    (preSpendChoiceDecoder.decode out).st.length ≤ st.length + cg * (n + i + 1) ^ dg
  hfinPreGrow : ∀ n i st nf d c' pi out,
    out ∈ (ProbComp.eval (adv.finalizePre n i st nf d c' pi)).support →
      (spendRespDecoder.decode out).st.length ≤
        st.length + cg * (n + i + nf.length + (encNat d).length + c'.length + pi.length + 1) ^ dg
  hchgGrow : ∀ n j st out, out ∈ (ProbComp.eval (adv.chooseChallenge n j st)).support →
    (challengeChoiceDecoder.decode out).st.length ≤ st.length + cg * (n + j + 1) ^ dg
  hfinChgGrow : ∀ n j st nf d c' pi out,
    out ∈ (ProbComp.eval (adv.finalizeChallenge n j st nf d c' pi)).support →
      (spendRespDecoder.decode out).st.length ≤
        st.length + cg * (n + j + nf.length + (encNat d).length + c'.length + pi.length + 1) ^ dg

private def ZKSpendPolyWitness.toConsts
    {Com : WordOpeningCommitment} {nfGen : ℕ → ProbComp (List Bool)}
    {tag : ℕ → List Bool → ℕ → List Bool} {sigVerifyBound : ℕ → ℕ → ℕ}
    {bound : ℕ → ℕ} {proofBound : ℕ → ℕ → ℕ} {adv : WordUnlinkAdversary}
    (W : ZKSpendPolyWitness Com nfGen tag sigVerifyBound bound proofBound adv)
    (cr dr : ℕ) : ZKLoopConsts :=
  ⟨W.cnf, W.dnf, W.copen, W.dopen, W.cb, W.db, W.ceval, W.deval, W.ctag, W.dtag,
    W.csig, W.dsig, W.cp, W.dp, W.cg, W.dg, cr, dr⟩

private theorem exists_zkSpendPolyWitness
    (Com : WordOpeningCommitment) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      encSecParamKeyBound encBits)
    (sigVerifyBound : ℕ → ℕ → ℕ)
    (hsigVerifyPoly : ComputableInPolyTime (fun p : ℕ × ℕ => sigVerifyBound p.1 p.2)
      encNatPair encUnary)
    (bound : ℕ → ℕ) (hbound : ComputableInPolyTime bound encUnary encNat)
    (proofBound : ℕ → ℕ → ℕ)
    (hproofBound : ComputableInPolyTime (fun p : ℕ × ℕ => proofBound p.1 p.2)
      encNatPair encUnary)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    Nonempty (ZKSpendPolyWitness Com nfGen tag sigVerifyBound bound proofBound adv) := by
  obtain ⟨cnf, dnf, hnfLen⟩ := hnfGen.length_le
  obtain ⟨copen, dopen, hopenLen⟩ := Com.openSample_ppt.length_le
  obtain ⟨cb, db, hbLen⟩ := hbound.polyBounded_length.exists_le
  obtain ⟨ceval, deval, hevalLen⟩ := Com.eval_polyTime.polyBounded_length.exists_le
  obtain ⟨ctag, dtag, htagLen⟩ := htag.polyBounded_length.exists_le
  obtain ⟨csig, dsig, hsigLen⟩ := hsigVerifyPoly.polyBounded_length.exists_le
  obtain ⟨cp, dp, hpLen⟩ := hproofBound.polyBounded_length.exists_le
  obtain ⟨cg, dg, hpreGrow, hfinPreGrow, hchgGrow, hfinChgGrow⟩ := hadv.exists_state_growth
  exact ⟨⟨cnf, dnf, hnfLen, copen, dopen, hopenLen, cb, db, hbLen, ceval, deval, hevalLen,
    ctag, dtag, htagLen, csig, dsig, hsigLen, cp, dp, hpLen, cg, dg,
    hpreGrow, hfinPreGrow, hchgGrow, hfinChgGrow⟩⟩

private theorem zkSpend_step_noteOk_and_st_bounds
    {Com : WordOpeningCommitment} {nfGen : ℕ → ProbComp (List Bool)}
    {tag : ℕ → List Bool → ℕ → List Bool} {S : WordSignatureScheme}
    {sigVerifyBound : ℕ → ℕ → ℕ} {bound : ℕ → ℕ} {proofBound : ℕ → ℕ → ℕ}
    {adv : WordUnlinkAdversary}
    (W : ZKSpendPolyWitness Com nfGen tag sigVerifyBound bound proofBound adv)
    (hsigVerifyBound : ∀ n pk msg sig, S.verify pk msg sig = true →
      sig.length ≤ sigVerifyBound n (pk.length + msg.length))
    {cr dr n pkInitLen ctxInitLen initStLen initRound nf0 open0 com0 sig0 bal0 ref0
      roundIdx idx bal ref refund tPrime debit : ℕ}
    {ck pk ctx nf r noteSig nfPrime rPrime pi st choiceSt respSt sig : List Bool}
    (hpk : pk.length = pkInitLen) (hctx : ctx.length = ctxInitLen)
    (hnf : nf.length ≤ (zkLoopCaps (W.toConsts cr dr) n ck.length pkInitLen ctxInitLen initStLen
      initRound nf0 open0 com0 sig0 bal0 ref0).nfCap)
    (hbal : (encNat bal).length ≤ (zkLoopCaps (W.toConsts cr dr) n ck.length pkInitLen ctxInitLen
      initStLen initRound nf0 open0 com0 sig0 bal0 ref0).balCap)
    (hopen : r.length ≤ (zkLoopCaps (W.toConsts cr dr) n ck.length pkInitLen ctxInitLen initStLen
      initRound nf0 open0 com0 sig0 bal0 ref0).openCap)
    (href : (encNat ref).length ≤ (zkLoopCaps (W.toConsts cr dr) n ck.length pkInitLen ctxInitLen
      initStLen initRound nf0 open0 com0 sig0 bal0 ref0).refCap)
    (hnoteSig : noteSig.length ≤ (zkLoopCaps (W.toConsts cr dr) n ck.length pkInitLen ctxInitLen
      initStLen initRound nf0 open0 com0 sig0 bal0 ref0).sigCap)
    (hnfP : nfPrime ∈ (ProbComp.eval (nfGen n)).support)
    (hrP : rPrime ∈ (ProbComp.eval (Com.openSample n)).support)
    (htP_lt : tPrime < bound n) (hdeb_lt : debit < bound n) (href_lt : refund < bound n)
    (hver : S.verify pk (tag n
      (Com.eval n ck (encCommitMsg ⟨nfPrime, ctx, tPrime⟩) rPrime) refund) sig = true)
    (hround : roundIdx ≤ (zkLoopCaps (W.toConsts cr dr) n ck.length pkInitLen ctxInitLen initStLen
      initRound nf0 open0 com0 sig0 bal0 ref0).roundMax)
    (hqpi : some pi ∈ (queryProofWord proofBound n ck
      (.spend ⟨pk, ctx, nf, debit,
        Com.eval n ck (encCommitMsg ⟨nfPrime, ctx, tPrime⟩) rPrime⟩)
      (.spend ⟨bal, r, ref, noteSig, nfPrime, tPrime, rPrime⟩)).support)
    (hst : st.length ≤ initStLen + idx *
      (zkLoopCaps (W.toConsts cr dr) n ck.length pkInitLen ctxInitLen initStLen
        initRound nf0 open0 com0 sig0 bal0 ref0).stepMax)
    (hchg : choiceSt.length ≤ st.length + W.cg * (n + roundIdx + 1) ^ W.dg)
    (hfin : respSt.length ≤ choiceSt.length +
      W.cg * (n + roundIdx + nf.length + (encNat debit).length +
        (Com.eval n ck (encCommitMsg ⟨nfPrime, ctx, tPrime⟩) rPrime).length +
        pi.length + 1) ^ W.dg) :
    let k := W.toConsts cr dr
    let caps := zkLoopCaps k n ck.length pkInitLen ctxInitLen initStLen initRound
      nf0 open0 com0 sig0 bal0 ref0
    let cPrime := Com.eval n ck (encCommitMsg ⟨nfPrime, ctx, tPrime⟩) rPrime
    zkNoteOk caps.nfCap caps.balCap caps.openCap caps.comCap caps.refCap caps.sigCap
      ⟨nfPrime, tPrime, rPrime, cPrime, refund, sig⟩ ∧
    respSt.length ≤ initStLen + (idx + 1) * caps.stepMax := by
  let k := W.toConsts cr dr
  let caps := zkLoopCaps k n ck.length pkInitLen ctxInitLen initStLen initRound
    nf0 open0 com0 sig0 bal0 ref0
  let cPrime := Com.eval n ck (encCommitMsg ⟨nfPrime, ctx, tPrime⟩) rPrime
  let tagWord := tag n cPrime refund
  have hnf_c : nf.length ≤ caps.nfCap := hnf
  have hbal_c : (encNat bal).length ≤ caps.balCap := hbal
  have hopen_c : r.length ≤ caps.openCap := hopen
  have href_c : (encNat ref).length ≤ caps.refCap := href
  have hnoteSig_c : noteSig.length ≤ caps.sigCap := hnoteSig
  have hround_c : roundIdx ≤ caps.roundMax := hround
  have hst_c : st.length ≤ initStLen + idx * caps.stepMax := hst
  have hnfP_raw := W.hnfLen n nfPrime hnfP
  have hrP_raw := W.hopenLen n rPrime hrP
  have hbnd_raw := W.hbLen n
  simp only [encUnary_apply, List.length_replicate] at hnfP_raw hrP_raw hbnd_raw
  have htP : (encNat tPrime).length ≤ W.cb * (n + 1) ^ W.db :=
    (length_encNat_mono htP_lt.le).trans hbnd_raw
  have hdeb : (encNat debit).length ≤ W.cb * (n + 1) ^ W.db :=
    (length_encNat_mono hdeb_lt.le).trans hbnd_raw
  have hrefB : (encNat refund).length ≤ W.cb * (n + 1) ^ W.db :=
    (length_encNat_mono href_lt.le).trans hbnd_raw
  have hcP : cPrime.length ≤ k.comL n ck.length ctxInitLen := by
    have hevalBound := W.hevalLen (n, ck, encCommitMsg ⟨nfPrime, ctx, tPrime⟩, rPrime)
    simp only [encBits_apply, encUnary_apply, List.length_replicate, length_encPair] at hevalBound
    have hm := length_encCommitMsg_le nfPrime ctx tPrime
    dsimp only [k, ZKLoopConsts.comL, zkComL, ZKLoopConsts.nfL, ZKLoopConsts.openL,
      ZKLoopConsts.bndBitsL, ZKSpendPolyWitness.toConsts]
    have harg : 2 * n + 1 + (2 * ck.length + 1 +
        (2 * (encCommitMsg ⟨nfPrime, ctx, tPrime⟩).length + 1 + rPrime.length)) + 1 ≤
        2 * n + 2 * ck.length + 4 * (W.cnf * (n + 1) ^ W.dnf) + 4 * ctxInitLen +
          2 * (W.cb * (n + 1) ^ W.db) + (W.copen * (n + 1) ^ W.dopen) + 10 := by
      omega
    exact hevalBound.trans (Nat.mul_le_mul_left W.ceval (Nat.pow_le_pow_left harg W.deval))
  have hcomCap : cPrime.length ≤ caps.comCap := hcP.trans (le_max_right _ _)
  have hcP_c : (Com.eval n ck (encCommitMsg ⟨nfPrime, ctx, tPrime⟩) rPrime).length ≤
      caps.comCap := hcomCap
  have htagL : tagWord.length ≤ k.tagL n caps.comCap := by
    have htagBound := W.htagLen (n, cPrime, refund)
    simp only [encBits_apply, encUnary_apply, List.length_replicate, length_encPair] at htagBound
    dsimp only [k, ZKLoopConsts.tagL, zkTagL, ZKLoopConsts.bndBitsL, ZKSpendPolyWitness.toConsts]
    have harg : 2 * n + 1 + (2 * cPrime.length + 1 + (encNat refund).length) + 1 ≤
        2 * n + 2 * caps.comCap + W.cb * (n + 1) ^ W.db + 4 := by
      omega
    exact htagBound.trans (Nat.mul_le_mul_left W.ctag (Nat.pow_le_pow_left harg W.dtag))
  have hsigL : sig.length ≤ k.sigL n pkInitLen caps.comCap := by
    have hsigBound := (hsigVerifyBound n pk tagWord sig hver).trans
      (by simpa only [encNatPair, encUnary_apply, List.length_replicate] using
        W.hsigLen (n, pk.length + tagWord.length))
    simp only [encUnary_apply, List.length_replicate, length_encPair] at hsigBound
    have harg : 2 * n + 1 + (pk.length + tagWord.length) + 1 ≤
        2 * n + pkInitLen + k.tagL n caps.comCap + 2 := by
      omega
    exact hsigBound.trans (Nat.mul_le_mul_left W.csig (Nat.pow_le_pow_left harg W.dsig))
  have hsigCap : sig.length ≤ caps.sigCap := hsigL.trans (le_max_right _ _)
  have hnfL_le : W.cnf * (n + 1) ^ W.dnf ≤ caps.nfCap := le_max_right _ _
  have hopenL_le : W.copen * (n + 1) ^ W.dopen ≤ caps.openCap := le_max_right _ _
  let q : ProofQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
    ⟨.spend ⟨pk, ctx, nf, debit, cPrime⟩,
      .spend ⟨bal, r, ref, noteSig, nfPrime, tPrime, rPrime⟩⟩
  have hq : (encProofQuery q).length ≤ caps.qMax := by
    have hq0 := length_encProofQuery_le pk ctx nf debit cPrime bal r ref noteSig
      nfPrime tPrime rPrime
    have hq_def : caps.qMax = zkQMax pkInitLen ctxInitLen caps.nfCap
        (W.cb * (n + 1) ^ W.db) caps.comCap caps.balCap caps.openCap caps.refCap caps.sigCap
        (W.cnf * (n + 1) ^ W.dnf) (W.copen * (n + 1) ^ W.dopen) := rfl
    rw [hq_def]
    dsimp only [q, zkQMax]
    omega
  have hpiL : pi.length ≤ caps.piMax := by
    have hpb := W.hpLen (n, ck.length + (encProofQuery q).length)
    simp only [encUnary_apply, List.length_replicate] at hpb
    have hpiBound := (mem_support_queryProofWord_length_le proofBound n ck q.stmt q.wit pi
      hqpi).trans (Nat.add_le_add_left hpb 1)
    simp only [encNatPair, encUnary_apply, List.length_replicate, length_encPair] at hpiBound
    have harg : 2 * n + 1 + (ck.length + (encProofQuery q).length) + 1 ≤
        2 * n + ck.length + caps.qMax + 2 := by
      omega
    exact hpiBound.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left W.cp (Nat.pow_le_pow_left harg W.dp)) 1)
  have hgrow1 : choiceSt.length ≤ st.length + W.cg * (n + caps.roundMax + 1) ^ W.dg :=
    hchg.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left W.cg (Nat.pow_le_pow_left (by omega) W.dg)) _)
  have hgrow2 : respSt.length ≤ choiceSt.length +
      W.cg * (n + caps.roundMax + caps.nfCap + W.cb * (n + 1) ^ W.db + caps.comCap +
        caps.piMax + 1) ^ W.dg :=
    hfin.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left W.cg (Nat.pow_le_pow_left (by omega) W.dg)) _)
  refine ⟨⟨hnfP_raw.trans (le_max_right _ _), htP.trans (le_max_right _ _),
    hrP_raw.trans (le_max_right _ _), hcomCap, hrefB.trans (le_max_right _ _),
    hsigCap⟩, ?_⟩
  have hstep_def : caps.stepMax = zkStepMax W.cg W.dg n caps.roundMax caps.nfCap
      (W.cb * (n + 1) ^ W.db) caps.comCap caps.piMax := rfl
  calc respSt.length
      ≤ st.length + caps.stepMax := by
        rw [hstep_def]
        dsimp only [zkStepMax]
        omega
    _ ≤ (initStLen + idx * caps.stepMax) + caps.stepMax := Nat.add_le_add_right hst_c _
    _ = initStLen + (idx + 1) * caps.stepMax := by ring

private theorem mem_support_zkSpendAfterOpen_some {State : Type}
    (tag : ℕ → List Bool → ℕ → List Bool) (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (proofBound : ℕ → ℕ → ℕ) (n : ℕ) (ck pk cPrime : List Bool)
    (stmt : ProofStatement (List Bool) (List Bool) (List Bool) (List Bool))
    (wit : ProofWitness (List Bool) (List Bool) (List Bool))
    (finComp : List Bool → ProbComp (List Bool))
    (mkNext : SpendResp (List Bool) (List Bool) → State)
    {next : Option State}
    (hstep : next ∈ (do
      let pi? ← queryProofWord proofBound n ck stmt wit
      match pi? with
      | none => return none
      | some pi =>
        let rawResp ← ProbOracleComp.sample (finComp pi)
        let resp := spendRespDecoder.decode rawResp
        if !(resp.refund < bound n && S.verify pk (tag n cPrime resp.refund) resp.sig) then
          return none
        else
          return some (mkNext resp)).support) :
    next = none ∨ ∃ pi rawResp,
      let resp := spendRespDecoder.decode rawResp
      some pi ∈ (queryProofWord proofBound n ck stmt wit).support ∧
      rawResp ∈ (ProbComp.eval (finComp pi)).support ∧
      resp.refund < bound n ∧
      S.verify pk (tag n cPrime resp.refund) resp.sig = true ∧
      next = some (mkNext resp) := by
  simp only [OracleComp.supportWith_bind, Set.mem_iUnion, exists_prop] at hstep
  rcases hstep with ⟨pi?, hpi?, hfin⟩
  cases pi? with
  | none =>
    simp only [OracleComp.supportWith_pure, Set.mem_singleton_iff] at hfin
    exact Or.inl hfin
  | some pi =>
    simp only [OracleComp.supportWith_bind, Set.mem_iUnion, exists_prop] at hfin
    rcases hfin with ⟨rawResp, hrawResp, hout⟩
    let resp := spendRespDecoder.decode rawResp
    by_cases hok : resp.refund < bound n && S.verify pk (tag n cPrime resp.refund) resp.sig
    · dsimp only [resp] at hok hout
      simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        OracleComp.supportWith_pure, Set.mem_singleton_iff] at hout
      have hok' := (Bool.and_eq_true _ _).mp hok
      exact Or.inr ⟨pi, rawResp, hpi?, by simpa using hrawResp,
        of_decide_eq_true hok'.1, hok'.2, hout⟩
    · dsimp only [resp] at hok hout
      simp only [hok, Bool.not_false, ↓reduceIte, OracleComp.supportWith_pure,
        Set.mem_singleton_iff] at hout
      exact Or.inl hout

private theorem isOraclePPTOn_runChalLoopWord
    (Com : WordOpeningCommitment) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      encSecParamKeyBound encBits)
    (S : WordSignatureScheme)
    (sigVerifyBound : ℕ → ℕ → ℕ)
    (hsigVerifyPoly : ComputableInPolyTime (fun p : ℕ × ℕ => sigVerifyBound p.1 p.2)
      encNatPair encUnary)
    (hsigVerifyBound : ∀ n pk msg sig, S.verify pk msg sig = true →
      sig.length ≤ sigVerifyBound n (pk.length + msg.length))
    (bound : ℕ → ℕ) (hbound : ComputableInPolyTime bound encUnary encNat)
    (proofBound : ℕ → ℕ → ℕ)
    (hproofBound : ComputableInPolyTime (fun p : ℕ × ℕ => proofBound p.1 p.2)
      encNatPair encUnary)
    (challengeSpends : ℕ → ℕ)
    (hchallengeSpends : ComputableInPolyTime challengeSpends encUnary encUnary)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    IsOraclePPTOn encWordZKChalArgs encBool
      (runChalLoopWord Com nfGen tag S bound proofBound challengeSpends adv) := by
  obtain ⟨W⟩ := exists_zkSpendPolyWitness Com nfGen hnfGen tag htag sigVerifyBound hsigVerifyPoly
    bound hbound proofBound hproofBound adv hadv
  obtain ⟨cc, dc, hcLen⟩ := hchallengeSpends.polyBounded_length.exists_le
  let k := W.toConsts cc dc
  let caps : WordZKChalArgs → ZKLoopCaps := fun a =>
    zkLoopCaps k a.n a.ck.length a.init.pk.length a.init.ctx.length a.init.st.length a.init.j
      a.init.noteAct.nf.length a.init.noteAct.r.length a.init.noteAct.com.length
      a.init.noteAct.sig.length
      (max (encNat a.init.noteAct.bal).length (encNat a.init.balOther).length)
      (max (encNat a.init.noteAct.ref).length (encNat a.init.refOther).length)
  let stateSize : WordZKChalArgs → ℕ := fun a =>
    2 * a.init.pk.length + 2 * a.init.ctx.length + 2 * (caps a).noteMax + 2 * (caps a).balCap +
      2 * (caps a).refCap + 2 * (caps a).stMax + (caps a).roundMax + 7
  let inv : WordZKChalArgs → ℕ → Option WordZKChalState → Prop := fun a idx s? =>
    match s? with
    | none => True
    | some cs =>
      cs.pk = a.init.pk ∧ cs.ctx = a.init.ctx ∧ cs.j = a.init.j + idx ∧
        zkNoteOk (caps a).nfCap (caps a).balCap (caps a).openCap (caps a).comCap
          (caps a).refCap (caps a).sigCap cs.noteAct ∧
        (encNat cs.balOther).length ≤ (caps a).balCap ∧
        (encNat cs.refOther).length ≤ (caps a).refCap ∧
        cs.st.length ≤ a.init.st.length + idx * (caps a).stepMax
  have hcount : ComputableInPolyTime (fun a : WordZKChalArgs => challengeSpends a.n)
      encWordZKChalArgs encUnary :=
    hchallengeSpends.comp (encWordZKChalArgs_n_polyTime .id')
  have hinit : ComputableInPolyTime (fun a : WordZKChalArgs => some a.init)
      encWordZKChalArgs (encOption encWordZKChalState) :=
    (ComputableInPolyTime.optionSome encWordZKChalState).comp (encWordZKChalArgs_init_polyTime .id')
  have hstep := isOraclePPTOn_chalLoopStepWord Com nfGen hnfGen tag htag S bound hbound
    proofBound hproofBound adv hadv
  have hbase : ∀ a, inv a 0 (some a.init) := by
    intro a
    refine ⟨rfl, rfl, (Nat.add_zero _).symm,
      ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_left _ _), le_max_left _ _,
        le_max_left _ _, (le_max_left _ _).trans (le_max_left _ _), le_max_left _ _⟩,
      (le_max_right _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), by simp⟩
  have hpres : ∀ a idx st? (hi : idx < challengeSpends a.n) (hs : inv a idx st?) next,
      next ∈ (chalLoopStepWord Com nfGen tag S bound proofBound adv a.n a.ck st?).support →
      inv a (idx + 1) next := by
    intro a idx st? hi hs next hnext
    cases st? with
    | none =>
      simp only [chalLoopStepWord, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hnext
      subst hnext
      trivial
    | some cs =>
      obtain ⟨hpk, hctx, hj, hnote, hbalO, hrefO, hst⟩ := hs
      simp only [chalLoopStepWord, chalLoopStepBody, OracleComp.supportWith_bind,
        Set.mem_iUnion, exists_prop] at hnext
      rcases hnext with ⟨rawChoice, hrawChoice, hrest⟩
      let choice := challengeChoiceDecoder.decode rawChoice
      by_cases hadm :
          spendAdmissible (bound a.n) cs.noteAct.bal cs.noteAct.ref choice.debit &&
            spendAdmissible (bound a.n) cs.balOther cs.refOther choice.debit
      · simp only [hadm, choice, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          OracleComp.supportWith_bind, Set.mem_iUnion, exists_prop] at hrest
        rcases hrest with ⟨nfPrime, hnfP, rPrime, hrP, hstep⟩
        dsimp only [chalStepAfterOpen] at hstep
        let tPrime := cs.noteAct.bal + cs.noteAct.ref -
          (challengeChoiceDecoder.decode rawChoice).debit
        let cPrime := Com.eval a.n a.ck (encCommitMsg ⟨nfPrime, cs.ctx, tPrime⟩) rPrime
        rcases mem_support_zkSpendAfterOpen_some (State := WordZKChalState) tag S bound proofBound
            a.n a.ck cs.pk cPrime
            (.spend ⟨cs.pk, cs.ctx, cs.noteAct.nf,
              (challengeChoiceDecoder.decode rawChoice).debit, cPrime⟩)
            (.spend ⟨cs.noteAct.bal, cs.noteAct.r, cs.noteAct.ref, cs.noteAct.sig, nfPrime,
              tPrime, rPrime⟩)
            (fun pi => adv.finalizeChallenge a.n cs.j
              (challengeChoiceDecoder.decode rawChoice).st cs.noteAct.nf
              (challengeChoiceDecoder.decode rawChoice).debit cPrime pi)
            (fun resp => ⟨cs.pk, cs.ctx,
              ⟨nfPrime, tPrime, rPrime, cPrime, resp.refund, resp.sig⟩,
              cs.balOther + cs.refOther - (challengeChoiceDecoder.decode rawChoice).debit,
              resp.refund, resp.st, cs.j + 1⟩)
            hstep with
          rfl | ⟨pi, rawResp, hpi?, hrawR, href_lt, hver, rfl⟩
        · trivial
        · have hadmAct := (Bool.and_eq_true _ _).mp hadm
          have hdeb_lt : (challengeChoiceDecoder.decode rawChoice).debit < bound a.n :=
            (of_decide_eq_true hadmAct.1).1
          have htP_lt : tPrime < bound a.n := (of_decide_eq_true hadmAct.1).2.2
          have hbnd_balO : (encNat (cs.balOther + cs.refOther -
              (challengeChoiceDecoder.decode rawChoice).debit)).length ≤ k.bndBitsL a.n := by
            have h1 := length_encNat_mono (of_decide_eq_true hadmAct.2).2.2.le
            have h2 := W.hbLen a.n
            simpa only [k, ZKLoopConsts.bndBitsL, ZKSpendPolyWitness.toConsts, choice,
              encUnary_apply, List.length_replicate] using h1.trans h2
          have hchal_le : challengeSpends a.n ≤ cc * (a.n + 1) ^ dc := by
            simpa [encUnary_apply] using hcLen a.n
          have hj_le : cs.j ≤ (caps a).roundMax := by
            dsimp only [caps, zkLoopCaps, k, ZKSpendPolyWitness.toConsts]; omega
          obtain ⟨hnoteNext, hst'⟩ := zkSpend_step_noteOk_and_st_bounds W hsigVerifyBound
            (congrArg List.length hpk) (congrArg List.length hctx)
            hnote.1 hnote.2.1 hnote.2.2.1 hnote.2.2.2.2.1 hnote.2.2.2.2.2
            (by simpa using hnfP) (by simpa using hrP) htP_lt hdeb_lt href_lt hver hj_le hpi? hst
            (W.hchgGrow a.n cs.j cs.st rawChoice (by simpa using hrawChoice))
            (W.hfinChgGrow a.n cs.j (challengeChoiceDecoder.decode rawChoice).st cs.noteAct.nf
              (challengeChoiceDecoder.decode rawChoice).debit _ pi rawResp hrawR)
          refine ⟨hpk, hctx, by dsimp only; omega, hnoteNext,
            hbnd_balO.trans (le_max_right _ _), hnoteNext.2.2.2.2.1, hst'⟩
      · simp only [hadm, choice, Bool.not_false, ↓reduceIte, OracleComp.supportWith_pure,
          Set.mem_singleton_iff] at hrest
        subst hrest
        trivial
  have hsize : PolyBounded (fun a : WordZKChalArgs => (encWordZKChalArgs a).length) stateSize := by
    refine ComputableInPolyTime.polyBounded (input := encWordZKChalArgs) (hf := ?_)
    have hn := encWordZKChalArgs_n_polyTime (.id' (encIn := encWordZKChalArgs))
    have hck := ComputableInPolyTime.length_bits.comp (encWordZKChalArgs_ck_polyTime .id')
    have hi := encWordZKChalArgs_init_polyTime (.id' (encIn := encWordZKChalArgs))
    have hpk := ComputableInPolyTime.length_bits.comp (encWordZKChalState_pk_polyTime hi)
    have hctx := ComputableInPolyTime.length_bits.comp (encWordZKChalState_ctx_polyTime hi)
    have hst := ComputableInPolyTime.length_bits.comp (encWordZKChalState_st_polyTime hi)
    have hj := encWordZKChalState_j_polyTime hi
    obtain ⟨hnf0, hbal0, hr0, hcom0, href0, hsig0⟩ :=
      clientNote_fieldLengths_poly (encWordZKChalState_noteAct_polyTime hi)
    have hbalO := ComputableInPolyTime.length_bits.comp
      (ComputableInPolyTime.encoding_comp (encWordZKChalState_balOther_polyTime hi))
    have hrefO := ComputableInPolyTime.length_bits.comp
      (ComputableInPolyTime.encoding_comp (encWordZKChalState_refOther_polyTime hi))
    obtain ⟨hbalCap, hrefCap, hroundMax, hstMax, hnoteMax⟩ := zkLoopCaps_poly k hn hck hpk hctx
      hst hj hnf0 hr0 hcom0 hsig0 (hbal0.unary_max' hbalO) (href0.unary_max' hrefO)
    dsimp only [stateSize, caps]
    fun_prop
  have hboundSt : ∀ a idx st?, idx ≤ challengeSpends a.n → inv a idx st? →
      (encOption encWordZKChalState st?).length ≤ stateSize a := by
    intro a idx st? hidx hs
    cases st? with
    | none =>
      rw [length_encOption_none]
      exact Nat.zero_le _
    | some cs =>
      obtain ⟨hpk, hctx, hj, hnote, hbalO, hrefO, hst⟩ := hs
      have hchal_le : challengeSpends a.n ≤ cc * (a.n + 1) ^ dc := by
        simpa [encUnary_apply] using hcLen a.n
      have hj_le : cs.j ≤ (caps a).roundMax := by
        dsimp only [caps, zkLoopCaps, k, ZKSpendPolyWitness.toConsts]; omega
      have hst_le : cs.st.length ≤ (caps a).stMax := by
        dsimp only [caps, zkLoopCaps]
        exact hst.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (hidx.trans hchal_le)) _)
      have hnote_le := length_encClientNote_le_of_zkNoteOk hnote
      change (encClientNote cs.noteAct).length ≤ (caps a).noteMax at hnote_le
      rw [length_encOption_some, encWordZKChalState_apply, length_encPair, length_encPair,
        length_encPair, length_encPair, length_encPair, length_encPair]
      simp only [encBits_apply, encUnary_apply, List.length_replicate]
      dsimp only [stateSize]
      rw [hpk, hctx]
      omega
  have hloop := (IsOraclePPTOn.iterateWith_spec hcount hinit hstep inv hbase hpres hsize hboundSt).1
  have hguess : IsOraclePPTOn
      (encPair (encPair encWordZKChalArgs (encOption encWordZKChalState)) encWordZKChalState)
      encBool (fun p => ProbOracleComp.sample (adv.guess p.1.1.n p.2.st)) :=
    (hadv.guess.isOraclePPTOn (Operation := Unit)).preprocess
      ((encWordZKChalArgs_n_polyTime (ComputableInPolyTime.fst _ _).fst').prod
        (encWordZKChalState_st_polyTime (ComputableInPolyTime.snd _ _)))
  have hbranch := isOraclePPTOn_optionPairBranch defaultZKChalState hguess
    (ComputableInPolyTime.isOraclePPTOn (Operation := Unit) (ComputableInPolyTime.const false))
    (fun (a : WordZKChalArgs) (res? : Option WordZKChalState) => match res? with
      | none => pure false
      | some cs => ProbOracleComp.sample (adv.guess a.n cs.st))
    (fun _ => rfl) (fun _ _ => rfl)
  exact IsOraclePPTOn.bind_pair hloop hbranch

private theorem run_chalLoopIterate_none
    (Com : WordOpeningCommitment) (nfGen : ℕ → ProbComp (List Bool))
    (tag : ℕ → List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (bound : ℕ → ℕ) (proofBound : ℕ → ℕ → ℕ) (adv : WordUnlinkAdversary)
    (n : ℕ) (ck : List Bool) (rem : ℕ)
    (oracle : Unit × List Bool → ProbComp (List Bool)) :
    ProbComp.eval
      (ProbOracleComp.run
        (do
          let res? ← OracleComp.iterate rem
            (chalLoopStepWord Com nfGen tag S bound proofBound adv n ck) none
          match res? with
          | none => return false
          | some cs => ProbOracleComp.sample (adv.guess n cs.st))
        oracle) = PMF.pure false := by
  have hnone : OracleComp.iterate rem
      (chalLoopStepWord Com nfGen tag S bound proofBound adv n ck) none = pure none :=
    OracleComp.iterate_eq_pure _ _ _ rfl
  rw [hnone]
  simp [ProbOracleComp.run_pure, ProbComp.eval_pure]

private theorem bind_queryProofWord_spend_congr {State : Type}
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (proofBound : ℕ → ℕ → ℕ)
    (hproofBoundP : ∀ n ck stmtWord witWord pi,
      pi ∈ (ProbComp.eval (sys.prove n ck stmtWord witWord)).support →
        pi.length ≤ proofBound n (ck.length + stmtWord.length + witWord.length))
    (hproofBoundS : ∀ n ck stmtWord pi,
      pi ∈ (ProbComp.eval (sys.simulate n ck stmtWord)).support →
        pi.length ≤ proofBound n (ck.length + stmtWord.length))
    (hproofMono : ∀ n L₁ L₂, L₁ ≤ L₂ → proofBound n L₁ ≤ proofBound n L₂)
    (isReal : Bool) (n : ℕ) (ck pk cPrime : List Bool)
    (stmt : ProofStatement (List Bool) (List Bool) (List Bool) (List Bool))
    (wit : ProofWitness (List Bool) (List Bool) (List Bool))
    (finComp : List Bool → ProbComp (List Bool))
    (mkWord : SpendResp (List Bool) (List Bool) → State)
    (stepWord : Option State → WordOracleComp Unit (Option State))
    (tailWord : Option State → WordOracleComp Unit Bool)
    (rem' : ℕ)
    (typedCont : SpendResp (List Bool) (List Bool) →
      ProbOracleComp (ProofSpec (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
        (List Bool) (List Bool)) Bool)
    (hokWord : ∀ rawResp,
      let resp := spendRespDecoder.decode rawResp
      (resp.refund < bound n && S.verify pk (tag n cPrime resp.refund) resp.sig) = true →
      ProbComp.eval (ProbOracleComp.run
        (OracleComp.iterate rem' stepWord (some (mkWord resp)) >>= tailWord)
        (proofWordOracle Com tag S bound sys isReal n ck)) =
      ProbComp.eval ((typedCont resp).run
        (if isReal then
          realProofOracle (Com.openingCommitment n) (tag n) (S.toScheme n) (bound n)
            (sys.prover n) ck
        else
          simProofOracle (Com.openingCommitment n) (tag n) (S.toScheme n) (bound n)
            (sys.prover n) ck)))
    (hrejWord : ProbComp.eval (ProbOracleComp.run
      (OracleComp.iterate rem' stepWord none >>= tailWord)
      (proofWordOracle Com tag S bound sys isReal n ck)) = PMF.pure false) :
    ProbComp.eval (ProbOracleComp.run
      ((do
        let pi? ← queryProofWord proofBound n ck stmt wit
        match pi? with
        | none => return none
        | some pi => do
          let rawResp ← ProbOracleComp.sample (finComp pi)
          let resp := spendRespDecoder.decode rawResp
          if !(resp.refund < bound n &&
              S.verify pk (tag n cPrime resp.refund) resp.sig) then
            return none
          else
            return some (mkWord resp)) >>= fun res? =>
        OracleComp.iterate rem' stepWord res? >>= tailWord)
      (proofWordOracle Com tag S bound sys isReal n ck)) =
    PMF.bind
      (ProbComp.eval ((if isReal then
        realProofOracle (Com.openingCommitment n) (tag n) (S.toScheme n) (bound n)
          (sys.prover n) ck
      else
        simProofOracle (Com.openingCommitment n) (tag n) (S.toScheme n) (bound n)
          (sys.prover n) ck) ⟨stmt, wit⟩))
      (fun pi? => ProbComp.eval
        ((match pi? with
          | none => pure false
          | some pi => do
            let resp ← ProbOracleComp.sample (spendRespDecoder.decode <$> finComp pi)
            if !(resp.refund < bound n &&
                (S.toScheme n).verify pk (tag n cPrime resp.refund) resp.sig) then
              pure false
            else
              typedCont resp).run
          (if isReal then
            realProofOracle (Com.openingCommitment n) (tag n) (S.toScheme n) (bound n)
              (sys.prover n) ck
          else
            simProofOracle (Com.openingCommitment n) (tag n) (S.toScheme n) (bound n)
              (sys.prover n) ck))) := by
  conv_lhs =>
    rw [ProbOracleComp.run_bind, ProbComp.eval_bind]
    arg 1
    rw [ProbOracleComp.run_bind, ProbComp.eval_bind]
  conv_lhs => rw [PMF.bind_bind]
  rw [run_queryProofWord_proofWordOracle Com tag S bound sys proofBound
    hproofBoundP hproofBoundS hproofMono]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun pi? _ => ?_
  cases pi? with
  | none =>
    simp only [ProbOracleComp.run_pure, ProbComp.eval_pure, PMF.pure_bind]
    exact hrejWord
  | some pi =>
    simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind,
      ProbComp.eval_map, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun rawResp _ => ?_
    let resp := spendRespDecoder.decode rawResp
    by_cases hok : resp.refund < bound n && S.verify pk (tag n cPrime resp.refund) resp.sig
    · dsimp only [resp] at hok ⊢
      simp only [hok, WordSignatureScheme.toScheme_verify, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, ProbOracleComp.run_pure, ProbComp.eval_pure, PMF.pure_bind]
      rw [← ProbComp.eval_bind, ← ProbOracleComp.run_bind]
      exact hokWord rawResp hok
    · dsimp only [resp] at hok ⊢
      simp only [hok, WordSignatureScheme.toScheme_verify, Bool.not_false, ↓reduceIte,
        ProbOracleComp.run_pure, ProbComp.eval_pure, PMF.pure_bind]
      rw [← ProbComp.eval_bind, ← ProbOracleComp.run_bind]
      exact hrejWord

private theorem run_chalLoopIterate_eq
    (Com : WordOpeningCommitment) (nfGen : ℕ → ProbComp (List Bool))
    (tag : ℕ → List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (bound : ℕ → ℕ) (sys : WordProverSystem) (proofBound : ℕ → ℕ → ℕ)
    (hproofBoundP : ∀ n ck stmtWord witWord pi,
      pi ∈ (ProbComp.eval (sys.prove n ck stmtWord witWord)).support →
        pi.length ≤ proofBound n (ck.length + stmtWord.length + witWord.length))
    (hproofBoundS : ∀ n ck stmtWord pi,
      pi ∈ (ProbComp.eval (sys.simulate n ck stmtWord)).support →
        pi.length ≤ proofBound n (ck.length + stmtWord.length))
    (hproofMono : ∀ n L₁ L₂, L₁ ≤ L₂ → proofBound n L₁ ≤ proofBound n L₂)
    (preRounds challengeSpends : ℕ → ℕ) (adv : WordUnlinkAdversary)
    (isReal : Bool) (n : ℕ) (ck pk ctx : List Bool) (rem : ℕ)
    (hrem : rem ≤ challengeSpends n)
    (noteAct : ClientNote (List Bool) (List Bool) (List Bool) (List Bool))
    (balOther refOther : ℕ) (st : List Bool) :
    ProbComp.eval
      (ProbOracleComp.run
        (do
          let res? ← OracleComp.iterate rem
            (chalLoopStepWord Com nfGen tag S bound proofBound adv n ck)
            (some ⟨pk, ctx, noteAct, balOther, refOther, st, challengeSpends n - rem⟩)
          match res? with
          | none => return false
          | some cs => ProbOracleComp.sample (adv.guess n cs.st))
        (proofWordOracle Com tag S bound sys isReal n ck)) =
      ProbComp.eval
        ((challengeLoopOracle (Com.openingCommitment n) (nfGen n) (tag n) (S.toScheme n)
          (bound n) (adv.toTyped (preRounds n) (challengeSpends n) n) ck pk ctx true
          rem hrem noteAct balOther refOther st).run
          (if isReal then
            realProofOracle (Com.openingCommitment n) (tag n) (S.toScheme n) (bound n)
              (sys.prover n) ck
          else
            simProofOracle (Com.openingCommitment n) (tag n) (S.toScheme n) (bound n)
              (sys.prover n) ck)) := by
  induction rem generalizing noteAct balOther refOther st with
  | zero =>
    simp [challengeLoopOracle, ProbOracleComp.run_sample, WordUnlinkAdversary.toTyped]
  | succ rem' ih =>
    rw [OracleComp.iterate_succ_bind]
    simp only [bind_assoc, chalLoopStepWord, chalLoopStepBody, ProbOracleComp.run_bind,
      ProbOracleComp.run_sample, ProbComp.eval_bind, challengeLoopOracle, Bool.not_true,
      Bool.false_or]
    rw [show (adv.toTyped (preRounds n) (challengeSpends n) n).chooseChallenge
        ⟨challengeSpends n - (rem' + 1), by omega⟩ st =
        challengeChoiceDecoder.decode <$>
          adv.chooseChallenge n (challengeSpends n - (rem' + 1)) st from rfl,
      ProbComp.eval_map, PMF.bind_map, Function.comp_def]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun rawChoice _ => ?_
    let choice := challengeChoiceDecoder.decode rawChoice
    by_cases hadm :
        spendAdmissible (bound n) noteAct.bal noteAct.ref choice.debit &&
          spendAdmissible (bound n) balOther refOther choice.debit
    · dsimp only [choice] at hadm ⊢
      simp only [hadm, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind, PMF.bind_bind]
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun nfPrime _ => ?_
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun rPrime _ => ?_
      let cPrime := (Com.openingCommitment n).eval ck ⟨nfPrime, ctx,
        noteAct.bal + noteAct.ref - choice.debit⟩ rPrime
      have hcEq : Com.eval n ck (encCommitMsg ⟨nfPrime, ctx,
          noteAct.bal + noteAct.ref - (challengeChoiceDecoder.decode rawChoice).debit⟩)
          rPrime = cPrime := rfl
      conv_rhs =>
        rw [ProbOracleComp.run_query,
          show (adv.toTyped (preRounds n) (challengeSpends n) n).finalizeChallenge
              ⟨challengeSpends n - (rem' + 1), by omega⟩ =
            fun st nf d c' pi =>
              spendRespDecoder.decode <$>
                adv.finalizeChallenge n (challengeSpends n - (rem' + 1)) st nf d c' pi from rfl]
        dsimp only
      conv_lhs =>
        dsimp only [chalStepAfterOpen]
        simp only [← ProbComp.eval_bind, ← ProbOracleComp.run_bind, hcEq]
      refine (bind_queryProofWord_spend_congr Com tag S bound sys proofBound
        hproofBoundP hproofBoundS hproofMono isReal n ck pk cPrime
        (.spend ⟨pk, ctx, noteAct.nf, choice.debit, cPrime⟩)
        (.spend ⟨noteAct.bal, noteAct.r, noteAct.ref, noteAct.sig, nfPrime,
          noteAct.bal + noteAct.ref - choice.debit, rPrime⟩)
        (fun pi => adv.finalizeChallenge n (challengeSpends n - (rem' + 1)) choice.st
          noteAct.nf choice.debit cPrime pi)
        (fun resp => ⟨pk, ctx, ⟨nfPrime, noteAct.bal + noteAct.ref - choice.debit, rPrime,
          cPrime, resp.refund, resp.sig⟩,
          balOther + refOther - choice.debit, resp.refund, resp.st,
          challengeSpends n - (rem' + 1) + 1⟩)
        (chalLoopStepWord Com nfGen tag S bound proofBound adv n ck)
        (fun res? => match res? with
          | none => return false
          | some cs => ProbOracleComp.sample (adv.guess n cs.st))
        rem'
        (fun resp =>
          challengeLoopOracle (Com.openingCommitment n) (nfGen n) (tag n) (S.toScheme n)
            (bound n) (adv.toTyped (preRounds n) (challengeSpends n) n) ck pk ctx true rem'
            (Nat.le_of_succ_le hrem)
            ⟨nfPrime, noteAct.bal + noteAct.ref - choice.debit, rPrime, cPrime,
              resp.refund, resp.sig⟩
            (balOther + refOther - choice.debit) resp.refund resp.st)
        (fun rawResp _ => by
          have hsub : challengeSpends n - (rem' + 1) + 1 = challengeSpends n - rem' := by omega
          let resp := spendRespDecoder.decode rawResp
          rw [hsub]
          exact ih (by omega) ⟨nfPrime, noteAct.bal + noteAct.ref - choice.debit, rPrime, cPrime,
            resp.refund, resp.sig⟩ (balOther + refOther - choice.debit) resp.refund resp.st)
        (run_chalLoopIterate_none Com nfGen tag S bound proofBound adv n ck rem' _)).trans ?_
      congr 1; funext pi?; cases pi? <;> rfl
    · dsimp only [choice] at hadm ⊢
      simp only [hadm, Bool.not_false, ↓reduceIte,
        ProbOracleComp.run_pure, ProbComp.eval_pure, PMF.pure_bind]
      rw [← ProbComp.eval_bind, ← ProbOracleComp.run_bind]
      exact run_chalLoopIterate_none Com nfGen tag S bound proofBound adv n ck rem' _

/-- Post-opening context for one step of `preLoopStepBody`. -/
structure WordPreCtx where
  /-- Security parameter `n`. -/
  n : ℕ
  /-- Commitment key `ck`. -/
  ck : List Bool
  /-- Pre-challenge loop state `ps`. -/
  ps : WordZKPreState
  /-- Chosen client branch. -/
  cClient : Bool
  /-- Spend debit amount. -/
  debit : ℕ
  /-- Saved adversary state after `choosePre`. -/
  choiceSt : List Bool
  /-- Fresh spend nullifier `nf'`. -/
  nfPrime : List Bool
  /-- Fresh commitment opening `r'`. -/
  rPrime : List Bool
  /-- Remaining balance `t'`. -/
  tPrime : ℕ
  /-- Output commitment `c'`. -/
  cPrime : List Bool

/-- Word encoding of `WordPreCtx`. -/
enc_structure encWordPreCtx : WordPreCtx where
  n : encUnary, ck : encBits, ps : encWordZKPreState, cClient : encBool, debit : encNat,
  choiceSt : encBits, nfPrime : encBits, rPrime : encBits, tPrime : encNat, cPrime : encBits

attribute [fun_prop] encWordPreCtx_n_polyTime encWordPreCtx_ck_polyTime
  encWordPreCtx_ps_polyTime encWordPreCtx_cClient_polyTime encWordPreCtx_debit_polyTime
  encWordPreCtx_choiceSt_polyTime encWordPreCtx_nfPrime_polyTime encWordPreCtx_rPrime_polyTime
  encWordPreCtx_tPrime_polyTime encWordPreCtx_cPrime_polyTime encWordPreCtx_mk_polyTime

/-- Post-opening step of the word-level pre-challenge loop in `zkDistinguisherWord`. -/
noncomputable def preStepAfterOpen
    (tag : ℕ → List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (bound : ℕ → ℕ) (proofBound : ℕ → ℕ → ℕ) (adv : WordUnlinkAdversary)
    (ctx : WordPreCtx) : WordOracleComp Unit (Option WordZKPreState) := do
  let noteSel := if ctx.cClient then ctx.ps.note1 else ctx.ps.note0
  let stmt : ProofStatement (List Bool) (List Bool) (List Bool) (List Bool) :=
    .spend ⟨ctx.ps.pk, ctx.ps.ctx, noteSel.nf, ctx.debit, ctx.cPrime⟩
  let wit : ProofWitness (List Bool) (List Bool) (List Bool) :=
    .spend ⟨noteSel.bal, noteSel.r, noteSel.ref, noteSel.sig, ctx.nfPrime, ctx.tPrime, ctx.rPrime⟩
  let pi? ← queryProofWord proofBound ctx.n ctx.ck stmt wit
  match pi? with
  | none => return none
  | some pi =>
    let rawResp ← ProbOracleComp.sample
      (adv.finalizePre ctx.n ctx.ps.i ctx.choiceSt noteSel.nf ctx.debit ctx.cPrime pi)
    let resp := spendRespDecoder.decode rawResp
    if !(resp.refund < bound ctx.n &&
        S.verify ctx.ps.pk (tag ctx.n ctx.cPrime resp.refund) resp.sig) then
      return none
    else
      let noteUpdated : ClientNote (List Bool) (List Bool) (List Bool) (List Bool) :=
        ⟨ctx.nfPrime, ctx.tPrime, ctx.rPrime, ctx.cPrime, resp.refund, resp.sig⟩
      let note0' := if ctx.cClient then ctx.ps.note0 else noteUpdated
      let note1' := if ctx.cClient then noteUpdated else ctx.ps.note1
      return some ⟨ctx.ps.pk, ctx.ps.ctx, note0', note1', resp.st, ctx.ps.i + 1⟩

private theorem isOraclePPTOn_preStepAfterOpen
    (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      encSecParamKeyBound encBits)
    (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (proofBound : ℕ → ℕ → ℕ)
    (hproofBound : ComputableInPolyTime (fun p : ℕ × ℕ => proofBound p.1 p.2)
      encNatPair encUnary)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    IsOraclePPTOn encWordPreCtx (encOption encWordZKPreState)
      (preStepAfterOpen tag S bound proofBound adv) := by
  have hnoteSel : ComputableInPolyTime
      (fun ctx : WordPreCtx => if ctx.cClient then ctx.ps.note1 else ctx.ps.note0)
      encWordPreCtx encClientNote := by
    fun_prop
  have hstmt : ComputableInPolyTime
      (fun ctx : WordPreCtx =>
        let noteSel := if ctx.cClient then ctx.ps.note1 else ctx.ps.note0
        (ProofStatement.spend ⟨ctx.ps.pk, ctx.ps.ctx, noteSel.nf, ctx.debit, ctx.cPrime⟩ :
          ProofStatement (List Bool) (List Bool) (List Bool) (List Bool)))
      encWordPreCtx encProofStatement := by
    fun_prop
  have hwit : ComputableInPolyTime
      (fun ctx : WordPreCtx =>
        let noteSel := if ctx.cClient then ctx.ps.note1 else ctx.ps.note0
        (ProofWitness.spend ⟨noteSel.bal, noteSel.r, noteSel.ref, noteSel.sig,
          ctx.nfPrime, ctx.tPrime, ctx.rPrime⟩ :
          ProofWitness (List Bool) (List Bool) (List Bool)))
      encWordPreCtx encProofWitness := by
    fun_prop
  let EIn := encPair encWordPreCtx encBits
  have hctx : ComputableInPolyTime (fun p : WordPreCtx × List Bool => p.1)
      EIn encWordPreCtx := ComputableInPolyTime.fst _ _
  have hpi : ComputableInPolyTime (fun p : WordPreCtx × List Bool => p.2) EIn encBits :=
    ComputableInPolyTime.snd _ _
  have hps := encWordPreCtx_ps_polyTime hctx
  have hns := hnoteSel.comp hctx
  have hfin : IsOraclePPTOn (Operation := Unit) EIn encBits (fun p =>
      let noteSel := if p.1.cClient then p.1.ps.note1 else p.1.ps.note0
      ProbOracleComp.sample (adv.finalizePre p.1.n p.1.ps.i p.1.choiceSt noteSel.nf
        p.1.debit p.1.cPrime p.2)) :=
    (hadv.finalizePre.isOraclePPTOn (Operation := Unit)).preprocess
      ((encWordPreCtx_n_polyTime hctx).prod
        ((encWordZKPreState_i_polyTime hps).prod
          ((encWordPreCtx_choiceSt_polyTime hctx).prod
            ((encClientNote_nf_polyTime hns).prod
              ((encWordPreCtx_debit_polyTime hctx).prod
                ((encWordPreCtx_cPrime_polyTime hctx).prod hpi))))))
  have hq1 : ComputableInPolyTime (fun q : (WordPreCtx × List Bool) × List Bool => q.1.1)
      (encPair EIn encBits) encWordPreCtx := (ComputableInPolyTime.fst _ _).fst'
  have hqps := encWordPreCtx_ps_polyTime hq1
  have hresp : ComputableInPolyTime
      (fun q : (WordPreCtx × List Bool) × List Bool => spendRespDecoder.decode q.2)
      (encPair EIn encBits) encSpendResp :=
    spendRespDecoder.computableInPolyTime.comp (ComputableInPolyTime.snd _ _)
  have hnoteU : ComputableInPolyTime
      (fun q : (WordPreCtx × List Bool) × List Bool =>
        let resp := spendRespDecoder.decode q.2
        (⟨q.1.1.nfPrime, q.1.1.tPrime, q.1.1.rPrime, q.1.1.cPrime, resp.refund, resp.sig⟩ :
          ClientNote (List Bool) (List Bool) (List Bool) (List Bool)))
      (encPair EIn encBits) encClientNote :=
    encClientNote_mk_polyTime (encWordPreCtx_nfPrime_polyTime hq1)
      (encWordPreCtx_tPrime_polyTime hq1) (encWordPreCtx_rPrime_polyTime hq1)
      (encWordPreCtx_cPrime_polyTime hq1) (encSpendResp_refund_polyTime hresp)
      (encSpendResp_sig_polyTime hresp)
  have hnote0' := ComputableInPolyTime.ite (encWordPreCtx_cClient_polyTime hq1)
    (encWordZKPreState_note0_polyTime hqps) hnoteU
  have hnote1' := ComputableInPolyTime.ite (encWordPreCtx_cClient_polyTime hq1)
    hnoteU (encWordZKPreState_note1_polyTime hqps)
  let mkNext : WordPreCtx → SpendResp (List Bool) (List Bool) → WordZKPreState :=
    fun ctx resp =>
      let noteUpdated : ClientNote (List Bool) (List Bool) (List Bool) (List Bool) :=
        ⟨ctx.nfPrime, ctx.tPrime, ctx.rPrime, ctx.cPrime, resp.refund, resp.sig⟩
      let note0' := if ctx.cClient then ctx.ps.note0 else noteUpdated
      let note1' := if ctx.cClient then noteUpdated else ctx.ps.note1
      WordZKPreState.mk ctx.ps.pk ctx.ps.ctx note0' note1' resp.st (ctx.ps.i + 1)
  have hmk : ComputableInPolyTime
      (fun q : (WordPreCtx × List Bool) × List Bool =>
        mkNext q.1.1 (spendRespDecoder.decode q.2))
      (encPair EIn encBits) encWordZKPreState :=
    encWordZKPreState_mk_polyTime
      (encWordZKPreState_pk_polyTime hqps) (encWordZKPreState_ctx_polyTime hqps)
      hnote0' hnote1' (encSpendResp_st_polyTime hresp)
      (ComputableInPolyTime.unary_add' (encWordZKPreState_i_polyTime hqps)
        (ComputableInPolyTime.const 1))
  exact (isOraclePPTOn_zkSpendAfterOpen
    (nFn := fun ctx : WordPreCtx => ctx.n)
    (ckFn := fun ctx : WordPreCtx => ctx.ck)
    (pkFn := fun ctx : WordPreCtx => ctx.ps.pk)
    (cPrimeFn := fun ctx : WordPreCtx => ctx.cPrime)
    (mkNext := mkNext)
    tag htag S hbound hproofBound
    (encWordPreCtx_n_polyTime .id') (encWordPreCtx_ck_polyTime .id')
    (encWordZKPreState_pk_polyTime (encWordPreCtx_ps_polyTime .id'))
    (encWordPreCtx_cPrime_polyTime .id') hstmt hwit hfin hmk).congr
    fun _ _ _ _ => rfl

/-- Pre-challenge spend loop body for `zkDistinguisherWord`. -/
noncomputable def preLoopStepBody
    (Com : WordOpeningCommitment) (nfGen : ℕ → ProbComp (List Bool))
    (tag : ℕ → List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (bound : ℕ → ℕ) (proofBound : ℕ → ℕ → ℕ) (adv : WordUnlinkAdversary)
    (n : ℕ) (ck : List Bool) (ps : WordZKPreState) :
    WordOracleComp Unit (Option WordZKPreState) := do
  let rawChoice ← ProbOracleComp.sample (adv.choosePre n ps.i ps.st)
  if !spendAdmissible (bound n)
      (if (preSpendChoiceDecoder.decode rawChoice).client then ps.note1 else ps.note0).bal
      (if (preSpendChoiceDecoder.decode rawChoice).client then ps.note1 else ps.note0).ref
      (preSpendChoiceDecoder.decode rawChoice).debit then
    return none
  else
    let nfPrime ← ProbOracleComp.sample (nfGen n)
    let rPrime ← ProbOracleComp.sample (Com.openSample n)
    let choice := preSpendChoiceDecoder.decode rawChoice
    let noteSel := if choice.client then ps.note1 else ps.note0
    let tPrime := noteSel.bal + noteSel.ref - choice.debit
    let cPrime := Com.eval n ck (encCommitMsg ⟨nfPrime, ps.ctx, tPrime⟩) rPrime
    preStepAfterOpen tag S bound proofBound adv
      ⟨n, ck, ps, choice.client, choice.debit, choice.st, nfPrime, rPrime, tPrime, cPrime⟩

/-- Option-lifted pre-challenge loop step for `runPreAndChalLoopWord`. -/
noncomputable def preLoopStepWord
    (Com : WordOpeningCommitment) (nfGen : ℕ → ProbComp (List Bool))
    (tag : ℕ → List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (bound : ℕ → ℕ) (proofBound : ℕ → ℕ → ℕ) (adv : WordUnlinkAdversary)
    (n : ℕ) (ck : List Bool) (state? : Option WordZKPreState) :
    WordOracleComp Unit (Option WordZKPreState) :=
  match state? with
  | none => pure none
  | some ps => preLoopStepBody Com nfGen tag S bound proofBound adv n ck ps

private theorem isOraclePPTOn_preLoopStepBody
    (Com : WordOpeningCommitment) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      encSecParamKeyBound encBits)
    (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (proofBound : ℕ → ℕ → ℕ)
    (hproofBound : ComputableInPolyTime (fun p : ℕ × ℕ => proofBound p.1 p.2)
      encNatPair encUnary)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    IsOraclePPTOn (encPair encParamInput encWordZKPreState) (encOption encWordZKPreState)
      (fun p => preLoopStepBody Com nfGen tag S bound proofBound adv p.1.1 p.1.2 p.2) := by
  let E0 := encPair encParamInput encWordZKPreState
  let hn0 : ComputableInPolyTime (fun p : (ℕ × List Bool) × WordZKPreState => p.1.1)
      E0 encUnary := (ComputableInPolyTime.fst _ _).fst'
  let hck0 : ComputableInPolyTime (fun p : (ℕ × List Bool) × WordZKPreState => p.1.2)
      E0 encBits := (ComputableInPolyTime.fst _ _).snd'
  let hps0 : ComputableInPolyTime (fun p : (ℕ × List Bool) × WordZKPreState => p.2)
      E0 encWordZKPreState := ComputableInPolyTime.snd _ _
  have hchoice : IsOraclePPTOn E0 encBits (fun p =>
      ProbOracleComp.sample (adv.choosePre p.1.1 p.2.i p.2.st)) :=
    (hadv.choosePre.isOraclePPTOn (Operation := Unit)).preprocess
      (hn0.prod ((encWordZKPreState_i_polyTime hps0).prod (encWordZKPreState_st_polyTime hps0)))
  let E1 := encPair E0 encBits
  have hp1 : ComputableInPolyTime (fun q : ((ℕ × List Bool) × WordZKPreState) × List Bool => q.1)
      E1 E0 := ComputableInPolyTime.fst _ _
  have hrc1 : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × WordZKPreState) × List Bool =>
        preSpendChoiceDecoder.decode q.2) E1 encPreSpendChoice :=
    preSpendChoiceDecoder.computableInPolyTime.comp (ComputableInPolyTime.snd _ _)
  have hn1 := hn0.comp hp1
  have hck1 := hck0.comp hp1
  have hps1 := hps0.comp hp1
  have hns1 : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × WordZKPreState) × List Bool =>
        if (preSpendChoiceDecoder.decode q.2).client then q.1.2.note1 else q.1.2.note0)
      E1 encClientNote :=
    ComputableInPolyTime.ite (encPreSpendChoice_client_polyTime hrc1)
      (encWordZKPreState_note1_polyTime hps1) (encWordZKPreState_note0_polyTime hps1)
  have hcond1 : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × WordZKPreState) × List Bool =>
        !spendAdmissible (bound q.1.1.1)
          (if (preSpendChoiceDecoder.decode q.2).client then q.1.2.note1 else q.1.2.note0).bal
          (if (preSpendChoiceDecoder.decode q.2).client then q.1.2.note1 else q.1.2.note0).ref
          (preSpendChoiceDecoder.decode q.2).debit)
      E1 encBool :=
    ComputableInPolyTime.bool_not.comp (computableInPolyTime_spendAdmissible (hbound.comp hn1)
      (encClientNote_bal_polyTime hns1) (encClientNote_ref_polyTime hns1)
      (encPreSpendChoice_debit_polyTime hrc1))
  have hafterOpen := isOraclePPTOn_preStepAfterOpen tag htag S bound hbound proofBound
    hproofBound adv hadv
  let E2 := encPair E1 encBits
  have hq2 : ComputableInPolyTime
      (fun r : (((ℕ × List Bool) × WordZKPreState) × List Bool) × List Bool => r.1) E2 E1 :=
    ComputableInPolyTime.fst _ _
  let E3 := encPair E2 encBits
  have hr3 : ComputableInPolyTime
      (fun s : ((((ℕ × List Bool) × WordZKPreState) × List Bool) × List Bool) × List Bool => s.1)
      E3 E2 := ComputableInPolyTime.fst _ _
  have hctx3 : ComputableInPolyTime
      (fun s : ((((ℕ × List Bool) × WordZKPreState) × List Bool) × List Bool) × List Bool =>
        let q := s.1.1
        let choice := preSpendChoiceDecoder.decode q.2
        let noteSel := if choice.client then q.1.2.note1 else q.1.2.note0
        let tPrime := noteSel.bal + noteSel.ref - choice.debit
        let cPrime := Com.eval q.1.1.1 q.1.1.2 (encCommitMsg ⟨s.1.2, q.1.2.ctx, tPrime⟩) s.2
        WordPreCtx.mk q.1.1.1 q.1.1.2 q.1.2 choice.client choice.debit choice.st
          s.1.2 s.2 tPrime cPrime)
      E3 encWordPreCtx := by
    have hq3 := hq2.comp hr3
    have hn3 := hn1.comp hq3
    have hck3 := hck1.comp hq3
    have hps3 := hps1.comp hq3
    have hrc3 := hrc1.comp hq3
    have hns3 := hns1.comp hq3
    have hdeb3 := encPreSpendChoice_debit_polyTime hrc3
    have hnf3 : ComputableInPolyTime
        (fun s : ((((ℕ × List Bool) × WordZKPreState) × List Bool) × List Bool) × List Bool =>
          s.1.2) E3 encBits := (ComputableInPolyTime.snd _ _).comp hr3
    have hopen3 : ComputableInPolyTime
        (fun s : ((((ℕ × List Bool) × WordZKPreState) × List Bool) × List Bool) × List Bool =>
          s.2) E3 encBits := ComputableInPolyTime.snd _ _
    have htP3 := ComputableInPolyTime.binary_sub'
      (ComputableInPolyTime.binary_add' (encClientNote_bal_polyTime hns3)
        (encClientNote_ref_polyTime hns3)) hdeb3
    have hm3 : ComputableInPolyTime
        (fun s : ((((ℕ × List Bool) × WordZKPreState) × List Bool) × List Bool) × List Bool =>
          let noteSel := if (preSpendChoiceDecoder.decode s.1.1.2).client
            then s.1.1.1.2.note1 else s.1.1.1.2.note0
          encCommitMsg ⟨s.1.2, s.1.1.1.2.ctx,
            noteSel.bal + noteSel.ref - (preSpendChoiceDecoder.decode s.1.1.2).debit⟩) E3 encBits :=
      (ComputableInPolyTime.of_eq (f := encCommitMsg) (encIn := encCommitMsg)
        (encOut := encBits) fun _ => rfl).comp (encCommitMsg_mk_polyTime hnf3
          (encWordZKPreState_ctx_polyTime hps3) htP3)
    have hcP3 := Com.eval_polyTime.comp (hn3.prod (hck3.prod (hm3.prod hopen3)))
    exact encWordPreCtx_mk_polyTime hn3 hck3 hps3 (encPreSpendChoice_client_polyTime hrc3)
      hdeb3 (encPreSpendChoice_st_polyTime hrc3) hnf3 hopen3 htP3 hcP3
  have hrun3 : IsOraclePPTOn E3 (encOption encWordZKPreState) (fun s =>
      let q := s.1.1
      let choice := preSpendChoiceDecoder.decode q.2
      let noteSel := if choice.client then q.1.2.note1 else q.1.2.note0
      let tPrime := noteSel.bal + noteSel.ref - choice.debit
      let cPrime := Com.eval q.1.1.1 q.1.1.2 (encCommitMsg ⟨s.1.2, q.1.2.ctx, tPrime⟩) s.2
      preStepAfterOpen tag S bound proofBound adv
        ⟨q.1.1.1, q.1.1.2, q.1.2, choice.client, choice.debit, choice.st,
          s.1.2, s.2, tPrime, cPrime⟩) :=
    hafterOpen.preprocess hctx3
  exact (isOraclePPTOn_spendLoopShell Com nfGen hnfGen hchoice hcond1 hrun3).congr
    fun _ _ _ _ => rfl

private def defaultZKPreState : WordZKPreState :=
  ⟨[], [], ⟨[], 0, [], [], 0, []⟩, ⟨[], 0, [], [], 0, []⟩, [], 0⟩

private theorem isOraclePPTOn_preLoopStepWord
    (Com : WordOpeningCommitment) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      encSecParamKeyBound encBits)
    (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (proofBound : ℕ → ℕ → ℕ)
    (hproofBound : ComputableInPolyTime (fun p : ℕ × ℕ => proofBound p.1 p.2)
      encNatPair encUnary)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    IsOraclePPTOn (encPair encWordZKPreArgs (encOption encWordZKPreState))
      (encOption encWordZKPreState)
      (fun p => preLoopStepWord Com nfGen tag S bound proofBound adv p.1.n p.1.ck p.2) := by
  have hbody := isOraclePPTOn_preLoopStepBody Com nfGen hnfGen tag htag S bound hbound
    proofBound hproofBound adv hadv
  have hSome : IsOraclePPTOn
      (encPair (encPair encWordZKPreArgs (encOption encWordZKPreState)) encWordZKPreState)
      (encOption encWordZKPreState)
      (fun q => preLoopStepBody Com nfGen tag S bound proofBound adv q.1.1.n q.1.1.ck q.2) :=
    hbody.preprocess
      (((encWordZKPreArgs_n_polyTime (ComputableInPolyTime.fst _ _).fst').prod
        (encWordZKPreArgs_ck_polyTime (ComputableInPolyTime.fst _ _).fst')).prod
        (ComputableInPolyTime.snd _ _))
  exact isOraclePPTOn_optionPairBranch defaultZKPreState hSome
    (ComputableInPolyTime.isOraclePPTOn (Operation := Unit) (ComputableInPolyTime.const none))
    (fun args s? => preLoopStepWord Com nfGen tag S bound proofBound adv args.n args.ck s?)
    (fun _ => rfl) (fun _ _ => rfl)

/-- Standalone PPT pre-challenge and challenge-spend loop of `zkDistinguisherWord`. -/
noncomputable def runPreAndChalLoopWord
    (Com : WordOpeningCommitment) (nfGen : ℕ → ProbComp (List Bool))
    (tag : ℕ → List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (bound : ℕ → ℕ) (proofBound : ℕ → ℕ → ℕ)
    (preRounds challengeSpends : ℕ → ℕ) (adv : WordUnlinkAdversary)
    (args : WordZKPreArgs) : WordOracleComp Unit Bool := do
  let res? ← OracleComp.iterate (preRounds args.n)
    (preLoopStepWord Com nfGen tag S bound proofBound adv args.n args.ck) (some args.init)
  match res? with
  | none => return false
  | some ps =>
    let chalInit : WordZKChalState :=
      if args.b then
        ⟨ps.pk, ps.ctx, ps.note1, ps.note0.bal, ps.note0.ref, ps.st, 0⟩
      else
        ⟨ps.pk, ps.ctx, ps.note0, ps.note1.bal, ps.note1.ref, ps.st, 0⟩
    runChalLoopWord Com nfGen tag S bound proofBound challengeSpends adv
      ⟨args.n, args.ck, chalInit⟩

private theorem isOraclePPTOn_runPreAndChalLoopWord
    (Com : WordOpeningCommitment) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      encSecParamKeyBound encBits)
    (S : WordSignatureScheme)
    (sigVerifyBound : ℕ → ℕ → ℕ)
    (hsigVerifyPoly : ComputableInPolyTime (fun p : ℕ × ℕ => sigVerifyBound p.1 p.2)
      encNatPair encUnary)
    (hsigVerifyBound : ∀ n pk msg sig, S.verify pk msg sig = true →
      sig.length ≤ sigVerifyBound n (pk.length + msg.length))
    (bound : ℕ → ℕ) (hbound : ComputableInPolyTime bound encUnary encNat)
    (proofBound : ℕ → ℕ → ℕ)
    (hproofBound : ComputableInPolyTime (fun p : ℕ × ℕ => proofBound p.1 p.2)
      encNatPair encUnary)
    (preRounds challengeSpends : ℕ → ℕ)
    (hpreRounds : ComputableInPolyTime preRounds encUnary encUnary)
    (hchallengeSpends : ComputableInPolyTime challengeSpends encUnary encUnary)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    IsOraclePPTOn encWordZKPreArgs encBool
      (runPreAndChalLoopWord Com nfGen tag S bound proofBound preRounds challengeSpends adv) := by
  obtain ⟨W⟩ := exists_zkSpendPolyWitness Com nfGen hnfGen tag htag sigVerifyBound hsigVerifyPoly
    bound hbound proofBound hproofBound adv hadv
  obtain ⟨cr, dr, hrLen⟩ := hpreRounds.polyBounded_length.exists_le
  let k := W.toConsts cr dr
  let caps : WordZKPreArgs → ZKLoopCaps := fun a =>
    zkLoopCaps k a.n a.ck.length a.init.pk.length a.init.ctx.length a.init.st.length a.init.i
      (max a.init.note0.nf.length a.init.note1.nf.length)
      (max a.init.note0.r.length a.init.note1.r.length)
      (max a.init.note0.com.length a.init.note1.com.length)
      (max a.init.note0.sig.length a.init.note1.sig.length)
      (max (encNat a.init.note0.bal).length (encNat a.init.note1.bal).length)
      (max (encNat a.init.note0.ref).length (encNat a.init.note1.ref).length)
  let stateSize : WordZKPreArgs → ℕ := fun a =>
    2 * a.init.pk.length + 2 * a.init.ctx.length + 4 * (caps a).noteMax + 2 * (caps a).stMax +
      (caps a).roundMax + 6
  let inv : WordZKPreArgs → ℕ → Option WordZKPreState → Prop := fun a idx s? =>
    match s? with
    | none => True
    | some ps =>
      ps.pk = a.init.pk ∧ ps.ctx = a.init.ctx ∧ ps.i = a.init.i + idx ∧
        zkNoteOk (caps a).nfCap (caps a).balCap (caps a).openCap (caps a).comCap
          (caps a).refCap (caps a).sigCap ps.note0 ∧
        zkNoteOk (caps a).nfCap (caps a).balCap (caps a).openCap (caps a).comCap
          (caps a).refCap (caps a).sigCap ps.note1 ∧
        ps.st.length ≤ a.init.st.length + idx * (caps a).stepMax
  have hcount : ComputableInPolyTime (fun a : WordZKPreArgs => preRounds a.n)
      encWordZKPreArgs encUnary :=
    hpreRounds.comp (encWordZKPreArgs_n_polyTime .id')
  have hinit : ComputableInPolyTime (fun a : WordZKPreArgs => some a.init)
      encWordZKPreArgs (encOption encWordZKPreState) :=
    (ComputableInPolyTime.optionSome encWordZKPreState).comp (encWordZKPreArgs_init_polyTime .id')
  have hstep := isOraclePPTOn_preLoopStepWord Com nfGen hnfGen tag htag S bound hbound
    proofBound hproofBound adv hadv
  have hbase : ∀ a, inv a 0 (some a.init) := by
    intro a
    refine ⟨rfl, rfl, (Nat.add_zero _).symm,
      ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_left _ _).trans (le_max_left _ _),
        (le_max_left _ _).trans (le_max_left _ _), (le_max_left _ _).trans (le_max_left _ _),
        (le_max_left _ _).trans (le_max_left _ _), (le_max_left _ _).trans (le_max_left _ _)⟩,
      ⟨(le_max_right _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
        (le_max_right _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
        (le_max_right _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _)⟩,
      by simp⟩
  have hpres : ∀ a idx st? (hi : idx < preRounds a.n) (hs : inv a idx st?) next,
      next ∈ (preLoopStepWord Com nfGen tag S bound proofBound adv a.n a.ck st?).support →
      inv a (idx + 1) next := by
    intro a idx st? hi hs next hnext
    cases st? with
    | none =>
      simp only [preLoopStepWord, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hnext
      subst hnext
      trivial
    | some ps =>
      obtain ⟨hpk, hctx, hiEq, hnote0, hnote1, hst⟩ := hs
      simp only [preLoopStepWord, preLoopStepBody, OracleComp.supportWith_bind,
        Set.mem_iUnion, exists_prop] at hnext
      rcases hnext with ⟨rawChoice, hrawChoice, hrest⟩
      let choice := preSpendChoiceDecoder.decode rawChoice
      let noteSel := if choice.client then ps.note1 else ps.note0
      have hnoteSel : zkNoteOk (caps a).nfCap (caps a).balCap (caps a).openCap (caps a).comCap
          (caps a).refCap (caps a).sigCap noteSel := by
        dsimp only [noteSel]
        cases choice.client <;> simp [hnote0, hnote1]
      by_cases hadm : spendAdmissible (bound a.n) noteSel.bal noteSel.ref choice.debit
      · dsimp only [choice, noteSel] at hadm hrest
        simp only [hadm, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          OracleComp.supportWith_bind, Set.mem_iUnion, exists_prop] at hrest
        rcases hrest with ⟨nfPrime, hnfP, rPrime, hrP, hstep⟩
        dsimp only [preStepAfterOpen] at hstep
        let tPrime := (if (preSpendChoiceDecoder.decode rawChoice).client then ps.note1 else
          ps.note0).bal +
          (if (preSpendChoiceDecoder.decode rawChoice).client then ps.note1 else ps.note0).ref -
          (preSpendChoiceDecoder.decode rawChoice).debit
        let cPrime := Com.eval a.n a.ck (encCommitMsg ⟨nfPrime, ps.ctx, tPrime⟩) rPrime
        rcases mem_support_zkSpendAfterOpen_some (State := WordZKPreState) tag S bound proofBound
            a.n a.ck ps.pk cPrime
            (.spend ⟨ps.pk, ps.ctx,
              (if (preSpendChoiceDecoder.decode rawChoice).client then ps.note1 else ps.note0).nf,
              (preSpendChoiceDecoder.decode rawChoice).debit, cPrime⟩)
            (.spend ⟨
              (if (preSpendChoiceDecoder.decode rawChoice).client then ps.note1 else
                ps.note0).bal,
              (if (preSpendChoiceDecoder.decode rawChoice).client then ps.note1 else ps.note0).r,
              (if (preSpendChoiceDecoder.decode rawChoice).client then ps.note1 else
                ps.note0).ref,
              (if (preSpendChoiceDecoder.decode rawChoice).client then ps.note1 else
                ps.note0).sig,
              nfPrime, tPrime, rPrime⟩)
            (fun pi => adv.finalizePre a.n ps.i (preSpendChoiceDecoder.decode rawChoice).st
              (if (preSpendChoiceDecoder.decode rawChoice).client then ps.note1 else ps.note0).nf
              (preSpendChoiceDecoder.decode rawChoice).debit cPrime pi)
            (fun resp =>
              let noteUpdated : ClientNote (List Bool) (List Bool) (List Bool) (List Bool) :=
                ⟨nfPrime, tPrime, rPrime, cPrime, resp.refund, resp.sig⟩
              ⟨ps.pk, ps.ctx,
                if (preSpendChoiceDecoder.decode rawChoice).client then ps.note0 else noteUpdated,
                if (preSpendChoiceDecoder.decode rawChoice).client then noteUpdated else ps.note1,
                resp.st, ps.i + 1⟩)
            hstep with
          rfl | ⟨pi, rawResp, hpi?, hrawR, href_lt, hver, rfl⟩
        · trivial
        · have hdeb_lt : choice.debit < bound a.n := (of_decide_eq_true hadm).1
          have htP_lt : tPrime < bound a.n := (of_decide_eq_true hadm).2.2
          have hpre_le : preRounds a.n ≤ cr * (a.n + 1) ^ dr := by
            simpa [encUnary_apply] using hrLen a.n
          have hi_le : ps.i ≤ (caps a).roundMax := by
            dsimp only [caps, zkLoopCaps, k, ZKSpendPolyWitness.toConsts]; omega
          obtain ⟨hnoteU, hst'⟩ := zkSpend_step_noteOk_and_st_bounds W hsigVerifyBound
            (congrArg List.length hpk) (congrArg List.length hctx)
            hnoteSel.1 hnoteSel.2.1 hnoteSel.2.2.1 hnoteSel.2.2.2.2.1 hnoteSel.2.2.2.2.2
            (by simpa using hnfP) (by simpa using hrP) htP_lt hdeb_lt href_lt hver hi_le hpi? hst
            (W.hpreGrow a.n ps.i ps.st rawChoice (by simpa using hrawChoice))
            (W.hfinPreGrow a.n ps.i choice.st noteSel.nf choice.debit _ pi rawResp hrawR)
          refine ⟨hpk, hctx, by dsimp only; omega, ?_, ?_, hst'⟩
          · cases hcl : choice.client with
            | false =>
              simpa only [noteSel, choice, hcl, Bool.false_eq_true, ↓reduceIte] using hnoteU
            | true => exact hnote0
          · cases hcl : choice.client with
            | false => exact hnote1
            | true => simpa only [noteSel, choice, hcl, ↓reduceIte] using hnoteU
      · dsimp only [choice, noteSel] at hadm hrest
        simp only [hadm, Bool.not_false, ↓reduceIte, OracleComp.supportWith_pure,
          Set.mem_singleton_iff] at hrest
        subst hrest
        trivial
  have hsize : PolyBounded (fun a : WordZKPreArgs => (encWordZKPreArgs a).length) stateSize := by
    refine ComputableInPolyTime.polyBounded (input := encWordZKPreArgs) (hf := ?_)
    have hn := encWordZKPreArgs_n_polyTime (.id' (encIn := encWordZKPreArgs))
    have hck := ComputableInPolyTime.length_bits.comp (encWordZKPreArgs_ck_polyTime .id')
    have hi := encWordZKPreArgs_init_polyTime (.id' (encIn := encWordZKPreArgs))
    have hpk := ComputableInPolyTime.length_bits.comp (encWordZKPreState_pk_polyTime hi)
    have hctx := ComputableInPolyTime.length_bits.comp (encWordZKPreState_ctx_polyTime hi)
    have hst := ComputableInPolyTime.length_bits.comp (encWordZKPreState_st_polyTime hi)
    have hii := encWordZKPreState_i_polyTime hi
    obtain ⟨hnf0, hbal0, hr0, hcom0, href0, hsig0⟩ :=
      clientNote_fieldLengths_poly (encWordZKPreState_note0_polyTime hi)
    obtain ⟨hnf1, hbal1, hr1, hcom1, href1, hsig1⟩ :=
      clientNote_fieldLengths_poly (encWordZKPreState_note1_polyTime hi)
    obtain ⟨_, _, hroundMax, hstMax, hnoteMax⟩ := zkLoopCaps_poly k hn hck hpk hctx
      hst hii (hnf0.unary_max' hnf1) (hr0.unary_max' hr1) (hcom0.unary_max' hcom1)
      (hsig0.unary_max' hsig1) (hbal0.unary_max' hbal1) (href0.unary_max' href1)
    dsimp only [stateSize, caps]
    fun_prop
  have hboundSt : ∀ a idx st?, idx ≤ preRounds a.n → inv a idx st? →
      (encOption encWordZKPreState st?).length ≤ stateSize a := by
    intro a idx st? hidx hs
    cases st? with
    | none =>
      rw [length_encOption_none]
      exact Nat.zero_le _
    | some ps =>
      obtain ⟨hpk, hctx, hiEq, hnote0, hnote1, hst⟩ := hs
      have hpre_le : preRounds a.n ≤ cr * (a.n + 1) ^ dr := by
        simpa [encUnary_apply] using hrLen a.n
      have hi_le : ps.i ≤ (caps a).roundMax := by
        dsimp only [caps, zkLoopCaps, k, ZKSpendPolyWitness.toConsts]; omega
      have hst_le : ps.st.length ≤ (caps a).stMax := by
        dsimp only [caps, zkLoopCaps]
        exact hst.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (hidx.trans hpre_le)) _)
      have hnote0_le := length_encClientNote_le_of_zkNoteOk hnote0
      have hnote1_le := length_encClientNote_le_of_zkNoteOk hnote1
      change (encClientNote ps.note0).length ≤ (caps a).noteMax at hnote0_le
      change (encClientNote ps.note1).length ≤ (caps a).noteMax at hnote1_le
      rw [length_encOption_some, encWordZKPreState_apply, length_encPair, length_encPair,
        length_encPair, length_encPair, length_encPair]
      simp only [encBits_apply, encUnary_apply, List.length_replicate]
      dsimp only [stateSize]
      rw [hpk, hctx]
      omega
  have hloop := (IsOraclePPTOn.iterateWith_spec hcount hinit hstep inv hbase hpres hsize hboundSt).1
  have hchal := isOraclePPTOn_runChalLoopWord Com nfGen hnfGen tag htag S sigVerifyBound
    hsigVerifyPoly hsigVerifyBound bound hbound proofBound hproofBound challengeSpends
    hchallengeSpends adv hadv
  have hSome : IsOraclePPTOn
      (encPair (encPair encWordZKPreArgs (encOption encWordZKPreState)) encWordZKPreState)
      encBool (fun p =>
        let chalInit : WordZKChalState :=
          if p.1.1.b then
            ⟨p.2.pk, p.2.ctx, p.2.note1, p.2.note0.bal, p.2.note0.ref, p.2.st, 0⟩
          else
            ⟨p.2.pk, p.2.ctx, p.2.note0, p.2.note1.bal, p.2.note1.ref, p.2.st, 0⟩
        runChalLoopWord Com nfGen tag S bound proofBound challengeSpends adv
          ⟨p.1.1.n, p.1.1.ck, chalInit⟩) := by
    refine hchal.preprocess ?_
    have ha : ComputableInPolyTime
        (fun p : (WordZKPreArgs × Option WordZKPreState) × WordZKPreState => p.1.1)
        (encPair (encPair encWordZKPreArgs (encOption encWordZKPreState)) encWordZKPreState)
        encWordZKPreArgs :=
      (ComputableInPolyTime.fst _ _).fst'
    have hps : ComputableInPolyTime
        (fun p : (WordZKPreArgs × Option WordZKPreState) × WordZKPreState => p.2)
        (encPair (encPair encWordZKPreArgs (encOption encWordZKPreState)) encWordZKPreState)
        encWordZKPreState :=
      ComputableInPolyTime.snd _ _
    have hci : ComputableInPolyTime
        (fun p : (WordZKPreArgs × Option WordZKPreState) × WordZKPreState =>
          if p.1.1.b then
            WordZKChalState.mk p.2.pk p.2.ctx p.2.note1 p.2.note0.bal p.2.note0.ref p.2.st 0
          else
            WordZKChalState.mk p.2.pk p.2.ctx p.2.note0 p.2.note1.bal p.2.note1.ref p.2.st 0)
        (encPair (encPair encWordZKPreArgs (encOption encWordZKPreState)) encWordZKPreState)
        encWordZKChalState := by
      fun_prop
    exact encWordZKChalArgs_mk_polyTime (encWordZKPreArgs_n_polyTime ha)
      (encWordZKPreArgs_ck_polyTime ha) hci
  have hbranch := isOraclePPTOn_optionPairBranch defaultZKPreState hSome
    (ComputableInPolyTime.isOraclePPTOn (Operation := Unit) (ComputableInPolyTime.const false))
    (fun (a : WordZKPreArgs) (res? : Option WordZKPreState) => match res? with
      | none => pure false
      | some ps =>
        let chalInit : WordZKChalState :=
          if a.b then
            ⟨ps.pk, ps.ctx, ps.note1, ps.note0.bal, ps.note0.ref, ps.st, 0⟩
          else
            ⟨ps.pk, ps.ctx, ps.note0, ps.note1.bal, ps.note1.ref, ps.st, 0⟩
        runChalLoopWord Com nfGen tag S bound proofBound challengeSpends adv
          ⟨a.n, a.ck, chalInit⟩)
    (fun _ => rfl) (fun _ _ => rfl)
  exact IsOraclePPTOn.bind_pair hloop hbranch

private theorem run_preLoopIterate_none
    (Com : WordOpeningCommitment) (nfGen : ℕ → ProbComp (List Bool))
    (tag : ℕ → List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (bound : ℕ → ℕ) (proofBound : ℕ → ℕ → ℕ) (challengeSpends : ℕ → ℕ)
    (adv : WordUnlinkAdversary) (n : ℕ) (ck : List Bool) (b : Bool) (rem : ℕ)
    (oracle : Unit × List Bool → ProbComp (List Bool)) :
    ProbComp.eval
      (ProbOracleComp.run
        (do
          let res? ← OracleComp.iterate rem
            (preLoopStepWord Com nfGen tag S bound proofBound adv n ck) none
          match res? with
          | none => return false
          | some ps =>
            let chalInit : WordZKChalState :=
              if b then
                ⟨ps.pk, ps.ctx, ps.note1, ps.note0.bal, ps.note0.ref, ps.st, 0⟩
              else
                ⟨ps.pk, ps.ctx, ps.note0, ps.note1.bal, ps.note1.ref, ps.st, 0⟩
            runChalLoopWord Com nfGen tag S bound proofBound challengeSpends adv
              ⟨n, ck, chalInit⟩)
        oracle) = PMF.pure false := by
  have hnone : OracleComp.iterate rem
      (preLoopStepWord Com nfGen tag S bound proofBound adv n ck) none = pure none :=
    OracleComp.iterate_eq_pure _ _ _ rfl
  rw [hnone]
  simp [ProbOracleComp.run_pure, ProbComp.eval_pure]

private theorem run_preLoopIterate_eq
    (Com : WordOpeningCommitment) (nfGen : ℕ → ProbComp (List Bool))
    (tag : ℕ → List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (bound : ℕ → ℕ) (sys : WordProverSystem) (proofBound : ℕ → ℕ → ℕ)
    (hproofBoundP : ∀ n ck stmtWord witWord pi,
      pi ∈ (ProbComp.eval (sys.prove n ck stmtWord witWord)).support →
        pi.length ≤ proofBound n (ck.length + stmtWord.length + witWord.length))
    (hproofBoundS : ∀ n ck stmtWord pi,
      pi ∈ (ProbComp.eval (sys.simulate n ck stmtWord)).support →
        pi.length ≤ proofBound n (ck.length + stmtWord.length))
    (hproofMono : ∀ n L₁ L₂, L₁ ≤ L₂ → proofBound n L₁ ≤ proofBound n L₂)
    (preRounds challengeSpends : ℕ → ℕ) (adv : WordUnlinkAdversary)
    (isReal : Bool) (n : ℕ) (ck pk ctx : List Bool) (b : Bool) (rem : ℕ)
    (hrem : rem ≤ preRounds n)
    (note0 note1 : ClientNote (List Bool) (List Bool) (List Bool) (List Bool))
    (st : List Bool) :
    ProbComp.eval
      (ProbOracleComp.run
        (do
          let res? ← OracleComp.iterate rem
            (preLoopStepWord Com nfGen tag S bound proofBound adv n ck)
            (some ⟨pk, ctx, note0, note1, st, preRounds n - rem⟩)
          match res? with
          | none => return false
          | some ps =>
            let chalInit : WordZKChalState :=
              if b then
                ⟨ps.pk, ps.ctx, ps.note1, ps.note0.bal, ps.note0.ref, ps.st, 0⟩
              else
                ⟨ps.pk, ps.ctx, ps.note0, ps.note1.bal, ps.note1.ref, ps.st, 0⟩
            runChalLoopWord Com nfGen tag S bound proofBound challengeSpends adv
              ⟨n, ck, chalInit⟩)
        (proofWordOracle Com tag S bound sys isReal n ck)) =
      ProbComp.eval
        ((preLoopOracle (Com.openingCommitment n) (nfGen n) (tag n) (S.toScheme n)
          (bound n) (adv.toTyped (preRounds n) (challengeSpends n) n) ck pk ctx true b
          rem hrem note0 note1 st).run
          (if isReal then
            realProofOracle (Com.openingCommitment n) (tag n) (S.toScheme n) (bound n)
              (sys.prover n) ck
          else
            simProofOracle (Com.openingCommitment n) (tag n) (S.toScheme n) (bound n)
              (sys.prover n) ck)) := by
  induction rem generalizing note0 note1 st with
  | zero =>
    simp only [OracleComp.iterate_zero, pure_bind, preLoopOracle]
    cases b <;>
      simpa only [Bool.false_eq_true, ↓reduceIte, Nat.sub_self, runChalLoopWord] using
        run_chalLoopIterate_eq Com nfGen tag S bound sys proofBound hproofBoundP hproofBoundS
          hproofMono preRounds challengeSpends adv isReal n ck pk ctx (challengeSpends n)
          (le_refl _) _ _ _ st
  | succ rem' ih =>
    rw [OracleComp.iterate_succ_bind]
    simp only [bind_assoc, preLoopStepWord, preLoopStepBody, ProbOracleComp.run_bind,
      ProbOracleComp.run_sample, ProbComp.eval_bind, preLoopOracle]
    rw [show (adv.toTyped (preRounds n) (challengeSpends n) n).choosePre
        ⟨preRounds n - (rem' + 1), by omega⟩ st =
        preSpendChoiceDecoder.decode <$>
          adv.choosePre n (preRounds n - (rem' + 1)) st from rfl,
      ProbComp.eval_map, PMF.bind_map, Function.comp_def]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun rawChoice _ => ?_
    let choice := preSpendChoiceDecoder.decode rawChoice
    let noteSel := if choice.client then note1 else note0
    by_cases hadm : spendAdmissible (bound n) noteSel.bal noteSel.ref choice.debit
    · dsimp only [choice, noteSel] at hadm ⊢
      simp only [hadm, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind, PMF.bind_bind]
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun nfPrime _ => ?_
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun rPrime _ => ?_
      let cPrime := (Com.openingCommitment n).eval ck
        ⟨nfPrime, ctx, noteSel.bal + noteSel.ref - choice.debit⟩ rPrime
      have hcEq : Com.eval n ck (encCommitMsg
          ⟨nfPrime, ctx,
            (if (preSpendChoiceDecoder.decode rawChoice).client then note1 else note0).bal +
              (if (preSpendChoiceDecoder.decode rawChoice).client then note1 else note0).ref -
              (preSpendChoiceDecoder.decode rawChoice).debit⟩)
          rPrime = cPrime := rfl
      conv_rhs =>
        rw [ProbOracleComp.run_query,
          show (adv.toTyped (preRounds n) (challengeSpends n) n).finalizePre
              ⟨preRounds n - (rem' + 1), by omega⟩ =
            fun st nf d c' pi =>
              spendRespDecoder.decode <$>
                adv.finalizePre n (preRounds n - (rem' + 1)) st nf d c' pi from rfl]
        dsimp only
      conv_lhs =>
        dsimp only [preStepAfterOpen]
        simp only [← ProbComp.eval_bind, ← ProbOracleComp.run_bind, hcEq]
      refine (bind_queryProofWord_spend_congr Com tag S bound sys proofBound
        hproofBoundP hproofBoundS hproofMono isReal n ck pk cPrime
        (.spend ⟨pk, ctx, noteSel.nf, choice.debit, cPrime⟩)
        (.spend ⟨noteSel.bal, noteSel.r, noteSel.ref, noteSel.sig, nfPrime,
          noteSel.bal + noteSel.ref - choice.debit, rPrime⟩)
        (fun pi => adv.finalizePre n (preRounds n - (rem' + 1)) choice.st noteSel.nf
          choice.debit cPrime pi)
        (fun resp =>
          let noteUpdated : ClientNote (List Bool) (List Bool) (List Bool) (List Bool) :=
            ⟨nfPrime, noteSel.bal + noteSel.ref - choice.debit, rPrime, cPrime,
              resp.refund, resp.sig⟩
          ⟨pk, ctx, if choice.client then note0 else noteUpdated,
            if choice.client then noteUpdated else note1, resp.st,
            preRounds n - (rem' + 1) + 1⟩)
        (preLoopStepWord Com nfGen tag S bound proofBound adv n ck)
        (fun res? => match res? with
          | none => return false
          | some ps =>
            let chalInit : WordZKChalState :=
              if b then ⟨ps.pk, ps.ctx, ps.note1, ps.note0.bal, ps.note0.ref, ps.st, 0⟩
              else ⟨ps.pk, ps.ctx, ps.note0, ps.note1.bal, ps.note1.ref, ps.st, 0⟩
            runChalLoopWord Com nfGen tag S bound proofBound challengeSpends adv ⟨n, ck, chalInit⟩)
        rem'
        (fun resp =>
          let noteUpdated : ClientNote (List Bool) (List Bool) (List Bool) (List Bool) :=
            ⟨nfPrime, noteSel.bal + noteSel.ref - choice.debit, rPrime, cPrime,
              resp.refund, resp.sig⟩
          preLoopOracle (Com.openingCommitment n) (nfGen n) (tag n) (S.toScheme n)
            (bound n) (adv.toTyped (preRounds n) (challengeSpends n) n) ck pk ctx true b rem'
            (Nat.le_of_succ_le hrem)
            (if choice.client then note0 else noteUpdated)
            (if choice.client then noteUpdated else note1) resp.st)
        (fun rawResp _ => by
          have hsub : preRounds n - (rem' + 1) + 1 = preRounds n - rem' := by omega
          let resp := spendRespDecoder.decode rawResp
          let noteUpdated : ClientNote (List Bool) (List Bool) (List Bool) (List Bool) :=
            ⟨nfPrime, noteSel.bal + noteSel.ref - choice.debit, rPrime, cPrime,
              resp.refund, resp.sig⟩
          rw [hsub]
          exact ih (by omega) (if choice.client then note0 else noteUpdated)
            (if choice.client then noteUpdated else note1) resp.st)
        (run_preLoopIterate_none Com nfGen tag S bound proofBound challengeSpends adv
          n ck b rem' _)).trans ?_
      congr 1; funext pi?; cases pi? <;> rfl
    · dsimp only [choice, noteSel] at hadm ⊢
      simp only [hadm, Bool.not_false, ↓reduceIte,
        ProbOracleComp.run_pure, ProbComp.eval_pure, PMF.pure_bind]
      rw [← ProbComp.eval_bind, ← ProbOracleComp.run_bind]
      exact run_preLoopIterate_none Com nfGen tag S bound proofBound challengeSpends adv
        n ck b rem' _

/-- Context carried after both initial issuance proofs in `zkDistinguisherWord`. -/
structure WordZKPi1Ctx where
  /-- Security parameter `n`. -/
  n : ℕ
  /-- Commitment key `ck`. -/
  ck : List Bool
  /-- Challenge bit `b`. -/
  b : Bool
  /-- Issuer public key `pk`. -/
  pk : List Bool
  /-- Issuance context `ctx`. -/
  ctx : List Bool
  /-- Initial credit `t0`. -/
  t0 : ℕ
  /-- Initial credit `t1`. -/
  t1 : ℕ
  /-- Adversary state `st`. -/
  st : List Bool
  /-- Client 0 nullifier `nf0`. -/
  nf0 : List Bool
  /-- Client 0 opening `r0`. -/
  r0 : List Bool
  /-- Client 0 commitment `c0`. -/
  c0 : List Bool
  /-- Client 0 issuance proof `pi0`. -/
  pi0 : List Bool
  /-- Client 1 nullifier `nf1`. -/
  nf1 : List Bool
  /-- Client 1 opening `r1`. -/
  r1 : List Bool
  /-- Client 1 commitment `c1`. -/
  c1 : List Bool
  /-- Client 1 issuance proof `pi1`. -/
  pi1 : List Bool

/-- Word encoding of `WordZKPi1Ctx`. -/
enc_structure encWordZKPi1Ctx : WordZKPi1Ctx where
  n : encUnary, ck : encBits, b : encBool, pk : encBits, ctx : encBits, t0 : encNat, t1 : encNat,
  st : encBits, nf0 : encBits, r0 : encBits, c0 : encBits, pi0 : encBits, nf1 : encBits,
  r1 : encBits, c1 : encBits, pi1 : encBits

attribute [fun_prop] encWordZKPi1Ctx_n_polyTime encWordZKPi1Ctx_ck_polyTime
  encWordZKPi1Ctx_b_polyTime encWordZKPi1Ctx_pk_polyTime encWordZKPi1Ctx_ctx_polyTime
  encWordZKPi1Ctx_t0_polyTime encWordZKPi1Ctx_t1_polyTime encWordZKPi1Ctx_st_polyTime
  encWordZKPi1Ctx_nf0_polyTime encWordZKPi1Ctx_r0_polyTime encWordZKPi1Ctx_c0_polyTime
  encWordZKPi1Ctx_pi0_polyTime encWordZKPi1Ctx_nf1_polyTime encWordZKPi1Ctx_r1_polyTime
  encWordZKPi1Ctx_c1_polyTime encWordZKPi1Ctx_pi1_polyTime encWordZKPi1Ctx_mk_polyTime

/-- Issuance and loop continuation of `zkDistinguisherWord` after receiving `pi1`. -/
noncomputable def zkAfterPi1Word
    (Com : WordOpeningCommitment) (nfGen : ℕ → ProbComp (List Bool))
    (tag : ℕ → List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (bound : ℕ → ℕ) (proofBound : ℕ → ℕ → ℕ)
    (preRounds challengeSpends : ℕ → ℕ) (adv : WordUnlinkAdversary)
    (u : WordZKPi1Ctx) : WordOracleComp Unit Bool := do
  let rawIss ← ProbOracleComp.sample (adv.issue u.n u.st u.c0 u.pi0 u.c1 u.pi1)
  let issResp := issueRespDecoder.decode rawIss
  if !(S.verify u.pk (tag u.n u.c0 0) issResp.s0 &&
      S.verify u.pk (tag u.n u.c1 0) issResp.s1) then
    return false
  else
    let note0 : ClientNote (List Bool) (List Bool) (List Bool) (List Bool) :=
      ⟨u.nf0, u.t0, u.r0, u.c0, 0, issResp.s0⟩
    let note1 : ClientNote (List Bool) (List Bool) (List Bool) (List Bool) :=
      ⟨u.nf1, u.t1, u.r1, u.c1, 0, issResp.s1⟩
    runPreAndChalLoopWord Com nfGen tag S bound proofBound preRounds challengeSpends adv
      ⟨u.n, u.ck, u.b, ⟨u.pk, u.ctx, note0, note1, issResp.st, 0⟩⟩

private theorem isOraclePPTOn_zkAfterPi1Word
    (Com : WordOpeningCommitment) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      encSecParamKeyBound encBits)
    (S : WordSignatureScheme)
    (sigVerifyBound : ℕ → ℕ → ℕ)
    (hsigVerifyPoly : ComputableInPolyTime (fun p : ℕ × ℕ => sigVerifyBound p.1 p.2)
      encNatPair encUnary)
    (hsigVerifyBound : ∀ n pk msg sig, S.verify pk msg sig = true →
      sig.length ≤ sigVerifyBound n (pk.length + msg.length))
    (bound : ℕ → ℕ) (hbound : ComputableInPolyTime bound encUnary encNat)
    (proofBound : ℕ → ℕ → ℕ)
    (hproofBound : ComputableInPolyTime (fun p : ℕ × ℕ => proofBound p.1 p.2)
      encNatPair encUnary)
    (preRounds challengeSpends : ℕ → ℕ)
    (hpreRounds : ComputableInPolyTime preRounds encUnary encUnary)
    (hchallengeSpends : ComputableInPolyTime challengeSpends encUnary encUnary)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    IsOraclePPTOn encWordZKPi1Ctx encBool
      (zkAfterPi1Word Com nfGen tag S bound proofBound preRounds challengeSpends adv) := by
  have hiss : IsOraclePPTOn encWordZKPi1Ctx encBits (fun u =>
      ProbOracleComp.sample (adv.issue u.n u.st u.c0 u.pi0 u.c1 u.pi1)) :=
    (hadv.issue.isOraclePPTOn (Operation := Unit)).preprocess
      ((encWordZKPi1Ctx_n_polyTime .id').prod ((encWordZKPi1Ctx_st_polyTime .id').prod
        ((encWordZKPi1Ctx_c0_polyTime .id').prod ((encWordZKPi1Ctx_pi0_polyTime .id').prod
          ((encWordZKPi1Ctx_c1_polyTime .id').prod (encWordZKPi1Ctx_pi1_polyTime .id'))))))
  let E1 := encPair encWordZKPi1Ctx encBits
  have hu1 : ComputableInPolyTime (fun p : WordZKPi1Ctx × List Bool => p.1)
      E1 encWordZKPi1Ctx := ComputableInPolyTime.fst _ _
  have hissResp : ComputableInPolyTime
      (fun p : WordZKPi1Ctx × List Bool => issueRespDecoder.decode p.2) E1 encIssueResp :=
    issueRespDecoder.computableInPolyTime.comp (ComputableInPolyTime.snd _ _)
  have hcond : ComputableInPolyTime
      (fun p : WordZKPi1Ctx × List Bool =>
        let issResp := issueRespDecoder.decode p.2
        !(S.verify p.1.pk (tag p.1.n p.1.c0 0) issResp.s0 &&
          S.verify p.1.pk (tag p.1.n p.1.c1 0) issResp.s1))
      E1 encBool := by
    have ht0 := htag.comp ((encWordZKPi1Ctx_n_polyTime hu1).prod
      ((encWordZKPi1Ctx_c0_polyTime hu1).prod (ComputableInPolyTime.const 0)))
    have ht1 := htag.comp ((encWordZKPi1Ctx_n_polyTime hu1).prod
      ((encWordZKPi1Ctx_c1_polyTime hu1).prod (ComputableInPolyTime.const 0)))
    have hv0 := S.computableInPolyTime_verify_comp (encWordZKPi1Ctx_pk_polyTime hu1) ht0
      (encIssueResp_s0_polyTime hissResp)
    have hv1 := S.computableInPolyTime_verify_comp (encWordZKPi1Ctx_pk_polyTime hu1) ht1
      (encIssueResp_s1_polyTime hissResp)
    exact ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.bool_and.comp (hv0.prod hv1))
  have hloop := isOraclePPTOn_runPreAndChalLoopWord Com nfGen hnfGen tag htag S sigVerifyBound
    hsigVerifyPoly hsigVerifyBound bound hbound proofBound hproofBound preRounds challengeSpends
    hpreRounds hchallengeSpends adv hadv
  have hpreArgs : ComputableInPolyTime
      (fun p : WordZKPi1Ctx × List Bool =>
        let issResp := issueRespDecoder.decode p.2
        let note0 : ClientNote (List Bool) (List Bool) (List Bool) (List Bool) :=
          ⟨p.1.nf0, p.1.t0, p.1.r0, p.1.c0, 0, issResp.s0⟩
        let note1 : ClientNote (List Bool) (List Bool) (List Bool) (List Bool) :=
          ⟨p.1.nf1, p.1.t1, p.1.r1, p.1.c1, 0, issResp.s1⟩
        WordZKPreArgs.mk p.1.n p.1.ck p.1.b
          ⟨p.1.pk, p.1.ctx, note0, note1, issResp.st, 0⟩)
      E1 encWordZKPreArgs := by
    fun_prop
  exact IsOraclePPTOn.bind_with hiss (IsOraclePPTOn.cond hcond
    (ComputableInPolyTime.isOraclePPTOn (Operation := Unit) (ComputableInPolyTime.const false))
    (hloop.preprocess hpreArgs))

/-- Context carried after the first initial issuance proof in `zkDistinguisherWord`. -/
structure WordZKPi0Ctx where
  /-- Security parameter `n`. -/
  n : ℕ
  /-- Commitment key `ck`. -/
  ck : List Bool
  /-- Challenge bit `b`. -/
  b : Bool
  /-- Issuer public key `pk`. -/
  pk : List Bool
  /-- Issuance context `ctx`. -/
  ctx : List Bool
  /-- Initial credit `t0`. -/
  t0 : ℕ
  /-- Initial credit `t1`. -/
  t1 : ℕ
  /-- Adversary state `st`. -/
  st : List Bool
  /-- Client 0 nullifier `nf0`. -/
  nf0 : List Bool
  /-- Client 0 opening `r0`. -/
  r0 : List Bool
  /-- Client 0 commitment `c0`. -/
  c0 : List Bool
  /-- Client 0 issuance proof `pi0`. -/
  pi0 : List Bool

/-- Word encoding of `WordZKPi0Ctx`. -/
enc_structure encWordZKPi0Ctx : WordZKPi0Ctx where
  n : encUnary, ck : encBits, b : encBool, pk : encBits, ctx : encBits, t0 : encNat, t1 : encNat,
  st : encBits, nf0 : encBits, r0 : encBits, c0 : encBits, pi0 : encBits

attribute [fun_prop] encWordZKPi0Ctx_n_polyTime encWordZKPi0Ctx_ck_polyTime
  encWordZKPi0Ctx_b_polyTime encWordZKPi0Ctx_pk_polyTime encWordZKPi0Ctx_ctx_polyTime
  encWordZKPi0Ctx_t0_polyTime encWordZKPi0Ctx_t1_polyTime encWordZKPi0Ctx_st_polyTime
  encWordZKPi0Ctx_nf0_polyTime encWordZKPi0Ctx_r0_polyTime encWordZKPi0Ctx_c0_polyTime
  encWordZKPi0Ctx_pi0_polyTime encWordZKPi0Ctx_mk_polyTime

/-- Client-1 issuance proof and continuation of `zkDistinguisherWord` after `pi0`. -/
noncomputable def zkAfterPi0Word
    (Com : WordOpeningCommitment) (nfGen : ℕ → ProbComp (List Bool))
    (tag : ℕ → List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (bound : ℕ → ℕ) (proofBound : ℕ → ℕ → ℕ)
    (preRounds challengeSpends : ℕ → ℕ) (adv : WordUnlinkAdversary)
    (u : WordZKPi0Ctx) : WordOracleComp Unit Bool := do
  let nf1 ← ProbOracleComp.sample (nfGen u.n)
  let r1 ← ProbOracleComp.sample (Com.openSample u.n)
  let c1 := Com.eval u.n u.ck (encCommitMsg ⟨nf1, u.ctx, u.t1⟩) r1
  let pi1? ← queryProofWord proofBound u.n u.ck
    (.issue ⟨u.ctx, c1, u.t1⟩) (.issue ⟨nf1, r1⟩)
  match pi1? with
  | none => return false
  | some pi1 =>
    zkAfterPi1Word Com nfGen tag S bound proofBound preRounds challengeSpends adv
      ⟨u.n, u.ck, u.b, u.pk, u.ctx, u.t0, u.t1, u.st, u.nf0, u.r0, u.c0, u.pi0, nf1, r1, c1, pi1⟩

private theorem isOraclePPTOn_zkAfterPi0Word
    (Com : WordOpeningCommitment) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      encSecParamKeyBound encBits)
    (S : WordSignatureScheme)
    (sigVerifyBound : ℕ → ℕ → ℕ)
    (hsigVerifyPoly : ComputableInPolyTime (fun p : ℕ × ℕ => sigVerifyBound p.1 p.2)
      encNatPair encUnary)
    (hsigVerifyBound : ∀ n pk msg sig, S.verify pk msg sig = true →
      sig.length ≤ sigVerifyBound n (pk.length + msg.length))
    (bound : ℕ → ℕ) (hbound : ComputableInPolyTime bound encUnary encNat)
    (proofBound : ℕ → ℕ → ℕ)
    (hproofBound : ComputableInPolyTime (fun p : ℕ × ℕ => proofBound p.1 p.2)
      encNatPair encUnary)
    (preRounds challengeSpends : ℕ → ℕ)
    (hpreRounds : ComputableInPolyTime preRounds encUnary encUnary)
    (hchallengeSpends : ComputableInPolyTime challengeSpends encUnary encUnary)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    IsOraclePPTOn encWordZKPi0Ctx encBool
      (zkAfterPi0Word Com nfGen tag S bound proofBound preRounds challengeSpends adv) := by
  have hnf : IsOraclePPTOn encWordZKPi0Ctx encBits (fun u => ProbOracleComp.sample (nfGen u.n)) :=
    (hnfGen.isOraclePPTOn (Operation := Unit)).preprocess (encWordZKPi0Ctx_n_polyTime .id')
  let E1 := encPair encWordZKPi0Ctx encBits
  have hopen : IsOraclePPTOn E1 encBits
      (fun p => ProbOracleComp.sample (Com.openSample p.1.n)) :=
    (Com.openSample_ppt.isOraclePPTOn (Operation := Unit)).preprocess
      (encWordZKPi0Ctx_n_polyTime (ComputableInPolyTime.fst _ _))
  let E2 := encPair E1 encBits
  have hp2 : ComputableInPolyTime (fun q : (WordZKPi0Ctx × List Bool) × List Bool => q.1)
      E2 E1 := ComputableInPolyTime.fst _ _
  have hu2 : ComputableInPolyTime (fun q : (WordZKPi0Ctx × List Bool) × List Bool => q.1.1)
      E2 encWordZKPi0Ctx := (ComputableInPolyTime.fst _ _).comp hp2
  have hnf2 : ComputableInPolyTime (fun q : (WordZKPi0Ctx × List Bool) × List Bool => q.1.2)
      E2 encBits := (ComputableInPolyTime.snd _ _).comp hp2
  have hr2 : ComputableInPolyTime (fun q : (WordZKPi0Ctx × List Bool) × List Bool => q.2)
      E2 encBits := ComputableInPolyTime.snd _ _
  have hc1 : ComputableInPolyTime
      (fun q : (WordZKPi0Ctx × List Bool) × List Bool =>
        Com.eval q.1.1.n q.1.1.ck (encCommitMsg ⟨q.1.2, q.1.1.ctx, q.1.1.t1⟩) q.2)
      E2 encBits := by
    have hm := (ComputableInPolyTime.of_eq (f := encCommitMsg) (encIn := encCommitMsg)
      (encOut := encBits) fun _ => rfl).comp
      (encCommitMsg_mk_polyTime hnf2 (encWordZKPi0Ctx_ctx_polyTime hu2)
        (encWordZKPi0Ctx_t1_polyTime hu2))
    exact Com.eval_polyTime.comp
      ((encWordZKPi0Ctx_n_polyTime hu2).prod ((encWordZKPi0Ctx_ck_polyTime hu2).prod (hm.prod hr2)))
  have hstmt : ComputableInPolyTime
      (fun q : (WordZKPi0Ctx × List Bool) × List Bool =>
        (ProofStatement.issue ⟨q.1.1.ctx,
          Com.eval q.1.1.n q.1.1.ck (encCommitMsg ⟨q.1.2, q.1.1.ctx, q.1.1.t1⟩) q.2,
          q.1.1.t1⟩ :
          ProofStatement (List Bool) (List Bool) (List Bool) (List Bool)))
      E2 encProofStatement := by
    fun_prop
  have hwit : ComputableInPolyTime
      (fun q : (WordZKPi0Ctx × List Bool) × List Bool =>
        (ProofWitness.issue ⟨q.1.2, q.2⟩ :
          ProofWitness (List Bool) (List Bool) (List Bool)))
      E2 encProofWitness := by
    fun_prop
  have hq2 := isOraclePPTOn_queryProofWord hproofBound (encWordZKPi0Ctx_n_polyTime hu2)
    (encWordZKPi0Ctx_ck_polyTime hu2) hstmt hwit
  have hpi1 := isOraclePPTOn_zkAfterPi1Word Com nfGen hnfGen tag htag S sigVerifyBound
    hsigVerifyPoly hsigVerifyBound bound hbound proofBound hproofBound preRounds challengeSpends
    hpreRounds hchallengeSpends adv hadv
  have hSome : IsOraclePPTOn (encPair (encPair E2 (encOption encBits)) encBits) encBool (fun t =>
      let q := t.1.1
      let c1 := Com.eval q.1.1.n q.1.1.ck (encCommitMsg ⟨q.1.2, q.1.1.ctx, q.1.1.t1⟩) q.2
      zkAfterPi1Word Com nfGen tag S bound proofBound preRounds challengeSpends adv
        ⟨q.1.1.n, q.1.1.ck, q.1.1.b, q.1.1.pk, q.1.1.ctx, q.1.1.t0, q.1.1.t1, q.1.1.st,
          q.1.1.nf0, q.1.1.r0, q.1.1.c0, q.1.1.pi0, q.1.2, q.2, c1, t.2⟩) := by
    refine hpi1.preprocess ?_
    have hfst := (ComputableInPolyTime.fst E2 (encOption encBits)).comp
      (ComputableInPolyTime.fst (encPair E2 (encOption encBits)) encBits)
    have hu := hu2.comp hfst
    have hnf' := hnf2.comp hfst
    have hr' := hr2.comp hfst
    have hc' := hc1.comp hfst
    have hpi' := ComputableInPolyTime.snd (encPair E2 (encOption encBits)) encBits
    exact encWordZKPi1Ctx_mk_polyTime (encWordZKPi0Ctx_n_polyTime hu)
      (encWordZKPi0Ctx_ck_polyTime hu) (encWordZKPi0Ctx_b_polyTime hu)
      (encWordZKPi0Ctx_pk_polyTime hu) (encWordZKPi0Ctx_ctx_polyTime hu)
      (encWordZKPi0Ctx_t0_polyTime hu) (encWordZKPi0Ctx_t1_polyTime hu)
      (encWordZKPi0Ctx_st_polyTime hu) (encWordZKPi0Ctx_nf0_polyTime hu)
      (encWordZKPi0Ctx_r0_polyTime hu) (encWordZKPi0Ctx_c0_polyTime hu)
      (encWordZKPi0Ctx_pi0_polyTime hu) hnf' hr' hc' hpi'
  have hopt := isOraclePPTOn_optionPairBranch ([] : List Bool) hSome
    (ComputableInPolyTime.isOraclePPTOn (Operation := Unit) (ComputableInPolyTime.const false))
    (fun (q : (WordZKPi0Ctx × List Bool) × List Bool) (pi1? : Option (List Bool)) =>
      match pi1? with
      | none => pure false
      | some pi1 =>
        let c1 := Com.eval q.1.1.n q.1.1.ck (encCommitMsg ⟨q.1.2, q.1.1.ctx, q.1.1.t1⟩) q.2
        zkAfterPi1Word Com nfGen tag S bound proofBound preRounds challengeSpends adv
          ⟨q.1.1.n, q.1.1.ck, q.1.1.b, q.1.1.pk, q.1.1.ctx, q.1.1.t0, q.1.1.t1, q.1.1.st,
            q.1.1.nf0, q.1.1.r0, q.1.1.c0, q.1.1.pi0, q.1.2, q.2, c1, pi1⟩)
    (fun _ => rfl) (fun _ _ => rfl)
  have hbranch := IsOraclePPTOn.bind_pair hq2 hopt
  have hcont1 := IsOraclePPTOn.bind_pair hopen hbranch
  refine (IsOraclePPTOn.bind_pair hnf hcont1).congr fun u _ _ _ =>
    congrArg (fun m => ProbOracleComp.runWith _ m _) ?_
  simp only [zkAfterPi0Word]

/-- Unblinded inner body of `zkDistinguisherWord` returning the raw adversary guess `g` for `b`. -/
noncomputable def zkInnerWord
    (Com : WordOpeningCommitment) (nfGen : ℕ → ProbComp (List Bool))
    (tag : ℕ → List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (bound : ℕ → ℕ) (proofBound : ℕ → ℕ → ℕ)
    (preRounds challengeSpends : ℕ → ℕ) (adv : WordUnlinkAdversary)
    (n : ℕ) (ck : List Bool) (b : Bool) : WordOracleComp Unit Bool := do
  let rawInit ← ProbOracleComp.sample (adv.init n ck)
  let initOut := initOutputDecoder.decode rawInit
  if !(0 < initOut.t0 && initOut.t0 < bound n && 0 < initOut.t1 && initOut.t1 < bound n) then
    return false
  else
    let nf0 ← ProbOracleComp.sample (nfGen n)
    let r0 ← ProbOracleComp.sample (Com.openSample n)
    let c0 := Com.eval n ck (encCommitMsg ⟨nf0, initOut.ctx, initOut.t0⟩) r0
    let pi0? ← queryProofWord proofBound n ck
      (.issue ⟨initOut.ctx, c0, initOut.t0⟩) (.issue ⟨nf0, r0⟩)
    match pi0? with
    | none => return false
    | some pi0 =>
      zkAfterPi0Word Com nfGen tag S bound proofBound preRounds challengeSpends adv
        ⟨n, ck, b, initOut.pk, initOut.ctx, initOut.t0, initOut.t1, initOut.st,
          nf0, r0, c0, pi0⟩

private theorem isOraclePPTOn_zkInnerWord
    (Com : WordOpeningCommitment) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      encSecParamKeyBound encBits)
    (S : WordSignatureScheme)
    (sigVerifyBound : ℕ → ℕ → ℕ)
    (hsigVerifyPoly : ComputableInPolyTime (fun p : ℕ × ℕ => sigVerifyBound p.1 p.2)
      encNatPair encUnary)
    (hsigVerifyBound : ∀ n pk msg sig, S.verify pk msg sig = true →
      sig.length ≤ sigVerifyBound n (pk.length + msg.length))
    (bound : ℕ → ℕ) (hbound : ComputableInPolyTime bound encUnary encNat)
    (proofBound : ℕ → ℕ → ℕ)
    (hproofBound : ComputableInPolyTime (fun p : ℕ × ℕ => proofBound p.1 p.2)
      encNatPair encUnary)
    (preRounds challengeSpends : ℕ → ℕ)
    (hpreRounds : ComputableInPolyTime preRounds encUnary encUnary)
    (hchallengeSpends : ComputableInPolyTime challengeSpends encUnary encUnary)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    IsOraclePPTOn (encPair encParamInput encBool) encBool (fun p =>
      zkInnerWord Com nfGen tag S bound proofBound preRounds challengeSpends adv
        p.1.1 p.1.2 p.2) := by
  let E1 := encPair encParamInput encBool
  have hinit1 : IsOraclePPTOn E1 encBits
      (fun p : (ℕ × List Bool) × Bool => ProbOracleComp.sample (adv.init p.1.1 p.1.2)) :=
    (hadv.init.isOraclePPTOn (Operation := Unit)).preprocess (ComputableInPolyTime.fst _ _)
  let E2 := encPair E1 encBits
  have hp2 : ComputableInPolyTime (fun q : ((ℕ × List Bool) × Bool) × List Bool => q.1)
      E2 E1 := ComputableInPolyTime.fst _ _
  have ha2 : ComputableInPolyTime (fun q : ((ℕ × List Bool) × Bool) × List Bool => q.1.1)
      E2 encParamInput := (ComputableInPolyTime.fst _ _).comp hp2
  have hn2 := ha2.fst'
  have hck2 := ha2.snd'
  have hb2 : ComputableInPolyTime (fun q : ((ℕ × List Bool) × Bool) × List Bool => q.1.2)
      E2 encBool := (ComputableInPolyTime.snd _ _).comp hp2
  have hio2 : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × Bool) × List Bool => initOutputDecoder.decode q.2)
      E2 encInitOutput :=
    initOutputDecoder.computableInPolyTime.comp (ComputableInPolyTime.snd _ _)
  have hcond2 : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × Bool) × List Bool =>
        let initOut := initOutputDecoder.decode q.2
        !(0 < initOut.t0 && initOut.t0 < bound q.1.1.1 &&
          0 < initOut.t1 && initOut.t1 < bound q.1.1.1))
      E2 encBool := by
    have h0 := ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 0)
      (encInitOutput_t0_polyTime hio2)
    have h1 := ComputableInPolyTime.binary_lt' (encInitOutput_t0_polyTime hio2)
      (hbound.comp hn2)
    have h2 := ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 0)
      (encInitOutput_t1_polyTime hio2)
    have h3 := ComputableInPolyTime.binary_lt' (encInitOutput_t1_polyTime hio2)
      (hbound.comp hn2)
    exact ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp ((ComputableInPolyTime.bool_and.comp
        (h0.prod h1)).prod h2)).prod h3))
  have hnf2 : IsOraclePPTOn E2 encBits
      (fun q : ((ℕ × List Bool) × Bool) × List Bool => ProbOracleComp.sample (nfGen q.1.1.1)) :=
    (hnfGen.isOraclePPTOn (Operation := Unit)).preprocess hn2
  let E3 := encPair E2 encBits
  have hopen3 : IsOraclePPTOn E3 encBits
      (fun r : (((ℕ × List Bool) × Bool) × List Bool) × List Bool =>
        ProbOracleComp.sample (Com.openSample r.1.1.1.1)) :=
    (Com.openSample_ppt.isOraclePPTOn (Operation := Unit)).preprocess
      (hn2.comp (ComputableInPolyTime.fst _ _))
  let E4 := encPair E3 encBits
  have hp4 : ComputableInPolyTime
      (fun s : ((((ℕ × List Bool) × Bool) × List Bool) × List Bool) × List Bool => s.1) E4 E3 :=
    ComputableInPolyTime.fst _ _
  have hq4 : ComputableInPolyTime
      (fun s : ((((ℕ × List Bool) × Bool) × List Bool) × List Bool) × List Bool => s.1.1) E4 E2 :=
    (ComputableInPolyTime.fst _ _).comp hp4
  have hn4 := hn2.comp hq4
  have hck4 := hck2.comp hq4
  have hb4 := hb2.comp hq4
  have hio4 := hio2.comp hq4
  have hnf4 : ComputableInPolyTime
      (fun s : ((((ℕ × List Bool) × Bool) × List Bool) × List Bool) × List Bool => s.1.2)
      E4 encBits :=
    (ComputableInPolyTime.snd _ _).comp hp4
  have hr0_4 : ComputableInPolyTime
      (fun s : ((((ℕ × List Bool) × Bool) × List Bool) × List Bool) × List Bool => s.2)
      E4 encBits := ComputableInPolyTime.snd _ _
  have hc0_4 : ComputableInPolyTime
      (fun s : ((((ℕ × List Bool) × Bool) × List Bool) × List Bool) × List Bool =>
        let initOut := initOutputDecoder.decode s.1.1.2
        Com.eval s.1.1.1.1.1 s.1.1.1.1.2 (encCommitMsg ⟨s.1.2, initOut.ctx, initOut.t0⟩) s.2)
      E4 encBits := by
    have hm := (ComputableInPolyTime.of_eq (f := encCommitMsg) (encIn := encCommitMsg)
      (encOut := encBits) fun _ => rfl).comp
      (encCommitMsg_mk_polyTime hnf4 (encInitOutput_ctx_polyTime hio4)
        (encInitOutput_t0_polyTime hio4))
    exact Com.eval_polyTime.comp (hn4.prod (hck4.prod (hm.prod hr0_4)))
  have hstmt4 : ComputableInPolyTime
      (fun s : ((((ℕ × List Bool) × Bool) × List Bool) × List Bool) × List Bool =>
        let initOut := initOutputDecoder.decode s.1.1.2
        let c0 := Com.eval s.1.1.1.1.1 s.1.1.1.1.2
          (encCommitMsg ⟨s.1.2, initOut.ctx, initOut.t0⟩) s.2
        (ProofStatement.issue ⟨initOut.ctx, c0, initOut.t0⟩ :
          ProofStatement (List Bool) (List Bool) (List Bool) (List Bool)))
      E4 encProofStatement := by
    fun_prop
  have hwit4 : ComputableInPolyTime
      (fun s : ((((ℕ × List Bool) × Bool) × List Bool) × List Bool) × List Bool =>
        (ProofWitness.issue ⟨s.1.2, s.2⟩ :
          ProofWitness (List Bool) (List Bool) (List Bool)))
      E4 encProofWitness := by
    fun_prop
  have hquery4 := isOraclePPTOn_queryProofWord hproofBound hn4 hck4 hstmt4 hwit4
  have hpi0 := isOraclePPTOn_zkAfterPi0Word Com nfGen hnfGen tag htag S sigVerifyBound
    hsigVerifyPoly hsigVerifyBound bound hbound proofBound hproofBound preRounds challengeSpends
    hpreRounds hchallengeSpends adv hadv
  have hSome4 : IsOraclePPTOn (encPair (encPair E4 (encOption encBits)) encBits) encBool
      (fun t =>
        let s := t.1.1
        let initOut := initOutputDecoder.decode s.1.1.2
        let c0 := Com.eval s.1.1.1.1.1 s.1.1.1.1.2
          (encCommitMsg ⟨s.1.2, initOut.ctx, initOut.t0⟩) s.2
        zkAfterPi0Word Com nfGen tag S bound proofBound preRounds challengeSpends adv
          ⟨s.1.1.1.1.1, s.1.1.1.1.2, s.1.1.1.2, initOut.pk, initOut.ctx, initOut.t0, initOut.t1,
            initOut.st, s.1.2, s.2, c0, t.2⟩) := by
    refine hpi0.preprocess ?_
    have hfst := (ComputableInPolyTime.fst E4 (encOption encBits)).comp
      (ComputableInPolyTime.fst (encPair E4 (encOption encBits)) encBits)
    have hpi := ComputableInPolyTime.snd (encPair E4 (encOption encBits)) encBits
    have hio' := hio4.comp hfst
    exact encWordZKPi0Ctx_mk_polyTime (hn4.comp hfst) (hck4.comp hfst) (hb4.comp hfst)
      (encInitOutput_pk_polyTime hio') (encInitOutput_ctx_polyTime hio')
      (encInitOutput_t0_polyTime hio') (encInitOutput_t1_polyTime hio')
      (encInitOutput_st_polyTime hio') (hnf4.comp hfst) (hr0_4.comp hfst) (hc0_4.comp hfst) hpi
  have hopt4 := isOraclePPTOn_optionPairBranch ([] : List Bool) hSome4
    (ComputableInPolyTime.isOraclePPTOn (Operation := Unit) (ComputableInPolyTime.const false))
    (fun (s : ((((ℕ × List Bool) × Bool) × List Bool) × List Bool) × List Bool)
        (pi0? : Option (List Bool)) =>
      match pi0? with
      | none => pure false
      | some pi0 =>
        let initOut := initOutputDecoder.decode s.1.1.2
        let c0 := Com.eval s.1.1.1.1.1 s.1.1.1.1.2
          (encCommitMsg ⟨s.1.2, initOut.ctx, initOut.t0⟩) s.2
        zkAfterPi0Word Com nfGen tag S bound proofBound preRounds challengeSpends adv
          ⟨s.1.1.1.1.1, s.1.1.1.1.2, s.1.1.1.2, initOut.pk, initOut.ctx, initOut.t0, initOut.t1,
            initOut.st, s.1.2, s.2, c0, pi0⟩)
    (fun _ => rfl) (fun _ _ => rfl)
  have hinner := IsOraclePPTOn.bind_pair hquery4 hopt4
  have hcont3 := IsOraclePPTOn.bind_pair hopen3 hinner
  have hcont2 := IsOraclePPTOn.bind_pair hnf2 hcont3
  have hbody := IsOraclePPTOn.cond hcond2
    (ComputableInPolyTime.isOraclePPTOn (Operation := Unit) (ComputableInPolyTime.const false))
    hcont2
  refine (IsOraclePPTOn.bind_pair hinit1 hbody).congr fun p _ _ _ =>
    congrArg (fun m => ProbOracleComp.runWith _ m _) ?_
  simp only [zkInnerWord]
  refine congrArg (Bind.bind _) (funext fun rawInit => ?_)
  by_cases h : !(0 < (initOutputDecoder.decode rawInit).t0 &&
      (initOutputDecoder.decode rawInit).t0 < bound p.1.1 &&
      0 < (initOutputDecoder.decode rawInit).t1 &&
      (initOutputDecoder.decode rawInit).t1 < bound p.1.1)
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte, Bool.false_eq_true]
    refine congrArg (Bind.bind _) (funext fun nf0 => ?_)
    refine congrArg (Bind.bind _) (funext fun r0 => ?_)
    refine congrArg (Bind.bind _) (funext fun pi0? => ?_)
    cases pi0? <;> rfl

/-- Uniform strict oracle-PPT multi-instance ZK distinguisher realizing
`Unlinkability.zkDistinguisher`. -/
noncomputable def zkDistinguisherWord
    (Com : WordOpeningCommitment) (nfGen : ℕ → ProbComp (List Bool))
    (tag : ℕ → List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (bound : ℕ → ℕ) (proofBound : ℕ → ℕ → ℕ)
    (preRounds challengeSpends : ℕ → ℕ) (adv : WordUnlinkAdversary)
    (n : ℕ) (ck : List Bool) : WordOracleComp Unit Bool := do
  let b ← ProbOracleComp.sample (ProbComp.uniform Bool)
  let g ← zkInnerWord Com nfGen tag S bound proofBound preRounds challengeSpends adv n ck b
  return decide (g = b)

/-- `zkDistinguisherWord` is uniform strict oracle PPT on `(n, ck)`. -/
theorem isOraclePPTOn_zkDistinguisherWord
    (Com : WordOpeningCommitment) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      encSecParamKeyBound encBits)
    (S : WordSignatureScheme)
    (sigVerifyBound : ℕ → ℕ → ℕ)
    (hsigVerifyPoly : ComputableInPolyTime (fun p : ℕ × ℕ => sigVerifyBound p.1 p.2)
      encNatPair encUnary)
    (hsigVerifyBound : ∀ n pk msg sig, S.verify pk msg sig = true →
      sig.length ≤ sigVerifyBound n (pk.length + msg.length))
    (bound : ℕ → ℕ) (hbound : ComputableInPolyTime bound encUnary encNat)
    (proofBound : ℕ → ℕ → ℕ)
    (hproofBound : ComputableInPolyTime (fun p : ℕ × ℕ => proofBound p.1 p.2)
      encNatPair encUnary)
    (preRounds challengeSpends : ℕ → ℕ)
    (hpreRounds : ComputableInPolyTime preRounds encUnary encUnary)
    (hchallengeSpends : ComputableInPolyTime challengeSpends encUnary encUnary)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    IsOraclePPTOn encParamInput encBool (fun p =>
      zkDistinguisherWord Com nfGen tag S bound proofBound preRounds challengeSpends adv
        p.1 p.2) := by
  have hb : IsOraclePPTOn encParamInput encBool
      (fun _ : ℕ × List Bool => ProbOracleComp.sample (ProbComp.uniform Bool)) :=
    (IsPPTOn.isOraclePPTOn (Operation := Unit) (by ppt))
  have hinner := isOraclePPTOn_zkInnerWord Com nfGen hnfGen tag htag S sigVerifyBound
    hsigVerifyPoly hsigVerifyBound bound hbound proofBound hproofBound preRounds challengeSpends
    hpreRounds hchallengeSpends adv hadv
  have hret : IsOraclePPTOn (encPair encParamInput encBool) encBool (fun q => do
      let g ← zkInnerWord Com nfGen tag S bound proofBound preRounds challengeSpends adv
        q.1.1 q.1.2 q.2
      return decide (g = q.2)) :=
    IsOraclePPTOn.bind_with (second := fun q g => pure (decide (g = q.2))) hinner
      (ComputableInPolyTime.isOraclePPTOn (Operation := Unit) (by fun_prop))
  exact IsOraclePPTOn.bind_with
    (second := fun p b => do
      let g ← zkInnerWord Com nfGen tag S bound proofBound preRounds challengeSpends adv p.1 p.2 b
      return decide (g = b))
    hb hret

/-- `zkDistinguisherWord` is uniform strict oracle PPT (`IsOraclePPT encBool`). -/
theorem isOraclePPT_zkDistinguisherWord
    (Com : WordOpeningCommitment) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      encSecParamKeyBound encBits)
    (S : WordSignatureScheme)
    (sigVerifyBound : ℕ → ℕ → ℕ)
    (hsigVerifyPoly : ComputableInPolyTime (fun p : ℕ × ℕ => sigVerifyBound p.1 p.2)
      encNatPair encUnary)
    (hsigVerifyBound : ∀ n pk msg sig, S.verify pk msg sig = true →
      sig.length ≤ sigVerifyBound n (pk.length + msg.length))
    (bound : ℕ → ℕ) (hbound : ComputableInPolyTime bound encUnary encNat)
    (proofBound : ℕ → ℕ → ℕ)
    (hproofBound : ComputableInPolyTime (fun p : ℕ × ℕ => proofBound p.1 p.2)
      encNatPair encUnary)
    (preRounds challengeSpends : ℕ → ℕ)
    (hpreRounds : ComputableInPolyTime preRounds encUnary encUnary)
    (hchallengeSpends : ComputableInPolyTime challengeSpends encUnary encUnary)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    IsOraclePPT encBool
      (zkDistinguisherWord Com nfGen tag S bound proofBound preRounds challengeSpends adv) :=
  (isOraclePPTOn_zkDistinguisherWord Com nfGen hnfGen tag htag S sigVerifyBound
    hsigVerifyPoly hsigVerifyBound bound hbound proofBound hproofBound preRounds challengeSpends
    hpreRounds hchallengeSpends adv hadv).isOraclePPT

/-- Exact law equivalence between `multiProofZKWordGame` on `zkDistinguisherWord` and the typed
`multiProofZKRealGame` / `multiProofZKSimGame` on `Unlinkability.zkDistinguisher`. -/
theorem eval_multiProofZKWordGame_eq
    (Com : WordOpeningCommitment) (nfGen : ℕ → ProbComp (List Bool))
    (tag : ℕ → List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (bound : ℕ → ℕ) (sys : WordProverSystem) (proofBound : ℕ → ℕ → ℕ)
    (hproofBoundP : ∀ n ck stmtWord witWord pi,
      pi ∈ (ProbComp.eval (sys.prove n ck stmtWord witWord)).support →
        pi.length ≤ proofBound n (ck.length + stmtWord.length + witWord.length))
    (hproofBoundS : ∀ n ck stmtWord pi,
      pi ∈ (ProbComp.eval (sys.simulate n ck stmtWord)).support →
        pi.length ≤ proofBound n (ck.length + stmtWord.length))
    (hproofMono : ∀ n L₁ L₂, L₁ ≤ L₂ → proofBound n L₁ ≤ proofBound n L₂)
    (preRounds challengeSpends : ℕ → ℕ) (adv : WordUnlinkAdversary)
    (isReal : Bool) (n : ℕ) :
    multiProofZKWordGame Com tag S bound sys
      (zkDistinguisherWord Com nfGen tag S bound proofBound preRounds challengeSpends adv)
      isReal n =
      if isReal then
        multiProofZKRealGame (Com.openingCommitment n) (tag n) (S.toScheme n) (bound n)
          (sys.prover n)
          (zkDistinguisher (Com.openingCommitment n) (nfGen n) (tag n) (S.toScheme n)
            (bound n) (adv.toTyped (preRounds n) (challengeSpends n) n))
      else
        multiProofZKSimGame (Com.openingCommitment n) (tag n) (S.toScheme n) (bound n)
          (sys.prover n)
          (zkDistinguisher (Com.openingCommitment n) (nfGen n) (tag n) (S.toScheme n)
            (bound n) (adv.toTyped (preRounds n) (challengeSpends n) n)) := by
  have hck : ∀ ck,
      ProbComp.eval
        ((zkDistinguisherWord Com nfGen tag S bound proofBound preRounds challengeSpends
          adv n ck).run (proofWordOracle Com tag S bound sys isReal n ck)) =
      ProbComp.eval
        ((zkDistinguisher (Com.openingCommitment n) (nfGen n) (tag n) (S.toScheme n) (bound n)
          (adv.toTyped (preRounds n) (challengeSpends n) n) ck).run
          (if isReal then
            realProofOracle (Com.openingCommitment n) (tag n) (S.toScheme n) (bound n)
              (sys.prover n) ck
          else
            simProofOracle (Com.openingCommitment n) (tag n) (S.toScheme n) (bound n)
              (sys.prover n) ck)) := by
    intro ck
    simp only [zkDistinguisherWord, zkInnerWord, zkDistinguisher, unlinkOracleProgram,
      ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind, PMF.bind_bind]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun b _ => ?_
    simp only [WordUnlinkAdversary.toTyped, ProbComp.eval_map, PMF.bind_map, Function.comp_def]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun rawInit _ => ?_
    let initOut := initOutputDecoder.decode rawInit
    by_cases hbounds :
        0 < initOut.t0 && initOut.t0 < bound n && 0 < initOut.t1 && initOut.t1 < bound n
    · dsimp only [initOut] at hbounds ⊢
      simp only [hbounds, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_query,
        ProbComp.eval_bind, PMF.bind_bind]
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun nf0 _ => ?_
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun r0 _ => ?_
      rw [run_queryProofWord_proofWordOracle Com tag S bound sys proofBound
        hproofBoundP hproofBoundS hproofMono]
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun pi0? _ => ?_
      cases pi0? with
      | none =>
        simp only [ProbOracleComp.run_pure, ProbComp.eval_pure, PMF.pure_bind]
      | some pi0 =>
        simp only [zkAfterPi0Word, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
          ProbOracleComp.run_query, ProbComp.eval_bind, PMF.bind_bind]
        refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun nf1 _ => ?_
        refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun r1 _ => ?_
        rw [run_queryProofWord_proofWordOracle Com tag S bound sys proofBound
          hproofBoundP hproofBoundS hproofMono]
        refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun pi1? _ => ?_
        cases pi1? with
        | none =>
          simp only [ProbOracleComp.run_pure, ProbComp.eval_pure, PMF.pure_bind]
        | some pi1 =>
          simp only [zkAfterPi1Word, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
            ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map, Function.comp_def, PMF.bind_bind,
            WordOpeningCommitment.openingCommitment]
          refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun rawIss _ => ?_
          let issResp := issueRespDecoder.decode rawIss
          let c0 := Com.eval n ck (encCommitMsg ⟨nf0, initOut.ctx, initOut.t0⟩) r0
          let c1 := Com.eval n ck (encCommitMsg ⟨nf1, initOut.ctx, initOut.t1⟩) r1
          by_cases hiss : S.verify initOut.pk (tag n c0 0) issResp.s0 &&
              S.verify initOut.pk (tag n c1 0) issResp.s1
          · dsimp only [initOut, issResp, c0, c1] at hiss ⊢
            simp only [hiss, WordSignatureScheme.toScheme_verify, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte, runPreAndChalLoopWord, ProbOracleComp.run_bind,
              ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind]
            have hloop := run_preLoopIterate_eq Com nfGen tag S bound sys proofBound
              hproofBoundP hproofBoundS hproofMono preRounds challengeSpends adv isReal n ck
              initOut.pk initOut.ctx b (preRounds n) (le_refl _)
              ⟨nf0, initOut.t0, r0, c0, 0, issResp.s0⟩
              ⟨nf1, initOut.t1, r1, c1, 0, issResp.s1⟩ issResp.st
            rw [Nat.sub_self] at hloop
            dsimp only [initOut, issResp, c0, c1, WordUnlinkAdversary.toTyped,
              WordOpeningCommitment.openingCommitment] at hloop
            simpa only [ProbOracleComp.run_bind, ProbComp.eval_bind, PMF.bind_bind] using
              congrArg (PMF.bind · (fun g => PMF.pure (decide (g = b)))) hloop
          · dsimp only [initOut, issResp, c0, c1] at hiss ⊢
            simp only [hiss, WordSignatureScheme.toScheme_verify, Bool.not_false, ↓reduceIte,
              ProbOracleComp.run_pure, ProbComp.eval_pure, PMF.pure_bind]
    · dsimp only [initOut] at hbounds ⊢
      simp only [hbounds, Bool.not_false, ↓reduceIte, ProbOracleComp.run_pure,
        ProbComp.eval_pure, PMF.pure_bind]
  cases isReal <;>
    simp only [multiProofZKWordGame, multiProofZKRealGame, multiProofZKSimGame,
      WordOpeningCommitment.openingCommitment, ProbComp.eval_bind, Bool.false_eq_true,
      ↓reduceIte] <;>
    exact Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ck _ => hck ck

end ZKDistinguisher

end Cslib.Crypto.AnonymousToken.Unlinkability
