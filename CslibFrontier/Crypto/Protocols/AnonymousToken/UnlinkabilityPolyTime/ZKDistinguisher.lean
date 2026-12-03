/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate


public import CslibFrontier.Crypto.Protocols.AnonymousToken.UnlinkabilityPolyTime.Encoding
-- `import all`: reads private `Encoding` query/branch/length helpers (`isOraclePPTOn_optionBranch`,
-- `isOraclePPTOn_queryProofWord`, `run_queryProofWord_proofWordOracle`,
-- `mem_support_queryProofWord_length_le`, `length_encCommitMsg_le`, `length_encProofQuery_le`).
import all CslibFrontier.Crypto.Protocols.AnonymousToken.UnlinkabilityPolyTime.Encoding
-- `import all`: reads private `Unlinkability` simulator hybrids (`runPause`, `resumeAfterCom`,
-- `preLoopSim`, `challengeLoopSim`) for exact law equalities.
import all CslibFrontier.Crypto.Protocols.AnonymousToken.Unlinkability
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Adaptive
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen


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
  unfold chalStepAfterOpen
  refine IsOraclePPTOn.bind_with
    (isOraclePPTOn_queryProofWord hproofBound (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop)) ?_
  refine (isOraclePPTOn_optionBranch ([] : List Bool)
    (opt := fun p : WordChalCtx × Option (List Bool) => p.2)
    (onNone := fun _ => return none)
    (onSome := fun p pi => do
      let rawResp ← ProbOracleComp.sample
        (adv.finalizeChallenge p.1.n p.1.cs.j p.1.choiceSt p.1.cs.noteAct.nf p.1.debit
          p.1.cPrime pi)
      let resp := spendRespDecoder.decode rawResp
      if !(resp.refund < bound p.1.n &&
          S.verify p.1.cs.pk (tag p.1.n p.1.cPrime resp.refund) resp.sig) then
        return none
      else
        let noteNext : ClientNote (List Bool) (List Bool) (List Bool) (List Bool) :=
          ⟨p.1.nfPrime, p.1.tPrime, p.1.rPrime, p.1.cPrime, resp.refund, resp.sig⟩
        return some ⟨p.1.cs.pk, p.1.cs.ctx, noteNext,
          p.1.cs.balOther + p.1.cs.refOther - p.1.debit, resp.refund, resp.st, p.1.cs.j + 1⟩)
    (by fun_prop) (by fun_prop) (by have := hadv.finalizeChallenge; dsimp only; fun_prop)).congr
      fun p _ _ _ => by cases p.2 <;> rfl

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
    IsOraclePPTOn (encProd encParamInput encWordZKChalState) (encOption encWordZKChalState)
      (fun p => chalLoopStepBody Com nfGen tag S bound proofBound adv p.1.1 p.1.2 p.2) := by
  have hafter := isOraclePPTOn_chalStepAfterOpen tag htag S bound hbound proofBound
    hproofBound adv hadv
  have := hadv.chooseChallenge
  have := Com.openSample_ppt
  unfold chalLoopStepBody
  dsimp only
  fun_prop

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
    IsOraclePPTOn (encProd encWordZKChalArgs (encOption encWordZKChalState))
      (encOption encWordZKChalState)
      (fun p => chalLoopStepWord Com nfGen tag S bound proofBound adv p.1.n p.1.ck p.2) := by
  have hbody := isOraclePPTOn_chalLoopStepBody Com nfGen hnfGen tag htag S bound hbound
    proofBound hproofBound adv hadv
  exact (isOraclePPTOn_optionBranch defaultZKChalState
    (opt := fun p : WordZKChalArgs × Option WordZKChalState => p.2)
    (onNone := fun _ => pure none)
    (onSome := fun p cs => chalLoopStepBody Com nfGen tag S bound proofBound adv p.1.n p.1.ck cs)
    (by fun_prop) (by fun_prop)
    (hbody.preprocess
      (prepare := fun p : (WordZKChalArgs × Option WordZKChalState) × WordZKChalState =>
        ((p.1.1.n, p.1.1.ck), p.2))
      (by fun_prop))).congr
      fun p _ _ _ => by cases p.2 <;> rfl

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
  obtain ⟨hnf, hbal, hopen, hcom, href, hsig⟩ := h
  enc_len [encClientNote_apply, zkNoteMax]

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
  let nfCap x := max (nf0 x) (k.nfL (n x))
  let openCap x := max (open0 x) (k.openL (n x))
  let comCap x := max (com0 x) (k.comL (n x) (ckLen x) (ctxLen x))
  let sigCap x := max (sig0 x) (k.sigL (n x) (pkLen x) (comCap x))
  let balCap x := max (bal0 x) (k.bndBitsL (n x))
  let refCap x := max (ref0 x) (k.bndBitsL (n x))
  let roundMax x := initRound x + k.cr * (n x + 1) ^ k.dr
  let qMax x := zkQMax (pkLen x) (ctxLen x) (nfCap x) (k.bndBitsL (n x)) (comCap x) (balCap x)
    (openCap x) (refCap x) (sigCap x) (k.nfL (n x)) (k.openL (n x))
  let piMax x := zkPiMax k.cp k.dp (n x) (ckLen x) (qMax x)
  let stepMax x := zkStepMax k.cg k.dg (n x) (roundMax x) (nfCap x) (k.bndBitsL (n x))
    (comCap x) (piMax x)
  have hnfL : ComputableInPolyTime (fun x => k.nfL (n x)) eg encUnary := by
    dsimp only [ZKLoopConsts.nfL]; fun_prop
  have hopenL : ComputableInPolyTime (fun x => k.openL (n x)) eg encUnary := by
    dsimp only [ZKLoopConsts.openL]; fun_prop
  have hbndL : ComputableInPolyTime (fun x => k.bndBitsL (n x)) eg encUnary := by
    dsimp only [ZKLoopConsts.bndBitsL]; fun_prop
  have hnfCap : ComputableInPolyTime nfCap eg encUnary := by fun_prop
  have hopenCap : ComputableInPolyTime openCap eg encUnary := by fun_prop
  have hcomCap : ComputableInPolyTime comCap eg encUnary := by
    dsimp only [comCap, ZKLoopConsts.comL, zkComL]; fun_prop
  have hsigCap : ComputableInPolyTime sigCap eg encUnary := by
    dsimp only [sigCap, ZKLoopConsts.sigL, ZKLoopConsts.tagL, zkSigL, zkTagL]; fun_prop
  have hbalCap : ComputableInPolyTime balCap eg encUnary := by fun_prop
  have hrefCap : ComputableInPolyTime refCap eg encUnary := by fun_prop
  have hroundMax : ComputableInPolyTime roundMax eg encUnary := by fun_prop
  have hq : ComputableInPolyTime qMax eg encUnary := by dsimp only [qMax, zkQMax]; fun_prop
  have hpi : ComputableInPolyTime piMax eg encUnary := by dsimp only [piMax, zkPiMax]; fun_prop
  have hstep : ComputableInPolyTime stepMax eg encUnary := by
    dsimp only [stepMax, zkStepMax]; fun_prop
  have hstMax : ComputableInPolyTime (fun x => initStLen x + k.cr * (n x + 1) ^ k.dr * stepMax x)
      eg encUnary := by fun_prop
  have hnoteMax : ComputableInPolyTime
      (fun x => zkNoteMax (nfCap x) (balCap x) (openCap x) (comCap x) (refCap x) (sigCap x))
      eg encUnary := by dsimp only [zkNoteMax]; fun_prop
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
      ceval * ((encProd encUnary (encProd encBits (encProd encBits encBits)) p).length + 1) ^ deval
  ctag : ℕ
  dtag : ℕ
  htagLen : ∀ p : ℕ × List Bool × ℕ,
    (tag p.1 p.2.1 p.2.2).length ≤
      ctag * ((encProd encUnary (encProd encBits encNat) p).length + 1) ^ dtag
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
    simp only [encBits_apply, encUnary_apply, List.length_replicate, length_encProd] at hevalBound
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
    simp only [encBits_apply, encUnary_apply, List.length_replicate, length_encProd] at htagBound
    dsimp only [k, ZKLoopConsts.tagL, zkTagL, ZKLoopConsts.bndBitsL, ZKSpendPolyWitness.toConsts]
    have harg : 2 * n + 1 + (2 * cPrime.length + 1 + (encNat refund).length) + 1 ≤
        2 * n + 2 * caps.comCap + W.cb * (n + 1) ^ W.db + 4 := by
      omega
    exact htagBound.trans (Nat.mul_le_mul_left W.ctag (Nat.pow_le_pow_left harg W.dtag))
  have hsigL : sig.length ≤ k.sigL n pkInitLen caps.comCap := by
    have hsigBound := (hsigVerifyBound n pk tagWord sig hver).trans
      (by simpa only [encNatPair, encUnary_apply, List.length_replicate] using
        W.hsigLen (n, pk.length + tagWord.length))
    simp only [encUnary_apply, List.length_replicate, length_encProd] at hsigBound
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
    simp only [encNatPair, encUnary_apply, List.length_replicate, length_encProd] at hpiBound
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
      encWordZKChalArgs encUnary := by fun_prop
  have hinit : ComputableInPolyTime (fun a : WordZKChalArgs => some a.init)
      encWordZKChalArgs (encOption encWordZKChalState) := by fun_prop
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
    have ⟨hbalCap, hrefCap, hroundMax, hstMax, hnoteMax⟩ :
        ComputableInPolyTime (fun a => (caps a).balCap) encWordZKChalArgs encUnary ∧
        ComputableInPolyTime (fun a => (caps a).refCap) encWordZKChalArgs encUnary ∧
        ComputableInPolyTime (fun a => (caps a).roundMax) encWordZKChalArgs encUnary ∧
        ComputableInPolyTime (fun a => (caps a).stMax) encWordZKChalArgs encUnary ∧
        ComputableInPolyTime (fun a => (caps a).noteMax) encWordZKChalArgs encUnary := by
      refine zkLoopCaps_poly k ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> fun_prop
    exact ComputableInPolyTime.polyBounded (input := encWordZKChalArgs)
      (by dsimp only [stateSize]; fun_prop)
  have hboundSt : ∀ a idx st?, idx ≤ challengeSpends a.n → inv a idx st? →
      (encOption encWordZKChalState st?).length ≤ stateSize a := by
    intro a idx st? hidx hs
    cases st? with
    | none => enc_len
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
      enc_len [encWordZKChalState_apply, stateSize, hpk, hctx]
  have hloop := (IsOraclePPTOn.iterateWith_spec hcount hinit hstep inv hbase hpres hsize hboundSt).1
  have hbranch : IsOraclePPTOn (encProd encWordZKChalArgs (encOption encWordZKChalState)) encBool
      fun p => match p.2 with
        | none => return false
        | some cs => ProbOracleComp.sample (adv.guess p.1.n cs.st) :=
    (isOraclePPTOn_optionBranch defaultZKChalState
      (opt := fun p : WordZKChalArgs × Option WordZKChalState => p.2)
      (onNone := fun _ => pure false)
      (onSome := fun p cs => ProbOracleComp.sample (adv.guess p.1.n cs.st))
      (by fun_prop) (by fun_prop) (by have := hadv.guess; fun_prop)).congr
        fun p _ _ _ => by cases p.2 <;> rfl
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
  unfold preStepAfterOpen
  refine IsOraclePPTOn.bind_with
    (isOraclePPTOn_queryProofWord hproofBound (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop)) ?_
  refine (isOraclePPTOn_optionBranch ([] : List Bool)
    (opt := fun p : WordPreCtx × Option (List Bool) => p.2)
    (onNone := fun _ => return none)
    (onSome := fun p pi => do
      let noteSel := if p.1.cClient then p.1.ps.note1 else p.1.ps.note0
      let rawResp ← ProbOracleComp.sample
        (adv.finalizePre p.1.n p.1.ps.i p.1.choiceSt noteSel.nf p.1.debit p.1.cPrime pi)
      let resp := spendRespDecoder.decode rawResp
      if !(resp.refund < bound p.1.n &&
          S.verify p.1.ps.pk (tag p.1.n p.1.cPrime resp.refund) resp.sig) then
        return none
      else
        let noteUpdated : ClientNote (List Bool) (List Bool) (List Bool) (List Bool) :=
          ⟨p.1.nfPrime, p.1.tPrime, p.1.rPrime, p.1.cPrime, resp.refund, resp.sig⟩
        let note0' := if p.1.cClient then p.1.ps.note0 else noteUpdated
        let note1' := if p.1.cClient then noteUpdated else p.1.ps.note1
        return some ⟨p.1.ps.pk, p.1.ps.ctx, note0', note1', resp.st, p.1.ps.i + 1⟩)
    (by fun_prop) (by fun_prop) (by have := hadv.finalizePre; dsimp only; fun_prop)).congr
      fun p _ _ _ => by cases p.2 <;> rfl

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
    IsOraclePPTOn (encProd encParamInput encWordZKPreState) (encOption encWordZKPreState)
      (fun p => preLoopStepBody Com nfGen tag S bound proofBound adv p.1.1 p.1.2 p.2) := by
  have hafter := isOraclePPTOn_preStepAfterOpen tag htag S bound hbound proofBound
    hproofBound adv hadv
  have := hadv.choosePre
  have := Com.openSample_ppt
  unfold preLoopStepBody
  dsimp only
  fun_prop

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
    IsOraclePPTOn (encProd encWordZKPreArgs (encOption encWordZKPreState))
      (encOption encWordZKPreState)
      (fun p => preLoopStepWord Com nfGen tag S bound proofBound adv p.1.n p.1.ck p.2) := by
  have hbody := isOraclePPTOn_preLoopStepBody Com nfGen hnfGen tag htag S bound hbound
    proofBound hproofBound adv hadv
  exact (isOraclePPTOn_optionBranch defaultZKPreState
    (opt := fun p : WordZKPreArgs × Option WordZKPreState => p.2)
    (onNone := fun _ => pure none)
    (onSome := fun p ps => preLoopStepBody Com nfGen tag S bound proofBound adv p.1.n p.1.ck ps)
    (by fun_prop) (by fun_prop)
    (hbody.preprocess
      (prepare := fun p : (WordZKPreArgs × Option WordZKPreState) × WordZKPreState =>
        ((p.1.1.n, p.1.1.ck), p.2))
      (by fun_prop))).congr
      fun p _ _ _ => by cases p.2 <;> rfl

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
      encWordZKPreArgs encUnary := by fun_prop
  have hinit : ComputableInPolyTime (fun a : WordZKPreArgs => some a.init)
      encWordZKPreArgs (encOption encWordZKPreState) := by fun_prop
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
    have ⟨_, _, hroundMax, hstMax, hnoteMax⟩ :
        ComputableInPolyTime (fun a => (caps a).balCap) encWordZKPreArgs encUnary ∧
        ComputableInPolyTime (fun a => (caps a).refCap) encWordZKPreArgs encUnary ∧
        ComputableInPolyTime (fun a => (caps a).roundMax) encWordZKPreArgs encUnary ∧
        ComputableInPolyTime (fun a => (caps a).stMax) encWordZKPreArgs encUnary ∧
        ComputableInPolyTime (fun a => (caps a).noteMax) encWordZKPreArgs encUnary := by
      refine zkLoopCaps_poly k ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> fun_prop
    exact ComputableInPolyTime.polyBounded (input := encWordZKPreArgs)
      (by dsimp only [stateSize]; fun_prop)
  have hboundSt : ∀ a idx st?, idx ≤ preRounds a.n → inv a idx st? →
      (encOption encWordZKPreState st?).length ≤ stateSize a := by
    intro a idx st? hidx hs
    cases st? with
    | none => enc_len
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
      enc_len [encWordZKPreState_apply, stateSize, hpk, hctx]
  have hloop := (IsOraclePPTOn.iterateWith_spec hcount hinit hstep inv hbase hpres hsize hboundSt).1
  have hchal := isOraclePPTOn_runChalLoopWord Com nfGen hnfGen tag htag S sigVerifyBound
    hsigVerifyPoly hsigVerifyBound bound hbound proofBound hproofBound challengeSpends
    hchallengeSpends adv hadv
  have hbranch : IsOraclePPTOn (encProd encWordZKPreArgs (encOption encWordZKPreState)) encBool
      fun p => match p.2 with
        | none => return false
        | some ps =>
          let chalInit : WordZKChalState :=
            if p.1.b then
              ⟨ps.pk, ps.ctx, ps.note1, ps.note0.bal, ps.note0.ref, ps.st, 0⟩
            else
              ⟨ps.pk, ps.ctx, ps.note0, ps.note1.bal, ps.note1.ref, ps.st, 0⟩
          runChalLoopWord Com nfGen tag S bound proofBound challengeSpends adv
            ⟨p.1.n, p.1.ck, chalInit⟩ :=
    (isOraclePPTOn_optionBranch defaultZKPreState
      (opt := fun p : WordZKPreArgs × Option WordZKPreState => p.2)
      (onNone := fun _ => pure false)
      (onSome := fun p ps =>
        let chalInit : WordZKChalState :=
          if p.1.b then
            ⟨ps.pk, ps.ctx, ps.note1, ps.note0.bal, ps.note0.ref, ps.st, 0⟩
          else
            ⟨ps.pk, ps.ctx, ps.note0, ps.note1.bal, ps.note1.ref, ps.st, 0⟩
        runChalLoopWord Com nfGen tag S bound proofBound challengeSpends adv
          ⟨p.1.n, p.1.ck, chalInit⟩)
      (by fun_prop) (by fun_prop) (hchal.preprocess (by fun_prop))).congr
        fun p _ _ _ => by cases p.2 <;> rfl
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
  have hloop := isOraclePPTOn_runPreAndChalLoopWord Com nfGen hnfGen tag htag S sigVerifyBound
    hsigVerifyPoly hsigVerifyBound bound hbound proofBound hproofBound preRounds challengeSpends
    hpreRounds hchallengeSpends adv hadv
  have := hadv.issue
  unfold zkAfterPi1Word
  dsimp only
  fun_prop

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
  have hpi1 := isOraclePPTOn_zkAfterPi1Word Com nfGen hnfGen tag htag S sigVerifyBound
    hsigVerifyPoly hsigVerifyBound bound hbound proofBound hproofBound preRounds challengeSpends
    hpreRounds hchallengeSpends adv hadv
  unfold zkAfterPi0Word
  have := Com.openSample_ppt
  refine IsOraclePPTOn.bind_with (middle := encBits) (by fun_prop) ?_
  refine IsOraclePPTOn.bind_with (middle := encBits) (by fun_prop) ?_
  refine IsOraclePPTOn.bind_with
    (isOraclePPTOn_queryProofWord hproofBound (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop)) ?_
  refine (isOraclePPTOn_optionBranch ([] : List Bool)
    (opt := fun t : ((WordZKPi0Ctx × List Bool) × List Bool) × Option (List Bool) => t.2)
    (onNone := fun _ => pure false)
    (onSome := fun t pi1 =>
      let q := t.1
      let c1 := Com.eval q.1.1.n q.1.1.ck (encCommitMsg ⟨q.1.2, q.1.1.ctx, q.1.1.t1⟩) q.2
      zkAfterPi1Word Com nfGen tag S bound proofBound preRounds challengeSpends adv
        ⟨q.1.1.n, q.1.1.ck, q.1.1.b, q.1.1.pk, q.1.1.ctx, q.1.1.t0, q.1.1.t1, q.1.1.st,
          q.1.1.nf0, q.1.1.r0, q.1.1.c0, q.1.1.pi0, q.1.2, q.2, c1, pi1⟩)
    (by fun_prop) (by fun_prop) (hpi1.preprocess (by fun_prop))).congr
      fun t _ _ _ => by cases t.2 <;> rfl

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
    IsOraclePPTOn (encProd encParamInput encBool) encBool (fun p =>
      zkInnerWord Com nfGen tag S bound proofBound preRounds challengeSpends adv
        p.1.1 p.1.2 p.2) := by
  have hpi0 := isOraclePPTOn_zkAfterPi0Word Com nfGen hnfGen tag htag S sigVerifyBound
    hsigVerifyPoly hsigVerifyBound bound hbound proofBound hproofBound preRounds challengeSpends
    hpreRounds hchallengeSpends adv hadv
  unfold zkInnerWord
  have := hadv.init
  have := Com.openSample_ppt
  refine IsOraclePPTOn.bind_with (middle := encBits) (by fun_prop) ?_
  refine IsOraclePPTOn.cond (by fun_prop) (by fun_prop) ?_
  refine IsOraclePPTOn.bind_with (middle := encBits) (by fun_prop) ?_
  refine IsOraclePPTOn.bind_with (middle := encBits) (by fun_prop) ?_
  refine IsOraclePPTOn.bind_with
    (isOraclePPTOn_queryProofWord hproofBound (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop)) ?_
  refine (isOraclePPTOn_optionBranch ([] : List Bool)
    (opt := fun t : (((((ℕ × List Bool) × Bool) × List Bool) × List Bool) × List Bool) ×
        Option (List Bool) => t.2)
    (onNone := fun _ => pure false)
    (onSome := fun t pi0 =>
      let s := t.1
      let initOut := initOutputDecoder.decode s.1.1.2
      let c0 := Com.eval s.1.1.1.1.1 s.1.1.1.1.2
        (encCommitMsg ⟨s.1.2, initOut.ctx, initOut.t0⟩) s.2
      zkAfterPi0Word Com nfGen tag S bound proofBound preRounds challengeSpends adv
        ⟨s.1.1.1.1.1, s.1.1.1.1.2, s.1.1.1.2, initOut.pk, initOut.ctx, initOut.t0, initOut.t1,
          initOut.st, s.1.2, s.2, c0, pi0⟩)
    (by fun_prop) (by fun_prop) (hpi0.preprocess (by fun_prop))).congr
      fun t _ _ _ => by cases t.2 <;> rfl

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
  have hinner := isOraclePPTOn_zkInnerWord Com nfGen hnfGen tag htag S sigVerifyBound
    hsigVerifyPoly hsigVerifyBound bound hbound proofBound hproofBound preRounds challengeSpends
    hpreRounds hchallengeSpends adv hadv
  have := isPPTOn_uniform_bool encParamInput
  unfold zkDistinguisherWord
  fun_prop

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
