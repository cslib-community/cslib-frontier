/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.UnlinkabilityPolyTime.Encoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Probabilistic.Adaptive
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.RealizePPT

/-!
# Simulator loops and post-commitment resumption for `unlinkHidingReductionWord`

Defines and certifies the unified word-level simulator pre-challenge and challenge spend loops
(`isChal = false` for pre-challenge, `isChal = true` for challenge) together with post-commitment
continuation resumption (`resumeAfterComWord`), and exports the shared loop state, step, and
size-bound interface consumed by `HidingReduction`.
-/

public section

namespace Cslib.Crypto.AnonymousToken.Unlinkability

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

section SimLoops

/-! ### 1. Unified simulator loop states, arguments, and step -/

/-- Unified word-level simulator loop state for both pre-challenge (`isChal = false`) and
challenge-spend (`isChal = true`) phases. In pre-challenge mode `note0` and `note1` track client `0`
and client `1` notes and `round = i`; in challenge mode `note0` tracks the active challenge note,
`note1` tracks `⟨[], balOther, refOther⟩` on the opposite branch, and `round = j`. -/
structure WordSimLoopState where
  /-- Issuer public signature verification key `pk`. -/
  pk : List Bool
  /-- Context `ctx`. -/
  ctx : List Bool
  /-- Client `0` simulated note (pre-challenge) or active challenge note (challenge phase). -/
  note0 : SimNote (List Bool)
  /-- Client `1` simulated note (pre-challenge) or opposite-branch `(balOther, refOther)` pair
  with empty nullifier (challenge phase). -/
  note1 : SimNote (List Bool)
  /-- Adversary state word `st`. -/
  st : List Bool
  /-- Zero-based round index (`i` in pre-challenge, `j` in challenge; unary). -/
  round : ℕ

/-- Word encoding of `WordSimLoopState`. -/
enc_structure encWordSimLoopState : WordSimLoopState where
  pk : encBits, ctx : encBits, note0 : encSimNote, note1 : encSimNote, st : encBits,
  round : encUnary

attribute [fun_prop] encWordSimLoopState_pk_polyTime encWordSimLoopState_ctx_polyTime
  encWordSimLoopState_note0_polyTime encWordSimLoopState_note1_polyTime
  encWordSimLoopState_st_polyTime encWordSimLoopState_round_polyTime
  encWordSimLoopState_mk_polyTime

/-- Captured inputs for the unified word-level simulator pre-challenge and challenge loops. -/
structure WordSimLoopArgs where
  /-- Security parameter `n` (unary). -/
  n : ℕ
  /-- Commitment key `ck`. -/
  ck : List Bool
  /-- Sampled dummy nullifier `dummyNf`. -/
  dummyNf : List Bool
  /-- Challenge bit `b` (used when transitioning from pre-challenge to challenge phase). -/
  b : Bool
  /-- Commitment replacement cutoff slot `cutoff` (unary). -/
  cutoff : ℕ
  /-- Remaining iterations `rem` (unary). -/
  rem : ℕ
  /-- Initial simulator loop state. -/
  init : WordSimLoopState

/-- Word encoding of `WordSimLoopArgs`. -/
enc_structure encWordSimLoopArgs : WordSimLoopArgs where
  n : encUnary, ck : encBits, dummyNf : encBits, b : encBool, cutoff : encUnary, rem : encUnary,
  init : encWordSimLoopState

attribute [fun_prop] encWordSimLoopArgs_n_polyTime encWordSimLoopArgs_ck_polyTime
  encWordSimLoopArgs_dummyNf_polyTime encWordSimLoopArgs_b_polyTime
  encWordSimLoopArgs_cutoff_polyTime encWordSimLoopArgs_rem_polyTime
  encWordSimLoopArgs_init_polyTime encWordSimLoopArgs_mk_polyTime

/-- Transition from the end of the pre-challenge phase to round zero of the challenge phase,
selecting the active note with `a.b` and recording the opposite note's `(bal, ref)` in `note1`. -/
@[expose] def WordSimLoopArgs.toChalArgs (a : WordSimLoopArgs) (remaining : ℕ)
    (s : WordSimLoopState) : WordSimLoopArgs :=
  let active := if a.b then s.note1 else s.note0
  let other := if a.b then s.note0 else s.note1
  { n := a.n, ck := a.ck, dummyNf := a.dummyNf, b := false, cutoff := a.cutoff, rem := remaining,
    init := ⟨s.pk, s.ctx, active, ⟨[], other.bal, other.ref⟩, s.st, 0⟩ }

/-- Context passed into `simLoopStepAfterOpen` after sampling `nfPrime` and `rPrime`. -/
structure WordSimLoopCtx where
  /-- Loop arguments `(n, ck, dummyNf, b, cutoff, rem, init)`. -/
  args : WordSimLoopArgs
  /-- Active simulator loop state. -/
  state : WordSimLoopState
  /-- Decoded spend choice `(client, debit, st)` (with `client = false` in challenge mode). -/
  choice : PreSpendChoice (List Bool)
  /-- Sampled fresh nullifier `nfPrime`. -/
  nfPrime : List Bool
  /-- Sampled commitment opening randomness `rPrime`. -/
  rPrime : List Bool

/-- Word encoding of `WordSimLoopCtx`. -/
enc_structure encWordSimLoopCtx : WordSimLoopCtx where
  args : encWordSimLoopArgs, state : encWordSimLoopState, choice : encPreSpendChoice,
  nfPrime : encBits, rPrime : encBits

attribute [fun_prop] encWordSimLoopCtx_args_polyTime encWordSimLoopCtx_state_polyTime
  encWordSimLoopCtx_choice_polyTime encWordSimLoopCtx_nfPrime_polyTime
  encWordSimLoopCtx_rPrime_polyTime encWordSimLoopCtx_mk_polyTime

/-- Unified tail step of the simulator spend loop after sampling `nfPrime` and `rPrime`
(`isChal = false` for pre-challenge, `isChal = true` for challenge). -/
@[expose] noncomputable def simLoopStepAfterOpen (isChal : Bool) (preRounds : ℕ → ℕ)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (adv : WordUnlinkAdversary) (c : WordSimLoopCtx) : ProbComp (Option WordSimLoopState) := do
  let a := c.args
  let s := c.state
  let choice := c.choice
  let sel1 := !isChal && choice.client
  let noteSel := if sel1 then s.note1 else s.note0
  let tPrime := noteSel.bal + noteSel.ref - choice.debit
  let idx := 2 + (if isChal then preRounds a.n else 0) + s.round
  let msg : CommitMsg (List Bool) (List Bool) :=
    if idx < a.cutoff then ⟨a.dummyNf, s.ctx, 0⟩ else ⟨c.nfPrime, s.ctx, tPrime⟩
  let cPrime := Com.eval a.n a.ck (encCommitMsg msg) c.rPrime
  let stmtWord := encProofStatement
    (.spend ⟨s.pk, s.ctx, noteSel.nf, choice.debit, cPrime⟩)
  let pi ← sys.simulate a.n a.ck stmtWord
  let finComp :=
    if isChal then
      adv.finalizeChallenge a.n s.round choice.st noteSel.nf choice.debit cPrime pi
    else
      adv.finalizePre a.n s.round choice.st noteSel.nf choice.debit cPrime pi
  let rawResp ← finComp
  let resp := spendRespDecoder.decode rawResp
  if !(resp.refund < bound a.n && S.verify s.pk (tag a.n cPrime resp.refund) resp.sig) then
    return none
  else
    let noteUpdated : SimNote (List Bool) := ⟨c.nfPrime, tPrime, resp.refund⟩
    let note0' := if sel1 then s.note0 else noteUpdated
    let note1' :=
      if isChal then
        ⟨[], s.note1.bal + s.note1.ref - choice.debit, resp.refund⟩
      else if choice.client then noteUpdated else s.note1
    return some {
      pk := s.pk, ctx := s.ctx, note0 := note0', note1 := note1',
      st := resp.st, round := s.round + 1
    }

private theorem mem_support_simLoopStepAfterOpen_some (isChal : Bool) (preRounds : ℕ → ℕ)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (adv : WordUnlinkAdversary) (c : WordSimLoopCtx) (nextSt : WordSimLoopState)
    (hmem : some nextSt ∈ (ProbComp.eval
      (simLoopStepAfterOpen isChal preRounds Com tag S bound sys adv c)).support) :
    let sel1 := !isChal && c.choice.client
    let noteSel := if sel1 then c.state.note1 else c.state.note0
    let tPrime := noteSel.bal + noteSel.ref - c.choice.debit
    let idx := 2 + (if isChal then preRounds c.args.n else 0) + c.state.round
    let cPrime := Com.eval c.args.n c.args.ck (encCommitMsg
      (if idx < c.args.cutoff then ⟨c.args.dummyNf, c.state.ctx, 0⟩
      else ⟨c.nfPrime, c.state.ctx, tPrime⟩)) c.rPrime
    ∃ pi rawResp,
      pi ∈ (ProbComp.eval (sys.simulate c.args.n c.args.ck (encProofStatement
        (.spend ⟨c.state.pk, c.state.ctx, noteSel.nf, c.choice.debit, cPrime⟩)))).support ∧
      rawResp ∈ (ProbComp.eval (if isChal then
          adv.finalizeChallenge c.args.n c.state.round c.choice.st noteSel.nf c.choice.debit
            cPrime pi
        else
          adv.finalizePre c.args.n c.state.round c.choice.st noteSel.nf c.choice.debit
            cPrime pi)).support ∧
      (spendRespDecoder.decode rawResp).refund < bound c.args.n ∧
      nextSt = {
        pk := c.state.pk
        ctx := c.state.ctx
        note0 := if sel1 then c.state.note0
          else ⟨c.nfPrime, tPrime, (spendRespDecoder.decode rawResp).refund⟩
        note1 := if isChal then
            ⟨[], c.state.note1.bal + c.state.note1.ref - c.choice.debit,
              (spendRespDecoder.decode rawResp).refund⟩
          else if c.choice.client then
            ⟨c.nfPrime, tPrime, (spendRespDecoder.decode rawResp).refund⟩
          else c.state.note1
        st := (spendRespDecoder.decode rawResp).st
        round := c.state.round + 1
      } := by
  intro sel1 noteSel tPrime idx cPrime
  simp only [simLoopStepAfterOpen, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hmem
  rcases hmem with ⟨pi, hpi, rawResp, hraw, hres⟩
  cases hok : (spendRespDecoder.decode rawResp).refund < bound c.args.n &&
      S.verify c.state.pk (tag c.args.n cPrime (spendRespDecoder.decode rawResp).refund)
        (spendRespDecoder.decode rawResp).sig
  · simp only [cPrime, idx, tPrime, noteSel, sel1] at hok hres
    simp only [hok, Bool.not_false, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff,
      reduceCtorEq] at hres
  · simp only [cPrime, idx, tPrime, noteSel, sel1] at hok hpi hraw hres ⊢
    simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
      PMF.mem_support_pure_iff, Option.some.injEq] at hres
    exact ⟨pi, rawResp, hpi, hraw, of_decide_eq_true ((Bool.and_eq_true _ _).mp hok).1, hres⟩

/-- `simLoopStepAfterOpen` is uniform strict PPT for both pre-challenge and challenge modes. -/
theorem isPPTOn_simLoopStepAfterOpen (isChal : Bool) (preRounds : ℕ → ℕ)
    (hpreRounds : ComputableInPolyTime preRounds encUnary encUnary)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      encSecParamKeyBound encBits)
    (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (sys : WordProverSystem) (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    IsPPTOn encWordSimLoopCtx (encSilentOption encWordSimLoopState)
      (simLoopStepAfterOpen isChal preRounds Com tag S bound sys adv) := by
  cases isChal <;> realize_ppt [simLoopStepAfterOpen]

/-- One step body of the unified simulator loop on active state `s`. -/
private noncomputable def simLoopStepBody (isChal : Bool) (preRounds : ℕ → ℕ)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (a : WordSimLoopArgs) (s : WordSimLoopState) : ProbComp (Option WordSimLoopState) := do
  let chooseComp :=
    if isChal then adv.chooseChallenge a.n s.round s.st
    else adv.choosePre a.n s.round s.st
  let rawChoice ← chooseComp
  let choice : PreSpendChoice (List Bool) :=
    if isChal then
      let c := challengeChoiceDecoder.decode rawChoice
      ⟨false, c.debit, c.st⟩
    else
      preSpendChoiceDecoder.decode rawChoice
  let noteSel := if !isChal && choice.client then s.note1 else s.note0
  let ok := spendAdmissible (bound a.n) noteSel.bal noteSel.ref choice.debit &&
    (!isChal || spendAdmissible (bound a.n) s.note1.bal s.note1.ref choice.debit)
  if !ok then
    return none
  else
    let nfPrime ← nfGen a.n
    let rPrime ← Com.openSample a.n
    simLoopStepAfterOpen isChal preRounds Com tag S bound sys adv ⟨a, s, choice, nfPrime, rPrime⟩

private theorem isPPTOn_simLoopStepBody (isChal : Bool) (preRounds : ℕ → ℕ)
    (hpreRounds : ComputableInPolyTime preRounds encUnary encUnary)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      encSecParamKeyBound encBits)
    (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (sys : WordProverSystem) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    IsPPTOn (encProd encWordSimLoopArgs encWordSimLoopState) (encSilentOption encWordSimLoopState)
      (fun p => simLoopStepBody isChal preRounds Com tag S bound sys nfGen adv p.1 p.2) := by
  have hafter := isPPTOn_simLoopStepAfterOpen isChal preRounds hpreRounds Com tag htag S bound
    hbound sys adv hadv
  cases isChal <;> realize_ppt [simLoopStepBody]

/-- Iteration step of the unified simulator loop on `Option WordSimLoopState`. -/
private noncomputable def simLoopStepWord (isChal : Bool) (preRounds : ℕ → ℕ)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (a : WordSimLoopArgs) : Option WordSimLoopState → ProbComp (Option WordSimLoopState)
  | none => return none
  | some s => simLoopStepBody isChal preRounds Com tag S bound sys nfGen adv a s

private theorem isPPTOn_simLoopStepWord (isChal : Bool) (preRounds : ℕ → ℕ)
    (hpreRounds : ComputableInPolyTime preRounds encUnary encUnary)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      encSecParamKeyBound encBits)
    (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (sys : WordProverSystem) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    IsPPTOn (encProd encWordSimLoopArgs (encSilentOption encWordSimLoopState))
      (encSilentOption encWordSimLoopState)
      (fun p => simLoopStepWord isChal preRounds Com tag S bound sys nfGen adv p.1 p.2) := by
  have hbody := isPPTOn_simLoopStepBody isChal preRounds hpreRounds Com tag htag S bound hbound
    sys nfGen hnfGen adv hadv
  unfold simLoopStepWord
  option_match_to_elim
  fun_prop

/-- Run the unified simulator loop for `a.rem` steps and hand any surviving final state to
`finish`. -/
private noncomputable def runSimLoopWord (isChal : Bool) (preRounds : ℕ → ℕ)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (finish : WordSimLoopArgs → WordSimLoopState → ProbComp Bool)
    (a : WordSimLoopArgs) : ProbComp Bool := do
  let res? ← OracleComp.iterate a.rem
    (simLoopStepWord isChal preRounds Com tag S bound sys nfGen adv a) (some a.init)
  match res? with
  | none => return false
  | some s => finish a s

/-- Standalone word-level simulator challenge loop matching `challengeLoopSim`. -/
private noncomputable def runSimChalLoopWord (preRounds : ℕ → ℕ)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (a : WordSimLoopArgs) : ProbComp Bool :=
  runSimLoopWord true preRounds Com tag S bound sys nfGen adv (fun a s => adv.guess a.n s.st) a

/-- Standalone word-level simulator pre-challenge loop followed by `runSimChalLoopWord`. -/
private noncomputable def runSimPreLoopWord
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool))
    (preRounds challengeSpends : ℕ → ℕ) (adv : WordUnlinkAdversary)
    (a : WordSimLoopArgs) : ProbComp Bool :=
  runSimLoopWord false preRounds Com tag S bound sys nfGen adv
    (fun a s => runSimChalLoopWord preRounds Com tag S bound sys nfGen adv
      (a.toChalArgs (challengeSpends a.n) s)) a

/-! ### 2. Spend-step length bounds and loop invariant -/

private theorem length_encCommitMsg_ite_le {dummyNf nfPrime ctx : List Bool}
    {ctxLen nfCap bndBitsL tPrime : ℕ} (p : Prop) [Decidable p]
    (hctx : ctx.length = ctxLen) (hdn : dummyNf.length ≤ nfCap)
    (hnfP : nfPrime.length ≤ nfCap) (htP : (encNat tPrime).length ≤ bndBitsL) :
    (encCommitMsg (if p then ⟨dummyNf, ctx, 0⟩ else ⟨nfPrime, ctx, tPrime⟩)).length ≤
      2 * nfCap + 2 * ctxLen + bndBitsL + 4 := by
  split_ifs
  · have h1 := length_encCommitMsg_le dummyNf ctx 0
    have h0 : (encNat 0).length ≤ 1 := by simp [encNat_apply]
    omega
  · have h1 := length_encCommitMsg_le nfPrime ctx tPrime
    omega

private def simComMax (ceval deval n ckLen nfCap ctxLen bndBitsL openL : ℕ) : ℕ :=
  ceval * (2 * n + 2 * ckLen + 4 * nfCap + 4 * ctxLen + 2 * bndBitsL + openL + 12) ^ deval

private def simQMax (pkLen ctxLen nfCap bndBitsL comMax : ℕ) : ℕ :=
  2 * pkLen + 2 * ctxLen + 2 * nfCap + 2 * bndBitsL + comMax + 14

private def simPiMax (cpi dpi n ckLen qMax : ℕ) : ℕ :=
  cpi * (2 * n + 2 * ckLen + 2 * qMax + 4) ^ dpi

private def simSpendGrowth (ceval deval cpi dpi cg dg n ckLen pkLen ctxLen roundMax nfCap
    bndBitsL openL : ℕ) : ℕ :=
  let comMax := simComMax ceval deval n ckLen nfCap ctxLen bndBitsL openL
  let qMax := simQMax pkLen ctxLen nfCap bndBitsL comMax
  let piMax := simPiMax cpi dpi n ckLen qMax
  spendStepMax cg dg n roundMax nfCap bndBitsL comMax piMax

private theorem simSpend_choice_bounds
    {cnf dnf cb db cg dg n nfCap bal ref debit roundIdx roundMax idx rem initStLen
      stepMax : ℕ}
    {nfPrime st choiceSt : List Bool} {bound : ℕ → ℕ}
    (hnfPLen_raw : nfPrime.length ≤ cnf * ((encUnary n).length + 1) ^ dnf)
    (hnfL_le : cnf * (n + 1) ^ dnf ≤ nfCap)
    (hbnd_raw : (encNat (bound n)).length ≤ cb * ((encUnary n).length + 1) ^ db)
    (hok : spendAdmissible (bound n) bal ref debit = true)
    (hchg_raw : choiceSt.length ≤ st.length + cg * (n + roundIdx + 1) ^ dg)
    (hround : roundIdx ≤ roundMax) (hidx : idx < rem)
    (hst : st.length ≤ initStLen + idx * stepMax)
    (hstep : cg * (n + roundMax + 1) ^ dg ≤ stepMax) :
    nfPrime.length ≤ nfCap ∧
    (encNat (bal + ref - debit)).length ≤ cb * (n + 1) ^ db ∧
    (encNat debit).length ≤ cb * (n + 1) ^ db ∧
    choiceSt.length ≤ initStLen + rem * stepMax := by
  simp only [encUnary_apply, List.length_replicate] at hnfPLen_raw hbnd_raw
  simp only [spendAdmissible, decide_eq_true_eq] at hok
  have hchg' : choiceSt.length ≤ st.length + stepMax :=
    (hchg_raw.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left cg (Nat.pow_le_pow_left (by omega) dg)) _)).trans
      (Nat.add_le_add_left hstep _)
  have hrem : (idx + 1) * stepMax ≤ rem * stepMax := Nat.mul_le_mul_right _ hidx
  have hst' : choiceSt.length ≤ initStLen + rem * stepMax := by
    calc choiceSt.length
        ≤ initStLen + idx * stepMax + stepMax := by omega
      _ = initStLen + (idx + 1) * stepMax := by rw [Nat.succ_mul]; omega
      _ ≤ initStLen + rem * stepMax := Nat.add_le_add_left hrem _
  exact ⟨hnfPLen_raw.trans hnfL_le, (length_encNat_mono hok.2.2.le).trans hbnd_raw,
    (length_encNat_mono hok.1.le).trans hbnd_raw, hst'⟩

private theorem simStep_iteCommit_bounds
    {copen dopen cb db ceval deval cpi dpi cg dg n ckLen pkLen ctxLen nfCap openL
      roundMax idx initStLen roundIdx debit refund tPrime : ℕ}
    {ck pk ctx nf dummyNf nfPrime rPrime pi choiceSt respSt st : List Bool}
    {Com : WordOpeningCommitment} {bound : ℕ → ℕ}
    (p : Prop) [Decidable p]
    (hrP_raw : rPrime.length ≤ copen * ((encUnary n).length + 1) ^ dopen)
    (hopen_le : copen * (n + 1) ^ dopen ≤ openL)
    (hbnd_raw : (encNat (bound n)).length ≤ cb * ((encUnary n).length + 1) ^ db)
    (href_lt : refund < bound n)
    (hdn : dummyNf.length ≤ nfCap) (hnfP : nfPrime.length ≤ nfCap)
    (htP : (encNat tPrime).length ≤ cb * (n + 1) ^ db)
    (hdeb : (encNat debit).length ≤ cb * (n + 1) ^ db)
    (hck : ck.length = ckLen) (hpk : pk.length = pkLen) (hctx : ctx.length = ctxLen)
    (hnf : nf.length ≤ nfCap) (hround : roundIdx ≤ roundMax)
    (hst : st.length ≤ initStLen + idx *
      simSpendGrowth ceval deval cpi dpi cg dg n ckLen pkLen ctxLen roundMax nfCap
        (cb * (n + 1) ^ db) openL)
    (hevalBound :
      (Com.eval n ck (encCommitMsg (if p then ⟨dummyNf, ctx, 0⟩
        else ⟨nfPrime, ctx, tPrime⟩)) rPrime).length ≤
      ceval * ((encProd encUnary (encProd encBits (encProd encBits encBits))
        (n, ck, encCommitMsg (if p then ⟨dummyNf, ctx, 0⟩ else ⟨nfPrime, ctx, tPrime⟩),
          rPrime)).length + 1) ^ deval)
    (hpiBound : pi.length ≤
      cpi * ((encProd encUnary (encProd encBits encBits)
        (n, ck, encProofStatement (.spend ⟨pk, ctx, nf, debit,
          Com.eval n ck (encCommitMsg (if p then ⟨dummyNf, ctx, 0⟩
            else ⟨nfPrime, ctx, tPrime⟩)) rPrime⟩))).length + 1) ^ dpi)
    (hchg : choiceSt.length ≤ st.length + cg * (n + roundIdx + 1) ^ dg)
    (hfin : respSt.length ≤ choiceSt.length +
      cg * (n + roundIdx + nf.length + (encNat debit).length +
        (Com.eval n ck (encCommitMsg (if p then ⟨dummyNf, ctx, 0⟩
          else ⟨nfPrime, ctx, tPrime⟩)) rPrime).length + pi.length + 1) ^ dg) :
    (encNat refund).length ≤ cb * (n + 1) ^ db ∧
    respSt.length ≤ initStLen + (idx + 1) *
      simSpendGrowth ceval deval cpi dpi cg dg n ckLen pkLen ctxLen roundMax nfCap
        (cb * (n + 1) ^ db) openL := by
  simp only [encUnary_apply, List.length_replicate] at hrP_raw hbnd_raw
  let bndBitsL := cb * (n + 1) ^ db
  let mPrime := encCommitMsg (if p then ⟨dummyNf, ctx, 0⟩ else ⟨nfPrime, ctx, tPrime⟩)
  let cPrime := Com.eval n ck mPrime rPrime
  let comMax := simComMax ceval deval n ckLen nfCap ctxLen bndBitsL openL
  let qMax := simQMax pkLen ctxLen nfCap bndBitsL comMax
  let piMax := simPiMax cpi dpi n ckLen qMax
  let stepMax := spendStepMax cg dg n roundMax nfCap bndBitsL comMax piMax
  have hrP_len := hrP_raw.trans hopen_le
  have hmLen := length_encCommitMsg_ite_le p hctx hdn hnfP htP
  have hcPrime : cPrime.length ≤ comMax := hevalBound.trans (Nat.mul_le_mul_left ceval
    (Nat.pow_le_pow_left (by dsimp only [mPrime, bndBitsL] at hmLen ⊢; enc_len) deval))
  have hstmt : (encProofStatement (.spend ⟨pk, ctx, nf, debit, cPrime⟩)).length ≤ qMax := by
    enc_len [encProofStatement, encOfEquiv_apply, proofStatementEquivSum, Equiv.coe_fn_mk,
      encSpendStmt_apply, qMax, simQMax]
  have hpi : pi.length ≤ piMax := hpiBound.trans (Nat.mul_le_mul_left cpi
    (Nat.pow_le_pow_left (by dsimp only [cPrime, mPrime] at hstmt ⊢; enc_len) dpi))
  have hchgLe : choiceSt.length ≤ st.length + cg * (n + roundMax + 1) ^ dg :=
    hchg.trans (Nat.add_le_add_left (Nat.mul_le_mul_left cg (Nat.pow_le_pow_left (by omega) dg)) _)
  have hfinLe : respSt.length ≤ choiceSt.length +
      cg * (n + roundMax + nfCap + bndBitsL + comMax + piMax + 1) ^ dg :=
    hfin.trans (Nat.add_le_add_left (Nat.mul_le_mul_left cg (Nat.pow_le_pow_left
      (by dsimp only [cPrime, mPrime, bndBitsL] at hcPrime ⊢; omega) dg)) _)
  refine ⟨(length_encNat_mono href_lt.le).trans hbnd_raw, ?_⟩
  calc respSt.length ≤ st.length + stepMax := by dsimp only [stepMax, spendStepMax]; omega
    _ ≤ (initStLen + idx * stepMax) + stepMax := Nat.add_le_add_right hst _
    _ = initStLen + (idx + 1) * stepMax := by ring

/-- Componentwise length bounds on a simulated note `(nf, bal, ref)`. -/
@[expose] def simNoteWithin (nfCap balCap refCap : ℕ) (note : SimNote (List Bool)) : Prop :=
  note.nf.length ≤ nfCap ∧ (encNat note.bal).length ≤ balCap ∧ (encNat note.ref).length ≤ refCap

/-- Encoded bit-length bound for a `SimNote` satisfying `simNoteWithin`. -/
theorem length_encSimNote_le {nfCap balCap refCap : ℕ} {note : SimNote (List Bool)}
    (hnote : simNoteWithin nfCap balCap refCap note) :
    (encSimNote note).length ≤ 2 * nfCap + 2 * balCap + refCap + 2 := by
  obtain ⟨hnf, hbal, href⟩ := hnote
  enc_len [encSimNote_apply]

/-- Unary polynomial-time size bounds on note fields and per-spend adversary state growth. -/
structure SimLoopBounds {A : Type} (input : A ↪ List Bool) where
  /-- Cap on nullifier bit-length. -/
  nf : A → ℕ
  /-- Cap on binary-encoded note balance length. -/
  bal : A → ℕ
  /-- Cap on binary-encoded note refund length. -/
  ref : A → ℕ
  /-- Additive per-round adversary state-word growth cap. -/
  step : A → ℕ
  /-- Polynomial-time computability of `nf` in unary. -/
  nf_poly : ComputableInPolyTime nf input encUnary
  /-- Polynomial-time computability of `bal` in unary. -/
  bal_poly : ComputableInPolyTime bal input encUnary
  /-- Polynomial-time computability of `ref` in unary. -/
  ref_poly : ComputableInPolyTime ref input encUnary
  /-- Polynomial-time computability of `step` in unary. -/
  step_poly : ComputableInPolyTime step input encUnary

attribute [fun_prop] SimLoopBounds.nf_poly SimLoopBounds.bal_poly
  SimLoopBounds.ref_poly SimLoopBounds.step_poly

/-- Encoded `SimNote` size cap derived from `SimLoopBounds`. -/
@[expose] def SimLoopBounds.noteSize {A : Type} {input : A ↪ List Bool}
    (caps : SimLoopBounds input) (a : A) : ℕ :=
  2 * caps.nf a + 2 * caps.bal a + caps.ref a + 2

private def simLoopNfCap (cnf dnf : ℕ) (a : WordSimLoopArgs) : ℕ :=
  max (max (max a.init.note0.nf.length a.init.note1.nf.length) a.dummyNf.length)
    (cnf * (a.n + 1) ^ dnf)

private def simLoopBalCap (cb db : ℕ) (a : WordSimLoopArgs) : ℕ :=
  max (max (encNat a.init.note0.bal).length (encNat a.init.note1.bal).length)
    (cb * (a.n + 1) ^ db)

private def simLoopRefCap (cb db : ℕ) (a : WordSimLoopArgs) : ℕ :=
  max (max (encNat a.init.note0.ref).length (encNat a.init.note1.ref).length)
    (cb * (a.n + 1) ^ db)

private def simLoopBounds (cnf dnf copen dopen cb db ceval deval cpi dpi cg dg : ℕ) :
    SimLoopBounds encWordSimLoopArgs where
  nf := simLoopNfCap cnf dnf
  nf_poly := by unfold simLoopNfCap; fun_prop
  bal := simLoopBalCap cb db
  bal_poly := by unfold simLoopBalCap; fun_prop
  ref := simLoopRefCap cb db
  ref_poly := by unfold simLoopRefCap; fun_prop
  step := fun a => simSpendGrowth ceval deval cpi dpi cg dg a.n a.ck.length a.init.pk.length
    a.init.ctx.length (a.init.round + a.rem) (simLoopNfCap cnf dnf a)
    (cb * (a.n + 1) ^ db) (copen * (a.n + 1) ^ dopen)
  step_poly := by
    unfold simSpendGrowth simLoopNfCap spendStepMax simPiMax simQMax simComMax
    fun_prop

/-- Inductive loop invariant on `WordSimLoopState` after `idx` iterations. -/
@[expose] def simLoopWithin (caps : SimLoopBounds encWordSimLoopArgs) (a : WordSimLoopArgs)
    (idx : ℕ) (s : WordSimLoopState) : Prop :=
  s.pk = a.init.pk ∧ s.ctx = a.init.ctx ∧ s.round = a.init.round + idx ∧
    simNoteWithin (caps.nf a) (caps.bal a) (caps.ref a) s.note0 ∧
    simNoteWithin (caps.nf a) (caps.bal a) (caps.ref a) s.note1 ∧
    s.st.length ≤ a.init.st.length + idx * caps.step a

/-- Uniform unary bit-length cap on any `WordSimLoopState` satisfying `simLoopWithin`. -/
@[expose] def simLoopStateSize (caps : SimLoopBounds encWordSimLoopArgs)
    (a : WordSimLoopArgs) : ℕ :=
  2 * a.init.pk.length + 2 * a.init.ctx.length + 4 * caps.noteSize a +
    2 * (a.init.st.length + a.rem * caps.step a) + (a.init.round + a.rem) + 5

/-- Every state satisfying `simLoopWithin` for `idx ≤ a.rem` has encoded length bounded by
`simLoopStateSize`. -/
theorem simLoopWithin_length {caps : SimLoopBounds encWordSimLoopArgs} {idx : ℕ}
    {a : WordSimLoopArgs} {s : WordSimLoopState} (hidx : idx ≤ a.rem)
    (hs : simLoopWithin caps a idx s) :
    (encWordSimLoopState s).length ≤ simLoopStateSize caps a := by
  rcases hs with ⟨hpk, hctx, hround, hn0, hn1, hst⟩
  have hsn0 : (encSimNote s.note0).length ≤ caps.noteSize a := length_encSimNote_le hn0
  have hsn1 : (encSimNote s.note1).length ≤ caps.noteSize a := length_encSimNote_le hn1
  have hr' : s.round ≤ a.init.round + a.rem := by omega
  have hst' : s.st.length ≤ a.init.st.length + a.rem * caps.step a :=
    hst.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hidx) _)
  enc_len [encWordSimLoopState_apply, simLoopStateSize, hpk, hctx]

/-- Unified polynomial-time size bounds preserved by every spend step in both pre-challenge
(`isChal = false`) and challenge (`isChal = true`) simulator loops. -/
theorem exists_simLoopSpendBounds (isChal : Bool) (preRounds : ℕ → ℕ)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (hbound : ComputableInPolyTime bound encUnary encNat)
    (sys : WordProverSystem) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    ∃ caps : SimLoopBounds encWordSimLoopArgs, ∀ a,
      a.dummyNf.length ≤ caps.nf a ∧ simLoopWithin caps a 0 a.init ∧
      ∀ (idx : ℕ) (s : WordSimLoopState), idx < a.rem → simLoopWithin caps a idx s →
        ∀ choiceWord ∈ (ProbComp.eval (if isChal then adv.chooseChallenge a.n s.round s.st
          else adv.choosePre a.n s.round s.st)).support,
        let choice : PreSpendChoice (List Bool) :=
          if isChal then
            let c := challengeChoiceDecoder.decode choiceWord
            ⟨false, c.debit, c.st⟩
          else
            preSpendChoiceDecoder.decode choiceWord
        let noteSel := if !isChal && choice.client then s.note1 else s.note0
        (spendAdmissible (bound a.n) noteSel.bal noteSel.ref choice.debit &&
          (!isChal || spendAdmissible (bound a.n) s.note1.bal s.note1.ref choice.debit)) = true →
        ∀ nfPrime ∈ (ProbComp.eval (nfGen a.n)).support,
          nfPrime.length ≤ caps.nf a ∧
          (encNat (noteSel.bal + noteSel.ref - choice.debit)).length ≤ caps.bal a ∧
          (encNat choice.debit).length ≤ caps.bal a ∧
          choice.st.length ≤ a.init.st.length + a.rem * caps.step a ∧
          ∀ rPrime ∈ (ProbComp.eval (Com.openSample a.n)).support, ∀ nextSt,
            some nextSt ∈ (ProbComp.eval
              (simLoopStepAfterOpen isChal preRounds Com tag S bound sys adv
                ⟨a, s, choice, nfPrime, rPrime⟩)).support →
            simLoopWithin caps a (idx + 1) nextSt := by
  obtain ⟨cnf, dnf, hnfLen⟩ := hnfGen.length_le
  obtain ⟨copen, dopen, hopenLen⟩ := Com.openSample_ppt.length_le
  obtain ⟨cb, db, hbLen⟩ := hbound.polyBounded_length.exists_le
  obtain ⟨ceval, deval, hevalLen⟩ := Com.eval_polyTime.polyBounded_length.exists_le
  obtain ⟨cpi, dpi, hpiLen⟩ := sys.simulate_ppt.length_le
  obtain ⟨cg, dg, hpreChg, hpreFin, hchalChg, hchalFin⟩ := hadv.exists_state_growth
  let caps := simLoopBounds cnf dnf copen dopen cb db ceval deval cpi dpi cg dg
  refine ⟨caps, fun a => ⟨le_max_of_le_left (le_max_right _ _),
    ⟨rfl, rfl, (Nat.add_zero _).symm,
      ⟨le_max_of_le_left (le_max_of_le_left (le_max_left _ _)),
        le_max_of_le_left (le_max_left _ _), le_max_of_le_left (le_max_left _ _)⟩,
      ⟨le_max_of_le_left (le_max_of_le_left (le_max_right _ _)),
        le_max_of_le_left (le_max_right _ _), le_max_of_le_left (le_max_right _ _)⟩,
      by simp⟩, ?_⟩⟩
  intro idx s hidx ⟨hpk, hctx, hround, hn0, hn1, hst⟩ choiceWord hchW choice noteSel hguard
    nfPrime hnfP
  have hselB : simNoteWithin (caps.nf a) (caps.bal a) (caps.ref a) noteSel :=
    if h : (!isChal && choice.client) = true then by simpa only [noteSel, h, ↓reduceIte] using hn1
    else by simpa only [noteSel, h, Bool.false_eq_true, ↓reduceIte] using hn0
  have hchGrow : choice.st.length ≤ s.st.length + cg * (a.n + s.round + 1) ^ dg := by
    cases isChal <;> first | exact hpreChg _ _ _ _ hchW | exact hchalChg _ _ _ _ hchW
  have hroundLe : s.round ≤ a.init.round + a.rem := by omega
  obtain ⟨hnfPLen, htPLen, hdebLen, hchSt_raw⟩ := simSpend_choice_bounds
    (hnfLen a.n nfPrime hnfP) (le_max_right _ _) (hbLen a.n) ((Bool.and_eq_true _ _).mp hguard).1
    hchGrow hroundLe hidx hst
    (by dsimp only [caps, simLoopBounds, simSpendGrowth, spendStepMax]; omega)
  refine ⟨hnfPLen, htPLen.trans (le_max_right _ _), hdebLen.trans (le_max_right _ _),
    hchSt_raw, fun rPrime hrP nextSt hnext => ?_⟩
  obtain ⟨pi, rawResp, hpi, hraw, hrefNew, rfl⟩ :=
    mem_support_simLoopStepAfterOpen_some isChal preRounds Com tag S bound sys adv _ _ hnext
  let mPrime := encCommitMsg
    (if 2 + (if isChal then preRounds a.n else 0) + s.round < a.cutoff then ⟨a.dummyNf, s.ctx, 0⟩
    else ⟨nfPrime, s.ctx, noteSel.bal + noteSel.ref - choice.debit⟩)
  obtain ⟨href_raw, hstNext⟩ := simStep_iteCommit_bounds
    (2 + (if isChal then preRounds a.n else 0) + s.round < a.cutoff)
    (hopenLen a.n rPrime hrP) le_rfl (hbLen a.n) hrefNew
    (le_max_of_le_left (le_max_right _ _)) hnfPLen htPLen hdebLen
    rfl (congrArg List.length hpk) (congrArg List.length hctx) hselB.1 hroundLe hst
    (hevalLen (a.n, a.ck, mPrime, rPrime)) (hpiLen _ pi hpi) hchGrow
    (by cases isChal <;> first | exact hpreFin _ _ _ _ _ _ _ _ hraw
                               | exact hchalFin _ _ _ _ _ _ _ _ hraw)
  have hnewB : simNoteWithin (caps.nf a) (caps.bal a) (caps.ref a)
      ⟨nfPrime, noteSel.bal + noteSel.ref - choice.debit,
        (spendRespDecoder.decode rawResp).refund⟩ :=
    ⟨hnfPLen, htPLen.trans (le_max_right _ _), href_raw.trans (le_max_right _ _)⟩
  refine ⟨hpk, hctx, by rw [hround, Nat.add_assoc], ?_, ?_, hstNext⟩
  · exact if hsel : (!isChal && choice.client) = true then
      by simpa only [hsel, ↓reduceIte] using hn0
    else by simpa only [hsel, Bool.false_eq_true, ↓reduceIte, noteSel] using hnewB
  · cases isChal
    · exact if hcl : choice.client = true then by
        simpa only [hcl, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte, noteSel]
          using hnewB
      else by simpa only [hcl, Bool.false_eq_true, ↓reduceIte] using hn1
    · simp only [Bool.not_true, Bool.false_or, spendAdmissible, Bool.and_eq_true,
        decide_eq_true_eq] at hguard
      exact ⟨Nat.zero_le _, ((length_encNat_mono hguard.2.2.2.le).trans
        (by simpa only [encUnary_apply, List.length_replicate] using hbLen a.n)).trans
        (le_max_right _ _), href_raw.trans (le_max_right _ _)⟩

/-! ### 3. PPT certification and exact law equivalence for the unified simulator loop -/

private theorem isPPTOn_runSimLoopWord (isChal : Bool) (preRounds : ℕ → ℕ)
    (hpreRounds : ComputableInPolyTime preRounds encUnary encUnary)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      encSecParamKeyBound encBits)
    (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (sys : WordProverSystem) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT)
    (finish : WordSimLoopArgs → WordSimLoopState → ProbComp Bool)
    (hfinish : IsPPTOn (encProd encWordSimLoopArgs encWordSimLoopState) encBool
      (fun p => finish p.1 p.2)) :
    IsPPTOn encWordSimLoopArgs encBool
      (runSimLoopWord isChal preRounds Com tag S bound sys nfGen adv finish) := by
  obtain ⟨caps, hcaps⟩ :=
    exists_simLoopSpendBounds isChal preRounds Com tag S bound hbound sys nfGen hnfGen adv hadv
  let stateSize (a : WordSimLoopArgs) := simLoopStateSize caps a + 1
  let inv : WordSimLoopArgs → ℕ → Option WordSimLoopState → Prop := fun a idx s? =>
    Option.elim s? True (simLoopWithin caps a idx)
  have hstep := isPPTOn_simLoopStepWord isChal preRounds hpreRounds Com tag htag S bound hbound
    sys nfGen hnfGen adv hadv
  have hpres : ∀ a idx st? (_ : idx < a.rem) (_ : inv a idx st?) next,
      next ∈ (ProbComp.eval
        (simLoopStepWord isChal preRounds Com tag S bound sys nfGen adv a st?)).support →
      inv a (idx + 1) next := by
    rintro a idx (_ | s) hi hs (_ | nextSt) hnext
    · trivial
    · simp only [simLoopStepWord, ProbComp.eval_pure, PMF.mem_support_pure_iff, reduceCtorEq]
        at hnext
    · trivial
    · simp only [simLoopStepWord, simLoopStepBody, ProbComp.eval_bind,
        PMF.mem_support_bind_iff] at hnext
      rcases hnext with ⟨rawChoice, hrawChoice, hrest⟩
      let choice : PreSpendChoice (List Bool) :=
        if isChal then
          let c := challengeChoiceDecoder.decode rawChoice
          ⟨false, c.debit, c.st⟩
        else preSpendChoiceDecoder.decode rawChoice
      let noteSel := if !isChal && choice.client then s.note1 else s.note0
      by_cases hadm : spendAdmissible (bound a.n) noteSel.bal noteSel.ref choice.debit &&
          (!isChal || spendAdmissible (bound a.n) s.note1.bal s.note1.ref choice.debit)
      · simp only [hadm, choice, noteSel, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          ProbComp.eval_bind, PMF.mem_support_bind_iff] at hrest
        rcases hrest with ⟨nfPrime, hnfP, rPrime, hrP, hstep⟩
        exact ((hcaps a).2.2 idx s hi hs rawChoice hrawChoice hadm nfPrime hnfP).2.2.2.2
          rPrime hrP nextSt hstep
      · simp only [hadm, choice, noteSel, Bool.not_false, ↓reduceIte, ProbComp.eval_pure,
          PMF.mem_support_pure_iff, reduceCtorEq] at hrest
  have hSizePoly : ComputableInPolyTime stateSize encWordSimLoopArgs encUnary := by
    realize_ppt [stateSize, simLoopStateSize, SimLoopBounds.noteSize]
  have hSizeInv : ∀ a idx st?, idx ≤ a.rem → inv a idx st? →
      ((encSilentOption encWordSimLoopState) st?).length ≤ stateSize a := by
    rintro a idx (_ | s) hi hs
    · enc_len [stateSize]
    · exact Nat.add_le_add_right (simLoopWithin_length hi hs) 1
  have hloop := (IsPPTOn.iterateWith_spec (input := encWordSimLoopArgs)
    (stateEncoding := encSilentOption encWordSimLoopState)
    (count := fun a : WordSimLoopArgs => a.rem) (initial := fun a : WordSimLoopArgs => some a.init)
    (step := simLoopStepWord isChal preRounds Com tag S bound sys nfGen adv)
    (by fun_prop) (by fun_prop) hstep inv (fun a => (hcaps a).2.1) hpres
    (ComputableInPolyTime.polyBounded hSizePoly) hSizeInv).1
  apply hloop.bind_with
  option_match_to_elim
  fun_prop

private theorem isPPTOn_runSimChalLoopWord (preRounds : ℕ → ℕ)
    (hpreRounds : ComputableInPolyTime preRounds encUnary encUnary)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      encSecParamKeyBound encBits)
    (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (sys : WordProverSystem) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    IsPPTOn encWordSimLoopArgs encBool
      (runSimChalLoopWord preRounds Com tag S bound sys nfGen adv) :=
  isPPTOn_runSimLoopWord true preRounds hpreRounds Com tag htag S bound hbound sys nfGen hnfGen
    adv hadv _ (by have := hadv.guess; fun_prop)

private theorem isPPTOn_runSimPreLoopWord
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      encSecParamKeyBound encBits)
    (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (sys : WordProverSystem) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (preRounds challengeSpends : ℕ → ℕ)
    (hpreRounds : ComputableInPolyTime preRounds encUnary encUnary)
    (hchallengeSpends : ComputableInPolyTime challengeSpends encUnary encUnary)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    IsPPTOn encWordSimLoopArgs encBool
      (runSimPreLoopWord Com tag S bound sys nfGen preRounds challengeSpends adv) := by
  have hchal := isPPTOn_runSimChalLoopWord preRounds hpreRounds Com tag htag S bound hbound
    sys nfGen hnfGen adv hadv
  exact isPPTOn_runSimLoopWord false preRounds hpreRounds Com tag htag S bound hbound sys nfGen
    hnfGen adv hadv _ (by dsimp only [WordSimLoopArgs.toChalArgs]; fun_prop)

private theorem simLoopStepWord_eq (isChal : Bool) {preRounds : ℕ → ℕ}
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (n : ℕ) (ck dummyNf : List Bool) (b1 b2 : Bool) (cutoff rem1 rem2 : ℕ)
    (init1 init2 : WordSimLoopState) :
    simLoopStepWord isChal preRounds Com tag S bound sys nfGen adv
        ⟨n, ck, dummyNf, b1, cutoff, rem1, init1⟩ =
      simLoopStepWord isChal preRounds Com tag S bound sys nfGen adv
        ⟨n, ck, dummyNf, b2, cutoff, rem2, init2⟩ := by
  funext s?
  cases s? <;> simp only [simLoopStepWord, simLoopStepBody, simLoopStepAfterOpen]

private theorem eval_ite_pure_option_bind {α β : Type} (c : Bool) (x : α)
    (f : Option α → PMF β) :
    (ProbComp.eval (if c then pure none else pure (some x))).bind f =
      if c then f none else f (some x) := by
  cases c <;> simp

/-- Typed simulator loop corresponding to `isChal = false` (`preLoopSim`) or `isChal = true`
(`challengeLoopSim`). -/
private def typedSimLoop (isChal : Bool) {preRounds challengeSpends : ℕ}
    (env : SimEnv (List Bool) (List Bool) (List Bool) (List Bool)
      (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (adv : UnlinkAdversary (List Bool) (List Bool) (List Bool) (List Bool)
      (List Bool) (List Bool) (List Bool) (List Bool) preRounds challengeSpends)
    (pk ctx : List Bool) (b : Bool) (cutoff rem : ℕ)
    (hrem : rem ≤ if isChal then challengeSpends else preRounds)
    (note0 note1 : SimNote (List Bool)) (st : List Bool) : ProbComp Bool :=
  if h : isChal then
    challengeLoopSim env adv pk ctx cutoff rem (by simpa [h] using hrem)
      note0 note1.bal note1.ref st
  else
    preLoopSim env adv pk ctx b cutoff rem (by simpa [h] using hrem) note0 note1 st

private theorem eval_simLoop_succ_after_choice (isChal : Bool) {preRounds : ℕ → ℕ}
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (finish : WordSimLoopArgs → WordSimLoopState → ProbComp Bool)
    (hfinEq : ∀ a₁ a₂ s, a₁.n = a₂.n → a₁.ck = a₂.ck → a₁.dummyNf = a₂.dummyNf →
      a₁.b = a₂.b → a₁.cutoff = a₂.cutoff → finish a₁ s = finish a₂ s)
    (n : ℕ) (ck dummyNf pk ctx : List Bool) (b : Bool) (cutoff rem' round : ℕ)
    (note0 note1 : SimNote (List Bool)) (st : List Bool) (choice : PreSpendChoice (List Bool))
    (typedNext : List Bool → SpendResp (List Bool) (List Bool) → ProbComp Bool)
    (hnext : ∀ nfPrime (resp : SpendResp (List Bool) (List Bool)),
      let sel1 := !isChal && choice.client
      let noteSel := if sel1 then note1 else note0
      let noteUpdated : SimNote (List Bool) :=
        ⟨nfPrime, noteSel.bal + noteSel.ref - choice.debit, resp.refund⟩
      let note0' := if sel1 then note0 else noteUpdated
      let note1' :=
        if isChal then ⟨[], note1.bal + note1.ref - choice.debit, resp.refund⟩
        else if choice.client then noteUpdated else note1
      ProbComp.eval (runSimLoopWord isChal preRounds Com tag S bound sys nfGen adv finish
        ⟨n, ck, dummyNf, b, cutoff, rem', ⟨pk, ctx, note0', note1', resp.st, round + 1⟩⟩) =
        ProbComp.eval (typedNext nfPrime resp)) :
    let sel1 := !isChal && choice.client
    let noteSel := if sel1 then note1 else note0
    let idx := 2 + (if isChal then preRounds n else 0) + round
    let args : WordSimLoopArgs :=
      ⟨n, ck, dummyNf, b, cutoff, rem' + 1, ⟨pk, ctx, note0, note1, st, round⟩⟩
    (ProbComp.eval (nfGen n)).bind (fun nfPrime =>
      (ProbComp.eval (Com.openSample n)).bind (fun rPrime =>
        (ProbComp.eval (simLoopStepAfterOpen isChal preRounds Com tag S bound sys adv
          ⟨args, args.init, choice, nfPrime, rPrime⟩)).bind (fun s? =>
          (ProbComp.eval (OracleComp.iterate rem'
            (simLoopStepWord isChal preRounds Com tag S bound sys nfGen adv args) s?)).bind
            fun res? => ProbComp.eval (match res? with
              | none => pure false
              | some s => finish args s)))) =
    (ProbComp.eval (nfGen n)).bind (fun nfPrime =>
      (ProbComp.eval (Com.openSample n)).bind (fun rPrime =>
        let tPrime := noteSel.bal + noteSel.ref - choice.debit
        let cPrime := Com.eval n ck (encCommitMsg
          (if idx < cutoff then ⟨dummyNf, ctx, 0⟩ else ⟨nfPrime, ctx, tPrime⟩)) rPrime
        (ProbComp.eval (sys.simulate n ck
          (encProofStatement (.spend ⟨pk, ctx, noteSel.nf, choice.debit, cPrime⟩)))).bind
          (fun pi =>
            ((ProbComp.eval (if isChal then
                adv.finalizeChallenge n round choice.st noteSel.nf choice.debit cPrime pi
              else
                adv.finalizePre n round choice.st noteSel.nf choice.debit cPrime pi)).map
              spendRespDecoder.decode).bind (fun resp =>
                ProbComp.eval (if !(resp.refund < bound n &&
                    (S.toScheme n).verify pk (tag n cPrime resp.refund) resp.sig) then
                  pure false
                else typedNext nfPrime resp))))) := by
  intro sel1 noteSel idx args
  peel_binds nfPrime rPrime
  dsimp only [simLoopStepAfterOpen, args]
  simp only [pmf_norm]
  simp_rw [eval_ite_pure_option_bind]
  peel_binds pi rawResp
  set resp := spendRespDecoder.decode rawResp
  set cPrime := Com.eval n ck (encCommitMsg
    (if idx < cutoff then ⟨dummyNf, ctx, 0⟩
     else ⟨nfPrime, ctx, noteSel.bal + noteSel.ref - choice.debit⟩)) rPrime
  cases hok : resp.refund < bound n && S.verify pk (tag n cPrime resp.refund) resp.sig with
  | false =>
    dsimp only [resp, cPrime, idx, noteSel, sel1] at hok ⊢
    simp only [hok, WordSignatureScheme.toScheme_verify, Bool.not_false, ↓reduceIte]
    rw [OracleComp.iterate_eq_pure rem'
      (simLoopStepWord isChal preRounds Com tag S bound sys nfGen adv _) none rfl]
    simp only [ProbComp.eval_pure, PMF.pure_bind]
  | true =>
    dsimp only [resp, cPrime, idx, noteSel, sel1] at hok ⊢
    simp only [hok, WordSignatureScheme.toScheme_verify, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte]
    let noteUpdated : SimNote (List Bool) :=
      ⟨nfPrime, noteSel.bal + noteSel.ref - choice.debit, resp.refund⟩
    let note0' := if sel1 then note0 else noteUpdated
    let note1' :=
      if isChal then ⟨[], note1.bal + note1.ref - choice.debit, resp.refund⟩
      else if choice.client then noteUpdated else note1
    rw [simLoopStepWord_eq isChal Com tag S bound sys nfGen adv n ck dummyNf b b cutoff
      (rem' + 1) rem' _ ⟨pk, ctx, note0', note1', resp.st, round + 1⟩]
    refine Eq.trans ?_ (by simpa only [runSimLoopWord, ProbComp.eval_bind] using hnext nfPrime resp)
    refine congrArg (PMF.bind _) (funext fun res? => ?_)
    cases res? with
    | none => rfl
    | some s => exact congrArg ProbComp.eval (hfinEq _ _ s rfl rfl rfl rfl rfl)

private theorem eval_runSimLoopWord_eq (isChal : Bool) {preRounds challengeSpends : ℕ → ℕ}
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (finish : WordSimLoopArgs → WordSimLoopState → ProbComp Bool)
    (hfinEq : ∀ a₁ a₂ s, a₁.n = a₂.n → a₁.ck = a₂.ck → a₁.dummyNf = a₂.dummyNf →
      a₁.b = a₂.b → a₁.cutoff = a₂.cutoff → finish a₁ s = finish a₂ s)
    (n : ℕ) (ck dummyNf pk ctx : List Bool) (b : Bool) (cutoff : ℕ)
    (hzero : ∀ note0 note1 st,
      ProbComp.eval (finish
        ⟨n, ck, dummyNf, b, cutoff, 0,
          ⟨pk, ctx, note0, note1, st, if isChal then challengeSpends n else preRounds n⟩⟩
        ⟨pk, ctx, note0, note1, st, if isChal then challengeSpends n else preRounds n⟩) =
      ProbComp.eval (typedSimLoop isChal
        ⟨Com.openingCommitment n, nfGen n, tag n, S.toScheme n, bound n, sys.prover n, ck, dummyNf⟩
        (adv.toTyped (preRounds n) (challengeSpends n) n) pk ctx b cutoff 0 (Nat.zero_le _)
        note0 note1 st))
    (rem : ℕ) (hrem : rem ≤ if isChal then challengeSpends n else preRounds n)
    (note0 note1 : SimNote (List Bool)) (st : List Bool) :
    ProbComp.eval (runSimLoopWord isChal preRounds Com tag S bound sys nfGen adv finish
      ⟨n, ck, dummyNf, b, cutoff, rem,
        ⟨pk, ctx, note0, note1, st, (if isChal then challengeSpends n else preRounds n) - rem⟩⟩) =
      ProbComp.eval (typedSimLoop isChal
        ⟨Com.openingCommitment n, nfGen n, tag n, S.toScheme n, bound n, sys.prover n, ck, dummyNf⟩
        (adv.toTyped (preRounds n) (challengeSpends n) n) pk ctx b cutoff rem hrem
        note0 note1 st) := by
  induction rem generalizing note0 note1 st with
  | zero =>
    simpa only [runSimLoopWord, OracleComp.iterate_zero, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind, Nat.sub_zero] using hzero note0 note1 st
  | succ rem' ih =>
    simp only [runSimLoopWord]
    rw [OracleComp.iterate_succ_bind]
    have hnone : OracleComp.iterate rem'
        (simLoopStepWord isChal preRounds Com tag S bound sys nfGen adv
          ⟨n, ck, dummyNf, b, cutoff, rem' + 1,
            ⟨pk, ctx, note0, note1, st,
              (if isChal then challengeSpends n else preRounds n) - (rem' + 1)⟩⟩)
        none = pure none := OracleComp.iterate_eq_pure _ _ _ rfl
    cases isChal <;> (
      simp only [Bool.false_eq_true, ↓reduceIte] at hrem hnone
      simp only [bind_assoc, typedSimLoop, preLoopSim, challengeLoopSim, ↓reduceDIte, ↓reduceIte,
        Bool.false_eq_true, simLoopStepWord, simLoopStepBody, WordUnlinkAdversary.toTyped,
        ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map, Function.comp_def]
      peel_binds rawChoice)
    · let choice := preSpendChoiceDecoder.decode rawChoice
      let noteSel := if choice.client then note1 else note0
      by_cases hadm : spendAdmissible (bound n) noteSel.bal noteSel.ref choice.debit
      · simp only [hadm, Bool.not_false, Bool.true_and, Bool.true_or, Bool.and_true, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, PMF.bind_bind,
          WordOpeningCommitment.openingCommitment, WordProverSystem.prover, ProbComp.eval_map,
          choice, noteSel]
        exact eval_simLoop_succ_after_choice false Com tag S bound sys nfGen adv finish hfinEq
          n ck dummyNf pk ctx b cutoff rem' (preRounds n - (rem' + 1)) note0 note1 st choice _
          fun nfPrime resp => by
            have hsub : preRounds n - (rem' + 1) + 1 = preRounds n - rem' := by omega
            simpa only [hsub, typedSimLoop, Bool.not_false, Bool.true_and, Bool.false_eq_true,
              ↓reduceIte, ↓reduceDIte, WordOpeningCommitment.openingCommitment,
              WordProverSystem.prover, WordUnlinkAdversary.toTyped] using ih (by omega) _ _ resp.st
      · simp only [hadm, Bool.not_false, Bool.true_and, Bool.true_or, Bool.and_true, ↓reduceIte,
          hnone, ProbComp.eval_pure, PMF.pure_bind, choice, noteSel]
    · let choice : PreSpendChoice (List Bool) :=
        ⟨false, (challengeChoiceDecoder.decode rawChoice).debit,
          (challengeChoiceDecoder.decode rawChoice).st⟩
      by_cases hadm : spendAdmissible (bound n) note0.bal note0.ref choice.debit &&
          spendAdmissible (bound n) note1.bal note1.ref choice.debit
      · simp only [hadm, Bool.not_true, Bool.false_eq_true, Bool.false_and, Bool.false_or,
          ↓reduceIte, ProbComp.eval_bind, PMF.bind_bind,
          WordOpeningCommitment.openingCommitment, WordProverSystem.prover, ProbComp.eval_map,
          choice]
        exact eval_simLoop_succ_after_choice true Com tag S bound sys nfGen adv finish hfinEq
          n ck dummyNf pk ctx b cutoff rem' (challengeSpends n - (rem' + 1)) note0 note1 st choice _
          fun nfPrime resp => by
            have hsub : challengeSpends n - (rem' + 1) + 1 = challengeSpends n - rem' := by omega
            simpa only [hsub, typedSimLoop, Bool.not_true, Bool.false_and, Bool.false_eq_true,
              ↓reduceIte, ↓reduceDIte, WordOpeningCommitment.openingCommitment,
              WordProverSystem.prover, WordUnlinkAdversary.toTyped] using ih (by omega) _ _ resp.st
      · simp only [hadm, Bool.not_true, Bool.false_eq_true, Bool.false_and, Bool.false_or,
          Bool.not_false, ↓reduceIte, hnone, ProbComp.eval_pure, PMF.pure_bind, choice]

private theorem run_simChalLoopIterate_eq {preRounds challengeSpends : ℕ → ℕ}
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (n : ℕ) (ck dummyNf pk ctx : List Bool) (cutoff rem : ℕ) (hrem : rem ≤ challengeSpends n)
    (noteAct : SimNote (List Bool)) (balOther refOther : ℕ) (st : List Bool) :
    ProbComp.eval (runSimChalLoopWord preRounds Com tag S bound sys nfGen adv
      ⟨n, ck, dummyNf, false, cutoff, rem,
        ⟨pk, ctx, noteAct, ⟨[], balOther, refOther⟩, st, challengeSpends n - rem⟩⟩) =
      ProbComp.eval (challengeLoopSim
        ⟨Com.openingCommitment n, nfGen n, tag n, S.toScheme n, bound n, sys.prover n, ck, dummyNf⟩
        (adv.toTyped (preRounds n) (challengeSpends n) n) pk ctx cutoff rem hrem
        noteAct balOther refOther st) :=
  eval_runSimLoopWord_eq true Com tag S bound sys nfGen adv (fun a s => adv.guess a.n s.st)
    (fun _ _ _ hn _ _ _ _ => by rw [hn]) n ck dummyNf pk ctx false cutoff
    (fun _ _ _ => by simp [typedSimLoop, challengeLoopSim, WordUnlinkAdversary.toTyped])
    rem hrem noteAct ⟨[], balOther, refOther⟩ st

private theorem run_simPreLoopIterate_eq {preRounds challengeSpends : ℕ → ℕ}
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (n : ℕ) (ck dummyNf pk ctx : List Bool) (b : Bool) (cutoff rem : ℕ) (hrem : rem ≤ preRounds n)
    (note0 note1 : SimNote (List Bool)) (st : List Bool) :
    ProbComp.eval (runSimPreLoopWord Com tag S bound sys nfGen preRounds challengeSpends adv
      ⟨n, ck, dummyNf, b, cutoff, rem, ⟨pk, ctx, note0, note1, st, preRounds n - rem⟩⟩) =
      ProbComp.eval (preLoopSim
        ⟨Com.openingCommitment n, nfGen n, tag n, S.toScheme n, bound n, sys.prover n, ck, dummyNf⟩
        (adv.toTyped (preRounds n) (challengeSpends n) n) pk ctx b cutoff rem hrem
        note0 note1 st) :=
  eval_runSimLoopWord_eq false Com tag S bound sys nfGen adv
    (fun a s => runSimChalLoopWord preRounds Com tag S bound sys nfGen adv
      (a.toChalArgs (challengeSpends a.n) s))
    (fun _ _ _ hn hck hdnf hb hcut => by
      simp only [WordSimLoopArgs.toChalArgs, hn, hck, hdnf, hb, hcut])
    n ck dummyNf pk ctx b cutoff
    (fun note0 note1 st => by
      simp only [typedSimLoop, Bool.false_eq_true, ↓reduceDIte, preLoopSim]
      cases b <;>
        simpa only [WordSimLoopArgs.toChalArgs, Bool.false_eq_true, ↓reduceIte, Nat.sub_self] using
          run_simChalLoopIterate_eq (preRounds := preRounds) Com tag S bound sys nfGen adv n ck
            dummyNf pk ctx cutoff (challengeSpends n) (le_refl _) _ _ _ st)
    rem hrem note0 note1 st

/-! ### 4. Post-commitment resumption `resumeAfterComWord` -/

private noncomputable def resumeIssue0Word
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (preRounds challengeSpends : ℕ → ℕ)
    (adv : WordUnlinkAdversary) (n : ℕ) (st : WordUnlinkHidingState) (cStar : List Bool)
    (v : WordContIssue0) : ProbComp Bool := do
  let pi0 ← sys.simulate n st.ck (encProofStatement (.issue ⟨v.ctx, cStar, v.t0⟩))
  let nf1 ← nfGen n
  let r1 ← Com.openSample n
  let c1 := Com.eval n st.ck (encCommitMsg ⟨nf1, v.ctx, v.t1⟩) r1
  let pi1 ← sys.simulate n st.ck (encProofStatement (.issue ⟨v.ctx, c1, v.t1⟩))
  let rawIss ← adv.issue n v.st cStar pi0 c1 pi1
  let issResp := issueRespDecoder.decode rawIss
  if !(S.verify v.pk (tag n cStar 0) issResp.s0 && S.verify v.pk (tag n c1 0) issResp.s1) then
    return false
  else
    runSimPreLoopWord Com tag S bound sys nfGen preRounds challengeSpends adv
      ⟨n, st.ck, st.dummyNf, v.b, st.hop + 1, preRounds n,
        ⟨v.pk, v.ctx, ⟨v.nf0, v.t0, 0⟩, ⟨nf1, v.t1, 0⟩, issResp.st, 0⟩⟩

private noncomputable def resumeIssue1Word
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (preRounds challengeSpends : ℕ → ℕ)
    (adv : WordUnlinkAdversary) (n : ℕ) (st : WordUnlinkHidingState) (cStar : List Bool)
    (v : WordContIssue1) : ProbComp Bool := do
  let pi1 ← sys.simulate n st.ck (encProofStatement (.issue ⟨v.ctx, cStar, v.t1⟩))
  let rawIss ← adv.issue n v.st v.c0 v.pi0 cStar pi1
  let issResp := issueRespDecoder.decode rawIss
  if !(S.verify v.pk (tag n v.c0 0) issResp.s0 && S.verify v.pk (tag n cStar 0) issResp.s1) then
    return false
  else
    runSimPreLoopWord Com tag S bound sys nfGen preRounds challengeSpends adv
      ⟨n, st.ck, st.dummyNf, v.b, st.hop + 1, preRounds n,
        ⟨v.pk, v.ctx, ⟨v.nf0, v.t0, 0⟩, ⟨v.nf1, v.t1, 0⟩, issResp.st, 0⟩⟩

private noncomputable def resumeSpendWord (isChal : Bool)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (preRounds challengeSpends : ℕ → ℕ)
    (adv : WordUnlinkAdversary) (n : ℕ) (st : WordUnlinkHidingState) (cStar : List Bool)
    (b : Bool) (pk ctx : List Bool) (note0 note1 : SimNote (List Bool))
    (cClient : Bool) (d : ℕ) (advSt nfPrime : List Bool) (tPrime round : ℕ) : ProbComp Bool :=
  let limit := if isChal then challengeSpends n else preRounds n
  if !(round < limit) then
    return false
  else
    let sel1 := !isChal && cClient
    let noteSel := if sel1 then note1 else note0
    do
      let pi ←
        sys.simulate n st.ck (encProofStatement (.spend ⟨pk, ctx, noteSel.nf, d, cStar⟩))
      let finComp :=
        if isChal then adv.finalizeChallenge n round advSt noteSel.nf d cStar pi
        else adv.finalizePre n round advSt noteSel.nf d cStar pi
      let rawResp ← finComp
      let resp := spendRespDecoder.decode rawResp
      if !(resp.refund < bound n && S.verify pk (tag n cStar resp.refund) resp.sig) then
        return false
      else
        let noteUpdated : SimNote (List Bool) := ⟨nfPrime, tPrime, resp.refund⟩
        let note0' := if sel1 then note0 else noteUpdated
        let note1' :=
          if isChal then ⟨[], note1.bal + note1.ref - d, resp.refund⟩
          else if cClient then noteUpdated else note1
        let args : WordSimLoopArgs :=
          ⟨n, st.ck, st.dummyNf, !isChal && b, st.hop + 1, limit - (round + 1),
            ⟨pk, ctx, note0', note1', resp.st, round + 1⟩⟩
        if isChal then
          runSimChalLoopWord preRounds Com tag S bound sys nfGen adv args
        else
          runSimPreLoopWord Com tag S bound sys nfGen preRounds challengeSpends adv args

/-- Word-level resumption of the simulator hybrid after receiving challenge commitment `cStar`,
matching `Unlinkability.resumeAfterCom`. -/
noncomputable def resumeAfterComWord
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (preRounds challengeSpends : ℕ → ℕ)
    (adv : WordUnlinkAdversary) (n : ℕ) (st : WordUnlinkHidingState) (cStar : List Bool) :
    ProbComp Bool :=
  match st.cont with
  | .issue0 v =>
    resumeIssue0Word Com tag S bound sys nfGen preRounds challengeSpends adv n st cStar v
  | .issue1 v =>
    resumeIssue1Word Com tag S bound sys nfGen preRounds challengeSpends adv n st cStar v
  | .pre v =>
    resumeSpendWord false Com tag S bound sys nfGen preRounds challengeSpends adv n st cStar
      v.b v.pk v.ctx v.note0 v.note1 v.cClient v.d v.st v.nfPrime v.tPrime v.i
  | .chal v =>
    resumeSpendWord true Com tag S bound sys nfGen preRounds challengeSpends adv n st cStar
      false v.pk v.ctx v.noteAct ⟨[], v.balOther, v.refOther⟩ false v.d v.st v.nfPrime
      v.tPrime v.j
  | .done res => pure res

/-- Equation for `resumeAfterComWord` on a terminated `.done` continuation. -/
@[simp]
theorem resumeAfterComWord_done
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (preRounds challengeSpends : ℕ → ℕ)
    (adv : WordUnlinkAdversary) (n : ℕ) (ck dummyNf : List Bool) (b : Bool) (hop : ℕ)
    (res : Bool) (cStar : List Bool) :
    resumeAfterComWord Com tag S bound sys nfGen preRounds challengeSpends adv n
        ⟨ck, dummyNf, b, hop, .done res⟩ cStar = pure res := by
  simp [resumeAfterComWord]

private structure WordResumeIssue0Ctx where
  n : ℕ
  hs : WordUnlinkHidingState
  cStar : List Bool
  b : Bool
  pk : List Bool
  ctx : List Bool
  t0 : ℕ
  t1 : ℕ
  advSt : List Bool
  nf0 : List Bool
  pi0 : List Bool
  nf1 : List Bool
  r1 : List Bool

private enc_structure encWordResumeIssue0Ctx : WordResumeIssue0Ctx where
  n : encUnary, hs : encWordUnlinkHidingState, cStar : encBits, b : encBool, pk : encBits,
  ctx : encBits, t0 : encNat, t1 : encNat, advSt : encBits, nf0 : encBits, pi0 : encBits,
  nf1 : encBits, r1 : encBits

attribute [local fun_prop] encWordResumeIssue0Ctx_n_polyTime encWordResumeIssue0Ctx_hs_polyTime
  encWordResumeIssue0Ctx_cStar_polyTime encWordResumeIssue0Ctx_b_polyTime
  encWordResumeIssue0Ctx_pk_polyTime encWordResumeIssue0Ctx_ctx_polyTime
  encWordResumeIssue0Ctx_t0_polyTime encWordResumeIssue0Ctx_t1_polyTime
  encWordResumeIssue0Ctx_advSt_polyTime encWordResumeIssue0Ctx_nf0_polyTime
  encWordResumeIssue0Ctx_pi0_polyTime encWordResumeIssue0Ctx_nf1_polyTime
  encWordResumeIssue0Ctx_r1_polyTime encWordResumeIssue0Ctx_mk_polyTime

private noncomputable def resumeIssue0AfterOpen
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (preRounds challengeSpends : ℕ → ℕ)
    (adv : WordUnlinkAdversary) (c : WordResumeIssue0Ctx) : ProbComp Bool := do
  let c1 := Com.eval c.n c.hs.ck (encCommitMsg ⟨c.nf1, c.ctx, c.t1⟩) c.r1
  let pi1 ← sys.simulate c.n c.hs.ck (encProofStatement (.issue ⟨c.ctx, c1, c.t1⟩))
  let rawIss ← adv.issue c.n c.advSt c.cStar c.pi0 c1 pi1
  let issResp := issueRespDecoder.decode rawIss
  if !(S.verify c.pk (tag c.n c.cStar 0) issResp.s0 &&
      S.verify c.pk (tag c.n c1 0) issResp.s1) then
    return false
  else
    runSimPreLoopWord Com tag S bound sys nfGen preRounds challengeSpends adv
      ⟨c.n, c.hs.ck, c.hs.dummyNf, c.b, c.hs.hop + 1, preRounds c.n,
        ⟨c.pk, c.ctx, ⟨c.nf0, c.t0, 0⟩, ⟨c.nf1, c.t1, 0⟩, issResp.st, 0⟩⟩

/-- Private context record `(n, hs, cStar)` for `isPPTOn_resumeAfterComWord`, avoiding
`.1.1`/`.1.2.1`/`.1.2.2` projection chains across the four continuation branch certificates. -/
private structure ResumeAfterComCtx where
  /-- Security parameter (unary-encoded). -/
  secParam : ℕ
  /-- Word-level hiding reduction state. -/
  hidingState : WordUnlinkHidingState
  /-- Challenge commitment `c*`. -/
  comStar : List Bool

/-- Private right-nested encoding of `ResumeAfterComCtx` (`secParam` unary, `hidingState`,
`comStar`), bit-for-bit identical to
`encProd encUnary (encProd encWordUnlinkHidingState encBits)`. -/
private enc_structure encResumeAfterComCtx : ResumeAfterComCtx where
  secParam : encUnary,
  hidingState : encWordUnlinkHidingState,
  comStar : encBits

private theorem isPPTOn_wordSimContElimSnd {Caller γ : Type}
    {encC : Caller ↪ List Bool} {encG : γ ↪ List Bool}
    {onIssue0 : Caller × WordContIssue0 → ProbComp γ}
    {onIssue1 : Caller × WordContIssue1 → ProbComp γ}
    {onPre : Caller × WordContPre → ProbComp γ}
    {onChal : Caller × WordContChal → ProbComp γ}
    {onDone : Caller × Bool → ProbComp γ}
    (h0 : IsPPTOn (encProd encC encWordContIssue0) encG onIssue0)
    (h1 : IsPPTOn (encProd encC encWordContIssue1) encG onIssue1)
    (hpre : IsPPTOn (encProd encC encWordContPre) encG onPre)
    (hchal : IsPPTOn (encProd encC encWordContChal) encG onChal)
    (hdone : IsPPTOn (encProd encC encBool) encG onDone) :
    IsPPTOn (encProd encC encWordSimContinuation) encG fun p =>
      match p.2 with
      | .issue0 v => onIssue0 (p.1, v)
      | .issue1 v => onIssue1 (p.1, v)
      | .pre v => onPre (p.1, v)
      | .chal v => onChal (p.1, v)
      | .done res => onDone (p.1, res) := by
  have hcases := h0.sumElimSnd (h1.sumElimSnd (hpre.sumElimSnd (hchal.sumElimSnd hdone)))
  have hprep : ComputableInPolyTime
      (fun p : Caller × WordSimContinuation => (p.1, wordSimContEquiv p.2))
      (encProd encC encWordSimContinuation)
      (encProd encC (encSum encWordContIssue0 (encSum encWordContIssue1
        (encSum encWordContPre (encSum encWordContChal encBool))))) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact (hcases.preprocess hprep).congr fun p => by
    rcases p with ⟨c, s⟩
    cases s <;> rfl

/-- `resumeAfterComWord` is uniform strict PPT. -/
theorem isPPTOn_resumeAfterComWord
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      encSecParamKeyBound encBits)
    (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (sys : WordProverSystem) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (preRounds challengeSpends : ℕ → ℕ)
    (hpreRounds : ComputableInPolyTime preRounds encUnary encUnary)
    (hchallengeSpends : ComputableInPolyTime challengeSpends encUnary encUnary)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    IsPPTOn (encProd encUnary (encProd encWordUnlinkHidingState encBits)) encBool
      (fun p => resumeAfterComWord Com tag S bound sys nfGen preRounds challengeSpends
        adv p.1 p.2.1 p.2.2) := by
  have := isPPTOn_runSimPreLoopWord Com tag htag S bound hbound sys nfGen hnfGen
    preRounds challengeSpends hpreRounds hchallengeSpends adv hadv
  have := isPPTOn_runSimChalLoopWord preRounds hpreRounds Com tag htag S bound hbound
    sys nfGen hnfGen adv hadv
  have h0After : IsPPTOn encWordResumeIssue0Ctx encBool
      (resumeIssue0AfterOpen Com tag S bound sys nfGen preRounds challengeSpends adv) := by
    realize_ppt [resumeIssue0AfterOpen]
  have h0 : IsPPTOn (encProd encResumeAfterComCtx encWordContIssue0) encBool fun q =>
      resumeIssue0Word Com tag S bound sys nfGen preRounds challengeSpends
        adv q.1.secParam q.1.hidingState q.1.comStar q.2 := by
    refine IsPPTOn.congr (program := fun q => do
      let pi0 ← sys.simulate q.1.secParam q.1.hidingState.ck
        (encProofStatement (.issue ⟨q.2.ctx, q.1.comStar, q.2.t0⟩))
      let nf1 ← nfGen q.1.secParam
      let r1 ← Com.openSample q.1.secParam
      resumeIssue0AfterOpen Com tag S bound sys nfGen preRounds challengeSpends adv
        ⟨q.1.secParam, q.1.hidingState, q.1.comStar, q.2.b, q.2.pk, q.2.ctx, q.2.t0, q.2.t1,
          q.2.st, q.2.nf0, pi0, nf1, r1⟩) (by realize_ppt) fun q => by
      rcases q with ⟨⟨_, _, _⟩, _⟩
      simp only [resumeIssue0Word, resumeIssue0AfterOpen]
  have h1 : IsPPTOn (encProd encResumeAfterComCtx encWordContIssue1) encBool fun q =>
      resumeIssue1Word Com tag S bound sys nfGen preRounds challengeSpends
        adv q.1.secParam q.1.hidingState q.1.comStar q.2 := by
    realize_ppt [resumeIssue1Word]
  have hpre : IsPPTOn (encProd encResumeAfterComCtx encWordContPre) encBool fun q =>
      resumeSpendWord false Com tag S bound sys nfGen preRounds challengeSpends
        adv q.1.secParam q.1.hidingState q.1.comStar q.2.b q.2.pk q.2.ctx q.2.note0 q.2.note1
        q.2.cClient q.2.d q.2.st q.2.nfPrime q.2.tPrime q.2.i := by
    realize_ppt [resumeSpendWord]
  have hchal : IsPPTOn (encProd encResumeAfterComCtx encWordContChal) encBool fun q =>
      resumeSpendWord true Com tag S bound sys nfGen preRounds challengeSpends
        adv q.1.secParam q.1.hidingState q.1.comStar false q.2.pk q.2.ctx q.2.noteAct
        ⟨[], q.2.balOther, q.2.refOther⟩ false q.2.d q.2.st q.2.nfPrime q.2.tPrime q.2.j := by
    realize_ppt [resumeSpendWord]
  have helim := isPPTOn_wordSimContElimSnd (encC := encResumeAfterComCtx) (encG := encBool)
    h0 h1 hpre hchal (onDone := fun q => pure q.2) (by fun_prop)
  exact (helim.preprocess (by fun_prop : ComputableInPolyTime
      (fun p : ℕ × WordUnlinkHidingState × List Bool =>
        (ResumeAfterComCtx.mk p.1 p.2.1 p.2.2, p.2.1.cont))
      (encProd encUnary (encProd encWordUnlinkHidingState encBits))
      (encProd encResumeAfterComCtx encWordSimContinuation))).congr fun ⟨n, st, cStar⟩ => by
    cases hcont : st.cont <;> simp [resumeAfterComWord, hcont]

private theorem eval_issueVerifyGate_eq
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (preRounds challengeSpends : ℕ → ℕ)
    (adv : WordUnlinkAdversary) (n : ℕ) (st : WordUnlinkHidingState)
    (b : Bool) (pk ctx nf0 nf1 c0 c1 : List Bool) (t0 t1 : ℕ)
    (issResp : IssueResp (List Bool) (List Bool)) :
    ProbComp.eval (if !(S.verify pk (tag n c0 0) issResp.s0 &&
        S.verify pk (tag n c1 0) issResp.s1) then
      pure false
    else
      runSimPreLoopWord Com tag S bound sys nfGen preRounds challengeSpends adv
        ⟨n, st.ck, st.dummyNf, b, st.hop + 1, preRounds n,
          ⟨pk, ctx, ⟨nf0, t0, 0⟩, ⟨nf1, t1, 0⟩, issResp.st, 0⟩⟩) =
    ProbComp.eval (if !((S.toScheme n).verify pk (tag n c0 0) issResp.s0 &&
        (S.toScheme n).verify pk (tag n c1 0) issResp.s1) then
      pure false
    else
      preLoopSim
        ⟨Com.openingCommitment n, nfGen n, tag n, S.toScheme n, bound n, sys.prover n,
          st.ck, st.dummyNf⟩
        (adv.toTyped (preRounds n) (challengeSpends n) n) pk ctx b (st.hop + 1)
        (preRounds n) (le_refl _) ⟨nf0, t0, 0⟩ ⟨nf1, t1, 0⟩ issResp.st) := by
  cases hiss : S.verify pk (tag n c0 0) issResp.s0 && S.verify pk (tag n c1 0) issResp.s1 with
  | false => simp only [WordSignatureScheme.toScheme_verify, hiss, Bool.not_false, ↓reduceIte]
  | true =>
    simp only [WordSignatureScheme.toScheme_verify, hiss, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte]
    simpa only [Nat.sub_self] using
      run_simPreLoopIterate_eq Com tag S bound sys nfGen adv n st.ck st.dummyNf pk ctx b
        (st.hop + 1) (preRounds n) (le_refl _) ⟨nf0, t0, 0⟩ ⟨nf1, t1, 0⟩ issResp.st

private theorem eval_resumeSpendWord_eq (isChal : Bool)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (preRounds challengeSpends : ℕ → ℕ)
    (adv : WordUnlinkAdversary) (n : ℕ) (st : WordUnlinkHidingState) (cStar : List Bool)
    (b : Bool) (pk ctx : List Bool) (note0 note1 : SimNote (List Bool))
    (cClient : Bool) (d : ℕ) (advSt nfPrime : List Bool) (tPrime round : ℕ)
    (hround : round < if isChal then challengeSpends n else preRounds n) :
    let sel1 := !isChal && cClient
    let noteSel := if sel1 then note1 else note0
    let env : SimEnv (List Bool) (List Bool) (List Bool) (List Bool)
        (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
      ⟨Com.openingCommitment n, nfGen n, tag n, S.toScheme n, bound n, sys.prover n, st.ck,
        st.dummyNf⟩
    let advT := adv.toTyped (preRounds n) (challengeSpends n) n
    ProbComp.eval (resumeSpendWord isChal Com tag S bound sys nfGen preRounds challengeSpends
      adv n st cStar b pk ctx note0 note1 cClient d advSt nfPrime tPrime round) =
    ProbComp.eval (do
      let pi ← env.sys.simulate env.ck (.spend ⟨pk, ctx, noteSel.nf, d, cStar⟩)
      let finTyped := if h : isChal then
          advT.finalizeChallenge ⟨round, by simpa [h] using hround⟩ advSt noteSel.nf d cStar pi
        else
          advT.finalizePre ⟨round, by simpa [h] using hround⟩ advSt noteSel.nf d cStar pi
      let resp ← finTyped
      if !(resp.refund < env.bound && env.S.verify pk (env.tag cStar resp.refund) resp.sig) then
        return false
      else
        let noteUpdated : SimNote (List Bool) := ⟨nfPrime, tPrime, resp.refund⟩
        let note0' := if sel1 then note0 else noteUpdated
        let note1' :=
          if isChal then ⟨[], note1.bal + note1.ref - d, resp.refund⟩
          else if cClient then noteUpdated else note1
        typedSimLoop isChal env advT pk ctx b (st.hop + 1)
          ((if isChal then challengeSpends n else preRounds n) - (round + 1)) (Nat.sub_le _ _)
          note0' note1' resp.st) := by
  intro sel1 noteSel env advT
  simp only [resumeSpendWord, hround, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    env, advT, ProbComp.eval_bind, WordProverSystem.prover]
  have hfin (pi : List Bool) :
      ProbComp.eval (if h : isChal = true then
        (adv.toTyped (preRounds n) (challengeSpends n) n).finalizeChallenge
          ⟨round, by simpa [h] using hround⟩ advSt noteSel.nf d cStar pi
      else
        (adv.toTyped (preRounds n) (challengeSpends n) n).finalizePre
          ⟨round, by simpa [h] using hround⟩ advSt noteSel.nf d cStar pi) =
      (ProbComp.eval
        (if isChal then adv.finalizeChallenge n round advSt noteSel.nf d cStar pi
         else adv.finalizePre n round advSt noteSel.nf d cStar pi)).map
        spendRespDecoder.decode := by
    cases isChal <;> simp only [WordUnlinkAdversary.toTyped, ProbComp.eval_map, ↓reduceIte,
      ↓reduceDIte, Bool.false_eq_true]
  simp only [hfin, PMF.bind_map, Function.comp_def]
  peel_binds pi rawResp
  set resp := spendRespDecoder.decode rawResp
  cases hok : resp.refund < bound n && S.verify pk (tag n cStar resp.refund) resp.sig with
  | false =>
    dsimp only [resp] at hok ⊢
    simp only [hok, WordSignatureScheme.toScheme_verify, Bool.not_false, ↓reduceIte]
  | true =>
    dsimp only [resp] at hok ⊢
    simp only [hok, WordSignatureScheme.toScheme_verify, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte]
    cases isChal
    · simp only [Bool.false_eq_true, Bool.not_false, Bool.true_and, ↓reduceIte, ↓reduceDIte,
        typedSimLoop, sel1] at hround ⊢
      have hsub : preRounds n - (preRounds n - (round + 1)) = round + 1 := by omega
      simpa only [hsub, WordProverSystem.prover] using run_simPreLoopIterate_eq
        (preRounds := preRounds) (challengeSpends := challengeSpends) Com tag S bound sys nfGen adv
        n st.ck st.dummyNf pk ctx b (st.hop + 1) (preRounds n - (round + 1)) (Nat.sub_le _ _) _ _
        resp.st
    · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte,
        typedSimLoop, sel1] at hround ⊢
      have hsub : challengeSpends n - (challengeSpends n - (round + 1)) = round + 1 := by omega
      simpa only [hsub, WordProverSystem.prover] using run_simChalLoopIterate_eq
        (preRounds := preRounds) (challengeSpends := challengeSpends) Com tag S bound sys nfGen adv
        n st.ck st.dummyNf pk ctx (st.hop + 1) (challengeSpends n - (round + 1)) (Nat.sub_le _ _)
        _ _ _ resp.st

/-- Exact `PMF` law equality between `resumeAfterComWord` and `Unlinkability.resumeAfterCom`. -/
theorem eval_resumeAfterComWord_eq
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (preRounds challengeSpends : ℕ → ℕ)
    (adv : WordUnlinkAdversary) (n : ℕ) (st : WordUnlinkHidingState) (cStar : List Bool) :
    ProbComp.eval (resumeAfterComWord Com tag S bound sys nfGen preRounds challengeSpends
        adv n st cStar) =
      ProbComp.eval (resumeAfterCom
        ⟨Com.openingCommitment n, nfGen n, tag n, S.toScheme n, bound n, sys.prover n, st.ck,
          st.dummyNf⟩
        (adv.toTyped (preRounds n) (challengeSpends n) n) st.hop
        (st.cont.toTyped (preRounds n) (challengeSpends n)) cStar) := by
  cases hcont : st.cont with
  | done res =>
    simp [resumeAfterComWord, hcont, WordSimContinuation.toTyped, resumeAfterCom]
  | issue0 v =>
    rcases v with ⟨b, pk, ctx, t0, t1, advSt, nf0⟩
    simp only [resumeAfterComWord, hcont, resumeIssue0Word, WordSimContinuation.toTyped,
      resumeAfterCom, ProbComp.eval_bind, WordOpeningCommitment.openingCommitment,
      WordProverSystem.prover, WordUnlinkAdversary.toTyped, ProbComp.eval_map, PMF.bind_map,
      Function.comp_def]
    peel_binds pi0 nf1 r1 pi1 rawIss
    exact eval_issueVerifyGate_eq Com tag S bound sys nfGen preRounds challengeSpends adv n st b
      pk ctx nf0 nf1 cStar (Com.eval n st.ck (encCommitMsg ⟨nf1, ctx, t1⟩) r1) t0 t1
      (issueRespDecoder.decode rawIss)
  | issue1 v =>
    rcases v with ⟨b, pk, ctx, t0, t1, advSt, nf0, c0, pi0, nf1⟩
    simp only [resumeAfterComWord, hcont, resumeIssue1Word, WordSimContinuation.toTyped,
      resumeAfterCom, ProbComp.eval_bind, WordProverSystem.prover,
      WordUnlinkAdversary.toTyped, ProbComp.eval_map, PMF.bind_map, Function.comp_def]
    peel_binds pi1 rawIss
    exact eval_issueVerifyGate_eq Com tag S bound sys nfGen preRounds challengeSpends adv n st b
      pk ctx nf0 nf1 c0 cStar t0 t1 (issueRespDecoder.decode rawIss)
  | pre v =>
    rcases v with ⟨b, pk, ctx, note0, note1, cClient, d, advSt, nfPrime, tPrime, i⟩
    by_cases hi : i < preRounds n
    · simpa only [resumeAfterComWord, hcont, WordSimContinuation.toTyped, hi, ↓reduceDIte,
        Bool.false_eq_true, Bool.not_false, Bool.true_and, ↓reduceIte, typedSimLoop,
        resumeAfterCom] using
        eval_resumeSpendWord_eq false Com tag S bound sys nfGen preRounds challengeSpends adv n st
          cStar b pk ctx note0 note1 cClient d advSt nfPrime tPrime i (by simpa using hi)
    · simp [resumeAfterComWord, hcont, resumeSpendWord, hi, WordSimContinuation.toTyped,
        resumeAfterCom]
  | chal v =>
    rcases v with ⟨pk, ctx, noteAct, balOther, refOther, advSt, d, nfPrime, tPrime, j⟩
    by_cases hj : j < challengeSpends n
    · simpa only [resumeAfterComWord, hcont, WordSimContinuation.toTyped, hj, ↓reduceDIte,
        Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, typedSimLoop,
        resumeAfterCom] using
        eval_resumeSpendWord_eq true Com tag S bound sys nfGen preRounds challengeSpends adv n st
          cStar false pk ctx noteAct ⟨[], balOther, refOther⟩ false d advSt nfPrime tPrime j
          (by simpa using hj)
    · simp [resumeAfterComWord, hcont, resumeSpendWord, hj, WordSimContinuation.toTyped,
        resumeAfterCom]

end SimLoops

end Cslib.Crypto.AnonymousToken.Unlinkability
