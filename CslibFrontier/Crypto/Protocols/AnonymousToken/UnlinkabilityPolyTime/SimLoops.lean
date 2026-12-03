/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate


public import CslibFrontier.Crypto.Protocols.AnonymousToken.UnlinkabilityPolyTime.Encoding
-- `import all`: reads private `Encoding` size bounds and branch helpers
-- (`isPPTOn_wordSimContElimSnd`, `length_encSimNote_le`,
-- `simNoteMax`, `simSpendGrowth`, `simSpend_choice_bounds`,
-- `eval_ite_pure_option_bind`, `simSpendAfterOpen_bind_congr`, `simStep_iteCommit_bounds`).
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
import CslibFrontier.Computability.Probabilistic.PPT.Cases
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen


/-!
# Simulator loops and post-commitment resumption for `unlinkHidingReductionWord`

Defines and certifies the word-level simulator challenge and pre-challenge loops
(`runSimChalLoopWord`, `runSimPreLoopWord`) together with post-commitment continuation resumption
(`resumeAfterComWord`).
-/

@[expose] public section

namespace Cslib.Crypto.AnonymousToken.Unlinkability

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

section SimLoops

/-- Word-level challenge-spend simulator loop state. -/
structure WordSimChalState where
  /-- Issuer public signature verification key `pk`. -/
  pk : List Bool
  /-- Context `ctx`. -/
  ctx : List Bool
  /-- Active simulated note `(nf, bal, ref)`. -/
  noteAct : SimNote (List Bool)
  /-- Tracked balance on the opposite branch. -/
  balOther : ℕ
  /-- Tracked refund on the opposite branch. -/
  refOther : ℕ
  /-- Adversary state word `st`. -/
  st : List Bool
  /-- Challenge round index `j` (unary). -/
  j : ℕ

/-- Word encoding of `WordSimChalState`. -/
enc_structure encWordSimChalState : WordSimChalState where
  pk : encBits, ctx : encBits, noteAct : encSimNote, balOther : encNat, refOther : encNat,
  st : encBits, j : encUnary

attribute [fun_prop] encWordSimChalState_pk_polyTime encWordSimChalState_ctx_polyTime
  encWordSimChalState_noteAct_polyTime encWordSimChalState_balOther_polyTime
  encWordSimChalState_refOther_polyTime encWordSimChalState_st_polyTime
  encWordSimChalState_j_polyTime encWordSimChalState_mk_polyTime

/-- Captured inputs for the standalone simulator challenge loop `runSimChalLoopWord`. -/
structure WordSimChalArgs where
  /-- Security parameter `n` (unary). -/
  n : ℕ
  /-- Commitment key `ck`. -/
  ck : List Bool
  /-- Sampled dummy nullifier `dummyNf`. -/
  dummyNf : List Bool
  /-- Commitment replacement cutoff slot `cutoff` (unary). -/
  cutoff : ℕ
  /-- Remaining iterations `rem` (unary). -/
  rem : ℕ
  /-- Initial simulator challenge loop state. -/
  init : WordSimChalState

/-- Word encoding of `WordSimChalArgs`. -/
enc_structure encWordSimChalArgs : WordSimChalArgs where
  n : encUnary, ck : encBits, dummyNf : encBits, cutoff : encUnary, rem : encUnary,
  init : encWordSimChalState

attribute [fun_prop] encWordSimChalArgs_n_polyTime encWordSimChalArgs_ck_polyTime
  encWordSimChalArgs_dummyNf_polyTime encWordSimChalArgs_cutoff_polyTime
  encWordSimChalArgs_rem_polyTime encWordSimChalArgs_init_polyTime encWordSimChalArgs_mk_polyTime

/-- Loop state for the word-level simulator pre-challenge spend loop. -/
structure WordSimPreState where
  /-- Issuer public signature verification key `pk`. -/
  pk : List Bool
  /-- Context `ctx`. -/
  ctx : List Bool
  /-- Client `0` simulated note `(nf, bal, ref)`. -/
  note0 : SimNote (List Bool)
  /-- Client `1` simulated note `(nf, bal, ref)`. -/
  note1 : SimNote (List Bool)
  /-- Adversary state word `st`. -/
  st : List Bool
  /-- Pre-challenge round index `i` (unary). -/
  i : ℕ

/-- Word encoding of `WordSimPreState`. -/
enc_structure encWordSimPreState : WordSimPreState where
  pk : encBits, ctx : encBits, note0 : encSimNote, note1 : encSimNote, st : encBits, i : encUnary

attribute [fun_prop] encWordSimPreState_pk_polyTime encWordSimPreState_ctx_polyTime
  encWordSimPreState_note0_polyTime encWordSimPreState_note1_polyTime
  encWordSimPreState_st_polyTime encWordSimPreState_i_polyTime encWordSimPreState_mk_polyTime

/-- Captured inputs for the standalone simulator pre-challenge loop `runSimPreLoopWord`. -/
structure WordSimPreArgs where
  /-- Security parameter `n` (unary). -/
  n : ℕ
  /-- Commitment key `ck`. -/
  ck : List Bool
  /-- Sampled dummy nullifier `dummyNf`. -/
  dummyNf : List Bool
  /-- Challenge bit `b`. -/
  b : Bool
  /-- Commitment replacement cutoff slot `cutoff` (unary). -/
  cutoff : ℕ
  /-- Remaining iterations `rem` (unary). -/
  rem : ℕ
  /-- Initial simulator pre-challenge loop state. -/
  init : WordSimPreState

/-- Word encoding of `WordSimPreArgs`. -/
enc_structure encWordSimPreArgs : WordSimPreArgs where
  n : encUnary, ck : encBits, dummyNf : encBits, b : encBool, cutoff : encUnary, rem : encUnary,
  init : encWordSimPreState

attribute [fun_prop] encWordSimPreArgs_n_polyTime encWordSimPreArgs_ck_polyTime
  encWordSimPreArgs_dummyNf_polyTime encWordSimPreArgs_b_polyTime
  encWordSimPreArgs_cutoff_polyTime encWordSimPreArgs_rem_polyTime
  encWordSimPreArgs_init_polyTime encWordSimPreArgs_mk_polyTime

/-- Start the challenge phase at round zero, selecting the active note with the challenge bit
and carrying the other note's balance and refund. -/
def WordSimPreArgs.challengeArgs (a : WordSimPreArgs) (remaining : ℕ) (ps : WordSimPreState) :
    WordSimChalArgs :=
  let init (active other : SimNote (List Bool)) : WordSimChalState :=
    ⟨ps.pk, ps.ctx, active, other.bal, other.ref, ps.st, 0⟩
  { n := a.n, ck := a.ck, dummyNf := a.dummyNf, cutoff := a.cutoff, rem := remaining,
    init := if a.b then init ps.note1 ps.note0 else init ps.note0 ps.note1 }

/-- Context passed into the tail of `simChalLoopStepWord` after sampling `nfPrime` and `rPrime`. -/
structure WordSimChalCtx where
  /-- Loop arguments `(n, ck, dummyNf, cutoff, rem, init)`. -/
  args : WordSimChalArgs
  /-- Active challenge loop state. -/
  state : WordSimChalState
  /-- Decoded challenge spend choice `(debit, st)`. -/
  choice : ChallengeChoice (List Bool)
  /-- Sampled fresh nullifier `nfPrime`. -/
  nfPrime : List Bool
  /-- Sampled commitment opening randomness `rPrime`. -/
  rPrime : List Bool

/-- Word encoding of `WordSimChalCtx`. -/
enc_structure encWordSimChalCtx : WordSimChalCtx where
  args : encWordSimChalArgs, state : encWordSimChalState, choice : encChallengeChoice,
  nfPrime : encBits, rPrime : encBits

attribute [fun_prop] encWordSimChalCtx_args_polyTime encWordSimChalCtx_state_polyTime
  encWordSimChalCtx_choice_polyTime encWordSimChalCtx_nfPrime_polyTime
  encWordSimChalCtx_rPrime_polyTime encWordSimChalCtx_mk_polyTime

/-- Tail step of `simChalLoopStepWord` after sampling `nfPrime` and `rPrime`. -/
noncomputable def simChalStepAfterOpen (preRounds : ℕ → ℕ)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (adv : WordUnlinkAdversary) (c : WordSimChalCtx) : ProbComp (Option WordSimChalState) := do
  let a := c.args
  let cs := c.state
  let choice := c.choice
  let tPrime := cs.noteAct.bal + cs.noteAct.ref - choice.debit
  let idx := 2 + preRounds a.n + cs.j
  let msg : CommitMsg (List Bool) (List Bool) :=
    if idx < a.cutoff then ⟨a.dummyNf, cs.ctx, 0⟩ else ⟨c.nfPrime, cs.ctx, tPrime⟩
  let cPrime := Com.eval a.n a.ck (encCommitMsg msg) c.rPrime
  let stmtWord := encProofStatement
    (.spend ⟨cs.pk, cs.ctx, cs.noteAct.nf, choice.debit, cPrime⟩)
  let pi ← sys.simulate a.n a.ck stmtWord
  let rawResp ← adv.finalizeChallenge a.n cs.j choice.st cs.noteAct.nf choice.debit cPrime pi
  let resp := spendRespDecoder.decode rawResp
  if !(resp.refund < bound a.n && S.verify cs.pk (tag a.n cPrime resp.refund) resp.sig) then
    return none
  else
    return some {
      pk := cs.pk
      ctx := cs.ctx
      noteAct := ⟨c.nfPrime, tPrime, resp.refund⟩
      balOther := cs.balOther + cs.refOther - choice.debit
      refOther := resp.refund
      st := resp.st
      j := cs.j + 1
    }

private theorem mem_support_simSpendAfterOpen_some {α : Type}
    (simComp : ProbComp (List Bool)) (finComp : List Bool → ProbComp (List Bool))
    (boundVal : ℕ) (ver : ℕ → List Bool → Bool) (mkNext : SpendResp (List Bool) (List Bool) → α)
    (nextSt : α)
    (hmem : some nextSt ∈ (ProbComp.eval (do
      let pi ← simComp
      let rawResp ← finComp pi
      let resp := spendRespDecoder.decode rawResp
      if !(resp.refund < boundVal && ver resp.refund resp.sig) then
        return none
      else
        return some (mkNext resp))).support) :
    ∃ pi rawResp,
      pi ∈ (ProbComp.eval simComp).support ∧
      rawResp ∈ (ProbComp.eval (finComp pi)).support ∧
      (spendRespDecoder.decode rawResp).refund < boundVal ∧
      nextSt = mkNext (spendRespDecoder.decode rawResp) := by
  simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hmem
  rcases hmem with ⟨pi, hpi, rawResp, hraw, hres⟩
  by_cases hok : (spendRespDecoder.decode rawResp).refund < boundVal &&
      ver (spendRespDecoder.decode rawResp).refund (spendRespDecoder.decode rawResp).sig
  · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
      PMF.mem_support_pure_iff, Option.some.injEq] at hres
    have href : (spendRespDecoder.decode rawResp).refund < boundVal := by
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using ((Bool.and_eq_true _ _).mp hok).1
    exact ⟨pi, rawResp, hpi, hraw, href, hres⟩
  · have hokF : ((spendRespDecoder.decode rawResp).refund < boundVal &&
        ver (spendRespDecoder.decode rawResp).refund
          (spendRespDecoder.decode rawResp).sig) = false := Bool.eq_false_iff.mpr hok
    simp only [hokF, Bool.not_false, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff,
      reduceCtorEq] at hres

private theorem mem_support_simChalStepAfterOpen_some (preRounds : ℕ → ℕ)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (adv : WordUnlinkAdversary) (c : WordSimChalCtx) (nextSt : WordSimChalState)
    (hmem : some nextSt ∈ (ProbComp.eval
      (simChalStepAfterOpen preRounds Com tag S bound sys adv c)).support) :
    let tPrime := c.state.noteAct.bal + c.state.noteAct.ref - c.choice.debit
    let cPrime := Com.eval c.args.n c.args.ck (encCommitMsg
      (if 2 + preRounds c.args.n + c.state.j < c.args.cutoff then ⟨c.args.dummyNf, c.state.ctx, 0⟩
      else ⟨c.nfPrime, c.state.ctx, tPrime⟩)) c.rPrime
    ∃ pi rawResp,
      pi ∈ (ProbComp.eval (sys.simulate c.args.n c.args.ck
        (encProofStatement (.spend ⟨c.state.pk, c.state.ctx, c.state.noteAct.nf,
          c.choice.debit, cPrime⟩)))).support ∧
      rawResp ∈ (ProbComp.eval (adv.finalizeChallenge c.args.n c.state.j c.choice.st
        c.state.noteAct.nf c.choice.debit cPrime pi)).support ∧
      (spendRespDecoder.decode rawResp).refund < bound c.args.n ∧
      nextSt = {
        pk := c.state.pk
        ctx := c.state.ctx
        noteAct := ⟨c.nfPrime, tPrime, (spendRespDecoder.decode rawResp).refund⟩
        balOther := c.state.balOther + c.state.refOther - c.choice.debit
        refOther := (spendRespDecoder.decode rawResp).refund
        st := (spendRespDecoder.decode rawResp).st
        j := c.state.j + 1
      } := by
  intro tPrime cPrime
  exact mem_support_simSpendAfterOpen_some
    (sys.simulate c.args.n c.args.ck (encProofStatement
      (.spend ⟨c.state.pk, c.state.ctx, c.state.noteAct.nf, c.choice.debit, cPrime⟩)))
    (adv.finalizeChallenge c.args.n c.state.j c.choice.st c.state.noteAct.nf c.choice.debit
      cPrime)
    (bound c.args.n) (fun r s => S.verify c.state.pk (tag c.args.n cPrime r) s)
    (fun resp => {
      pk := c.state.pk, ctx := c.state.ctx
      noteAct := ⟨c.nfPrime, tPrime, resp.refund⟩
      balOther := c.state.balOther + c.state.refOther - c.choice.debit
      refOther := resp.refund, st := resp.st, j := c.state.j + 1
    })
    nextSt (by simpa only [simChalStepAfterOpen, tPrime, cPrime] using hmem)

private theorem isPPTOn_simChalStepAfterOpen (preRounds : ℕ → ℕ)
    (hpreRounds : ComputableInPolyTime preRounds encUnary encUnary)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encBits encNat)) encBits)
    (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (sys : WordProverSystem) (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    IsPPTOn encWordSimChalCtx (encOption encWordSimChalState)
      (simChalStepAfterOpen preRounds Com tag S bound sys adv) := by
  have := hadv.finalizeChallenge
  have := sys.simulate_ppt
  unfold simChalStepAfterOpen
  dsimp only
  fun_prop

/-- One step body of `simChalLoopStepWord` on active challenge loop state `cs`. -/
noncomputable def simChalLoopStepBody (preRounds : ℕ → ℕ)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (a : WordSimChalArgs) (cs : WordSimChalState) : ProbComp (Option WordSimChalState) := do
  let rawChoice ← adv.chooseChallenge a.n cs.j cs.st
  let choice := challengeChoiceDecoder.decode rawChoice
  let okAct := spendAdmissible (bound a.n) cs.noteAct.bal cs.noteAct.ref choice.debit
  let okOther := spendAdmissible (bound a.n) cs.balOther cs.refOther choice.debit
  if !(okAct && okOther) then
    return none
  else
    let nfPrime ← nfGen a.n
    let rPrime ← Com.openSample a.n
    simChalStepAfterOpen preRounds Com tag S bound sys adv ⟨a, cs, choice, nfPrime, rPrime⟩

private theorem isPPTOn_simChalLoopStepBody (preRounds : ℕ → ℕ)
    (hpreRounds : ComputableInPolyTime preRounds encUnary encUnary)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encBits encNat)) encBits)
    (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (sys : WordProverSystem) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    IsPPTOn (encProd encWordSimChalArgs encWordSimChalState) (encOption encWordSimChalState)
      (fun p => simChalLoopStepBody preRounds Com tag S bound sys nfGen adv p.1 p.2) := by
  have hafter := isPPTOn_simChalStepAfterOpen preRounds hpreRounds Com tag htag S bound hbound
    sys adv hadv
  have := hadv.chooseChallenge
  have := Com.openSample_ppt
  unfold simChalLoopStepBody
  dsimp only
  fun_prop

/-- Iteration step of `runSimChalLoopWord` on `Option WordSimChalState`. -/
noncomputable def simChalLoopStepWord (preRounds : ℕ → ℕ)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (a : WordSimChalArgs) : Option WordSimChalState → ProbComp (Option WordSimChalState)
  | none => return none
  | some cs => simChalLoopStepBody preRounds Com tag S bound sys nfGen adv a cs

private theorem isPPTOn_simChalLoopStepWord (preRounds : ℕ → ℕ)
    (hpreRounds : ComputableInPolyTime preRounds encUnary encUnary)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encBits encNat)) encBits)
    (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (sys : WordProverSystem) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    IsPPTOn (encProd encWordSimChalArgs (encOption encWordSimChalState))
      (encOption encWordSimChalState)
      (fun p => simChalLoopStepWord preRounds Com tag S bound sys nfGen adv p.1 p.2) := by
  have hbody := isPPTOn_simChalLoopStepBody preRounds hpreRounds Com tag htag S bound hbound
    sys nfGen hnfGen adv hadv
  exact (IsPPTOn.optionElimWithInput
    (opt := fun p : WordSimChalArgs × Option WordSimChalState => p.2)
    (onNone := fun _ => return none)
    (onSome := fun p cs => simChalLoopStepBody preRounds Com tag S bound sys nfGen adv p.1 cs)
    (by fun_prop) (by fun_prop) (by fun_prop)).congr
      fun p => by rcases p with ⟨_, _ | _⟩ <;> rfl

/-- Standalone word-level simulator challenge loop matching `challengeLoopSim`. -/
noncomputable def runSimChalLoopWord (preRounds : ℕ → ℕ)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (a : WordSimChalArgs) : ProbComp Bool := do
  let res? ← OracleComp.iterate a.rem
    (simChalLoopStepWord preRounds Com tag S bound sys nfGen adv a) (some a.init)
  match res? with
  | none => return false
  | some cs => adv.guess a.n cs.st

/-- Unary size bounds on note fields and the additive growth of the adversary's word per spend. -/
private structure SimLoopBounds {A : Type} (input : A ↪ List Bool) where
  nf : A → ℕ
  bal : A → ℕ
  ref : A → ℕ
  step : A → ℕ
  nf_poly : ComputableInPolyTime nf input encUnary
  bal_poly : ComputableInPolyTime bal input encUnary
  ref_poly : ComputableInPolyTime ref input encUnary
  step_poly : ComputableInPolyTime step input encUnary

attribute [local fun_prop] SimLoopBounds.nf_poly SimLoopBounds.bal_poly
  SimLoopBounds.ref_poly SimLoopBounds.step_poly

private def SimLoopBounds.noteSize {A : Type} {input : A ↪ List Bool}
    (caps : SimLoopBounds input) (a : A) : ℕ :=
  simNoteMax (caps.nf a) (caps.bal a) (caps.ref a)

private def simChalNfCap (cnf dnf : ℕ) (a : WordSimChalArgs) : ℕ :=
  max (max a.init.noteAct.nf.length a.dummyNf.length) (cnf * (a.n + 1) ^ dnf)

private def simChalBalCap (cb db : ℕ) (a : WordSimChalArgs) : ℕ :=
  max (max (encNat a.init.noteAct.bal).length (encNat a.init.balOther).length)
    (cb * (a.n + 1) ^ db)

private def simChalRefCap (cb db : ℕ) (a : WordSimChalArgs) : ℕ :=
  max (max (encNat a.init.noteAct.ref).length (encNat a.init.refOther).length)
    (cb * (a.n + 1) ^ db)

private def simChalBounds (cnf dnf copen dopen cb db ceval deval cpi dpi cg dg : ℕ) :
    SimLoopBounds encWordSimChalArgs where
  nf := simChalNfCap cnf dnf
  nf_poly := by unfold simChalNfCap; fun_prop
  bal := simChalBalCap cb db
  bal_poly := by unfold simChalBalCap; fun_prop
  ref := simChalRefCap cb db
  ref_poly := by unfold simChalRefCap; fun_prop
  step := fun a => simSpendGrowth ceval deval cpi dpi cg dg a.n a.ck.length a.init.pk.length
    a.init.ctx.length (a.init.j + a.rem) (simChalNfCap cnf dnf a)
    (cb * (a.n + 1) ^ db) (copen * (a.n + 1) ^ dopen)
  step_poly := by
    unfold simSpendGrowth simChalNfCap spendStepMax simPiMax simQMax simComMax
    fun_prop

private def simChalWithin (caps : SimLoopBounds encWordSimChalArgs) (a : WordSimChalArgs)
    (idx : ℕ) (cs : WordSimChalState) : Prop :=
  cs.pk = a.init.pk ∧ cs.ctx = a.init.ctx ∧ cs.j = a.init.j + idx ∧
    simNoteWithin (caps.nf a) (caps.bal a) (caps.ref a) cs.noteAct ∧
    (encNat cs.balOther).length ≤ caps.bal a ∧ (encNat cs.refOther).length ≤ caps.ref a ∧
    cs.st.length ≤ a.init.st.length + idx * caps.step a

private def simChalStateSize (caps : SimLoopBounds encWordSimChalArgs) (a : WordSimChalArgs) : ℕ :=
  2 * a.init.pk.length + 2 * a.init.ctx.length + 2 * caps.noteSize a +
    2 * caps.bal a + 2 * caps.ref a + 2 * (a.init.st.length + a.rem * caps.step a) +
    (a.init.j + a.rem) + 6

private theorem simChalWithin_length {caps : SimLoopBounds encWordSimChalArgs}
    {idx : ℕ}
    {a : WordSimChalArgs} {cs : WordSimChalState} (hidx : idx ≤ a.rem)
    (hs : simChalWithin caps a idx cs) :
    (encWordSimChalState cs).length ≤
      simChalStateSize caps a := by
  rcases hs with ⟨hpk, hctx, hj, hn, hbalO, hrefO, hst⟩
  have hsn : (encSimNote cs.noteAct).length ≤ caps.noteSize a :=
    length_encSimNote_le hn
  have hj' : cs.j ≤ a.init.j + a.rem := by omega
  have hst' : cs.st.length ≤ a.init.st.length + a.rem * caps.step a :=
    hst.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hidx) _)
  enc_len [encWordSimChalState_apply, simChalStateSize, hpk, hctx]

private theorem exists_simChalSpendBounds (preRounds : ℕ → ℕ)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (hbound : ComputableInPolyTime bound encUnary encNat)
    (sys : WordProverSystem) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    ∃ caps : SimLoopBounds encWordSimChalArgs, ∀ a,
      a.dummyNf.length ≤ caps.nf a ∧ simChalWithin caps a 0 a.init ∧
      ∀ (idx : ℕ) (cs : WordSimChalState), idx < a.rem → simChalWithin caps a idx cs →
        ∀ choiceWord ∈ (ProbComp.eval (adv.chooseChallenge a.n cs.j cs.st)).support,
        let choice := challengeChoiceDecoder.decode choiceWord
        (spendAdmissible (bound a.n) cs.noteAct.bal cs.noteAct.ref choice.debit &&
          spendAdmissible (bound a.n) cs.balOther cs.refOther choice.debit) = true →
        ∀ nfPrime ∈ (ProbComp.eval (nfGen a.n)).support,
          nfPrime.length ≤ caps.nf a ∧
          (encNat (cs.noteAct.bal + cs.noteAct.ref - choice.debit)).length ≤ caps.bal a ∧
          (encNat choice.debit).length ≤ caps.bal a ∧
          choice.st.length ≤ a.init.st.length + a.rem * caps.step a ∧
          ∀ rPrime ∈ (ProbComp.eval (Com.openSample a.n)).support, ∀ nextSt,
            some nextSt ∈ (ProbComp.eval
              (simChalStepAfterOpen preRounds Com tag S bound sys adv
                ⟨a, cs, choice, nfPrime, rPrime⟩)).support →
            simChalWithin caps a (idx + 1) nextSt := by
  obtain ⟨cnf, dnf, hnfLen⟩ := hnfGen.length_le
  obtain ⟨copen, dopen, hopenLen⟩ := Com.openSample_ppt.length_le
  obtain ⟨cb, db, hbLen⟩ := hbound.polyBounded_length.exists_le
  obtain ⟨ceval, deval, hevalLen⟩ := Com.eval_polyTime.polyBounded_length.exists_le
  obtain ⟨cpi, dpi, hpiLen⟩ := sys.simulate_ppt.length_le
  obtain ⟨cg, dg, _, _, hchgGrow, hfinGrow⟩ := hadv.exists_state_growth
  let caps := simChalBounds cnf dnf copen dopen cb db ceval deval cpi dpi cg dg
  refine ⟨caps, fun a => ⟨(le_max_right _ _).trans (le_max_left _ _), ?_, ?_⟩⟩
  · refine ⟨rfl, rfl, (Nat.add_zero _).symm, ⟨?_, ?_, ?_⟩, ?_, ?_, by simp⟩
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
  · intro idx cs hidx hs choiceWord hchW choice hguard nfPrime hnfP
    rcases hs with ⟨hpk, hctx, hj, hn, hbalO, hrefO, hst⟩
    have hbndLen : (encNat (bound a.n)).length ≤ cb * (a.n + 1) ^ db := by
      simpa only [encUnary_apply, List.length_replicate] using hbLen a.n
    have hdn : a.dummyNf.length ≤ caps.nf a := (le_max_right _ _).trans (le_max_left _ _)
    have hctxL : cs.ctx.length = a.init.ctx.length := congrArg List.length hctx
    have hokAct :
        spendAdmissible (bound a.n) cs.noteAct.bal cs.noteAct.ref choice.debit = true :=
      ((Bool.and_eq_true _ _).mp hguard).1
    have hokOth :
        spendAdmissible (bound a.n) cs.balOther cs.refOther choice.debit = true :=
      ((Bool.and_eq_true _ _).mp hguard).2
    simp only [spendAdmissible, decide_eq_true_eq] at hokOth
    have hjLt : cs.j ≤ a.init.j + a.rem := by omega
    have hnfCapLe : cnf * (a.n + 1) ^ dnf ≤ caps.nf a := le_max_right _ _
    obtain ⟨hnfPLen, htPLen, hdebLen, hchSt_raw⟩ := simSpend_choice_bounds
      (hnfLen a.n nfPrime hnfP) hnfCapLe (hbLen a.n) hokAct
      (hchgGrow a.n cs.j cs.st choiceWord hchW) hjLt hidx hst
      (by dsimp only [caps, simChalBounds, simSpendGrowth, spendStepMax]; omega)
    simp only [encBits_apply] at hnfPLen
    refine ⟨hnfPLen, htPLen.trans (le_max_right _ _), hdebLen.trans (le_max_right _ _),
      hchSt_raw, ?_⟩
    intro rPrime hrP nextSt hnext
    obtain ⟨pi, rawResp, hpi, hraw, hrefNew, rfl⟩ :=
      mem_support_simChalStepAfterOpen_some preRounds Com tag S bound sys adv _ _ hnext
    let mPrime : List Bool := encCommitMsg
      (if 2 + preRounds a.n + cs.j < a.cutoff then ⟨a.dummyNf, cs.ctx, 0⟩
      else ⟨nfPrime, cs.ctx, cs.noteAct.bal + cs.noteAct.ref - choice.debit⟩)
    let cPrime := Com.eval a.n a.ck mPrime rPrime
    obtain ⟨href_raw, hstNext⟩ := simStep_iteCommit_bounds
      (2 + preRounds a.n + cs.j < a.cutoff)
      (hopenLen a.n rPrime hrP) le_rfl (hbLen a.n) hrefNew hdn hnfPLen htPLen hdebLen
      rfl (congrArg List.length hpk) hctxL hn.1 (by omega) hst
      (hevalLen (a.n, a.ck, mPrime, rPrime)) (hpiLen _ pi hpi)
      (hchgGrow a.n cs.j cs.st choiceWord hchW)
      (hfinGrow a.n cs.j choice.st cs.noteAct.nf choice.debit cPrime pi rawResp hraw)
    have hrefLen' : (encNat (spendRespDecoder.decode rawResp).refund).length ≤ caps.ref a :=
      href_raw.trans (le_max_right _ _)
    have hbalOLen :
        (encNat (cs.balOther + cs.refOther - choice.debit)).length ≤ caps.bal a :=
      ((length_encNat_mono hokOth.2.2.le).trans hbndLen).trans (le_max_right _ _)
    exact ⟨hpk, hctx, by rw [hj, Nat.add_assoc],
      ⟨hnfPLen, htPLen.trans (le_max_right _ _), hrefLen'⟩, hbalOLen, hrefLen', hstNext⟩

private theorem isPPTOn_runSimChalLoopWord (preRounds : ℕ → ℕ)
    (hpreRounds : ComputableInPolyTime preRounds encUnary encUnary)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encBits encNat)) encBits)
    (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (sys : WordProverSystem) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    IsPPTOn encWordSimChalArgs encBool
      (runSimChalLoopWord preRounds Com tag S bound sys nfGen adv) := by
  obtain ⟨caps, hcaps⟩ :=
    exists_simChalSpendBounds preRounds Com tag S bound hbound sys nfGen hnfGen adv hadv
  let stateSize (a : WordSimChalArgs) := simChalStateSize caps a + 1
  let inv : WordSimChalArgs → ℕ → Option WordSimChalState → Prop := fun a idx s? =>
    match s? with
    | none => True
    | some cs => simChalWithin caps a idx cs
  have hcount : ComputableInPolyTime (fun a : WordSimChalArgs => a.rem)
      encWordSimChalArgs encUnary := by fun_prop
  have hinit : ComputableInPolyTime (fun a : WordSimChalArgs => some a.init)
      encWordSimChalArgs (encOption encWordSimChalState) := by fun_prop
  have hstep := isPPTOn_simChalLoopStepWord preRounds hpreRounds Com tag htag S bound hbound
    sys nfGen hnfGen adv hadv
  have hbase : ∀ a, inv a 0 (some a.init) :=
    fun a => (hcaps a).2.1
  have hpres : ∀ a idx st? (hi : idx < a.rem) (hs : inv a idx st?) next,
      next ∈ (ProbComp.eval
        (simChalLoopStepWord preRounds Com tag S bound sys nfGen adv a st?)).support →
      inv a (idx + 1) next := by
    intro a idx st? hi hs next hnext
    cases st? with
    | none =>
      simp only [simChalLoopStepWord, ProbComp.eval_pure, PMF.support_pure,
        Set.mem_singleton_iff] at hnext
      subst hnext
      trivial
    | some cs =>
      simp only [simChalLoopStepWord, simChalLoopStepBody, ProbComp.eval_bind,
        PMF.mem_support_bind_iff] at hnext
      rcases hnext with ⟨rawChoice, hrawChoice, hrest⟩
      let choice := challengeChoiceDecoder.decode rawChoice
      by_cases hadm :
          spendAdmissible (bound a.n) cs.noteAct.bal cs.noteAct.ref choice.debit &&
            spendAdmissible (bound a.n) cs.balOther cs.refOther choice.debit
      · simp only [hadm, choice, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          ProbComp.eval_bind, PMF.mem_support_bind_iff] at hrest
        rcases hrest with ⟨nfPrime, hnfP, rPrime, hrP, hstep⟩
        cases next with
        | none => trivial
        | some nextSt =>
          obtain ⟨_, _, _, _, hcontinue⟩ :=
            (hcaps a).2.2 idx cs hi hs rawChoice hrawChoice hadm nfPrime hnfP
          exact hcontinue rPrime hrP nextSt hstep
      · simp only [hadm, choice, Bool.not_false, ↓reduceIte, ProbComp.eval_pure,
          PMF.support_pure, Set.mem_singleton_iff] at hrest
        subst hrest
        trivial
  have hSizePoly : ComputableInPolyTime stateSize encWordSimChalArgs encUnary := by
    dsimp only [stateSize, simChalStateSize, SimLoopBounds.noteSize, simNoteMax]
    fun_prop
  have hSizeInv : ∀ a idx st?, idx ≤ a.rem → inv a idx st? →
      ((encOption encWordSimChalState) st?).length ≤ stateSize a := by
    intro a idx st? hi hs
    cases st? with
    | none => enc_len [stateSize]
    | some cs =>
      exact Nat.add_le_add_right (simChalWithin_length hi hs) 1
  have hloop := (IsPPTOn.iterateWith_spec (input := encWordSimChalArgs)
    (stateEncoding := encOption encWordSimChalState) (step := fun a =>
      simChalLoopStepWord preRounds Com tag S bound sys nfGen adv a)
    hcount hinit hstep inv hbase hpres
    (ComputableInPolyTime.polyBounded hSizePoly) hSizeInv).1
  have hguess : IsPPTOn (encProd encWordSimChalArgs (encOption encWordSimChalState)) encBool
      fun p => match p.2 with
        | none => return false
        | some cs => adv.guess p.1.n cs.st :=
    (IsPPTOn.optionElimWithInput
      (opt := fun p : WordSimChalArgs × Option WordSimChalState => p.2)
      (onNone := fun _ => pure false)
      (onSome := fun p cs => adv.guess p.1.n cs.st)
      (by fun_prop) (by fun_prop) (by have := hadv.guess; fun_prop)).congr
        fun p => by cases p.2 <;> rfl
  exact IsPPTOn.bind_pair hloop hguess

private theorem simChalLoopStepWord_eq {preRounds : ℕ → ℕ}
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (n : ℕ) (ck dummyNf : List Bool) (cutoff rem1 rem2 : ℕ)
    (init1 init2 : WordSimChalState) :
    simChalLoopStepWord preRounds Com tag S bound sys nfGen adv
        ⟨n, ck, dummyNf, cutoff, rem1, init1⟩ =
      simChalLoopStepWord preRounds Com tag S bound sys nfGen adv
        ⟨n, ck, dummyNf, cutoff, rem2, init2⟩ := by
  funext s?
  cases s? <;> simp only [simChalLoopStepWord, simChalLoopStepBody, simChalStepAfterOpen]

private theorem run_simChalLoopIterate_eq {preRounds challengeSpends : ℕ → ℕ}
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (n : ℕ) (ck dummyNf pk ctx : List Bool) (cutoff rem : ℕ) (hrem : rem ≤ challengeSpends n)
    (noteAct : SimNote (List Bool)) (balOther refOther : ℕ) (st : List Bool) :
    ProbComp.eval (runSimChalLoopWord preRounds Com tag S bound sys nfGen adv
      ⟨n, ck, dummyNf, cutoff, rem,
        ⟨pk, ctx, noteAct, balOther, refOther, st, challengeSpends n - rem⟩⟩) =
      ProbComp.eval (challengeLoopSim
        ⟨Com.openingCommitment n, nfGen n, tag n, S.toScheme n, bound n, sys.prover n, ck, dummyNf⟩
        (adv.toTyped (preRounds n) (challengeSpends n) n) pk ctx cutoff rem hrem
        noteAct balOther refOther st) := by
  induction rem generalizing noteAct balOther refOther st with
  | zero =>
    simp [runSimChalLoopWord, challengeLoopSim, OracleComp.iterate_zero,
      WordUnlinkAdversary.toTyped]
  | succ rem' ih =>
    simp only [runSimChalLoopWord]
    rw [OracleComp.iterate_succ_bind]
    simp only [bind_assoc, challengeLoopSim, simChalLoopStepWord, simChalLoopStepBody,
      WordUnlinkAdversary.toTyped, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map,
      Function.comp_def]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun rawChoice _ => ?_
    let choice := challengeChoiceDecoder.decode rawChoice
    by_cases hadm : spendAdmissible (bound n) noteAct.bal noteAct.ref choice.debit &&
        spendAdmissible (bound n) balOther refOther choice.debit
    · dsimp only [choice] at hadm ⊢
      simp only [hadm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
        PMF.bind_bind]
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun nfPrime _ => ?_
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun rPrime _ => ?_
      dsimp only [simChalStepAfterOpen]
      simp only [ProbComp.eval_bind, PMF.bind_bind, WordProverSystem.prover, ProbComp.eval_map]
      simp_rw [eval_ite_pure_option_bind, apply_ite ProbComp.eval]
      let cPrime := Com.eval n ck (encCommitMsg
        (if 2 + preRounds n + (challengeSpends n - (rem' + 1)) < cutoff
          then ⟨dummyNf, ctx, 0⟩
          else ⟨nfPrime, ctx, noteAct.bal + noteAct.ref - choice.debit⟩)) rPrime
      have hcEq : (Com.openingCommitment n).eval ck
          (if 2 + preRounds n + (challengeSpends n - (rem' + 1)) < cutoff
            then ⟨dummyNf, ctx, 0⟩
            else ⟨nfPrime, ctx,
              noteAct.bal + noteAct.ref - (challengeChoiceDecoder.decode rawChoice).debit⟩)
          rPrime = cPrime := rfl
      conv_rhs => simp only [hcEq]
      refine simSpendAfterOpen_bind_congr S tag bound n pk cPrime
        (sys.simulate n ck
          (encProofStatement (.spend ⟨pk, ctx, noteAct.nf, choice.debit, cPrime⟩)))
        (fun pi => adv.finalizeChallenge n (challengeSpends n - (rem' + 1)) choice.st
          noteAct.nf choice.debit cPrime pi)
        ((ProbComp.eval (OracleComp.iterate rem'
          (simChalLoopStepWord preRounds Com tag S bound sys nfGen adv
            ⟨n, ck, dummyNf, cutoff, rem' + 1,
              ⟨pk, ctx, noteAct, balOther, refOther, st, challengeSpends n - (rem' + 1)⟩⟩)
          none)).bind fun a => ProbComp.eval (match a with
            | none => pure false
            | some cs => adv.guess n cs.st))
        (fun resp => (ProbComp.eval (OracleComp.iterate rem'
          (simChalLoopStepWord preRounds Com tag S bound sys nfGen adv
            ⟨n, ck, dummyNf, cutoff, rem' + 1,
              ⟨pk, ctx, noteAct, balOther, refOther, st, challengeSpends n - (rem' + 1)⟩⟩)
          (some ⟨pk, ctx, ⟨nfPrime, noteAct.bal + noteAct.ref - choice.debit, resp.refund⟩,
            balOther + refOther - choice.debit, resp.refund, resp.st,
            challengeSpends n - (rem' + 1) + 1⟩))).bind fun a =>
          ProbComp.eval (match a with
            | none => pure false
            | some cs => adv.guess n cs.st))
        (fun resp => challengeLoopSim
          ⟨Com.openingCommitment n, nfGen n, tag n, S.toScheme n, bound n, sys.prover n, ck,
            dummyNf⟩
          (adv.toTyped (preRounds n) (challengeSpends n) n) pk ctx cutoff rem'
          (Nat.le_of_succ_le hrem)
          ⟨nfPrime, noteAct.bal + noteAct.ref - choice.debit, resp.refund⟩
          (balOther + refOther - choice.debit) resp.refund resp.st)
        ?_ ?_
      · intro rawResp _ _
        let resp := spendRespDecoder.decode rawResp
        have hsub : challengeSpends n - (rem' + 1) + 1 = challengeSpends n - rem' := by omega
        rw [simChalLoopStepWord_eq Com tag S bound sys nfGen adv n ck dummyNf cutoff
          (rem' + 1) rem' _ ⟨pk, ctx, ⟨nfPrime, noteAct.bal + noteAct.ref - choice.debit,
            resp.refund⟩, balOther + refOther - choice.debit, resp.refund, resp.st,
            challengeSpends n - rem'⟩]
        simpa only [runSimChalLoopWord, ProbComp.eval_bind, hsub] using
          ih (by omega) ⟨nfPrime, noteAct.bal + noteAct.ref - choice.debit, resp.refund⟩
            (balOther + refOther - choice.debit) resp.refund resp.st
      · rw [OracleComp.iterate_eq_pure rem'
          (simChalLoopStepWord preRounds Com tag S bound sys nfGen adv _) none rfl]
        simp [ProbComp.eval_pure]
    · dsimp only [choice] at hadm ⊢
      simp only [hadm, Bool.not_false, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
      rw [OracleComp.iterate_eq_pure rem'
        (simChalLoopStepWord preRounds Com tag S bound sys nfGen adv _) none rfl]
      simp only [ProbComp.eval_pure, PMF.pure_bind]

/-- Context passed into the tail of `simPreLoopStepWord` after sampling `nfPrime` and `rPrime`. -/
structure WordSimPreCtx where
  /-- Loop arguments `(n, ck, dummyNf, b, cutoff, rem, init)`. -/
  args : WordSimPreArgs
  /-- Pre-challenge loop state. -/
  state : WordSimPreState
  /-- Decoded pre-challenge spend choice `(client, debit, st)`. -/
  choice : PreSpendChoice (List Bool)
  /-- Sampled fresh nullifier `nfPrime`. -/
  nfPrime : List Bool
  /-- Sampled commitment opening randomness `rPrime`. -/
  rPrime : List Bool

/-- Word encoding of `WordSimPreCtx`. -/
enc_structure encWordSimPreCtx : WordSimPreCtx where
  args : encWordSimPreArgs, state : encWordSimPreState, choice : encPreSpendChoice,
  nfPrime : encBits, rPrime : encBits

attribute [fun_prop] encWordSimPreCtx_args_polyTime encWordSimPreCtx_state_polyTime
  encWordSimPreCtx_choice_polyTime encWordSimPreCtx_nfPrime_polyTime
  encWordSimPreCtx_rPrime_polyTime encWordSimPreCtx_mk_polyTime

/-- Tail step of `simPreLoopStepWord` after sampling `nfPrime` and `rPrime`. -/
noncomputable def simPreStepAfterOpen
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (adv : WordUnlinkAdversary) (c : WordSimPreCtx) : ProbComp (Option WordSimPreState) := do
  let a := c.args
  let ps := c.state
  let choice := c.choice
  let noteSel := if choice.client then ps.note1 else ps.note0
  let tPrime := noteSel.bal + noteSel.ref - choice.debit
  let idx := 2 + ps.i
  let msg : CommitMsg (List Bool) (List Bool) :=
    if idx < a.cutoff then ⟨a.dummyNf, ps.ctx, 0⟩ else ⟨c.nfPrime, ps.ctx, tPrime⟩
  let cPrime := Com.eval a.n a.ck (encCommitMsg msg) c.rPrime
  let stmtWord := encProofStatement
    (.spend ⟨ps.pk, ps.ctx, noteSel.nf, choice.debit, cPrime⟩)
  let pi ← sys.simulate a.n a.ck stmtWord
  let rawResp ← adv.finalizePre a.n ps.i choice.st noteSel.nf choice.debit cPrime pi
  let resp := spendRespDecoder.decode rawResp
  if !(resp.refund < bound a.n && S.verify ps.pk (tag a.n cPrime resp.refund) resp.sig) then
    return none
  else
    let noteUpdated : SimNote (List Bool) := ⟨c.nfPrime, tPrime, resp.refund⟩
    let note0' := if choice.client then ps.note0 else noteUpdated
    let note1' := if choice.client then noteUpdated else ps.note1
    return some {
      pk := ps.pk
      ctx := ps.ctx
      note0 := note0'
      note1 := note1'
      st := resp.st
      i := ps.i + 1
    }

private theorem mem_support_simPreStepAfterOpen_some
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (adv : WordUnlinkAdversary) (c : WordSimPreCtx) (nextSt : WordSimPreState)
    (hmem : some nextSt ∈ (ProbComp.eval
      (simPreStepAfterOpen Com tag S bound sys adv c)).support) :
    let noteSel := if c.choice.client then c.state.note1 else c.state.note0
    let tPrime := noteSel.bal + noteSel.ref - c.choice.debit
    let cPrime := Com.eval c.args.n c.args.ck (encCommitMsg
      (if 2 + c.state.i < c.args.cutoff then ⟨c.args.dummyNf, c.state.ctx, 0⟩
      else ⟨c.nfPrime, c.state.ctx, tPrime⟩)) c.rPrime
    ∃ pi rawResp,
      pi ∈ (ProbComp.eval (sys.simulate c.args.n c.args.ck (encProofStatement
        (.spend ⟨c.state.pk, c.state.ctx, noteSel.nf, c.choice.debit, cPrime⟩)))).support ∧
      rawResp ∈ (ProbComp.eval (adv.finalizePre c.args.n c.state.i c.choice.st noteSel.nf
        c.choice.debit cPrime pi)).support ∧
      (spendRespDecoder.decode rawResp).refund < bound c.args.n ∧
      nextSt = {
        pk := c.state.pk
        ctx := c.state.ctx
        note0 := if c.choice.client then c.state.note0
          else ⟨c.nfPrime, tPrime, (spendRespDecoder.decode rawResp).refund⟩
        note1 := if c.choice.client
          then ⟨c.nfPrime, tPrime, (spendRespDecoder.decode rawResp).refund⟩
          else c.state.note1
        st := (spendRespDecoder.decode rawResp).st
        i := c.state.i + 1
      } := by
  intro noteSel tPrime cPrime
  exact mem_support_simSpendAfterOpen_some
    (sys.simulate c.args.n c.args.ck (encProofStatement
      (.spend ⟨c.state.pk, c.state.ctx, noteSel.nf, c.choice.debit, cPrime⟩)))
    (adv.finalizePre c.args.n c.state.i c.choice.st noteSel.nf c.choice.debit cPrime)
    (bound c.args.n) (fun r s => S.verify c.state.pk (tag c.args.n cPrime r) s)
    (fun resp => {
      pk := c.state.pk, ctx := c.state.ctx
      note0 := if c.choice.client then c.state.note0 else ⟨c.nfPrime, tPrime, resp.refund⟩
      note1 := if c.choice.client then ⟨c.nfPrime, tPrime, resp.refund⟩ else c.state.note1
      st := resp.st, i := c.state.i + 1
    })
    nextSt (by simpa only [simPreStepAfterOpen, noteSel, tPrime, cPrime] using hmem)

private theorem isPPTOn_simPreStepAfterOpen
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encBits encNat)) encBits)
    (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (sys : WordProverSystem) (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    IsPPTOn encWordSimPreCtx (encOption encWordSimPreState)
      (simPreStepAfterOpen Com tag S bound sys adv) := by
  have := hadv.finalizePre
  have := sys.simulate_ppt
  unfold simPreStepAfterOpen
  dsimp only
  fun_prop

/-- One step body of `simPreLoopStepWord` on active pre-challenge state `ps`. -/
noncomputable def simPreLoopStepBody
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (a : WordSimPreArgs) (ps : WordSimPreState) : ProbComp (Option WordSimPreState) := do
  let rawChoice ← adv.choosePre a.n ps.i ps.st
  let choice := preSpendChoiceDecoder.decode rawChoice
  let noteSel := if choice.client then ps.note1 else ps.note0
  if !spendAdmissible (bound a.n) noteSel.bal noteSel.ref choice.debit then
    return none
  else
    let nfPrime ← nfGen a.n
    let rPrime ← Com.openSample a.n
    simPreStepAfterOpen Com tag S bound sys adv ⟨a, ps, choice, nfPrime, rPrime⟩

private theorem isPPTOn_simPreLoopStepBody
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encBits encNat)) encBits)
    (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (sys : WordProverSystem) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    IsPPTOn (encProd encWordSimPreArgs encWordSimPreState) (encOption encWordSimPreState)
      (fun p => simPreLoopStepBody Com tag S bound sys nfGen adv p.1 p.2) := by
  have hafter := isPPTOn_simPreStepAfterOpen Com tag htag S bound hbound sys adv hadv
  have := hadv.choosePre
  have := Com.openSample_ppt
  unfold simPreLoopStepBody
  dsimp only
  fun_prop

/-- Iteration step of `runSimPreLoopWord` on `Option WordSimPreState`. -/
noncomputable def simPreLoopStepWord
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (a : WordSimPreArgs) : Option WordSimPreState → ProbComp (Option WordSimPreState)
  | none => return none
  | some ps => simPreLoopStepBody Com tag S bound sys nfGen adv a ps

private theorem isPPTOn_simPreLoopStepWord
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encBits encNat)) encBits)
    (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (sys : WordProverSystem) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    IsPPTOn (encProd encWordSimPreArgs (encOption encWordSimPreState))
      (encOption encWordSimPreState)
      (fun p => simPreLoopStepWord Com tag S bound sys nfGen adv p.1 p.2) := by
  have hbody := isPPTOn_simPreLoopStepBody Com tag htag S bound hbound sys nfGen hnfGen adv hadv
  exact (IsPPTOn.optionElimWithInput
    (opt := fun p : WordSimPreArgs × Option WordSimPreState => p.2)
    (onNone := fun _ => return none)
    (onSome := fun p ps => simPreLoopStepBody Com tag S bound sys nfGen adv p.1 ps)
    (by fun_prop) (by fun_prop) (by fun_prop)).congr
      fun p => by rcases p with ⟨_, _ | _⟩ <;> rfl

/-- Standalone word-level simulator pre-challenge loop followed by `runSimChalLoopWord`. -/
noncomputable def runSimPreLoopWord
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool))
    (preRounds challengeSpends : ℕ → ℕ) (adv : WordUnlinkAdversary)
    (a : WordSimPreArgs) : ProbComp Bool := do
  let res? ← OracleComp.iterate a.rem (simPreLoopStepWord Com tag S bound sys nfGen adv a)
    (some a.init)
  match res? with
  | none => return false
  | some ps =>
    runSimChalLoopWord preRounds Com tag S bound sys nfGen adv
      (a.challengeArgs (challengeSpends a.n) ps)

private def simPreNfCap (cnf dnf : ℕ) (a : WordSimPreArgs) : ℕ :=
  max (max (max a.init.note0.nf.length a.init.note1.nf.length) a.dummyNf.length)
    (cnf * (a.n + 1) ^ dnf)

private def simPreBalCap (cb db : ℕ) (a : WordSimPreArgs) : ℕ :=
  max (max (encNat a.init.note0.bal).length (encNat a.init.note1.bal).length)
    (cb * (a.n + 1) ^ db)

private def simPreRefCap (cb db : ℕ) (a : WordSimPreArgs) : ℕ :=
  max (max (encNat a.init.note0.ref).length (encNat a.init.note1.ref).length)
    (cb * (a.n + 1) ^ db)

private def simPreBounds (cnf dnf copen dopen cb db ceval deval cpi dpi cg dg : ℕ) :
    SimLoopBounds encWordSimPreArgs where
  nf := simPreNfCap cnf dnf
  nf_poly := by unfold simPreNfCap; fun_prop
  bal := simPreBalCap cb db
  bal_poly := by unfold simPreBalCap; fun_prop
  ref := simPreRefCap cb db
  ref_poly := by unfold simPreRefCap; fun_prop
  step := fun a => simSpendGrowth ceval deval cpi dpi cg dg a.n a.ck.length a.init.pk.length
    a.init.ctx.length (a.init.i + a.rem) (simPreNfCap cnf dnf a)
    (cb * (a.n + 1) ^ db) (copen * (a.n + 1) ^ dopen)
  step_poly := by
    unfold simSpendGrowth simPreNfCap spendStepMax simPiMax simQMax simComMax
    fun_prop

private def simPreWithin (caps : SimLoopBounds encWordSimPreArgs) (a : WordSimPreArgs)
    (idx : ℕ) (ps : WordSimPreState) : Prop :=
  ps.pk = a.init.pk ∧ ps.ctx = a.init.ctx ∧ ps.i = a.init.i + idx ∧
    simNoteWithin (caps.nf a) (caps.bal a) (caps.ref a) ps.note0 ∧
    simNoteWithin (caps.nf a) (caps.bal a) (caps.ref a) ps.note1 ∧
    ps.st.length ≤ a.init.st.length + idx * caps.step a

private def simPreStateSize (caps : SimLoopBounds encWordSimPreArgs) (a : WordSimPreArgs) : ℕ :=
  2 * a.init.pk.length + 2 * a.init.ctx.length + 4 * caps.noteSize a +
    2 * (a.init.st.length + a.rem * caps.step a) + (a.init.i + a.rem) + 5

private theorem simPreWithin_length {caps : SimLoopBounds encWordSimPreArgs}
    {idx : ℕ}
    {a : WordSimPreArgs} {ps : WordSimPreState} (hidx : idx ≤ a.rem)
    (hs : simPreWithin caps a idx ps) :
    (encWordSimPreState ps).length ≤
      simPreStateSize caps a := by
  rcases hs with ⟨hpk, hctx, hi, hn0, hn1, hst⟩
  have hsn0 : (encSimNote ps.note0).length ≤ caps.noteSize a :=
    length_encSimNote_le hn0
  have hsn1 : (encSimNote ps.note1).length ≤ caps.noteSize a :=
    length_encSimNote_le hn1
  have hi' : ps.i ≤ a.init.i + a.rem := by omega
  have hst' : ps.st.length ≤ a.init.st.length + a.rem * caps.step a :=
    hst.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hidx) _)
  enc_len [encWordSimPreState_apply, simPreStateSize, hpk, hctx]

private theorem exists_simPreSpendBounds
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (hbound : ComputableInPolyTime bound encUnary encNat)
    (sys : WordProverSystem) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    ∃ caps : SimLoopBounds encWordSimPreArgs, ∀ a,
      a.dummyNf.length ≤ caps.nf a ∧ simPreWithin caps a 0 a.init ∧
      ∀ (idx : ℕ) (ps : WordSimPreState), idx < a.rem → simPreWithin caps a idx ps →
        ∀ choiceWord ∈ (ProbComp.eval (adv.choosePre a.n ps.i ps.st)).support,
        let choice := preSpendChoiceDecoder.decode choiceWord
        let noteSel := if choice.client then ps.note1 else ps.note0
        spendAdmissible (bound a.n) noteSel.bal noteSel.ref choice.debit = true →
        ∀ nfPrime ∈ (ProbComp.eval (nfGen a.n)).support,
          nfPrime.length ≤ caps.nf a ∧
          (encNat (noteSel.bal + noteSel.ref - choice.debit)).length ≤ caps.bal a ∧
          (encNat choice.debit).length ≤ caps.bal a ∧
          choice.st.length ≤ a.init.st.length + a.rem * caps.step a ∧
          ∀ rPrime ∈ (ProbComp.eval (Com.openSample a.n)).support, ∀ nextSt,
            some nextSt ∈ (ProbComp.eval
              (simPreStepAfterOpen Com tag S bound sys adv
                ⟨a, ps, choice, nfPrime, rPrime⟩)).support →
            simPreWithin caps a (idx + 1) nextSt := by
  obtain ⟨cnf, dnf, hnfLen⟩ := hnfGen.length_le
  obtain ⟨copen, dopen, hopenLen⟩ := Com.openSample_ppt.length_le
  obtain ⟨cb, db, hbLen⟩ := hbound.polyBounded_length.exists_le
  obtain ⟨ceval, deval, hevalLen⟩ := Com.eval_polyTime.polyBounded_length.exists_le
  obtain ⟨cpi, dpi, hpiLen⟩ := sys.simulate_ppt.length_le
  obtain ⟨cg, dg, hpreChgGrow, hpreFinGrow, _, _⟩ := hadv.exists_state_growth
  let caps := simPreBounds cnf dnf copen dopen cb db ceval deval cpi dpi cg dg
  refine ⟨caps, fun a => ⟨(le_max_right _ _).trans (le_max_left _ _), ?_, ?_⟩⟩
  · refine ⟨rfl, rfl, (Nat.add_zero _).symm,
      ⟨(le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)),
        (le_max_left _ _).trans (le_max_left _ _),
        (le_max_left _ _).trans (le_max_left _ _)⟩,
      ⟨(le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)),
        (le_max_right _ _).trans (le_max_left _ _),
        (le_max_right _ _).trans (le_max_left _ _)⟩, by simp⟩
  · intro idx ps hidx hs choiceWord hchW choice noteSel hguard nfPrime hnfP
    rcases hs with ⟨hpk, hctx, hi, hn0, hn1, hst⟩
    have hselB : simNoteWithin (caps.nf a) (caps.bal a) (caps.ref a) noteSel := by
      cases hcl : choice.client <;> simp only [noteSel, hcl, ↓reduceIte, Bool.false_eq_true]
      · exact hn0
      · exact hn1
    have hdn : a.dummyNf.length ≤ caps.nf a := (le_max_right _ _).trans (le_max_left _ _)
    have hctxL : ps.ctx.length = a.init.ctx.length := congrArg List.length hctx
    have hiLt : ps.i ≤ a.init.i + a.rem := by omega
    have hnfCapLe : cnf * (a.n + 1) ^ dnf ≤ caps.nf a := le_max_right _ _
    obtain ⟨hnfPLen, htPLen, hdebLen, hchSt_raw⟩ := simSpend_choice_bounds
      (hnfLen a.n nfPrime hnfP) hnfCapLe (hbLen a.n) hguard
      (hpreChgGrow a.n ps.i ps.st choiceWord hchW) hiLt hidx hst
      (by dsimp only [caps, simPreBounds, simSpendGrowth, spendStepMax]; omega)
    simp only [encBits_apply] at hnfPLen
    refine ⟨hnfPLen, htPLen.trans (le_max_right _ _), hdebLen.trans (le_max_right _ _),
      hchSt_raw, ?_⟩
    intro rPrime hrP nextSt hnext
    obtain ⟨pi, rawResp, hpi, hraw, hrefNew, rfl⟩ :=
      mem_support_simPreStepAfterOpen_some Com tag S bound sys adv _ _ hnext
    let mPrime : List Bool := encCommitMsg
      (if 2 + ps.i < a.cutoff then ⟨a.dummyNf, ps.ctx, 0⟩
      else ⟨nfPrime, ps.ctx, noteSel.bal + noteSel.ref - choice.debit⟩)
    let cPrime := Com.eval a.n a.ck mPrime rPrime
    obtain ⟨href_raw, hstNext⟩ := simStep_iteCommit_bounds
      (2 + ps.i < a.cutoff)
      (hopenLen a.n rPrime hrP) le_rfl (hbLen a.n) hrefNew hdn hnfPLen htPLen hdebLen
      rfl (congrArg List.length hpk) hctxL hselB.1 (by omega) hst
      (hevalLen (a.n, a.ck, mPrime, rPrime)) (hpiLen _ pi hpi)
      (hpreChgGrow a.n ps.i ps.st choiceWord hchW)
      (hpreFinGrow a.n ps.i choice.st noteSel.nf choice.debit cPrime pi rawResp hraw)
    have hnewB : simNoteWithin (caps.nf a) (caps.bal a) (caps.ref a)
        ⟨nfPrime, noteSel.bal + noteSel.ref - choice.debit,
          (spendRespDecoder.decode rawResp).refund⟩ :=
      ⟨hnfPLen, htPLen.trans (le_max_right _ _), href_raw.trans (le_max_right _ _)⟩
    refine ⟨hpk, hctx, by rw [hi, Nat.add_assoc], ?_, ?_, hstNext⟩
    · cases hcl : choice.client <;> simp only [↓reduceIte, Bool.false_eq_true]
      · simpa only [noteSel, hcl, ↓reduceIte, Bool.false_eq_true] using hnewB
      · exact hn0
    · cases hcl : choice.client <;> simp only [↓reduceIte, Bool.false_eq_true]
      · exact hn1
      · simpa only [noteSel, hcl, ↓reduceIte, Bool.false_eq_true] using hnewB

private theorem isPPTOn_runSimPreLoopWord
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encBits encNat)) encBits)
    (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (sys : WordProverSystem) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (preRounds challengeSpends : ℕ → ℕ)
    (hpreRounds : ComputableInPolyTime preRounds encUnary encUnary)
    (hchallengeSpends : ComputableInPolyTime challengeSpends encUnary encUnary)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    IsPPTOn encWordSimPreArgs encBool
      (runSimPreLoopWord Com tag S bound sys nfGen preRounds challengeSpends adv) := by
  obtain ⟨caps, hcaps⟩ :=
    exists_simPreSpendBounds Com tag S bound hbound sys nfGen hnfGen adv hadv
  let stateSize (a : WordSimPreArgs) := simPreStateSize caps a + 1
  let inv : WordSimPreArgs → ℕ → Option WordSimPreState → Prop := fun a idx s? =>
    match s? with
    | none => True
    | some ps => simPreWithin caps a idx ps
  have hcount : ComputableInPolyTime (fun a : WordSimPreArgs => a.rem)
      encWordSimPreArgs encUnary := by fun_prop
  have hinit : ComputableInPolyTime (fun a : WordSimPreArgs => some a.init)
      encWordSimPreArgs (encOption encWordSimPreState) := by fun_prop
  have hstep := isPPTOn_simPreLoopStepWord Com tag htag S bound hbound sys nfGen hnfGen adv hadv
  have hbase : ∀ a, inv a 0 (some a.init) :=
    fun a => (hcaps a).2.1
  have hpres : ∀ a idx st? (hi : idx < a.rem) (hs : inv a idx st?) next,
      next ∈ (ProbComp.eval (simPreLoopStepWord Com tag S bound sys nfGen adv a st?)).support →
      inv a (idx + 1) next := by
    intro a idx st? hi hs next hnext
    cases st? with
    | none =>
      simp only [simPreLoopStepWord, ProbComp.eval_pure, PMF.support_pure,
        Set.mem_singleton_iff] at hnext
      subst hnext
      trivial
    | some ps =>
      simp only [simPreLoopStepWord, simPreLoopStepBody, ProbComp.eval_bind,
        PMF.mem_support_bind_iff] at hnext
      rcases hnext with ⟨rawChoice, hrawChoice, hrest⟩
      let choice := preSpendChoiceDecoder.decode rawChoice
      let noteSel := if choice.client then ps.note1 else ps.note0
      by_cases hadm : spendAdmissible (bound a.n) noteSel.bal noteSel.ref choice.debit
      · simp only [hadm, choice, noteSel, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          ProbComp.eval_bind, PMF.mem_support_bind_iff] at hrest
        rcases hrest with ⟨nfPrime, hnfP, rPrime, hrP, hstep⟩
        cases next with
        | none => trivial
        | some nextSt =>
          obtain ⟨_, _, _, _, hcontinue⟩ :=
            (hcaps a).2.2 idx ps hi hs rawChoice hrawChoice hadm nfPrime hnfP
          exact hcontinue rPrime hrP nextSt hstep
      · simp only [hadm, choice, noteSel, Bool.not_false, ↓reduceIte, ProbComp.eval_pure,
          PMF.support_pure, Set.mem_singleton_iff] at hrest
        subst hrest
        trivial
  have hSizePoly : ComputableInPolyTime stateSize encWordSimPreArgs encUnary := by
    dsimp only [stateSize, simPreStateSize, SimLoopBounds.noteSize, simNoteMax]
    fun_prop
  have hSizeInv : ∀ a idx st?, idx ≤ a.rem → inv a idx st? →
      ((encOption encWordSimPreState) st?).length ≤ stateSize a := by
    intro a idx st? hi hs
    cases st? with
    | none => enc_len [stateSize]
    | some ps =>
      exact Nat.add_le_add_right (simPreWithin_length hi hs) 1
  have hloop := (IsPPTOn.iterateWith_spec (input := encWordSimPreArgs)
    (stateEncoding := encOption encWordSimPreState) (step := fun a =>
      simPreLoopStepWord Com tag S bound sys nfGen adv a)
    hcount hinit hstep inv hbase hpres
    (ComputableInPolyTime.polyBounded hSizePoly) hSizeInv).1
  have hchal := isPPTOn_runSimChalLoopWord preRounds hpreRounds Com tag htag S bound hbound
    sys nfGen hnfGen adv hadv
  have htail : IsPPTOn (encProd encWordSimPreArgs (encOption encWordSimPreState)) encBool
      fun p => match p.2 with
        | none => return false
        | some ps =>
          runSimChalLoopWord preRounds Com tag S bound sys nfGen adv
            (p.1.challengeArgs (challengeSpends p.1.n) ps) :=
    (IsPPTOn.optionElimWithInput
      (opt := fun p : WordSimPreArgs × Option WordSimPreState => p.2)
      (onNone := fun _ => pure false)
      (onSome := fun p ps =>
        runSimChalLoopWord preRounds Com tag S bound sys nfGen adv
          (p.1.challengeArgs (challengeSpends p.1.n) ps))
      (by fun_prop) (by fun_prop)
      (hchal.preprocess (by dsimp only [WordSimPreArgs.challengeArgs]; fun_prop))).congr
        fun p => by cases p.2 <;> rfl
  exact IsPPTOn.bind_pair hloop htail

private theorem simPreLoopStepWord_eq
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (n : ℕ) (ck dummyNf : List Bool) (b : Bool) (cutoff rem1 rem2 : ℕ)
    (init1 init2 : WordSimPreState) :
    simPreLoopStepWord Com tag S bound sys nfGen adv
        ⟨n, ck, dummyNf, b, cutoff, rem1, init1⟩ =
      simPreLoopStepWord Com tag S bound sys nfGen adv
        ⟨n, ck, dummyNf, b, cutoff, rem2, init2⟩ := by
  funext s?
  cases s? <;> simp only [simPreLoopStepWord, simPreLoopStepBody, simPreStepAfterOpen]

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
        note0 note1 st) := by
  induction rem generalizing note0 note1 st with
  | zero =>
    simp only [runSimPreLoopWord, preLoopSim, OracleComp.iterate_zero, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind]
    cases b <;>
      simpa only [WordSimPreArgs.challengeArgs, Bool.false_eq_true, ↓reduceIte, Nat.sub_self] using
        run_simChalLoopIterate_eq (preRounds := preRounds) Com tag S bound sys nfGen adv n ck
          dummyNf pk ctx cutoff (challengeSpends n) (le_refl _) _ _ _ st
  | succ rem' ih =>
    simp only [runSimPreLoopWord]
    rw [OracleComp.iterate_succ_bind]
    simp only [bind_assoc, preLoopSim, simPreLoopStepWord, simPreLoopStepBody,
      WordUnlinkAdversary.toTyped, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map,
      Function.comp_def]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun rawChoice _ => ?_
    let choice := preSpendChoiceDecoder.decode rawChoice
    let noteSel := if choice.client then note1 else note0
    by_cases hadm : spendAdmissible (bound n) noteSel.bal noteSel.ref choice.debit
    · dsimp only [choice, noteSel] at hadm ⊢
      simp only [hadm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
        PMF.bind_bind]
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun nfPrime _ => ?_
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun rPrime _ => ?_
      dsimp only [simPreStepAfterOpen]
      simp only [ProbComp.eval_bind, PMF.bind_bind, WordProverSystem.prover, ProbComp.eval_map]
      simp_rw [eval_ite_pure_option_bind, apply_ite ProbComp.eval]
      let cPrime := Com.eval n ck (encCommitMsg
        (if 2 + (preRounds n - (rem' + 1)) < cutoff then ⟨dummyNf, ctx, 0⟩
        else ⟨nfPrime, ctx, noteSel.bal + noteSel.ref - choice.debit⟩)) rPrime
      have hcEq : (Com.openingCommitment n).eval ck
          (if 2 + (preRounds n - (rem' + 1)) < cutoff then ⟨dummyNf, ctx, 0⟩
          else ⟨nfPrime, ctx,
            (if (preSpendChoiceDecoder.decode rawChoice).client then note1 else note0).bal +
              (if (preSpendChoiceDecoder.decode rawChoice).client then note1 else note0).ref -
              (preSpendChoiceDecoder.decode rawChoice).debit⟩)
          rPrime = cPrime := rfl
      conv_rhs => simp only [hcEq]
      refine simSpendAfterOpen_bind_congr S tag bound n pk cPrime
        (sys.simulate n ck (encProofStatement (.spend ⟨pk, ctx, noteSel.nf, choice.debit, cPrime⟩)))
        (fun pi => adv.finalizePre n (preRounds n - (rem' + 1)) choice.st noteSel.nf choice.debit
          cPrime pi)
        ((ProbComp.eval (OracleComp.iterate rem'
          (simPreLoopStepWord Com tag S bound sys nfGen adv
            ⟨n, ck, dummyNf, b, cutoff, rem' + 1,
              ⟨pk, ctx, note0, note1, st, preRounds n - (rem' + 1)⟩⟩)
          none)).bind fun a => ProbComp.eval (match a with
            | none => pure false
            | some ps =>
              runSimChalLoopWord preRounds Com tag S bound sys nfGen adv
                ⟨n, ck, dummyNf, cutoff, challengeSpends n,
                  if b then ⟨ps.pk, ps.ctx, ps.note1, ps.note0.bal, ps.note0.ref, ps.st, 0⟩
                  else ⟨ps.pk, ps.ctx, ps.note0, ps.note1.bal, ps.note1.ref, ps.st, 0⟩⟩))
        (fun resp =>
          let noteUpdated : SimNote (List Bool) :=
            ⟨nfPrime, noteSel.bal + noteSel.ref - choice.debit, resp.refund⟩
          (ProbComp.eval (OracleComp.iterate rem'
            (simPreLoopStepWord Com tag S bound sys nfGen adv
              ⟨n, ck, dummyNf, b, cutoff, rem' + 1,
                ⟨pk, ctx, note0, note1, st, preRounds n - (rem' + 1)⟩⟩)
            (some ⟨pk, ctx, if choice.client then note0 else noteUpdated,
              if choice.client then noteUpdated else note1, resp.st,
              preRounds n - (rem' + 1) + 1⟩))).bind fun a =>
            ProbComp.eval (match a with
              | none => pure false
              | some ps =>
                runSimChalLoopWord preRounds Com tag S bound sys nfGen adv
                  ⟨n, ck, dummyNf, cutoff, challengeSpends n,
                    if b then ⟨ps.pk, ps.ctx, ps.note1, ps.note0.bal, ps.note0.ref, ps.st, 0⟩
                    else ⟨ps.pk, ps.ctx, ps.note0, ps.note1.bal, ps.note1.ref, ps.st, 0⟩⟩))
        (fun resp =>
          let noteUpdated : SimNote (List Bool) :=
            ⟨nfPrime, noteSel.bal + noteSel.ref - choice.debit, resp.refund⟩
          preLoopSim
            ⟨Com.openingCommitment n, nfGen n, tag n, S.toScheme n, bound n, sys.prover n, ck,
              dummyNf⟩
            (adv.toTyped (preRounds n) (challengeSpends n) n) pk ctx b cutoff rem'
            (Nat.le_of_succ_le hrem) (if choice.client then note0 else noteUpdated)
            (if choice.client then noteUpdated else note1) resp.st)
        ?_ ?_
      · intro rawResp _ _
        let resp := spendRespDecoder.decode rawResp
        have hsub : preRounds n - (rem' + 1) + 1 = preRounds n - rem' := by omega
        let noteUpdated : SimNote (List Bool) :=
          ⟨nfPrime, noteSel.bal + noteSel.ref - choice.debit, resp.refund⟩
        rw [simPreLoopStepWord_eq Com tag S bound sys nfGen adv n ck dummyNf b cutoff
          (rem' + 1) rem' _ ⟨pk, ctx, if choice.client then note0 else noteUpdated,
            if choice.client then noteUpdated else note1, resp.st, preRounds n - rem'⟩]
        simpa only [runSimPreLoopWord, WordSimPreArgs.challengeArgs, ProbComp.eval_bind, hsub] using
          ih (by omega) (if choice.client then note0 else noteUpdated)
            (if choice.client then noteUpdated else note1) resp.st
      · rw [OracleComp.iterate_eq_pure rem'
          (simPreLoopStepWord Com tag S bound sys nfGen adv _) none rfl]
        simp [ProbComp.eval_pure]
    · dsimp only [choice, noteSel] at hadm ⊢
      simp only [hadm, Bool.not_false, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
      rw [OracleComp.iterate_eq_pure rem'
        (simPreLoopStepWord Com tag S bound sys nfGen adv _) none rfl]
      simp only [ProbComp.eval_pure, PMF.pure_bind]

/-- Resume branch `.issue0` for `resumeAfterComWord`. -/
noncomputable def resumeIssue0Word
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

/-- Resume branch `.issue1` for `resumeAfterComWord`. -/
noncomputable def resumeIssue1Word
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

/-- Resume branch `.pre` for `resumeAfterComWord`. -/
noncomputable def resumePreWord
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (preRounds challengeSpends : ℕ → ℕ)
    (adv : WordUnlinkAdversary) (n : ℕ) (st : WordUnlinkHidingState) (cStar : List Bool)
    (v : WordContPre) : ProbComp Bool :=
  if !(v.i < preRounds n) then
    return false
  else
    let noteSel := if v.cClient then v.note1 else v.note0
    do
      let pi ←
        sys.simulate n st.ck (encProofStatement (.spend ⟨v.pk, v.ctx, noteSel.nf, v.d, cStar⟩))
      let rawResp ← adv.finalizePre n v.i v.st noteSel.nf v.d cStar pi
      let resp := spendRespDecoder.decode rawResp
      if !(resp.refund < bound n && S.verify v.pk (tag n cStar resp.refund) resp.sig) then
        return false
      else
        let noteUpdated : SimNote (List Bool) := ⟨v.nfPrime, v.tPrime, resp.refund⟩
        let note0' := if v.cClient then v.note0 else noteUpdated
        let note1' := if v.cClient then noteUpdated else v.note1
        runSimPreLoopWord Com tag S bound sys nfGen preRounds challengeSpends adv
          ⟨n, st.ck, st.dummyNf, v.b, st.hop + 1, preRounds n - (v.i + 1),
            ⟨v.pk, v.ctx, note0', note1', resp.st, v.i + 1⟩⟩

/-- Resume branch `.chal` for `resumeAfterComWord`. -/
noncomputable def resumeChalWord
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (preRounds challengeSpends : ℕ → ℕ)
    (adv : WordUnlinkAdversary) (n : ℕ) (st : WordUnlinkHidingState) (cStar : List Bool)
    (v : WordContChal) : ProbComp Bool :=
  if !(v.j < challengeSpends n) then
    return false
  else
    do
      let pi ←
        sys.simulate n st.ck (encProofStatement (.spend ⟨v.pk, v.ctx, v.noteAct.nf, v.d, cStar⟩))
      let rawResp ← adv.finalizeChallenge n v.j v.st v.noteAct.nf v.d cStar pi
      let resp := spendRespDecoder.decode rawResp
      if !(resp.refund < bound n && S.verify v.pk (tag n cStar resp.refund) resp.sig) then
        return false
      else
        runSimChalLoopWord preRounds Com tag S bound sys nfGen adv
          ⟨n, st.ck, st.dummyNf, st.hop + 1, challengeSpends n - (v.j + 1),
            ⟨v.pk, v.ctx, ⟨v.nfPrime, v.tPrime, resp.refund⟩, v.balOther + v.refOther - v.d,
              resp.refund, resp.st, v.j + 1⟩⟩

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
    resumePreWord Com tag S bound sys nfGen preRounds challengeSpends adv n st cStar v
  | .chal v =>
    resumeChalWord Com tag S bound sys nfGen preRounds challengeSpends adv n st cStar v
  | .done res => pure res

/-- Context passed into the post-sampling tail of `resumeIssue0Word`. -/
structure WordResumeIssue0Ctx where
  /-- Security parameter `n` (unary). -/
  n : ℕ
  /-- Saved hiding-reduction state. -/
  hs : WordUnlinkHidingState
  /-- Challenge commitment word `cStar`. -/
  cStar : List Bool
  /-- Challenge bit `b`. -/
  b : Bool
  /-- Issuer public key `pk`. -/
  pk : List Bool
  /-- Context `ctx`. -/
  ctx : List Bool
  /-- Client `0` initial balance `t0`. -/
  t0 : ℕ
  /-- Client `1` initial balance `t1`. -/
  t1 : ℕ
  /-- Adversary state word `advSt`. -/
  advSt : List Bool
  /-- Client `0` nullifier `nf0`. -/
  nf0 : List Bool
  /-- Issuance proof `pi0`. -/
  pi0 : List Bool
  /-- Client `1` nullifier `nf1`. -/
  nf1 : List Bool
  /-- Client `1` opening randomness `r1`. -/
  r1 : List Bool

/-- Word encoding of `WordResumeIssue0Ctx`. -/
enc_structure encWordResumeIssue0Ctx : WordResumeIssue0Ctx where
  n : encUnary, hs : encWordUnlinkHidingState, cStar : encBits, b : encBool, pk : encBits,
  ctx : encBits, t0 : encNat, t1 : encNat, advSt : encBits, nf0 : encBits, pi0 : encBits,
  nf1 : encBits, r1 : encBits

attribute [fun_prop] encWordResumeIssue0Ctx_n_polyTime encWordResumeIssue0Ctx_hs_polyTime
  encWordResumeIssue0Ctx_cStar_polyTime encWordResumeIssue0Ctx_b_polyTime
  encWordResumeIssue0Ctx_pk_polyTime encWordResumeIssue0Ctx_ctx_polyTime
  encWordResumeIssue0Ctx_t0_polyTime encWordResumeIssue0Ctx_t1_polyTime
  encWordResumeIssue0Ctx_advSt_polyTime encWordResumeIssue0Ctx_nf0_polyTime
  encWordResumeIssue0Ctx_pi0_polyTime encWordResumeIssue0Ctx_nf1_polyTime
  encWordResumeIssue0Ctx_r1_polyTime encWordResumeIssue0Ctx_mk_polyTime

/-- Tail of `resumeIssue0Word` after generating `(pi0, nf1, r1)`. -/
noncomputable def resumeIssue0AfterOpen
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

private theorem isPPTOn_resumeAfterComWord
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encBits encNat)) encBits)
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
  let EC := encProd encUnary (encProd encWordUnlinkHidingState encBits)
  have hpreRun := isPPTOn_runSimPreLoopWord Com tag htag S bound hbound sys nfGen hnfGen
    preRounds challengeSpends hpreRounds hchallengeSpends adv hadv
  have hchalRun := isPPTOn_runSimChalLoopWord preRounds hpreRounds Com tag htag S bound hbound
    sys nfGen hnfGen adv hadv
  have h0After : IsPPTOn encWordResumeIssue0Ctx encBool
      (resumeIssue0AfterOpen Com tag S bound sys nfGen preRounds challengeSpends adv) := by
    have := sys.simulate_ppt
    have := hadv.issue
    unfold resumeIssue0AfterOpen
    dsimp only
    fun_prop
  have h0 : IsPPTOn (encProd EC encWordContIssue0) encBool fun q =>
      resumeIssue0Word Com tag S bound sys nfGen preRounds challengeSpends
        adv q.1.1 q.1.2.1 q.1.2.2 q.2 := by
    refine IsPPTOn.congr (program := fun q => do
      let pi0 ← sys.simulate q.1.1 q.1.2.1.ck
        (encProofStatement (.issue ⟨q.2.ctx, q.1.2.2, q.2.t0⟩))
      let nf1 ← nfGen q.1.1
      let r1 ← Com.openSample q.1.1
      resumeIssue0AfterOpen Com tag S bound sys nfGen preRounds challengeSpends adv
        ⟨q.1.1, q.1.2.1, q.1.2.2, q.2.b, q.2.pk, q.2.ctx, q.2.t0, q.2.t1, q.2.st, q.2.nf0,
          pi0, nf1, r1⟩) ?_ fun q => by
      rcases q with ⟨⟨_, _, _⟩, _⟩
      simp only [resumeIssue0Word, resumeIssue0AfterOpen]
    have := sys.simulate_ppt
    have := Com.openSample_ppt
    fun_prop
  have h1 : IsPPTOn (encProd EC encWordContIssue1) encBool fun q =>
      resumeIssue1Word Com tag S bound sys nfGen preRounds challengeSpends
        adv q.1.1 q.1.2.1 q.1.2.2 q.2 := by
    have := sys.simulate_ppt
    have := hadv.issue
    unfold resumeIssue1Word
    dsimp only
    fun_prop
  have hpre : IsPPTOn (encProd EC encWordContPre) encBool fun q =>
      resumePreWord Com tag S bound sys nfGen preRounds challengeSpends
        adv q.1.1 q.1.2.1 q.1.2.2 q.2 := by
    have := sys.simulate_ppt
    have := hadv.finalizePre
    unfold resumePreWord
    dsimp only
    fun_prop
  have hchal : IsPPTOn (encProd EC encWordContChal) encBool fun q =>
      resumeChalWord Com tag S bound sys nfGen preRounds challengeSpends
        adv q.1.1 q.1.2.1 q.1.2.2 q.2 := by
    have := sys.simulate_ppt
    have := hadv.finalizeChallenge
    unfold resumeChalWord
    dsimp only
    fun_prop
  have helim := isPPTOn_wordSimContElimSnd (encC := EC) (encG := encBool)
    h0 h1 hpre hchal (onDone := fun q => pure q.2) (by fun_prop)
  exact (helim.preprocess (by fun_prop : ComputableInPolyTime
      (fun p : ℕ × WordUnlinkHidingState × List Bool => (p, p.2.1.cont))
      EC (encProd EC encWordSimContinuation))).congr fun ⟨n, st, cStar⟩ => by
    cases hcont : st.cont <;> simp [resumeAfterComWord, hcont]

private theorem eval_resumeAfterComWord_eq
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
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun pi0 _ => ?_
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun nf1 _ => ?_
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun r1 _ => ?_
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun pi1 _ => ?_
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun rawIss _ => ?_
    let issResp := issueRespDecoder.decode rawIss
    let c1 := Com.eval n st.ck (encCommitMsg ⟨nf1, ctx, t1⟩) r1
    by_cases hiss : S.verify pk (tag n cStar 0) issResp.s0 && S.verify pk (tag n c1 0) issResp.s1
    · dsimp only [issResp, c1] at hiss ⊢
      simp only [hiss, WordSignatureScheme.toScheme_verify, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte]
      simpa only [Nat.sub_self, WordOpeningCommitment.openingCommitment, WordProverSystem.prover,
        WordUnlinkAdversary.toTyped] using
        run_simPreLoopIterate_eq Com tag S bound sys nfGen adv n st.ck st.dummyNf pk ctx b
          (st.hop + 1) (preRounds n) (le_refl _) ⟨nf0, t0, 0⟩ ⟨nf1, t1, 0⟩ issResp.st
    · dsimp only [issResp, c1] at hiss ⊢
      have hissF : (S.verify pk (tag n cStar 0) (issueRespDecoder.decode rawIss).s0 &&
          S.verify pk (tag n (Com.eval n st.ck (encCommitMsg ⟨nf1, ctx, t1⟩) r1) 0)
            (issueRespDecoder.decode rawIss).s1) = false := Bool.eq_false_iff.mpr hiss
      simp only [hissF, WordSignatureScheme.toScheme_verify, Bool.not_false, ↓reduceIte,
        ProbComp.eval_pure]
  | issue1 v =>
    rcases v with ⟨b, pk, ctx, t0, t1, advSt, nf0, c0, pi0, nf1⟩
    simp only [resumeAfterComWord, hcont, resumeIssue1Word, WordSimContinuation.toTyped,
      resumeAfterCom, ProbComp.eval_bind, WordProverSystem.prover,
      WordUnlinkAdversary.toTyped, ProbComp.eval_map, PMF.bind_map, Function.comp_def]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun pi1 _ => ?_
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun rawIss _ => ?_
    let issResp := issueRespDecoder.decode rawIss
    by_cases hiss : S.verify pk (tag n c0 0) issResp.s0 &&
        S.verify pk (tag n cStar 0) issResp.s1
    · dsimp only [issResp] at hiss ⊢
      simp only [hiss, WordSignatureScheme.toScheme_verify, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte]
      simpa only [Nat.sub_self, WordOpeningCommitment.openingCommitment, WordProverSystem.prover,
        WordUnlinkAdversary.toTyped] using
        run_simPreLoopIterate_eq Com tag S bound sys nfGen adv n st.ck st.dummyNf pk ctx b
          (st.hop + 1) (preRounds n) (le_refl _) ⟨nf0, t0, 0⟩ ⟨nf1, t1, 0⟩ issResp.st
    · dsimp only [issResp] at hiss ⊢
      have hissF : (S.verify pk (tag n c0 0) (issueRespDecoder.decode rawIss).s0 &&
          S.verify pk (tag n cStar 0) (issueRespDecoder.decode rawIss).s1) = false :=
        Bool.eq_false_iff.mpr hiss
      simp only [hissF, WordSignatureScheme.toScheme_verify, Bool.not_false, ↓reduceIte,
        ProbComp.eval_pure]
  | pre v =>
    rcases v with ⟨b, pk, ctx, note0, note1, cClient, d, advSt, nfPrime, tPrime, i⟩
    by_cases hi : i < preRounds n
    · simp only [resumeAfterComWord, hcont, resumePreWord, hi, decide_true, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, WordSimContinuation.toTyped, resumeAfterCom,
        ProbComp.eval_bind, apply_ite ProbComp.eval, WordProverSystem.prover,
        WordUnlinkAdversary.toTyped, ProbComp.eval_map]
      refine simSpendAfterOpen_bind_congr S tag bound n pk cStar (sys.simulate n st.ck _)
        (fun pi => adv.finalizePre n i advSt (if cClient then note1 else note0).nf d cStar pi)
        (ProbComp.eval (pure false))
        (fun resp => ProbComp.eval (
          runSimPreLoopWord Com tag S bound sys nfGen preRounds challengeSpends adv
            ⟨n, st.ck, st.dummyNf, b, st.hop + 1, preRounds n - (i + 1),
              ⟨pk, ctx, if cClient then note0 else ⟨nfPrime, tPrime, resp.refund⟩,
                if cClient then ⟨nfPrime, tPrime, resp.refund⟩ else note1, resp.st, i + 1⟩⟩))
        (fun resp =>
          preLoopSim
            ⟨Com.openingCommitment n, nfGen n, tag n, S.toScheme n, bound n, sys.prover n,
              st.ck, st.dummyNf⟩
            (adv.toTyped (preRounds n) (challengeSpends n) n) pk ctx b (st.hop + 1)
            (preRounds n - (i + 1)) (Nat.sub_le _ _)
            (if cClient then note0 else ⟨nfPrime, tPrime, resp.refund⟩)
            (if cClient then ⟨nfPrime, tPrime, resp.refund⟩ else note1) resp.st)
        ?_ rfl
      intro rawResp _ _
      let resp := spendRespDecoder.decode rawResp
      have hsub : preRounds n - (preRounds n - (i + 1)) = i + 1 := by omega
      simpa only [hsub] using
        run_simPreLoopIterate_eq (preRounds := preRounds) (challengeSpends := challengeSpends)
          Com tag S bound sys nfGen adv n st.ck st.dummyNf pk ctx b
          (st.hop + 1) (preRounds n - (i + 1)) (Nat.sub_le _ _) _ _ resp.st
    · simp [resumeAfterComWord, hcont, resumePreWord, hi, WordSimContinuation.toTyped,
        resumeAfterCom]
  | chal v =>
    rcases v with ⟨pk, ctx, noteAct, balOther, refOther, advSt, d, nfPrime, tPrime, j⟩
    by_cases hj : j < challengeSpends n
    · simp only [resumeAfterComWord, hcont, resumeChalWord, hj, decide_true, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, WordSimContinuation.toTyped, resumeAfterCom,
        ProbComp.eval_bind, apply_ite ProbComp.eval, WordProverSystem.prover,
        WordUnlinkAdversary.toTyped, ProbComp.eval_map]
      refine simSpendAfterOpen_bind_congr S tag bound n pk cStar (sys.simulate n st.ck _)
        (fun pi => adv.finalizeChallenge n j advSt noteAct.nf d cStar pi)
        (ProbComp.eval (pure false))
        (fun resp => ProbComp.eval (
          runSimChalLoopWord preRounds Com tag S bound sys nfGen adv
            ⟨n, st.ck, st.dummyNf, st.hop + 1, challengeSpends n - (j + 1),
              ⟨pk, ctx, ⟨nfPrime, tPrime, resp.refund⟩,
                balOther + refOther - d, resp.refund, resp.st, j + 1⟩⟩))
        (fun resp =>
          challengeLoopSim
            ⟨Com.openingCommitment n, nfGen n, tag n, S.toScheme n, bound n, sys.prover n,
              st.ck, st.dummyNf⟩
            (adv.toTyped (preRounds n) (challengeSpends n) n) pk ctx (st.hop + 1)
            (challengeSpends n - (j + 1)) (Nat.sub_le _ _)
            ⟨nfPrime, tPrime, resp.refund⟩ (balOther + refOther - d) resp.refund resp.st)
        ?_ rfl
      intro rawResp _ _
      let resp := spendRespDecoder.decode rawResp
      have hsub : challengeSpends n - (challengeSpends n - (j + 1)) = j + 1 := by omega
      simpa only [hsub] using
        run_simChalLoopIterate_eq (preRounds := preRounds) (challengeSpends := challengeSpends)
          Com tag S bound sys nfGen adv n st.ck st.dummyNf pk ctx
          (st.hop + 1) (challengeSpends n - (j + 1)) (Nat.sub_le _ _) _ _ _ resp.st
    · simp [resumeAfterComWord, hcont, resumeChalWord, hj, WordSimContinuation.toTyped,
        resumeAfterCom]

end SimLoops

end Cslib.Crypto.AnonymousToken.Unlinkability
