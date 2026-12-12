/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.UnlinkabilityPolyTime.ZKDistinguisher
import CslibFrontier.Crypto.Protocols.AnonymousToken.UnlinkabilityPolyTime.SimLoops
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.Uniform.DyadicSum
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.RealizePPT

/-!
# Pause simulators, hiding reduction `unlinkHidingReductionWord`, and unlinkability security

Certifies `unlinkHidingReductionWord` (`isPPT_unlinkHidingReductionWord`), its exact hiding
advantage transfer (`advantage_hidingGame_unlinkHidingReductionWord_eq`), and the concrete and
asymptotic malicious-issuer unlinkability theorems (`unlinkabilityWordGame_advantage_le` and
`negligible_unlinkabilityWordGame_of_wordMultiProofZK`).
-/

public section

namespace Cslib.Crypto.AnonymousToken.Unlinkability

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal Encryption

section HidingReduction

/-! ##### 4c. Pause simulators and hiding reduction -/

/-- Convert a `WordPauseResult` into its typed `PauseResult`. -/
private def WordPauseResult.toTyped (preRounds challengeSpends : ℕ) (r : WordPauseResult) :
    PauseResult (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      preRounds challengeSpends :=
  ⟨r.msgReal, r.msgDummy, r.cont.toTyped preRounds challengeSpends⟩

private theorem length_encWordPauseResult_le
    (mReal mDummy : CommitMsg (List Bool) (List Bool)) (cont : WordSimContinuation) :
    (encWordPauseResult ⟨mReal, mDummy, cont⟩).length =
      2 * (encCommitMsg mReal).length + 2 * (encCommitMsg mDummy).length +
        (encWordSimContinuation cont).length + 2 := by
  enc_len [encWordPauseResult_apply]

private theorem length_encWordSimContinuation_done_le (g : Bool) :
    (encWordSimContinuation (.done g)).length = 5 := by
  enc_len [encWordSimContinuation_apply, encWordSimContinuation_toSum]

private theorem length_encWordSimContinuation_chal_le
    (pk ctx : List Bool) (noteAct : SimNote (List Bool)) (balOther refOther : ℕ)
    (st : List Bool) (d : ℕ) (nfPrime : List Bool) (tPrime j : ℕ) :
    (encWordSimContinuation
        (.chal ⟨pk, ctx, noteAct, balOther, refOther, st, d, nfPrime, tPrime, j⟩)).length ≤
      2 * pk.length + 2 * ctx.length + 2 * (encSimNote noteAct).length +
        2 * (encNat balOther).length + 2 * (encNat refOther).length + 2 * st.length +
        2 * (encNat d).length + 2 * nfPrime.length + 2 * (encNat tPrime).length + j + 15 := by
  enc_len [encWordSimContinuation_apply, encWordSimContinuation_toSum, encWordContChal_apply]

private theorem length_encWordSimContinuation_pre_le
    (b : Bool) (pk ctx : List Bool) (note0 note1 : SimNote (List Bool))
    (cClient : Bool) (d : ℕ) (st nfPrime : List Bool) (tPrime i : ℕ) :
    (encWordSimContinuation
        (.pre ⟨b, pk, ctx, note0, note1, cClient, d, st, nfPrime, tPrime, i⟩)).length ≤
      2 * pk.length + 2 * ctx.length + 2 * (encSimNote note0).length +
        2 * (encSimNote note1).length + 2 * (encNat d).length + 2 * st.length +
        2 * nfPrime.length + 2 * (encNat tPrime).length + i + 20 := by
  enc_len [encWordSimContinuation_apply, encWordSimContinuation_toSum, encWordContPre_apply]

/-- Unified pause-step body for pre-challenge (`isChal = false`) and challenge (`isChal = true`)
spend loops, pausing immediately before commitment slot `a.cutoff`. -/
private noncomputable def simPauseStepBody (isChal : Bool) (preRounds : ℕ → ℕ)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (a : WordSimLoopArgs) (s : WordSimLoopState) :
    ProbComp (WordSimLoopState ⊕ WordPauseResult) := do
  let dummyMsg : CommitMsg (List Bool) (List Bool) := ⟨a.dummyNf, s.ctx, 0⟩
  let doneFalse : WordSimLoopState ⊕ WordPauseResult :=
    .inr ⟨dummyMsg, dummyMsg, .done false⟩
  let chooseComp :=
    if isChal then adv.chooseChallenge a.n s.round s.st
    else adv.choosePre a.n s.round s.st
  let choiceWord ← chooseComp
  let choice : PreSpendChoice (List Bool) :=
    if isChal then
      let c := challengeChoiceDecoder.decode choiceWord
      ⟨false, c.debit, c.st⟩
    else
      preSpendChoiceDecoder.decode choiceWord
  let noteSel := if !isChal && choice.client then s.note1 else s.note0
  let ok := spendAdmissible (bound a.n) noteSel.bal noteSel.ref choice.debit &&
    (!isChal || spendAdmissible (bound a.n) s.note1.bal s.note1.ref choice.debit)
  if !ok then
    return doneFalse
  else
    let nfPrime ← nfGen a.n
    let idx := 2 + (if isChal then preRounds a.n else 0) + s.round
    let tPrime := noteSel.bal + noteSel.ref - choice.debit
    if idx = a.cutoff then
      let cont : WordSimContinuation :=
        if isChal then
          .chal ⟨s.pk, s.ctx, s.note0, s.note1.bal, s.note1.ref, choice.st, choice.debit,
            nfPrime, tPrime, s.round⟩
        else
          .pre ⟨a.b, s.pk, s.ctx, s.note0, s.note1, choice.client, choice.debit, choice.st,
            nfPrime, tPrime, s.round⟩
      return .inr ⟨⟨nfPrime, s.ctx, tPrime⟩, dummyMsg, cont⟩
    else
      let rPrime ← Com.openSample a.n
      let next? ← simLoopStepAfterOpen isChal preRounds Com tag S bound sys adv
        ⟨a, s, choice, nfPrime, rPrime⟩
      pure (match next? with
      | none => doneFalse
      | some nextSt => .inl nextSt)

private theorem isPPTOn_simPauseStepBody (isChal : Bool) (preRounds : ℕ → ℕ)
    (hpreRounds : ComputableInPolyTime preRounds encUnary encUnary)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      encSecParamKeyBound encBits)
    (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (sys : WordProverSystem) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    IsPPTOn (encProd encWordSimLoopArgs encWordSimLoopState)
      (encSum encWordSimLoopState encWordPauseResult)
      (fun p => simPauseStepBody isChal preRounds Com tag S bound sys nfGen adv p.1 p.2) := by
  have := isPPTOn_simLoopStepAfterOpen isChal preRounds hpreRounds Com tag htag S bound hbound
    sys adv hadv
  cases isChal <;> realize_ppt [simPauseStepBody]

private noncomputable def simPauseStepWord (isChal : Bool) (preRounds : ℕ → ℕ)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (a : WordSimLoopArgs) :
    WordSimLoopState ⊕ WordPauseResult → ProbComp (WordSimLoopState ⊕ WordPauseResult)
  | .inl s => simPauseStepBody isChal preRounds Com tag S bound sys nfGen adv a s
  | .inr res => return .inr res

private noncomputable def runSimPauseWord (isChal : Bool) (preRounds : ℕ → ℕ)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (finish : WordSimLoopArgs → WordSimLoopState → ProbComp WordPauseResult)
    (a : WordSimLoopArgs) : ProbComp WordPauseResult := do
  let s ← OracleComp.iterate a.rem
    (simPauseStepWord isChal preRounds Com tag S bound sys nfGen adv a) (.inl a.init)
  match s with
  | .inr res => return res
  | .inl st => finish a st

private noncomputable def runChalPauseWord (preRounds : ℕ → ℕ)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (a : WordSimLoopArgs) : ProbComp WordPauseResult :=
  runSimPauseWord true preRounds Com tag S bound sys nfGen adv
    (fun a cs => do
      let g ← adv.guess a.n cs.st
      let dummyMsg : CommitMsg (List Bool) (List Bool) := ⟨a.dummyNf, cs.ctx, 0⟩
      return ⟨dummyMsg, dummyMsg, .done g⟩) a

private noncomputable def runPrePauseWord
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (preRounds challengeSpends : ℕ → ℕ)
    (adv : WordUnlinkAdversary) (a : WordSimLoopArgs) : ProbComp WordPauseResult :=
  runSimPauseWord false preRounds Com tag S bound sys nfGen adv
    (fun a ps => runChalPauseWord preRounds Com tag S bound sys nfGen adv
      (a.toChalArgs (challengeSpends a.n) ps)) a

private def simPauseResMax (pkLen ctxLen nfCap noteMax balCap refCap stMax roundMax : ℕ) : ℕ :=
  12 * ctxLen + 4 * pkLen + 12 * nfCap + 6 * noteMax + 8 * balCap + 2 * refCap +
    2 * stMax + roundMax + 80

private theorem encWordPauseResult_done_false_le {dummyNf ctx pk ctxInit : List Bool}
    {nfCap noteMax balCap refCap stMax roundMax : ℕ}
    (hctx : ctx.length = ctxInit.length) (hdn : dummyNf.length ≤ nfCap) :
    (encWordPauseResult ⟨⟨dummyNf, ctx, 0⟩, ⟨dummyNf, ctx, 0⟩, .done false⟩).length ≤
      simPauseResMax pk.length ctxInit.length nfCap noteMax balCap refCap stMax roundMax := by
  have hdm := length_encCommitMsg_le dummyNf ctx 0
  have h0 : (encNat 0).length ≤ 1 := by simp [encNat_apply]
  have htot := length_encWordPauseResult_le ⟨dummyNf, ctx, 0⟩ ⟨dummyNf, ctx, 0⟩ (.done false)
  have hdl := length_encWordSimContinuation_done_le false
  dsimp only [simPauseResMax]
  omega

private theorem pauseStepBody_invariant {State Choice : Type}
    {chooseComp : ProbComp Choice} {guard : Choice → Bool}
    {nfComp : ProbComp (List Bool)} {hitCutoff : Prop} [Decidable hitCutoff]
    {pauseRes : Choice → List Bool → WordPauseResult}
    {openComp : ProbComp (List Bool)}
    {afterOpen : Choice → List Bool → List Bool → ProbComp (Option State)}
    {doneFalse : WordPauseResult}
    {merge : Option State → State ⊕ WordPauseResult}
    {stateP : State → Prop} {resP : WordPauseResult → Prop}
    {next : State ⊕ WordPauseResult}
    (hnext : next ∈ (ProbComp.eval do
      let choice ← chooseComp
      if !guard choice then
        return .inr doneFalse
      else
        let nfPrime ← nfComp
        if hitCutoff then
          return .inr (pauseRes choice nfPrime)
        else
          let rPrime ← openComp
          let next? ← afterOpen choice nfPrime rPrime
          pure (merge next?)).support)
    (hmergeNone : merge none = .inr doneFalse)
    (hmergeSome : ∀ s, merge (some s) = .inl s)
    (hdone : resP doneFalse)
    (hpause : ∀ choice ∈ (ProbComp.eval chooseComp).support, guard choice = true →
      ∀ nfPrime ∈ (ProbComp.eval nfComp).support,
        hitCutoff → resP (pauseRes choice nfPrime))
    (hcont : ∀ choice ∈ (ProbComp.eval chooseComp).support, guard choice = true →
      ∀ nfPrime ∈ (ProbComp.eval nfComp).support,
        ¬ hitCutoff →
        ∀ rPrime ∈ (ProbComp.eval openComp).support,
        ∀ nextSt, some nextSt ∈ (ProbComp.eval (afterOpen choice nfPrime rPrime)).support →
          stateP nextSt) :
    Sum.elim stateP resP next := by
  simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hnext
  rcases hnext with ⟨choice, hch, hnext⟩
  cases hguard : guard choice with
  | false =>
    simp only [hguard, Bool.not_false, ↓reduceIte, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hnext
    subst hnext
    exact hdone
  | true =>
    simp only [hguard, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
      PMF.mem_support_bind_iff] at hnext
    rcases hnext with ⟨nfPrime, hnfP, hnext⟩
    by_cases hcut : hitCutoff
    · simp only [hcut, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hnext
      subst hnext
      exact hpause choice hch hguard nfPrime hnfP hcut
    · simp only [hcut, ↓reduceIte, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hnext
      rcases hnext with ⟨rPrime, hrP, next?, hnext?, hmatch⟩
      cases next? with
      | none =>
        rw [hmergeNone, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmatch
        subst hmatch
        exact hdone
      | some nextSt =>
        rw [hmergeSome, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmatch
        subst hmatch
        exact hcont choice hch hguard nfPrime hnfP hcut rPrime hrP nextSt hnext?

private theorem isPPTOn_pauseLoop {Args State : Type}
    {encArgs : Args ↪ List Bool} {encState : State ↪ List Bool}
    {rem : Args → ℕ} {init : Args → State}
    {step : Args → State ⊕ WordPauseResult → ProbComp (State ⊕ WordPauseResult)}
    {stepBody : Args → State → ProbComp (State ⊕ WordPauseResult)}
    {finish : Args → State → ProbComp WordPauseResult}
    (hrem : ComputableInPolyTime rem encArgs encUnary)
    (hinit : ComputableInPolyTime init encArgs encState)
    (hstepBody : IsPPTOn (encProd encArgs encState) (encSum encState encWordPauseResult)
      (fun p => stepBody p.1 p.2))
    (hstepInl : ∀ a s, step a (.inl s) = stepBody a s)
    (hstepInr : ∀ a res, step a (.inr res) = pure (.inr res))
    (hfinish : IsPPTOn (encProd encArgs encState) encWordPauseResult (fun p => finish p.1 p.2))
    (stateInv : Args → ℕ → State → Prop)
    (stateSize pauseResSize : Args → ℕ)
    (hstateSizePoly : ComputableInPolyTime stateSize encArgs encUnary)
    (hpauseResSizePoly : ComputableInPolyTime pauseResSize encArgs encUnary)
    (hbase : ∀ a, stateInv a 0 (init a))
    (hstateLen : ∀ a idx s, idx ≤ rem a → stateInv a idx s → (encState s).length ≤ stateSize a)
    (hpreserveInl : ∀ a idx s, idx < rem a → stateInv a idx s →
      ∀ next ∈ (ProbComp.eval (stepBody a s)).support,
        Sum.elim (stateInv a (idx + 1))
          (fun res => (encWordPauseResult res).length ≤ pauseResSize a) next) :
    IsPPTOn encArgs encWordPauseResult (fun a => do
      let s ← OracleComp.iterate (rem a) (step a) (.inl (init a))
      Sum.elim (finish a) pure s) := by
  let sumSize : Args → ℕ := fun a => max (stateSize a) (pauseResSize a) + 1
  let inv : Args → ℕ → State ⊕ WordPauseResult → Prop := fun a idx s =>
    Sum.elim (stateInv a idx) (fun res => (encWordPauseResult res).length ≤ pauseResSize a) s
  have hstep : IsPPTOn (encProd encArgs (encSum encState encWordPauseResult))
      (encSum encState encWordPauseResult) (fun p => step p.1 p.2) := by
    apply (by realize_ppt : IsPPTOn (encProd encArgs (encSum encState encWordPauseResult))
      (encSum encState encWordPauseResult)
      (fun p => Sum.elim (stepBody p.1) (fun res => pure (.inr res)) p.2)).congr
    rintro ⟨a, s | res⟩
    · exact congrArg ProbComp.eval (hstepInl a s).symm
    · exact congrArg ProbComp.eval (hstepInr a res).symm
  have hpreserve : ∀ a idx s, idx < rem a → inv a idx s →
      ∀ next ∈ (ProbComp.eval (step a s)).support, inv a (idx + 1) next := by
    intro a idx s hidx hs next hnext
    cases s with
    | inr res =>
      rw [hstepInr, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hnext
      subst hnext
      exact hs
    | inl st =>
      rw [hstepInl] at hnext
      exact hpreserveInl a idx st hidx hs next hnext
  have hsize : PolyBounded (fun a => (encArgs a).length) sumSize :=
    (by realize_ppt : ComputableInPolyTime sumSize encArgs encUnary).polyBounded
  have hboundInv : ∀ a idx s, idx ≤ rem a → inv a idx s →
      (encSum encState encWordPauseResult s).length ≤ sumSize a := by
    intro a idx s hidx hs
    rw [length_encSum]
    cases s with
    | inr res =>
      dsimp only [Sum.elim, sumSize]
      have : (encWordPauseResult res).length ≤ pauseResSize a := hs
      omega
    | inl st =>
      have hst : (encState st).length ≤ stateSize a := hstateLen a idx st hidx hs
      dsimp only [Sum.elim, sumSize]
      omega
  have := (IsPPTOn.iterateWith_spec hrem (initial := fun a => Sum.inl (init a))
    (by realize_ppt) hstep inv hbase hpreserve hsize hboundInv).1
  realize_ppt

private theorem isPPTOn_runSimPauseWord (isChal : Bool) (preRounds : ℕ → ℕ)
    (hpreRounds : ComputableInPolyTime preRounds encUnary encUnary)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      encSecParamKeyBound encBits)
    (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (sys : WordProverSystem) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT)
    (finish : WordSimLoopArgs → WordSimLoopState → ProbComp WordPauseResult)
    (hfinish : IsPPTOn (encProd encWordSimLoopArgs encWordSimLoopState) encWordPauseResult
      (fun p => finish p.1 p.2)) :
    IsPPTOn encWordSimLoopArgs encWordPauseResult
      (runSimPauseWord isChal preRounds Com tag S bound sys nfGen adv finish) := by
  obtain ⟨caps, hcaps⟩ :=
    exists_simLoopSpendBounds isChal preRounds Com tag S bound hbound sys nfGen hnfGen adv hadv
  let pauseResSize (a : WordSimLoopArgs) : ℕ :=
    simPauseResMax a.init.pk.length a.init.ctx.length (caps.nf a) (caps.noteSize a)
      (caps.bal a) (caps.ref a) (a.init.st.length + a.rem * caps.step a) (a.init.round + a.rem)
  refine (isPPTOn_pauseLoop (rem := fun a => a.rem) (init := fun a => a.init)
    (step := simPauseStepWord isChal preRounds Com tag S bound sys nfGen adv)
    (stepBody := simPauseStepBody isChal preRounds Com tag S bound sys nfGen adv) (finish := finish)
    (by realize_ppt) (by realize_ppt)
    (isPPTOn_simPauseStepBody isChal preRounds hpreRounds Com tag htag S bound hbound sys nfGen
      hnfGen adv hadv)
    (fun _ _ => rfl) (fun _ _ => rfl) hfinish (simLoopWithin caps) (simLoopStateSize caps)
    pauseResSize (by realize_ppt [simLoopStateSize, SimLoopBounds.noteSize])
    (by realize_ppt [pauseResSize, simPauseResMax, SimLoopBounds.noteSize])
    (fun a => (hcaps a).2.1) (fun _ _ _ => simLoopWithin_length) ?_).congr fun a => ?_
  · intro a idx s hidx hs next hnext
    have hspend := (hcaps a).2.2 idx s hidx hs
    obtain ⟨hpk, hctx, hround, hn0, hn1, hst⟩ := hs
    dsimp only [simPauseStepBody] at hnext
    refine pauseStepBody_invariant hnext rfl (fun _ => rfl)
      (encWordPauseResult_done_false_le (congrArg List.length hctx) (hcaps a).1)
      (fun choiceWord hchW hguard nfPrime hnfP _ => ?_)
      (fun choiceWord hchW hguard nfPrime hnfP _ rPrime hrP nextSt hnext =>
        (hspend choiceWord hchW hguard nfPrime hnfP).2.2.2.2 rPrime hrP nextSt hnext)
    obtain ⟨hnfPLen, htPLen, hdebLen, hchSt, _⟩ := hspend choiceWord hchW hguard nfPrime hnfP
    have hdmLe := length_encCommitMsg_le a.dummyNf s.ctx 0
    have h0 : (encNat 0).length ≤ 1 := by simp [encNat_apply]
    have hpkL : s.pk.length = a.init.pk.length := congrArg List.length hpk
    have hctxL : s.ctx.length = a.init.ctx.length := congrArg List.length hctx
    have hdn := (hcaps a).1
    have hsn0 := length_encSimNote_le hn0
    have hsn1 := length_encSimNote_le hn1
    rw [length_encWordPauseResult_le]
    cases isChal
    · set c := preSpendChoiceDecoder.decode choiceWord
      set tPrime := (if c.client then s.note1 else s.note0).bal +
        (if c.client then s.note1 else s.note0).ref - c.debit
      have hrealLe := length_encCommitMsg_le nfPrime s.ctx tPrime
      have hpLen := length_encWordSimContinuation_pre_le a.b s.pk s.ctx s.note0 s.note1
        c.client c.debit c.st nfPrime tPrime s.round
      simp only [Bool.false_eq_true, Bool.not_false, Bool.true_and, ↓reduceIte, c, tPrime,
        pauseResSize, simPauseResMax, SimLoopBounds.noteSize]
        at hpLen hchSt hrealLe htPLen hdebLen ⊢
      omega
    · set c := challengeChoiceDecoder.decode choiceWord
      set tPrime := s.note0.bal + s.note0.ref - c.debit
      have hrealLe := length_encCommitMsg_le nfPrime s.ctx tPrime
      have hcLen := length_encWordSimContinuation_chal_le s.pk s.ctx s.note0 s.note1.bal
        s.note1.ref c.st c.debit nfPrime tPrime s.round
      have ⟨_, hbal1, href1⟩ := hn1
      simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, c, tPrime,
        pauseResSize, simPauseResMax, SimLoopBounds.noteSize]
        at hcLen hchSt hrealLe htPLen hdebLen ⊢
      omega
  · simp only [runSimPauseWord, ProbComp.eval_bind]
    exact congrArg (PMF.bind _) (funext fun s => by cases s <;> rfl)

private theorem isPPTOn_runChalPauseWord (preRounds : ℕ → ℕ)
    (hpreRounds : ComputableInPolyTime preRounds encUnary encUnary)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      encSecParamKeyBound encBits)
    (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (sys : WordProverSystem) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    IsPPTOn encWordSimLoopArgs encWordPauseResult
      (runChalPauseWord preRounds Com tag S bound sys nfGen adv) :=
  isPPTOn_runSimPauseWord true preRounds hpreRounds Com tag htag S bound hbound sys nfGen hnfGen
    adv hadv _ (by realize_ppt)

private theorem isPPTOn_runPrePauseWord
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
    IsPPTOn encWordSimLoopArgs encWordPauseResult
      (runPrePauseWord Com tag S bound sys nfGen preRounds challengeSpends adv) := by
  have := isPPTOn_runChalPauseWord preRounds hpreRounds Com tag htag S bound hbound
    sys nfGen hnfGen adv hadv
  exact isPPTOn_runSimPauseWord false preRounds hpreRounds Com tag htag S bound hbound sys nfGen
    hnfGen adv hadv _ (by realize_ppt [WordSimLoopArgs.toChalArgs])

private theorem simPauseStepWord_eq (isChal : Bool) (preRounds : ℕ → ℕ)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (a b : WordSimLoopArgs) (hn : a.n = b.n) (hck : a.ck = b.ck)
    (hdnf : a.dummyNf = b.dummyNf) (hb : a.b = b.b) (hcut : a.cutoff = b.cutoff) :
    simPauseStepWord isChal preRounds Com tag S bound sys nfGen adv a =
      simPauseStepWord isChal preRounds Com tag S bound sys nfGen adv b := by
  funext s
  cases s with
  | inr res => rfl
  | inl st =>
    simp only [simPauseStepWord, simPauseStepBody, simLoopStepAfterOpen, hn, hck, hdnf, hb, hcut]

private def typedPauseLoop (isChal : Bool) {preRounds challengeSpends : ℕ}
    (env : SimEnv (List Bool) (List Bool) (List Bool) (List Bool)
      (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (adv : UnlinkAdversary (List Bool) (List Bool) (List Bool) (List Bool)
      (List Bool) (List Bool) (List Bool) (List Bool) preRounds challengeSpends)
    (pk ctx : List Bool) (b : Bool) (cutoff rem : ℕ)
    (hrem : rem ≤ if isChal then challengeSpends else preRounds)
    (note0 note1 : SimNote (List Bool)) (st : List Bool) :
    ProbComp (PauseResult (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      preRounds challengeSpends) :=
  if h : isChal then
    challengeLoopPause env adv pk ctx cutoff rem (by simpa [h] using hrem)
      note0 note1.bal note1.ref st
  else
    preLoopPause env adv pk ctx b cutoff rem (by simpa [h] using hrem) note0 note1 st

private theorem eval_simPause_notCutoff_eq (isChal : Bool) (preRounds challengeSpends : ℕ → ℕ)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (finish : WordSimLoopArgs → WordSimLoopState → ProbComp WordPauseResult)
    (hfinEq : ∀ a₁ a₂ s, a₁.n = a₂.n → a₁.ck = a₂.ck → a₁.dummyNf = a₂.dummyNf →
      a₁.b = a₂.b → a₁.cutoff = a₂.cutoff → finish a₁ s = finish a₂ s)
    (n : ℕ) (ck dummyNf pk ctx : List Bool) (b : Bool) (cutoff rem' round : ℕ)
    (hrem' : rem' ≤ if isChal then challengeSpends n else preRounds n)
    (note0 note1 : SimNote (List Bool)) (st : List Bool)
    (choice : PreSpendChoice (List Bool)) (nfPrime : List Bool)
    (hnext : ∀ resp : SpendResp (List Bool) (List Bool),
      let sel1 := !isChal && choice.client
      let noteSel := if sel1 then note1 else note0
      let noteUpdated : SimNote (List Bool) :=
        ⟨nfPrime, noteSel.bal + noteSel.ref - choice.debit, resp.refund⟩
      let note0' := if sel1 then note0 else noteUpdated
      let note1' :=
        if isChal then ⟨[], note1.bal + note1.ref - choice.debit, resp.refund⟩
        else if choice.client then noteUpdated else note1
      (ProbComp.eval (runSimPauseWord isChal preRounds Com tag S bound sys nfGen adv finish
        ⟨n, ck, dummyNf, b, cutoff, rem', ⟨pk, ctx, note0', note1', resp.st, round + 1⟩⟩)).map
          (WordPauseResult.toTyped (preRounds n) (challengeSpends n)) =
        ProbComp.eval (typedPauseLoop isChal
          ⟨Com.openingCommitment n, nfGen n, tag n, S.toScheme n, bound n, sys.prover n, ck,
            dummyNf⟩
          (adv.toTyped (preRounds n) (challengeSpends n) n) pk ctx b cutoff rem' hrem'
          note0' note1' resp.st)) :
    let sel1 := !isChal && choice.client
    let noteSel := if sel1 then note1 else note0
    let idx := 2 + (if isChal then preRounds n else 0) + round
    let args : WordSimLoopArgs :=
      ⟨n, ck, dummyNf, b, cutoff, rem' + 1, ⟨pk, ctx, note0, note1, st, round⟩⟩
    let dummyMsg : CommitMsg (List Bool) (List Bool) := ⟨dummyNf, ctx, 0⟩
    (ProbComp.eval (Com.openSample n)).bind (fun rPrime =>
      (ProbComp.eval (simLoopStepAfterOpen isChal preRounds Com tag S bound sys adv
        ⟨args, args.init, choice, nfPrime, rPrime⟩)).bind (fun next? =>
        (ProbComp.eval (OracleComp.iterate rem'
          (simPauseStepWord isChal preRounds Com tag S bound sys nfGen adv args)
          (match next? with
          | none => .inr ⟨dummyMsg, dummyMsg, .done false⟩
          | some nextSt => .inl nextSt))).bind fun s =>
          (ProbComp.eval (match s with | .inr res => pure res | .inl st' => finish args st')).map
            (WordPauseResult.toTyped (preRounds n) (challengeSpends n)))) =
    (ProbComp.eval (Com.openSample n)).bind (fun rPrime =>
      let tPrime := noteSel.bal + noteSel.ref - choice.debit
      let cPrime := Com.eval n ck (encCommitMsg
        (if idx < cutoff then dummyMsg else ⟨nfPrime, ctx, tPrime⟩)) rPrime
      (ProbComp.eval (sys.simulate n ck
        (encProofStatement (.spend ⟨pk, ctx, noteSel.nf, choice.debit, cPrime⟩)))).bind
        (fun pi =>
          (ProbComp.eval (if isChal then
              adv.finalizeChallenge n round choice.st noteSel.nf choice.debit cPrime pi
            else
              adv.finalizePre n round choice.st noteSel.nf choice.debit cPrime pi)).bind
            (fun rawResp =>
              let resp := spendRespDecoder.decode rawResp
              let noteUpdated : SimNote (List Bool) := ⟨nfPrime, tPrime, resp.refund⟩
              let note0' := if sel1 then note0 else noteUpdated
              let note1' :=
                if isChal then ⟨[], note1.bal + note1.ref - choice.debit, resp.refund⟩
                else if choice.client then noteUpdated else note1
              ProbComp.eval (if !(resp.refund < bound n &&
                  (S.toScheme n).verify pk (tag n cPrime resp.refund) resp.sig) then
                pure ⟨dummyMsg, dummyMsg, .done false⟩
              else typedPauseLoop isChal
                ⟨Com.openingCommitment n, nfGen n, tag n, S.toScheme n, bound n, sys.prover n, ck,
                  dummyNf⟩
                (adv.toTyped (preRounds n) (challengeSpends n) n) pk ctx b cutoff rem' hrem'
                note0' note1' resp.st)))) := by
  intro sel1 noteSel idx args dummyMsg
  have hfix (res : WordPauseResult) : OracleComp.iterate rem'
      (simPauseStepWord isChal preRounds Com tag S bound sys nfGen adv args)
      (.inr res) = pure (.inr res) :=
    OracleComp.iterate_eq_pure _ _ _ rfl
  dsimp only [args] at hfix
  simp only [simLoopStepAfterOpen, args, pmf_norm]
  peel_binds rPrime pi rawResp
  set resp := spendRespDecoder.decode rawResp
  set cPrime := Com.eval n ck (encCommitMsg
    (if idx < cutoff then dummyMsg else ⟨nfPrime, ctx, noteSel.bal + noteSel.ref - choice.debit⟩))
    rPrime
  cases hok : resp.refund < bound n && S.verify pk (tag n cPrime resp.refund) resp.sig with
  | false =>
    dsimp only [resp, cPrime, idx, noteSel, sel1] at hok ⊢
    simp only [hok, WordSignatureScheme.toScheme_verify, Bool.not_false, ↓reduceIte, hfix,
      WordPauseResult.toTyped, WordSimContinuation.toTyped, pmf_norm]
  | true =>
    dsimp only [resp, cPrime, idx, noteSel, sel1] at hok ⊢
    simp only [hok, WordSignatureScheme.toScheme_verify, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, pmf_norm]
    let noteUpdated : SimNote (List Bool) :=
      ⟨nfPrime, noteSel.bal + noteSel.ref - choice.debit, resp.refund⟩
    let note0' := if sel1 then note0 else noteUpdated
    let note1' :=
      if isChal then ⟨[], note1.bal + note1.ref - choice.debit, resp.refund⟩
      else if choice.client then noteUpdated else note1
    have hstepEq := simPauseStepWord_eq isChal preRounds Com tag S bound sys nfGen adv args
      ⟨n, ck, dummyNf, b, cutoff, rem', ⟨pk, ctx, note0', note1', resp.st, round + 1⟩⟩
      rfl rfl rfl rfl rfl
    have hih := hnext resp
    simp only [runSimPauseWord, pmf_norm] at hih
    dsimp only [args] at hstepEq ⊢
    rw [hstepEq]
    refine Eq.trans (congrArg (PMF.bind _) (funext fun x => ?_)) hih
    cases x with
    | inr res => rfl
    | inl s' =>
      exact congrArg (fun p => (ProbComp.eval p).map
        (WordPauseResult.toTyped (preRounds n) (challengeSpends n)))
        (hfinEq _ _ s' rfl rfl rfl rfl rfl)

private theorem run_simPauseIterate_eq (isChal : Bool) (preRounds challengeSpends : ℕ → ℕ)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (finish : WordSimLoopArgs → WordSimLoopState → ProbComp WordPauseResult)
    (hfinEq : ∀ a₁ a₂ s, a₁.n = a₂.n → a₁.ck = a₂.ck → a₁.dummyNf = a₂.dummyNf →
      a₁.b = a₂.b → a₁.cutoff = a₂.cutoff → finish a₁ s = finish a₂ s)
    (n : ℕ) (ck dummyNf pk ctx : List Bool) (b : Bool) (cutoff : ℕ)
    (hzero : ∀ note0 note1 st,
      (ProbComp.eval (finish
        ⟨n, ck, dummyNf, b, cutoff, 0,
          ⟨pk, ctx, note0, note1, st, if isChal then challengeSpends n else preRounds n⟩⟩
        ⟨pk, ctx, note0, note1, st, if isChal then challengeSpends n else preRounds n⟩)).map
        (WordPauseResult.toTyped (preRounds n) (challengeSpends n)) =
      ProbComp.eval (typedPauseLoop isChal
        ⟨Com.openingCommitment n, nfGen n, tag n, S.toScheme n, bound n, sys.prover n, ck, dummyNf⟩
        (adv.toTyped (preRounds n) (challengeSpends n) n) pk ctx b cutoff 0 (Nat.zero_le _)
        note0 note1 st))
    (rem : ℕ) (hrem : rem ≤ if isChal then challengeSpends n else preRounds n)
    (note0 note1 : SimNote (List Bool)) (st : List Bool) :
    (ProbComp.eval (runSimPauseWord isChal preRounds Com tag S bound sys nfGen adv finish
      ⟨n, ck, dummyNf, b, cutoff, rem,
        ⟨pk, ctx, note0, note1, st,
          (if isChal then challengeSpends n else preRounds n) - rem⟩⟩)).map
        (WordPauseResult.toTyped (preRounds n) (challengeSpends n)) =
      ProbComp.eval (typedPauseLoop isChal
        ⟨Com.openingCommitment n, nfGen n, tag n, S.toScheme n, bound n, sys.prover n, ck, dummyNf⟩
        (adv.toTyped (preRounds n) (challengeSpends n) n) pk ctx b cutoff rem hrem
        note0 note1 st) := by
  induction rem generalizing note0 note1 st with
  | zero =>
    simpa only [runSimPauseWord, OracleComp.iterate_zero, Nat.sub_zero, pmf_norm] using
      hzero note0 note1 st
  | succ rem' ih =>
    have hfix (res : WordPauseResult) := OracleComp.iterate_eq_pure rem'
      (simPauseStepWord isChal preRounds Com tag S bound sys nfGen adv
        ⟨n, ck, dummyNf, b, cutoff, rem' + 1, ⟨pk, ctx, note0, note1, st,
          (if isChal then challengeSpends n else preRounds n) - (rem' + 1)⟩⟩) (.inr res) rfl
    simp only [runSimPauseWord, OracleComp.iterate_succ_bind, ProbComp.eval_bind]
    cases isChal <;> (
      simp only [Bool.false_eq_true, ↓reduceIte] at hrem hfix
      simp only [typedPauseLoop, preLoopPause, challengeLoopPause, simPauseStepWord,
        simPauseStepBody, WordUnlinkAdversary.toTyped, Bool.false_eq_true, Bool.not_false,
        Bool.true_and, Bool.true_or, Bool.and_true, Bool.not_true, Bool.false_and, Bool.false_or,
        ↓reduceIte, ↓reduceDIte, pmf_norm]
      peel_binds choiceWord)
    · set choice := preSpendChoiceDecoder.decode choiceWord
      set noteSel := if choice.client then note1 else note0
      by_cases hguard : spendAdmissible (bound n) noteSel.bal noteSel.ref choice.debit
      · simp only [hguard, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pmf_norm]
        peel_binds nfPrime
        by_cases hcut : 2 + (preRounds n - (rem' + 1)) = cutoff
        · simp only [hcut, ↓reduceIte, hfix, WordPauseResult.toTyped, WordSimContinuation.toTyped,
            show preRounds n - (rem' + 1) < preRounds n by omega, ↓reduceDIte, noteSel, pmf_norm]
        · simpa only [hcut, typedPauseLoop, WordOpeningCommitment.openingCommitment,
            WordProverSystem.prover, WordUnlinkAdversary.toTyped, Bool.false_eq_true,
            Bool.not_false, Bool.true_and, ↓reduceIte, ↓reduceDIte, noteSel, pmf_norm] using
            eval_simPause_notCutoff_eq false preRounds challengeSpends Com tag S bound sys nfGen
              adv finish hfinEq n ck dummyNf pk ctx b cutoff rem' (preRounds n - (rem' + 1))
              (by simpa only [Bool.false_eq_true, ↓reduceIte] using Nat.le_of_succ_le hrem)
              note0 note1 st choice nfPrime fun resp => by
                simpa only [show preRounds n - (rem' + 1) + 1 = preRounds n - rem' by omega,
                  Bool.false_eq_true, ↓reduceIte] using ih (by omega) _ _ resp.st
      · simp only [hguard, Bool.not_false, ↓reduceIte, hfix, WordPauseResult.toTyped,
          WordSimContinuation.toTyped, pmf_norm]
    · set choice := challengeChoiceDecoder.decode choiceWord
      by_cases hguard : spendAdmissible (bound n) note0.bal note0.ref choice.debit &&
          spendAdmissible (bound n) note1.bal note1.ref choice.debit
      · simp only [hguard, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pmf_norm]
        peel_binds nfPrime
        by_cases hcut : 2 + preRounds n + (challengeSpends n - (rem' + 1)) = cutoff
        · simp only [hcut, ↓reduceIte, hfix, WordPauseResult.toTyped, WordSimContinuation.toTyped,
            show challengeSpends n - (rem' + 1) < challengeSpends n by omega, ↓reduceDIte, pmf_norm]
        · simp only [hcut, ↓reduceIte, WordOpeningCommitment.openingCommitment,
            WordProverSystem.prover, pmf_norm]
          have h := eval_simPause_notCutoff_eq true preRounds challengeSpends Com tag S bound sys
            nfGen adv finish hfinEq n ck dummyNf pk ctx b cutoff rem'
            (challengeSpends n - (rem' + 1))
            (by simpa only [↓reduceIte] using Nat.le_of_succ_le hrem) note0 note1 st
            ⟨false, choice.debit, choice.st⟩ nfPrime fun resp => by
              simpa only [show challengeSpends n - (rem' + 1) + 1 = challengeSpends n - rem' by
                omega, ↓reduceIte] using ih (by omega) _ _ resp.st
          simp only [typedPauseLoop, WordOpeningCommitment.openingCommitment,
            WordProverSystem.prover, WordUnlinkAdversary.toTyped, Bool.not_true, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, pmf_norm] at h
          exact h
      · simp only [hguard, Bool.not_false, ↓reduceIte, hfix, WordPauseResult.toTyped,
          WordSimContinuation.toTyped, pmf_norm]

private theorem run_chalPauseIterate_eq (preRounds challengeSpends : ℕ → ℕ)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (n : ℕ) (ck dummyNf pk ctx : List Bool) (cutoff rem : ℕ)
    (hrem : rem ≤ challengeSpends n) (noteAct : SimNote (List Bool))
    (balOther refOther : ℕ) (st : List Bool) :
    (ProbComp.eval (runChalPauseWord preRounds Com tag S bound sys nfGen adv
      ⟨n, ck, dummyNf, false, cutoff, rem,
        ⟨pk, ctx, noteAct, ⟨[], balOther, refOther⟩, st, challengeSpends n - rem⟩⟩)).map
        (WordPauseResult.toTyped (preRounds n) (challengeSpends n)) =
      ProbComp.eval (challengeLoopPause
        ⟨Com.openingCommitment n, nfGen n, tag n, S.toScheme n, bound n, sys.prover n, ck, dummyNf⟩
        (adv.toTyped (preRounds n) (challengeSpends n) n)
        pk ctx cutoff rem hrem noteAct balOther refOther st) :=
  run_simPauseIterate_eq true preRounds challengeSpends Com tag S bound sys nfGen adv
    (fun a cs => do
      let g ← adv.guess a.n cs.st
      let dummyMsg : CommitMsg (List Bool) (List Bool) := ⟨a.dummyNf, cs.ctx, 0⟩
      return ⟨dummyMsg, dummyMsg, .done g⟩)
    (fun _ _ _ hn _ hdnf _ _ => by simp only [hn, hdnf])
    n ck dummyNf pk ctx false cutoff
    (fun _ _ _ => by
      simp only [typedPauseLoop, challengeLoopPause, WordUnlinkAdversary.toTyped,
        WordPauseResult.toTyped, WordSimContinuation.toTyped, ↓reduceDIte, pmf_norm])
    rem hrem noteAct ⟨[], balOther, refOther⟩ st

private theorem run_prePauseIterate_eq (preRounds challengeSpends : ℕ → ℕ)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (n : ℕ) (ck dummyNf pk ctx : List Bool) (b : Bool) (cutoff rem : ℕ)
    (hrem : rem ≤ preRounds n) (note0 note1 : SimNote (List Bool)) (st : List Bool) :
    (ProbComp.eval (runPrePauseWord Com tag S bound sys nfGen preRounds challengeSpends adv
      ⟨n, ck, dummyNf, b, cutoff, rem, ⟨pk, ctx, note0, note1, st, preRounds n - rem⟩⟩)).map
        (WordPauseResult.toTyped (preRounds n) (challengeSpends n)) =
      ProbComp.eval (preLoopPause
        ⟨Com.openingCommitment n, nfGen n, tag n, S.toScheme n, bound n, sys.prover n, ck, dummyNf⟩
        (adv.toTyped (preRounds n) (challengeSpends n) n)
        pk ctx b cutoff rem hrem note0 note1 st) :=
  run_simPauseIterate_eq false preRounds challengeSpends Com tag S bound sys nfGen adv
    (fun a ps => runChalPauseWord preRounds Com tag S bound sys nfGen adv
      (a.toChalArgs (challengeSpends a.n) ps))
    (fun _ _ _ hn hck hdnf hb hcut => by
      simp only [WordSimLoopArgs.toChalArgs, hn, hck, hdnf, hb, hcut])
    n ck dummyNf pk ctx b cutoff
    (fun note0 note1 st => by
      simp only [typedPauseLoop, preLoopPause, Bool.false_eq_true, ↓reduceDIte]
      cases b <;>
        simpa only [WordSimLoopArgs.toChalArgs, Bool.false_eq_true, ↓reduceIte, Nat.sub_self] using
          run_chalPauseIterate_eq preRounds challengeSpends Com tag S bound sys nfGen adv n ck
            dummyNf pk ctx cutoff (challengeSpends n) (le_refl _) _ _ _ st)
    rem hrem note0 note1 st

private structure WordRunPauseArgs where
  n : ℕ
  ck : List Bool
  dummyNf : List Bool
  b : Bool
  pauseSlot : ℕ

private enc_structure encWordRunPauseArgs : WordRunPauseArgs where
  n : encUnary, ck : encBits, dummyNf : encBits, b : encBool, pauseSlot : encUnary

attribute [local fun_prop] encWordRunPauseArgs_n_polyTime encWordRunPauseArgs_ck_polyTime
  encWordRunPauseArgs_dummyNf_polyTime encWordRunPauseArgs_b_polyTime
  encWordRunPauseArgs_pauseSlot_polyTime encWordRunPauseArgs_mk_polyTime

private structure WordPauseAfterPi0Ctx where
  args : WordRunPauseArgs
  initOut : InitOutput (List Bool) (List Bool) (List Bool)
  nf0 : List Bool
  c0 : List Bool
  pi0 : List Bool

private enc_structure encWordPauseAfterPi0Ctx : WordPauseAfterPi0Ctx where
  args : encWordRunPauseArgs, initOut : encInitOutput, nf0 : encBits, c0 : encBits, pi0 : encBits

attribute [local fun_prop] encWordPauseAfterPi0Ctx_args_polyTime
  encWordPauseAfterPi0Ctx_initOut_polyTime encWordPauseAfterPi0Ctx_nf0_polyTime
  encWordPauseAfterPi0Ctx_c0_polyTime encWordPauseAfterPi0Ctx_pi0_polyTime
  encWordPauseAfterPi0Ctx_mk_polyTime

private noncomputable def runPauseAfterNf1Word
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (preRounds challengeSpends : ℕ → ℕ)
    (adv : WordUnlinkAdversary) (p : WordPauseAfterPi0Ctx × List Bool) :
    ProbComp WordPauseResult := do
  let u := p.1.args
  let initOut := p.1.initOut
  let nf1 := p.2
  let dummyMsg : CommitMsg (List Bool) (List Bool) := ⟨u.dummyNf, initOut.ctx, 0⟩
  let r1 ← Com.openSample u.n
  let c1 := Com.eval u.n u.ck (encCommitMsg dummyMsg) r1
  let stmt1 := encProofStatement (.issue ⟨initOut.ctx, c1, initOut.t1⟩)
  let pi1 ← sys.simulate u.n u.ck stmt1
  let rawIss ← adv.issue u.n initOut.st p.1.c0 p.1.pi0 c1 pi1
  let issResp := issueRespDecoder.decode rawIss
  if !(S.verify initOut.pk (tag u.n p.1.c0 0) issResp.s0 &&
      S.verify initOut.pk (tag u.n c1 0) issResp.s1) then
    return ⟨dummyMsg, dummyMsg, .done false⟩
  else
    let preInit : WordSimLoopState := {
      pk := initOut.pk, ctx := initOut.ctx,
      note0 := ⟨p.1.nf0, initOut.t0, 0⟩, note1 := ⟨nf1, initOut.t1, 0⟩,
      st := issResp.st, round := 0
    }
    runPrePauseWord Com tag S bound sys nfGen preRounds challengeSpends adv
      { n := u.n, ck := u.ck, dummyNf := u.dummyNf, b := u.b, cutoff := u.pauseSlot,
        rem := preRounds u.n, init := preInit }

private theorem isPPTOn_runPauseAfterNf1Word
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
    IsPPTOn (encProd encWordPauseAfterPi0Ctx encBits) encWordPauseResult
      (runPauseAfterNf1Word Com tag S bound sys nfGen preRounds challengeSpends adv) := by
  have := isPPTOn_runPrePauseWord Com tag htag S bound hbound sys nfGen hnfGen
    preRounds challengeSpends hpreRounds hchallengeSpends adv hadv
  realize_ppt [runPauseAfterNf1Word]

private noncomputable def runPauseWord
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (preRounds challengeSpends : ℕ → ℕ)
    (adv : WordUnlinkAdversary) (u : WordRunPauseArgs) : ProbComp WordPauseResult := do
  let rawInit ← adv.init u.n u.ck
  let initOut := initOutputDecoder.decode rawInit
  let dummyMsg : CommitMsg (List Bool) (List Bool) := ⟨u.dummyNf, initOut.ctx, 0⟩
  if !(0 < initOut.t0 && initOut.t0 < bound u.n &&
      0 < initOut.t1 && initOut.t1 < bound u.n) then
    return ⟨dummyMsg, dummyMsg, .done false⟩
  else
    let nf0 ← nfGen u.n
    if 0 = u.pauseSlot then
      return ⟨⟨nf0, initOut.ctx, initOut.t0⟩, dummyMsg,
        .issue0 ⟨u.b, initOut.pk, initOut.ctx, initOut.t0, initOut.t1, initOut.st, nf0⟩⟩
    else
      let r0 ← Com.openSample u.n
      let c0 := Com.eval u.n u.ck (encCommitMsg dummyMsg) r0
      let stmt0 := encProofStatement (.issue ⟨initOut.ctx, c0, initOut.t0⟩)
      let pi0 ← sys.simulate u.n u.ck stmt0
      let nf1 ← nfGen u.n
      if 1 = u.pauseSlot then
        return ⟨⟨nf1, initOut.ctx, initOut.t1⟩, dummyMsg,
          .issue1 ⟨u.b, initOut.pk, initOut.ctx, initOut.t0, initOut.t1, initOut.st, nf0, c0, pi0,
            nf1⟩⟩
      else
        runPauseAfterNf1Word Com tag S bound sys nfGen preRounds challengeSpends adv
          (⟨u, initOut, nf0, c0, pi0⟩, nf1)

private theorem isPPTOn_runPauseWord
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
    IsPPTOn encWordRunPauseArgs encWordPauseResult
      (runPauseWord Com tag S bound sys nfGen preRounds challengeSpends adv) := by
  have := isPPTOn_runPauseAfterNf1Word Com tag htag S bound hbound sys nfGen hnfGen
    preRounds challengeSpends hpreRounds hchallengeSpends adv hadv
  realize_ppt [runPauseWord]

private theorem eval_runPauseWord_eq
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (preRounds challengeSpends : ℕ → ℕ)
    (adv : WordUnlinkAdversary) (n : ℕ) (ck dummyNf : List Bool) (b : Bool) (cutoff : ℕ) :
    (ProbComp.eval (runPauseWord Com tag S bound sys nfGen preRounds challengeSpends adv
        ⟨n, ck, dummyNf, b, cutoff⟩)).map
        (WordPauseResult.toTyped (preRounds n) (challengeSpends n)) =
      ProbComp.eval (Unlinkability.runPause
        ⟨Com.openingCommitment n, nfGen n, tag n, S.toScheme n, bound n, sys.prover n, ck,
          dummyNf⟩
        (adv.toTyped (preRounds n) (challengeSpends n) n) b cutoff) := by
  simp only [runPauseWord, runPause, WordUnlinkAdversary.toTyped, pmf_norm]
  peel_binds rawInit
  set initOut := initOutputDecoder.decode rawInit
  cases hbounds :
      0 < initOut.t0 && initOut.t0 < bound n && 0 < initOut.t1 && initOut.t1 < bound n with
  | false =>
    simp [WordPauseResult.toTyped, WordSimContinuation.toTyped]
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pmf_norm]
    peel_binds nf0
    by_cases h0 : 0 = cutoff
    · simp [h0, WordPauseResult.toTyped, WordSimContinuation.toTyped]
    · simp only [h0, ↓reduceIte, WordOpeningCommitment.openingCommitment,
        WordProverSystem.prover, pmf_norm]
      peel_binds r0 pi0 nf1
      by_cases h1 : 1 = cutoff
      · simp [h1, WordPauseResult.toTyped, WordSimContinuation.toTyped]
      · simp only [h1, ↓reduceIte, runPauseAfterNf1Word, pmf_norm]
        peel_binds r1 pi1 rawIss
        set issResp := issueRespDecoder.decode rawIss
        set c0 := Com.eval n ck (encCommitMsg ⟨dummyNf, initOut.ctx, 0⟩) r0
        set c1 := Com.eval n ck (encCommitMsg ⟨dummyNf, initOut.ctx, 0⟩) r1
        cases hiss : S.verify initOut.pk (tag n c0 0) issResp.s0 &&
            S.verify initOut.pk (tag n c1 0) issResp.s1 with
        | false =>
          dsimp only [issResp, c0, c1] at hiss ⊢
          simp only [hiss, WordSignatureScheme.toScheme_verify, Bool.not_false, ↓reduceIte,
            pmf_norm]
          rfl
        | true =>
          dsimp only [issResp, c0, c1] at hiss ⊢
          simp only [hiss, WordSignatureScheme.toScheme_verify, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte]
          simpa only [Nat.sub_self, WordOpeningCommitment.openingCommitment,
            WordProverSystem.prover, WordUnlinkAdversary.toTyped] using
            run_prePauseIterate_eq preRounds challengeSpends Com tag S bound sys nfGen adv n ck
              dummyNf initOut.pk initOut.ctx b cutoff (preRounds n) (le_refl _)
              ⟨nf0, initOut.t0, 0⟩ ⟨nf1, initOut.t1, 0⟩ issResp.st

/-- Word-level `Encryption.WordAdversary` hiding reduction realizing
`Unlinkability.unlinkHidingReduction` via dyadic slot sampling (`sampleDyadicIndex`). -/
noncomputable def unlinkHidingReductionWord
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (preRounds challengeSpends : ℕ → ℕ)
    (adv : WordUnlinkAdversary) : Encryption.WordAdversary where
  choose n keyWord := do
    let ck := ((Decoder.pair Decoder.unary Decoder.bits).decode keyWord).2
    let total := 2 + preRounds n + challengeSpends n
    let hop ← ProbComp.sampleDyadicIndex total
    if hop < total then
      let dummyNf ← nfGen n
      let b ← ProbComp.uniform Bool
      let res ← runPauseWord Com tag S bound sys nfGen preRounds challengeSpends adv
        ⟨n, ck, dummyNf, b, hop⟩
      return
        { msg₀ := encCommitMsg res.msgReal, msg₁ := encCommitMsg res.msgDummy,
          state := encWordUnlinkHidingState ⟨ck, dummyNf, b, hop, res.cont⟩ }
    else
      let dummyMsg := encCommitMsg ⟨[], [], 0⟩
      return
        { msg₀ := dummyMsg, msg₁ := dummyMsg,
          state := encWordUnlinkHidingState ⟨ck, [], true, 0, .done false⟩ }
  guess n stateWord cStar := do
    let st := wordUnlinkHidingStateDecoder.decode stateWord
    let g ← resumeAfterComWord Com tag S bound sys nfGen preRounds challengeSpends adv n st cStar
    return decide (g = st.b)

/-- `unlinkHidingReductionWord` is uniform strict PPT (`Encryption.WordAdversary.IsPPT`). -/
theorem isPPT_unlinkHidingReductionWord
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
    (unlinkHidingReductionWord Com tag S bound sys nfGen preRounds challengeSpends adv).IsPPT := by
  constructor
  · have := isPPTOn_runPauseWord Com tag htag S bound hbound sys nfGen hnfGen
      preRounds challengeSpends hpreRounds hchallengeSpends adv hadv
    realize_ppt [unlinkHidingReductionWord]
  · have := isPPTOn_resumeAfterComWord Com tag htag S bound hbound sys nfGen hnfGen
      preRounds challengeSpends hpreRounds hchallengeSpends adv hadv
    realize_ppt [unlinkHidingReductionWord]

/-- Exact scaled hiding-advantage correspondence between `Unlinkability.unlinkHidingReduction`
and `unlinkHidingReductionWord` at security parameter `n`. -/
theorem advantage_hidingGame_unlinkHidingReductionWord_eq
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (preRounds challengeSpends : ℕ → ℕ)
    (adv : WordUnlinkAdversary) (n : ℕ) :
    ((2 + preRounds n + challengeSpends n : ℕ) : ℝ) *
        (Experiment.advantage
          ((Com.openingCommitment n).toScheme.hidingExperiment
            (unlinkHidingReduction (Com.openingCommitment n) (nfGen n) (tag n) (S.toScheme n)
              (bound n) (sys.prover n) (adv.toTyped (preRounds n) (challengeSpends n) n)) false)
          ((Com.openingCommitment n).toScheme.hidingExperiment
            (unlinkHidingReduction (Com.openingCommitment n) (nfGen n) (tag n) (S.toScheme n)
              (bound n) (sys.prover n) (adv.toTyped (preRounds n) (challengeSpends n) n)) true) :
          ℝ) =
      ((dyadicSize (2 + preRounds n + challengeSpends n) : ℕ) : ℝ) *
        (Game.advantage
          (Com.toCommitmentScheme.hidingGame Com.keyDist
            (unlinkHidingReductionWord Com tag S bound sys nfGen preRounds challengeSpends adv)
            false n)
          (Com.toCommitmentScheme.hidingGame Com.keyDist
            (unlinkHidingReductionWord Com tag S bound sys nfGen preRounds challengeSpends adv)
            true n) : ℝ) := by
  let N : ℕ := 2 + preRounds n + challengeSpends n
  let D : ℕ := dyadicSize N
  have hNpos : 0 < N := by dsimp only [N]; omega
  have : NeZero N := ⟨hNpos.ne'⟩
  have hle : N ≤ D := (lt_dyadicSize N).le
  let slotGame (bHide : Bool) (slot : ℕ) : Game := do
    let ck ← ProbComp.eval (Com.keyGen n)
    let dummyNf ← ProbComp.eval (nfGen n)
    let b ← ProbComp.eval (ProbComp.uniform Bool)
    let res ← ProbComp.eval (runPauseWord Com tag S bound sys nfGen preRounds challengeSpends adv
      ⟨n, ck, dummyNf, b, slot⟩)
    let r ← ProbComp.eval (Com.openSample n)
    let cStar := Com.eval n ck
      (encCommitMsg (if bHide then res.msgDummy else res.msgReal)) r
    let g ← ProbComp.eval
      (resumeAfterComWord Com tag S bound sys nfGen preRounds challengeSpends adv
        n ⟨ck, dummyNf, b, slot, res.cont⟩ cStar)
    return decide (g = b)
  have hTyped (bHide : Bool) :
      ProbComp.eval ((Com.openingCommitment n).toScheme.hidingExperiment
        (unlinkHidingReduction (Com.openingCommitment n) (nfGen n) (tag n) (S.toScheme n)
          (bound n) (sys.prover n) (adv.toTyped (preRounds n) (challengeSpends n) n)) bHide) =
        (PMF.uniformOfFintype (Fin N)).bind fun h => slotGame bHide h.val := by
    simp only [Commitment.Scheme.hidingExperiment, lrExperiment, unlinkHidingReduction,
      OpeningCommitment.toScheme, Commitment.Scheme.commitment,
      WordOpeningCommitment.openingCommitment, WordProverSystem.prover,
      ProbComp.eval_uniform, ↓reduceIte, pmf_norm, slotGame, N]
    peel_binds ck dummyNf b h
    have hpause := eval_runPauseWord_eq Com tag S bound sys nfGen preRounds challengeSpends adv
      n ck dummyNf b h.val
    simp only [WordOpeningCommitment.openingCommitment, WordProverSystem.prover] at hpause
    rw [← hpause]
    simp only [pmf_norm]
    peel_binds wres r
    have hsel : (MessagePair.mk wres.msgReal wres.msgDummy).select bHide =
        if bHide then wres.msgDummy else wres.msgReal := by
      cases bHide <;> rfl
    simp only [WordPauseResult.toTyped, hsel]
    have hres :=
      eval_resumeAfterComWord_eq Com tag S bound sys nfGen preRounds challengeSpends adv n
        ⟨ck, dummyNf, b, h.val, wres.cont⟩
        (Com.eval n ck (encCommitMsg (if bHide then wres.msgDummy else wres.msgReal)) r)
    simp only [WordOpeningCommitment.openingCommitment, WordProverSystem.prover] at hres
    rw [← hres]
  have hWord (bHide : Bool) :
      Com.toCommitmentScheme.hidingGame Com.keyDist
          (unlinkHidingReductionWord Com tag S bound sys nfGen preRounds challengeSpends adv)
          bHide n =
        (PMF.uniformOfFintype (Fin D)).bind
          fun h => if h.val < N then slotGame bHide h.val else PMF.pure false := by
    simp only [CommitmentScheme.hidingGame, CommitmentScheme.hidingForKey,
      WordOpeningCommitment.keyDist, WordOpeningCommitment.toCommitmentScheme,
      unlinkHidingReductionWord, ProbComp.eval_sampleDyadicIndex, Decoder.decode_enc, and_true,
      pmf_norm, D, N]
    peel_binds h
    by_cases hlt : h.val < 2 + preRounds n + challengeSpends n
    · simp only [hlt, ↓reduceIte, wordUnlinkHidingStateDecoder.decode_enc, slotGame, pmf_norm]
      peel_binds ck dummyNf b wres r
      cases bHide <;> rfl
    · simp only [hlt, ↓reduceIte, wordUnlinkHidingStateDecoder.decode_enc,
        resumeAfterComWord_done, Bool.false_eq_true, decide_false, PMF.bind_const, pmf_norm]
  let f (i : ℕ) : ℝ :=
    (Game.succProbability (slotGame false i) : ℝ) - Game.succProbability (slotGame true i)
  have hdiff (i : Fin D) :
      (Game.succProbability (if i.val < N then slotGame false i.val else PMF.pure false) : ℝ) -
        Game.succProbability (if i.val < N then slotGame true i.val else PMF.pure false) =
      if i.val < N then f i.val else 0 := by
    split_ifs <;> simp [f, Game.succProbability]
  simp only [Experiment.advantage, Game.coe_advantage, hTyped false, hTyped true, hWord false,
    hWord true, Game.succProbability_uniform, NNReal.coe_div, NNReal.coe_sum, NNReal.coe_natCast,
    Fintype.card_fin, ← sub_div, ← Finset.sum_sub_distrib, hdiff]
  have heq := congrArg abs (mul_uniform_eq_padded_ite N D hNpos hle f)
  rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast] at heq
  simpa only [f] using heq

end HidingReduction

/-! ### 5. Word-level unlinkability game and concrete/asymptotic security -/

section WordUnlinkabilityGame

/-- Word-level adaptive malicious-issuer unlinkability experiment at security parameter `n`. -/
@[expose] noncomputable def unlinkabilityWordGame
    (Com : WordOpeningCommitment) (nfGen : ℕ → ProbComp (List Bool))
    (tag : ℕ → List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (bound : ℕ → ℕ) (sys : WordProverSystem) (preRounds challengeSpends : ℕ → ℕ)
    (adv : WordUnlinkAdversary) (b : Bool) (n : ℕ) : Game :=
  unlinkabilityExperiment (Com.openingCommitment n) (nfGen n) (tag n) (S.toScheme n)
    (bound n) (sys.prover n) (adv.toTyped (preRounds n) (challengeSpends n) n) b

/-- Concrete adaptive malicious-issuer unlinkability advantage bound for `unlinkabilityWordGame`
via `zkDistinguisherWord` against `multiProofZKWordGame` and `unlinkHidingReductionWord` against
`Com.toCommitmentScheme.hidingGame`. -/
theorem unlinkabilityWordGame_advantage_le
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
    (preRounds challengeSpends : ℕ → ℕ) (adv : WordUnlinkAdversary) (n : ℕ) :
    (Game.advantage
      (unlinkabilityWordGame Com nfGen tag S bound sys preRounds challengeSpends adv false n)
      (unlinkabilityWordGame Com nfGen tag S bound sys preRounds challengeSpends adv true n) :
        ℝ) ≤
      2 * (Game.advantage
        (multiProofZKWordGame Com tag S bound sys
          (zkDistinguisherWord Com nfGen tag S bound proofBound preRounds challengeSpends adv)
          true n)
        (multiProofZKWordGame Com tag S bound sys
          (zkDistinguisherWord Com nfGen tag S bound proofBound preRounds challengeSpends adv)
          false n) : ℝ) +
        2 * ((dyadicSize (2 + preRounds n + challengeSpends n) : ℕ) : ℝ) *
          (Game.advantage
            (Com.toCommitmentScheme.hidingGame Com.keyDist
              (unlinkHidingReductionWord Com tag S bound sys nfGen preRounds challengeSpends adv)
              false n)
            (Com.toCommitmentScheme.hidingGame Com.keyDist
              (unlinkHidingReductionWord Com tag S bound sys nfGen preRounds challengeSpends adv)
              true n) : ℝ) := by
  have hbase := unlinkabilityExperiment_advantage_le (Com.openingCommitment n) (nfGen n) (tag n)
    (S.toScheme n) (bound n) (sys.prover n) (adv.toTyped (preRounds n) (challengeSpends n) n)
  have hzkT := eval_multiProofZKWordGame_eq Com nfGen tag S bound sys proofBound hproofBoundP
    hproofBoundS hproofMono preRounds challengeSpends adv true n
  have hzkF := eval_multiProofZKWordGame_eq Com nfGen tag S bound sys proofBound hproofBoundP
    hproofBoundS hproofMono preRounds challengeSpends adv false n
  simp only [↓reduceIte, Bool.false_eq_true] at hzkT hzkF
  have hhide := advantage_hidingGame_unlinkHidingReductionWord_eq Com tag S bound sys nfGen
    preRounds challengeSpends adv n
  rw [← hzkT, ← hzkF] at hbase
  rw [mul_assoc, hhide, ← mul_assoc] at hbase
  exact hbase

/-- Asymptotic adaptive malicious-issuer unlinkability for uniform strict-PPT word adversaries with
additive per-round state growth: assuming polynomial-time `Com`, `nfGen`, `tag`, `bound`,
`preRounds`, `challengeSpends`, a polynomial-time valid-signature length bound for `S`, multi-proof
computational zero knowledge (`WordMultiProofZK`), and commitment hiding
(`Com.toCommitmentScheme.ComputationalHiding`), every uniform strict-PPT `WordUnlinkAdversary`
with additive per-round state growth has negligible advantage in `unlinkabilityWordGame`. -/
theorem negligible_unlinkabilityWordGame_of_wordMultiProofZK
    (Com : WordOpeningCommitment) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      encSecParamKeyBound encBits)
    (S : WordSignatureScheme)
    (hsigVerify : ∃ sigVerifyBound : ℕ → ℕ → ℕ,
      ComputableInPolyTime (fun p : ℕ × ℕ => sigVerifyBound p.1 p.2) encNatPair encUnary ∧
      ∀ n pk msg sig, S.verify pk msg sig = true →
        sig.length ≤ sigVerifyBound n (pk.length + msg.length))
    (bound : ℕ → ℕ) (hbound : ComputableInPolyTime bound encUnary encNat)
    (sys : WordProverSystem) (preRounds challengeSpends : ℕ → ℕ)
    (hpreRounds : ComputableInPolyTime preRounds encUnary encUnary)
    (hchallengeSpends : ComputableInPolyTime challengeSpends encUnary encUnary)
    (hzk : WordMultiProofZK Com tag S bound sys)
    (hhide : Com.toCommitmentScheme.ComputationalHiding Com.keyDist)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    Negligible fun n =>
      Game.advantage
        (unlinkabilityWordGame Com nfGen tag S bound sys preRounds challengeSpends adv false n)
        (unlinkabilityWordGame Com nfGen tag S bound sys preRounds challengeSpends adv true n) := by
  obtain ⟨proofBound, hproofPoly, hproofMono, hproofP, hproofS⟩ := sys.exists_proof_length_bound
  obtain ⟨sigVerifyBound, hsigPoly, hsigBound⟩ := hsigVerify
  have hZK := hzk (zkDistinguisherWord Com nfGen tag S bound proofBound preRounds challengeSpends
      adv)
    (isOraclePPT_zkDistinguisherWord Com nfGen hnfGen tag htag S sigVerifyBound hsigPoly hsigBound
      bound hbound proofBound hproofPoly preRounds challengeSpends hpreRounds hchallengeSpends
      adv hadv)
  have hHide := hhide
    (unlinkHidingReductionWord Com tag S bound sys nfGen preRounds challengeSpends adv)
    (isPPT_unlinkHidingReductionWord Com tag htag S bound hbound sys nfGen hnfGen preRounds
      challengeSpends hpreRounds hchallengeSpends adv hadv)
  negligible using fun n => unlinkabilityWordGame_advantage_le Com nfGen tag S bound sys
    proofBound hproofP hproofS hproofMono preRounds challengeSpends adv n

end WordUnlinkabilityGame

end Cslib.Crypto.AnonymousToken.Unlinkability
