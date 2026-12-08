/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate


public import CslibFrontier.Crypto.Protocols.AnonymousToken.UnlinkabilityPolyTime.SimLoops
public import CslibFrontier.Crypto.Protocols.AnonymousToken.UnlinkabilityPolyTime.ZKDistinguisher
-- `import all`: reads private `Encoding` branch/cap/step helpers
-- (`length_encCommitMsg_dummy_le`, `length_encCommitMsg_le_of_lengths`,
-- `length_encSimNote_le`, `simNoteMax`, `WordPauseResult.toTyped`).
import all CslibFrontier.Crypto.Protocols.AnonymousToken.UnlinkabilityPolyTime.Encoding
-- `import all`: reads private `SimLoops` cap/loop helpers (`exists_simChalSpendBounds`,
-- `exists_simPreSpendBounds`,
-- `isPPTOn_*`, `eval_resumeAfterComWord_eq`, `simChal*`, `simPre*`).
import all CslibFrontier.Crypto.Protocols.AnonymousToken.UnlinkabilityPolyTime.SimLoops
-- `import all`: reads private `Unlinkability` simulator hybrids (`challengeLoopPause`,
-- `preLoopPause`, `runPause`, `resumeAfterCom`, `preLoopSim`, `challengeLoopSim`).
import all CslibFrontier.Crypto.Protocols.AnonymousToken.Unlinkability
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Adaptive
import CslibFrontier.Computability.Probabilistic.PPT.Cases
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Negligible
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.OptionMatch


/-!
# Pause simulators, hiding reduction `unlinkHidingReductionWord`, and unlinkability security

Certifies `unlinkHidingReductionWord` (`isPPT_unlinkHidingReductionWord`), its exact hiding
advantage transfer (`advantage_hidingGame_unlinkHidingReductionWord_eq`), and the concrete and
asymptotic malicious-issuer unlinkability theorems (`unlinkabilityWordGame_advantage_le` and
`negligible_unlinkabilityWordGame_of_wordMultiProofZK`).
-/

@[expose] public section

namespace Cslib.Crypto.AnonymousToken.Unlinkability

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

section HidingReduction

/-! ##### 4c. Pause simulators and hiding reduction -/

private abbrev encWordSimContSum : WordSimContSum ↪ List Bool :=
  encSum encWordContIssue0 (encSum encWordContIssue1
    (encSum encWordContPre (encSum encWordContChal encBool)))

@[local fun_prop]
private theorem encWordSimContinuation_issue0_polyTime {γ : Type} {eg : γ ↪ List Bool}
    {f : γ → WordContIssue0} (hf : ComputableInPolyTime f eg encWordContIssue0) :
    ComputableInPolyTime (fun x => WordSimContinuation.issue0 (f x))
      eg encWordSimContinuation :=
  (by fun_prop : ComputableInPolyTime (fun x => (Sum.inl (f x) : WordSimContSum))
    eg encWordSimContSum).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem encWordSimContinuation_issue1_polyTime {γ : Type} {eg : γ ↪ List Bool}
    {f : γ → WordContIssue1} (hf : ComputableInPolyTime f eg encWordContIssue1) :
    ComputableInPolyTime (fun x => WordSimContinuation.issue1 (f x))
      eg encWordSimContinuation :=
  (by fun_prop : ComputableInPolyTime (fun x => (Sum.inr (.inl (f x)) : WordSimContSum))
    eg encWordSimContSum).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem encWordSimContinuation_pre_polyTime {γ : Type} {eg : γ ↪ List Bool}
    {f : γ → WordContPre} (hf : ComputableInPolyTime f eg encWordContPre) :
    ComputableInPolyTime (fun x => WordSimContinuation.pre (f x))
      eg encWordSimContinuation :=
  (by fun_prop : ComputableInPolyTime (fun x => (Sum.inr (.inr (.inl (f x))) : WordSimContSum))
    eg encWordSimContSum).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem encWordSimContinuation_chal_polyTime {γ : Type} {eg : γ ↪ List Bool}
    {f : γ → WordContChal} (hf : ComputableInPolyTime f eg encWordContChal) :
    ComputableInPolyTime (fun x => WordSimContinuation.chal (f x))
      eg encWordSimContinuation :=
  (by fun_prop :
    ComputableInPolyTime (fun x => (Sum.inr (.inr (.inr (.inl (f x)))) : WordSimContSum))
      eg encWordSimContSum).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem encWordSimContinuation_done_polyTime {γ : Type} {eg : γ ↪ List Bool}
    {g : γ → Bool} (hg : ComputableInPolyTime g eg encBool) :
    ComputableInPolyTime (fun x => WordSimContinuation.done (g x))
      eg encWordSimContinuation :=
  (by fun_prop :
    ComputableInPolyTime (fun x => (Sum.inr (.inr (.inr (.inr (g x)))) : WordSimContSum))
      eg encWordSimContSum).of_enc_eq fun _ => rfl

private theorem length_encWordPauseResult_le
    (mReal mDummy : CommitMsg (List Bool) (List Bool)) (cont : WordSimContinuation) :
    (encWordPauseResult ⟨mReal, mDummy, cont⟩).length =
      2 * (encCommitMsg mReal).length + 2 * (encCommitMsg mDummy).length +
        (encWordSimContinuation cont).length + 2 := by
  enc_len [encWordPauseResult_apply]

private theorem length_encWordSimContinuation_done_le (g : Bool) :
    (encWordSimContinuation (.done g)).length = 5 := by
  enc_len [encWordSimContinuation, encOfEquiv_apply, wordSimContEquiv, Equiv.coe_fn_mk]

private theorem length_encWordSimContinuation_chal_le
    (pk ctx : List Bool) (noteAct : SimNote (List Bool)) (balOther refOther : ℕ)
    (st : List Bool) (d : ℕ) (nfPrime : List Bool) (tPrime j : ℕ) :
    (encWordSimContinuation
        (.chal ⟨pk, ctx, noteAct, balOther, refOther, st, d, nfPrime, tPrime, j⟩)).length ≤
      2 * pk.length + 2 * ctx.length + 2 * (encSimNote noteAct).length +
        2 * (encNat balOther).length + 2 * (encNat refOther).length + 2 * st.length +
        2 * (encNat d).length + 2 * nfPrime.length + 2 * (encNat tPrime).length + j + 15 := by
  enc_len [encWordSimContinuation, encOfEquiv_apply, wordSimContEquiv, Equiv.coe_fn_mk,
    encWordContChal_apply]

private theorem length_encWordSimContinuation_pre_le
    (b : Bool) (pk ctx : List Bool) (note0 note1 : SimNote (List Bool))
    (cClient : Bool) (d : ℕ) (st nfPrime : List Bool) (tPrime i : ℕ) :
    (encWordSimContinuation
        (.pre ⟨b, pk, ctx, note0, note1, cClient, d, st, nfPrime, tPrime, i⟩)).length ≤
      2 * pk.length + 2 * ctx.length + 2 * (encSimNote note0).length +
        2 * (encSimNote note1).length + 2 * (encNat d).length + 2 * st.length +
        2 * nfPrime.length + 2 * (encNat tPrime).length + i + 20 := by
  enc_len [encWordSimContinuation, encOfEquiv_apply, wordSimContEquiv, Equiv.coe_fn_mk,
    encWordContPre_apply]

/-- Step body of `chalPauseStepWord` for pausing before challenge commitment slot `a.cutoff`. -/
noncomputable def chalPauseStepBody (preRounds : ℕ → ℕ)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (a : WordSimChalArgs) (cs : WordSimChalState) :
    ProbComp (WordSimChalState ⊕ WordPauseResult) := do
  let dummyMsg : CommitMsg (List Bool) (List Bool) := ⟨a.dummyNf, cs.ctx, 0⟩
  let doneFalse : WordSimChalState ⊕ WordPauseResult :=
    .inr ⟨dummyMsg, dummyMsg, .done false⟩
  let choiceWord ← adv.chooseChallenge a.n cs.j cs.st
  let choice := challengeChoiceDecoder.decode choiceWord
  if !(spendAdmissible (bound a.n) cs.noteAct.bal cs.noteAct.ref choice.debit &&
      spendAdmissible (bound a.n) cs.balOther cs.refOther choice.debit) then
    return doneFalse
  else
    let nfPrime ← nfGen a.n
    let idx := 2 + preRounds a.n + cs.j
    let tPrime := cs.noteAct.bal + cs.noteAct.ref - choice.debit
    if idx = a.cutoff then
      return .inr ⟨⟨nfPrime, cs.ctx, tPrime⟩, dummyMsg,
        .chal ⟨cs.pk, cs.ctx, cs.noteAct, cs.balOther, cs.refOther, choice.st, choice.debit,
          nfPrime, tPrime, cs.j⟩⟩
    else
      let rPrime ← Com.openSample a.n
      let next? ← simChalStepAfterOpen preRounds Com tag S bound sys adv
        ⟨a, cs, choice, nfPrime, rPrime⟩
      pure (match next? with
      | none => doneFalse
      | some nextSt => .inl nextSt)

private theorem isPPTOn_chalPauseStepBody (preRounds : ℕ → ℕ)
    (hpreRounds : ComputableInPolyTime preRounds encUnary encUnary)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encBits encNat)) encBits)
    (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (sys : WordProverSystem) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    IsPPTOn (encProd encWordSimChalArgs encWordSimChalState)
      (encSum encWordSimChalState encWordPauseResult)
      (fun p => chalPauseStepBody preRounds Com tag S bound sys nfGen adv p.1 p.2) := by
  have hafter := isPPTOn_simChalStepAfterOpen preRounds hpreRounds Com tag htag S bound hbound
    sys adv hadv
  have := hadv.chooseChallenge
  have := Com.openSample_ppt
  unfold chalPauseStepBody
  option_match_to_elim
  fun_prop

/-- Iteration step of `runChalPauseWord` on `WordSimChalState ⊕ WordPauseResult`. -/
noncomputable def chalPauseStepWord (preRounds : ℕ → ℕ)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (a : WordSimChalArgs) :
    WordSimChalState ⊕ WordPauseResult → ProbComp (WordSimChalState ⊕ WordPauseResult)
  | .inl cs => chalPauseStepBody preRounds Com tag S bound sys nfGen adv a cs
  | .inr res => return .inr res

/-- Standalone word-level pause prefix through the challenge spend loop, matching
`Unlinkability.challengeLoopPause`. -/
noncomputable def runChalPauseWord (preRounds : ℕ → ℕ)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (a : WordSimChalArgs) : ProbComp WordPauseResult := do
  let s ← OracleComp.iterate a.rem
    (chalPauseStepWord preRounds Com tag S bound sys nfGen adv a) (.inl a.init)
  match s with
  | .inr res => return res
  | .inl cs =>
    let g ← adv.guess a.n cs.st
    let dummyMsg : CommitMsg (List Bool) (List Bool) := ⟨a.dummyNf, cs.ctx, 0⟩
    return ⟨dummyMsg, dummyMsg, .done g⟩

private def simPauseResMax (pkLen ctxLen nfCap noteMax balCap refCap stMax roundMax : ℕ) :
    ℕ :=
  12 * ctxLen + 4 * pkLen + 12 * nfCap + 6 * noteMax + 8 * balCap + 2 * refCap +
    2 * stMax + roundMax + 80

private theorem encWordPauseResult_done_false_le {dummyNf ctx pk ctxInit : List Bool}
    {nfCap noteMax balCap refCap stMax roundMax : ℕ}
    (hctx : ctx.length = ctxInit.length) (hdn : dummyNf.length ≤ nfCap) :
    (encWordPauseResult ⟨⟨dummyNf, ctx, 0⟩, ⟨dummyNf, ctx, 0⟩, .done false⟩).length ≤
      simPauseResMax pk.length ctxInit.length nfCap noteMax balCap refCap stMax roundMax := by
  have hdm := length_encCommitMsg_dummy_le hctx hdn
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
  have hinitInl : ComputableInPolyTime (fun a => (Sum.inl (init a) : State ⊕ WordPauseResult))
      encArgs (encSum encState encWordPauseResult) := by fun_prop
  have hstep : IsPPTOn (encProd encArgs (encSum encState encWordPauseResult))
      (encSum encState encWordPauseResult) (fun p => step p.1 p.2) := by
    apply (IsPPTOn.sumElimSnd
      (inlFn := fun p => stepBody p.1 p.2)
      (inrFn := fun p => pure (.inr p.2))
      hstepBody (by fun_prop)).congr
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
  have hsumPoly : ComputableInPolyTime sumSize encArgs encUnary := by
    dsimp only [sumSize]
    fun_prop
  have hsize : PolyBounded (fun a => (encArgs a).length) sumSize := hsumPoly.polyBounded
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
  have hloop := (IsPPTOn.iterateWith_spec hrem hinitInl hstep inv hbase hpreserve hsize hboundInv).1
  apply hloop.bind_with
  exact IsPPTOn.sumElimSnd
    (inlFn := fun p : Args × State => finish p.1 p.2)
    (inrFn := fun p : Args × WordPauseResult => pure p.2)
    hfinish (by fun_prop)

attribute [local fun_prop] SimLoopBounds.nf_poly SimLoopBounds.bal_poly
  SimLoopBounds.ref_poly SimLoopBounds.step_poly

private theorem isPPTOn_runChalPauseWord (preRounds : ℕ → ℕ)
    (hpreRounds : ComputableInPolyTime preRounds encUnary encUnary)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encBits encNat)) encBits)
    (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (sys : WordProverSystem) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    IsPPTOn encWordSimChalArgs encWordPauseResult
      (runChalPauseWord preRounds Com tag S bound sys nfGen adv) := by
  obtain ⟨caps, hcaps⟩ :=
    exists_simChalSpendBounds preRounds Com tag S bound hbound sys nfGen hnfGen adv hadv
  let pauseResSize (a : WordSimChalArgs) : ℕ :=
    simPauseResMax a.init.pk.length a.init.ctx.length (caps.nf a) (caps.noteSize a)
      (caps.bal a) (caps.ref a) (a.init.st.length + a.rem * caps.step a) (a.init.j + a.rem)
  have hfinish : IsPPTOn (encProd encWordSimChalArgs encWordSimChalState) encWordPauseResult
      (fun p => do
        let g ← adv.guess p.1.n p.2.st
        let dummyMsg : CommitMsg (List Bool) (List Bool) := ⟨p.1.dummyNf, p.2.ctx, 0⟩
        return ⟨dummyMsg, dummyMsg, .done g⟩) := by
    have := hadv.guess
    dsimp only
    fun_prop
  have hstateSizePoly :
      ComputableInPolyTime (simChalStateSize caps) encWordSimChalArgs encUnary := by
    unfold simChalStateSize SimLoopBounds.noteSize simNoteMax
    fun_prop
  have hpauseResPoly : ComputableInPolyTime pauseResSize encWordSimChalArgs encUnary := by
    dsimp only [pauseResSize, simPauseResMax, SimLoopBounds.noteSize, simNoteMax]
    fun_prop
  refine (isPPTOn_pauseLoop
    (rem := fun a => a.rem) (init := fun a => a.init)
    (step := chalPauseStepWord preRounds Com tag S bound sys nfGen adv)
    (stepBody := chalPauseStepBody preRounds Com tag S bound sys nfGen adv)
    (finish := fun a cs => do
      let g ← adv.guess a.n cs.st
      let dummyMsg : CommitMsg (List Bool) (List Bool) := ⟨a.dummyNf, cs.ctx, 0⟩
      return ⟨dummyMsg, dummyMsg, .done g⟩)
    (by fun_prop) (by fun_prop)
    (isPPTOn_chalPauseStepBody preRounds hpreRounds Com tag htag S bound hbound sys nfGen hnfGen
      adv hadv)
    (fun _ _ => rfl) (fun _ _ => rfl) hfinish
    (simChalWithin caps) (simChalStateSize caps) pauseResSize hstateSizePoly hpauseResPoly
    (fun a => (hcaps a).2.1) (fun _ _ _ => simChalWithin_length) ?_).congr fun a => ?_
  · intro a idx cs hidx hs next hnext
    have hspend := (hcaps a).2.2 idx cs hidx hs
    obtain ⟨hpk, hctx, hj, hn, hbalO, hrefO, hst⟩ := hs
    have hdn := (hcaps a).1
    have hctxL : cs.ctx.length = a.init.ctx.length := congrArg List.length hctx
    dsimp only [chalPauseStepBody] at hnext
    refine pauseStepBody_invariant hnext rfl (fun _ => rfl)
      (encWordPauseResult_done_false_le hctxL hdn)
      (fun choiceWord hchW hguard nfPrime hnfP _ => ?_)
      (fun choiceWord hchW hguard nfPrime hnfP _ rPrime hrP nextSt hnext =>
        (hspend choiceWord hchW hguard nfPrime hnfP).2.2.2.2 rPrime hrP nextSt hnext)
    set choice := challengeChoiceDecoder.decode choiceWord
    obtain ⟨hnfPLen, htPLen, hdebLen, hchSt, _⟩ := hspend choiceWord hchW hguard nfPrime hnfP
    have hdmLe := length_encCommitMsg_dummy_le hctxL hdn
    have hrealLe := length_encCommitMsg_le_of_lengths hctxL hnfPLen htPLen
    have hpkL := congrArg List.length hpk
    have hsnLen : (encSimNote cs.noteAct).length ≤ caps.noteSize a := length_encSimNote_le hn
    have hcLen := length_encWordSimContinuation_chal_le cs.pk cs.ctx cs.noteAct
      cs.balOther cs.refOther choice.st choice.debit nfPrime
      (cs.noteAct.bal + cs.noteAct.ref - choice.debit) cs.j
    have htot := length_encWordPauseResult_le
      ⟨nfPrime, cs.ctx, cs.noteAct.bal + cs.noteAct.ref - choice.debit⟩
      ⟨a.dummyNf, cs.ctx, 0⟩
      (.chal ⟨cs.pk, cs.ctx, cs.noteAct, cs.balOther, cs.refOther, choice.st, choice.debit,
        nfPrime, cs.noteAct.bal + cs.noteAct.ref - choice.debit, cs.j⟩)
    dsimp only [choice] at hcLen htot hchSt
    dsimp only [choice, pauseResSize, simPauseResMax]
    omega
  · simp only [runChalPauseWord, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun s => ?_)
    cases s <;> rfl

private theorem chalPauseStepWord_eq (preRounds : ℕ → ℕ)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (a b : WordSimChalArgs) (hn : a.n = b.n) (hck : a.ck = b.ck)
    (hdnf : a.dummyNf = b.dummyNf) (hcut : a.cutoff = b.cutoff) :
    chalPauseStepWord preRounds Com tag S bound sys nfGen adv a =
      chalPauseStepWord preRounds Com tag S bound sys nfGen adv b := by
  funext s
  cases s with
  | inr res => rfl
  | inl cs =>
    simp only [chalPauseStepWord, chalPauseStepBody, simChalStepAfterOpen, hn, hck, hdnf, hcut]

private theorem run_chalPauseIterate_eq (preRounds challengeSpends : ℕ → ℕ)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (n : ℕ) (ck dummyNf pk ctx : List Bool) (cutoff rem : ℕ)
    (hrem : rem ≤ challengeSpends n) (noteAct : SimNote (List Bool))
    (balOther refOther : ℕ) (st : List Bool) :
    (ProbComp.eval do
      let s ← OracleComp.iterate rem
        (chalPauseStepWord preRounds Com tag S bound sys nfGen adv
          ⟨n, ck, dummyNf, cutoff, rem,
            ⟨pk, ctx, noteAct, balOther, refOther, st, challengeSpends n - rem⟩⟩)
        (.inl ⟨pk, ctx, noteAct, balOther, refOther, st, challengeSpends n - rem⟩)
      match s with
      | .inr res => return res
      | .inl cs =>
        let g ← adv.guess n cs.st
        let dummyMsg : CommitMsg (List Bool) (List Bool) := ⟨dummyNf, cs.ctx, 0⟩
        return ⟨dummyMsg, dummyMsg, .done g⟩).map
        (WordPauseResult.toTyped (preRounds n) (challengeSpends n)) =
      ProbComp.eval (challengeLoopPause
        ⟨Com.openingCommitment n, nfGen n, tag n, S.toScheme n, bound n, sys.prover n, ck,
          dummyNf⟩
        (adv.toTyped (preRounds n) (challengeSpends n) n)
        pk ctx cutoff rem hrem noteAct balOther refOther st) := by
  induction rem generalizing noteAct balOther refOther st with
  | zero =>
    simp only [OracleComp.iterate_zero, challengeLoopPause, WordUnlinkAdversary.toTyped,
      WordPauseResult.toTyped, WordSimContinuation.toTyped, pmf_norm]
  | succ rem' ih =>
    have hj : challengeSpends n - (rem' + 1) < challengeSpends n := by omega
    have hfix (res : WordPauseResult) : OracleComp.iterate rem'
        (chalPauseStepWord preRounds Com tag S bound sys nfGen adv
          ⟨n, ck, dummyNf, cutoff, rem' + 1,
            ⟨pk, ctx, noteAct, balOther, refOther, st, challengeSpends n - (rem' + 1)⟩⟩)
        (.inr res) = pure (.inr res) :=
      OracleComp.iterate_eq_pure _ _ _ rfl
    simp only [ProbComp.eval_bind]
    rw [OracleComp.iterate_succ_bind]
    simp only [chalPauseStepWord, chalPauseStepBody, challengeLoopPause,
      WordUnlinkAdversary.toTyped, pmf_norm]
    peel_binds choiceWord
    set choice := challengeChoiceDecoder.decode choiceWord
    cases hguard :
        spendAdmissible (bound n) noteAct.bal noteAct.ref choice.debit &&
          spendAdmissible (bound n) balOther refOther choice.debit with
    | false =>
      simp only [Bool.not_false, ↓reduceIte, hfix, WordPauseResult.toTyped,
        WordSimContinuation.toTyped, pmf_norm]
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pmf_norm]
      peel_binds nfPrime
      by_cases hcut : 2 + preRounds n + (challengeSpends n - (rem' + 1)) = cutoff
      · simp only [hcut, ↓reduceIte, hfix, WordPauseResult.toTyped, WordSimContinuation.toTyped,
          hj, ↓reduceDIte, pmf_norm]
      · simp only [hcut, ↓reduceIte, simChalStepAfterOpen,
          WordOpeningCommitment.openingCommitment, WordProverSystem.prover, pmf_norm]
        peel_binds rPrime pi rawResp
        set resp := spendRespDecoder.decode rawResp
        set cPrime := Com.eval n ck (encCommitMsg
          (if 2 + preRounds n + (challengeSpends n - (rem' + 1)) < cutoff then ⟨dummyNf, ctx, 0⟩
          else ⟨nfPrime, ctx, noteAct.bal + noteAct.ref - choice.debit⟩)) rPrime
        cases hok : resp.refund < bound n && S.verify pk (tag n cPrime resp.refund) resp.sig with
        | false =>
          dsimp only [resp, cPrime] at hok ⊢
          simp only [hok, WordSignatureScheme.toScheme_verify, Bool.not_false, ↓reduceIte, hfix,
            WordPauseResult.toTyped, WordSimContinuation.toTyped, pmf_norm]
        | true =>
          dsimp only [resp, cPrime] at hok ⊢
          simp only [hok, WordSignatureScheme.toScheme_verify, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, pmf_norm]
          have hstepEq := chalPauseStepWord_eq preRounds Com tag S bound sys nfGen adv
            ⟨n, ck, dummyNf, cutoff, rem' + 1,
              ⟨pk, ctx, noteAct, balOther, refOther, st, challengeSpends n - (rem' + 1)⟩⟩
            ⟨n, ck, dummyNf, cutoff, rem',
              ⟨pk, ctx, ⟨nfPrime, noteAct.bal + noteAct.ref - choice.debit, resp.refund⟩,
                balOther + refOther - choice.debit, resp.refund, resp.st,
                challengeSpends n - rem'⟩⟩ rfl rfl rfl rfl
          have hsub : challengeSpends n - (rem' + 1) + 1 = challengeSpends n - rem' := by omega
          simpa only [hstepEq, hsub, resp, pmf_norm, WordUnlinkAdversary.toTyped,
              WordOpeningCommitment.openingCommitment, WordProverSystem.prover]
            using ih (by omega)
              ⟨nfPrime, noteAct.bal + noteAct.ref - choice.debit, resp.refund⟩
              (balOther + refOther - choice.debit) resp.refund resp.st

/-- Step body of `prePauseStepWord` for pausing before pre-challenge slot `a.cutoff`. -/
noncomputable def prePauseStepBody
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (a : WordSimPreArgs) (ps : WordSimPreState) :
    ProbComp (WordSimPreState ⊕ WordPauseResult) := do
  let dummyMsg : CommitMsg (List Bool) (List Bool) := ⟨a.dummyNf, ps.ctx, 0⟩
  let doneFalse : WordSimPreState ⊕ WordPauseResult :=
    .inr ⟨dummyMsg, dummyMsg, .done false⟩
  let choiceWord ← adv.choosePre a.n ps.i ps.st
  let choice := preSpendChoiceDecoder.decode choiceWord
  let noteSel := if choice.client then ps.note1 else ps.note0
  if !spendAdmissible (bound a.n) noteSel.bal noteSel.ref choice.debit then
    return doneFalse
  else
    let nfPrime ← nfGen a.n
    let idx := 2 + ps.i
    let tPrime := noteSel.bal + noteSel.ref - choice.debit
    if idx = a.cutoff then
      return .inr ⟨⟨nfPrime, ps.ctx, tPrime⟩, dummyMsg,
        .pre ⟨a.b, ps.pk, ps.ctx, ps.note0, ps.note1, choice.client, choice.debit, choice.st,
          nfPrime, tPrime, ps.i⟩⟩
    else
      let rPrime ← Com.openSample a.n
      let next? ← simPreStepAfterOpen Com tag S bound sys adv ⟨a, ps, choice, nfPrime, rPrime⟩
      pure (match next? with
      | none => doneFalse
      | some nextSt => .inl nextSt)

private theorem isPPTOn_prePauseStepBody
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encBits encNat)) encBits)
    (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (sys : WordProverSystem) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    IsPPTOn (encProd encWordSimPreArgs encWordSimPreState)
      (encSum encWordSimPreState encWordPauseResult)
      (fun p => prePauseStepBody Com tag S bound sys nfGen adv p.1 p.2) := by
  have hafter := isPPTOn_simPreStepAfterOpen Com tag htag S bound hbound sys adv hadv
  have := hadv.choosePre
  have := Com.openSample_ppt
  unfold prePauseStepBody
  option_match_to_elim
  fun_prop

/-- Iteration step of `runPrePauseWord` on `WordSimPreState ⊕ WordPauseResult`. -/
noncomputable def prePauseStepWord
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (a : WordSimPreArgs) :
    WordSimPreState ⊕ WordPauseResult → ProbComp (WordSimPreState ⊕ WordPauseResult)
  | .inl ps => prePauseStepBody Com tag S bound sys nfGen adv a ps
  | .inr res => return .inr res

/-- Standalone word-level pause prefix from the pre-challenge spend loop into `runChalPauseWord`,
matching `Unlinkability.preLoopPause`. -/
noncomputable def runPrePauseWord
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (preRounds challengeSpends : ℕ → ℕ)
    (adv : WordUnlinkAdversary) (a : WordSimPreArgs) : ProbComp WordPauseResult := do
  let s ← OracleComp.iterate a.rem
    (prePauseStepWord Com tag S bound sys nfGen adv a) (.inl a.init)
  match s with
  | .inr res => return res
  | .inl ps =>
    runChalPauseWord preRounds Com tag S bound sys nfGen adv
      (a.challengeArgs (challengeSpends a.n) ps)

private theorem isPPTOn_runPrePauseWord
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
    IsPPTOn encWordSimPreArgs encWordPauseResult
      (runPrePauseWord Com tag S bound sys nfGen preRounds challengeSpends adv) := by
  obtain ⟨caps, hcaps⟩ :=
    exists_simPreSpendBounds Com tag S bound hbound sys nfGen hnfGen adv hadv
  let pauseResSize (a : WordSimPreArgs) : ℕ :=
    simPauseResMax a.init.pk.length a.init.ctx.length (caps.nf a) (caps.noteSize a)
      (caps.bal a) (caps.ref a) (a.init.st.length + a.rem * caps.step a) (a.init.i + a.rem)
  have hchal := isPPTOn_runChalPauseWord preRounds hpreRounds Com tag htag S bound hbound
    sys nfGen hnfGen adv hadv
  have hchalArgs : ComputableInPolyTime
      (fun p : WordSimPreArgs × WordSimPreState => p.1.challengeArgs (challengeSpends p.1.n) p.2)
      (encProd encWordSimPreArgs encWordSimPreState) encWordSimChalArgs := by
    dsimp only [WordSimPreArgs.challengeArgs]
    fun_prop
  have hstateSizePoly :
      ComputableInPolyTime (simPreStateSize caps) encWordSimPreArgs encUnary := by
    unfold simPreStateSize SimLoopBounds.noteSize simNoteMax
    fun_prop
  have hpauseResPoly : ComputableInPolyTime pauseResSize encWordSimPreArgs encUnary := by
    dsimp only [pauseResSize, simPauseResMax, SimLoopBounds.noteSize, simNoteMax]
    fun_prop
  refine (isPPTOn_pauseLoop
    (rem := fun a => a.rem) (init := fun a => a.init)
    (step := prePauseStepWord Com tag S bound sys nfGen adv)
    (stepBody := prePauseStepBody Com tag S bound sys nfGen adv)
    (finish := fun a ps => runChalPauseWord preRounds Com tag S bound sys nfGen adv
      (a.challengeArgs (challengeSpends a.n) ps))
    (by fun_prop) (by fun_prop)
    (isPPTOn_prePauseStepBody Com tag htag S bound hbound sys nfGen hnfGen adv hadv)
    (fun _ _ => rfl) (fun _ _ => rfl) (hchal.preprocess hchalArgs)
    (simPreWithin caps) (simPreStateSize caps) pauseResSize hstateSizePoly hpauseResPoly
    (fun a => (hcaps a).2.1) (fun _ _ _ => simPreWithin_length) ?_).congr fun a => ?_
  · intro a idx ps hidx hs next hnext
    have hspend := (hcaps a).2.2 idx ps hidx hs
    obtain ⟨hpk, hctx, hi, hn0, hn1, hst⟩ := hs
    have hdn := (hcaps a).1
    have hctxL : ps.ctx.length = a.init.ctx.length := congrArg List.length hctx
    dsimp only [prePauseStepBody] at hnext
    refine pauseStepBody_invariant hnext rfl (fun _ => rfl)
      (encWordPauseResult_done_false_le hctxL hdn)
      (fun choiceWord hchW hguard nfPrime hnfP _ => ?_)
      (fun choiceWord hchW hguard nfPrime hnfP _ rPrime hrP nextSt hnext =>
        (hspend choiceWord hchW hguard nfPrime hnfP).2.2.2.2 rPrime hrP nextSt hnext)
    set choice := preSpendChoiceDecoder.decode choiceWord
    set noteSel := if choice.client then ps.note1 else ps.note0
    obtain ⟨hnfPLen, htPLen, hdebLen, hchSt, _⟩ := hspend choiceWord hchW hguard nfPrime hnfP
    have hdmLe := length_encCommitMsg_dummy_le hctxL hdn
    have hrealLe := length_encCommitMsg_le_of_lengths hctxL hnfPLen htPLen
    have hpkL : ps.pk.length = a.init.pk.length := congrArg List.length hpk
    have hsn0 : (encSimNote ps.note0).length ≤ caps.noteSize a := length_encSimNote_le hn0
    have hsn1 : (encSimNote ps.note1).length ≤ caps.noteSize a := length_encSimNote_le hn1
    have hpLen := length_encWordSimContinuation_pre_le a.b ps.pk ps.ctx ps.note0 ps.note1
      choice.client choice.debit choice.st nfPrime
      (noteSel.bal + noteSel.ref - choice.debit) ps.i
    have htot := length_encWordPauseResult_le
      ⟨nfPrime, ps.ctx, noteSel.bal + noteSel.ref - choice.debit⟩
      ⟨a.dummyNf, ps.ctx, 0⟩
      (.pre ⟨a.b, ps.pk, ps.ctx, ps.note0, ps.note1, choice.client, choice.debit, choice.st,
        nfPrime, noteSel.bal + noteSel.ref - choice.debit, ps.i⟩)
    dsimp only [choice, noteSel] at hpLen htot hchSt
    dsimp only [choice, noteSel, pauseResSize, simPauseResMax]
    omega
  · simp only [runPrePauseWord, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun s => ?_)
    cases s <;> rfl

private theorem prePauseStepWord_eq
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (a b : WordSimPreArgs) (hn : a.n = b.n) (hck : a.ck = b.ck)
    (hdnf : a.dummyNf = b.dummyNf) (hb : a.b = b.b) (hcut : a.cutoff = b.cutoff) :
    prePauseStepWord Com tag S bound sys nfGen adv a =
      prePauseStepWord Com tag S bound sys nfGen adv b := by
  funext s
  cases s with
  | inr res => rfl
  | inl ps =>
    simp only [prePauseStepWord, prePauseStepBody, simPreStepAfterOpen, hn, hck, hdnf, hb, hcut]

private theorem run_prePauseIterate_eq (preRounds challengeSpends : ℕ → ℕ)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (n : ℕ) (ck dummyNf pk ctx : List Bool) (b : Bool) (cutoff rem : ℕ)
    (hrem : rem ≤ preRounds n) (note0 note1 : SimNote (List Bool)) (st : List Bool) :
    (ProbComp.eval do
      let s ← OracleComp.iterate rem
        (prePauseStepWord Com tag S bound sys nfGen adv
          ⟨n, ck, dummyNf, b, cutoff, rem, ⟨pk, ctx, note0, note1, st, preRounds n - rem⟩⟩)
        (.inl ⟨pk, ctx, note0, note1, st, preRounds n - rem⟩)
      match s with
      | .inr res => return res
      | .inl ps =>
        runChalPauseWord preRounds Com tag S bound sys nfGen adv
          ((WordSimPreArgs.mk n ck dummyNf b cutoff rem
            ⟨pk, ctx, note0, note1, st, preRounds n - rem⟩).challengeArgs
            (challengeSpends n) ps)).map
        (WordPauseResult.toTyped (preRounds n) (challengeSpends n)) =
      ProbComp.eval (preLoopPause
        ⟨Com.openingCommitment n, nfGen n, tag n, S.toScheme n, bound n, sys.prover n, ck,
          dummyNf⟩
        (adv.toTyped (preRounds n) (challengeSpends n) n)
        pk ctx b cutoff rem hrem note0 note1 st) := by
  induction rem generalizing note0 note1 st with
  | zero =>
    simp only [OracleComp.iterate_zero, preLoopPause, pmf_norm]
    cases b <;>
      simpa only [WordSimPreArgs.challengeArgs, Bool.false_eq_true, ↓reduceIte, Nat.sub_self,
          runChalPauseWord] using
        run_chalPauseIterate_eq preRounds challengeSpends Com tag S bound sys nfGen adv n ck
          dummyNf pk ctx cutoff (challengeSpends n) (le_refl _) _ _ _ st
  | succ rem' ih =>
    have hi : preRounds n - (rem' + 1) < preRounds n := by omega
    have hfix (res : WordPauseResult) : OracleComp.iterate rem'
        (prePauseStepWord Com tag S bound sys nfGen adv
          ⟨n, ck, dummyNf, b, cutoff, rem' + 1,
            ⟨pk, ctx, note0, note1, st, preRounds n - (rem' + 1)⟩⟩)
        (.inr res) = pure (.inr res) :=
      OracleComp.iterate_eq_pure _ _ _ rfl
    simp only [ProbComp.eval_bind]
    rw [OracleComp.iterate_succ_bind]
    simp only [prePauseStepWord, prePauseStepBody, preLoopPause, WordUnlinkAdversary.toTyped,
      pmf_norm]
    peel_binds choiceWord
    set choice := preSpendChoiceDecoder.decode choiceWord
    set noteSel := if choice.client then note1 else note0
    cases hguard : spendAdmissible (bound n) noteSel.bal noteSel.ref choice.debit with
    | false =>
      simp only [Bool.not_false, ↓reduceIte, hfix, WordPauseResult.toTyped,
        WordSimContinuation.toTyped, pmf_norm]
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pmf_norm]
      peel_binds nfPrime
      by_cases hcut : 2 + (preRounds n - (rem' + 1)) = cutoff
      · simp only [hcut, ↓reduceIte, hfix, WordPauseResult.toTyped, WordSimContinuation.toTyped,
          hi, ↓reduceDIte, noteSel, pmf_norm]
      · simp only [hcut, ↓reduceIte, simPreStepAfterOpen,
          WordOpeningCommitment.openingCommitment, WordProverSystem.prover, pmf_norm]
        peel_binds rPrime pi rawResp
        set resp := spendRespDecoder.decode rawResp
        set cPrime := Com.eval n ck (encCommitMsg
          (if 2 + (preRounds n - (rem' + 1)) < cutoff then ⟨dummyNf, ctx, 0⟩
          else ⟨nfPrime, ctx, noteSel.bal + noteSel.ref - choice.debit⟩)) rPrime
        cases hok : resp.refund < bound n && S.verify pk (tag n cPrime resp.refund) resp.sig with
        | false =>
          dsimp only [resp, noteSel, cPrime] at hok ⊢
          simp only [hok, WordSignatureScheme.toScheme_verify, Bool.not_false, ↓reduceIte, hfix,
            WordPauseResult.toTyped, WordSimContinuation.toTyped, pmf_norm]
        | true =>
          dsimp only [resp, noteSel, cPrime] at hok ⊢
          simp only [hok, WordSignatureScheme.toScheme_verify, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, pmf_norm]
          have hstepEq := prePauseStepWord_eq Com tag S bound sys nfGen adv
            ⟨n, ck, dummyNf, b, cutoff, rem' + 1,
              ⟨pk, ctx, note0, note1, st, preRounds n - (rem' + 1)⟩⟩
            ⟨n, ck, dummyNf, b, cutoff, rem',
              ⟨pk, ctx,
                if choice.client then note0
                else ⟨nfPrime, noteSel.bal + noteSel.ref - choice.debit, resp.refund⟩,
                if choice.client
                then ⟨nfPrime, noteSel.bal + noteSel.ref - choice.debit, resp.refund⟩
                else note1,
                resp.st, preRounds n - rem'⟩⟩ rfl rfl rfl rfl rfl
          have hsub : preRounds n - (rem' + 1) + 1 = preRounds n - rem' := by omega
          simpa only [WordSimPreArgs.challengeArgs, hstepEq, hsub, resp, pmf_norm,
              WordUnlinkAdversary.toTyped, WordOpeningCommitment.openingCommitment,
              WordProverSystem.prover]
            using ih (by omega)
              (if choice.client then note0
                else ⟨nfPrime, noteSel.bal + noteSel.ref - choice.debit, resp.refund⟩)
              (if choice.client
                then ⟨nfPrime, noteSel.bal + noteSel.ref - choice.debit, resp.refund⟩
                else note1)
              resp.st

/-- Input parameters to `runPauseWord`. -/
structure WordRunPauseArgs where
  /-- Security parameter `n` (unary). -/
  n : ℕ
  /-- Commitment key `ck`. -/
  ck : List Bool
  /-- Sampled dummy nullifier `dummyNf`. -/
  dummyNf : List Bool
  /-- Challenge bit `b`. -/
  b : Bool
  /-- Commitment pause slot `pauseSlot` (unary). -/
  pauseSlot : ℕ

/-- Word encoding of `WordRunPauseArgs`. -/
enc_structure encWordRunPauseArgs : WordRunPauseArgs where
  n : encUnary, ck : encBits, dummyNf : encBits, b : encBool, pauseSlot : encUnary

attribute [fun_prop] encWordRunPauseArgs_n_polyTime encWordRunPauseArgs_ck_polyTime
  encWordRunPauseArgs_dummyNf_polyTime encWordRunPauseArgs_b_polyTime
  encWordRunPauseArgs_pauseSlot_polyTime encWordRunPauseArgs_mk_polyTime

/-- Context after sampling `nf0` and simulating `pi0` in `runPauseWord`. -/
structure WordPauseAfterPi0Ctx where
  /-- Top-level pause arguments `(n, ck, dummyNf, b, pauseSlot)`. -/
  args : WordRunPauseArgs
  /-- Decoded adversarial `InitOutput`. -/
  initOut : InitOutput (List Bool) (List Bool) (List Bool)
  /-- Sampled client 0 nullifier `nf0`. -/
  nf0 : List Bool
  /-- Dummy commitment `c0` for client 0. -/
  c0 : List Bool
  /-- Simulated issuance proof `pi0` for client 0. -/
  pi0 : List Bool

/-- Word encoding of `WordPauseAfterPi0Ctx`. -/
enc_structure encWordPauseAfterPi0Ctx : WordPauseAfterPi0Ctx where
  args : encWordRunPauseArgs, initOut : encInitOutput, nf0 : encBits, c0 : encBits, pi0 : encBits

attribute [fun_prop] encWordPauseAfterPi0Ctx_args_polyTime encWordPauseAfterPi0Ctx_initOut_polyTime
  encWordPauseAfterPi0Ctx_nf0_polyTime encWordPauseAfterPi0Ctx_c0_polyTime
  encWordPauseAfterPi0Ctx_pi0_polyTime encWordPauseAfterPi0Ctx_mk_polyTime

/-- Tail of `runPauseWord` after `nf1` when `1 ≠ u.args.pauseSlot`. -/
noncomputable def runPauseAfterNf1Word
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
    let preInit : WordSimPreState := {
      pk := initOut.pk, ctx := initOut.ctx,
      note0 := ⟨p.1.nf0, initOut.t0, 0⟩, note1 := ⟨nf1, initOut.t1, 0⟩,
      st := issResp.st, i := 0
    }
    runPrePauseWord Com tag S bound sys nfGen preRounds challengeSpends adv
      { n := u.n, ck := u.ck, dummyNf := u.dummyNf, b := u.b, cutoff := u.pauseSlot,
        rem := preRounds u.n, init := preInit }

private theorem isPPTOn_runPauseAfterNf1Word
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
    IsPPTOn (encProd encWordPauseAfterPi0Ctx encBits) encWordPauseResult
      (runPauseAfterNf1Word Com tag S bound sys nfGen preRounds challengeSpends adv) := by
  have hpre := isPPTOn_runPrePauseWord Com tag htag S bound hbound sys nfGen hnfGen
    preRounds challengeSpends hpreRounds hchallengeSpends adv hadv
  have := Com.openSample_ppt
  have := sys.simulate_ppt
  have := hadv.issue
  unfold runPauseAfterNf1Word
  dsimp only
  fun_prop

/-- Top-level pause prefix matching `Unlinkability.runPause`. -/
noncomputable def runPauseWord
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
      (encProd encUnary (encProd encBits encNat)) encBits)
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
  have hafterNf1 := isPPTOn_runPauseAfterNf1Word Com tag htag S bound hbound sys nfGen hnfGen
    preRounds challengeSpends hpreRounds hchallengeSpends adv hadv
  have := hadv.init
  have := Com.openSample_ppt
  have := sys.simulate_ppt
  unfold runPauseWord
  dsimp only
  fun_prop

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
            ↓reduceIte, runPrePauseWord]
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
      return ((encCommitMsg res.msgReal, encCommitMsg res.msgDummy),
        encWordUnlinkHidingState ⟨ck, dummyNf, b, hop, res.cont⟩)
    else
      let dummyMsg := encCommitMsg ⟨[], [], 0⟩
      return ((dummyMsg, dummyMsg), encWordUnlinkHidingState ⟨ck, [], true, 0, .done false⟩)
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
  · have hhop : IsPPTOn (encProd encUnary encBits) encUnary
        (fun p => ProbComp.sampleDyadicIndex (2 + preRounds p.1 + challengeSpends p.1)) :=
      Cslib.Probability.isPPTOn_sampleDyadicIndex (by fun_prop)
    have hpause := isPPTOn_runPauseWord Com tag htag S bound hbound sys nfGen hnfGen
      preRounds challengeSpends hpreRounds hchallengeSpends adv hadv
    have := isPPTOn_uniform_bool encUnary
    refine IsPPTOn.bind_with hhop ?_
    dsimp only
    fun_prop
  · have hres := isPPTOn_resumeAfterComWord Com tag htag S bound hbound sys nfGen hnfGen
      preRounds challengeSpends hpreRounds hchallengeSpends adv hadv
    unfold unlinkHidingReductionWord
    dsimp only
    fun_prop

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
    · simp only [hlt, ↓reduceIte, wordUnlinkHidingStateDecoder.decode_enc, resumeAfterComWord,
        Bool.false_eq_true, decide_false, PMF.bind_const, pmf_norm]
  have hUniform (M : ℕ) [NeZero M] (f : Bool → ℕ → Game) :
      (M : ℝ) * ((Game.succProbability ((PMF.uniformOfFintype (Fin M)).bind
            fun i => f false i.val) : ℝ) -
          Game.succProbability ((PMF.uniformOfFintype (Fin M)).bind fun i => f true i.val)) =
        ∑ i ∈ Finset.range M,
          ((Game.succProbability (f false i) : ℝ) - Game.succProbability (f true i)) := by
    have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
    rw [Game.succProbability_uniform, Game.succProbability_uniform]
    simp only [NNReal.coe_div, NNReal.coe_sum, NNReal.coe_natCast, Fintype.card_fin, ← sub_div,
      ← Finset.sum_sub_distrib, mul_div_cancel₀ _ hMne]
    exact Fin.sum_univ_eq_sum_range (fun i =>
      (Game.succProbability (f false i) : ℝ) - Game.succProbability (f true i)) _
  have hdiff (i : ℕ) :
      (Game.succProbability (if i < N then slotGame false i else PMF.pure false) : ℝ) -
        Game.succProbability (if i < N then slotGame true i else PMF.pure false) =
      if i < N then
        (Game.succProbability (slotGame false i) : ℝ) - Game.succProbability (slotGame true i)
      else 0 := by
    split_ifs <;> simp [Game.succProbability]
  simp only [Experiment.advantage, Game.coe_advantage]
  rw [← Nat.abs_cast N, ← Nat.abs_cast D, ← abs_mul, ← abs_mul]
  congr 1
  rw [hTyped false, hTyped true, hWord false, hWord true,
    hUniform N slotGame, hUniform D (fun b i => if i < N then slotGame b i else PMF.pure false)]
  simp only [hdiff]
  rw [← Finset.sum_range_add_sum_Ico _ hle]
  simp +contextual [Finset.sum_ite_of_true, Finset.sum_ite_of_false]

end HidingReduction

/-! ### 5. Word-level unlinkability game and concrete/asymptotic security -/

section WordUnlinkabilityGame

/-- Word-level adaptive malicious-issuer unlinkability experiment at security parameter `n`. -/
noncomputable def unlinkabilityWordGame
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
  have hprePoly : PolynomiallyBounded preRounds := by
    obtain ⟨c, d, h⟩ := hpreRounds.polyBounded_length.exists_le
    exact polynomiallyBounded_iff_le.mpr ⟨c, d, by
      simpa only [encUnary_apply, List.length_replicate] using h⟩
  have hchalPoly : PolynomiallyBounded challengeSpends := by
    obtain ⟨c, d, h⟩ := hchallengeSpends.polyBounded_length.exists_le
    exact polynomiallyBounded_iff_le.mpr ⟨c, d, by
      simpa only [encUnary_apply, List.length_replicate] using h⟩
  have hdyadPoly :
      PolynomiallyBounded (fun n => 2 * dyadicSize (2 + preRounds n + challengeSpends n)) := by
    fun_prop
  have htwoPoly : PolynomiallyBounded (fun _ : ℕ => 2) := by fun_prop
  have hdom := (hZK.polynomiallyBounded_mul htwoPoly).add_fun
    (hHide.polynomiallyBounded_mul hdyadPoly)
  refine negligible_of_le hdom fun n => ?_
  rw [← NNReal.coe_le_coe]
  have hle := unlinkabilityWordGame_advantage_le Com nfGen tag S bound sys proofBound hproofP
    hproofS hproofMono preRounds challengeSpends adv n
  refine hle.trans_eq (by
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_mul]
    ring)

end WordUnlinkabilityGame

end Cslib.Crypto.AnonymousToken.Unlinkability
