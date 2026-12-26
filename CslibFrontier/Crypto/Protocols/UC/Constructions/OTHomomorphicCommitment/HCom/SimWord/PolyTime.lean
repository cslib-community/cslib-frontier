/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimWord.PolyTimeSub
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Tactic.RealizePPT

/-!
# Uniform Strict Oracle-PPT Handler Certificate for `hComSim0Word`

Certifies the outer-network handlers of `hComSim0Word cap` (`HCom.SimWord.Core`, #1212) atop
`HCom.SimWord.PolyTimeSub`, yielding the lowered activation certificate
`HComWordInternal.isOraclePPTOn_hComSim0Word_wordHandle` over `hComIdealNetPort` and
`hComRealNetPort`, together with an inline instantiation example. State-growth bounds and
composed `compSim` PPT certificates live in a companion module (#1212).

## Main results

* `Cslib.Crypto.Protocols.UC.HComWordInternal.isOraclePPTOn_hComSim0Word_wordHandle`: one lowered
  activation of `hComSim0Word cap` is uniform strict oracle PPT for every `cap` computable in
  polynomial time from unary `κ` to unary `cap κ`.

## Scope and guarantees

All certificates operate inside this library's two-party, static-corruption, pull-based
word-port UC model (`CslibFrontier/Crypto/Protocols/UC/WordInterface.lean` and
`CslibFrontier/Crypto/Protocols/UC/PPT.lean`, #1212); no equivalence with interactive Turing
machine UC [Canetti2020] is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability Cslib.BitString HCom

namespace HComWordInternal

private abbrev idealIf := WordInterface.net hComIdealNetPort

private abbrev low {α : Type} (b : ℕ) (p : ProbOracleComp HComIdealNetSpec α) :
    FunctionOracleComp Unit α :=
  ProbOracleComp.lowerWith idealIf b p

private structure SimCtx where
  param : PPTParam 2
  capVal : ℕ
  state : HComSimWordState

noncomputable section

private enc_structure encSimCtx : SimCtx where
  param : (encPPTParam 2),
  capVal : encUnary,
  state : encHComSimWordState

end

attribute [local fun_prop] encSimCtx_param_polyTime encSimCtx_capVal_polyTime
  encSimCtx_state_polyTime encSimCtx_mk_polyTime
attribute [local fun_prop] WordPort.lowerWith_pure

/-! ### Wire-format reply tests and `SimOTTables` pure operations -/

private def isCommittedReply : RoutedNetR HComOutput (Option HComOutput) → Bool
  | .inr (some (.committed _)) => true
  | _ => false

private def openedVal? : RoutedNetR HComOutput (Option HComOutput) → Option Bool
  | .inr (some (.openedLin _ v)) => some v
  | _ => none

@[local fun_prop]
private theorem computable_isCommittedReply :
    ComputableInPolyTime isCommittedReply hComIdealNetPort.reply encBool := by
  have hho : ComputableInPolyTime (fun p : Option HComOutput × HComOutput =>
      match p.2 with | .committed _ => true | _ => false)
      (encProd hcomBackPort.reply encHComOutput) encBool :=
    (encHComOutput_elim_polyTime
      (g0 := fun _ => true) (g1 := fun _ => false) (g2 := fun _ => false)
      (ComputableInPolyTime.const true) (ComputableInPolyTime.const false)
      (ComputableInPolyTime.const false)).of_enc_eq fun ⟨_, o⟩ => by cases o <;> rfl
  have hback : ComputableInPolyTime
      (fun r : Option HComOutput => Option.elim r false fun o =>
        match o with | .committed _ => true | _ => false)
      hcomBackPort.reply encBool :=
    ComputableInPolyTime.optionElimWithInput .id' (ComputableInPolyTime.const false) hho
  refine (ComputableInPolyTime.sumElimSnd
    (left := fun _ _ => false)
    (right := fun _ r => Option.elim r false fun o =>
      match o with | .committed _ => true | _ => false)
    (ComputableInPolyTime.const false)
    (hback.comp (ComputableInPolyTime.snd encUnit _))).comp
    ((ComputableInPolyTime.const ()).prod .id') |>.of_enc_eq fun r => ?_
  rcases r with _ | (_ | (_ | _ | _)) <;> rfl

@[local fun_prop]
private theorem computable_openedVal? :
    ComputableInPolyTime openedVal? hComIdealNetPort.reply (encSilentOption encBool) := by
  have h1 : ComputableInPolyTime (fun p : Option HComOutput × (List ℕ × Bool) => some p.2.2)
      (encProd hcomBackPort.reply (encProd (encList encNat) encBool))
      (encSilentOption encBool) := by
    realize_ppt
  have hho : ComputableInPolyTime (fun p : Option HComOutput × HComOutput =>
      match p.2 with | .openedLin _ v => some v | _ => none)
      (encProd hcomBackPort.reply encHComOutput) (encSilentOption encBool) :=
    (encHComOutput_elim_polyTime
      (g0 := fun _ => none) (g1 := fun p => some p.2.2) (g2 := fun _ => none)
      (ComputableInPolyTime.const none) h1 (ComputableInPolyTime.const none)).of_enc_eq
      fun ⟨_, o⟩ => by cases o <;> rfl
  have hback : ComputableInPolyTime
      (fun r : Option HComOutput => Option.elim r none fun o =>
        match o with | .openedLin _ v => some v | _ => none)
      hcomBackPort.reply (encSilentOption encBool) :=
    ComputableInPolyTime.optionElimWithInput .id' (ComputableInPolyTime.const none) hho
  refine (ComputableInPolyTime.sumElimSnd
    (left := fun _ _ => none)
    (right := fun _ r => Option.elim r none fun o =>
      match o with | .openedLin _ v => some v | _ => none)
    (ComputableInPolyTime.const none)
    (hback.comp (ComputableInPolyTime.snd encUnit _))).comp
    ((ComputableInPolyTime.const ()).prod .id') |>.of_enc_eq fun r => ?_
  rcases r with _ | (_ | (_ | _ | _)) <;> rfl

/-! ### Lowered outer-network handlers and final handler certificate -/

private theorem oppt_pureNet {α : Type} {ea : α ↪ List Bool} {lim : α → ℕ}
    {r : α → HComNetR} {st : α → HComSimWordState}
    (hr : ComputableInPolyTime r ea hComNetPort.reply)
    (hst : ComputableInPolyTime st ea encHComSimWordState) :
    IsOraclePPTOn (Operation := Unit) ea (encProd hComNetPort.reply encHComSimWordState)
      fun x => low (lim x) (pure (r x, st x)) :=
  WordPort.lowerWith_pure hComIdealNetPort (hr.prod hst)

private theorem oppt_pureConstReply {α : Type} {ea : α ↪ List Bool} (r : HComNetR) :
    IsOraclePPTOn (Operation := Unit) (encProd encSimCtx ea)
      (encProd hComNetPort.reply encHComSimWordState)
      fun p => low p.1.param.replyBound (pure (r, p.1.state)) :=
  oppt_pureNet (ComputableInPolyTime.const r) (by realize_ppt)

private theorem oppt_netStartCommitterSetup :
    IsOraclePPTOn (Operation := Unit) encSimCtx (encProd hComNetPort.reply encHComSimWordState)
      fun x => low x.param.replyBound
        (pure (x.state.netStartCommitterSetup x.capVal x.param.secParam x.param.corrupted)) := by
  realize_ppt [HComSimWordState.netStartCommitterSetup, hComNetPort]

private theorem oppt_netStartVerifierSetup :
    IsOraclePPTOn (Operation := Unit) encSimCtx (encProd hComNetPort.reply encHComSimWordState)
      fun x => low x.param.replyBound
        (pure (x.state.netStartVerifierSetup x.param.secParam x.param.corrupted)) := by
  realize_ppt [HComSimWordState.netStartVerifierSetup, hComNetPort]

private def sendSetupChallengeReadyArm (x : SimCtx) :
    ProbOracleComp HComIdealNetSpec (HComNetR × HComSimWordState) := do
  let es ← ProbOracleComp.sample (OracleComp.replicate x.param.secParam (uniformBits x.capVal))
  pure (HComNetR.challenge (some es), { x.state with
    chalEs := some es
    extractedU := if (0 : Fin 2) ∈ x.param.corrupted then
      strictMajorityWord ((List.range (4 * x.param.secParam)).map
        (x.state.sub.mainDiff x.capVal (x.capVal + x.param.secParam)))
      else none })

private def sendSetupChallengePollArm (x : SimCtx) :
    ProbOracleComp HComIdealNetSpec (HComNetR × HComSimWordState) :=
  match pollFixedLenSubState (x.state.sub.toSub (x.capVal + x.param.secParam))
      (4 * x.param.secParam) with
  | .aborted => qIdeal (.inr .abort) >>= fun _ =>
      pure (HComNetR.challenge none, { x.state with aborted := true })
  | .pending => pure (HComNetR.challenge none, x.state)
  | .ready _ => sendSetupChallengeReadyArm x

private theorem oppt_netSendSetupChallenge_ready :
    IsOraclePPTOn (Operation := Unit) encSimCtx (encProd hComNetPort.reply encHComSimWordState)
      (fun x => low x.param.replyBound (sendSetupChallengeReadyArm x)) :=
  hComIdealNetPort.lowerWith_sampleBind
    (IsPPTOn.replicate (isPPTOn_uniformBits_with (by realize_ppt)) (by realize_ppt))
    (oppt_pureNet (by realize_ppt [hComNetPort]) (by realize_ppt))

private theorem oppt_netSendSetupChallenge_poll :
    IsOraclePPTOn (Operation := Unit) encSimCtx (encProd hComNetPort.reply encHComSimWordState)
      (fun x => low x.param.replyBound (sendSetupChallengePollArm x)) := by
  have hAbort : IsOraclePPTOn encSimCtx (encProd hComNetPort.reply encHComSimWordState)
      (fun x => low x.param.replyBound
        (qIdeal (.inr .abort) >>= fun _ =>
          pure (HComNetR.challenge none, { x.state with aborted := true }))) :=
    hComIdealNetPort.lowerWith_queryPure (by realize_ppt)
      (by realize_ppt [hComIdealNetPort, WordPort.sum, hcomBackPort])
      (by realize_ppt [hComNetPort])
  have hOpt : IsOraclePPTOn encSimCtx (encProd hComNetPort.reply encHComSimWordState)
      (fun x => Option.elim
        ((List.range (4 * x.param.secParam)).foldl (pollStep x.state.sub) (some true))
        (low x.param.replyBound (pure (HComNetR.challenge none, x.state)))
        fun b => if b then low x.param.replyBound (sendSetupChallengeReadyArm x)
          else low x.param.replyBound (qIdeal (.inr .abort) >>= fun _ =>
            pure (HComNetR.challenge none, { x.state with aborted := true }))) :=
    IsOraclePPTOn.optionElim (by realize_ppt)
      (oppt_pureNet (ComputableInPolyTime.const (HComNetR.challenge none)) (by realize_ppt))
      (IsOraclePPTOn.cond (ComputableInPolyTime.snd _ _)
        (oppt_netSendSetupChallenge_ready.preprocess (ComputableInPolyTime.fst _ _))
        (hAbort.preprocess (ComputableInPolyTime.fst _ _)))
  have hFold : IsOraclePPTOn encSimCtx (encProd hComNetPort.reply encHComSimWordState)
      (fun x => low x.param.replyBound
        (match (List.range (4 * x.param.secParam)).foldl (pollStep x.state.sub) (some true) with
        | some false => qIdeal (.inr .abort) >>= fun _ =>
            pure (HComNetR.challenge none, { x.state with aborted := true })
        | none => pure (HComNetR.challenge none, x.state)
        | some true => sendSetupChallengeReadyArm x)) :=
    hOpt.congr fun x _ _ _ => by
      cases (List.range (4 * x.param.secParam)).foldl (pollStep x.state.sub) (some true) with
      | none => rfl
      | some b => cases b <;> rfl
  exact hFold.congr fun x _ o t =>
    congrArg (fun p => ProbOracleComp.runWith o (low x.param.replyBound p) t)
      (match_pollFixedLenSubState_eq _ _ _ _ _ _).symm

private theorem oppt_netSendSetupChallenge :
    IsOraclePPTOn (Operation := Unit) encSimCtx (encProd hComNetPort.reply encHComSimWordState)
      fun x => low x.param.replyBound
        (x.state.netSendSetupChallenge x.capVal x.param.secParam x.param.corrupted) := by
  have hSkip : IsOraclePPTOn (Operation := Unit) encSimCtx
      (encProd hComNetPort.reply encHComSimWordState)
      (fun x => low x.param.replyBound (pure (HComNetR.challenge none, x.state))) :=
    oppt_pureNet (ComputableInPolyTime.const (HComNetR.challenge none)) (by realize_ppt)
  have hNone : IsOraclePPTOn encSimCtx (encProd hComNetPort.reply encHComSimWordState)
      (fun x => low x.param.replyBound
        (if x.state.aborted || !x.state.verifierSetup then pure (HComNetR.challenge none, x.state)
        else sendSetupChallengePollArm x)) :=
    hComIdealNetPort.lowerWith_cond (by realize_ppt) hSkip oppt_netSendSetupChallenge_poll
  have hEs : IsOraclePPTOn encSimCtx (encProd hComNetPort.reply encHComSimWordState)
      (fun x => Option.elim x.state.chalEs
        (low x.param.replyBound
          (if x.state.aborted || !x.state.verifierSetup then pure (HComNetR.challenge none, x.state)
          else sendSetupChallengePollArm x))
        fun es => low x.param.replyBound (pure (HComNetR.challenge (some es), x.state))) :=
    IsOraclePPTOn.optionElim (opt := fun x : SimCtx => x.state.chalEs) (by realize_ppt) hNone
      (oppt_pureNet (by realize_ppt [hComNetPort]) (by realize_ppt))
  exact (IsOraclePPTOn.ite (condition := fun x : SimCtx => (1 : Fin 2) ∈ x.param.corrupted)
    (by realize_ppt) hSkip hEs).congr fun x _ _ _ => by
      dsimp only [HComSimWordState.netSendSetupChallenge, sendSetupChallengePollArm,
        sendSetupChallengeReadyArm]
      by_cases h1 : (1 : Fin 2) ∈ x.param.corrupted
      · simp only [h1, ↓reduceIte]
      · simp only [h1, ↓reduceIte]
        cases x.state.chalEs <;> rfl

private def sendSetupResponseArm (p : SimCtx × List (List Bool)) :
    ProbOracleComp HComIdealNetSpec (HComNetR × HComSimWordState) := do
  let ys ← ProbOracleComp.sample (uniformBits p.1.param.secParam)
  let cols ← ProbOracleComp.sample (setupTagsLoopWord p.1.capVal p.1.param.secParam p.2 ys
    p.1.state.delQ (4 * p.1.param.secParam))
  let tags := (List.range p.1.param.secParam).map fun t =>
    (List.range (4 * p.1.param.secParam)).map fun j => ((cols.lookup j).getD []).getD t false
  pure (HComNetR.setupResp (some ⟨ys, tags⟩),
    { p.1.state with setupResp := some (p.2, (ys, tags)) })

private theorem oppt_netSendSetupResponse_main :
    IsOraclePPTOn (Operation := Unit) (encProd encSimCtx (encList encBits))
      (encProd hComNetPort.reply encHComSimWordState)
      (fun p => low p.1.param.replyBound (sendSetupResponseArm p)) := by
  have hcols : IsPPTOn (encProd (encProd encSimCtx (encList encBits)) encBits)
      (encList (encProd encUnary encBits))
      (fun z => setupTagsLoopWord z.1.1.capVal z.1.1.param.secParam z.1.2 z.2
        z.1.1.state.delQ (4 * z.1.1.param.secParam)) :=
    isPPTOn_setupTagsLoopWord (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt)
  exact hComIdealNetPort.lowerWith_sampleBind (isPPTOn_uniformBits_with (by realize_ppt))
    (hComIdealNetPort.lowerWith_sampleBind hcols
      (oppt_pureNet (by realize_ppt [hComNetPort]) (by realize_ppt)))

private theorem oppt_netSendSetupResponse :
    IsOraclePPTOn (Operation := Unit) (encProd encSimCtx (encList encBits))
      (encProd hComNetPort.reply encHComSimWordState)
      fun p => low p.1.param.replyBound
        (p.1.state.netSendSetupResponse p.1.capVal p.1.param.secParam p.1.param.corrupted p.2) := by
  have hSkip : IsOraclePPTOn (Operation := Unit) (encProd encSimCtx (encList encBits))
      (encProd hComNetPort.reply encHComSimWordState)
      (fun p => low p.1.param.replyBound (pure (HComNetR.setupResp none, p.1.state))) :=
    oppt_pureConstReply (HComNetR.setupResp none)
  have hNone : IsOraclePPTOn (encProd encSimCtx (encList encBits))
      (encProd hComNetPort.reply encHComSimWordState)
      (fun p => low p.1.param.replyBound
        (if p.1.state.committerSetup &&
            (if (1 : Fin 2) ∈ p.1.param.corrupted then true else p.1.state.chalEs == some p.2) &&
            (p.2.length == p.1.param.secParam) then sendSetupResponseArm p
        else pure (HComNetR.setupResp none, p.1.state))) :=
    hComIdealNetPort.lowerWith_cond (by realize_ppt) oppt_netSendSetupResponse_main hSkip
  have hOpt : IsOraclePPTOn (encProd encSimCtx (encList encBits))
      (encProd hComNetPort.reply encHComSimWordState)
      (fun p => Option.elim p.1.state.setupResp
        (low p.1.param.replyBound
          (if p.1.state.committerSetup &&
              (if (1 : Fin 2) ∈ p.1.param.corrupted then true else p.1.state.chalEs == some p.2) &&
              (p.2.length == p.1.param.secParam) then sendSetupResponseArm p
          else pure (HComNetR.setupResp none, p.1.state)))
        fun r => low p.1.param.replyBound
          (pure (HComNetR.setupResp (some ⟨r.2.1, r.2.2⟩), p.1.state))) :=
    IsOraclePPTOn.optionElim (opt := fun p : SimCtx × List (List Bool) => p.1.state.setupResp)
      (by realize_ppt) hNone
      (oppt_pureNet (by realize_ppt [hComNetPort]) (by realize_ppt))
  exact (IsOraclePPTOn.ite
    (condition := fun p : SimCtx × List (List Bool) => (0 : Fin 2) ∈ p.1.param.corrupted)
    (by realize_ppt) hSkip hOpt).congr fun ⟨x, es⟩ _ _ _ => by
      dsimp only [HComSimWordState.netSendSetupResponse, sendSetupResponseArm]
      by_cases h0 : (0 : Fin 2) ∈ x.param.corrupted
      · simp only [h0, ↓reduceIte]
      · simp only [h0, ↓reduceIte]
        cases x.state.setupResp <;> rfl

private def verifySetupCorruptArm (z : (SimCtx × SetupResp) × List (List Bool)) :
    ProbOracleComp HComIdealNetSpec (HComNetR × HComSimWordState) := do
  let known := z.1.1.state.setupSampleMask z.1.1.capVal z.1.1.param.secParam z.2 z.1.2.ys
  let w ← ProbOracleComp.sample (uniformBits (4 * z.1.1.param.secParam))
  let delta := (List.range (4 * z.1.1.param.secParam)).map fun j =>
    if known.getD j false then w.getD j false else false
  if checkSetupResp z.1.1.capVal z.1.1.param.secParam delta
      (z.1.1.state.sub.selectAll (4 * z.1.1.param.secParam) delta) z.2 z.1.2 then
    pure (HComNetR.ack, { z.1.1.state with
      setupPassed := true, deltaKnown := known, deltaVals := delta })
  else do
    let _ ← qIdeal (.inr .abort)
    pure (HComNetR.ack, { z.1.1.state with
      aborted := true, deltaKnown := known, deltaVals := delta })

private def verifySetupHonestArm (z : (SimCtx × SetupResp) × List (List Bool)) :
    ProbOracleComp HComIdealNetSpec (HComNetR × HComSimWordState) :=
  if z.1.1.state.setupResp.map Prod.snd == some (z.1.2.ys, z.1.2.tags) then
    pure (HComNetR.ack, { z.1.1.state with setupPassed := true })
  else pure (HComNetR.ack, z.1.1.state)

private theorem oppt_netVerifySetup_corrupt :
    IsOraclePPTOn (Operation := Unit) (encProd (encProd encSimCtx encSetupResp) (encList encBits))
      (encProd hComNetPort.reply encHComSimWordState)
      (fun z => low z.1.1.param.replyBound (verifySetupCorruptArm z)) := by
  have hAbort : IsOraclePPTOn (Operation := Unit)
      (encProd (encProd (encProd encSimCtx encSetupResp) (encList encBits)) encBits)
      (encProd hComNetPort.reply encHComSimWordState)
      (fun q => low q.1.1.1.param.replyBound
        (qIdeal (.inr .abort) >>= fun _ =>
          let known := q.1.1.1.state.setupSampleMask q.1.1.1.capVal q.1.1.1.param.secParam
            q.1.2 q.1.1.2.ys
          let delta := (List.range (4 * q.1.1.1.param.secParam)).map fun j =>
            if known.getD j false then q.2.getD j false else false
          pure (HComNetR.ack, { q.1.1.1.state with
            aborted := true, deltaKnown := known, deltaVals := delta }))) :=
    hComIdealNetPort.lowerWith_queryPure (lim := fun q => q.1.1.1.param.replyBound)
      (by realize_ppt)
      (by realize_ppt [hComIdealNetPort, WordPort.sum, hcomBackPort])
      (by realize_ppt [hComNetPort])
  have hPass : IsOraclePPTOn (Operation := Unit)
      (encProd (encProd (encProd encSimCtx encSetupResp) (encList encBits)) encBits)
      (encProd hComNetPort.reply encHComSimWordState)
      (fun q => low q.1.1.1.param.replyBound
        (let known := q.1.1.1.state.setupSampleMask q.1.1.1.capVal q.1.1.1.param.secParam
          q.1.2 q.1.1.2.ys
        let delta := (List.range (4 * q.1.1.1.param.secParam)).map fun j =>
          if known.getD j false then q.2.getD j false else false
        pure (HComNetR.ack, { q.1.1.1.state with
          setupPassed := true, deltaKnown := known, deltaVals := delta }))) :=
    oppt_pureNet (ComputableInPolyTime.const HComNetR.ack) (by realize_ppt)
  have hCheck : IsOraclePPTOn (Operation := Unit)
      (encProd (encProd (encProd encSimCtx encSetupResp) (encList encBits)) encBits)
      (encProd hComNetPort.reply encHComSimWordState)
      (fun q => low q.1.1.1.param.replyBound
        (let known := q.1.1.1.state.setupSampleMask q.1.1.1.capVal q.1.1.1.param.secParam
          q.1.2 q.1.1.2.ys
        let delta := (List.range (4 * q.1.1.1.param.secParam)).map fun j =>
          if known.getD j false then q.2.getD j false else false
        if checkSetupResp q.1.1.1.capVal q.1.1.1.param.secParam delta
            (q.1.1.1.state.sub.selectAll (4 * q.1.1.1.param.secParam) delta) q.1.2 q.1.1.2 then
          pure (HComNetR.ack, { q.1.1.1.state with
            setupPassed := true, deltaKnown := known, deltaVals := delta })
        else do
          let _ ← qIdeal (.inr .abort)
          pure (HComNetR.ack, { q.1.1.1.state with
            aborted := true, deltaKnown := known, deltaVals := delta }))) :=
    hComIdealNetPort.lowerWith_cond
      (c := fun q : ((SimCtx × SetupResp) × List (List Bool)) × List Bool =>
        let known := q.1.1.1.state.setupSampleMask q.1.1.1.capVal q.1.1.1.param.secParam
          q.1.2 q.1.1.2.ys
        let delta := (List.range (4 * q.1.1.1.param.secParam)).map fun j =>
          if known.getD j false then q.2.getD j false else false
        checkSetupResp q.1.1.1.capVal q.1.1.1.param.secParam delta
          (q.1.1.1.state.sub.selectAll (4 * q.1.1.1.param.secParam) delta) q.1.2 q.1.1.2)
      (by realize_ppt) hPass hAbort
  exact hComIdealNetPort.lowerWith_sampleBind (isPPTOn_uniformBits_with (by realize_ppt)) hCheck

private theorem oppt_netVerifySetup_honest :
    IsOraclePPTOn (Operation := Unit) (encProd (encProd encSimCtx encSetupResp) (encList encBits))
      (encProd hComNetPort.reply encHComSimWordState)
      (fun z => low z.1.1.param.replyBound (verifySetupHonestArm z)) :=
  hComIdealNetPort.lowerWith_cond
    (c := fun z : (SimCtx × SetupResp) × List (List Bool) =>
      z.1.1.state.setupResp.map Prod.snd == some (z.1.2.ys, z.1.2.tags))
    (by realize_ppt)
    (oppt_pureNet (ComputableInPolyTime.const HComNetR.ack) (by realize_ppt))
    (oppt_pureNet (ComputableInPolyTime.const HComNetR.ack) (by realize_ppt))

private theorem oppt_netVerifySetup :
    IsOraclePPTOn (Operation := Unit) (encProd encSimCtx encSetupResp)
      (encProd hComNetPort.reply encHComSimWordState)
      fun p => low p.1.param.replyBound
        (p.1.state.netVerifySetup p.1.capVal p.1.param.secParam p.1.param.corrupted p.2) := by
  have hBr : IsOraclePPTOn (Operation := Unit)
      (encProd (encProd encSimCtx encSetupResp) (encList encBits))
      (encProd hComNetPort.reply encHComSimWordState)
      (fun z => if (0 : Fin 2) ∈ z.1.1.param.corrupted then
          low z.1.1.param.replyBound (verifySetupCorruptArm z)
        else low z.1.1.param.replyBound (verifySetupHonestArm z)) :=
    IsOraclePPTOn.ite (condition := fun z : (SimCtx × SetupResp) × List (List Bool) =>
      (0 : Fin 2) ∈ z.1.1.param.corrupted)
      (by realize_ppt) oppt_netVerifySetup_corrupt oppt_netVerifySetup_honest
  have hSkip : IsOraclePPTOn (Operation := Unit) (encProd encSimCtx encSetupResp)
      (encProd hComNetPort.reply encHComSimWordState)
      (fun p => low p.1.param.replyBound (pure (HComNetR.ack, p.1.state))) :=
    oppt_pureConstReply HComNetR.ack
  have hOpt : IsOraclePPTOn (Operation := Unit) (encProd encSimCtx encSetupResp)
      (encProd hComNetPort.reply encHComSimWordState)
      (fun p => Option.elim p.1.state.chalEs
        (low p.1.param.replyBound (pure (HComNetR.ack, p.1.state)))
        (fun es => if (0 : Fin 2) ∈ p.1.param.corrupted then
          low p.1.param.replyBound (verifySetupCorruptArm ((p.1, p.2), es))
        else low p.1.param.replyBound (verifySetupHonestArm ((p.1, p.2), es)))) :=
    IsOraclePPTOn.optionElim (opt := fun p : SimCtx × SetupResp => p.1.state.chalEs)
      (by realize_ppt) hSkip hBr
  exact (IsOraclePPTOn.cond (condition := fun p : SimCtx × SetupResp =>
      (1 : Fin 2) ∈ p.1.param.corrupted || p.1.state.aborted || p.1.state.setupPassed ||
        !p.1.state.verifierSetup)
    (by realize_ppt) hSkip hOpt).congr fun ⟨x, resp⟩ _ _ _ => by
      dsimp only [HComSimWordState.netVerifySetup, verifySetupCorruptArm, verifySetupHonestArm]
      split_ifs <;> cases x.state.chalEs <;> rfl

private def sendCommitArm (p : SimCtx × ℕ) :
    ProbOracleComp HComIdealNetSpec (HComNetR × HComSimWordState) := do
  match ← qIdeal (.inr (.queryCommit p.2)) with
  | .inr (some (.committed _)) =>
    let d ← ProbOracleComp.sample unifBool
    pure (HComNetR.commitBit (some d), { p.1.state with sentD := (p.2, d) :: p.1.state.sentD })
  | _ => pure (HComNetR.commitBit none, p.1.state)

private theorem oppt_netSendCommit :
    IsOraclePPTOn (Operation := Unit) (encProd encSimCtx encNat)
      (encProd hComNetPort.reply encHComSimWordState)
      fun p => low p.1.param.replyBound
        (p.1.state.netSendCommit p.1.param.corrupted p.2) := by
  have hAfterQ : IsOraclePPTOn (encProd (encProd encSimCtx encNat) hComIdealNetPort.reply)
      (encProd hComNetPort.reply encHComSimWordState)
      (fun z => low z.1.1.param.replyBound
        (if isCommittedReply z.2 then do
          let d ← ProbOracleComp.sample unifBool
          pure (HComNetR.commitBit (some d),
            { z.1.1.state with sentD := (z.1.2, d) :: z.1.1.state.sentD })
        else pure (HComNetR.commitBit none, z.1.1.state))) :=
    hComIdealNetPort.lowerWith_cond (by realize_ppt)
      (hComIdealNetPort.lowerWith_sampleBind (isPPTOn_unifBool_const _)
        (oppt_pureNet (by realize_ppt [hComNetPort]) (by realize_ppt)))
      (oppt_pureNet (ComputableInPolyTime.const (HComNetR.commitBit none)) (by realize_ppt))
  have hQuery : IsOraclePPTOn (encProd encSimCtx encNat)
      (encProd hComNetPort.reply encHComSimWordState)
      (fun p => low p.1.param.replyBound (sendCommitArm p)) := by
    have hcall := hComIdealNetPort.isOraclePPTOn_netCall (input := encProd encSimCtx encNat)
      (q := fun p : SimCtx × ℕ => (.inr (.queryCommit p.2) : RoutedNetQ 2 HComInput HComBackdoor))
      (limit := fun p => p.1.param.replyBound)
      (by realize_ppt [hComIdealNetPort, WordPort.sum, hcomBackPort]) (by realize_ppt)
    refine (hComIdealNetPort.lowerWith_bind
      (k := fun p r =>
        if isCommittedReply r then do
          let d ← ProbOracleComp.sample unifBool
          pure (HComNetR.commitBit (some d),
            { p.1.state with sentD := (p.2, d) :: p.1.state.sentD })
        else pure (HComNetR.commitBit none, p.1.state))
      hcall hAfterQ).congr fun p _ _ _ => ?_
    dsimp only [sendCommitArm]
    simp only [ProbOracleComp.lowerWith_bind]
    congr 2
    funext r
    rcases r with _ | (_ | (_ | _ | _)) <;> rfl
  have hSkip : IsOraclePPTOn (Operation := Unit) (encProd encSimCtx encNat)
      (encProd hComNetPort.reply encHComSimWordState)
      (fun p => low p.1.param.replyBound (pure (HComNetR.commitBit none, p.1.state))) :=
    oppt_pureConstReply (HComNetR.commitBit none)
  have hNone : IsOraclePPTOn (Operation := Unit) (encProd encSimCtx encNat)
      (encProd hComNetPort.reply encHComSimWordState)
      (fun p => low p.1.param.replyBound
        (if !p.1.state.committerSetup then pure (HComNetR.commitBit none, p.1.state)
        else sendCommitArm p)) :=
    hComIdealNetPort.lowerWith_cond (c := fun p : SimCtx × ℕ => !p.1.state.committerSetup)
      (by realize_ppt) hSkip hQuery
  have hOpt : IsOraclePPTOn (Operation := Unit) (encProd encSimCtx encNat)
      (encProd hComNetPort.reply encHComSimWordState)
      (fun p => Option.elim (p.1.state.sentD.lookup p.2)
        (low p.1.param.replyBound
          (if !p.1.state.committerSetup then pure (HComNetR.commitBit none, p.1.state)
          else sendCommitArm p))
        fun d => low p.1.param.replyBound (pure (HComNetR.commitBit (some d), p.1.state))) :=
    IsOraclePPTOn.optionElim (opt := fun p : SimCtx × ℕ => p.1.state.sentD.lookup p.2)
      (by realize_ppt) hNone
      (oppt_pureNet (by realize_ppt [hComNetPort]) (by realize_ppt))
  exact (IsOraclePPTOn.ite (condition := fun p : SimCtx × ℕ => (0 : Fin 2) ∈ p.1.param.corrupted)
    (by realize_ppt) hSkip hOpt).congr fun ⟨x, id⟩ _ _ _ => by
      dsimp only [HComSimWordState.netSendCommit, sendCommitArm]
      by_cases h0 : (0 : Fin 2) ∈ x.param.corrupted
      · simp only [h0, ↓reduceIte]
      · simp only [h0, ↓reduceIte]
        cases x.state.sentD.lookup id <;> rfl

private theorem oppt_netRecvCommit :
    IsOraclePPTOn (Operation := Unit) (encProd encSimCtx (encProd encNat encBool))
      (encProd hComNetPort.reply encHComSimWordState)
      fun p => low p.1.param.replyBound
        (p.1.state.netRecvCommit p.1.capVal p.1.param.corrupted p.2.1 p.2.2) := by
  have hU : ComputableInPolyTime
      (fun p : SimCtx × (ℕ × Bool) => (p.1.state.extractedU.getD []).getD p.2.1 false)
      (encProd encSimCtx (encProd encNat encBool)) encBool :=
    computable_bitsGetD_binary (by realize_ppt) (by realize_ppt)
  have hq1 : ComputableInPolyTime
      (fun p : SimCtx × (ℕ × Bool) =>
        (.inl (0, .commit p.2.1 (p.2.2 ^^ (p.1.state.extractedU.getD []).getD p.2.1 false)) :
          RoutedNetQ 2 HComInput HComBackdoor))
      (encProd encSimCtx (encProd encNat encBool)) hComIdealNetPort.query := by
    realize_ppt [hComIdealNetPort, WordPort.sum, hcomPartyPort, hcomIn]
  have hDeliver : IsOraclePPTOn (Operation := Unit) (encProd encSimCtx (encProd encNat encBool))
      (encProd hComNetPort.reply encHComSimWordState)
      (fun p => low p.1.param.replyBound do
        let _ ← qIdeal (.inr (.deliverCommit p.2.1))
        pure (HComNetR.ack, { p.1.state with recvD := (p.2.1, p.2.2) :: p.1.state.recvD })) :=
    hComIdealNetPort.lowerWith_queryPure
      (lim := fun p : SimCtx × (ℕ × Bool) => p.1.param.replyBound) (by realize_ppt)
      (q := fun p : SimCtx × (ℕ × Bool) =>
        (.inr (.deliverCommit p.2.1) : RoutedNetQ 2 HComInput HComBackdoor))
      (out := fun p : SimCtx × (ℕ × Bool) =>
        (HComNetR.ack, { p.1.state with recvD := (p.2.1, p.2.2) :: p.1.state.recvD }))
      (by realize_ppt [hComIdealNetPort, WordPort.sum, hcomBackPort]) (by realize_ppt [hComNetPort])
  have hCorrupt : IsOraclePPTOn (encProd encSimCtx (encProd encNat encBool))
      (encProd hComNetPort.reply encHComSimWordState)
      (fun p => low p.1.param.replyBound do
        let _ ← qIdeal (.inl (0, .commit p.2.1
          (p.2.2 ^^ (p.1.state.extractedU.getD []).getD p.2.1 false)))
        let _ ← qIdeal (.inr (.deliverCommit p.2.1))
        pure (HComNetR.ack, { p.1.state with recvD := (p.2.1, p.2.2) :: p.1.state.recvD })) :=
    hComIdealNetPort.lowerWith_bind
      (hComIdealNetPort.isOraclePPTOn_netCall (input := encProd encSimCtx (encProd encNat encBool))
        hq1 (by realize_ppt))
      (hDeliver.preprocess (ComputableInPolyTime.fst _ _))
  have hSkip : IsOraclePPTOn (Operation := Unit) (encProd encSimCtx (encProd encNat encBool))
      (encProd hComNetPort.reply encHComSimWordState)
      (fun p => low p.1.param.replyBound (pure (HComNetR.ack, p.1.state))) :=
    oppt_pureNet (ComputableInPolyTime.const HComNetR.ack) (by realize_ppt)
  have hHonest : IsOraclePPTOn (Operation := Unit) (encProd encSimCtx (encProd encNat encBool))
      (encProd hComNetPort.reply encHComSimWordState)
      (fun p => low p.1.param.replyBound
        (if p.1.state.sentD.lookup p.2.1 == some p.2.2 then do
          let _ ← qIdeal (.inr (.deliverCommit p.2.1))
          pure (HComNetR.ack, { p.1.state with recvD := (p.2.1, p.2.2) :: p.1.state.recvD })
        else pure (HComNetR.ack, p.1.state))) :=
    hComIdealNetPort.lowerWith_cond
      (c := fun p : SimCtx × (ℕ × Bool) => p.1.state.sentD.lookup p.2.1 == some p.2.2)
      (by realize_ppt) hDeliver hSkip
  exact (IsOraclePPTOn.cond (condition := fun p : SimCtx × (ℕ × Bool) =>
      (1 : Fin 2) ∈ p.1.param.corrupted || p.1.state.aborted || !p.1.state.setupPassed ||
        !(p.2.1 < p.1.capVal) || (p.1.state.recvD.lookup p.2.1).isSome)
    (by realize_ppt) hSkip
    (IsOraclePPTOn.ite
      (condition := fun p : SimCtx × (ℕ × Bool) => (0 : Fin 2) ∈ p.1.param.corrupted)
      (by realize_ppt) hCorrupt hHonest)).congr fun p _ _ _ => by
      dsimp only [HComSimWordState.netRecvCommit]
      split_ifs <;> rfl

private theorem oppt_settleOpen :
    IsOraclePPTOn (Operation := Unit)
      (encProd encSimCtx (encProd (encList encNat) (encProd encBool (encProd encBits encBits))))
      (encProd hComNetPort.reply encHComSimWordState)
      fun p => low p.1.param.replyBound
        (p.1.state.settleOpen p.1.param.secParam p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  have hYes : IsOraclePPTOn
      (encProd encSimCtx (encProd (encList encNat) (encProd encBool (encProd encBits encBits))))
      (encProd hComNetPort.reply encHComSimWordState)
      (fun p => low p.1.param.replyBound do
        let _ ← qIdeal (.inl (0, .openLin p.2.1))
        let _ ← qIdeal (.inr (.deliverOpen p.2.1))
        pure (HComNetR.ack,
          { p.1.state with recvOpen := (p.2.1, p.2.2.1) :: p.1.state.recvOpen })) :=
    hComIdealNetPort.lowerWith_bind
      (hComIdealNetPort.isOraclePPTOn_netCall
        (input := encProd encSimCtx
          (encProd (encList encNat) (encProd encBool (encProd encBits encBits))))
        (q := fun p : SimCtx × (List ℕ × Bool × List Bool × List Bool) =>
          (.inl (0, .openLin p.2.1) : RoutedNetQ 2 HComInput HComBackdoor))
        (limit := fun p => p.1.param.replyBound)
        (by realize_ppt [hComIdealNetPort, WordPort.sum, hcomPartyPort, hcomIn]) (by realize_ppt))
      ((hComIdealNetPort.lowerWith_queryPure
        (lim := fun p : SimCtx × (List ℕ × Bool × List Bool × List Bool) => p.1.param.replyBound)
        (by realize_ppt)
        (q := fun p : SimCtx × (List ℕ × Bool × List Bool × List Bool) =>
          (.inr (.deliverOpen p.2.1) : RoutedNetQ 2 HComInput HComBackdoor))
        (out := fun p : SimCtx × (List ℕ × Bool × List Bool × List Bool) =>
          (HComNetR.ack, { p.1.state with recvOpen := (p.2.1, p.2.2.1) :: p.1.state.recvOpen }))
        (by realize_ppt [hComIdealNetPort, WordPort.sum, hcomBackPort])
        (by realize_ppt [hComNetPort])).preprocess
        (ComputableInPolyTime.fst _ _))
  have hNo : IsOraclePPTOn (Operation := Unit)
      (encProd encSimCtx (encProd (encList encNat) (encProd encBool (encProd encBits encBits))))
      (encProd hComNetPort.reply encHComSimWordState)
      (fun p => low p.1.param.replyBound
        (qIdeal (.inr .abort) >>= fun _ =>
          pure (HComNetR.ack, { p.1.state with aborted := true }))) :=
    hComIdealNetPort.lowerWith_queryPure
      (lim := fun p : SimCtx × (List ℕ × Bool × List Bool × List Bool) => p.1.param.replyBound)
      (by realize_ppt)
      (q := fun _ => (.inr .abort : RoutedNetQ 2 HComInput HComBackdoor))
      (out := fun p => (HComNetR.ack, { p.1.state with aborted := true }))
      (by realize_ppt [hComIdealNetPort, WordPort.sum, hcomBackPort]) (by realize_ppt [hComNetPort])
  exact (hComIdealNetPort.lowerWith_cond
    (c := fun p : SimCtx × (List ℕ × Bool × List Bool × List Bool) =>
      checkOpenMsg p.1.param.secParam p.2.2.2.2
        (p.1.state.sub.selectAll (4 * p.1.param.secParam) p.2.2.2.2)
        (fun id => p.1.state.recvD.lookup id) p.2.1 p.2.2.1 p.2.2.2.1)
    (by realize_ppt) hYes hNo).congr fun _ _ _ _ => rfl

private def sendOpenLoopK (ctx : SimCtx) (ids : List ℕ) (v : Bool)
    (b : List (ℕ × Bool) × List (ℕ × OpenEqWord)) : HComNetR × HComSimWordState :=
  let tag := (List.range (4 * ctx.param.secParam)).map fun j => (b.1.lookup j).getD false
  (HComNetR.openMsg (some (v, tag)),
    { ctx.state with sentOpen := (ids, (v, tag)) :: ctx.state.sentOpen, openEqs := b.2 })

private theorem oppt_netSendOpen_afterQ_some :
    IsOraclePPTOn (Operation := Unit)
      (encProd (encProd (encProd encSimCtx (encList encNat)) hComIdealNetPort.reply) encBool)
      (encProd hComNetPort.reply encHComSimWordState)
      (fun a => ProbOracleComp.lowerWith (WordInterface.net hComIdealNetPort)
        a.1.1.1.param.replyBound do
          let r ← ProbOracleComp.sample
            (openTagLoopWord a.1.1.1.capVal a.1.1.2 (linVecWord a.1.1.1.capVal a.1.1.2) a.2
              a.1.1.1.state.sentD a.1.1.1.state.delQ a.1.1.1.state.openEqs
              (4 * a.1.1.1.param.secParam))
          pure (sendOpenLoopK a.1.1.1 a.1.1.2 a.2 r)) := by
  have hloop := isPPTOn_openTagLoopWord
    (eg := encProd (encProd (encProd encSimCtx (encList encNat)) hComIdealNetPort.reply) encBool)
    (c := fun z => z.1.1.1.capVal) (κ := fun z => z.1.1.1.param.secParam)
    (ids := fun z => z.1.1.2) (a := fun z => linVecWord z.1.1.1.capVal z.1.1.2)
    (v := fun z => z.2) (sentD := fun z => z.1.1.1.state.sentD)
    (delQ := fun z => z.1.1.1.state.delQ) (openEqs := fun z => z.1.1.1.state.openEqs)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hAfterLoop : IsOraclePPTOn (Operation := Unit)
      (encProd (encProd (encProd (encProd encSimCtx (encList encNat)) hComIdealNetPort.reply)
          encBool)
        (encProd (encList (encProd encUnary encBool)) (encList (encProd encNat encOpenEqWord))))
      (encProd hComNetPort.reply encHComSimWordState)
      (fun q => low q.1.1.1.1.param.replyBound
        (pure (sendOpenLoopK q.1.1.1.1 q.1.1.1.2 q.1.2 q.2))) :=
    oppt_pureNet (by realize_ppt [hComNetPort]) (by realize_ppt)
  exact hComIdealNetPort.lowerWith_sampleBind
    (ec := encProd hComNetPort.reply encHComSimWordState)
    (lim := fun z : ((SimCtx × List ℕ) × RoutedNetR HComOutput (Option HComOutput)) × Bool =>
      z.1.1.1.param.replyBound)
    (k := fun (a : ((SimCtx × List ℕ) × RoutedNetR HComOutput (Option HComOutput)) × Bool)
        (b : List (ℕ × Bool) × List (ℕ × OpenEqWord)) =>
      pure (sendOpenLoopK a.1.1.1 a.1.1.2 a.2 b))
    hloop hAfterLoop

private theorem oppt_netSendOpen_afterQ :
    IsOraclePPTOn (Operation := Unit)
      (encProd (encProd encSimCtx (encList encNat)) hComIdealNetPort.reply)
      (encProd hComNetPort.reply encHComSimWordState)
      (fun z => low z.1.1.param.replyBound
        (match openedVal? z.2 with
        | some v => do
            let (bits, eqs) ← ProbOracleComp.sample
              (openTagLoopWord z.1.1.capVal z.1.2 (linVecWord z.1.1.capVal z.1.2) v
                z.1.1.state.sentD z.1.1.state.delQ z.1.1.state.openEqs (4 * z.1.1.param.secParam))
            pure (sendOpenLoopK z.1.1 z.1.2 v (bits, eqs))
        | none => pure (HComNetR.openMsg none, z.1.1.state))) := by
  have hOpenNone : IsOraclePPTOn (Operation := Unit)
      (encProd (encProd encSimCtx (encList encNat)) hComIdealNetPort.reply)
      (encProd hComNetPort.reply encHComSimWordState)
      (fun z => low z.1.1.param.replyBound (pure (HComNetR.openMsg none, z.1.1.state))) :=
    oppt_pureNet (ComputableInPolyTime.const (HComNetR.openMsg none)) (by realize_ppt)
  exact (IsOraclePPTOn.optionElim
    (opt := fun z : (SimCtx × List ℕ) × RoutedNetR HComOutput (Option HComOutput) => openedVal? z.2)
    (onNone := fun z => low z.1.1.param.replyBound (pure (HComNetR.openMsg none, z.1.1.state)))
    (onSome := fun a b => ProbOracleComp.lowerWith (WordInterface.net hComIdealNetPort)
      a.1.1.param.replyBound do
        let r ← ProbOracleComp.sample
          (openTagLoopWord a.1.1.capVal a.1.2 (linVecWord a.1.1.capVal a.1.2) b
            a.1.1.state.sentD a.1.1.state.delQ a.1.1.state.openEqs (4 * a.1.1.param.secParam))
        pure (sendOpenLoopK a.1.1 a.1.2 b r))
    (by realize_ppt) hOpenNone oppt_netSendOpen_afterQ_some).congr fun ⟨⟨ctx, ids⟩, r⟩ _ o t => by
      cases openedVal? r with
      | none => rfl
      | some v =>
        have hk : (fun b : List (ℕ × Bool) × List (ℕ × OpenEqWord) =>
            (pure (sendOpenLoopK ctx ids v b) :
              ProbOracleComp HComIdealNetSpec (HComNetR × HComSimWordState))) =
            fun __x => match __x with | (bits, eqs) => pure (sendOpenLoopK ctx ids v (bits, eqs)) :=
          funext fun ⟨_, _⟩ => rfl
        exact congrArg (fun k => ProbOracleComp.runWith o (ProbOracleComp.lowerWith
          (WordInterface.net hComIdealNetPort) ctx.param.replyBound (ProbOracleComp.sample
            (openTagLoopWord ctx.capVal ids (linVecWord ctx.capVal ids) v
              ctx.state.sentD ctx.state.delQ ctx.state.openEqs (4 * ctx.param.secParam)) >>= k))
          t) hk

private def sendOpenQueryArm (p : SimCtx × List ℕ) :
    ProbOracleComp HComIdealNetSpec (HComNetR × HComSimWordState) := do
  match ← qIdeal (.inr (.queryOpen p.2)) with
  | .inr (some (.openedLin _ v)) =>
    let (bits, eqs) ← ProbOracleComp.sample
      (openTagLoopWord p.1.capVal p.2 (linVecWord p.1.capVal p.2) v
        p.1.state.sentD p.1.state.delQ p.1.state.openEqs (4 * p.1.param.secParam))
    pure (sendOpenLoopK p.1 p.2 v (bits, eqs))
  | _ => pure (HComNetR.openMsg none, p.1.state)

private theorem oppt_netSendOpen :
    IsOraclePPTOn (Operation := Unit) (encProd encSimCtx (encList encNat))
      (encProd hComNetPort.reply encHComSimWordState)
      fun p => low p.1.param.replyBound
        (p.1.state.netSendOpen p.1.capVal p.1.param.secParam p.1.param.corrupted p.2) := by
  have hQuery : IsOraclePPTOn (encProd encSimCtx (encList encNat))
      (encProd hComNetPort.reply encHComSimWordState)
      (fun p => low p.1.param.replyBound (sendOpenQueryArm p)) := by
    have hcall := hComIdealNetPort.isOraclePPTOn_netCall
      (input := encProd encSimCtx (encList encNat))
      (q := fun p : SimCtx × List ℕ =>
        (.inr (.queryOpen p.2) : RoutedNetQ 2 HComInput HComBackdoor))
      (limit := fun p => p.1.param.replyBound)
      (by realize_ppt [hComIdealNetPort, WordPort.sum, hcomBackPort]) (by realize_ppt)
    refine (hComIdealNetPort.lowerWith_bind
      (k := fun p r =>
        match openedVal? r with
        | some v => do
          let (bits, eqs) ← ProbOracleComp.sample
            (openTagLoopWord p.1.capVal p.2 (linVecWord p.1.capVal p.2) v
              p.1.state.sentD p.1.state.delQ p.1.state.openEqs (4 * p.1.param.secParam))
          pure (sendOpenLoopK p.1 p.2 v (bits, eqs))
        | none => pure (HComNetR.openMsg none, p.1.state))
      hcall oppt_netSendOpen_afterQ).congr fun p _ _ _ => ?_
    dsimp only [sendOpenQueryArm]
    simp only [ProbOracleComp.lowerWith_bind]
    congr 2
    funext r
    rcases r with _ | (_ | (_ | _ | _)) <;> rfl
  have hSkip : IsOraclePPTOn (Operation := Unit) (encProd encSimCtx (encList encNat))
      (encProd hComNetPort.reply encHComSimWordState)
      (fun p => low p.1.param.replyBound (pure (HComNetR.openMsg none, p.1.state))) :=
    oppt_pureConstReply (HComNetR.openMsg none)
  have hNone : IsOraclePPTOn (Operation := Unit) (encProd encSimCtx (encList encNat))
      (encProd hComNetPort.reply encHComSimWordState)
      (fun p => low p.1.param.replyBound
        (if !p.1.state.committerSetup || !p.2.all (fun id => (p.1.state.sentD.lookup id).isSome)
        then pure (HComNetR.openMsg none, p.1.state)
        else sendOpenQueryArm p)) :=
    hComIdealNetPort.lowerWith_cond
      (c := fun p : SimCtx × List ℕ =>
        !p.1.state.committerSetup || !p.2.all (fun id => (p.1.state.sentD.lookup id).isSome))
      (by realize_ppt) hSkip hQuery
  have hOpt : IsOraclePPTOn (Operation := Unit) (encProd encSimCtx (encList encNat))
      (encProd hComNetPort.reply encHComSimWordState)
      (fun p => Option.elim (p.1.state.sentOpen.lookup p.2)
        (low p.1.param.replyBound
          (if !p.1.state.committerSetup || !p.2.all (fun id => (p.1.state.sentD.lookup id).isSome)
          then pure (HComNetR.openMsg none, p.1.state)
          else sendOpenQueryArm p))
        fun msg => low p.1.param.replyBound (pure (HComNetR.openMsg (some msg), p.1.state))) :=
    IsOraclePPTOn.optionElim (opt := fun p : SimCtx × List ℕ => p.1.state.sentOpen.lookup p.2)
      (by realize_ppt) hNone
      (oppt_pureNet (by realize_ppt [hComNetPort]) (by realize_ppt))
  exact (IsOraclePPTOn.ite
    (condition := fun p : SimCtx × List ℕ => (0 : Fin 2) ∈ p.1.param.corrupted)
    (by realize_ppt) hSkip hOpt).congr fun ⟨x, ids⟩ _ _ _ => by
      dsimp only [HComSimWordState.netSendOpen, sendOpenQueryArm, sendOpenLoopK]
      by_cases h0 : (0 : Fin 2) ∈ x.param.corrupted
      · simp only [h0, ↓reduceIte]
      · simp only [h0, ↓reduceIte]
        cases x.state.sentOpen.lookup ids <;> rfl

private theorem oppt_netRecvOpen_corrupt :
    IsOraclePPTOn (Operation := Unit)
      (encProd encSimCtx (encProd (encList encNat) (encProd encBool encBits)))
      (encProd hComNetPort.reply encHComSimWordState)
      (fun p => low p.1.param.replyBound
        (if p.2.2.1 == (xorBits (fun id => p.1.state.recvD.lookup id) p.2.1 ^^
            dotMain p.1.capVal (linVecWord p.1.capVal p.2.1) (p.1.state.extractedU.getD [])) then
          p.1.state.settleOpen p.1.param.secParam p.2.1 p.2.2.1 p.2.2.2
            ((List.range (4 * p.1.param.secParam)).map fun j => p.1.state.deltaVals.getD j false)
        else do
          let w ← ProbOracleComp.sample (uniformBits (4 * p.1.param.secParam))
          let delta := (List.range (4 * p.1.param.secParam)).map fun j =>
            if p.1.state.deltaKnown.getD j false then p.1.state.deltaVals.getD j false
            else w.getD j false
          ({ p.1.state with
            deltaKnown := List.replicate (4 * p.1.param.secParam) true
            deltaVals := delta }).settleOpen p.1.param.secParam p.2.1 p.2.2.1 p.2.2.2 delta)) :=
  have hpre1 : ComputableInPolyTime
      (fun p : SimCtx × (List ℕ × Bool × List Bool) =>
        (p.1, (p.2.1, p.2.2.1, p.2.2.2,
          (List.range (4 * p.1.param.secParam)).map fun j => p.1.state.deltaVals.getD j false)))
      (encProd encSimCtx (encProd (encList encNat) (encProd encBool encBits)))
      (encProd encSimCtx
        (encProd (encList encNat) (encProd encBool (encProd encBits encBits)))) := by
    realize_ppt
  have hpre2 : ComputableInPolyTime
      (fun q : (SimCtx × (List ℕ × Bool × List Bool)) × List Bool =>
        let delta := (List.range (4 * q.1.1.param.secParam)).map fun j =>
          if q.1.1.state.deltaKnown.getD j false then q.1.1.state.deltaVals.getD j false
          else q.2.getD j false
        ({ q.1.1 with state := { q.1.1.state with
            deltaKnown := List.replicate (4 * q.1.1.param.secParam) true
            deltaVals := delta } }, (q.1.2.1, q.1.2.2.1, q.1.2.2.2, delta)))
      (encProd (encProd encSimCtx (encProd (encList encNat) (encProd encBool encBits))) encBits)
      (encProd encSimCtx
        (encProd (encList encNat) (encProd encBool (encProd encBits encBits)))) := by
    realize_ppt
  hComIdealNetPort.lowerWith_cond
    (c := fun p : SimCtx × (List ℕ × Bool × List Bool) =>
      p.2.2.1 == (xorBits (fun id => p.1.state.recvD.lookup id) p.2.1 ^^
        dotMain p.1.capVal (linVecWord p.1.capVal p.2.1) (p.1.state.extractedU.getD [])))
    (by realize_ppt)
    (oppt_settleOpen.preprocess hpre1)
    (hComIdealNetPort.lowerWith_sampleBind (isPPTOn_uniformBits_with (by realize_ppt))
      (oppt_settleOpen.preprocess hpre2))

private theorem oppt_netRecvOpen :
    IsOraclePPTOn (Operation := Unit)
      (encProd encSimCtx (encProd (encList encNat) (encProd encBool encBits)))
      (encProd hComNetPort.reply encHComSimWordState)
      fun p => low p.1.param.replyBound
        (p.1.state.netRecvOpen p.1.capVal p.1.param.secParam p.1.param.corrupted
          p.2.1 p.2.2.1 p.2.2.2) := by
  have hSkip : IsOraclePPTOn (Operation := Unit)
      (encProd encSimCtx (encProd (encList encNat) (encProd encBool encBits)))
      (encProd hComNetPort.reply encHComSimWordState)
      (fun p => low p.1.param.replyBound (pure (HComNetR.ack, p.1.state))) :=
    oppt_pureNet (ComputableInPolyTime.const HComNetR.ack) (by realize_ppt)
  have hHonest : IsOraclePPTOn (Operation := Unit)
      (encProd encSimCtx (encProd (encList encNat) (encProd encBool encBits)))
      (encProd hComNetPort.reply encHComSimWordState)
      (fun p => low p.1.param.replyBound
        (if p.1.state.sentOpen.lookup p.2.1 == some (p.2.2.1, p.2.2.2) then do
          let _ ← qIdeal (.inr (.deliverOpen p.2.1))
          pure (HComNetR.ack, { p.1.state with recvOpen := (p.2.1, p.2.2.1) :: p.1.state.recvOpen })
        else pure (HComNetR.ack, p.1.state))) :=
    hComIdealNetPort.lowerWith_cond
      (c := fun p : SimCtx × (List ℕ × Bool × List Bool) =>
        p.1.state.sentOpen.lookup p.2.1 == some (p.2.2.1, p.2.2.2))
      (by realize_ppt)
      (hComIdealNetPort.lowerWith_queryPure
        (lim := fun p : SimCtx × (List ℕ × Bool × List Bool) => p.1.param.replyBound)
        (by realize_ppt)
        (q := fun p : SimCtx × (List ℕ × Bool × List Bool) =>
          (.inr (.deliverOpen p.2.1) : RoutedNetQ 2 HComInput HComBackdoor))
        (out := fun p : SimCtx × (List ℕ × Bool × List Bool) =>
          (HComNetR.ack, { p.1.state with recvOpen := (p.2.1, p.2.2.1) :: p.1.state.recvOpen }))
        (by realize_ppt [hComIdealNetPort, WordPort.sum, hcomBackPort])
        (by realize_ppt [hComNetPort]))
      hSkip
  exact (IsOraclePPTOn.cond
    (condition := fun p : SimCtx × (List ℕ × Bool × List Bool) =>
      (1 : Fin 2) ∈ p.1.param.corrupted || p.1.state.aborted || !p.1.state.setupPassed ||
        (p.1.state.recvOpen.lookup p.2.1).isSome ||
        !p.2.1.all (fun id => (p.1.state.recvD.lookup id).isSome))
    (by realize_ppt) hSkip
    (IsOraclePPTOn.ite
      (condition := fun p : SimCtx × (List ℕ × Bool × List Bool) =>
        (0 : Fin 2) ∈ p.1.param.corrupted)
      (by realize_ppt) oppt_netRecvOpen_corrupt hHonest)).congr fun p _ _ _ => by
    dsimp only [HComSimWordState.netRecvOpen]
    by_cases h1 : ((1 : Fin 2) ∈ p.1.param.corrupted || p.1.state.aborted ||
        !p.1.state.setupPassed || (p.1.state.recvOpen.lookup p.2.1).isSome ||
        !p.2.1.all (fun id => (p.1.state.recvD.lookup id).isSome))
    · simp only [h1, ↓reduceIte]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h0 : (0 : Fin 2) ∈ p.1.param.corrupted <;> simp only [h0, ↓reduceIte]

private theorem oppt_netHandle :
    IsOraclePPTOn (Operation := Unit) (encProd encSimCtx hComNetPort.query)
      (encProd hComNetPort.reply encHComSimWordState)
      fun p => low p.1.param.replyBound
        (p.1.state.netHandle p.1.capVal p.1.param.secParam p.1.param.corrupted p.2) := by
  refine IsOraclePPTOn.transport_snd hComNetQEquiv (eb' := encHComNetQPayload)
    (ComputableInPolyTime.of_eq fun q => (encHComNetQ_apply q).symm) ?_
  have h0 : IsOraclePPTOn (Operation := Unit) (encProd encSimCtx encUnit)
      (encProd hComNetPort.reply encHComSimWordState) fun p =>
        low p.1.param.replyBound
          (pure (p.1.state.netStartCommitterSetup p.1.capVal p.1.param.secParam
            p.1.param.corrupted)) :=
    oppt_netStartCommitterSetup.preprocess (ComputableInPolyTime.fst _ _)
  have h1 : IsOraclePPTOn (Operation := Unit) (encProd encSimCtx encUnit)
      (encProd hComNetPort.reply encHComSimWordState) fun p =>
        low p.1.param.replyBound
          (pure (p.1.state.netStartVerifierSetup p.1.param.secParam p.1.param.corrupted)) :=
    oppt_netStartVerifierSetup.preprocess (ComputableInPolyTime.fst _ _)
  have h2 : IsOraclePPTOn (Operation := Unit) (encProd encSimCtx encUnit)
      (encProd hComNetPort.reply encHComSimWordState) fun p =>
        low p.1.param.replyBound
          (p.1.state.netSendSetupChallenge p.1.capVal p.1.param.secParam p.1.param.corrupted) :=
    oppt_netSendSetupChallenge.preprocess (ComputableInPolyTime.fst _ _)
  have h8 := IsOraclePPTOn.sumElimSnd oppt_netSendOpen oppt_netRecvOpen
  have h7 := IsOraclePPTOn.sumElimSnd oppt_netRecvCommit h8
  have h6 := IsOraclePPTOn.sumElimSnd oppt_netSendCommit h7
  have h5 := IsOraclePPTOn.sumElimSnd oppt_netVerifySetup h6
  have h4 := IsOraclePPTOn.sumElimSnd oppt_netSendSetupResponse h5
  have h3 := IsOraclePPTOn.sumElimSnd h2 h4
  have h2' := IsOraclePPTOn.sumElimSnd h1 h3
  have h1' := IsOraclePPTOn.sumElimSnd h0 h2'
  exact h1'.of_eq fun ⟨_, q⟩ => by
    rcases q with ⟨⟩ | (⟨⟩ | (⟨⟩ | (_ | (_ | (_ | (_ | (_ | _))))))) <;> rfl

private theorem oppt_hComCompNetQ_sub :
    IsOraclePPTOn (Operation := Unit)
      (encProd encSimCtx (encProd encNat fotFixedLenIdealNetPort.query))
      (encProd hComCompNetPort.reply encHComSimWordState)
      (fun p => low p.1.param.replyBound
        (if (0 : Fin 2) ∉ p.1.param.corrupted && (1 : Fin 2) ∈ p.1.param.corrupted then
          (fun r => ((.inr r.1 : HComCompNetR), r.2)) <$>
            ProbOracleComp.sample (p.1.state.subCorruptVerifier p.1.capVal p.1.param.secParam
              p.2.1 p.2.2)
        else
          let r := p.1.state.sub.stepRouted p.1.param.corrupted
            (p.1.capVal + p.1.param.secParam) p.2.1 p.2.2
          pure ((.inr r.1 : HComCompNetR), { p.1.state with sub := r.2 }))) := by
  have hinr : ComputableInPolyTime
      (fun r : RoutedNetR (OTOutput (List Bool)) OTBackdoorReply × HComSimWordState =>
        ((.inr r.1 : HComCompNetR), r.2))
      (encProd fotFixedLenIdealNetPort.reply encHComSimWordState)
      (encProd hComCompNetPort.reply encHComSimWordState) :=
    ((ComputableInPolyTime.sumInr hComNetPort.reply fotFixedLenIdealNetPort.reply).comp
      (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)
  have hpre : ComputableInPolyTime
      (fun p : SimCtx × (ℕ × RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor) =>
        (((p.1.capVal, p.1.param.secParam), p.1.state), p.2))
      (encProd encSimCtx (encProd encNat fotFixedLenIdealNetPort.query))
      (encProd (encProd (encProd encUnary encUnary) encHComSimWordState)
        (encProd encNat fotFixedLenIdealNetPort.query)) := by
    realize_ppt
  have hSamp := (isPPTOn_subCorruptVerifier.preprocess hpre).map hinr
  have hrouted : ComputableInPolyTime
      (fun p : SimCtx × (ℕ × RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor) =>
        let r := p.1.state.sub.stepRouted p.1.param.corrupted
          (p.1.capVal + p.1.param.secParam) p.2.1 p.2.2
        ((.inr r.1 : HComCompNetR), { p.1.state with sub := r.2 }))
      (encProd encSimCtx (encProd encNat fotFixedLenIdealNetPort.query))
      (encProd hComCompNetPort.reply encHComSimWordState) := by
    have hraw : ComputableInPolyTime
        (fun p : SimCtx × (ℕ × RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor) =>
          let r := p.1.state.sub.stepRouted p.1.param.corrupted
            (p.1.capVal + p.1.param.secParam) p.2.1 p.2.2
          (r.1, { p.1.state with sub := r.2 }))
        (encProd encSimCtx (encProd encNat fotFixedLenIdealNetPort.query))
        (encProd fotFixedLenIdealNetPort.reply encHComSimWordState) := by
      realize_ppt
    exact hinr.comp hraw
  have hSampLow : IsOraclePPTOn (Operation := Unit)
      (encProd encSimCtx (encProd encNat fotFixedLenIdealNetPort.query))
      (encProd hComCompNetPort.reply encHComSimWordState)
      (fun p => low p.1.param.replyBound
        ((fun r => ((.inr r.1 : HComCompNetR), r.2)) <$>
          ProbOracleComp.sample (p.1.state.subCorruptVerifier p.1.capVal p.1.param.secParam
            p.2.1 p.2.2))) :=
    (hComIdealNetPort.lowerWith_sample
      (lim := fun p : SimCtx × (ℕ × RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor) =>
        p.1.param.replyBound) hSamp).of_eq fun p => by
      dsimp only
      rw [← ProbOracleComp.sample_map]
  exact hComIdealNetPort.lowerWith_cond
    (c := fun p : SimCtx × (ℕ × RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor) =>
      (0 : Fin 2) ∉ p.1.param.corrupted && (1 : Fin 2) ∈ p.1.param.corrupted)
    (by realize_ppt) hSampLow (WordPort.lowerWith_pure hComIdealNetPort hrouted)

private theorem oppt_hComCompNetQ :
    IsOraclePPTOn (Operation := Unit) (encProd encSimCtx hComCompNetPort.query)
      (encProd hComCompNetPort.reply encHComSimWordState)
      (fun p => low p.1.param.replyBound
        (match p.2 with
        | .outer nq => (fun r => ((.inl r.1 : HComCompNetR), r.2)) <$>
            p.1.state.netHandle p.1.capVal p.1.param.secParam p.1.param.corrupted nq
        | .sub sid rq =>
          if (0 : Fin 2) ∉ p.1.param.corrupted && (1 : Fin 2) ∈ p.1.param.corrupted then
            (fun r => ((.inr r.1 : HComCompNetR), r.2)) <$>
              ProbOracleComp.sample (p.1.state.subCorruptVerifier p.1.capVal p.1.param.secParam
                sid rq)
          else
            let r := p.1.state.sub.stepRouted p.1.param.corrupted
              (p.1.capVal + p.1.param.secParam) sid rq
            pure ((.inr r.1 : HComCompNetR), { p.1.state with sub := r.2 }))) := by
  let splitQ : HComCompNetQ ≃ HComNetQ ⊕ (ℕ × RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor) :=
    { toFun := DynNetQ.split
      invFun | .inl q => .outer q | .inr (sid, q) => .sub sid q
      left_inv | .outer _ => rfl | .sub _ _ => rfl
      right_inv | .inl _ => rfl | .inr (_, _) => rfl }
  have hinl : ComputableInPolyTime
      (fun r : HComNetR × HComSimWordState => ((.inl r.1 : HComCompNetR), r.2))
      (encProd hComNetPort.reply encHComSimWordState)
      (encProd hComCompNetPort.reply encHComSimWordState) :=
    ((ComputableInPolyTime.sumInl hComNetPort.reply fotFixedLenIdealNetPort.reply).comp
      (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)
  have hOut : IsOraclePPTOn (encProd encSimCtx hComNetPort.query)
      (encProd hComCompNetPort.reply encHComSimWordState)
      (fun p => low p.1.param.replyBound
        ((fun r => ((.inl r.1 : HComCompNetR), r.2)) <$>
          p.1.state.netHandle p.1.capVal p.1.param.secParam p.1.param.corrupted p.2)) :=
    (oppt_netHandle.map hinl).of_eq fun _ => by
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_map]
      rfl
  have hSplitQ : ComputableInPolyTime splitQ hComCompNetPort.query
      (encSum hComNetPort.query (encProd encNat fotFixedLenIdealNetPort.query)) := by
    unfold hComCompNetPort WordPort.dynNet WordPort.ofEquiv WordPort.ofDecoder
    exact ComputableInPolyTime.of_eq fun q => by cases q <;> rfl
  exact IsOraclePPTOn.transport_snd splitQ hSplitQ
    (IsOraclePPTOn.of_sum_snd hOut oppt_hComCompNetQ_sub)

private def hComCompArm (p : SimCtx × HComCompNetQ) :
    ProbOracleComp HComIdealNetSpec (HComCompNetR × HComSimWordState) :=
  match p.2 with
  | .outer nq => (fun r => ((.inl r.1 : HComCompNetR), r.2)) <$>
      p.1.state.netHandle p.1.capVal p.1.param.secParam p.1.param.corrupted nq
  | .sub sid rq =>
    if (0 : Fin 2) ∉ p.1.param.corrupted && (1 : Fin 2) ∈ p.1.param.corrupted then
      (fun r => ((.inr r.1 : HComCompNetR), r.2)) <$>
        ProbOracleComp.sample (p.1.state.subCorruptVerifier p.1.capVal p.1.param.secParam sid rq)
    else
      let r := p.1.state.sub.stepRouted p.1.param.corrupted (p.1.capVal + p.1.param.secParam) sid
        rq
      pure ((.inr r.1 : HComCompNetR), { p.1.state with sub := r.2 })

/-- Lowered word-activation strict oracle-PPT certificate for `hComSim0Word cap` over
`hComIdealNetPort` and `hComRealNetPort`, for any capacity schedule `cap` computable in polynomial
time from unary `κ` to unary `cap κ`. -/
theorem isOraclePPTOn_hComSim0Word_wordHandle {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    IsOraclePPTOn (encHandlerCall (encPPTParam 2)
        (encFinite (WordInterface.net hComRealNetPort).Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (hComSim0Word cap) (WordInterface.net hComIdealNetPort)
        (WordInterface.net hComRealNetPort) (fun _ _ => WordCodec.ofDecoder hComSimWordStateDecoder)
        x.1 x.2.1 x.2.2) := by
  have hprep : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
        (SimCtx.mk x.1 (cap x.1.secParam) (hComSimWordStateDecoder.decode x.2.2),
          hComRealNetPort.queryDecoder.decode x.2.1.2))
      (encHandlerCall (encPPTParam 2) (encFinite (WordInterface.net hComRealNetPort).Channel)
        encBits)
      (encProd encSimCtx hComRealNetPort.query) := by
    have hs := hComSimWordStateDecoder.computableInPolyTime
    have hq := hComRealNetPort.queryDecoder.computableInPolyTime
    realize_ppt
  have hinr : ComputableInPolyTime
      (fun r : HComCompNetR × HComSimWordState =>
        ((.inr r.1 : RoutedNetR HComOutput HComCompNetR), r.2))
      (encProd hComCompNetPort.reply encHComSimWordState)
      (encProd hComRealNetPort.reply encHComSimWordState) :=
    ((ComputableInPolyTime.sumInr _ _).comp (.fst _ _)).prod (.snd _ _)
  have hInl : IsOraclePPTOn (encProd encSimCtx hcomPartyPort.query)
      (encProd hComRealNetPort.reply encHComSimWordState)
      (fun p => low p.1.param.replyBound
        (pure ((.inl none : RoutedNetR HComOutput HComCompNetR), p.1.state))) :=
    WordPort.lowerWith_pure hComIdealNetPort
      (((ComputableInPolyTime.sumInl hcomPartyPort.reply hComCompNetPort.reply).comp
        (ComputableInPolyTime.const (none : Option HComOutput))).prod (by realize_ppt))
  have hInr : IsOraclePPTOn (encProd encSimCtx hComCompNetPort.query)
      (encProd hComRealNetPort.reply encHComSimWordState)
      (fun p => low p.1.param.replyBound
        ((fun r => ((.inr r.1 : RoutedNetR HComOutput HComCompNetR), r.2)) <$>
          hComCompArm p)) :=
    (oppt_hComCompNetQ.map hinr).of_eq fun _ => by
      simp only [hComCompArm, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map]
      rfl
  have hFull : IsOraclePPTOn (encProd encSimCtx hComRealNetPort.query)
      (encProd hComRealNetPort.reply encHComSimWordState)
      (fun p => low p.1.param.replyBound (match p.2 with
        | .inl _ => pure ((.inl none : RoutedNetR HComOutput HComCompNetR), p.1.state)
        | .inr c => (fun r => (.inr r.1, r.2)) <$> hComCompArm (p.1, c))) :=
    (IsOraclePPTOn.sumElimSnd hInl hInr).of_eq fun p => by cases p.2 <;> rfl
  exact ((hFull.preprocess hprep).map
    ((ComputableInPolyTime.fst _ _).encoding_comp.prod
      (ComputableInPolyTime.snd _ _).encoding_comp)).of_eq fun x => by
    simp only [wordHandle, ProbOracleComp.lowerWith, idealIf, WordInterface.net,
      hComSim0Word, hComCompArm, StateT.run]
    cases hComRealNetPort.queryDecoder.decode x.2.1.2 with
    | inl _ => rfl
    | inr b =>
      cases b with
      | outer _ =>
        simp only [Functor.map_map]
        rfl
      | sub _ _ =>
        dsimp only
        split_ifs
        · simp only [Functor.map_map]
          rfl
        · simp only [map_pure]
          rfl

end HComWordInternal

private example :
    IsOraclePPTOn (encHandlerCall (encPPTParam 2)
        (encFinite (WordInterface.net hComRealNetPort).Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (hComSim0Word fun κ => κ) (WordInterface.net hComIdealNetPort)
        (WordInterface.net hComRealNetPort) (fun _ _ => WordCodec.ofDecoder hComSimWordStateDecoder)
        x.1 x.2.1 x.2.2) :=
  HComWordInternal.isOraclePPTOn_hComSim0Word_wordHandle ComputableInPolyTime.id'

end Cslib.Crypto.Protocols.UC

end
