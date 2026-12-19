/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.CloseTo.UntilBad
public import CslibFrontier.Languages.Probabilistic.Notation
public import CslibFrontier.Tactic.GameHop.Common
import CslibFrontier.Probability.PMF.Event

/-!
# Tactic for identical-until-bad cryptographic game hops

Two cryptographic games that run the same program against stateful oracle handlers agreeing until a
bad state (or couple a shared first-stage distribution outside a bad event) have distinguishing
advantage bounded by the probability of the bad event ([BonehShoup2023], Theorem 4.7).

## Main definitions

* `until_bad`: discharge or reduce identical-until-bad game hops on `Game.advantage`,
  `(Game.advantage : ℝ)`, `Encryption.advantage`, `Experiment.advantage`, `Game.succProbability`,
  and `CloseTo` goals.

## Main results

* `Cslib.Crypto.Game.coe_advantage_bind_le_of_eq_on`: real-valued mixture until-bad bridge from
  `Cslib.Interactive.CloseTo.bind_of_eq_on`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Theorem 4.7.
-/

public section

namespace Cslib.Crypto.Game

open Probability
open scoped ENNReal NNReal

/-- Real-valued mixture until-bad bound: two game families agreeing on `μ.support` outside `bad`
have distinguishing advantage at most `(μ.toOuterMeasure bad).toReal`. -/
theorem coe_advantage_bind_le_of_eq_on {α : Type} (μ : PMF α) (f g : α → Game) (bad : Set α)
    {B : ℝ} (hagree : ∀ a ∈ μ.support, a ∉ bad → f a = g a)
    (hB : (μ.toOuterMeasure bad).toReal ≤ B) :
    (advantage (μ.bind f) (μ.bind g) : ℝ) ≤ B := by
  have hadv : (advantage (μ.bind f) (μ.bind g) : ℝ≥0∞) ≤ μ.toOuterMeasure bad :=
    closeTo_iff_coe_advantage_le.mp (Interactive.CloseTo.bind_of_eq_on μ f g bad hagree)
  have htoReal := ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top μ bad) hadv
  rw [ENNReal.coe_toReal] at htoReal
  exact htoReal.trans hB

end Cslib.Crypto.Game

namespace Cslib.Tactic.GameHop.UntilBad

open Lean Meta Elab Tactic
open Cslib.Crypto Cslib.Probability
open Cslib.Tactic.BindChain Cslib.Tactic.GameHop.Common

private structure StatefulRun where
  isProb : Bool
  stateTy : Expr
  handler : Expr
  program : Expr
  init : Expr

private meta def matchStatefulRun? (e : Expr) : MetaM (Option StatefulRun) := do
  let e ← stripSpineLetsM e
  if e.isAppOfArity ``StateT.run 5 then
    let a := e.getAppArgs; let act := (← stripSpineLetsM a[3]!).cleanupAnnotations
    if a[1]!.cleanupAnnotations.isConstOf ``PMF && act.isAppOfArity ``OracleComp.interpret 7 then
      let ia := act.getAppArgs
      return some {
        isProb := false, stateTy := a[0]!, handler := ia[5]!, program := ia[6]!, init := a[4]!
      }
  if e.isAppOfArity ``ProbOracleComp.runWith 7 then
    let a := e.getAppArgs
    return some {
      isProb := true, stateTy := a[2]!, handler := a[4]!, program := a[5]!, init := a[6]!
    }
  return none

private meta def matchMeasureEvent? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let e0 := e.cleanupAnnotations
  let mass :=
    if e0.isAppOfArity ``ENNReal.toReal 1 then e0.getAppArgs[0]!.cleanupAnnotations else e0
  if mass.isAppOfArity ``DFunLike.coe 6 then
    let a := mass.getAppArgs; let om := a[4]!.cleanupAnnotations
    if om.isAppOfArity ``PMF.toOuterMeasure 2 then return some (om.getAppArgs[1]!, a[5]!)
  return none

private meta def extractStatePred? (σ setExpr : Expr) : MetaM (Option Expr) := do
  let s0 := (← whnfR setExpr).cleanupAnnotations
  let s := if s0.isAppOfArity ``Set.ofPred 2 then s0.getAppArgs[1]!.cleanupAnnotations else s0
  let .lam xName xTy body _ := s | return none
  let xTyW ← whnfR xTy
  if !xTyW.isAppOfArity ``Prod 2 then return none
  unless ← defEqInst xTyW.getAppArgs[1]! σ do return none
  withLocalDeclD xName xTy fun x => do
    let b := body.instantiate1 x; let sndApp ← mkAppM ``Prod.snd #[x]
    withLocalDeclD `s σ fun sVar => do
      let r1 := (← Meta.kabstract b (mkProj ``Prod 1 x)).instantiate1 sVar
      let replaced := (← Meta.kabstract r1 sndApp).instantiate1 sVar
      if replaced.containsFVar x.fvarId! then return none
      return some (← mkLambdaFVars #[sVar] replaced)

private meta def matchIdenticalUntilBadProof? (isProb : Bool) (h₁ h₂ uExpr uTy : Expr) :
    MetaM (Option (Expr × Bool × Expr)) := do
  let tryPair (f1 f2 bad : Expr) (lift drop : Bool) : MetaM (Option (Expr × Bool × Expr)) := do
    let adapt (e : Expr) :=
      if lift then mkAppM ``OracleComp.IdenticalUntilBad.probOracleComp #[e]
      else if drop then mkAppM ``ProbOracleComp.IdenticalUntilBad.toOracleComp #[e]
      else pure e
    for (a1, a2, fl) in [(h₁, h₂, false), (h₂, h₁, true)] do
      let saved ← saveState
      if (← withReducibleAndInstances (isDefEq f1 a1)) &&
          (← withReducibleAndInstances (isDefEq f2 a2)) then
        let pf ← instantiateMVars (← adapt uExpr); let b ← instantiateMVars bad
        if !pf.hasExprMVar && !b.hasExprMVar then return some (b, fl, pf)
      saved.restore
    return none
  -- Check `ProbOracleComp.IdenticalUntilBad` BEFORE `whnfR` (it is a reducible `abbrev`).
  let raw := uTy.cleanupAnnotations
  if raw.isAppOfArity ``ProbOracleComp.IdenticalUntilBad 6 then
    let a := raw.getAppArgs
    if let some hit ← tryPair a[3]! a[4]! a[5]! false (!isProb) then return some hit
  let tc := (← whnfR uTy).cleanupAnnotations
  if tc.isAppOfArity ``OracleComp.IdenticalUntilBad 6 then
    let a := tc.getAppArgs; return ← tryPair a[3]! a[4]! a[5]! isProb false
  if tc.isAppOfArity ``ProbOracleComp.IdenticalUntilBad 6 then
    let a := tc.getAppArgs; return ← tryPair a[3]! a[4]! a[5]! false (!isProb)
  return none

private meta def tryAutoCloseBadBound (boundGoal : MVarId) : TacticM Bool := do
  if ← tryAutoCloseBound boundGoal then return true
  let saved ← saveState
  try
    Term.withoutErrToSorry do
      setGoals [boundGoal]
      evalTactic (← `(tactic|
        (try simp only [Game.coe_succProbability, ← PMF.monad_map_eq_map,
           Cslib.Probability.PMF.probability_map_decide_mem, Set.mem_ofPred_eq]);
        first | exact le_rfl | ring1 | (push_cast; ring1)))
      unless (← getUnsolvedGoals).isEmpty do failure
    return true
  catch _ => saved.restore; return false

private inductive StatefulWrap | direct | map (fn : Expr) | bind (next : Expr)

private meta def tryStatefulUntilBad? (goal : MVarId) (info : ParsedGoal)
    (badStx? : Option Syntax) (usingStxs : Array Syntax) (peeledVars : Array Expr) :
    TacticM (Option (List MVarId)) := goal.withContext do
  let bound ← info.bound!
  let (rL, rR, wrap) ← do
    if info.lhs.isAppOfArity ``PMF.bind 4 && info.rhs.isAppOfArity ``PMF.bind 4 then
      let lA := info.lhs.getAppArgs; let rA := info.rhs.getAppArgs
      unless ← defEqInst lA[3]! rA[3]! do return none
      let (some rL, some rR) := (← matchStatefulRun? lA[2]!, ← matchStatefulRun? rA[2]!)
        | return none
      pure (rL, rR, StatefulWrap.bind lA[3]!)
    else if let .closeTo _ := info.mode then
      if info.lhs.isAppOfArity ``PMF.map 4 && info.rhs.isAppOfArity ``PMF.map 4 then
        let lA := info.lhs.getAppArgs; let rA := info.rhs.getAppArgs
        unless ← defEqInst lA[2]! rA[2]! do return none
        let (some rL, some rR) := (← matchStatefulRun? lA[3]!, ← matchStatefulRun? rA[3]!)
          | return none
        pure (rL, rR, StatefulWrap.map lA[2]!)
      else
        let (some rL, some rR) := (← matchStatefulRun? info.lhs, ← matchStatefulRun? info.rhs)
          | return none
        pure (rL, rR, StatefulWrap.direct)
    else return none
  unless rL.isProb == rR.isProb && (← defEqInst rL.program rR.program) &&
      (← defEqInst rL.init rR.init) do return none
  let (isProb, h₁, h₂, prog, init, σ) := (rL.isProb, rL.handler, rR.handler, rL.program, rL.init,
    rL.stateTy)
  -- Require explicit `bad` to elaborate at `σ → Prop`; never silently fall back on mismatch.
  let explicitBad? ← match badStx? with
    | some stx => tryElabExpected? stx (← mkArrow σ (mkSort .zero))
    | none => pure none
  if badStx?.isSome && explicitBad?.isNone then return none
  let mut iubProof? : Option (Expr × Bool × Expr × Nat) := none
  for idx in [0:usingStxs.size] do
    if iubProof?.isSome then break
    let hit? ← runCleanProbe?
      (fun (b, _, pf) => pure (!pf.hasSorry && !pf.hasExprMVar && !b.hasExprMVar)) do
        let uE ← instantiateMVars (← Term.elabTerm usingStxs[idx]! none)
        Term.synthesizeSyntheticMVarsNoPostponing
        let uE ← instantiateMVars uE; let uTy ← instantiateMVars (← inferType uE)
        if let some hit ← matchIdenticalUntilBadProof? isProb h₁ h₂ uE uTy then return hit
        if !peeledVars.isEmpty then
          let cur ← applyToPeeledVars uE peeledVars
          let curTy ← instantiateMVars (← inferType cur)
          if let some hit ← matchIdenticalUntilBadProof? isProb h₁ h₂ cur curTy then return hit
        failure
    if let some (b, fl, pf) := hit? then iubProof? := some (b, fl, pf, idx)
  let boundBad? : Option (Expr × Bool) ← do
    let some (μB, setB) ← matchMeasureEvent? bound | pure none
    let some badPred ← extractStatePred? σ setB | pure none
    let some rB ← matchStatefulRun? μB | pure none
    if rB.isProb != isProb then pure none
    else if ← defEqInst rB.handler h₂ then pure (some (badPred, true))
    else if ← defEqInst rB.handler h₁ then pure (some (badPred, false))
    else pure none
  let alignIub (pf : Expr) (fl bFl : Bool) : MetaM Expr :=
    if bFl == fl then pure pf
    else mkAppM (if isProb then ``ProbOracleComp.IdenticalUntilBad.symm
      else ``OracleComp.IdenticalUntilBad.symm) #[pf]
  let (badPred, wantFlip, iubPrf?, usedIdx?) ← match explicitBad?, iubProof?, boundBad? with
    | some bE, some (bU, fl, pf, idx), some (_, bFl) =>
      if ← defEqInst bE bU then pure (bE, bFl, some (← alignIub pf fl bFl), some idx)
      else pure (bE, bFl, none, none)
    | some bE, some (bU, fl, pf, idx), none =>
      if ← defEqInst bE bU then pure (bE, fl, some pf, some idx) else pure (bE, false, none, none)
    | some bE, none, some (_, bFl) => pure (bE, bFl, none, none)
    | some bE, none, none => pure (bE, false, none, none)
    | none, some (bE, fl, pf, idx), some (_, bFl) =>
      pure (bE, bFl, some (← alignIub pf fl bFl), some idx)
    | none, some (bE, fl, pf, idx), none => pure (bE, fl, some pf, some idx)
    | none, none, some (bE, bFl) => pure (bE, bFl, none, none)
    | none, none, none =>
      throwError "until_bad: could not infer the bad-state predicate `bad : {σ} → Prop`; \
        supply it via `until_bad bad` or pass an `IdenticalUntilBad` proof via `until_bad using h`"
  let saved ← saveState
  let (curGoal, curInfo) ← if wantFlip then flipGoal goal info else pure (goal, info)
  let (fFirst, fSecond) := if wantFlip then (h₂, h₁) else (h₁, h₂)
  curGoal.withContext do
    let mut openGoals : List MVarId := []
    let iubTerm ← match iubPrf? with
      | some pf => pure pf
      | none =>
        let m ← mkFreshExprSyntheticOpaqueMVar
          (← mkAppM ``OracleComp.IdenticalUntilBad #[fFirst, fSecond, badPred]) `until_bad
        openGoals := [m.mvarId!]
        if isProb then mkAppM ``OracleComp.IdenticalUntilBad.probOracleComp #[m] else pure m
    let curBound ← curInfo.bound!
    let (basePrf, hBTy) ← match curInfo.mode, wrap with
      | .advReal, .bind next | .advNNReal, .bind next => do
        let lem := if isProb then ``ProbOracleComp.IdenticalUntilBad.advantage_le
          else ``OracleComp.IdenticalUntilBad.advantage_le
        let hAdv ← mkAppM lem #[iubTerm, prog, init, next]
        let rhsB := match curInfo.mode with
          | .advNNReal => mkApp (mkConst ``NNReal.toReal) curBound | _ => curBound
        pure (hAdv, ← mkAppM ``LE.le #[(← inferType hAdv).getAppArgs[3]!, rhsB])
      | .closeTo _, _ => do
        let runLem := if isProb then ``ProbOracleComp.IdenticalUntilBad.closeTo_run
          else ``OracleComp.IdenticalUntilBad.closeTo_run
        let bindLem := if isProb then ``ProbOracleComp.IdenticalUntilBad.closeTo_bind
          else ``OracleComp.IdenticalUntilBad.closeTo_bind
        let hCt ← match wrap with
          | .direct => mkAppM runLem #[iubTerm, prog, init]
          | .map fn => mkAppM ``CloseTo.map #[← mkAppM runLem #[iubTerm, prog, init], fn]
          | .bind next => mkAppM bindLem #[iubTerm, prog, init, next]
        pure (hCt, ← mkAppM ``LE.le #[(← inferType hCt).getAppArgs[3]!, curBound])
      | _, _ => saved.restore; return none
    let hBM ← mkFreshExprSyntheticOpaqueMVar hBTy `hbad
    let fullPrf ← match curInfo.mode with
      | .advReal => mkAppM ``le_trans #[basePrf, hBM]
      | .advNNReal =>
        let hIff ← mkAppOptM ``NNReal.coe_le_coe
          #[some (← mkAppM ``Game.advantage #[curInfo.lhs, curInfo.rhs]), some curBound]
        mkAppM ``Iff.mp #[hIff, ← mkAppM ``le_trans #[basePrf, hBM]]
      | .closeTo _ => mkAppM ``CloseTo.mono #[basePrf, hBM]
      | .eqPMF _ => saved.restore; return none
    unless ← isDefEq (← inferType fullPrf) (← curGoal.getType) do saved.restore; return none
    curGoal.assign fullPrf
    let mut remUsing : Array Syntax := #[]
    for idx in [0:usingStxs.size] do
      if usedIdx? != some idx then remUsing := remUsing.push usingStxs[idx]!
    if !(← tryAutoCloseBadBound hBM.mvarId!) then
      openGoals := openGoals ++
        [← hBM.mvarId!.replaceTargetDefEq (← instantiateMVars (← hBM.mvarId!.getType))]
    return some (← dischargeWithUsing openGoals remUsing peeledVars)

private meta def tryMixtureUntilBad? (goal : MVarId) (info : ParsedGoal)
    (badStx? : Option Syntax) (usingStxs : Array Syntax) (peeledVars : Array Expr) :
    TacticM (Option (List MVarId)) := goal.withContext do
  let bound ← info.bound!
  if !info.lhs.isAppOfArity ``PMF.bind 4 || !info.rhs.isAppOfArity ``PMF.bind 4 then return none
  let lA := info.lhs.getAppArgs; let rA := info.rhs.getAppArgs
  let (α, μL, f, g) := (lA[0]!, lA[2]!, lA[3]!, rA[3]!)
  unless ← defEqInst μL rA[2]! do return none
  let explicitBad? ← match badStx? with
    | some stx =>
      match ← tryElabExpected? stx (← mkAppM ``Set #[α]) with
      | some b => pure (some b)
      | none =>
        match ← tryElabExpected? stx (← mkArrow α (mkConst ``Bool)) with
        | some bp =>
          let pred ← withLocalDeclD `a α fun a => do
            mkLambdaFVars #[a] (← mkEq (mkApp bp a) (mkConst ``Bool.true))
          pure (some (← mkAppM ``Set.ofPred #[pred]))
        | none => pure none
    | none => pure none
  -- Never silently fall back when an explicit `bad` argument fails to elaborate at this stage.
  if badStx?.isSome && explicitBad?.isNone then return none
  let boundBad? ← do
    if let some (μB, setB) ← matchMeasureEvent? bound then
      pure (if ← defEqInst μB μL then some setB else none)
    else pure none
  let mut usingAgree? : Option (Expr × Bool × Expr × Nat) := none
  for idx in [0:usingStxs.size] do
    if usingAgree?.isSome then break
    if let some (uE, uTy) ← tryElabStandalone? usingStxs[idx]! then
      let found? ← withNewMCtxDepth do
        let .forallE na da ba _ := (← whnfR uTy).cleanupAnnotations | return none
        if !(← defEqInst da α) then return none
        withLocalDeclD na da fun a => do
          let .forallE _ _ b2 _ := (← whnfR (ba.instantiate1 a)).cleanupAnnotations | return none
          let .forallE _ hNotBad b3 _ := (← whnfR b2).cleanupAnnotations | return none
          let hnb := hNotBad.cleanupAnnotations
          if !hnb.isAppOfArity ``Not 1 then return none
          let memE := hnb.getAppArgs[0]!.cleanupAnnotations
          if !memE.isAppOfArity ``Membership.mem 5 then return none
          unless ← defEqInst memE.getAppArgs[4]! a do return none
          let setB := memE.getAppArgs[3]!
          if setB.containsFVar a.fvarId! then return none
          let some (_, eL, eR) := b3.cleanupAnnotations.eq? | return none
          if (← defEqInst eL (f.beta #[a])) && (← defEqInst eR (g.beta #[a])) then
            return some (setB, false)
          if (← defEqInst eL (g.beta #[a])) && (← defEqInst eR (f.beta #[a])) then
            return some (setB, true)
          return none
      if let some (sB, fl) := found? then usingAgree? := some (sB, fl, uE, idx)
  let (badSet, wantFlip, agreePrf?, usedIdx?) ← match explicitBad?, usingAgree?, boundBad? with
    | some b, some (bU, fl, pf, idx), _ =>
      if ← defEqInst b bU then pure (b, fl, some pf, some idx) else pure (b, false, none, none)
    | some b, none, _ => pure (b, false, none, none)
    | none, some (b, fl, pf, idx), _ => pure (b, fl, some pf, some idx)
    | none, none, some b => pure (b, false, none, none)
    | none, none, none => return none
  let saved ← saveState
  let (curGoal, curInfo) ← if wantFlip then flipGoal goal info else pure (goal, info)
  let (f', g') := if wantFlip then (g, f) else (f, g)
  curGoal.withContext do
    let curBound ← curInfo.bound!
    let mkAgreeM : MetaM Expr := do
      let ty ← withLocalDeclD `a α fun a => do
        withLocalDeclD `ha (← mkAppM ``Membership.mem #[← mkAppM ``PMF.support #[μL], a]) fun ha =>
          do
            withLocalDeclD `hgood (← mkAppM ``Not #[← mkAppM ``Membership.mem #[badSet, a]])
              fun hg => do mkForallFVars #[a, ha, hg] (← mkEq (f'.beta #[a]) (g'.beta #[a]))
      mkFreshExprSyntheticOpaqueMVar ty `hagree
    let (fullPrf, agreeM, hBM) ← match curInfo.mode with
      | .advReal => do
        let base := mkAppN (mkConst ``Game.coe_advantage_bind_le_of_eq_on)
          #[α, μL, f', g', badSet, curBound]
        let (mvars, _, _) ← forallMetaTelescope (← inferType base)
        pure (mkAppN base mvars, mvars[0]!, mvars[1]!)
      | .advNNReal | .closeTo _ => do
        let agreeM ← mkAgreeM
        let hCt ← mkAppM ``Cslib.Interactive.CloseTo.bind_of_eq_on #[μL, f', g', badSet, agreeM]
        let rhsB ← match curInfo.mode with
          | .advNNReal => mkAppM ``ENNReal.ofNNReal #[curBound] | _ => pure curBound
        let hBM ← mkFreshExprSyntheticOpaqueMVar
          (← mkAppM ``LE.le #[(← inferType hCt).getAppArgs[3]!, rhsB]) `hbad
        let hMono ← mkAppM ``CloseTo.mono #[hCt, hBM]
        let prf ← match curInfo.mode with
          | .advNNReal =>
            let hIff ← mkAppOptM ``Game.closeTo_iff_advantage_le
              #[some curInfo.lhs, some curInfo.rhs, some curBound]
            mkAppM ``Iff.mp #[hIff, hMono]
          | _ => pure hMono
        pure (prf, agreeM, hBM)
      | .eqPMF _ => saved.restore; return none
    unless ← isDefEq (← inferType fullPrf) (← curGoal.getType) do saved.restore; return none
    curGoal.assign fullPrf
    let mut openGoals : List MVarId := []
    match agreePrf? with
    | some pf =>
      if ← withNewMCtxDepth (isDefEq (← inferType pf) (← agreeM.mvarId!.getType)) then
        agreeM.mvarId!.assign pf
      else openGoals := [agreeM.mvarId!]
    | none => openGoals := [agreeM.mvarId!]
    let mut remUsing : Array Syntax := #[]
    for idx in [0:usingStxs.size] do
      if usedIdx? != some idx then remUsing := remUsing.push usingStxs[idx]!
    if !(← tryAutoCloseBadBound hBM.mvarId!) then
      openGoals := openGoals ++
        [← hBM.mvarId!.replaceTargetDefEq (← instantiateMVars (← hBM.mvarId!.getType))]
    return some (← dischargeWithUsing openGoals remUsing peeledVars)

/-- Reduce or discharge an identical-until-bad cryptographic game hop on a `Game.advantage`,
`(Game.advantage : ℝ)`, `Encryption.advantage`, `Experiment.advantage`, `Game.succProbability`, or
`CloseTo` goal ([BonehShoup2023], Theorem 4.7). -/
syntax (name := untilBad) "until_bad" (ppSpace colGt term)? : tactic

@[tactic_alt untilBad]
syntax (name := untilBadUsing) "until_bad" (ppSpace colGt term)?
  " using " gameHopUsingArg : tactic

private meta def runUntilBad (badStx? : Option Syntax)
    (usingStx? : Option (TSyntax ``gameHopUsingArg)) : TacticM Unit := withMainContext do
  let origGoals ← getUnsolvedGoals; let mainGoal ← getMainGoal
  let usingStxs ← extractUsingArray usingStx?
  let saved ← saveState
  let (curGoal0, curInfo0) ← prepareGoal "until_bad" mainGoal
  let mut curGoal := curGoal0; let mut curInfo := curInfo0
  let mut peeledVars : Array Expr := #[]; let mut matched? : Option (List MVarId) := none
  let tryOnce (g : MVarId) (i : ParsedGoal) (pv : Array Expr) := do
    if let some r ← tryStatefulUntilBad? g i badStx? usingStxs pv then return some r
    tryMixtureUntilBad? g i badStx? usingStxs pv
  for _ in [0:16] do
    if let some r ← tryOnce curGoal curInfo peeledVars then matched? := some r; break
    let (gN, iN) ← normalizeGoalHeads curGoal curInfo
    if gN != curGoal then
      curGoal := gN; curInfo := iN
      if let some r ← tryOnce curGoal curInfo peeledVars then matched? := some r; break
    match ← peelOneSharedBind? curGoal curInfo with
    | some (gNext, iNext, xV, mV) =>
      curGoal := gNext; curInfo := iNext; peeledVars := peeledVars.push xV |>.push mV
    | none => break
  match matched? with
  | some newGoals => setGoals (newGoals ++ origGoals.drop 1)
  | none =>
    saved.restore
    throwError "until_bad: could not align an identical-until-bad hop in goal\
      {indentExpr (← instantiateMVars (← mainGoal.getType))}\n\
      Expected stateful `OracleComp.interpret` / `ProbOracleComp.runWith` runs or a `PMF.bind` \
      mixture with a bad event `bad`."

elab_rules : tactic
  | `(tactic| until_bad $[$badStx?]?) => runUntilBad (badStx?.map (·.raw)) none
  | `(tactic| until_bad $[$badStx?]? using $uStx) =>
    runUntilBad (badStx?.map (·.raw)) (some uStx)

end Cslib.Tactic.GameHop.UntilBad

end
