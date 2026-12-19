/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.CloseTo.RandomOracle
public import CslibFrontier.Languages.Probabilistic.RandomOracle.AnswerList
public import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
public import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
public import CslibFrontier.Tactic.GameHop.Common

/-!
# Tactic for lazy random-oracle commutation and reprogramming hops

Discharges exact lazy-RO equalities (`RandomOracle.answer_comm`, `answer_bind_comm`,
`answerList_bind_answer`, `answer_update_of_ne`, `runWith_memoize_discard_prog`, eager/lazy
equivalences) and bounded-hit reprogramming hops (`closeTo_runWith_answer_of_hit_le` and adaptive
`lazyProgramHandler` vs. `overwriteProgramHandler` programming) ([BonehShoup2023], Theorem 4.7).

## Main definitions

* `ro_reprogram`: commute or reprogram lazy random-oracle queries across exact equality and
  bounded-hit advantage/`CloseTo` goals.

## Main results

* `Cslib.RandomOracle.answer_bind_comm`: continuation-form lazy `RandomOracle.answer` commutation.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Theorem 4.7, Section 19.6.1, and Section 20.3.5.
-/

public section

namespace Cslib.RandomOracle

open Probability

universe u

/-- Commute two consecutive lazy `RandomOracle.answer` calls before any continuation `k`. -/
theorem answer_bind_comm {Query : Type u} {Response : Query → Type u} {β : Type u}
    [DecidableEq Query] (dist : (q : Query) → PMF (Response q))
    (q₁ q₂ : Query) (cache : Cache Response)
    (k : Response q₁ → Response q₂ → Cache Response → PMF β) :
    ((answer dist q₁ cache).bind fun p₁ =>
      (answer dist q₂ p₁.2).bind fun p₂ => k p₁.1 p₂.1 p₂.2) =
    ((answer dist q₂ cache).bind fun p₂ =>
      (answer dist q₁ p₂.2).bind fun p₁ => k p₁.1 p₂.1 p₁.2) := by
  have h := congrArg (PMF.bind · fun ⟨⟨v₁, v₂⟩, c⟩ => k v₁ v₂ c) (answer_comm dist q₁ q₂ cache)
  simpa only [pmf_norm] using h

end Cslib.RandomOracle

namespace Cslib.Tactic.GameHop.ROReprogram

open Lean Meta Elab Tactic
open Cslib.Crypto Cslib.Probability Cslib.RandomOracle
open Cslib.Tactic.GameHop.Common

private meta def tryAutoCloseROSide (g : MVarId) : TacticM Bool := do
  if ← tryAutoCloseBound g then return true
  let saved ← saveState
  try
    Term.withoutErrToSorry do
      setGoals [g]
      evalTactic (← `(tactic|
        (try simp only [List.length_nil, zero_add, add_zero, Nat.mul_zero, Nat.zero_mul,
           div_eq_mul_inv, Nat.cast_mul, mul_div_assoc, ENNReal.coe_mul, ENNReal.coe_natCast]);
        first | exact le_rfl | (apply le_of_eq; first | ring1 | (push_cast; ring1) | ac_rfl)))
      unless (← getUnsolvedGoals).isEmpty do failure
    return true
  catch _ => saved.restore; return false

private meta def finishSubgoals (goals : List MVarId) (usingStxs : Array Syntax)
    (peeledVars : Array Expr) : TacticM (List MVarId) := do
  let rem ← dischargeWithUsing goals usingStxs peeledVars
  let mut out : List MVarId := []
  for g in rem do
    let g' ← g.withContext do g.replaceTargetDefEq (← instantiateMVars (← g.getType))
    if !(← tryAutoCloseROSide g') then out := out ++ [g']
  return out

/-- Try applying candidate lemma `lemName` (directly or after flipping) to `goal`. When
`extraArg?` is supplied, require that it binds cleanly to an unassigned data metavariable. -/
private meta def tryApplyCandidate? (goal : MVarId) (info : ParsedGoal) (lemName : Name)
    (extraArg? : Option Syntax) (usingStxs : Array Syntax) (peeledVars : Array Expr)
    (wrapMono : Bool) : TacticM (Option (List MVarId)) := do
  for doFlip in [false, true] do
    let saved ← saveState; let savedMsgs ← Core.getMessageLog; Core.resetMessageLog
    try
      let (curGoal, _) ← if doFlip then flipGoal goal info else pure (goal, info)
      let res ← curGoal.withContext do
        let lemConst ← mkConstWithFreshMVarLevels lemName
        let (mvars, bis, concl) ← forallMetaTelescope (← inferType lemConst)
        let applied := mkAppN lemConst mvars
        let targetTy ← instantiateMVars (← curGoal.getType)
        let mut extraBoundGoal? : Option MVarId := none
        if wrapMono then
          let some cInfo ← parseGoal? concl true | failure
          let some tInfo ← parseGoal? targetTy true | failure
          let matchEnds (cL cR tL tR : Expr) : MetaM Bool := do
            if ← withReducibleAndInstances (isDefEq cL tL <&&> isDefEq cR tR) then return true
            let hasRO (e : Expr) := (e.find? fun x =>
              x.isConstOf ``RandomOracle.lazyProgramHandler ||
                x.isConstOf ``RandomOracle.overwriteProgramHandler).isSome
            if hasRO tL && hasRO tR then return ← isDefEq cL tL <&&> isDefEq cR tR
            return false
          let mut liftedPrf := applied; let mut liftedLhs := cInfo.lhs
          let mut liftedRhs := cInfo.rhs
          let directOk ← match cInfo.mode, tInfo.mode with
            | .advNNReal, .advNNReal | .advReal, .advReal | .closeTo _, .closeTo _
            | .advNNReal, .advReal => matchEnds cInfo.lhs cInfo.rhs tInfo.lhs tInfo.rhs
            | _, _ => pure false
          if !directOk then
            match cInfo.mode, tInfo.mode with
            | .closeTo _, .closeTo _ =>
              if tInfo.lhs.isAppOfArity ``PMF.bind 4 && tInfo.rhs.isAppOfArity ``PMF.bind 4 then
                let lA := tInfo.lhs.getAppArgs; let rA := tInfo.rhs.getAppArgs
                unless (← defEqInst lA[3]! rA[3]!) &&
                    (← matchEnds cInfo.lhs cInfo.rhs lA[2]! rA[2]!) do failure
                liftedPrf ← mkAppM ``CloseTo.bind_left #[applied, lA[3]!]
                liftedLhs := tInfo.lhs; liftedRhs := tInfo.rhs
              else failure
            | _, _ => failure
          let (some cB, some tB) := (cInfo.bound?, tInfo.bound?) | failure
          let cB' := match cInfo.mode, tInfo.mode with
            | .advNNReal, .advReal => mkApp (mkConst ``NNReal.toReal) cB | _, _ => cB
          let bM ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LE.le #[cB', tB]) `bound
          let prfBase ← match cInfo.mode, tInfo.mode with
            | .advNNReal, .advReal =>
              let hIff ← mkAppOptM ``NNReal.coe_le_coe
                #[some (← mkAppM ``Game.advantage #[liftedLhs, liftedRhs]), some cB]
              mkAppM ``Iff.mpr #[hIff, liftedPrf]
            | _, _ => pure liftedPrf
          let fullPrf ← match tInfo.mode with
            | .advNNReal | .advReal => mkAppM ``le_trans #[prfBase, bM]
            | .closeTo _ => mkAppM ``CloseTo.mono #[prfBase, bM]
            | .eqPMF _ => failure
          curGoal.assign fullPrf; extraBoundGoal? := some bM.mvarId!
        else
          unless ← withReducibleAndInstances (isDefEq concl targetTy) do failure
          curGoal.assign applied
        if let some argStx := extraArg? then
          let mut boundArg := false
          for mv in mvars do
            if boundArg then break
            if !(← mv.mvarId!.isAssigned) then
              let mvTy ← instantiateMVars (← inferType mv)
              if !(← isProp mvTy) && (← isClass? mvTy).isNone then
                if let some argVal ← tryElabExpected? argStx mvTy then
                  if ← isDefEq mv argVal then boundArg := true
          unless boundArg do failure
        let synthInsts : MetaM Unit := do
          for i in [0:mvars.size] do
            let mv := mvars[i]!
            if !(← mv.mvarId!.isAssigned) && bis[i]!.isInstImplicit then
              let some inst ← synthInstance? (← instantiateMVars (← inferType mv)) | failure
              unless ← isDefEq mv inst do failure
        synthInsts
        let mut propGoals : List MVarId := []
        for mv in mvars do
          if !(← mv.mvarId!.isAssigned) && (← isProp (← instantiateMVars (← inferType mv))) then
            propGoals := propGoals ++ [mv.mvarId!]
        if let some bG := extraBoundGoal? then propGoals := propGoals ++ [bG]
        let remGoals ← finishSubgoals propGoals usingStxs peeledVars
        synthInsts
        for mv in mvars do
          if !(← mv.mvarId!.isAssigned) &&
              !(← isProp (← instantiateMVars (← inferType mv))) &&
              !remGoals.contains mv.mvarId! then failure
        return remGoals
      Core.setMessageLog (savedMsgs ++ (← Core.getMessageLog))
      return some res
    catch _ => saved.restore; Core.setMessageLog savedMsgs
  return none

private meta def exactEqCandidates : Array Name := #[
  ``RandomOracle.answer_comm, ``RandomOracle.answer_bind_comm,
  ``RandomOracle.answerList_bind_answer, ``RandomOracle.answer_update_of_ne,
  ``RandomOracle.runWith_memoize_discard_prog, ``RandomOracle.runWith_memoize_bind_query_of_none,
  ``RandomOracle.runWith_memoize_map_fst_eq_answer, ``RandomOracle.runWith_memoize_bind_answer,
  ``RandomOracle.run_interpret_memoize, ``RandomOracle.run_interpret_memoize_prob,
  ``RandomOracle.interpret_eq_lazy, ``RandomOracle.interpret_prob_eq_lazy,
  ``RandomOracle.uniform_interpret_eq_lazy, ``RandomOracle.uniform_interpret_prob_eq_lazy,
  ``RandomOracle.interpret_eq_memoize, ``RandomOracle.interpret_prob_eq_memoize,
  ``RandomOracle.eval_run_interpret_memoize_eq_eager,
  ``RandomOracle.eval_run_interpret_memoize_prob_eq_eager,
  ``RandomOracle.answer_complete, ``RandomOracle.answer_bind_complete,
  ``RandomOracle.run_interpret_answer_complete, ``RandomOracle.run_interpret_answer_complete_prob,
  ``RandomOracle.runWith_memoize_lookup_congr, ``RandomOracle.runWith_memoize_lookup_congr_gen]

private meta def tryAnswerBindComm? (goal : MVarId) (info : ParsedGoal)
    (extraArg? : Option Syntax) : TacticM (Option (List MVarId)) := goal.withContext do
  if extraArg?.isSome then return none
  let .eqPMF _ := info.mode | return none
  let lhs := info.lhs.cleanupAnnotations
  if !lhs.isAppOfArity ``PMF.bind 4 then return none
  let lA := lhs.getAppArgs; let ans1 := lA[2]!.cleanupAnnotations
  if !ans1.isAppOfArity ``RandomOracle.answer 6 then return none
  let a1 := ans1.getAppArgs; let (dist, q1, c) := (a1[3]!, a1[4]!, a1[5]!)
  let .lam xName xTy xBody _ := lA[3]!.cleanupAnnotations | return none
  let saved ← saveState
  try
    let prf ← withLocalDeclD xName xTy fun x => do
      let xb := (xBody.instantiate1 x).cleanupAnnotations
      let (ans2, yn, yt, yb, wrapPure) ←
        if xb.isAppOfArity ``PMF.bind 4 then
          let ba := xb.getAppArgs
          let .lam yn yt yb _ := ba[3]!.cleanupAnnotations | failure
          pure (ba[2]!.cleanupAnnotations, yn, yt, yb, false)
        else if xb.isAppOfArity ``PMF.map 4 then
          let ma := xb.getAppArgs
          let .lam yn yt yb _ := ma[2]!.cleanupAnnotations | failure
          pure (ma[3]!.cleanupAnnotations, yn, yt, yb, true)
        else failure
      if !ans2.isAppOfArity ``RandomOracle.answer 6 then failure
      let a2 := ans2.getAppArgs; let (dist2, q2, c2) := (a2[3]!, a2[4]!, a2[5]!)
      unless (← isDefEq dist dist2) && (← isDefEq c2 (mkProj ``Prod 1 x)) do failure
      let cacheTy ← inferType c
      let kabsProj (e pair v : Expr) (idx : Nat) : MetaM Expr := do
        let r1 := (← Meta.kabstract e (mkProj ``Prod idx pair)).instantiate1 v
        let fn := if idx == 0 then ``Prod.fst else ``Prod.snd
        return (← Meta.kabstract r1 (← mkAppM fn #[pair])).instantiate1 v
      let f ← withLocalDeclD yn yt fun y => do
        let bRaw := yb.instantiate1 y
        let b0 ← if wrapPure then mkAppM ``PMF.pure #[bRaw] else pure bRaw
        withLocalDeclD `v1 (mkApp a1[1]! q1).headBeta fun v1 =>
          withLocalDeclD `v2 (mkApp a1[1]! q2).headBeta fun v2 =>
            withLocalDeclD `c' cacheTy fun c' => do
              let r ← kabsProj (← kabsProj (← kabsProj b0 x v1 0) y v2 0) y c' 1
              if r.containsFVar x.fvarId! || r.containsFVar y.fvarId! then failure
              mkLambdaFVars #[v1, v2, c'] r
      mkAppM ``RandomOracle.answer_bind_comm #[dist, q1, q2, c, f]
    unless ← isDefEq (← inferType prf) (← goal.getType) do failure
    goal.assign prf; return some []
  catch _ => saved.restore; return none

private meta def tryExactROEq? (goal : MVarId) (info : ParsedGoal)
    (extraArg? : Option Syntax) (usingStxs : Array Syntax) (peeledVars : Array Expr) :
    TacticM (Option (List MVarId)) := do
  let runAt (g : MVarId) (i : ParsedGoal) : TacticM (Option (List MVarId)) := do
    if let some rem ← tryAnswerBindComm? g i extraArg? then return some rem
    for lem in exactEqCandidates do
      if let some rem ← tryApplyCandidate? g i lem extraArg? usingStxs peeledVars false then
        return some rem
    return none
  if let some rem ← runAt goal info then return some rem
  for preserveMap in [true, false] do
    let saved ← saveState
    let (gN, iN) ← normalizeGoalHeads goal info (preserveMap := preserveMap)
    if gN != goal then
      if let some rem ← runAt gN iN then return some rem
    saved.restore
  return none

private meta def boundedCandidates (mode : GoalMode) (wantRect : Bool) : Array Name :=
  match mode with
  | .advNNReal | .advReal =>
    let rect := #[``RandomOracle.advantage_lazyProgramHandler_overwriteProgramHandler_le]
    let c2 := #[
      if mode matches .advReal then
        ``RandomOracle.coe_advantage_lazyProgramHandler_overwriteProgramHandler_choose_two_le
      else ``RandomOracle.advantage_lazyProgramHandler_overwriteProgramHandler_choose_two_le,
      ``RandomOracle.advantage_runWith_lazyProgramHandler_overwriteProgramHandler_choose_two_le]
    if wantRect then rect ++ c2 else c2 ++ rect
  | .closeTo _ =>
    let rect := #[
      ``RandomOracle.closeTo_run_lazyProgramHandler_overwriteProgramHandler,
      ``RandomOracle.closeTo_run_lazyProgramHandler_overwriteProgramHandler_of_isQueryBounded,
      ``RandomOracle.closeTo_runWith_lazyProgramHandler_overwriteProgramHandler]
    let c2 := #[
      ``RandomOracle.closeTo_run_lazyProgramHandler_overwriteProgramHandler_choose_two,
      ``RandomOracle.closeTo_runWith_lazyProgramHandler_overwriteProgramHandler_choose_two]
    (if wantRect then rect ++ c2 else c2 ++ rect) ++
      #[``RandomOracle.closeTo_runWith_answer_of_hit_le]
  | .eqPMF _ => #[]

private meta def tryZeroViaExactROEq? (goal : MVarId) (info : ParsedGoal)
    (extraArg? : Option Syntax) (usingStxs : Array Syntax) (peeledVars : Array Expr) :
    TacticM (Option (List MVarId)) := do
  let some B := info.bound? | return none
  let saved ← saveState
  try
    let T ← inferType info.lhs
    let eqM ← mkFreshExprSyntheticOpaqueMVar (← mkEq info.lhs info.rhs) `ro_eq
    let eqInfo : ParsedGoal := {
      mode := .eqPMF T, lhs := info.lhs, rhs := info.rhs, bound? := none
    }
    let some remEq ← tryExactROEq? eqM.mvarId! eqInfo extraArg? usingStxs peeledVars
      | do saved.restore; return none
    let zeroE ← mkNumeral (match info.mode with
      | .advNNReal => mkConst ``NNReal | .advReal => mkConst ``Real
      | .closeTo _ => mkConst ``ENNReal | .eqPMF _ => mkConst ``Unit) 0
    if B.isMVar then let _ ← isDefEq B zeroE
    let zM ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LE.le #[zeroE, B]) `bound
    let zClosed ← tryAutoCloseROSide zM.mvarId!
    let extraGoals := if zClosed then remEq else remEq ++ [zM.mvarId!]
    let prf ← match info.mode with
      | .advNNReal => do
        let hEq ← mkEqTrans
          (← mkEqSymm (← mkCongrArg (mkApp (mkConst ``Game.advantage) info.lhs) eqM))
          (← mkAppM ``Game.advantage_self #[info.lhs])
        mkAppM ``Eq.trans_le #[hEq, zM]
      | .advReal => do
        let hEq ← mkEqTrans
          (← mkEqSymm (← mkCongrArg (mkApp (mkConst ``Game.advantage) info.lhs) eqM))
          (← mkAppM ``Game.advantage_self #[info.lhs])
        let hEq' ← mkEqTrans (← mkCongrArg (mkConst ``NNReal.toReal) hEq)
          (mkConst ``NNReal.coe_zero)
        mkAppM ``Eq.trans_le #[hEq', zM]
      | .closeTo _ => do
        let motive ← withLocalDeclD `_X T fun x => do
          mkLambdaFVars #[x] (← mkAppM ``CloseTo #[info.lhs, x, zeroE])
        mkAppM ``CloseTo.mono #[← mkEqNDRec motive (← mkAppM ``CloseTo.refl #[info.lhs]) eqM, zM]
      | .eqPMF _ => failure
    goal.assign prf; return some extraGoals
  catch _ => saved.restore; return none

/-- Commute or reprogram lazy random-oracle queries across exact `PMF` / `ProbComp.eval` equality
goals and bounded-hit `Game.advantage`, `(Game.advantage : ℝ)`, `Encryption.advantage`,
`Experiment.advantage`, `Game.succProbability`, or `CloseTo` goals. -/
syntax (name := roReprogram) "ro_reprogram" (ppSpace colGt term)? : tactic

@[tactic_alt roReprogram]
syntax (name := roReprogramUsing) "ro_reprogram" (ppSpace colGt term)?
  " using " gameHopUsingArg : tactic

private meta def runROReprogram (extraArg? : Option Syntax)
    (usingStx? : Option (TSyntax ``gameHopUsingArg)) : TacticM Unit := withMainContext do
  let origGoals ← getUnsolvedGoals; let mainGoal ← getMainGoal
  let usingStxs ← extractUsingArray usingStx?
  let saved ← saveState
  let (curGoal0, curInfo0) ← prepareGoal "ro_reprogram" mainGoal (allowEqPMF := true)
  let mut curGoal := curGoal0; let mut curInfo := curInfo0
  let mut peeledVars : Array Expr := #[]; let mut matched? : Option (List MVarId) := none
  for _ in [0:12] do
    match curInfo.mode with
    | .eqPMF _ =>
      if let some rem ← tryExactROEq? curGoal curInfo extraArg? usingStxs peeledVars then
        matched? := some rem; break
    | .advNNReal | .advReal | .closeTo _ =>
      let wantRect := match curInfo.bound? with
        | some b => !b.isMVar && (b.find? (·.isConstOf ``Nat.choose)).isNone | none => false
      for lem in boundedCandidates curInfo.mode wantRect do
        if let some rem ← tryApplyCandidate? curGoal curInfo lem extraArg? usingStxs
            peeledVars true then
          matched? := some rem; break
      if matched?.isSome then break
      if let some rem ← tryZeroViaExactROEq? curGoal curInfo extraArg? usingStxs peeledVars then
        matched? := some rem; break
    match ← peelOneSharedBind? curGoal curInfo (preserveMap := true) with
    | some (gNext, iNext, xV, mV) =>
      curGoal := gNext; curInfo := iNext; peeledVars := peeledVars.push xV |>.push mV
    | none => break
  match matched? with
  | some newGoals => setGoals (newGoals ++ origGoals.drop 1)
  | none =>
    saved.restore
    throwError "ro_reprogram: could not match a lazy random-oracle commutation or reprogramming \
      rule in goal{indentExpr (← instantiateMVars (← mainGoal.getType))}"

elab_rules : tactic
  | `(tactic| ro_reprogram $[$arg?]?) => runROReprogram (arg?.map (·.raw)) none
  | `(tactic| ro_reprogram $[$arg?]? using $uStx) =>
    runROReprogram (arg?.map (·.raw)) (some uStx)

end Cslib.Tactic.GameHop.ROReprogram

end
