/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Composition
public import CslibFrontier.Crypto.Protocols.UC.Machine.Combinators
public import CslibFrontier.Crypto.Protocols.UC.Norm.Init
public import CslibFrontier.Languages.Probabilistic.Norm
public meta import Lean.Elab.Tactic.Simp

/-!
# Stepping and monad normalization for UC interactive machines

Tags `[uc_norm]` and provides `uc_norm`. Because `simp only [uc_norm, pmf_norm]` uses reducible
transparency, it cannot unify concrete state types such as `F.State` with
`(corruptRouter C (F.toProtocol κ C)).State` (`def`s). `uc_norm` runs `Simp.main` over `uc_norm` +
`pmf_norm` under `.default` transparency guarded by `structMatch` (blocking `.default` unfolding of
`Functor.map`, `PMF.map`, opaque `def`s, `let`-bindings, and transition handlers), and closes
definitional equalities without assigning outer metavariables or reducing powers/shifts.
-/

public section

open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Machine Cslib.ProbOracleComp in
attribute [uc_norm 1100]
  runFrom_sample_bind runFrom_liftRightProgram_sample_bind closeEval_runFrom_bind
  closeEval_runFrom_sample_bind closeEval_runFrom_query_bind closeEval_runFrom_liftRightProgram_bind
  closeEval_runFrom_liftRightProgram_sample_bind eval_run_sample_bind
  closeEval_runFrom_liftNet_sample_bind closeEval_runFrom_liftParty_sample_bind

open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Machine Cslib.ProbOracleComp in
attribute [uc_norm]
  runFrom_pure runFrom_bind runFrom_map runFrom_query runFrom_sample closeProgram_pure
  closeProgram_bind closeProgram_map closeProgram_sample closeEval_pure closeEval_bind
  closeEval_map closeEval_sample liftRightProgram_pure liftRightProgram_bind liftRightProgram_map
  liftRightProgram_query liftRightProgram_sample liftParty_pure liftParty_bind liftParty_map
  liftParty_query liftParty_sample sample_pure sample_bind sample_map StateT.run_pure
  StateT.run_bind StateT.run_map StateT.run_lift pure_bind bind_pure bind_assoc bind_map_left
  map_pure map_bind Functor.map_map id_map id_map' Prod.map_apply Prod.map_fst Prod.map_snd id_eq

end

public meta section

namespace Cslib.Crypto.Protocols.UC.Norm

open Lean Meta Elab Tactic Parser.Tactic

/-- Collect `(priority, declName)` post-rules from `uc_norm` and `pmf_norm`, indexed by LHS head
constant in descending priority order (without allocating metavariables). -/
private def buildRuleMap : MetaM (Std.HashMap Name (Array Name)) := do
  let mut entries : Array (Nat × Name) := #[]
  let mut seen : Std.HashSet Name := {}
  for attr in #[`uc_norm, `pmf_norm] do
    let some ext ← getSimpExtension? attr | continue
    let st ← ext.getTheorems
    for thm in st.post.values do
      if let .decl nm true false := thm.origin then
        if !st.erased.contains thm.origin && !seen.contains nm then
          seen := seen.insert nm; entries := entries.push (thm.priority, nm)
  let mut m : Std.HashMap Name (Array Name) := {}
  for (_, nm) in entries.qsort fun a b => a.1 > b.1 do
    let hd? ← forallTelescopeReducing (← getConstInfo nm).type fun _ body =>
      return body.eq?.bind fun (_, lhs, _) => lhs.getAppFn.constName?
    if let some hd := hd? then m := m.insert hd ((m.getD hd #[]).push nm)
  return m

private def whnfRedNoZeta (e : Expr) : MetaM Expr :=
  withConfig (fun c => { c with transparency := .reducible, zeta := false, zetaDelta := false }) <|
    whnf e

/-- Syntactic skeleton check up to reducible non-zeta unfolding; blocks `.default` unfolding of
`Functor.map`, `PMF.map`, opaque `def`s, and `let`-bound local programs. -/
private partial def structMatch (pat e : Expr) : MetaM Bool := do
  let (pat, e) := (pat.consumeMData.eta, e.consumeMData.eta)
  if pat.isMVar then return true
  if pat.isApp then
    let pfn := pat.getAppFn.consumeMData
    if pfn.isMVar then return true
    let some pnm := pfn.constName? | return false
    let pargs := pat.getAppArgs
    if pnm == ``Prod.mk && pargs.size == 4 && pargs[2]!.isMVar && pargs[3]!.isMVar then return true
    let e' ←
      if e.isApp && e.getAppFn.consumeMData.constName? == some pnm then pure e else whnfRedNoZeta e
    if !e'.isApp || e'.getAppFn.consumeMData.constName? != some pnm then return false
    let eargs := e'.getAppArgs
    if pargs.size != eargs.size then return false
    let info ← getFunInfoNArgs pfn pargs.size
    for i in [:pargs.size] do
      let bi := if h : i < info.paramInfo.size then info.paramInfo[i].binderInfo else .default
      if bi.isExplicit then if !(← structMatch pargs[i]! eargs[i]!) then return false
    return true
  if let some pnm := pat.constName? then
    if e.constName? == some pnm then return true
    return (← whnfRedNoZeta e).constName? == some pnm
  if let .lam _ _ pb _ := pat then
    let pb := pb.consumeMData
    if pb.isMVar || pb.getAppFn.consumeMData.isMVar then return true
    match ← (if e.isLambda then pure e else whnfRedNoZeta e) with
    | .lam _ _ eb _ => if pb.isBVar then return true else return ← structMatch pb eb
    | _ => return false
  return pat == e

private def tryRewriteDefault (declName : Name) (e : Expr) : MetaM (Option Simp.Result) :=
  withNewMCtxDepth do
    let info ← getConstInfo declName
    let us ← info.levelParams.mapM fun _ => mkFreshLevelMVar
    let (mvars, _, body) ← forallMetaTelescopeReducing (info.instantiateTypeLevelParams us)
    let some (_, lhs, rhs) := body.eq? | return none
    if !(← structMatch lhs e) then return none
    if !(← withTransparency .default <| isDefEq lhs e) then return none
    for mv in mvars do
      let id := mv.mvarId!
      if !(← id.isAssigned) then
        let ty ← instantiateMVars (← id.getType)
        if (← isClass? ty).isSome then if let some inst ← synthInstance? ty then id.assign inst
    if ← mvars.anyM fun mv => return !(← mv.mvarId!.isAssigned) then return none
    let us' ← us.mapM instantiateLevelMVars
    if us'.any Level.hasMVar then return none
    let rhs' ← instantiateMVars rhs
    let pf ← instantiateMVars (mkAppN (mkConst declName us') (← mvars.mapM instantiateMVars))
    if pf.hasMVar || rhs'.hasMVar then return none
    return some { expr := rhs', proof? := some pf }

private def ucStep (rules : Std.HashMap Name (Array Name)) (e : Expr) : SimpM Simp.Step := do
  let lookup (t : Expr) := (t.getAppFn.consumeMData.constName?.map (rules.getD · #[])).getD #[]
  let mut cands := lookup e
  if cands.isEmpty && e.getAppFn.consumeMData.isConst then cands := lookup (← whnfRedNoZeta e)
  for nm in cands do if let some r ← tryRewriteDefault nm e then return .visit r
  return .continue

private def runPass (rmap : Std.HashMap Name (Array Name)) (h? : Option Ident) : TacticM Bool :=
  withMainContext do
    let g ← getMainGoal
    let ctx ← Simp.mkContext (config := { Simp.neutralConfig with beta := true, dsimp := true })
    let fv? ← h?.mapM getFVarId
    let e ← instantiateMVars (← fv?.elim g.getType fun fv => LocalDecl.type <$> fv.getDecl)
    let (res, _) ← Simp.main e ctx (methods := { post := ucStep rmap })
    if res.expr == e then return false
    match fv? with
    | none => replaceMainGoal [← applySimpResultToTarget g e res]
    | some fv => replaceMainGoal <|
        (← applySimpResultToLocalDecl g fv res (mayCloseGoal := true)).elim [] fun (_, g') => [g']
    return true

private def isPowName (nm : Name) : Bool :=
  nm == ``HPow.hPow || nm == ``Pow.pow || nm == ``Nat.pow

private def isShiftName (nm : Name) : Bool :=
  nm == ``HShiftLeft.hShiftLeft || nm == ``HShiftRight.hShiftRight ||
  nm == ``ShiftLeft.shiftLeft || nm == ``ShiftRight.shiftRight ||
  nm == ``Nat.shiftLeft || nm == ``Nat.shiftRight

private partial def isSafePowExp (e : Expr) (fuel : Nat := 8) : MetaM Bool := do
  let fuel + 1 := fuel | return false
  match e.consumeMData with
  | .lit (.natVal n) => return n ≤ 8
  | .const ``Nat.zero _ => return true
  | .fvar id => match ((← getLCtx).find? id).bind LocalDecl.value? with
    | none => return true | some v => isSafePowExp v fuel
  | e =>
    if e.isAppOfArity ``OfNat.ofNat 3 then isSafePowExp e.getAppArgs[1]! fuel else return false

private partial def hasUnsafeArithGo (e : Expr) (letFuel : Nat) :
    StateT (Std.HashSet Expr) MetaM Bool := do
  let e := e.consumeMData
  if (← get).contains e then return false
  modify (·.insert e)
  match e with
  | .const nm _ => return isShiftName nm
  | .fvar id => match ((← getLCtx).find? id).bind LocalDecl.value? with
    | none => return false
    | some v => if letFuel == 0 then return true else hasUnsafeArithGo v (letFuel - 1)
  | .lit (.natVal n) => return n.log2 + 1 > 64
  | .app .. =>
    let (fn, args) := (e.getAppFn.consumeMData, e.getAppArgs)
    if let some nm := fn.constName? then
      if isShiftName nm then return true
      let powPair? :=
        if nm == ``HPow.hPow && args.size ≥ 6 then some (args[4]!, args[5]!)
        else if nm == ``Pow.pow && args.size ≥ 4 then some (args[2]!, args[3]!)
        else if nm == ``Nat.pow && args.size ≥ 2 then some (args[0]!, args[1]!) else none
      if let some (base, exp) := powPair? then
        if base.consumeMData.getAppFn.consumeMData.constName?.any isPowName then return true
        if !(← isSafePowExp exp) then return true
    if ← hasUnsafeArithGo fn letFuel then return true
    args.anyM (hasUnsafeArithGo · letFuel)
  | .lam _ d b _ | .forallE _ d b _ => [d, b].anyM (hasUnsafeArithGo · letFuel)
  | .letE _ t v b _ => [t, v, b].anyM (hasUnsafeArithGo · letFuel)
  | .proj _ _ s => hasUnsafeArithGo s letFuel
  | _ => return false

/-- Run a speculative `TacticM Bool` probe, restoring both state and `Core.State.messages` on
failure, logged errors, or `false`. -/
private def runCleanBoolProbe (act : TacticM Bool) : TacticM Bool := do
  let (st, savedMsgs) := (← saveState, ← Core.getMessageLog)
  Core.resetMessageLog
  try
    let ok ← withoutRecover <| Term.withoutErrToSorry act
    let msgs ← Core.getMessageLog
    if !ok || msgs.hasErrors then restoreState st; Core.setMessageLog savedMsgs; return false
    Core.setMessageLog (savedMsgs ++ msgs); return true
  catch _ => restoreState st; Core.setMessageLog savedMsgs; return false

private def tryCloseRefl? (syntacticOnly : Bool := false) : TacticM Bool :=
  withMainContext do
    let g ← getMainGoal
    let some (_, lhs, rhs) := (← instantiateMVars (← g.getType)).consumeMData.eq? | return false
    if lhs == rhs then g.assign (← mkEqRefl lhs); replaceMainGoal []; return true
    if syntacticOnly then return false
    if ← ([lhs, rhs].anyM (hasUnsafeArithGo · 16)).run' {} then return false
    runCleanBoolProbe do
      if !(← withNewMCtxDepth <| isDefEq lhs rhs) then return false
      g.assign (← mkEqRefl lhs); replaceMainGoal []; return true

private def elabUserSimp? (args? : Option (Syntax.TSepArray `Lean.Parser.Tactic.simpLemma ",")) :
    TacticM (Option (MkSimpContextResult × MessageLog)) := do
  let some args := args? | return none
  let (elems, savedMsgs) := (args.getElems, ← Core.getMessageLog)
  Core.resetMessageLog
  let res ← try withoutRecover <| Term.withoutErrToSorry <|
    mkSimpContext (← `(tactic| simp only [$elems,*])) (eraseLocal := false)
  catch e => Core.setMessageLog (savedMsgs ++ (← Core.getMessageLog)); throw e
  let elabMsgs ← Core.getMessageLog
  if elabMsgs.hasErrors then
    Core.setMessageLog (savedMsgs ++ elabMsgs)
    throwError "uc_norm: failed to elaborate simp arguments"
  Core.setMessageLog savedMsgs; return some (res, elabMsgs)

private def runUserSimpStep (us : MkSimpContextResult) (h? : Option Ident) : TacticM Bool :=
  runCleanBoolProbe <| withMainContext do
    let g ← getMainGoal
    us.dischargeWrapper.with fun d? => match h? with
      | some hid => do
        let fv ← getFVarId hid
        let (r, _) ← simpLocalDecl g fv us.ctx us.simprocs d?
        if let some (fv', g') := r then if g' == g && fv' == fv then return false
        replaceMainGoal (r.elim [] fun (_, g') => [g']); return true
      | none => do
        let (r, _) ← simpTarget g us.ctx us.simprocs d?
        if r == some g then return false
        replaceMainGoal r.toList; return true

/-- Normalize UC machine stepping and monad expressions (`Machine.runFrom`, `Machine.closeEval`,
`Machine.closeProgram`, `liftNet`, `liftParty`, `StateT.run`, `ProbOracleComp.sample`, `PMF`)
under `.default` state-type transparency, with optional `[d₁, …]` simplification and `at h`. -/
syntax (name := ucNorm) "uc_norm" (" [" simpLemma,* "]")? (" at " ident)? : tactic

elab_rules : tactic
  | `(tactic| uc_norm $[[$args,*]]? $[at $h]?) => Tactic.focus do
    let (rmap, userSimp?) := (← buildRuleMap, ← elabUserSimp? args)
    let mut changed := false
    let mut usedUserSimp := false
    for _ in [:if args.isSome then 16 else 1] do
      if (← getUnsolvedGoals).isEmpty then break
      let mut progress := false
      if let some (us, _) := userSimp? then
        if ← runUserSimpStep us h then progress := true; usedUserSimp := true
      if !(← getUnsolvedGoals).isEmpty then if ← runPass rmap h then progress := true
      if !progress then break
      changed := true
      if h.isNone && !(← getUnsolvedGoals).isEmpty then
        if ← tryCloseRefl? (syntacticOnly := true) then break
    if usedUserSimp then if let some (_, msgs) := userSimp? then
      Core.setMessageLog ((← Core.getMessageLog) ++ msgs)
    if h.isNone && !(← getUnsolvedGoals).isEmpty then if ← tryCloseRefl? then changed := true
    unless changed do throwError "uc_norm: made no progress"

end Cslib.Crypto.Protocols.UC.Norm

end
