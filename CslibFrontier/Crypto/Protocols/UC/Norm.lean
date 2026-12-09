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

Tags the simp set `uc_norm` and provides the `uc_norm` tactic.

## Why a tactic in addition to `[uc_norm]`

Standard `simp only [uc_norm, pmf_norm]` uses reducible transparency, so it cannot unify concrete
state types such as `F.State` with `(corruptRouter C (F.toProtocol κ C)).State` (where
`corruptRouter` and `IdealFunctionality.toProtocol` are `def`s), forcing UC proofs into multi-line
`erw` chains. The `uc_norm` tactic runs `Simp.main` over the curated `uc_norm` + `pmf_norm` rule
table using `.default`-transparency unification guarded by a fast syntactic head-and-argument
skeleton check (`structMatch`), so state-type projections unify without unfolding `Functor.map` or
`PMF.map` into `bind` and without unfolding machine transition handlers.

## Main definitions

* `uc_norm` (simp attribute): tagged on UC stepping combinators (`Machine.runFrom_*`,
  `Machine.closeEval_*`, `Machine.closeProgram_*`, `Machine.liftRightProgram_*`, `liftParty_*`,
  `UC.Machine.Combinators`), `StateT.run_*`, `ProbOracleComp.sample_*`, and standard monad /
  product-map equations.
* `uc_norm` (tactic): `uc_norm`, `uc_norm [d₁, …]`, `uc_norm at h`, `uc_norm [d₁, …] at h`.
  Applies optional `[d₁, …]` simplification interleaved with `.default`-transparency normalization
  over `uc_norm` and `pmf_norm`, closing the goal with `rfl` when it becomes definitional.
-/

public section

attribute [uc_norm 1100]
  Cslib.Crypto.Protocols.UC.Machine.runFrom_sample_bind
  Cslib.Crypto.Protocols.UC.Machine.runFrom_liftRightProgram_sample_bind
  Cslib.Crypto.Protocols.UC.Machine.closeEval_runFrom_bind
  Cslib.Crypto.Protocols.UC.Machine.closeEval_runFrom_sample_bind
  Cslib.Crypto.Protocols.UC.Machine.closeEval_runFrom_query_bind
  Cslib.Crypto.Protocols.UC.Machine.closeEval_runFrom_liftRightProgram_bind
  Cslib.Crypto.Protocols.UC.Machine.closeEval_runFrom_liftRightProgram_sample_bind
  Cslib.Crypto.Protocols.UC.Machine.eval_run_sample_bind
  Cslib.Crypto.Protocols.UC.closeEval_runFrom_liftNet_sample_bind
  Cslib.Crypto.Protocols.UC.closeEval_runFrom_liftParty_sample_bind

attribute [uc_norm]
  Cslib.Crypto.Protocols.UC.Machine.runFrom_pure
  Cslib.Crypto.Protocols.UC.Machine.runFrom_bind
  Cslib.Crypto.Protocols.UC.Machine.runFrom_map
  Cslib.Crypto.Protocols.UC.Machine.runFrom_query
  Cslib.Crypto.Protocols.UC.Machine.runFrom_sample
  Cslib.Crypto.Protocols.UC.Machine.closeProgram_pure
  Cslib.Crypto.Protocols.UC.Machine.closeProgram_bind
  Cslib.Crypto.Protocols.UC.Machine.closeProgram_map
  Cslib.Crypto.Protocols.UC.Machine.closeProgram_sample
  Cslib.Crypto.Protocols.UC.Machine.closeEval_pure
  Cslib.Crypto.Protocols.UC.Machine.closeEval_bind
  Cslib.Crypto.Protocols.UC.Machine.closeEval_map
  Cslib.Crypto.Protocols.UC.Machine.closeEval_sample
  Cslib.Crypto.Protocols.UC.Machine.liftRightProgram_pure
  Cslib.Crypto.Protocols.UC.Machine.liftRightProgram_bind
  Cslib.Crypto.Protocols.UC.Machine.liftRightProgram_map
  Cslib.Crypto.Protocols.UC.Machine.liftRightProgram_query
  Cslib.Crypto.Protocols.UC.Machine.liftRightProgram_sample
  Cslib.Crypto.Protocols.UC.liftParty_pure
  Cslib.Crypto.Protocols.UC.liftParty_bind
  Cslib.Crypto.Protocols.UC.liftParty_map
  Cslib.Crypto.Protocols.UC.liftParty_query
  Cslib.Crypto.Protocols.UC.liftParty_sample
  Cslib.ProbOracleComp.sample_pure
  Cslib.ProbOracleComp.sample_bind
  Cslib.ProbOracleComp.sample_map
  StateT.run_pure
  StateT.run_bind
  StateT.run_map
  StateT.run_lift
  pure_bind
  bind_pure
  bind_assoc
  bind_map_left
  map_pure
  map_bind
  Functor.map_map
  id_map
  id_map'
  Prod.map_apply
  Prod.map_fst
  Prod.map_snd
  id_eq

end

public meta section

namespace Cslib.Crypto.Protocols.UC.Norm

open Lean Meta Elab Tactic Parser.Tactic

/-- Collect `(priority, declName)` post-rules from the `uc_norm` and `pmf_norm` simp sets, indexed
by each equation's LHS head constant in descending priority order. -/
private def buildRuleMap : MetaM (Std.HashMap Name (Array Name)) := do
  let mut entries : Array (Nat × Name) := #[]
  let mut seen : Std.HashSet Name := {}
  for attr in #[`uc_norm, `pmf_norm] do
    let some ext ← getSimpExtension? attr | continue
    let st ← ext.getTheorems
    for thm in st.post.values do
      if let .decl nm true false := thm.origin then
        if !st.erased.contains thm.origin && !seen.contains nm then
          seen := seen.insert nm
          entries := entries.push (thm.priority, nm)
  entries := entries.qsort fun a b => a.1 > b.1
  let mut m : Std.HashMap Name (Array Name) := {}
  for (_, nm) in entries do
    let info ← getConstInfo nm
    let (_, _, body) ← forallMetaTelescopeReducing info.type
    if let some (_, lhs, _) := body.eq? then
      if let some hd := lhs.getAppFn.constName? then
        m := m.insert hd ((m.getD hd #[]).push nm)
  return m

/-- Fast syntactic skeleton check comparing explicit-argument head constants (up to reducible
abbreviations). Prevents `.default`-transparency unification from unfolding `Functor.map` or
`PMF.map` into `bind`. -/
private partial def structMatch (pat e : Expr) : MetaM Bool := do
  let pat := pat.consumeMData
  let e := e.consumeMData
  if pat.isMVar then return true
  if pat.isApp && e.isApp then
    let pfn := pat.getAppFn.consumeMData
    let efn := e.getAppFn.consumeMData
    if pfn.isMVar then return true
    let some pnm := pfn.constName? | return false
    let mut e' := e
    let mut enm? := efn.constName?
    if enm? != some pnm then
      e' ← withReducible <| whnf e
      enm? := e'.getAppFn.consumeMData.constName?
    if enm? != some pnm then return false
    let pargs := pat.getAppArgs
    let eargs := e'.getAppArgs
    if pargs.size != eargs.size then return false
    let info ← getFunInfoNArgs pfn pargs.size
    for i in [:pargs.size] do
      let bi := if h : i < info.paramInfo.size then info.paramInfo[i].binderInfo else .default
      if bi.isExplicit then
        if !(← structMatch pargs[i]! eargs[i]!) then return false
    return true
  if pat.isConst then
    let pnm := pat.constName!
    if e.constName? == some pnm then return true
    let e' ← withReducible <| whnf e
    return e'.constName? == some pnm
  return true

/-- Try rewriting `e` by `declName` under `.default` transparency after `structMatch`. -/
private def tryRewriteDefault (declName : Name) (e : Expr) : MetaM (Option Simp.Result) := do
  withNewMCtxDepth do
    let info ← getConstInfo declName
    let us ← info.levelParams.mapM fun _ => mkFreshLevelMVar
    let ty := info.instantiateTypeLevelParams us
    let (mvars, _, body) ← forallMetaTelescopeReducing ty
    let some (_, lhs, rhs) := body.eq? | return none
    if !(← structMatch lhs e) then return none
    if !(← withTransparency .default <| isDefEq lhs e) then return none
    for mv in mvars do
      let mvid := mv.mvarId!
      if !(← mvid.isAssigned) then
        let mvTy ← instantiateMVars (← mvid.getType)
        if (← isClass? mvTy).isSome then
          if let some inst ← synthInstance? mvTy then
            mvid.assign inst
    for mv in mvars do
      if !(← mv.mvarId!.isAssigned) then return none
    let us' ← us.mapM instantiateLevelMVars
    if us'.any Level.hasMVar then return none
    let rhs' ← instantiateMVars rhs
    let args' ← mvars.mapM instantiateMVars
    let pf ← instantiateMVars (mkAppN (mkConst declName us') args')
    if pf.hasMVar || rhs'.hasMVar then return none
    return some { expr := rhs', proof? := some pf }

/-- Post-order simplification step for `uc_norm`. -/
private def ucStep (rules : Std.HashMap Name (Array Name)) (e : Expr) : SimpM Simp.Step := do
  let fn := e.getAppFn.consumeMData
  let mut cands : Array Name := #[]
  if let some hd := fn.constName? then
    cands := rules.getD hd #[]
    if cands.isEmpty then
      let e' ← withReducible <| whnf e
      if let some hd' := e'.getAppFn.consumeMData.constName? then
        cands := rules.getD hd' #[]
  if cands.isEmpty then return .continue
  for nm in cands do
    if let some r ← tryRewriteDefault nm e then
      return .visit r
  return .continue

/-- Run one `.default`-transparency `uc_norm` pass on the goal target (returns whether changed). -/
private def runPassTarget (rmap : Std.HashMap Name (Array Name)) : TacticM Bool := do
  withMainContext do
    let g ← getMainGoal
    let target ← instantiateMVars (← g.getType)
    let ctx ← Simp.mkContext (config := { Simp.neutralConfig with beta := true, dsimp := true })
    let (res, _) ← Simp.main target ctx (methods := { post := ucStep rmap })
    if res.expr == target then return false
    let g' ← applySimpResultToTarget g target res
    replaceMainGoal [g']
    return true

/-- Run one `.default`-transparency `uc_norm` pass on hypothesis `h` (returns whether changed). -/
private def runPassHyp (rmap : Std.HashMap Name (Array Name)) (h : Ident) : TacticM Bool := do
  withMainContext do
    let g ← getMainGoal
    let fvarId ← getFVarId h
    let ldecl ← fvarId.getDecl
    let ty ← instantiateMVars ldecl.type
    let ctx ← Simp.mkContext (config := { Simp.neutralConfig with beta := true, dsimp := true })
    let (res, _) ← Simp.main ty ctx (methods := { post := ucStep rmap })
    if res.expr == ty then return false
    match ← applySimpResultToLocalDecl g fvarId res (mayCloseGoal := true) with
    | some (_, g') => replaceMainGoal [g']
    | none => replaceMainGoal []
    return true

/-- Normalize UC machine stepping and monad expressions (`Machine.runFrom`, `Machine.closeEval`,
`Machine.closeProgram`, `liftNet`, `liftParty`, `StateT.run`, `ProbOracleComp.sample`, `PMF`)
under `.default` state-type transparency, with optional `[d₁, …]` simplification and `at h`. -/
syntax (name := ucNorm)
  "uc_norm" (" [" (simpStar <|> simpErase <|> simpLemma),* "]")? (" at " ident)? : tactic

elab_rules : tactic
  | `(tactic| uc_norm $[[$args,*]]? $[at $h]?) => Tactic.focus do
    let rmap ← buildRuleMap
    let runUserSimp : TacticM Bool := do
      let some args := args | return false
      let elems := args.getElems
      let st ← saveState
      try
        match h with
        | some hid => evalTactic (← `(tactic| simp only [$elems,*] at $hid:ident))
        | none => evalTactic (← `(tactic| simp only [$elems,*]))
        return true
      catch _ =>
        restoreState st
        return false
    let runPass : TacticM Bool :=
      match h with
      | some hid => runPassHyp rmap hid
      | none => runPassTarget rmap
    let mut changed := false
    let maxRounds := if args.isSome then 16 else 1
    for _ in [:maxRounds] do
      if (← getUnsolvedGoals).isEmpty then break
      let mut progress := false
      if ← runUserSimp then progress := true
      if !(← getUnsolvedGoals).isEmpty then
        if ← runPass then progress := true
      if !progress then break
      changed := true
    if h.isNone && !(← getUnsolvedGoals).isEmpty then
      try
        evalTactic (← `(tactic| rfl))
        changed := true
      catch _ => pure ()
    unless changed do
      throwError "uc_norm: made no progress"

end Cslib.Crypto.Protocols.UC.Norm

end
