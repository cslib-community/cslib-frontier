/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi
public meta import CslibFrontier.Tactic.CertificatePreparation
public meta import CslibFrontier.Tactic.PolyTime.Init

/-!
# Synthesizing polynomial-time certificates

Syntax-directed polynomial-time certificate lowering (`polytime`), replacing Aesop search and
Tidy-table filtering with deterministic `let`-sharing via `comp'`/`prod`, local-certificate tuple
matching, `@[program_certificate]` eager-premise dispatch, bounded-growth `foldl`/`iterate`
discharge, single-step `@[fun_prop]` and `[aesop ... apply (rule_sets := [PolyTime])]` head
dispatch with raw-tidy boundary checks, constant-record projection reduction, and bounded leaf
`fun_prop` fallback.

## Main definitions

* `polytime`: prove a polynomial-time certificate using syntax-directed lowering.
* `Cslib.Tactic.PolyTime.Internal.synthListInterface`: recover canonical element encodings from
  `encList`/`encBits` and synthesize `ListEncoding`/`SizedListEncoding`.
* `Cslib.Tactic.PolyTime.V2.EngineCtx` / `Cslib.Tactic.PolyTime.V2.EngineM`: read-only execution
  context carrying the optional deepest-subterm failure-hint collector.
* `Cslib.Tactic.PolyTime.V2.proofUsesGlobalRawTidy`: plain-calculus boundary check rejecting proof
  terms that invoke global `ComputableTidily*`/`ComputesTidily*` constants.
* `Cslib.Tactic.PolyTime.V2.tryResolveDroppedMVar`: resolve unassigned local-context or target
  metavariables dropped after proof construction.
* `Cslib.Tactic.PolyTime.V2.proveGoal`: syntax-directed `ComputableInPolyTime` prover.
* `Cslib.Tactic.PolyTime.V2.proveMainGoal`: top-level `ComputableInPolyTime` entry point with
  certified-program folding and completeness retry.
* `Cslib.Tactic.prepareCertificateGoal`: the preparation shared by efficiency tactics.

## References

Adapted from Cslib/Tactic/PolyTime.lean on the cslib `crypto` branch at
`5ff69ca93402e7c947208dc56396d6d86203ccd8`; deterministic search consumes the canonical
plain calculus.
-/

public meta section

namespace Cslib.Tactic.PolyTime

open Lean Meta Elab Tactic Turing.MultiTapeTM

/-- Recover an unknown element encoding from a known canonical list representation before
synthesizing its interface. An arbitrary list representation must determine it independently. -/
def Internal.synthListInterface (goal : MVarId) : MetaM Unit := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  unless target.isAppOf ``ListEncoding || target.isAppOf ``SizedListEncoding do
    throwError "expected a list interface"
  let element := target.getAppArgs[1]!
  let list ← whnfR target.getAppArgs[2]!
  if element.isMVar then
    if list.isAppOf ``encList then
      unless ← isDefEq element list.getAppArgs.back! do throwError "incompatible element encoding"
    else if list.isConstOf ``encBits then
      unless ← isDefEq element (mkConst ``encBool) do throwError "incompatible bit encoding"
    else if !list.hasExprMVar then
      let insts ← Meta.getGlobalInstancesIndex
      for entry in ← insts.getUnify target do
        let some nm := entry.globalName? | continue
        let saved ← saveState
        try
          let sgs ← goal.applyConst nm
          for sg in sgs do
            if !(← sg.isAssigned) then
              sg.assign (← synthInstance (← instantiateMVars (← sg.getType)))
          if !(← instantiateMVars target).hasExprMVar then return
          saved.restore
        catch ex =>
          if ex.isInterrupt || ex.isRuntime then throw ex
          saved.restore
  let target ← instantiateMVars target
  if target.hasExprMVar then throwError "encoding is not yet determined"
  goal.assign (← synthInstance target)

namespace V2

/-- Read-only execution context threaded through the syntax-directed `polytime` engine. -/
structure EngineCtx where
  /-- Optional collector recording the deepest uncertifiable subterm goal on failure. -/
  hintRef? : Option (IO.Ref (Option (Nat × String))) := none

/-- Monad for syntax-directed `polytime` proof search. -/
abbrev EngineM := ReaderT EngineCtx MetaM

/-- Run `act`, restoring `MetaM` state on non-fatal failure and rethrowing interrupts/runtime
resource-limit exceptions unchanged. -/
private def tryStep (act : EngineM Unit) : EngineM Bool := do
  let saved ← Meta.saveState
  try act; return true
  catch ex =>
    if ex.isInterrupt || ex.isRuntime then throw ex
    saved.restore; return false

/-- Lightweight guard rejecting theorems whose premises mention internal tidy predicates. -/
private def isRawTidyName : Name → Bool
  | .str (.str (.str (.str .anonymous "Turing") "MultiTapeTM") "Internal") head =>
    head.startsWith "ComputableTidily" || head.startsWith "ComputesTidily"
  | .str (.str (.str .anonymous "Turing") "MultiTapeTM") head =>
    head.startsWith "ComputableTidily" || head.startsWith "ComputesTidily"
  | .str parent _ | .num parent _ => isRawTidyName parent
  | .anonymous => false

private def headIsRawTidy (ty : Expr) : MetaM Bool :=
  forallTelescopeReducing ty fun _ concl => do
    let concl := (← whnfR concl).consumeMData
    return concl.getAppFn.constName?.any isRawTidyName

private def typeHasRawTidyPremise (ty : Expr) : MetaM Bool :=
  forallTelescopeReducing ty fun xs _ => do
    for x in xs do
      let d ← inferType x
      if (d.find? fun e => e.constName?.any isRawTidyName).isSome then return true
      if ← headIsRawTidy d then return true
    return false

/-- Check whether a generated proof term invokes any global constant whose unfolded conclusion is
an internal tidy-machine predicate (`ComputableTidily*` / `ComputesTidily*`). Local hypotheses
(`fvar`s) supplying raw evidence remain allowed. -/
def proofUsesGlobalRawTidy (prf : Expr) : MetaM Bool := do
  let prf ← instantiateMVars prf
  let env ← getEnv
  for c in prf.getUsedConstants do
    if isRawTidyName c then return true
    if let some info := env.find? c then
      if ← headIsRawTidy info.type then return true
  return false

private def isUpstreamConst (env : Environment) (nm : Name) : Bool :=
  let rec isUpstreamRoot : Name → Bool
    | .str .anonymous s =>
      s == "Init" || s == "Std" || s == "Lean" || s == "Mathlib" || s == "Batteries" ||
        s == "Aesop" || s == "Qq" || s == "ProofWidgets" || s == "ImportGraph" ||
        s == "Plausible" || s == "LeanSearchClient" || s == "Cli"
    | .str p _ | .num p _ => isUpstreamRoot p
    | .anonymous => false
  match env.getModuleIdxFor? nm with
  | some idx => isUpstreamRoot env.header.moduleNames[idx.toNat]!
  | none => false

/-- Check whether an encoding expression contains a semireducible encoding alias (such as `encCNF`)
or local `let`/projection whose unfolding does not immediately expose `Function.Embedding.trans` or
`Function.Embedding.mk` (which `enc_structure` encodings wrap and must remain folded). -/
private partial def hasUnfoldableEncAlias (env : Environment) (e : Expr) : MetaM Bool := do
  let e := (← instantiateMVars e).consumeMData
  match e.getAppFn with
  | .fvar _ | .proj .. => return true
  | .const nm _ =>
    if (← getReducibilityStatus nm) == .semireducible then
      if let some (.defnInfo info) := env.find? nm then
        let rec bodyHead : Expr → Expr
          | .lam _ _ b _ => bodyHead b
          | .mdata _ b => bodyHead b
          | x => x
        let bh := bodyHead info.value
        if !bh.isAppOf ``Function.Embedding.trans && !bh.isAppOf ``Function.Embedding.mk then
          return true
    if nm == ``encProd || nm == ``encList || nm == ``encSilentOption || nm == ``encOption then
      for a in e.getAppArgs do
        if ← hasUnfoldableEncAlias env a then return true
    return false
  | _ => return false

/-- Check whether two encodings are definitionally equal, trying `.instances` transparency first
and falling back to default transparency only when an encoding contains a non-`trans` alias (e.g.
`encCNF`) or local projection (e.g. `E_ot.desc`), keeping `enc_structure` encodings folded. -/
private def isEncDefEq (e1 e2 : Expr) : MetaM Bool := do
  if ← withTransparency .instances (isDefEq e1 e2) then return true
  let env ← getEnv
  if (← hasUnfoldableEncAlias env e1) || (← hasUnfoldableEncAlias env e2) then
    isDefEq e1 e2
  else
    return false

private def isConcreteEncoding (encOut : Expr) (expected : Name) : MetaM Bool := do
  let encOut := (← instantiateMVars encOut).consumeMData
  if encOut.isConstOf expected then return true
  if encOut.isConst && !encOut.isConstOf ``encNat && !encOut.isConstOf ``encUnary &&
      !encOut.isConstOf ``encBool && !encOut.isConstOf ``encBits then
    return (← whnfR encOut).isConstOf expected
  return false

/-- Inspect the syntactic head constant (or structure projection field) of `body`, avoiding
unfolding of non-reducible definitions. -/
private def programHeadName? (body : Expr) : MetaM (Option (Name × Option Name)) := do
  let body := body.consumeMData
  let hn? ← match body with
    | .proj structName idx _ => do
      let fields := getStructureFields (← getEnv) structName
      if h : idx < fields.size then pure (some (structName ++ fields[idx]))
      else pure none
    | _ => pure body.getAppFn.constName?
  let rn? := (← whnfR body).consumeMData.getAppFn.constName?
  return hn?.map (·, rn?)

/-- Reduce a head structure projection applied to a constant (`x`-independent) record expression,
such as `(fieldBasisOps (ZMod p)).mul a b ↦ a * b`, keeping primitive encodings folded under
`withEncodingGuard`. Returns `none` if `body` is not a constant-record projection or does not
reduce. -/
private def reduceConstRecordProj? (xFVar? : Option FVarId) (body : Expr) :
    MetaM (Option Expr) := do
  let body := body.consumeMData
  let env ← getEnv
  let headAndRest? : Option (Expr × Array Expr) :=
    match body.getAppFn.consumeMData with
    | .proj structName _ s =>
      if isClass env structName || xFVar?.any (s.containsFVar ·) then none
      else some (body.getAppFn.consumeMData, body.getAppArgs)
    | .const fnName _ =>
      match env.getProjectionFnInfo? fnName with
      | some info =>
        if info.fromClass then none
        else
          let args := body.getAppArgs
          if h : info.numParams < args.size then
            let s := args[info.numParams]
            if xFVar?.any (s.containsFVar ·) then none
            else
              let projApp := mkAppN body.getAppFn args[:info.numParams + 1]
              some (projApp, args[info.numParams + 1:].toArray)
          else none
      | none => none
    | _ => none
  let some (projHead, rest) := headAndRest? | return none
  let reducedHead ← whnf projHead
  if reducedHead == projHead then return none
  let reduced := (mkAppN reducedHead rest).headBeta
  if reduced == body then return none
  return some reduced

/-- Flatten irrefutable matches on `Prod` and single-constructor structures without zeta-reducing
`let` bindings. -/
private def flattenStructMatches (e : Expr) : MetaM Expr := do
  let env ← getEnv
  let hasMatch := (e.find? fun
    | .const (.str s "casesOn") _ => isStructure env s
    | .const (.str _ s) _ => s.startsWith "match_"
    | _ => false).isSome
  unless hasMatch do return e
  let step? (s : Expr) : MetaM (Option Simp.Result) := do
    let s := s.consumeMData
    if let some (.str structName "casesOn") := s.getAppFn.constName? then
      if isStructure env structName then
        let numParams := match env.find? structName with
          | some (.inductInfo ind) => ind.numParams
          | _ => 0
        let args := s.getAppArgs
        if args.size == numParams + 3 then
          if ← lambdaTelescope args[numParams]! fun xs b =>
              pure (xs.size == 1 && !b.containsFVar xs[0]!.fvarId!) then
            let projs? ← (getStructureInfo env structName).fieldNames.mapM fun f =>
              observing? (mkProjection args[numParams + 1]! f)
            if projs?.all Option.isSome then
              let rhs := (mkAppN args[numParams + 2]! (projs?.filterMap id)).headBeta
              if ← withNewMCtxDepth (isDefEq s rhs) then return some { expr := rhs, proof? := none }
    let some m ← matchMatcherApp? s | return none
    if m.discrs.size ≥ 1 then
      let mut projChanged := false
      let mut projDiscrs := #[]
      for d in m.discrs do
        let d0 := d.consumeMData
        let isProj := match d0 with
          | .proj .. => true
          | _ => d0.getAppFn.constName?.any env.isProjectionFn
        let d' ← if isProj then pure (← whnfR d0).headBeta else pure d0
        if d' != d0 then
          projDiscrs := projDiscrs.push d'
          projChanged := true
        else
          projDiscrs := projDiscrs.push d
      if projChanged then
        if let .reduced res ← reduceMatcher? { m with discrs := projDiscrs }.toExpr then
          let rhs := res.headBeta
          if ← withNewMCtxDepth (isDefEq s rhs) then return some { expr := rhs, proof? := none }
    unless m.discrs.size ≥ 1 && m.alts.size == 1 && m.remaining.isEmpty do return none
    unless ← lambdaTelescope m.motive fun xs b =>
        pure (!xs.any fun x => b.containsFVar x.fvarId!) do return none
    let mut changed := false
    let mut newDiscrs := #[]
    for d in m.discrs do
      let dTy ← whnfR (← inferType d)
      if let some structName := dTy.getAppFn.constName? then
        if isStructure env structName && !(← isProp dTy) then
          let vals? ← (getStructureFields env structName).mapM fun f =>
            observing? (mkProjection d f)
          if vals?.all Option.isSome then
            let ctor := getStructureCtor env structName
            let ctorApp := mkAppN (mkConst ctor.name dTy.getAppFn.constLevels!)
              (dTy.getAppArgs ++ vals?.filterMap id)
            if ← withNewMCtxDepth (isDefEq d ctorApp) then
              newDiscrs := newDiscrs.push ctorApp
              changed := true
              continue
      newDiscrs := newDiscrs.push d
    unless changed do return none
    if let .reduced res ← reduceMatcher? { m with discrs := newDiscrs }.toExpr then
      let rhs := res.headBeta
      if ← withNewMCtxDepth (isDefEq s rhs) then return some { expr := rhs, proof? := none }
    return none
  let cfg : Simp.Config :=
    { Simp.neutralConfig with dsimp := false, zetaHave := false, letToHave := true }
  let (res, _) ← Simp.main e (← Simp.mkContext (config := cfg))
    (methods := { pre := fun s => return match ← step? s with
      | some r => .visit r | none => .continue })
  return res.expr

/-- Allocate and prove a fresh `ComputableInPolyTime` subgoal using `recSolve`. -/
private def proveCompGoal (recSolve : MVarId → EngineM Unit)
    (dom outTy prog encIn encOut : Expr) : EngineM Expr := do
  let ty ← mkAppOptM ``ComputableInPolyTime #[dom, outTy, prog, encIn, encOut]
  let mv ← mkFreshExprMVar ty
  recSolve mv.mvarId!
  instantiateMVars mv

private partial def unfoldCompHead (e : Expr) : Expr :=
  let e := e.consumeMData
  if e.isAppOf ``Function.comp && e.getAppNumArgs ≥ 6 then
    let args := e.getAppArgs
    unfoldCompHead (mkAppN (mkApp args[3]! (mkApp args[4]! args[5]!)) args[6:]).headBeta
  else if e.isAppOf ``id && e.getAppNumArgs ≥ 2 then
    let args := e.getAppArgs
    unfoldCompHead (mkAppN args[1]! args[2:]).headBeta
  else
    e

/-- Ensure a program has one outer input lambda (without over-eta-expanding function-valued
results such as `fun a => a.1.constraint`) and unfold `Function.comp`/`id` at the head. -/
private def unwrapProgram (prog : Expr) : MetaM Expr := do
  let prog := prog.consumeMData
  let prog ← if prog.isLambda then Core.betaReduce prog
    else match ← whnfR (← inferType prog) with
      | .forallE n d _ bi =>
        withLocalDecl n bi d fun x => do mkLambdaFVars #[x] (← Core.betaReduce (mkApp prog x))
      | _ => Core.betaReduce prog
  lambdaBoundedTelescope prog 1 fun xs b => do
    let b := b.consumeMData
    let b' ←
      if b.isAppOfArity ``Function.comp 5 then
        match ← whnfR (← inferType b) with
        | .forallE n d _ bi =>
          withLocalDecl n bi d fun y => mkLambdaFVars #[y] (unfoldCompHead (mkApp b y))
        | _ => pure (unfoldCompHead b)
      else
        pure (unfoldCompHead b)
    if b' != b then mkLambdaFVars xs (← Core.betaReduce b') else pure prog

private partial def reduceProdBeta (e : Expr) : Expr :=
  match e with
  | .app f a =>
    let f := reduceProdBeta f
    let a := reduceProdBeta a
    if f.isLambda then reduceProdBeta (mkApp f a).headBeta
    else if f.isAppOfArity ``Prod.fst 2 && a.isAppOfArity ``Prod.mk 4 then a.getArg! 2
    else if f.isAppOfArity ``Prod.snd 2 && a.isAppOfArity ``Prod.mk 4 then a.getArg! 3
    else
      let app := mkApp f a
      if app.isAppOf ``Function.comp && app.getAppNumArgs ≥ 6 then
        let args := app.getAppArgs
        reduceProdBeta (mkAppN (mkApp args[3]! (mkApp args[4]! args[5]!)) args[6:])
      else if app.isAppOf ``id && app.getAppNumArgs ≥ 2 then
        let args := app.getAppArgs
        reduceProdBeta (mkAppN args[1]! args[2:])
      else app
  | .proj ``Prod 0 b =>
    let b := reduceProdBeta b
    if b.isAppOfArity ``Prod.mk 4 then b.getArg! 2 else .proj ``Prod 0 b
  | .proj ``Prod 1 b =>
    let b := reduceProdBeta b
    if b.isAppOfArity ``Prod.mk 4 then b.getArg! 3 else .proj ``Prod 1 b
  | .lam n d b bi => .lam n d (reduceProdBeta b) bi
  | .mdata m b => .mdata m (reduceProdBeta b)
  | _ => e

/-- Normalize a local or theorem certificate's program expression (`flattenStructMatches`,
`unwrapProgram`, optional `zetaReduce` on certificate-local `let`s, and `reduceProdBeta`) so its
true syntactic head is exposed for matching and tuple-argument inference. -/
private def normCertProg (e : Expr) : MetaM Expr := do
  let p ← unwrapProgram (← flattenStructMatches e)
  let p ← if (p.find? (·.isLet)).isSome then zetaReduce p else pure p
  return reduceProdBeta p

/-- Compose certificate `h` with `goal` directly or via `ComputableInPolyTime.comp'`, inferring
a tuple-shaped argument map guided by the `Prod.fst`/`Prod.snd` paths actually projected by `h`
(so opaque tuple `abbrev`s like `ExtTuple` are never split or unfolded). -/
private def applyCertWithArg (goal : MVarId) (h : Expr)
    (recSolve : MVarId → EngineM Unit) : EngineM Unit := do
  let rec extractProjPath (root : FVarId) : Expr → Option (List Bool)
    | .fvar fv => if fv == root then some [] else none
    | .mdata _ b => extractProjPath root b
    | .proj ``Prod 0 b => (extractProjPath root b).map (· ++ [false])
    | .proj ``Prod 1 b => (extractProjPath root b).map (· ++ [true])
    | .app f a =>
      if f.isAppOfArity ``Prod.fst 2 then (extractProjPath root a).map (· ++ [false])
      else if f.isAppOfArity ``Prod.snd 2 then (extractProjPath root a).map (· ++ [true])
      else none
    | _ => none
  let rec collectProjPaths (root : FVarId) (e : Expr) (acc : Array (List Bool)) :
      Array (List Bool) :=
    if !e.containsFVar root then acc
    else match extractProjPath root e with
    | some p => if acc.contains p then acc else acc.push p
    | none => match e with
      | .app f a => collectProjPaths root a (collectProjPaths root f acc)
      | .lam _ d b _ | .forallE _ d b _ => collectProjPaths root b (collectProjPaths root d acc)
      | .letE _ t v b _ =>
        collectProjPaths root b (collectProjPaths root v (collectProjPaths root t acc))
      | .mdata _ b | .proj _ _ b => collectProjPaths root b acc
      | _ => acc
  let rec mkArgMVar (fuel : Nat) (dom ty : Expr) (paths : Array (List Bool)) : MetaM Expr := do
    match fuel with
    | 0 => mkFreshExprMVar (← mkArrow dom ty)
    | fuel + 1 =>
      let ty ← whnfR ty
      if paths.any (!·.isEmpty) && ty.isAppOfArity ``Prod 2 then
        let leftPaths := paths.filterMap fun | false :: rest => some rest | _ => none
        let rightPaths := paths.filterMap fun | true :: rest => some rest | _ => none
        let a ← mkArgMVar fuel dom (ty.getArg! 0) leftPaths
        let b ← mkArgMVar fuel dom (ty.getArg! 1) rightPaths
        withLocalDeclD `x dom fun x => do
          mkLambdaFVars #[x] (← mkAppM ``Prod.mk #[mkApp a x, mkApp b x])
      else if ty.isConstOf ``PUnit then
        withLocalDeclD `x dom fun x => mkLambdaFVars #[x] (mkConst ``PUnit.unit ty.constLevels!)
      else mkFreshExprMVar (← mkArrow dom ty)
  let target := (← whnfR (← instantiateMVars (← goal.getType))).consumeMData
  let hty ← flattenStructMatches (← whnfR (← instantiateMVars (← inferType h))).consumeMData
  unless target.isAppOfArity ``ComputableInPolyTime 5 &&
      hty.isAppOfArity ``ComputableInPolyTime 5 do
    throwError "cert arity mismatch"
  if ← withTransparency .instances (isDefEq hty target) then goal.assign h; return
  let hty := (← instantiateMVars hty).consumeMData
  unless ← isEncDefEq hty.getAppArgs[4]! target.getAppArgs[4]! do
    throwError "cert output encoding mismatch"
  let dom := target.getAppArgs[0]!
  let prog ← unwrapProgram target.getAppArgs[2]!
  let certProg ← normCertProg hty.getAppArgs[2]!
  if ← withTransparency .instances (isDefEq certProg prog) then
    if ← isEncDefEq hty.getAppArgs[3]! target.getAppArgs[3]! then
      if ← isEncDefEq hty.getAppArgs[4]! target.getAppArgs[4]! then
        if ← isDefEq hty target then
          goal.assign h
          return
  let certDom := hty.getAppArgs[0]!
  let projPaths ← lambdaBoundedTelescope certProg 1 fun xs body =>
    if xs.size == 1 then pure (collectProjPaths xs[0]!.fvarId! body #[]) else pure #[]
  let arg ← mkArgMVar 32 dom certDom projPaths
  let composed ← withLocalDeclD `x dom fun x =>
    mkLambdaFVars #[x] (reduceProdBeta (mkApp certProg (mkApp arg x)))
  unless ← withTransparency .instances (isDefEq composed prog) do
    throwError "cert call mismatch"
  let arg ← instantiateMVars arg
  let argGoalTy ← mkAppOptM ``ComputableInPolyTime
    #[dom, certDom, arg, target.getAppArgs[3]!, hty.getAppArgs[3]!]
  if ← withNewMCtxDepth (withReducible (isDefEq argGoalTy target)) then throwError "no progress"
  let argMv ← mkFreshExprMVar argGoalTy
  recSolve argMv.mvarId!
  let argGoal ← instantiateMVars argMv
  let prf ← instantiateMVars (← mkAppM ``ComputableInPolyTime.comp' #[h, argGoal])
  unless ← isDefEq (← inferType prf) target do throwError "cert result mismatch"
  goal.assign prf

/-- Try resolving an unassigned metavariable dropped from a goal's local context (e.g. `Fin ?m`)
by exact local assumption. -/
def tryResolveDroppedMVar (mv : MVarId) : MetaM Bool := do
  if ← mv.isAssigned then return true
  let saved ← saveState
  try mv.withContext do mv.assumption; return true
  catch ex =>
    if ex.isInterrupt || ex.isRuntime then throw ex
    saved.restore; return false

/-- Try closing a quantified side goal (including conjunctions of growth bounds with an open
`?growth` metavariable) by directly applying a local hypothesis before or after unfolding
encodings via `simp`. -/
private def tryApplyLocalBound (goal : MVarId) : EngineM Bool :=
  tryStep <| Cslib.Tactic.withoutEncodingGuard do
    let tryApplyOn (sg : MVarId) : EngineM Bool := sg.withContext do
      if ← tryStep sg.assumption then return true
      let mut decls : Array LocalDecl := #[]
      for decl in ← getLCtx do
        if !decl.isImplementationDetail then decls := decls.push decl
      for decl in decls.reverse do
        if ← tryStep (do
            let rem ← sg.apply decl.toExpr
            unless rem.isEmpty do throwError "") then
          return true
      return false
    let tryClose (g : MVarId) : EngineM Bool := do
      if ← tryApplyOn g then return true
      tryStep do
        let rem ← g.applyConst ``And.intro
        for sg in rem do
          unless ← tryApplyOn sg do throwError "unsolved conjunct"
    let (_, g) ← goal.intros
    if ← tryClose g then return
    let (res?, _) ← Lean.Meta.simpTarget g (← Simp.mkContext)
    let some g := res? | return
    unless ← tryClose g do throwError "no matching local bound"

/-- Discharge a non-`ComputableInPolyTime` side goal (growth bounds, `PolyBounded`, `≤`, `P`). -/
private def dischargeSideGoal (goal : MVarId) : EngineM Unit := goal.withContext do
  if ← goal.isAssigned then return
  let ty ← instantiateMVars (← goal.getType)
  if ty.isAppOf ``ListEncoding || ty.isAppOf ``SizedListEncoding then
    Internal.synthListInterface goal; return
  if (← isClass? ty).isSome then
    if let some inst ← synthInstance? ty then goal.assign inst; return
  if ← tryStep goal.assumption then return
  if ← tryStep (do
      let rem ← goal.applyConst ``Nat.le_refl
      unless rem.isEmpty do throwError "") then return
  if ← tryStep (do
      let rem ← goal.applyConst ``Eq.refl
      unless rem.isEmpty do throwError "") then return
  if ← tryApplyLocalBound goal then return
  if ← tryStep (do
      let rem ← (Lean.Elab.Tactic.run goal <| Term.withoutErrToSorry <| withoutRecover <|
        Cslib.Tactic.withoutEncodingGuard do
          evalTactic (← `(tactic| fun_prop (config := { maxSteps := 64 })))).run'
      unless rem.isEmpty do throwError "fun_prop left goals"
      if ← proofUsesGlobalRawTidy (mkMVar goal) then
        throwError "side-goal fun_prop used global raw tidy rule") then return
  if ← tryStep (do
      let rem ← (Lean.Elab.Tactic.run goal <| Term.withoutErrToSorry <| withoutRecover <|
        Cslib.Tactic.withoutEncodingGuard do
          evalTactic (← `(tactic| solve
            | (intros; assumption)
            | (intros; omega)
            | (intros; simp_all; all_goals first | assumption | omega | trivial)
            | (intros; simp_all; constructor <;> omega)
            | (intro _ b; cases b <;> simp_all <;> omega)))).run'
      unless rem.isEmpty do throwError "side goal remained") then return
  if !(← instantiateMVars (← goal.getType)).hasExprMVar then
    if ← tryStep (do
        let rem ← (Lean.Elab.Tactic.run goal <| Term.withoutErrToSorry <| withoutRecover <|
          Cslib.Tactic.withoutEncodingGuard do
            evalTactic (← `(tactic| grind))).run'
        unless rem.isEmpty do throwError "grind left goals"
        if ← proofUsesGlobalRawTidy (mkMVar goal) then
          throwError "grind used global raw tidy rule") then return
  throwError "polytime: could not discharge side goal{indentExpr ty}"

/-- Solve subgoals produced by rule application, ordering eager premises first, deferring
metavariable-output constants and typeclasses until siblings fix encodings, and rejecting fresh
unassigned encoding metavariables. -/
private def solveSubgoals (recSolve : MVarId → EngineM Unit) (sgs : List MVarId)
    (eagerNames : Array Name := #[]) (parentMVars : Array MVarId := #[]) : EngineM Unit := do
  let isConstMVarOut (ty : Expr) : MetaM Bool := do
    let ty := (← whnfR ty).consumeMData
    unless ty.isAppOfArity ``ComputableInPolyTime 5 do return false
    unless (← instantiateMVars ty.getAppArgs[4]!).hasExprMVar do return false
    let prog ← unwrapProgram ty.getAppArgs[2]!
    lambdaBoundedTelescope prog 1 fun xs b =>
      pure (xs.size == 1 && !b.consumeMData.containsFVar xs[0]!.fvarId!)
  let mut eager := #[]
  let mut rest := #[]
  for sg in sgs do
    if ← sg.isAssigned then continue
    let tag ← sg.getTag
    if eagerNames.any (fun nm => tag == nm || nm.isSuffixOf tag) then
      eager := eager.push sg
    else
      rest := rest.push sg
  let ordered := eager ++ rest
  let mut constDeferred := #[]
  let mut listDeferred := #[]
  let mut deferred := #[]
  for sg in ordered do
    if ← sg.isAssigned then continue
    let ty ← instantiateMVars (← sg.getType)
    if ty.isAppOf ``ListEncoding || ty.isAppOf ``SizedListEncoding then
      listDeferred := listDeferred.push sg
    else if (← isClass? ty).isSome || !(← isProp ty) then
      deferred := deferred.push sg
    else if ← sg.withContext (isConstMVarOut ty) then
      constDeferred := constDeferred.push sg
    else
      recSolve sg
  for sg in listDeferred do
    if !(← sg.isAssigned) then Internal.synthListInterface sg
  for sg in constDeferred do
    if !(← sg.isAssigned) then recSolve sg
  for dg in deferred do
    if ← dg.isAssigned then continue
    dg.withContext do
      let ty ← instantiateMVars (← dg.getType)
      if (← isClass? ty).isSome then
        if let some inst ← synthInstance? ty then dg.assign inst
        else throwError "polytime: undetermined instance{indentExpr ty}"
      else if (← whnfR ty).isAppOfArity ``Function.Embedding 2 then
        let domTy := (← whnfR ty).getAppArgs[0]!
        let escapesToParent ← parentMVars.anyM fun pm => do
          if pm == dg then return true
          let v ← instantiateMVars (mkMVar pm)
          return v.hasExprMVar && (← getMVars v).contains dg
        if escapesToParent then
          -- An unconstrained encoding metavariable belonging to (or assigned into) the enclosing
          -- goal (e.g. `have h := f.comp (by polytime)`) is resolved by the caller's elaboration.
          pure ()
        else if (← getEnv).contains `Turing.MultiTapeTM.encFinite then
          if let some finInst ← synthInstance? (← mkAppM ``Finite #[domTy]) then
            let enc ← mkAppOptM `Turing.MultiTapeTM.encFinite #[domTy, finInst]
            unless ← isDefEq (mkMVar dg) enc do
              throwError "polytime: incompatible finite encoding{indentExpr ty}"
          else throwError "polytime: undetermined encoding{indentExpr ty}"
        else throwError "polytime: undetermined encoding{indentExpr ty}"
      else throwError "polytime: undetermined parameter{indentExpr ty}"

/-- Match local certificates (direct, implied by local facts, or composed via
`applyCertWithArg`). -/
private def tryLocalCall (goal : MVarId) (recSolve : MVarId → EngineM Unit) : EngineM Bool :=
  goal.withContext do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  unless target.isAppOfArity ``ComputableInPolyTime 5 do return false
  -- Fast exact local match (also resolves an open program metavariable like `?W` via `hW`)
  if ← tryStep (withReducible goal.assumption) then return true
  let prog ← unwrapProgram target.getAppArgs[2]!
  let (head, headName?) ← lambdaBoundedTelescope prog 1 fun _ b => do
    let b := b.consumeMData
    let h? ← programHeadName? b
    pure (b.getAppFn, h?.map Prod.fst)
  let mut exactCandidates : Array Expr := #[]
  let mut headCandidates : Array Expr := #[]
  let mut impCandidates : Array Expr := #[]
  let mut fallbackCandidates : Array Expr := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let dty := (← whnfR (← instantiateMVars decl.type).consumeMData).consumeMData
    if dty.isAppOfArity ``ComputableInPolyTime 5 then
      if ← withNewMCtxDepth (withReducible (isDefEq dty target)) then
        exactCandidates := exactCandidates.push decl.toExpr
      else
        let certProg ← normCertProg dty.getAppArgs[2]!
        let (certHead, certHeadName?) ← lambdaBoundedTelescope certProg 1 fun _ b => do
          let b := b.consumeMData
          let h? ← programHeadName? b
          pure (b.getAppFn, h?.map Prod.fst)
        if certHead == head || (headName?.isSome && certHeadName? == headName?) ||
            (certHead.isLambda && head.isLambda) then
          headCandidates := headCandidates.push decl.toExpr
        else
          fallbackCandidates := fallbackCandidates.push decl.toExpr
    else if dty.isForall then
      let (_, _, concl) ← forallMetaTelescope dty
      let conclW := (← whnfR concl).consumeMData
      if conclW.isAppOfArity ``ComputableInPolyTime 5 then
        let impProg ← unwrapProgram conclW.getAppArgs[2]!
        let impHeadName? ← lambdaBoundedTelescope impProg 1 fun _ b => do
          let b := b.consumeMData
          if b.getAppFn.isMVar then return none
          return (← programHeadName? b).map Prod.fst
        let headCompat := match impHeadName?, headName? with
          | some ih, some th => ih == th
          | _, _ => true
        if headCompat then
          impCandidates := impCandidates.push decl.toExpr
  let parentMVars ← getMVars target
  for h in exactCandidates.reverse do
    if ← tryStep (do
        if ← withReducible (isDefEq (← inferType h) target) then goal.assign h
        else throwError "") then
      return true
  for h in impCandidates.reverse do
    if ← tryStep do
        let sgs ← withTransparency .instances (goal.apply h)
        for sg in sgs do
          if !(← sg.isAssigned) then
            discard <| tryStep (withReducible sg.assumption)
        solveSubgoals recSolve sgs #[] parentMVars
    then return true
  for h in headCandidates.reverse do
    if ← tryStep (applyCertWithArg goal h recSolve) then return true
  -- Fallback exact match when both encodings unify. Default transparency is used only when the
  -- target's head is a non-projection, non-blocked, non-upstream, non-class definition (e.g. an
  -- uncertified wrapper like `intervalTables` def-eq to a local `iterateWith` cert), preventing
  -- unrelated local certs from unfolding `HMul`/`HAdd`/`HPow`/`List.getD` against each other.
  let env ← getEnv
  let isProdHead := head.isConstOf ``Prod.fst || head.isConstOf ``Prod.snd ||
    (match head with | .proj ``Prod _ _ => true | _ => false)
  let isBlockedHead ← match headName? with
    | some nm => pure ((← getReducibilityStatus nm) == .irreducible)
    | none => pure false
  let isClassOrCoreHead := match headName? with
    | some nm =>
      (env.getProjectionFnInfo? nm).any (·.fromClass) ||
        #[``List.getD, ``List.map, ``List.foldl, ``List.take, ``List.drop, ``List.cons,
          ``List.append, ``List.range, ``Option.getD, ``Option.elim, ``Option.map,
          ``Nat.iterate, ``ite, ``decide].contains nm
    | none => false
  let allowDefaultFallback :=
    !isProdHead && !isBlockedHead && !head.isFVar && !isClassOrCoreHead
  for h in fallbackCandidates.reverse do
    if ← tryStep do
        let hty ← inferType h
        let htyW := (← whnfR (← instantiateMVars hty)).consumeMData
        unless htyW.isAppOfArity ``ComputableInPolyTime 5 do throwError ""
        unless ← isEncDefEq htyW.getAppArgs[4]! target.getAppArgs[4]! do throwError ""
        unless ← isEncDefEq htyW.getAppArgs[3]! target.getAppArgs[3]! do throwError ""
        let eqOk ←
          if allowDefaultFallback then isDefEq hty target
          else withTransparency .instances (isDefEq hty target)
        unless eqOk do throwError ""
        goal.assign h
    then return true
  return false

/-- Peel consecutive top-level `let` bindings, sharing any certifiable binding that depends on the
input and occurs `≥ 2` times via `comp'` + `prod`. Prefers the stronger encoding (`encUnary` over
`encNat`, `encBits` over `encList encBool`) and commits once `hv` succeeds (with a single
whole-chain inline fallback when `shareLets` is disabled) to avoid exponential `2^k` backtracking
across long `let`-chains. -/
private def peelOrShareLet (goal : MVarId) (shareLets : Bool) (allowFallback : Bool)
    (recShareSolve : MVarId → EngineM Unit)
    (recSolveNoShare : MVarId → EngineM Unit) :
    EngineM (Option MVarId) := goal.withContext do
  let rec headBetaM (fuel : Nat) (e : Expr) : Expr :=
    match fuel with
    | 0 => e.consumeMData
    | fuel + 1 =>
      let e := e.consumeMData
      match e with
      | .app f a =>
        let f' := headBetaM fuel f
        if f'.isLambda then headBetaM fuel (mkApp f' a).headBeta
        else if f' != f then mkApp f' a else e
      | _ => e
  let env ← getEnv
  let rec isProjChain (x : FVarId) : Expr → Bool
    | .fvar fv => fv == x
    | .mdata _ b | .proj _ _ b => isProjChain x b
    | .app f a =>
      match f.getAppFn.constName? with
      | some fn =>
        (fn == ``Prod.fst || fn == ``Prod.snd || env.isProjectionFn fn) && isProjChain x a
      | none =>
        -- Local function argument applied to `x` (e.g. `hx : x : α → S` in `(x a).inputs`)
        f.isFVar && isProjChain x a
    | _ => false
  let rec countOcc (fv : FVarId) (e : Expr) (acc : Nat := 0) : Nat :=
    if acc ≥ 2 || !e.hasFVar then acc
    else match e with
    | .fvar id => if id == fv then acc + 1 else acc
    | .app f a => countOcc fv a (countOcc fv f acc)
    | .lam _ d b _ | .forallE _ d b _ => countOcc fv b (countOcc fv d acc)
    | .letE _ t v b _ => countOcc fv b (countOcc fv v (countOcc fv t acc))
    | .mdata _ b | .proj _ _ b => countOcc fv b acc
    | _ => acc
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  unless target.isAppOfArity ``ComputableInPolyTime 5 do return some goal
  let args := target.getAppArgs
  let dom := args[0]!
  let encIn := args[3]!
  let prog ← unwrapProgram args[2]!
  let listBool := mkApp (mkConst ``List [Level.zero]) (mkConst ``Bool)
  let tryCertLetVal (t vFn : Expr) : EngineM (Option (Expr × Expr)) := do
    let tW ← whnfR t
    let tryWithEnc (encMid : Expr) : EngineM (Option (Expr × Expr)) := do
      let saved ← Meta.saveState
      try
        let hv ← proveCompGoal recShareSolve dom t vFn encIn encMid
        let encMid ← instantiateMVars encMid
        if encMid.hasExprMVar then throwError "undetermined let encoding"
        return some (hv, encMid)
      catch ex =>
        if ex.isInterrupt || ex.isRuntime then throw ex
        saved.restore
        return none
    -- Prefer stronger representations (`encUnary` coerces to `encNat`; `encBits` coerces to
    -- `encList encBool`) so shared bindings stay usable in both unary and binary sites. Skip
    -- `encUnary` first for exponential `HPow.hPow` expressions that require binary output.
    if tW.isConstOf ``Nat then
      let isPow ← lambdaBoundedTelescope vFn 1 fun _ vb =>
        pure (vb.consumeMData.isAppOf ``HPow.hPow)
      if isPow then
        if let some res ← tryWithEnc (mkConst ``encNat) then return some res
      if let some res ← tryWithEnc (mkConst ``encUnary) then return some res
      if !isPow then
        if let some res ← tryWithEnc (mkConst ``encNat) then return some res
    else if tW.isAppOfArity ``List 1 && tW.getAppArgs[0]!.isConstOf ``Bool then
      if let some res ← tryWithEnc (mkConst ``encBits) then return some res
    let encMid ← mkFreshExprMVar (← mkAppM ``Function.Embedding #[t, listBool])
    tryWithEnc encMid
  let (closed, newProg?) ← lambdaBoundedTelescope prog 1 fun xs b => do
    unless xs.size == 1 do return (false, none)
    let x := xs[0]!
    let mut cur := headBetaM 64 b
    let mut peeled := cur != b.consumeMData
    while true do
      cur := headBetaM 64 cur
      let .letE _ t v body _ := cur | break
      let eligible ←
        if !shareLets || !v.hasFVar || v == x || isProjChain x.fvarId! v ||
            !v.containsFVar x.fvarId! || t.containsFVar x.fvarId! || t.hasExprMVar then
          pure false
        else if (← whnf (← inferType t)) != Expr.sort (Level.succ Level.zero) then pure false
        else withLocalDeclD `y t fun y =>
          pure (countOcc y.fvarId! (body.instantiate1 y) ≥ 2)
      if eligible then
        let vFn ← mkLambdaFVars xs v
        let pairTy ← mkAppM ``Prod #[dom, t]
        let bFn ← withLocalDeclD `p pairTy fun p => do
          let p1 ← mkAppM ``Prod.fst #[p]
          let p2 ← mkAppM ``Prod.snd #[p]
          mkLambdaFVars #[p] ((body.instantiate1 p2).replaceFVar x p1)
        if let some (hv, encMid) ← tryCertLetVal t vFn then
          if ← tryStep do
              let newArgs := (args.set! 0 pairTy)
                |>.set! 3 (← mkAppM ``encProd #[encIn, encMid])
                |>.set! 2 bFn
              let hb ← mkFreshExprMVar (mkAppN target.getAppFn newArgs)
              recShareSolve hb.mvarId!
              let hpair ← mkAppM ``ComputableInPolyTime.prod
                #[← mkAppOptM ``ComputableInPolyTime.id' #[dom, encIn], hv]
              let prf ← mkAppM ``ComputableInPolyTime.comp' #[← instantiateMVars hb, hpair]
              goal.assign prf
          then return (true, none)
          -- Sharing failed after `hv` succeeded: inside a nested speculative `recShareSolve`
          -- (`!allowFallback`), unwind directly to the outermost `let` so we run the whole-chain
          -- inline fallback at most once instead of O(k) doomed intermediate retries.
          if allowFallback then
            if ← tryStep do
                let mut inlineCur := headBetaM 64 (body.instantiate1 v)
                while true do
                  inlineCur := headBetaM 64 inlineCur
                  let .letE _ _ iv ib _ := inlineCur | break
                  inlineCur := headBetaM 64 (ib.instantiate1 iv)
                let inlineProg ← mkLambdaFVars xs inlineCur
                let inlineTarget := mkAppN target.getAppFn (args.set! 2 inlineProg)
                let g' ← goal.replaceTargetDefEq inlineTarget
                recSolveNoShare g'
            then return (true, none)
          throwError "polytime: let-sharing and inline fallback both failed"
      cur := headBetaM 64 (body.instantiate1 v)
      peeled := true
    if peeled then return (false, some (← mkLambdaFVars xs cur))
    return (false, none)
  if closed then return none
  let some newProg := newProg? | return some goal
  let newTarget := mkAppN target.getAppFn (args.set! 2 newProg)
  return some (← goal.replaceTargetDefEq newTarget)

private def isNatArithOrCmpRule (r : Name) : Bool :=
  #[``ComputableInPolyTime.unary_add', `Turing.MultiTapeTM.ComputableInPolyTime.binary_add',
    ``ComputableInPolyTime.unary_sub', `Turing.MultiTapeTM.ComputableInPolyTime.binary_sub',
    ``ComputableInPolyTime.unary_mul', ``ComputableInPolyTime.binary_mul',
    ``ComputableInPolyTime.unary_div', `Turing.MultiTapeTM.ComputableInPolyTime.binary_div',
    ``ComputableInPolyTime.unary_mod', `Turing.MultiTapeTM.ComputableInPolyTime.binary_mod',
    ``ComputableInPolyTime.unary_lt', `Turing.MultiTapeTM.ComputableInPolyTime.binary_lt',
    ``ComputableInPolyTime.unary_le', ``ComputableInPolyTime.binary_le'].contains r

private def tryRuleOn (recSolve : MVarId → EngineM Unit) (g : MVarId) (r : Name)
    (eager : Array Name := #[]) : EngineM Bool := do
  unless (← getEnv).contains r do return false
  let appliedInstRef ← IO.mkRef false
  if ← tryStep do
      let parentMVars ← g.withContext do getMVars (← instantiateMVars (← g.getType))
      let sgs ← withTransparency .instances (g.applyConst r { allowSynthFailures := true })
      appliedInstRef.set true
      solveSubgoals recSolve sgs eager parentMVars
  then return true
  if ← appliedInstRef.get then return false
  -- Skip default-transparency retry on `Nat` arithmetic/comparison rules unless an encoding has
  -- an unfoldable alias, avoiding `HAdd`/`HMul`/`Nat.rec` unfolding on unary/binary mismatches.
  if isNatArithOrCmpRule r then
    let hasAlias ← g.withContext do
      let ty := (← instantiateMVars (← g.getType)).consumeMData
      unless ty.isAppOfArity ``ComputableInPolyTime 5 do return false
      let env ← getEnv
      return (← hasUnfoldableEncAlias env ty.getAppArgs[3]!) ||
        (← hasUnfoldableEncAlias env ty.getAppArgs[4]!)
    unless hasAlias do return false
  tryStep do
    let parentMVars ← g.withContext do getMVars (← instantiateMVars (← g.getType))
    let sgs ← g.applyConst r { allowSynthFailures := true }
    solveSubgoals recSolve sgs eager parentMVars

private def tryRulesOn (recSolve : MVarId → EngineM Unit) (g : MVarId) (rs : Array Name)
    (eager : Array Name := #[]) : EngineM Bool :=
  rs.anyM fun r => tryRuleOn recSolve g r eager

/-- Apply registered `@[program_certificate]` rules for the goal's efficiency key, respecting
eager-premise ordering, and return `(solved, triedRules)`. -/
private def tryProgramCertificates (goal : MVarId) (recSolve : MVarId → EngineM Unit)
    (tried : NameSet) : EngineM (Bool × NameSet) := goal.withContext do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  let some key ← (observing? (Cslib.Tactic.efficiencyKey target) : MetaM _)
    | return (false, tried)
  let env ← getEnv
  let certs := (Cslib.Tactic.certificateExt.getState env).getD key #[]
  let mut tried := tried
  let parentMVars ← getMVars target
  let targetEncOutMVar :=
    target.isAppOfArity ``ComputableInPolyTime 5 &&
      (← instantiateMVars target.getAppArgs[4]!).hasExprMVar
  for (certName, eager) in certs.reverse do
    if certName == ``ComputableInPolyTime.foldlWithInput_of_bounded_growth ||
        certName == ``ComputableInPolyTime.iterateWithInput_of_bounded_growth then
      continue
    -- On an open output-encoding metavariable (`?encOut`), defer binary `Nat` arithmetic
    -- certificates to Step 9 so strictly stronger `encUnary` is attempted before locking `?encOut`
    -- to `encNat` (since `encUnary` coerces to `encNat` via `unary_to_binary`, never the reverse).
    if targetEncOutMVar &&
        (certName == `Turing.MultiTapeTM.ComputableInPolyTime.binary_add' ||
          certName == `Turing.MultiTapeTM.ComputableInPolyTime.binary_sub' ||
          certName == `Turing.MultiTapeTM.ComputableInPolyTime.binary_div' ||
          certName == `Turing.MultiTapeTM.ComputableInPolyTime.binary_mod') then
      continue
    if tried.contains certName then continue
    let some info := env.find? certName | continue
    if ← typeHasRawTidyPremise info.type then continue
    let appliedInstRef ← IO.mkRef false
    if ← tryStep do
        let sgs ← withTransparency .instances
          (goal.applyConst certName { allowSynthFailures := true })
        appliedInstRef.set true
        for sg in sgs do
          let sgTy ← instantiateMVars (← sg.getType)
          if ← withNewMCtxDepth (withReducible (isDefEq sgTy target)) then
            throwError "no progress"
        solveSubgoals recSolve sgs eager parentMVars
    then return (true, tried)
    if ← appliedInstRef.get then
      tried := tried.insert certName
    else if !isNatArithOrCmpRule certName then
      let allowDefault ←
        if target.isAppOfArity ``ComputableInPolyTime 5 then
          let prog ← unwrapProgram target.getAppArgs[2]!
          let headName? ← lambdaTelescope prog fun _ b =>
            return (← programHeadName? b).map Prod.fst
          match headName? with
          | some hn =>
            pure (!((env.getProjectionFnInfo? hn).any (·.fromClass)) && !isUpstreamConst env hn)
          | none => pure true
        else pure true
      if allowDefault then
        let appliedRef ← IO.mkRef false
        if ← tryStep do
            let sgs ← goal.applyConst certName { allowSynthFailures := true }
            appliedRef.set true
            for sg in sgs do
              let sgTy ← instantiateMVars (← sg.getType)
              if ← withNewMCtxDepth (withReducible (isDefEq sgTy target)) then
                throwError "no progress"
            solveSubgoals recSolve sgs eager parentMVars
        then return (true, tried)
        if ← appliedRef.get then
          tried := tried.insert certName
  return (false, tried)

/-- Apply registered `@[fun_prop]` theorems for the head constant of `prog`, skipping already-tried
rules and any rule with internal tidy premises, and return `(solved, triedRules)`. -/
private def tryFunPropHead (goal : MVarId) (recSolve : MVarId → EngineM Unit)
    (tried : NameSet) (allowFallback : Bool := true) : EngineM (Bool × NameSet) :=
  goal.withContext do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  unless target.isAppOfArity ``ComputableInPolyTime 5 do return (false, tried)
  let prog ← unwrapProgram target.getAppArgs[2]!
  let headInfo? ← lambdaTelescope prog fun _ b => programHeadName? b
  let some (headName, reducedName?) := headInfo? | return (false, tried)
  if #[``Prod.mk, ``Prod.fst, ``Prod.snd, ``ite].contains headName then
    return (false, tried)
  let env ← getEnv
  let mut thms ← Mathlib.Meta.FunProp.getTheoremsForFunction headName ``ComputableInPolyTime
  if thms.isEmpty then
    if let some reducedName := reducedName? then
      if reducedName != headName then
        thms ← Mathlib.Meta.FunProp.getTheoremsForFunction reducedName ``ComputableInPolyTime
  let mut filtered : Array Mathlib.Meta.FunProp.FunctionTheorem := #[]
  let mut tried := tried
  let encOutExpr ← instantiateMVars target.getAppArgs[4]!
  let orderedThms :=
    let base := (thms.reverse.toList.mergeSort fun a b => a.priority ≥ b.priority)
    if headName == ``List.range && !encOutExpr.isMVar && encOutExpr.hasExprMVar then
      let (uRange, other) :=
        base.partition fun t => t.thmOrigin.name == ``ComputableInPolyTime.range
      (uRange ++ other).toArray
    else base.toArray
  for thm in orderedThms do
    let thmName := thm.thmOrigin.name
    if tried.contains thmName then continue
    if let some info := env.find? thmName then
      if ← typeHasRawTidyPremise info.type then continue
    filtered := filtered.push thm
  let parentMVars ← getMVars target
  let mut appliedInPass1 : NameSet := {}
  for thm in filtered do
    let appliedRef ← IO.mkRef false
    let applyStep : EngineM Unit := do
      let proof ← thm.getProof
      let sgs ← withTransparency .instances (goal.apply proof { allowSynthFailures := true })
      appliedRef.set true
      for sg in sgs do
        let sgTy ← instantiateMVars (← sg.getType)
        if ← withNewMCtxDepth (withReducible (isDefEq sgTy target)) then
          throwError "no progress"
      solveSubgoals recSolve sgs #[] parentMVars
    if ← tryStep applyStep then return (true, tried)
    if ← appliedRef.get then
      appliedInPass1 := appliedInPass1.insert thm.thmOrigin.name
    if ← tryStep do
        let proof ← thm.getProof
        let (mvars, _, concl) ← forallMetaTelescope (← instantiateMVars (← inferType proof))
        let concl := (← whnfR concl).consumeMData
        unless concl.isAppOfArity ``ComputableInPolyTime 5 do
          throwError "pred mismatch"
        -- Compose base certificates (including polymorphic combinators such as `sumInl`, `sumInr`,
        -- and `listIsEmpty`), skipping `'`-composition rules that already take a
        -- `ComputableInPolyTime` premise and apply directly above.
        let hasPolyPremise ← mvars.anyM fun mv => do
          pure ((← whnfR (← inferType mv)).consumeMData.isAppOf ``ComputableInPolyTime)
        if hasPolyPremise then
          throwError "composition rule"
        applyCertWithArg goal (mkAppN proof mvars) recSolve
        solveSubgoals recSolve (mvars.toList.map (·.mvarId!)) #[] parentMVars
    then return (true, tried)
  -- Fallback at default transparency only when the head is a non-upstream, non-class definition
  -- with a small theorem set and `.instances` unification itself failed (e.g. parametric
  -- specialization defs like `paramShift`), never unfolding upstream operators like `HPow.hPow`
  -- against `Nat.clog`/`Nat.rec` and never re-running a theorem whose `goal.apply` succeeded.
  let isClassProj := (env.getProjectionFnInfo? headName).any (·.fromClass)
  let isUpstreamHead := isUpstreamConst env headName
  if allowFallback && filtered.size ≤ 4 && !isClassProj && !isUpstreamHead then
    for thm in filtered do
      if appliedInPass1.contains thm.thmOrigin.name then continue
      if ← tryStep do
          let proof ← thm.getProof
          let sgs ← goal.apply proof { allowSynthFailures := true }
          for sg in sgs do
            let sgTy ← instantiateMVars (← sg.getType)
            if ← withNewMCtxDepth (withReducible (isDefEq sgTy target)) then
              throwError "no progress"
          solveSubgoals recSolve sgs #[] parentMVars
      then return (true, tried)
  for thm in filtered do
    tried := tried.insert thm.thmOrigin.name
  return (false, tried)

/-- Apply pure `apply` rules registered in the `PolyTime` Aesop rule set (including downstream
`attribute [local aesop ... apply (rule_sets := [PolyTime])]`) directly via `DiscrTree` lookup in
`MetaM`, without invoking Aesop search and while enforcing the plain raw-tidy boundary. -/
private def tryAesopApplyRules (goal : MVarId) (recSolve : MVarId → EngineM Unit)
    (tried : NameSet) : EngineM Bool := goal.withContext do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  let env ← getEnv
  let (ext, _, _, _, _) ← Aesop.Frontend.getGlobalRuleSetData `PolyTime
  let st := ext.getState env
  let mut cands : Array Name := #[]
  let mut seen := tried
  for r in (← st.safeRules.byTarget.getUnify target) do
    if r.name.builder == .apply && !st.erased.contains r.name && !seen.contains r.name.name then
      seen := seen.insert r.name.name
      cands := cands.push r.name.name
  for r in (← st.unsafeRules.byTarget.getUnify target) do
    if r.name.builder == .apply && !st.erased.contains r.name && !seen.contains r.name.name then
      seen := seen.insert r.name.name
      cands := cands.push r.name.name
  let goalHeadInfo? ←
    if target.isAppOfArity ``ComputableInPolyTime 5 then
      let prog ← unwrapProgram target.getAppArgs[2]!
      lambdaTelescope prog fun _ b => programHeadName? b
    else pure none
  let parentMVars ← getMVars target
  for nm in cands do
    let some info := env.find? nm | continue
    if ← typeHasRawTidyPremise info.type then continue
    -- Never apply a structure-constructor rule (e.g. `*_mk_polyTime`) to a non-constructor goal;
    -- structure-eta unification would otherwise ping-pong `f x ↦ S.mk (f x).1 ... ↦ f x`.
    let ctorMismatch ← forallTelescopeReducing info.type fun _ concl => do
      let concl := (← whnfR concl).consumeMData
      unless concl.isAppOfArity ``ComputableInPolyTime 5 do return false
      let rProg ← unwrapProgram concl.getAppArgs[2]!
      let some (rHead, _) ← lambdaTelescope rProg fun _ b => programHeadName? b | return false
      unless env.isConstructor rHead do return false
      return match goalHeadInfo? with
        | some (gh, gr?) => gh != rHead && gr? != some rHead
        | none => true
    if ctorMismatch then continue
    if ← tryStep do
        let sgs ← withTransparency .instances (goal.applyConst nm { allowSynthFailures := true })
        for sg in sgs do
          let sgTy ← instantiateMVars (← sg.getType)
          if ← withNewMCtxDepth (withReducible (isDefEq sgTy target)) then
            throwError "no progress"
        solveSubgoals recSolve sgs #[] parentMVars
    then return true
  return false

/-- Unprimed pair-form `@[fun_prop]` twin of a Step 9 primed combinator rule, skipped in Step 10
after its primed counterpart runs to avoid `2^n` backtracking on expression trees. -/
private def unprimedTwin? : Name → Option Name
  | ``ComputableInPolyTime.unary_add' => some ``ComputableInPolyTime.unary_add
  | `Turing.MultiTapeTM.ComputableInPolyTime.binary_add' =>
    some `Turing.MultiTapeTM.ComputableInPolyTime.binary_add
  | ``ComputableInPolyTime.unary_sub' => some ``ComputableInPolyTime.unary_sub
  | `Turing.MultiTapeTM.ComputableInPolyTime.binary_sub' =>
    some `Turing.MultiTapeTM.ComputableInPolyTime.binary_sub
  | ``ComputableInPolyTime.unary_mul' => some ``ComputableInPolyTime.unary_mul
  | ``ComputableInPolyTime.binary_mul' => some `Turing.MultiTapeTM.ComputableInPolyTime.binary_mul
  | ``ComputableInPolyTime.unary_div' => some ``ComputableInPolyTime.unary_div
  | `Turing.MultiTapeTM.ComputableInPolyTime.binary_div' =>
    some `Turing.MultiTapeTM.ComputableInPolyTime.binary_div
  | ``ComputableInPolyTime.unary_mod' => some ``ComputableInPolyTime.unary_mod
  | `Turing.MultiTapeTM.ComputableInPolyTime.binary_mod' =>
    some `Turing.MultiTapeTM.ComputableInPolyTime.binary_mod
  | ``ComputableInPolyTime.unary_lt' => some ``ComputableInPolyTime.unary_lt
  | `Turing.MultiTapeTM.ComputableInPolyTime.binary_lt' =>
    some `Turing.MultiTapeTM.ComputableInPolyTime.binary_lt
  | ``ComputableInPolyTime.unary_le' => some ``ComputableInPolyTime.unary_le
  | ``ComputableInPolyTime.binary_le' => some `Turing.MultiTapeTM.ComputableInPolyTime.binary_le
  | ``ComputableInPolyTime.bool_and' => some ``ComputableInPolyTime.bool_and
  | ``ComputableInPolyTime.bool_or' => some ``ComputableInPolyTime.bool_or
  | ``ComputableInPolyTime.listAppend' => some ``ComputableInPolyTime.listAppend
  | ``ComputableInPolyTime.cons' => some ``ComputableInPolyTime.cons
  | ``ComputableInPolyTime.listGetDWithInput => some ``ComputableInPolyTime.listGetD
  | ``ComputableInPolyTime.bitsGetDWithInput => some ``ComputableInPolyTime.bitsGetD
  | _ => none

/-- Syntax-directed rule table for core combinators. -/
private def compRuleTable (outTy encOut : Expr) : Array (Name × Array Name × Array Name) :=
  let isListBool := outTy.isAppOfArity ``List 1 && outTy.getAppArgs[0]!.isConstOf ``Bool
  let bits := encOut.isConstOf ``encBits
  let bitsOrMVar := bits || (isListBool && encOut.hasExprMVar)
  let natOrMVar := encOut.isConstOf ``encNat || encOut.hasExprMVar
  let unaryOrMVar := encOut.isConstOf ``encUnary || encOut.hasExprMVar
  let natPair (u b : Name) :=
    (if unaryOrMVar then #[u] else #[]) ++ (if natOrMVar then #[b] else #[])
  let bitsOrList (b l : Name) :=
    (if bitsOrMVar then #[b] else #[]) ++ (if !bits then #[l] else #[])
  #[ (``Prod.mk, #[``ComputableInPolyTime.prod], #[]),
     (``Bool.and, #[``ComputableInPolyTime.bool_and'], #[]),
     (``Bool.or, #[``ComputableInPolyTime.bool_or'], #[]),
     (``BEq.beq, #[``ComputableInPolyTime.beq], #[]),
     (``bne, #[``ComputableInPolyTime.bne], #[]),
     (``HAdd.hAdd, natPair ``ComputableInPolyTime.unary_add'
       `Turing.MultiTapeTM.ComputableInPolyTime.binary_add', #[]),
     (``HSub.hSub, natPair ``ComputableInPolyTime.unary_sub'
       `Turing.MultiTapeTM.ComputableInPolyTime.binary_sub', #[]),
     (``HMul.hMul, natPair ``ComputableInPolyTime.unary_mul'
       ``ComputableInPolyTime.binary_mul', #[]),
     (``HDiv.hDiv, natPair ``ComputableInPolyTime.unary_div'
       `Turing.MultiTapeTM.ComputableInPolyTime.binary_div', #[]),
     (``HMod.hMod, natPair ``ComputableInPolyTime.unary_mod'
       `Turing.MultiTapeTM.ComputableInPolyTime.binary_mod', #[]),
     (``Option.elim, #[``ComputableInPolyTime.optionElimWithInput], #[`hvalue]),
     (``Option.map, #[``ComputableInPolyTime.optionMapWithInput], #[`hvalue]),
     (``Option.getD, #[``ComputableInPolyTime.optionGetDWithInput], #[`hvalue]),
     (``Sum.elim, #[`Turing.MultiTapeTM.ComputableInPolyTime.sumElimWithInput], #[]),
     (``List.map, bitsOrList ``ComputableInPolyTime.mapToBitsWithInput
       ``ComputableInPolyTime.mapWithInput, #[`hlist]),
     (``List.flatMap, if !bits then #[``ComputableInPolyTime.flatMapWithInput] else #[], #[`hlist]),
     (``List.filter, if !bits then #[``ComputableInPolyTime.filterWithInput] else #[], #[`hlist]),
     (``List.find?, #[``ComputableInPolyTime.findWithInput], #[`hlist]),
     (``List.reverse, bitsOrList ``ComputableInPolyTime.bitsReverseWithInput
       ``ComputableInPolyTime.listReverseWithInput, #[]),
     (``List.all, #[``ComputableInPolyTime.allWithInput], #[`hlist]),
     (``List.any, #[``ComputableInPolyTime.bitsAnyWithInput,
       ``ComputableInPolyTime.anyWithInput], #[`hlist]),
     (``List.countP, #[``ComputableInPolyTime.countPWithInput], #[`hlist]),
     (``List.contains, #[``ComputableInPolyTime.contains], #[]),
     (``List.idxOf, #[``ComputableInPolyTime.idxOfWithInput], #[`hlist]),
     (``List.count,
       if unaryOrMVar then #[``ComputableInPolyTime.bitsCountWithInput] else #[], #[`hlist]),
     (``List.getD,
       if outTy.isConstOf ``Bool then
         #[``ComputableInPolyTime.bitsGetDWithInput, ``ComputableInPolyTime.listGetDWithInput,
           `Turing.MultiTapeTM.ComputableInPolyTime.listGetD_binary]
       else #[``ComputableInPolyTime.listGetDWithInput,
         `Turing.MultiTapeTM.ComputableInPolyTime.listGetD_binary], #[`hlist, `hl]),
     (``List.take, bitsOrList ``ComputableInPolyTime.bitsTakeWithInput
       ``ComputableInPolyTime.listTakeWithInput, #[`hlist]),
     (``List.drop, bitsOrList ``ComputableInPolyTime.bitsDropWithInput
       ``ComputableInPolyTime.listDropWithInput, #[`hlist]),
     (``HAppend.hAppend, bitsOrList ``ComputableInPolyTime.bitsAppend
       ``ComputableInPolyTime.listAppend', #[]),
     (``List.append, bitsOrList ``ComputableInPolyTime.bitsAppend
       ``ComputableInPolyTime.listAppend', #[]),
     (``List.cons, bitsOrList ``ComputableInPolyTime.bitsCons
       ``ComputableInPolyTime.cons', #[]),
     (``Function.update, #[``ComputableInPolyTime.pi_update'], #[`hvalues]) ]

/-- Split a right-nested conjunction goal `P₁ ∧ P₂ ∧ ...` into its leaf conjuncts. -/
private partial def splitConjGoal (goal : MVarId) : MetaM (Array MVarId) := do
  let ty ← instantiateMVars (← goal.getType)
  if ty.isAppOfArity ``And 2 then
    let [g1, g2] ← goal.applyConst ``And.intro | return #[goal]
    return (← splitConjGoal g1) ++ (← splitConjGoal g2)
  return #[goal]

/-- Try each local hypothesis matching `goal` before falling back to `recSolve`, invoking `cont`
inside each candidate's `MetaM` state so competing encodings backtrack cleanly. -/
private def tryCertCandidatesThen (goal : MVarId) (recSolve : MVarId → EngineM Unit)
    (cont : EngineM Unit) : EngineM Bool := goal.withContext do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  let mut localCands : Array Expr := #[]
  if target.isAppOfArity ``ComputableInPolyTime 5 then
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      let dty := (← whnfR (← instantiateMVars decl.type).consumeMData).consumeMData
      if dty.isAppOfArity ``ComputableInPolyTime 5 then
        localCands := localCands.push decl.toExpr
  for h in localCands.reverse do
    if ← tryStep do
        if ← withReducible (isDefEq (← inferType h) target) then
          goal.assign h
        else
          applyCertWithArg goal h recSolve
        cont
    then return true
  tryStep do
    recSolve goal
    cont

/-- Jointly discharge a `PolyBounded ... ?growth ∧ ∀ ..., ... + ?growth x` conjunction,
backtracking across competing local `PolyBounded` hypotheses so incompatible growth bounds do not
poison the search. -/
private def solveBoundConj (goal : MVarId) : EngineM Unit := goal.withContext do
  let parts ← splitConjGoal goal
  if parts.size == 2 then
    let hpolyG := parts[0]!
    let hgrowthG := parts[1]!
    -- 1. Try each local `PolyBounded` hypothesis (newest-first) paired with `hgrowthG`
    let mut polyDecls : Array LocalDecl := #[]
    for decl in ← hpolyG.withContext getLCtx do
      if !decl.isImplementationDetail then polyDecls := polyDecls.push decl
    for decl in polyDecls.reverse do
      if ← tryStep do
          let rem ← hpolyG.apply decl.toExpr
          unless rem.isEmpty do throwError ""
          dischargeSideGoal hgrowthG
      then return
    -- 2. Try constant zero growth (`PolyBounded.const 0`)
    if ← tryStep do
        let rem ← hpolyG.applyConst ``PolyBounded.const
        for r in rem do
          if !(← r.isAssigned) && (← r.getType).isConstOf ``Nat then r.assign (mkNatLit 0)
        dischargeSideGoal hgrowthG
    then return
    -- 3. Generic fallback: `dischargeSideGoal` on each part
    if ← tryStep do
        dischargeSideGoal hpolyG
        dischargeSideGoal hgrowthG
    then return
    throwError "polytime: could not discharge loop growth bound"
  else
    for p in parts do dischargeSideGoal p

/-- Jointly discharge `hlist ∧ hstep ∧ ListEncoding ?encA ?encL ∧ SizedListEncoding ?encA ?encL`,
trying both callback-first (for noncanonical `ListEncoding` instances) and list-interface-first
(for computed step functions) while backtracking across competing list certificates. -/
private def solveFoldComputeConj (goal : MVarId) (recSolve : MVarId → EngineM Unit) :
    EngineM Unit := do
  let parts ← splitConjGoal goal
  if parts.size == 4 then
    let hlistG := parts[0]!
    let hstepG := parts[1]!
    let hleG := parts[2]!
    let hsleG := parts[3]!
    let finishAfterList : EngineM Unit := do
      -- Branch A: let `hstep` constrain `?encA` first (handles noncanonical `altItem` instances)
      if ← tryCertCandidatesThen hstepG recSolve (do
          Internal.synthListInterface hleG
          Internal.synthListInterface hsleG) then return
      -- Branch B: infer canonical `?encA` from `ListEncoding`, then solve computed `hstep`
      Internal.synthListInterface hleG
      Internal.synthListInterface hsleG
      recSolve hstepG
    unless ← tryCertCandidatesThen hlistG recSolve finishAfterList do
      throwError "polytime: could not discharge captured fold computation"
  else
    for p in parts do recSolve p

/-- Discharge `List.foldl` using `foldl_of_bounded_growth` or `foldlWithInput_of_bounded_growth`,
backtracking cleanly across competing list/callback encodings and polynomial growth bounds. -/
private def tryFoldl (goal : MVarId) (body : Expr) (xFVar? : Option FVarId)
    (recSolve : MVarId → EngineM Unit) : EngineM Bool := do
  let stepUsesX := body.getAppNumArgs ≥ 3 && xFVar?.any (body.getAppArgs[2]!.containsFVar ·)
  let rules : Array Name :=
    if stepUsesX then
      #[``ComputableInPolyTime.foldlWithInput_of_bounded_growth]
    else
      #[``ComputableInPolyTime.foldl_of_bounded_growth]
  for rule in rules do
    if ← tryStep do
        let sgs ← goal.applyConst rule { allowSynthFailures := true }
        let findTag (nm : Name) := sgs.findM? fun g => do
          let t ← g.getTag; return t == nm || nm.isSuffixOf t
        if let some hcomp ← findTag `hcompute then
          if !(← hcomp.isAssigned) then solveFoldComputeConj hcomp recSolve
        if let some hbound ← findTag `hbound then
          if !(← hbound.isAssigned) then solveBoundConj hbound
        if let some hlist ← findTag `hlist then
          if !(← hlist.isAssigned) then
            let hstep? ← findTag `hstep
            let listIfaces ← sgs.filterM fun sg => do
              if ← sg.isAssigned then return false
              let ty ← instantiateMVars (← sg.getType)
              return ty.isAppOf ``ListEncoding || ty.isAppOf ``SizedListEncoding
            let afterList : EngineM Unit := do
              -- Try step-first (supports noncanonical element encoding `altItem`) then list-first
              let okStepFirst ← match hstep? with
                | some hs =>
                  tryCertCandidatesThen hs recSolve do
                    for li in listIfaces do
                      if !(← li.isAssigned) then Internal.synthListInterface li
                | none => pure false
              unless okStepFirst do
                for li in listIfaces do
                  if !(← li.isAssigned) then Internal.synthListInterface li
                if let some hs := hstep? then
                  if !(← hs.isAssigned) then recSolve hs
            unless ← tryCertCandidatesThen hlist recSolve afterList do
              throwError "foldl list/step mismatch"
        if let some hinit ← findTag `hinit then
          if !(← hinit.isAssigned) then recSolve hinit
        let growthG? ← findTag `growth
        let hgrowthG? ← findTag `hgrowth
        if let some hg := hgrowthG? then
          if !(← hg.isAssigned) then
            let ok0 ← match growthG? with
              | some gvar =>
                tryStep do
                  if !(← gvar.isAssigned) then gvar.assign (mkNatLit 0)
                  dischargeSideGoal hg
              | none => pure false
            unless ok0 do
              dischargeSideGoal hg
        solveSubgoals recSolve sgs
    then return true
  return false

/-- Discharge `Nat.iterate` via `iterate_of_bounded_growth` or
`iterateWithInput_of_bounded_growth`. -/
private def tryIterate (goal : MVarId) (body : Expr) (xFVar? : Option FVarId)
    (recSolve : MVarId → EngineM Unit) : EngineM Bool := do
  let stepUsesX := body.getAppNumArgs ≥ 2 && xFVar?.any (body.getAppArgs[1]!.containsFVar ·)
  let rules : Array Name :=
    if stepUsesX then #[``ComputableInPolyTime.iterateWithInput_of_bounded_growth]
    else #[``ComputableInPolyTime.iterate_of_bounded_growth]
  for rule in rules do
    if ← tryStep do
        let sgs ← goal.applyConst rule { allowSynthFailures := true }
        let findTag (nm : Name) := sgs.findM? fun g => do
          let t ← g.getTag; return t == nm || nm.isSuffixOf t
        for nm in #[`hcount, `hstep, `hinit] do
          if let some sg ← findTag nm then
            if !(← sg.isAssigned) then recSolve sg
        if let some hbound ← findTag `hbound then
          if !(← hbound.isAssigned) then solveBoundConj hbound
        let growthG? ← findTag `growth
        let hgrowthG? ← findTag `hgrowth
        if let some hg := hgrowthG? then
          if !(← hg.isAssigned) then
            let ok0 ← match growthG? with
              | some gvar =>
                tryStep do
                  if !(← gvar.isAssigned) then gvar.assign (mkNatLit 0)
                  dischargeSideGoal hg
              | none => pure false
            unless ok0 do
              dischargeSideGoal hg
        solveSubgoals recSolve sgs
    then return true
  return false

/-- Compound syntactic heads that have already been exhaustively dispatched by syntax-directed
rules, so running leaf `fun_prop` on them only wastes heartbeats on unsolvable subgoals. -/
private def isCompoundSyntaxHead (body : Expr) : Bool :=
  #[``List.foldl, ``Nat.iterate, ``List.map, ``List.flatMap, ``List.filter, ``List.find?,
    ``List.all, ``List.any, ``List.countP, ``ite, ``Prod.mk,
    ``Cslib.BitString.listStrictMajority].any body.isAppOf

/-- Main syntax-directed `ComputableInPolyTime` prover (zero Aesop). -/
partial def proveGoal (depth : Nat) (allowSimp : Bool) (goal : MVarId)
    (shareLets : Bool := true) (noListConv : Bool := false)
    (allowFallback : Bool := true) : EngineM Unit :=
  goal.withContext do
  if depth == 0 then throwError "polytime: recursion depth exceeded"
  if ← goal.isAssigned then return
  let target0 := (← Core.betaReduce (← instantiateMVars (← goal.getType))).consumeMData
  if !(target0.isAppOf ``ComputableInPolyTime) then
    let targetW := (← whnfR target0).consumeMData
    if !(targetW.isAppOf ``ComputableInPolyTime) then
      dischargeSideGoal goal
      return
  let flattened ← flattenStructMatches target0
  let goal ←
    if flattened != target0 && (← withNewMCtxDepth (isDefEq target0 flattened)) then
      goal.replaceTargetDefEq flattened
    else pure goal
  goal.withContext do
    let target := (← whnfR (← Core.betaReduce (← instantiateMVars (← goal.getType)))).consumeMData
    unless target.isAppOfArity ``ComputableInPolyTime 5 do
      dischargeSideGoal goal
      return
    let recSolve (sg : MVarId) : EngineM Unit :=
      proveGoal (depth - 1) false sg shareLets false allowFallback
    let recShareSolve (sg : MVarId) : EngineM Unit :=
      proveGoal (depth - 1) false sg shareLets false false
    let recSolveNoShare (sg : MVarId) : EngineM Unit :=
      proveGoal (depth - 1) allowSimp sg false false allowFallback
    -- 1. Peel / share `let` bindings
    let some goal ←
      peelOrShareLet goal shareLets allowFallback recShareSolve recSolveNoShare | return
    goal.withContext do
      let target0' :=
        (← whnfR (← Core.betaReduce (← instantiateMVars (← goal.getType)))).consumeMData
      let origProg := target0'.getAppArgs[2]!
      let prog ← unwrapProgram origProg
      let goal ←
        if prog != origProg &&
            (origProg.containsConst (· == ``Function.comp) ||
              origProg.containsConst (· == ``id)) then
          let unwrappedTarget := mkAppN target0'.getAppFn (target0'.getAppArgs.set! 2 prog)
          if ← withNewMCtxDepth (isDefEq target0' unwrappedTarget) then
            goal.replaceTargetDefEq unwrappedTarget
          else pure goal
        else pure goal
      let target :=
        (← whnfR (← Core.betaReduce (← instantiateMVars (← goal.getType)))).consumeMData
      let dom := target.getAppArgs[0]!
      let outTy ← whnfR (← instantiateMVars target.getAppArgs[1]!)
      let encIn := target.getAppArgs[3]!
      let encOut := (← whnfR (← instantiateMVars target.getAppArgs[4]!)).consumeMData
      let (isId, isConst, xFVar?, body, iteIsBoolEq, iteCondHasMVar, piApplyArgFinite) ←
        lambdaBoundedTelescope prog 1 fun xs b => do
          let b := b.consumeMData
          let xFv? := if xs.size == 1 then some xs[0]!.fvarId! else none
          let (boolEq, condMVar) ←
            if b.isAppOfArity ``ite 5 then
              let cond ← whnfR b.getAppArgs[1]!
              let isBEq := cond.isAppOfArity ``Eq 3 &&
                cond.getAppArgs[0]!.isConstOf ``Bool && cond.getAppArgs[2]!.isConstOf ``Bool.true
              pure (isBEq, cond.hasExprMVar)
            else pure (false, false)
          let piFin ←
            if b.isApp && (xFv?.any (b.appFn!.containsFVar ·)) then
              match ← (observing? (inferType b.appArg!) : MetaM _) with
              | some argTy => pure (← synthInstance? (← mkAppM ``Finite #[argTy])).isSome
              | none => pure false
            else pure false
          pure (xs.size == 1 && b == xs[0]!, xs.size == 1 && !b.containsFVar xs[0]!.fvarId!,
            xFv?, b, boolEq, condMVar, piFin)
      -- 2. Local calls & exact local hypotheses take priority
      if ← tryLocalCall goal recSolve then return
      -- 2b. Unassigned phantom program metavariable (e.g. unused tuple slot in `applyCertWithArg`)
      if body.getAppFn.isMVar then
        if let some inh ← synthInstance? (← mkAppM ``Inhabited #[outTy]) then
          if ← tryStep do
              let defVal ← mkAppOptM ``default #[outTy, inh]
              let prf ← mkAppOptM ``ComputableInPolyTime.const #[dom, outTy, encIn, encOut, defVal]
              unless ← isDefEq (← inferType prf) target do throwError ""
              goal.assign prf
          then return
      -- 2c. Local-context `let`-bound program (`let V' x := ...; by polytime`)
      if let .fvar fv := body.getAppFn then
        if let some decl := (← getLCtx).find? fv then
          if decl.isLet then
            let expanded ← zetaDeltaFVars target #[fv]
            if expanded != target then
              if ← tryStep do
                  let g' ← goal.replaceTargetDefEq expanded
                  proveGoal (depth - 1) allowSimp g' shareLets noListConv allowFallback
              then return
      -- 3. Identity & Constant leaves
      if isId then
        if ← tryRuleOn recSolve goal ``ComputableInPolyTime.id' then return
        if ← tryStep do
            unless ← withReducible (isDefEq encIn (mkConst ``encBits)) do throwError ""
            let encLB ← mkAppM ``encList #[mkConst ``encBool]
            unless ← withReducible (isDefEq encOut encLB) do throwError ""
            goal.assign (mkConst ``ComputableInPolyTime.bitsToList)
        then return
        if ← tryStep do
            let encLB ← mkAppM ``encList #[mkConst ``encBool]
            unless ← withReducible (isDefEq encIn encLB) do throwError ""
            unless ← withReducible (isDefEq encOut (mkConst ``encBits)) do throwError ""
            goal.assign (mkConst ``ComputableInPolyTime.listToBits)
        then return
        if ← isConcreteEncoding encOut ``encNat then
          if ← tryStep do
              unless ← withReducible (isDefEq encIn (mkConst ``encUnary)) do throwError ""
              goal.assign (mkConst ``ComputableInPolyTime.unary_to_binary)
          then return
      if isConst then
        if !encOut.hasExprMVar then
          if ← tryRuleOn recSolve goal ``ComputableInPolyTime.const then return
        else if outTy.isConstOf ``Bool then
          if ← tryStep do
              unless ← isDefEq encOut (mkConst ``encBool) do throwError ""
              solveSubgoals recSolve (← goal.applyConst ``ComputableInPolyTime.const)
          then return
        else if encOut.isMVar && (← getEnv).contains `Turing.MultiTapeTM.encFinite then
          if let some finInst ← synthInstance? (← mkAppM ``Finite #[outTy]) then
            if ← tryStep do
                let enc ← mkAppOptM `Turing.MultiTapeTM.encFinite #[outTy, finInst]
                unless ← isDefEq encOut enc do throwError ""
                solveSubgoals recSolve (← goal.applyConst ``ComputableInPolyTime.const)
            then return
      let isFVarHead := body.getAppFn.isFVar
      let mut triedRules : NameSet := {}
      -- 4. Registered @[program_certificate] rules (handles user certs + eager-premise rules)
      unless isFVarHead do
        let (certOk, tried') ← tryProgramCertificates goal recSolve triedRules
        if certOk then return
        triedRules := tried'
      -- 5. Projections (O(d) direct `Prod` chain resolution first, avoiding `2^d` branching
      -- between `fst'` and `fstWithEncoding` on deep `let`-shared tuple domains)
      let rec projChainSteps (x : FVarId) : Expr → Option (List Bool)
        | .fvar fv => if fv == x then some [] else none
        | .mdata _ b => projChainSteps x b
        | .proj ``Prod 0 b => (projChainSteps x b).map (· ++ [false])
        | .proj ``Prod 1 b => (projChainSteps x b).map (· ++ [true])
        | .app f a =>
          if f.isAppOfArity ``Prod.fst 2 then (projChainSteps x a).map (· ++ [false])
          else if f.isAppOfArity ``Prod.snd 2 then (projChainSteps x a).map (· ++ [true])
          else none
        | _ => none
      if let some xFv := xFVar? then
        if let some steps := projChainSteps xFv body then
          if !steps.isEmpty then
            let mut curPrf ← mkAppOptM ``ComputableInPolyTime.id' #[dom, encIn]
            let mut curEnc := encIn
            let mut walked := true
            for isSnd in steps do
              let curEncW := (← whnfR (← instantiateMVars curEnc)).consumeMData
              if curEncW.isAppOfArity ``encProd 4 then
                curPrf ← mkAppM
                  (if isSnd then ``ComputableInPolyTime.snd' else ``ComputableInPolyTime.fst')
                  #[curPrf]
                curEnc := if isSnd then curEncW.getAppArgs[3]! else curEncW.getAppArgs[2]!
              else
                walked := false
                break
            if walked then
              if ← tryStep do
                  unless ← isEncDefEq curEnc encOut do throwError ""
                  unless ← isDefEq (← inferType curPrf) target do throwError ""
                  goal.assign curPrf
              then return
              let curEncW := (← whnfR (← instantiateMVars curEnc)).consumeMData
              if curEncW.isConstOf ``encNat && encOut.isConstOf ``encUnary then
                throwError "polytime: binary-to-unary projection requires an explicit bound"
              if ← tryStep do
                  let idFn ← withLocalDeclD `z outTy fun z => mkLambdaFVars #[z] z
                  let hConv ← proveCompGoal recSolve outTy outTy idFn curEnc encOut
                  let prf ← mkAppM ``ComputableInPolyTime.comp' #[hConv, curPrf]
                  unless ← isDefEq (← inferType prf) target do throwError ""
                  goal.assign prf
              then return
              throwError "polytime: projection encoding mismatch{indentExpr target}"
      let allowConvProj := !encOut.hasExprMVar && !encOut.isAppOf ``encProd
      for (projFn, idx, rule, convRule) in #[
          (``Prod.fst, 0, ``ComputableInPolyTime.fst', ``ComputableInPolyTime.fstWithEncoding),
          (``Prod.snd, 1, ``ComputableInPolyTime.snd', ``ComputableInPolyTime.sndWithEncoding)] do
        let isRawProj := match body with | .proj ``Prod i _ => i == idx | _ => false
        if body.isAppOf projFn || isRawProj then
          if ← tryRuleOn recSolve goal rule then return
          if allowConvProj then
            if ← tryRuleOn recSolve goal convRule then return
      -- 6. Conditionals (ite): when `ite` solves `hcondition` on `b = true`, commit to it
      -- instead of backtracking to `ite_decide` (which has identical `hyes`/`hno` subgoals and
      -- would otherwise blow up `2^k` on k-deep nested `if` chains).
      if body.isAppOfArity ``ite 5 then
        if iteIsBoolEq then
          let condSolvedRef ← IO.mkRef false
          if ← tryStep do
              let parentMVars ← getMVars (← instantiateMVars (← goal.getType))
              let sgs ← withTransparency .instances
                (goal.applyConst ``ComputableInPolyTime.ite { allowSynthFailures := true })
              let (condG, rest) := sgs.partition fun sg =>
                -- `ite`'s first `ComputableInPolyTime` subgoal is `hcondition`
                sgs.head?.any (· == sg)
              for cg in condG do
                if !(← cg.isAssigned) then recSolve cg
              condSolvedRef.set true
              solveSubgoals recSolve rest #[] parentMVars
          then return
          if !(← condSolvedRef.get) then
            if ← tryRuleOn recSolve goal ``ComputableInPolyTime.ite_decide then return
        else
          let iteRules :=
            if iteCondHasMVar then
              #[``ComputableInPolyTime.ite_decide, ``ComputableInPolyTime.ite]
            else #[``ComputableInPolyTime.ite_decide]
          if ← tryRulesOn recSolve goal iteRules then return
      -- 7. Loops (List.foldl, Nat.iterate)
      if body.isAppOf ``List.foldl then
        if ← tryFoldl goal body xFVar? recSolve then return
      if body.isAppOf ``Nat.iterate then
        if ← tryIterate goal body xFVar? recSolve then return
      -- 8. Raw encoding readout (`enc (f x)` under `encBits` or open output encoding `?enc`),
      -- first reducing literal `Function.Embedding.mk` bodies and constant-record encoding
      -- projections (e.g. `wc.enc`) so domain certificates and inner encodings match directly.
      if body.isAppOfArity ``DFunLike.coe 6 then
        let reducedCoe? ← lambdaBoundedTelescope prog 1 fun xs b => do
          let b := b.consumeMData
          unless xs.size == 1 && b.isAppOfArity ``DFunLike.coe 6 do return none
          let e := b.getAppArgs[4]!.consumeMData
          let arg := b.getAppArgs[5]!
          if e.isAppOfArity ``Function.Embedding.mk 4 then
            return some (← mkLambdaFVars xs (mkApp e.getAppArgs[2]! arg).headBeta)
          if let some e' ← reduceConstRecordProj? xFVar? e then
            let b' := mkAppN b.getAppFn (b.getAppArgs.set! 4 e')
            return some (← mkLambdaFVars xs b')
          return none
        if let some reducedProg := reducedCoe? then
          let newTarget := mkAppN target.getAppFn (target.getAppArgs.set! 2 reducedProg)
          if ← tryStep do
              unless ← withNewMCtxDepth (isDefEq target newTarget) do throwError ""
              let g' ← goal.replaceTargetDefEq newTarget
              proveGoal (depth - 1) allowSimp g' shareLets noListConv allowFallback
          then return
      if encOut.isConstOf ``encBits || encOut.isMVar then
        if ← tryStep do
            let (encArg, innerTy, innerFn) ← lambdaTelescope prog fun xs b => do
              let b := b.consumeMData
              unless xs.size == 1 && b.isAppOfArity ``DFunLike.coe 6 do throwError ""
              let e := b.getAppArgs[4]!
              if e.containsFVar xs[0]!.fvarId! || e.isConstOf ``encBits then throwError ""
              let eTy ← whnfR (← inferType e)
              unless eTy.isAppOfArity ``Function.Embedding 2 do throwError ""
              return (e, eTy.getAppArgs[0]!, ← mkLambdaFVars xs b.getAppArgs[5]!)
            if encOut.isMVar then
              unless ← isDefEq encOut (mkConst ``encBits) do throwError ""
            let hInner ← proveCompGoal recSolve dom innerTy innerFn encIn encArg
            let prf ← mkAppM ``ComputableInPolyTime.encoding_comp #[hInner]
            unless ← isDefEq (← inferType prf) target do throwError ""
            goal.assign prf
        then return
      -- 9. Primitive heads (`not`, `xor`, `Decoder.decode`, `Option.some`, `List.*`, `decide`)
      unless isFVarHead do
        let tryComp1 (mkH : MetaM Expr) : EngineM Bool :=
          tryStep do applyCertWithArg goal (← mkH) recSolve
        let tryCompConst (c : Name) : EngineM Bool :=
          tryStep do
            let e ← mkConstWithFreshMVarLevels c
            let (mvs, _, _) ← forallMetaTelescope (← inferType e)
            applyCertWithArg goal (mkAppN e mvs) recSolve
            solveSubgoals recSolve (mvs.toList.map (·.mvarId!))
        if body.isAppOf ``Decoder.decode && body.getAppNumArgs ≥ 3 then
          let dec := body.getAppArgs[2]!
          if !(xFVar?.any (dec.containsFVar ·)) then
            if ← tryComp1 (mkAppM ``Decoder.computableInPolyTime #[dec]) then return
        if body.isAppOf ``not then
          if ← tryComp1 (pure (mkConst ``ComputableInPolyTime.bool_not)) then return
        if body.isAppOf ``xor then
          if ← tryComp1 (pure (mkConst ``ComputableInPolyTime.bool_xor)) then return
        if body.isAppOf ``Option.some then
          if ← tryCompConst ``ComputableInPolyTime.optionSome then return
        if body.isAppOf ``List.zip then
          if ← tryCompConst ``ComputableInPolyTime.zip then return
        if body.isAppOf ``List.length then
          if ← tryRuleOn recSolve goal ``ComputableInPolyTime.length_bits_comp then return
          if ← tryCompConst ``ComputableInPolyTime.length_list then return
        if body.isAppOf ``List.tail then
          let bits := encOut.isConstOf ``encBits
          if bits || encOut.hasExprMVar then
            if ← tryComp1 (pure (mkConst ``ComputableInPolyTime.bitsTail)) then return
          if !bits then
            if ← tryCompConst ``ComputableInPolyTime.listTail then return
        if body.isAppOfArity ``List.replicate 3 &&
            (encOut.isConstOf ``encBits || encOut.hasExprMVar) then
          let bit := body.getAppArgs[2]!
          if !(xFVar?.any (bit.containsFVar ·)) then
            if ← tryComp1 (mkAppM ``ComputableInPolyTime.bitsReplicate #[bit]) then return
        if body.isAppOf ``getElem? then
          for r in #[``ComputableInPolyTime.bitsGetElem?, ``ComputableInPolyTime.getElem?] do
            if !triedRules.contains r then
              triedRules := triedRules.insert r
              if ← tryRuleOn recSolve goal r #[`hlist] then return
        if body.isAppOf ``decide then
          let p := body.getAppArgs[0]!.consumeMData
          for (h, rs, eager) in #[
              (``And, #[``ComputableInPolyTime.decide_and], #[]),
              (``Or, #[``ComputableInPolyTime.decide_or], #[]),
              (``Not, #[``ComputableInPolyTime.decide_not], #[]),
              (``Eq, #[``ComputableInPolyTime.decide_eq'], #[`hleft]),
              (``Ne, #[``ComputableInPolyTime.decide_ne], #[]),
              (``Membership.mem, #[``ComputableInPolyTime.decide_mem], #[]),
              (``LT.lt, #[``ComputableInPolyTime.unary_lt',
                `Turing.MultiTapeTM.ComputableInPolyTime.binary_lt'], #[]),
              (``LE.le, #[``ComputableInPolyTime.unary_le',
                ``ComputableInPolyTime.binary_le'], #[])] do
            if p.isAppOf h then
              for r in rs do
                if !triedRules.contains r then
                  triedRules := triedRules.insert r
                  if let some twin := unprimedTwin? r then
                    triedRules := triedRules.insert twin
                  if ← tryRuleOn recSolve goal r eager then return
          -- Symmetric fallback when RHS determines the common encoding before LHS
          if p.isAppOf ``Eq then
            if ← tryRuleOn recSolve goal ``ComputableInPolyTime.decide_eq' #[`hright] then return
        for (head, rs, eager) in compRuleTable outTy encOut do
          if body.isAppOf head then
            for r in rs do
              if !triedRules.contains r then
                triedRules := triedRules.insert r
                if let some twin := unprimedTwin? r then
                  triedRules := triedRules.insert twin
                if ← tryRuleOn recSolve goal r eager then return
        -- 10. Single-step @[fun_prop] head-constant dispatch (enc_structure, domain rules)
        let (fpOk, tried') ← tryFunPropHead goal recSolve triedRules allowFallback
        if fpOk then return
        triedRules := tried'
        -- 10b. Registered `[aesop ... apply (rule_sets := [PolyTime])]` pure apply rules
        if ← tryAesopApplyRules goal recSolve triedRules then return
        -- 10c. Constant-record field projection reduction (e.g. `(fieldBasisOps K).mul`),
        -- constructor projection reduction (`{ a := v }.a ↦ v`), and transparent `List.getD`
        -- unfolding (`l.getD i d ↦ l[i]?.getD d`) when a dynamic default, extra `Option.getD`
        -- `@[fun_prop]` rule, or `getElem?` `@[program_certificate]` (e.g. binary lookup) applies.
        let reducedProg? ← lambdaBoundedTelescope prog 1 fun xs b => do
          let b := b.consumeMData
          if let some b' ← reduceConstRecordProj? xFVar? b then
            return some (← mkLambdaFVars xs b')
          if let some b' ← reduceProj? b then
            let b' := b'.headBeta
            if b' != b then return some (← mkLambdaFVars xs b')
          if b.isAppOf ``List.getD then
            let optThms ← Mathlib.Meta.FunProp.getTheoremsForFunction ``Option.getD
              ``ComputableInPolyTime
            let hasExtraOpt := optThms.any fun t =>
              t.thmOrigin.name != ``ComputableInPolyTime.optionGetD &&
              t.thmOrigin.name != ``ComputableInPolyTime.optionGetDWithInput
            let getElemKey : Cslib.Tactic.EfficiencyKey :=
              { predicate := ``ComputableInPolyTime, program := ``getElem?, encoded := false }
            let getElemCerts :=
              (Cslib.Tactic.certificateExt.getState (← getEnv)).getD getElemKey #[]
            let hasGetElemCert := getElemCerts.any fun (n, _) =>
              n != `Cslib.Tactic.PolyTime.Internal.plain_getElem?_list &&
              n != ``ComputableInPolyTime.getElem? &&
              n != ``ComputableInPolyTime.bitsGetElem?
            let hasDynDefault := b.getAppNumArgs >= 4 &&
              (xFVar?.any (b.getAppArgs[3]!.containsFVar ·))
            if hasExtraOpt || hasGetElemCert || hasDynDefault then
              if let some b' ← unfoldDefinition? b then
                let b' := b'.headBeta
                if b' != b then
                  return some (← mkLambdaFVars xs b')
          return none
        if let some reducedProg := reducedProg? then
          let newTarget := mkAppN target.getAppFn (target.getAppArgs.set! 2 reducedProg)
          if ← tryStep do
              unless ← withNewMCtxDepth (isDefEq target newTarget) do throwError ""
              let g' ← goal.replaceTargetDefEq newTarget
              proveGoal (depth - 1) allowSimp g' shareLets noListConv allowFallback
          then return
      -- 11. Computed finite-table application `f x (i x)` (only when index domain is `Finite`).
      -- For constant indices `f x c`, apply `pi_apply` directly without introducing an open
      -- `indexEncoding` metavariable.
      if piApplyArgFinite then
        if !(xFVar?.any (body.appArg!.containsFVar ·)) then
          if ← tryStep do
              let argExpr ← lambdaTelescope prog fun xs b => do
                let b := b.consumeMData
                unless xs.size == 1 && b.isApp && !b.appArg!.containsFVar xs[0]!.fvarId! do
                  throwError ""
                pure b.appArg!
              let hpi ← mkAppM ``ComputableInPolyTime.pi_apply #[encOut, argExpr]
              applyCertWithArg goal hpi recSolve
          then return
          if (← getEnv).contains `Turing.MultiTapeTM.ComputableInPolyTime.dpi_apply then
            if ← tryRuleOn recSolve goal `Turing.MultiTapeTM.ComputableInPolyTime.dpi_apply then
              return
            if ← tryStep do
                let dpiNm := `Turing.MultiTapeTM.ComputableInPolyTime.dpi_apply
                let e ← mkConstWithFreshMVarLevels dpiNm
                let (mvs, _, _) ← forallMetaTelescope (← inferType e)
                applyCertWithArg goal (mkAppN e mvs) recSolve
                solveSubgoals recSolve (mvs.toList.map (·.mvarId!))
            then return
        if ← tryRuleOn recSolve goal ``ComputableInPolyTime.pi_apply' then return
      -- 12. Encoding coercions (`bitsToList`, `listToBits`, guarded `unary_to_binary` on `encNat`)
      if !noListConv && outTy.isAppOfArity ``List 1 && outTy.getAppArgs[0]!.isConstOf ``Bool &&
          encOut.isAppOfArity ``encList 2 then
        if ← tryStep do
            unless ← isDefEq encOut.getAppArgs[1]! (mkConst ``encBool) do throwError ""
            let recNoConv (sg : MVarId) : EngineM Unit :=
              proveGoal (depth - 1) false sg shareLets true allowFallback
            let hBits ← proveCompGoal recNoConv dom outTy target.getAppArgs[2]!
              encIn (mkConst ``encBits)
            let prf ← mkAppM ``ComputableInPolyTime.comp'
              #[mkConst ``ComputableInPolyTime.bitsToList, hBits]
            unless ← withReducible (isDefEq (← inferType prf) target) do throwError ""
            goal.assign prf
        then return
      let hasNativeBitsHead := isCompoundSyntaxHead body ||
        body.isAppOf ``Prod.fst || body.isAppOf ``Prod.snd ||
        (match body with | .proj ``Prod _ _ => true | _ => false) ||
        #[``HAppend.hAppend, ``List.append, ``List.cons, ``List.take, ``List.drop,
          ``List.reverse, ``List.replicate].any body.isAppOf
      if !noListConv && !hasNativeBitsHead && outTy.isAppOfArity ``List 1 &&
          outTy.getAppArgs[0]!.isConstOf ``Bool && encOut.isConstOf ``encBits then
        if ← tryStep do
            let encLB ← mkAppM ``encList #[mkConst ``encBool]
            let recNoConv (sg : MVarId) : EngineM Unit :=
              proveGoal (depth - 1) false sg shareLets true allowFallback
            let hList ← proveCompGoal recNoConv dom outTy target.getAppArgs[2]!
              encIn encLB
            let prf ← mkAppM ``ComputableInPolyTime.comp'
              #[mkConst ``ComputableInPolyTime.listToBits, hList]
            unless ← withReducible (isDefEq (← inferType prf) target) do throwError ""
            goal.assign prf
        then return
      if outTy.isConstOf ``Nat && (← isConcreteEncoding encOut ``encNat) then
        if ← tryStep do
            let hUnary ← proveCompGoal recSolve dom outTy target.getAppArgs[2]!
              encIn (mkConst ``encUnary)
            let prf ← mkAppM ``ComputableInPolyTime.comp'
              #[mkConst ``ComputableInPolyTime.unary_to_binary, hUnary]
            unless ← isDefEq (← inferType prf) target do throwError ""
            goal.assign prf
        then return
      -- 13. Finite domain lookup (`of_finite`) and finite-subterm factoring (`of_finite ∘ fTuple`)
      if (← synthInstance? (← mkAppM ``Finite #[dom])).isSome then
        if ← tryRuleOn recSolve goal ``ComputableInPolyTime.of_finite then return
      if !encOut.hasExprMVar then
        if ← tryStep do
            let rec isProdProj (x : FVarId) : Expr → Bool
              | .fvar fv => fv == x
              | .mdata _ b | .proj ``Prod _ b => isProdProj x b
              | .app f a =>
                (f.isAppOfArity ``Prod.fst 2 || f.isAppOfArity ``Prod.snd 2) && isProdProj x a
              | _ => false
            let rec collectFin (x : FVarId) (inner : Array FVarId) (e : Expr)
                (acc : Array Expr) (isRoot : Bool := false) : MetaM (Option (Array Expr)) := do
              let e := e.consumeMData
              unless e.containsFVar x do return some acc
              let capturesInner := inner.any fun fv => e.containsFVar fv
              let isFin : MetaM Bool := do
                if isRoot || capturesInner || e == .fvar x then return false
                let ty ← instantiateMVars (← inferType e)
                if ty.hasExprMVar || ty.containsFVar x ||
                    inner.any fun fv => ty.containsFVar fv then
                  return false
                if ← isProp ty then return false
                return (← synthInstance? (← mkAppM ``Finite #[ty])).isSome
              if isProdProj x e && (← isFin) then
                return some (if acc.any (· == e) then acc else acc.push e)
              if !capturesInner && e == .fvar x then return none
              let descend : MetaM (Option (Array Expr)) := match e with
                | .app f a => do
                  let some acc ← collectFin x inner f acc | return none
                  collectFin x inner a acc
                | .lam n d b bi => do
                  let some acc ← collectFin x inner d acc | return none
                  withLocalDecl n bi d fun fv =>
                    collectFin x (inner.push fv.fvarId!) (b.instantiate1 fv) acc
                | .letE n t v b _ => do
                  let some acc ← collectFin x inner v acc | return none
                  withLocalDeclD n t fun fv =>
                    collectFin x (inner.push fv.fvarId!) (b.instantiate1 fv) acc
                | .proj _ _ s => collectFin x inner s acc
                | _ => return none
              if let some acc' ← descend then return some acc'
              if ← isFin then return some (if acc.any (· == e) then acc else acc.push e)
              return none
            let (tupleTy, fTuple, gFin) ← lambdaTelescope prog fun xs b => do
              unless xs.size == 1 do throwError "not unary"
              let b := b.consumeMData
              let some subs ← collectFin xs[0]!.fvarId! #[] b #[] true | throwError "non-finite"
              if subs.isEmpty then throwError "empty"
              let mut tupleExpr := subs.back!
              for i in [1:subs.size] do
                tupleExpr ← mkAppM ``Prod.mk #[subs[subs.size - 1 - i]!, tupleExpr]
              if tupleExpr == b then throwError "trivial"
              let tupleTy ← inferType tupleExpr
              let _ ← synthInstance (← mkAppM ``Finite #[tupleTy])
              let fTuple ← mkLambdaFVars xs tupleExpr
              let gFin ← withLocalDeclD `t tupleTy fun t => do
                let mut cur := t
                let mut b' := b
                for i in [:subs.size] do
                  let proj ← if i + 1 == subs.size then pure cur else mkAppM ``Prod.fst #[cur]
                  b' := b'.replace fun s => if s == subs[i]! then some proj else none
                  if i + 1 < subs.size then cur ← mkAppM ``Prod.snd #[cur]
                if b'.containsFVar xs[0]!.fvarId! then throwError "residual input"
                mkLambdaFVars #[t] b'
              return (tupleTy, fTuple, gFin)
            let listBool := mkApp (mkConst ``List [Level.zero]) (mkConst ``Bool)
            let encMid ← mkFreshExprMVar (← mkAppM ``Function.Embedding #[tupleTy, listBool])
            let hTuple ← proveCompGoal recSolve dom tupleTy fTuple encIn encMid
            let mut encMid ← instantiateMVars encMid
            if encMid.isMVar && (← getEnv).contains `Turing.MultiTapeTM.encFinite then
              if let some finInst ← synthInstance? (← mkAppM ``Finite #[tupleTy]) then
                let finEnc ← mkAppOptM `Turing.MultiTapeTM.encFinite #[tupleTy, finInst]
                if ← isDefEq encMid finEnc then
                  encMid ← instantiateMVars encMid
            if encMid.hasExprMVar then throwError "undetermined finite encoding"
            let hFin ← mkFreshExprMVar (← mkAppOptM ``ComputableInPolyTime
              #[tupleTy, outTy, gFin, encMid, encOut])
            solveSubgoals recSolve (← hFin.mvarId!.applyConst ``ComputableInPolyTime.of_finite)
            let prf ← mkAppM ``ComputableInPolyTime.comp' #[← instantiateMVars hFin, hTuple]
            unless ← isDefEq (← inferType prf) target do throwError "finite factor mismatch"
            goal.assign prf
        then return
      -- 14. Bounded leaf `fun_prop` fallback (allow fvar heads only when mentioned in a local hyp,
      -- e.g. a local `RawAliasFull`/`RoutineContract` transition hypothesis)
      let fvarHasLocalHyp ← match body.getAppFn with
        | .fvar fv => do
          let mut found := false
          for d in ← getLCtx do
            if !d.isImplementationDetail && d.fvarId != fv && d.type.containsFVar fv then
              found := true; break
          pure found
        | _ => pure false
      if allowFallback && (!isFVarHead || fvarHasLocalHyp) && !(isCompoundSyntaxHead body) then
        if ← tryStep do
            let rem ← (Lean.Elab.Tactic.run goal <| Term.withoutErrToSorry <| withoutRecover do
              evalTactic (← `(tactic| fun_prop (config := { maxSteps := 256 })))).run'
            unless rem.isEmpty do throwError "fun_prop left open goals"
            if ← proofUsesGlobalRawTidy (mkMVar goal) then
              throwError "fun_prop proof referenced global raw tidy calculus"
        then return
      -- 15. Controlled one-shot normalization fallback (non-zeta `dsimp`, then guarded
      -- `simpTarget`)
      if allowFallback && !isFVarHead then
        let normCfg : Simp.Config :=
          { zeta := false, zetaDelta := false, zetaHave := false,
            letToHave := true, decide := false, proj := false }
        let (normRes, _) ← Simp.main target (← Simp.mkContext (config := normCfg))
        let normed := normRes.expr
        if normed != target then
          if ← tryStep do
              unless ← withNewMCtxDepth (isDefEq target normed) do throwError ""
              let g' ← goal.replaceTargetDefEq normed
              proveGoal (depth - 1) false g' shareLets false allowFallback
          then return
      if allowFallback && allowSimp && !(← instantiateMVars target.getAppArgs[2]!).hasExprMVar then
        if ← tryStep do
            let goalMVars ← getMVars target
            let erased := #[`List.headD_eq_head?_getD, `List.all_eq_true, `List.isEmpty_iff] ++
              (← Cslib.Tactic.foldedEncodingSimpLemmas goal)
            let rem ← (Lean.Elab.Tactic.run goal <| Term.withoutErrToSorry <| withoutRecover do
              let ctx ← Simp.mkContext (simpTheorems := #[← getSimpTheorems])
                (congrTheorems := ← getSimpCongrTheorems)
              let mut thms := ctx.simpTheorems
              for nm in erased do
                thms := thms.map (·.eraseCore (.decl nm))
              let ctx := ctx.setSimpTheorems thms
              let (res?, _) ← Lean.Meta.simpTarget goal ctx #[← Simp.getSimprocs]
              match res? with
              | none =>
                if ← goalMVars.anyM fun m => not <$> m.isAssignedOrDelayedAssigned then
                  throwError "simp dropped goal metavariables"
                setGoals []
              | some g' =>
                if (← g'.getType) == target then throwError "unchanged"
                setGoals [g']).run'
            for g' in rem do proveGoal (depth - 1) false g' shareLets noListConv allowFallback
        then return
      if let some ref := (← read).hintRef? then
        let prev ← ref.get
        if prev.isNone || prev.any (fun (d, _) => depth < d) then
          let msg := (← ppExpr (← instantiateMVars target)).pretty
          ref.set (some (depth, msg))
      throwError "polytime: could not certify{indentExpr target}"

/-- Top-level `ComputableInPolyTime` entry point: verify the goal is a `ComputableInPolyTime`
statement (never discharging arbitrary `Prop` goals at top level), fold certified non-upstream
semireducible program definitions alongside primitive encodings during search, and retry once
without program folding for completeness if folding took effect and search failed. -/
def proveMainGoal (goal : MVarId) (ctx : EngineCtx := {}) : TacticM Unit := goal.withContext do
  let target := (← whnfR (← instantiateMVars (← goal.getType))).consumeMData
  unless target.isAppOfArity ``ComputableInPolyTime 5 do
    throwError "expected a polynomial-time goal"
  let rec isEncOrProp : Expr → Bool
    | .mdata _ b => isEncOrProp b
    | .forallE _ _ b _ => isEncOrProp b
    | e => e.isProp || Cslib.Tactic.returnsEncoding e
  let env ← getEnv
  let fnThms := (Mathlib.Meta.FunProp.functionTheoremsExt.getState env).theorems
  let mut localHeads : Std.HashSet Name := {}
  let mut candidates : Std.HashSet Name := {}
  let addNonUpstream (e : Expr) (acc : Std.HashSet Name) : Std.HashSet Name :=
    e.foldConsts acc fun n s =>
      if isUpstreamConst env n then s else s.insert n
  candidates := addNonUpstream target candidates
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let dty := (← whnfR (← instantiateMVars decl.type).consumeMData).consumeMData
    if dty.isAppOfArity ``ComputableInPolyTime 5 then
      candidates := addNonUpstream dty candidates
      let prog ← unwrapProgram dty.getAppArgs[2]!
      if let some h ← lambdaBoundedTelescope prog 1 fun _ b =>
          pure b.consumeMData.getAppFn.constName? then
        localHeads := localHeads.insert h
  let mut expandedCands := candidates
  for n in candidates do
    if (← getReducibilityStatus n) == .reducible then
      if let some (.defnInfo info) := env.find? n then
        expandedCands := addNonUpstream info.value expandedCands
  let isOpaqueEncDef (info : DefinitionVal) : Bool :=
    let rec bodyHead : Expr → Expr
      | .lam _ _ b _ => bodyHead b
      | .mdata _ b => bodyHead b
      | x => x
    let bh := bodyHead info.value
    bh.isAppOf ``Function.Embedding.trans || bh.isAppOf ``Function.Embedding.mk
  let mut blocked : Array Name := #[]
  for n in expandedCands do
    if n == ``ComputableInPolyTime then continue
    let some (.defnInfo info) := env.find? n | continue
    if (← getReducibilityStatus n) != .semireducible then continue
    if isEncOrProp info.type then
      if Cslib.Tactic.returnsEncoding info.type && isOpaqueEncDef info then
        blocked := blocked.push n
      continue
    let hasCert := localHeads.contains n ||
      !((fnThms.getD n {}).getD ``ComputableInPolyTime #[]).isEmpty
    if !hasCert then continue
    blocked := blocked.push n
  let saved ← saveState
  try
    Cslib.Tactic.withEncodingGuard (extraBlocked := blocked) do
      (proveGoal 64 true goal).run ctx
  catch ex =>
    if ex.isInterrupt || ex.isRuntime then throw ex
    if !blocked.isEmpty then
      saved.restore
      if let some ref := ctx.hintRef? then ref.set none
      Cslib.Tactic.withEncodingGuard do
        (proveGoal 64 true goal).run ctx
    else
      throw ex

end V2

end Cslib.Tactic.PolyTime

end

public section

namespace Cslib.Tactic.PolyTime

open Turing.MultiTapeTM

attribute [program_certificate hlist]
  ComputableInPolyTime.anyWithInput ComputableInPolyTime.allWithInput
  ComputableInPolyTime.findWithInput
  ComputableInPolyTime.filterWithInput
  ComputableInPolyTime.mapWithInput ComputableInPolyTime.flatMapWithInput
  ComputableInPolyTime.countPWithInput
  ComputableInPolyTime.bitsGetElem?
  ComputableInPolyTime.mapToBitsWithInput
  ComputableInPolyTime.bitsFoldlWithInput
attribute [program_certificate] ComputableInPolyTime.bitsStrictMajorityWithInput

attribute [program_certificate hvalue]
  ComputableInPolyTime.optionElimWithInput
  ComputableInPolyTime.optionGetDWithInput
  ComputableInPolyTime.optionMapWithInput

attribute [program_certificate hvalues] ComputableInPolyTime.pi_update'
attribute [program_certificate]
  ComputableInPolyTime.bitsReverseWithInput ComputableInPolyTime.listReverseWithInput

attribute [program_certificate hcompute hbound]
  ComputableInPolyTime.foldlWithInput_of_bounded_growth
attribute [program_certificate hbound]
  ComputableInPolyTime.iterateWithInput_of_bounded_growth

namespace Internal

/-- Convert a unary natural certificate into a binary `encNat` certificate via `unary_to_binary`. -/
theorem plain_unary_to_binary {γ : Type} {encIn : γ ↪ List Bool} {f : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime f encIn encNat :=
  ComputableInPolyTime.unary_to_binary.comp hf

/-- Unary lookup on a framed list, registered in `certificateExt` without adding a duplicate
`fun_prop` rule (`fun_prop` already has polymorphic `ComputableInPolyTime.getElem?` and
`bitsGetElem?`), so search resolves `hlist` (and therefore `encA`) before certifying option
eliminators without shadowing `bitsGetElem?` in `fun_prop`. -/
theorem plain_getElem?_list {α γ : Type} {encA : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {list : γ → List α} {index : γ → ℕ}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hindex : ComputableInPolyTime index encIn encUnary) :
    ComputableInPolyTime (fun x => (list x)[index x]?) encIn (encSilentOption encA) :=
  ComputableInPolyTime.getElem? hlist hindex

open Lean Meta Elab Command in
local elab "register_plain_getElem?_list" : command => do
  let key ← liftTermElabM do
    forallTelescope (← getConstInfo ``plain_getElem?_list).type fun _ conclusion =>
      Cslib.Tactic.efficiencyKey conclusion
  Cslib.Tactic.certificateExt.add (key, ``plain_getElem?_list, #[`hlist]) .global

register_plain_getElem?_list

end Internal

/-- Prove a polynomial-time certificate via syntax-directed lowering.

`polytime [f, g]` first unfolds the definitions `f` and `g` in the goal. Before searching, every
form also replaces local encoding `let`s (`let E := encProd encUnary encBits`) by their values
and adds the certificates stored in fields of local structures, such as `S.encrypt_ppt` for a
scheme `S` or `h.guess` for an admissibility hypothesis `h`, as local facts. -/
syntax (name := polytimeTactic) "polytime" (" [" ident,* "]")? : tactic

open Lean Meta Elab Tactic in
/-- Elaborate `polytime`: prepare the goal without eager `let`-inlining, run syntax-directed
lowering under the encoding guard and raw-tidy boundary, and resolve dropped local-context or
encoding metavariables. -/
@[tactic polytimeTactic] meta def evalPolytime : Tactic := fun stx => do
  let hints := match stx with
    | `(tactic| polytime [$hints,*]) => hints.getElems
    | _ => #[]
  withMainContext do prepareCertificateGoal hints (zetaReduceGoal := false)
  let main ← getMainGoal
  let rest ← getGoals
  let rest := rest.tail!
  let lctxMVars ← main.withContext do
    let mut mvs : Array MVarId := #[]
    for decl in ← getLCtx do
      unless decl.isImplementationDetail do
        mvs := mvs ++ (← getMVars decl.type)
        if let some val := decl.value? then
          mvs := mvs ++ (← getMVars val)
    return mvs
  let hintRef ← IO.mkRef (none : Option (Nat × String))
  try
    V2.proveMainGoal main { hintRef? := some hintRef }
  catch ex =>
    if ex.isInterrupt || ex.isRuntime then throw ex
    if let some (_, hint) ← hintRef.get then
      throwError "polytime could not certify a subterm:\n  {hint}"
    else
      throw ex
  if ← V2.proofUsesGlobalRawTidy (mkMVar main) then
    throwError "polytime: proof referenced global raw tidy calculus"
  let targetMVars ← main.withContext do getMVars (← main.getType)
  for mv in lctxMVars ++ targetMVars do
    if !(← mv.isAssigned) then
      discard <| V2.tryResolveDroppedMVar mv
  setGoals rest

end Cslib.Tactic.PolyTime
