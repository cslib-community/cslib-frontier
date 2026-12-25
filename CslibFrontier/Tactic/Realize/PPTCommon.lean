/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Tactic.CertificatePreparation
public import CslibFrontier.Tactic.OptionMatch
public import CslibFrontier.Tactic.SumMatch

/-!
# Shared meta-level utilities for `polytime`, `realize_ppt`, and `realize_oracle_ppt`

Provides the shared syntax-directed lowering infrastructure used by
`CslibFrontier.Tactic.PolyTime`, `CslibFrontier.Tactic.PolyTime.PlainBoundary`,
`CslibFrontier.Tactic.RealizePPT`, and `CslibFrontier.Tactic.RealizeOraclePPT`: raw-tidy and
upstream-module predicates, encoding-alias equality guards, judgment descriptors (`PredSpec`),
irrefutable product/structure match flattening, program normalization, non-zeta normalization,
`let` peeling and `preprocess`/`comp'` sharing, path-guided local certificate and `@[fun_prop]`
head-constant dispatch, finite-subterm factoring, and oracle `Sum.elim` lowering.

## Main definitions

* `Cslib.Tactic.Realize.PPTCommon.isRawFamilyName`, `isUpstreamModule`, `isUpstreamConst`,
  `rawImportClosureExt`, `mayUseRaw`, `rawTransitionPremise`, `typeHasRawPremise`,
  `proofUsesGlobalRawTidy`: shared raw tidy-calculus and upstream-module classifiers enforcing the
  plain-calculus boundary.
* `Cslib.Tactic.Realize.PPTCommon.isOpaqueEncDef`, `hasUnfoldableEncAlias`, `isEncDefEq`:
  encoding-alias equality checks that keep `Function.Embedding.trans`/`mk` wrappers folded.
* `Cslib.Tactic.Realize.PPTCommon.PredSpec`, `oraclePPTSpec`, `pptSpec`, `polyTimeSpec`: judgment
  argument layouts for `IsOraclePPTOn`, `IsPPTOn`, and `ComputableInPolyTime`.
* `Cslib.Tactic.Realize.PPTCommon.flattenStructMatches`, `unwrapProgram`, `normCertProg`,
  `normNoZeta`, `prepareAndNormalizeGoal`: goal, program, and hypothesis normalizers preserving
  `let` bindings for sharing.
* `Cslib.Tactic.Realize.PPTCommon.extractProjPath`, `mkTupleArgMVar`, `peelOrShareLet`,
  `peelAndRefresh`, `applyCertWithArg`, `applyThmProgFirst`, `tryLocalCall`, `tryFunPropHead`,
  `tryPolyTimeIdentity`, `tryPolyTimeEncodingComp`, `tryPolyTimeCoercions`,
  `tryPolyTimePrimHead`, `tryPolyTimeFiniteFactor`, `tryOracleSumElim`: shared syntax-directed
  lowering steps.
-/

public meta section

namespace Cslib.Tactic.Realize.PPTCommon

open Lean Meta Elab Tactic

/-- Type expression `List Bool` used when creating fresh encoding metavariables. -/
def listBoolTy : Expr :=
  mkApp (mkConst ``List [Level.zero]) (mkConst ``Bool)

/-- Run `act`, restoring the `MetaM` state on non-fatal failure and returning whether it
succeeded. -/
def tryMeta (act : MetaM Unit) : MetaM Bool := do
  let saved ← saveState
  try act; return true
  catch ex =>
    if ex.isInterrupt || ex.isRuntime then throw ex
    saved.restore; return false

/-- Whether `name` (or an enclosing namespace prefix of `name`) is a raw tidy-calculus declaration
directly under `Turing.MultiTapeTM` or `Turing.MultiTapeTM.Internal` whose component starts with
`ComputableTidily` or `ComputesTidily`. -/
def isRawFamilyName : Name → Bool
  | .str (.str (.str (.str .anonymous "Turing") "MultiTapeTM") "Internal") head =>
    head.startsWith "ComputableTidily" || head.startsWith "ComputesTidily"
  | .str (.str (.str .anonymous "Turing") "MultiTapeTM") head =>
    head.startsWith "ComputableTidily" || head.startsWith "ComputesTidily"
  | .str parent _ | .num parent _ => isRawFamilyName parent
  | .anonymous => false

/-- Whether a module name belongs to an upstream library root that never declares
`Turing.MultiTapeTM` raw-family or `CslibFrontier` program constants. -/
def isUpstreamModule : Name → Bool
  | .str .anonymous s =>
    s == "Init" || s == "Std" || s == "Lean" || s == "Mathlib" || s == "Batteries" ||
      s == "Aesop" || s == "Qq" || s == "ProofWidgets" || s == "ImportGraph" ||
      s == "Plausible" || s == "LeanSearchClient" || s == "Cli"
  | .str parent _ | .num parent _ => isUpstreamModule parent
  | .anonymous => false

/-- Whether `nm` is declared in an upstream library module (see `isUpstreamModule`). -/
def isUpstreamConst (env : Environment) (nm : Name) : Bool :=
  match env.getModuleIdxFor? nm with
  | some idx => isUpstreamModule env.header.moduleNames[idx.toNat]!
  | none => false

/-- For each imported module, whether its import closure declares a raw-family constant. -/
private def rawImportClosure (header : EnvironmentHeader) : Std.HashMap Name Bool := Id.run do
  -- Imports are dependency-first. A theorem in a module with no raw-family declaration in
  -- its import closure cannot hide one behind an alias: aliases cannot refer to later modules.
  let mut rawModules : Std.HashMap Name Bool := {}
  for i in [:header.moduleNames.size] do
    let moduleName := header.moduleNames[i]!
    let data := header.moduleData[i]!
    let importsRaw := data.imports.any fun imported => rawModules.getD imported.module true
    let isRaw := importsRaw ||
      (!isUpstreamModule moduleName && data.constNames.any isRawFamilyName)
    rawModules := rawModules.insert moduleName isRaw
  return rawModules

/-- `rawImportClosure` of the imports, which are fixed for the whole file. Importing only creates
the thunk: the first tactic invocation scans the imported constants, and every later one,
including proofs elaborated in parallel, reuses the result. The extension stores no entries. -/
initialize rawImportClosureExt :
    PersistentEnvExtension Empty Empty (Thunk (Std.HashMap Name Bool)) ←
  registerPersistentEnvExtension {
    mkInitial := pure (.pure {})
    addImportedFn := fun _ => do
      let header := (← read).env.header
      return .mk fun _ => rawImportClosure header
    addEntryFn := fun rawModules _ => rawModules
    exportEntriesFn := fun _ => #[] }

/-- Whether the module declaring `name` may reference raw-family constants (always `true` for
current-module declarations or unknown module metadata). -/
def mayUseRaw (env : Environment) (rawModules : Std.HashMap Name Bool)
    (name : Name) : Bool :=
  match env.getModuleIdxFor? name with
  | some i => rawModules.getD env.header.moduleNames[i.toNat]! true
  | none => true

/-- Whether `type` contains any unassigned metavariable, local `let` variable, or reducible
constant from the current module or a raw-importing module that `whnfR` could unfold to a
raw-family predicate. -/
private def mayHideRawAlias (type : Expr) : MetaM Bool := do
  let lctx ← getLCtx
  if (type.find? fun e => match e with
      | .mvar _ => true
      | .fvar fid => match lctx.find? fid with
        | some decl => decl.isLet
        | none => false
      | _ => false).isSome then
    return true
  let env ← getEnv
  let rawModules := (rawImportClosureExt.getState env).get
  let candidates := type.foldConsts ({} : Std.HashSet Name) fun n acc =>
    if mayUseRaw env rawModules n then acc.insert n else acc
  for n in candidates do
    if ← isReducible n then return true
  return false

/-- Inspect proposition aliases with the same reducible transparency used by `fun_prop`.
`Meta.transform` maintains binder context, including dependent and quantified premises; data and
proof implementations are not unfolded merely to classify a transition's proposition. -/
def rawTransitionPremise (type : Expr) : MetaM Bool := do
  if (type.find? fun e => match e with
      | .const n _ => isRawFamilyName n
      | _ => false).isSome then
    return true
  unless ← mayHideRawAlias type do return false
  let inspect : StateRefT Bool MetaM Unit := do
    discard <| Meta.transform type (pre := fun e => do
      if ← get then return .done e
      let reduced ← if ← isProp e then whnfR e else pure e
      if let .const name _ := reduced.getAppFn then
        if isRawFamilyName name then
          set true
          return .done reduced
      return .continue (some reduced))
  return (← inspect.run false).2

/-- Inspect premises under their data parameters; a complete certificate has no raw premise. -/
def typeHasRawPremise (type : Expr) : MetaM Bool :=
  forallTelescope type fun xs _ =>
    xs.anyM fun x => do
      let premise ← inferType x
      if ← isProp premise then rawTransitionPremise premise else pure false

/-- Whether a proof term invokes any global constant whose name or reducible `Prop` conclusion
mentions a raw tidy-calculus predicate (`ComputableTidily*` / `ComputesTidily*`). Local hypotheses
(`fvar`s) supplying raw evidence and plain transition theorems applied to local evidence remain
allowed. -/
def proofUsesGlobalRawTidy (prf : Expr) : MetaM Bool := do
  let prf ← instantiateMVars prf
  let env ← getEnv
  let rawModules := (rawImportClosureExt.getState env).get
  for c in prf.getUsedConstants do
    if isRawFamilyName c then return true
    if mayUseRaw env rawModules c then
      if let some info := env.find? c then
        let rawConcl ← withReducible <| forallTelescopeReducing info.type fun _ concl => do
          if ← isProp concl then rawTransitionPremise concl else pure false
        if rawConcl then return true
  return false

/-- Whether a definition's lambda-stripped body directly wraps `Function.Embedding.trans` or
`Function.Embedding.mk` (such as `enc_structure` encodings that should stay folded). -/
def isOpaqueEncDef (info : DefinitionVal) : Bool :=
  let rec bodyHead : Expr → Expr
    | .lam _ _ b _ => bodyHead b
    | .mdata _ b => bodyHead b
    | x => x
  let bh := bodyHead info.value
  bh.isAppOf ``Function.Embedding.trans || bh.isAppOf ``Function.Embedding.mk

/-- Whether an encoding expression contains a semireducible alias (such as `encCNF`) or a local
variable/projection whose unfolding does not immediately expose `Function.Embedding.trans` or
`Function.Embedding.mk`. -/
partial def hasUnfoldableEncAlias (env : Environment) (e : Expr) : MetaM Bool := do
  let e := (← instantiateMVars e).consumeMData
  match e.getAppFn with
  | .fvar _ | .proj .. => return true
  | .const nm _ =>
    if env.isProjectionFn nm then return true
    if (← getReducibilityStatus nm) == .semireducible then
      if let some (.defnInfo info) := env.find? nm then
        if !isOpaqueEncDef info then return true
    else if (← getReducibilityStatus nm) == .reducible then
      let e' ← whnfR e
      if e' != e then return ← hasUnfoldableEncAlias env e'
    if #[`Cslib.Encoding.encProd, `Cslib.Encoding.encList,
        `Turing.MultiTapeTM.encSilentOption, `Cslib.Encoding.encOption,
        `Cslib.Encoding.encSum, `Cslib.Encoding.encSigma,
        `Turing.MultiTapeTM.encPi, `Turing.MultiTapeTM.encDPi,
        `Turing.MultiTapeTM.encOfEquiv, `Cslib.Encoding.encDelimited].contains nm then
      for a in e.getAppArgs do
        if ← hasUnfoldableEncAlias env a then return true
    return false
  | _ => return false

/-- Check whether two encodings are definitionally equal, trying `.instances` transparency first
and falling back to default transparency only when either side contains a non-opaque alias or
local projection, keeping `enc_structure` encodings folded. -/
def isEncDefEq (e1 e2 : Expr) : MetaM Bool := do
  if ← withTransparency .instances (isDefEq e1 e2) then return true
  let env ← getEnv
  if (← hasUnfoldableEncAlias env e1) || (← hasUnfoldableEncAlias env e2) then
    isDefEq e1 e2
  else
    return false

/-- Whether `encOut` is the concrete encoding constant `expected` (directly or after reducible
WHNF of a non-primitive encoding constant). -/
private def isConcreteEncoding (encOut : Expr) (expected : Name) : MetaM Bool := do
  let encOut := (← instantiateMVars encOut).consumeMData
  if encOut.isConstOf expected then return true
  if encOut.isConst && !encOut.isConstOf `Cslib.Encoding.encNat &&
      !encOut.isConstOf `Turing.MultiTapeTM.encUnary &&
      !encOut.isConstOf `Cslib.Encoding.encBool &&
      !encOut.isConstOf `Cslib.Encoding.encBits then
    return (← whnfR encOut).isConstOf expected
  return false

/-- Reduce beta/eta/iota/projection redexes (including constructor-applied matchers exposed by
unfolding) while preserving `let` bindings for sharing. -/
def normNoZeta (e : Expr) : MetaM Expr := do
  let cfg : Simp.Config :=
    { zeta := false, zetaDelta := false, zetaHave := false, letToHave := true, decide := false }
  let (res, _) ← Simp.main e (← Simp.mkContext (config := cfg))
  return res.expr

/-- Replace `goal`'s target with `t'` when `t' != t` and the two are definitionally equal. -/
def replaceTargetIfDefEq (goal : MVarId) (t t' : Expr) : MetaM MVarId := do
  if t' != t then
    if ← withNewMCtxDepth (isDefEq t t') then return ← goal.replaceTargetDefEq t'
  return goal

/-- Allocate a fresh metavariable of type `ty`, solve it with `recSolve`, and instantiate it. -/
def solveMVar (recSolve : MVarId → MetaM Unit) (ty : Expr) : MetaM Expr := do
  let mv ← mkFreshExprMVar ty
  recSolve mv.mvarId!
  instantiateMVars mv

/-- Transform the main goal target and all non-`let` local hypotheses in place via defeq
replacement. -/
def mapGoalAndCertHyps (f : Expr → MetaM Expr) : TacticM Unit := withMainContext do
  let mut goal ← getMainGoal
  let t ← instantiateMVars (← goal.getType)
  goal ← replaceTargetIfDefEq goal t (← f t)
  for decl in ← getLCtx do
    if decl.isImplementationDetail || decl.isLet then continue
    let ty ← instantiateMVars decl.type
    let ty' ← f ty
    if ty' != ty then
      if ← withNewMCtxDepth (isDefEq ty ty') then
        goal ← goal.replaceLocalDeclDefEq decl.fvarId ty'
  replaceMainGoal [goal]

/-- Flatten one irrefutable match step on `Prod` or any single-constructor non-dependent
structure (`enc_structure`, `dec_structure`, etc.). -/
private def structMatchStep? (e : Expr) : MetaM (Option Simp.Result) := do
  let e := e.consumeMData
  let env ← getEnv
  if let some (.str structName "casesOn") := e.getAppFn.constName? then
    if isStructure env structName then
      let numParams := match env.find? structName with
        | some (.inductInfo ind) => ind.numParams
        | _ => 0
      let args := e.getAppArgs
      if args.size == numParams + 3 then
        if ← lambdaTelescope args[numParams]! fun xs b =>
            pure (xs.size == 1 && !b.containsFVar xs[0]!.fvarId!) then
          let projs? ← (getStructureInfo env structName).fieldNames.mapM fun f =>
            observing? (mkProjection args[numParams + 1]! f)
          if projs?.all Option.isSome then
            let rhs := (mkAppN args[numParams + 2]! (projs?.filterMap id)).headBeta
            if ← withNewMCtxDepth (isDefEq e rhs) then return some { expr := rhs, proof? := none }
  let some m ← matchMatcherApp? e | return none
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
        if ← withNewMCtxDepth (isDefEq e rhs) then return some { expr := rhs, proof? := none }
  unless m.discrs.size ≥ 1 && m.alts.size == 1 && m.remaining.isEmpty do return none
  unless ← lambdaTelescope m.motive fun xs b =>
      pure (!xs.any fun x => b.containsFVar x.fvarId!) do return none
  let mut changed := false
  let mut newDiscrs := #[]
  for d in m.discrs do
    let dTy ← whnfR (← inferType d)
    if let some structName := dTy.getAppFn.constName? then
      if isStructure env structName && !(← isProp dTy) then
        let vals? ← (getStructureFields env structName).mapM fun f => observing? (mkProjection d f)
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
    if ← withNewMCtxDepth (isDefEq e rhs) then return some { expr := rhs, proof? := none }
  return none

/-- Flatten irrefutable matches on `Prod` and single-constructor structures without zeta-reducing
`let` bindings. -/
def flattenStructMatches (e : Expr) : MetaM Expr := do
  let env ← getEnv
  let hasMatch := (e.find? fun
    | .const (.str s "casesOn") _ => isStructure env s
    | .const (.str _ s) _ => s.startsWith "match_"
    | _ => false).isSome
  unless hasMatch do return e
  let cfg : Simp.Config :=
    { Simp.neutralConfig with dsimp := false, zetaHave := false, letToHave := true }
  let (res, _) ← Simp.main e (← Simp.mkContext (config := cfg))
    (methods := { pre := fun s => return match ← structMatchStep? s with
      | some r => .visit r | none => .continue })
  return res.expr

/-- Descriptor for one complexity judgment lowered by `realize_ppt` and `realize_oracle_ppt`. -/
structure PredSpec where
  /-- Predicate constant name (`IsOraclePPTOn`, `IsPPTOn`, or `ComputableInPolyTime`). -/
  pred : Name
  /-- Total number of arguments to `pred`. -/
  arity : Nat
  /-- Index of the program argument. -/
  progIdx : Nat
  /-- Index of the input domain type. -/
  domIdx : Nat
  /-- Index of the output type. -/
  outTyIdx : Nat
  /-- Index of the input encoding. -/
  encInIdx : Nat
  /-- Index of the output encoding. -/
  encOutIdx : Nat
  /-- Composition/preprocessing theorem (`preprocess` or `comp'`). -/
  compRule : Name

/-- Judgment descriptor for `IsOraclePPTOn`. -/
def oraclePPTSpec : PredSpec :=
  ⟨`Cslib.Probability.IsOraclePPTOn, 7, 6, 1, 2, 4, 5, `Cslib.Probability.IsOraclePPTOn.preprocess⟩

/-- Judgment descriptor for `IsPPTOn`. -/
def pptSpec : PredSpec :=
  ⟨`Cslib.Probability.IsPPTOn, 5, 4, 0, 1, 2, 3, `Cslib.Probability.IsPPTOn.preprocess⟩

/-- Judgment descriptor for `ComputableInPolyTime`. -/
def polyTimeSpec : PredSpec :=
  ⟨`Turing.MultiTapeTM.ComputableInPolyTime, 5, 2, 0, 1, 3, 4,
    `Turing.MultiTapeTM.ComputableInPolyTime.comp'⟩

/-- Unfold leading `Function.comp` and `id` applications at the head of `e`. -/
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
results) and unfold `Function.comp`/`id` at the head. -/
def unwrapProgram (prog : Expr) : MetaM Expr := do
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

/-- Reduce beta-redexes, `Prod.fst`/`Prod.snd` projections of `Prod.mk`, and `Function.comp`/`id`
redexes in one structural pass. -/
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
def normCertProg (e : Expr) : MetaM Expr := do
  let p ← unwrapProgram (← flattenStructMatches e)
  let p ← if (p.find? (·.isLet)).isSome then zetaReduce p else pure p
  return reduceProdBeta p

/-- Extract the `Prod.fst` (`false`) / `Prod.snd` (`true`) projection path rooted at `root`,
returning `none` when `e` is not a pure `Prod` projection chain of `root`. -/
def extractProjPath (root : FVarId) : Expr → Option (List Bool)
  | .fvar fv => if fv == root then some [] else none
  | .mdata _ b => extractProjPath root b
  | .proj ``Prod 0 b => (extractProjPath root b).map (· ++ [false])
  | .proj ``Prod 1 b => (extractProjPath root b).map (· ++ [true])
  | .app f a =>
    if f.isAppOfArity ``Prod.fst 2 then (extractProjPath root a).map (· ++ [false])
    else if f.isAppOfArity ``Prod.snd 2 then (extractProjPath root a).map (· ++ [true])
    else none
  | _ => none

/-- Collect all distinct `Prod` projection paths of `root` occurring in `e`. -/
private partial def collectProjPaths (root : FVarId) (e : Expr) (acc : Array (List Bool) := #[]) :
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

/-- Construct a tuple-shaped metavariable function `dom → ty`, expanding `Prod` and `PUnit` so
higher-order unification can solve each component independently. When `paths?` is supplied, only
`Prod` coordinates with a non-empty projection path are split (keeping opaque tuple aliases intact).
-/
partial def mkTupleArgMVar (dom ty : Expr) (paths? : Option (Array (List Bool)) := none)
    (fuel : Nat := 32) : MetaM Expr := do
  match fuel with
  | 0 => mkFreshExprMVar (← mkArrow dom ty)
  | fuel + 1 =>
    let ty ← whnfR ty
    let shouldSplit := match paths? with
      | some paths => paths.any (!·.isEmpty)
      | none => true
    if shouldSplit && ty.isAppOfArity ``Prod 2 then
      let leftPaths? := paths?.map fun paths =>
        paths.filterMap fun | false :: rest => some rest | _ => none
      let rightPaths? := paths?.map fun paths =>
        paths.filterMap fun | true :: rest => some rest | _ => none
      let a ← mkTupleArgMVar dom (ty.getArg! 0) leftPaths? fuel
      let b ← mkTupleArgMVar dom (ty.getArg! 1) rightPaths? fuel
      withLocalDeclD `x dom fun x => do
        mkLambdaFVars #[x] (← mkAppM ``Prod.mk #[mkApp a x, mkApp b x])
    else if ty.isConstOf ``PUnit then
      withLocalDeclD `x dom fun x => mkLambdaFVars #[x] (mkConst ``PUnit.unit ty.constLevels!)
    else mkFreshExprMVar (← mkArrow dom ty)

/-- Return `true` when `ty` is a constant `ComputableInPolyTime` goal whose output encoding is still
an unassigned metavariable. -/
def isConstCompWithMVarOut (ty : Expr) : MetaM Bool := do
  let ty := (← whnfR ty).consumeMData
  unless ty.isAppOfArity `Turing.MultiTapeTM.ComputableInPolyTime 5 do return false
  unless (← instantiateMVars ty.getAppArgs[4]!).hasExprMVar do return false
  let prog ← unwrapProgram ty.getAppArgs[2]!
  lambdaBoundedTelescope prog 1 fun xs b =>
    pure (xs.size == 1 && !b.consumeMData.containsFVar xs[0]!.fvarId!)

/-- Return `true` when `ty` is a certificate goal whose input encoding still contains a
metavariable. -/
def hasMVarEncIn (ty : Expr) : MetaM Bool := do
  let ty := (← whnfR (← instantiateMVars ty)).consumeMData
  let idx? :=
    if ty.isAppOfArity `Turing.MultiTapeTM.ComputableInPolyTime 5 then some 3
    else if ty.isAppOfArity `Cslib.Probability.IsPPTOn 5 then some 2
    else if ty.isAppOfArity `Cslib.Probability.IsOraclePPTOn 7 then some 4
    else none
  match idx? with
  | some i => return (← instantiateMVars ty.getAppArgs[i]!).hasExprMVar
  | none => return false

/-- Return the head constant or projected structure field name of `body`. -/
def headConstName? (body : Expr) : MetaM (Option Name) := do
  let body := body.consumeMData
  match body with
  | .proj structName idx _ =>
    let fields := getStructureFields (← getEnv) structName
    if h : idx < fields.size then return some (structName ++ fields[idx])
    return none
  | _ => return body.getAppFn.constName?

/-- Return `true` when `e` is a `Prod.fst`/`Prod.snd` projection chain rooted at `x`. -/
def isProdProjOf (x : FVarId) (e : Expr) : Bool :=
  (extractProjPath x e).isSome

/-- Count occurrences of `fv` in `e` in a single pass, pruning subtrees with `!e.hasFVar` and
saturating at `2`. -/
partial def countFVarUpTo2 (fv : FVarId) (e : Expr) (acc : Nat := 0) : Nat :=
  if acc ≥ 2 || !e.hasFVar then acc
  else match e with
  | .fvar id => if id == fv then acc + 1 else acc
  | .app f a => countFVarUpTo2 fv a (countFVarUpTo2 fv f acc)
  | .lam _ d b _ | .forallE _ d b _ => countFVarUpTo2 fv b (countFVarUpTo2 fv d acc)
  | .letE _ t v b _ =>
    countFVarUpTo2 fv b (countFVarUpTo2 fv v (countFVarUpTo2 fv t acc))
  | .mdata _ b | .proj _ _ b => countFVarUpTo2 fv b acc
  | _ => acc

/-- Head-beta-reduce leading `.app`/`.lam`/`.mdata` redexes without zeta-reduction. -/
partial def headBetaMData (e : Expr) : Expr :=
  let e := e.consumeMData
  match e with
  | .app f a =>
    let f' := headBetaMData f
    if f'.isLambda then headBetaMData (mkApp f' a).headBeta
    else if f' != f then mkApp f' a else e
  | _ => e

/-- Record the first failing goal pretty-print in `hint` if none has been recorded yet. -/
def recordFailOn (hint : IO.Ref (Option String)) (t : Expr) : MetaM Unit := do
  if (← hint.get).isNone then hint.set (some (← ppExpr t).pretty)

/-- Apply certificate `h` to `goal` directly or via `spec.compRule` (`preprocess` / `comp'`) with
an automatically inferred path-guided argument map `arg : dom → certDom` (splitting only `Prod`
coordinates actually projected by `h` so opaque tuple aliases stay intact). -/
def applyCertWithArg (goal : MVarId) (h : Expr) (spec : PredSpec)
    (recSolve : MVarId → MetaM Unit) (unfoldWrappers : Expr → MetaM Expr := pure)
    (checkOut : Bool := false) : MetaM Unit := do
  let target := (← whnfR (← instantiateMVars (← goal.getType))).consumeMData
  let hty ← flattenStructMatches
    (← whnfR (← unfoldWrappers (← instantiateMVars (← inferType h)))).consumeMData
  unless target.isAppOfArity spec.pred spec.arity && hty.isAppOfArity spec.pred spec.arity do
    throwError "cert arity mismatch"
  if ← withTransparency .instances (isDefEq hty target) then goal.assign h; return
  let hty := (← instantiateMVars hty).consumeMData
  if checkOut then
    unless ← isDefEq hty.getAppArgs[spec.outTyIdx]! target.getAppArgs[spec.outTyIdx]! do
      throwError "cert out type mismatch"
    unless ← isDefEq hty.getAppArgs[spec.encOutIdx]! target.getAppArgs[spec.encOutIdx]! do
      throwError "cert out encoding mismatch"
  else
    unless ← isEncDefEq hty.getAppArgs[spec.encOutIdx]! target.getAppArgs[spec.encOutIdx]! do
      throwError "cert out encoding mismatch"
  let hty := (← instantiateMVars hty).consumeMData
  let dom := target.getAppArgs[spec.domIdx]!
  let prog ← unwrapProgram target.getAppArgs[spec.progIdx]!
  let certProg ← normCertProg hty.getAppArgs[spec.progIdx]!
  if ← tryMeta do
      unless ← withTransparency .instances (isDefEq certProg prog) do throwError ""
      unless ← isEncDefEq hty.getAppArgs[spec.encInIdx]! target.getAppArgs[spec.encInIdx]! do
        throwError ""
      unless ← isEncDefEq hty.getAppArgs[spec.encOutIdx]! target.getAppArgs[spec.encOutIdx]! do
        throwError ""
      unless ← isDefEq hty target do throwError ""
      goal.assign h
  then return
  let certDom := hty.getAppArgs[spec.domIdx]!
  let projPaths ← lambdaBoundedTelescope certProg 1 fun xs body =>
    if xs.size == 1 then pure (collectProjPaths xs[0]!.fvarId! body) else pure #[]
  let arg ← mkTupleArgMVar dom certDom (some projPaths)
  let composed ← withLocalDeclD `x dom fun x =>
    mkLambdaFVars #[x] (reduceProdBeta (mkApp certProg (mkApp arg x)))
  unless ← withTransparency .instances (isDefEq composed prog) do
    throwError "cert call mismatch"
  let arg ← instantiateMVars arg
  if checkOut && arg.hasExprMVar then throwError "cert arg undetermined"
  let argGoalTy ← mkAppOptM `Turing.MultiTapeTM.ComputableInPolyTime
    #[dom, certDom, arg, target.getAppArgs[spec.encInIdx]!, hty.getAppArgs[spec.encInIdx]!]
  if ← withNewMCtxDepth (withReducible (isDefEq argGoalTy target)) then throwError "no progress"
  let argGoal ← solveMVar recSolve argGoalTy
  if checkOut && argGoal.hasExprMVar && !(← instantiateMVars target).hasExprMVar then
    throwError "cert arg proof has unassigned metavariables"
  let prf ← instantiateMVars (← mkAppM spec.compRule #[h, argGoal])
  if checkOut && prf.hasExprMVar && !(← instantiateMVars h).hasExprMVar &&
      !(← instantiateMVars target).hasExprMVar then
    throwError "cert proof has unassigned metavariables"
  unless ← isDefEq (← inferType prf) target do throwError "cert result mismatch"
  goal.assign prf

/-- Try to discharge `goal` by matching a local certificate hypothesis with the same program head
constant (directly or via `applyCertWithArg`). -/
def tryLocalCall (goal : MVarId) (spec : PredSpec) (recSolve : MVarId → MetaM Unit)
    (unfoldWrappers : Expr → MetaM Expr := pure) (checkOut : Bool := false) : MetaM Bool :=
  goal.withContext do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  unless target.isAppOfArity spec.pred spec.arity do return false
  let (head, headName?) ←
    lambdaTelescope (← Core.betaReduce (← etaExpand target.getAppArgs[spec.progIdx]!))
      fun _ b => do pure (b.getAppFn, ← headConstName? b)
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let dty := (← whnfR (← unfoldWrappers
      (← instantiateMVars decl.type).consumeMData)).consumeMData
    unless dty.isAppOfArity spec.pred spec.arity do continue
    let (certHead, certHeadName?) ←
      lambdaTelescope (← Core.betaReduce (← etaExpand dty.getAppArgs[spec.progIdx]!))
        fun _ b => do pure (b.getAppFn, ← headConstName? b)
    if certHead == head || (headName?.isSome && certHeadName? == headName?) then
      if ← tryMeta (applyCertWithArg goal decl.toExpr spec recSolve unfoldWrappers checkOut) then
        return true
  return false

/-- Whether `e` is a cheap projection chain (including structure projections and local function
applications) rooted at `x` that should be inlined rather than shared via `comp'`/`prod`. -/
private def isCheapProjChain (env : Environment) (x : FVarId) : Expr → Bool
  | .fvar fv => fv == x
  | .mdata _ b | .proj _ _ b => isCheapProjChain env x b
  | .app f a =>
    match f.getAppFn.constName? with
    | some fn =>
      let isStructProj :=
        fn == ``Prod.fst || fn == ``Prod.snd ||
        match env.getProjectionFnInfo? fn with
        | some info => f.getAppNumArgs == info.numParams
        | none => false
      isStructProj && isCheapProjChain env x a
    | none => f.isFVar && isCheapProjChain env x a
  | _ => false

/-- Certify a shared `let` binding value `vFn : dom → t`, preferring stronger representations
(`encUnary` over `encNat`, skipping `encUnary` first for binary `HPow.hPow`; `encBits` over
`encList encBool`) using `recSpec` before falling back to a fresh encoding metavariable under
`recSolve`. -/
private def tryCertLetVal (dom t vFn encIn : Expr)
    (recSolve recSpec : MVarId → MetaM Unit) : MetaM (Option (Expr × Expr)) := do
  let env ← getEnv
  let tW ← whnfR t
  let tryWithEnc (solver : MVarId → MetaM Unit) (encMid : Expr) :
      MetaM (Option (Expr × Expr)) := do
    let saved ← saveState
    try
      let hv ← solveMVar solver
        (← mkAppOptM `Turing.MultiTapeTM.ComputableInPolyTime #[dom, t, vFn, encIn, encMid])
      let encMid ← instantiateMVars encMid
      if encMid.hasExprMVar then throwError "undetermined let encoding"
      return some (hv, encMid)
    catch ex =>
      if ex.isInterrupt || ex.isRuntime then throw ex
      saved.restore
      return none
  let tryConstEnc (nm : Name) : MetaM (Option (Expr × Expr)) :=
    if env.contains nm then tryWithEnc recSpec (mkConst nm) else pure none
  if tW.isConstOf ``Nat then
    let isPow ← lambdaBoundedTelescope vFn 1 fun _ vb =>
      pure (vb.consumeMData.isAppOf ``HPow.hPow)
    if isPow then
      if let some res ← tryConstEnc `Cslib.Encoding.encNat then return some res
    if let some res ← tryConstEnc `Turing.MultiTapeTM.encUnary then return some res
    if !isPow then
      if let some res ← tryConstEnc `Cslib.Encoding.encNat then return some res
  else if tW.isAppOfArity ``List 1 && tW.getAppArgs[0]!.isConstOf ``Bool then
    if let some res ← tryConstEnc `Cslib.Encoding.encBits then return some res
  let encMid ← mkFreshExprMVar (← mkAppM ``Function.Embedding #[t, listBoolTy])
  tryWithEnc recSolve encMid

/-- Tail-recursive helper for `peelOrShareLet` avoiding nested `MProd` loop-state projections. -/
private partial def peelOrShareLetLoop (goal : MVarId) (spec : PredSpec)
    (recSolve recSpec : MVarId → MetaM Unit) (allowShare : Bool)
    (recSolveNoShare? : Option (MVarId → MetaM Unit)) (unwindOnShareFail : Bool)
    (target : Expr) (args : Array Expr) (dom encIn : Expr) (xs : Array Expr) (x : Expr)
    (cur : Expr) (peeled : Bool) : MetaM (Bool × Option Expr) := do
  let cur := headBetaMData cur
  let .letE _ t v body _ := cur
    | if peeled then return (false, some (← mkLambdaFVars xs cur))
      else return (false, none)
  let env ← getEnv
  let eligible ← if !allowShare then pure false else
    if !v.hasFVar || v == x || isCheapProjChain env x.fvarId! v ||
        !v.containsFVar x.fvarId! || t.containsFVar x.fvarId! || t.hasExprMVar then
      pure false
    else if (← whnf (← inferType t)) != Expr.sort (Level.succ Level.zero) then pure false
    else withLocalDeclD `y t fun y =>
      pure (countFVarUpTo2 y.fvarId! (body.instantiate1 y) ≥ 2)
  if eligible then
    let vFn ← mkLambdaFVars xs v
    let pairTy ← mkAppM ``Prod #[dom, t]
    let bFn ← withLocalDeclD `p pairTy fun p => do
      let p1 ← mkAppM ``Prod.fst #[p]
      let p2 ← mkAppM ``Prod.snd #[p]
      mkLambdaFVars #[p] ((body.instantiate1 p2).replaceFVar x p1)
    let preShare ← saveState
    if let some (hv, encMid) ← tryCertLetVal dom t vFn encIn recSolve recSpec then
      if ← tryMeta do
          let newArgs := (args.set! spec.domIdx pairTy)
            |>.set! spec.encInIdx (← mkAppM `Cslib.Encoding.encProd #[encIn, encMid])
            |>.set! spec.progIdx bFn
          let hb ← solveMVar recSolve (mkAppN target.getAppFn newArgs)
          let hpair ← mkAppM `Turing.MultiTapeTM.ComputableInPolyTime.prod
            #[← mkAppOptM `Turing.MultiTapeTM.ComputableInPolyTime.id' #[dom, encIn], hv]
          let prf ← mkAppM spec.compRule #[hb, hpair]
          if spec.pred != polyTimeSpec.pred then
            unless ← withConfig (fun c => { c with zeta := true, zetaHave := true })
                (isDefEq (← inferType prf) target) do
              throwError "let step mismatch"
          goal.assign prf
      then return (true, none)
      preShare.restore
      -- Sharing failed after `hv` succeeded: either run a single whole-chain inline fallback at
      -- the outermost `let`, unwind immediately from a nested speculative share, or peel one `let`.
      if let some recNoShare := recSolveNoShare? then
        if ← tryMeta do
            let mut inlineCur := headBetaMData (body.instantiate1 v)
            while true do
              inlineCur := headBetaMData inlineCur
              let .letE _ _ iv ib _ := inlineCur | break
              inlineCur := headBetaMData (ib.instantiate1 iv)
            let inlineProg ← mkLambdaFVars xs inlineCur
            let inlineTarget := mkAppN target.getAppFn (args.set! spec.progIdx inlineProg)
            recNoShare (← goal.replaceTargetDefEq inlineTarget)
        then return (true, none)
        throwError "let-sharing and inline fallback both failed"
      if unwindOnShareFail then
        throwError "let-sharing failed"
  peelOrShareLetLoop goal spec recSolve recSpec allowShare recSolveNoShare? unwindOnShareFail
    target args dom encIn xs x (body.instantiate1 v) true

/-- Peel consecutive ineligible top-level `let` bindings inside `prog` without consuming search
depth, stopping to share a computed binding once via `comp'`/`preprocess` (preferring stronger
representations `encUnary` / `encBits`) when it passes cheap admissibility checks and occurs at
least twice. Returns `none` if `goal` was closed by sharing or inline fallback, or `some goal'`
(with any peeled `let`s already applied) to continue at the same search depth. -/
def peelOrShareLet (goal : MVarId) (spec : PredSpec)
    (recSolve : MVarId → MetaM Unit) (allowShare : Bool := true)
    (recSolveNoShare? : Option (MVarId → MetaM Unit) := none)
    (unwindOnShareFail : Bool := false)
    (recSpec? : Option (MVarId → MetaM Unit) := none) : MetaM (Option MVarId) :=
  goal.withContext do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  unless target.isAppOfArity spec.pred spec.arity do return some goal
  let args := target.getAppArgs
  let dom := args[spec.domIdx]!
  let encIn := args[spec.encInIdx]!
  let prog ← unwrapProgram args[spec.progIdx]!
  let (closed, newProg?) ← lambdaBoundedTelescope prog 1 fun xs b => do
    unless xs.size == 1 do return (false, none)
    let x := xs[0]!
    let cur := headBetaMData b
    peelOrShareLetLoop goal spec recSolve (recSpec?.getD recSolve) allowShare recSolveNoShare?
      unwindOnShareFail target args dom encIn xs x cur (cur != b.consumeMData)
  if closed then return none
  let some newProg := newProg? | return some goal
  let newTarget := mkAppN target.getAppFn (args.set! spec.progIdx newProg)
  if spec.pred == polyTimeSpec.pred then
    return some (← goal.replaceTargetDefEq newTarget)
  let ok ← withNewMCtxDepth <|
    withConfig (fun c => { c with zeta := true, zetaHave := true }) (isDefEq target newTarget)
  if ok then return some (← goal.replaceTargetDefEq newTarget)
  return some goal

/-- Run `peelOrShareLet` and return the refreshed `(goal, target)` if not already closed. -/
def peelAndRefresh (goal : MVarId) (spec : PredSpec) (recSolve : MVarId → MetaM Unit)
    (allowShare : Bool := true) (recSpec? : Option (MVarId → MetaM Unit) := none) :
    MetaM (Option (MVarId × Expr)) := do
  let some goal ← peelOrShareLet goal spec recSolve allowShare none false recSpec? | return none
  let target := (← Core.betaReduce (← instantiateMVars (← goal.getType))).consumeMData
  return some (goal, target)

/-- Apply theorem `proof` to `goal`, falling back to program-first unification when left-to-right
`goal.apply` blocks on output projections or wrapper encodings. -/
def applyThmProgFirst (goal : MVarId) (proof : Expr) (spec : PredSpec)
    (solveSgs : List MVarId → MetaM Unit) (unfoldWrappers : Expr → MetaM Expr := pure)
    (progFirstOnlyOracleOrPPT : Bool := false) : MetaM Unit := do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  if target.isAppOfArity spec.pred spec.arity then
    let outCompat ← withoutModifyingState do
      let (_, _, concl) ← forallMetaTelescope (← instantiateMVars (← inferType proof))
      let concl := (← whnfR (← unfoldWrappers concl)).consumeMData
      if concl.isAppOfArity spec.pred spec.arity then
        let conclOut := (← instantiateMVars concl.getAppArgs[spec.encOutIdx]!).consumeMData
        if !conclOut.hasExprMVar then
          isEncDefEq conclOut target.getAppArgs[spec.encOutIdx]!
        else pure true
      else pure true
    unless outCompat do throwError "out encoding mismatch"
  let saved ← saveState
  let sgs ←
    try goal.apply proof
    catch ex =>
      if ex.isInterrupt || ex.isRuntime then throw ex
      if progFirstOnlyOracleOrPPT &&
          !(spec.pred == `Cslib.Probability.IsOraclePPTOn ||
            spec.pred == `Cslib.Probability.IsPPTOn) then
        throw ex
      saved.restore
      let (mvars, _, concl) ← forallMetaTelescope (← instantiateMVars (← inferType proof))
      let concl ← flattenStructMatches (← whnfR (← unfoldWrappers concl)).consumeMData
      unless concl.isAppOfArity spec.pred spec.arity &&
          target.isAppOfArity spec.pred spec.arity do
        throwError "pred mismatch"
      unless ← isDefEq concl.getAppArgs[spec.progIdx]! target.getAppArgs[spec.progIdx]! do
        throwError "prog mismatch"
      unless ← isDefEq concl target do throwError "concl mismatch"
      let mut sgs : Array MVarId := #[]
      for mv in mvars do
        if !(← mv.mvarId!.isAssigned) then sgs := sgs.push mv.mvarId!
      goal.assign (mkAppN proof mvars)
      pure sgs.toList
  for sg in sgs do
    if ← withNewMCtxDepth (isDefEq (← instantiateMVars (← sg.getType)) target) then
      throwError "no progress"
  solveSgs sgs

/-- Apply a theorem directly via `applyThmProgFirst` or via `applyCertWithArg` preprocessing. -/
def tryApplyOrPreprocess (goal : MVarId) (mkProof : MetaM Expr) (spec : PredSpec)
    (recSolve : MVarId → MetaM Unit) (solveSgs : List MVarId → MetaM Unit)
    (unfoldWrappers : Expr → MetaM Expr := pure) (checkOut : Bool := false)
    (progFirstOnlyOracleOrPPT : Bool := false) : MetaM Bool := do
  if ← tryMeta do
      applyThmProgFirst goal (← mkProof) spec solveSgs unfoldWrappers progFirstOnlyOracleOrPPT
  then return true
  tryMeta do
    let proof ← mkProof
    let (mvars, _, concl) ← forallMetaTelescope (← instantiateMVars (← inferType proof))
    let concl ← unfoldWrappers concl
    unless (← whnfR concl).consumeMData.isAppOfArity spec.pred spec.arity do
      throwError "pred mismatch"
    applyCertWithArg goal (mkAppN proof mvars) spec recSolve unfoldWrappers checkOut
    solveSgs (mvars.toList.map (·.mvarId!))

/-- Apply one registered `@[fun_prop]` theorem for the head constant of `prog`, handing all
subgoals back to `solveSgs` / `recSolve`. -/
def tryFunPropHead (goal : MVarId) (spec : PredSpec) (recSolve : MVarId → MetaM Unit)
    (solveSgs : List MVarId → MetaM Unit) (unfoldWrappers : Expr → MetaM Expr := pure)
    (checkOut : Bool := false) (progFirstOnlyOracleOrPPT : Bool := false) :
    MetaM Bool :=
  goal.withContext do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  unless target.isAppOfArity spec.pred spec.arity do return false
  let skipHeads := #[``Prod.mk, ``Prod.fst, ``Prod.snd, ``ite, ``Option.elim, ``Sum.elim,
    ``Bind.bind, ``Functor.map, ``Pure.pure]
  let thms ← lambdaTelescope (← Core.betaReduce (← etaExpand target.getAppArgs[spec.progIdx]!))
    fun _ b => do
      let body := b.consumeMData
      let some headName ← headConstName? body | return #[]
      if skipHeads.contains headName then return #[]
      let thms ← Mathlib.Meta.FunProp.getTheoremsForFunction headName spec.pred
      if !thms.isEmpty then return thms
      let some reducedName ← headConstName? (← whnfR body).consumeMData | return #[]
      if reducedName == headName || skipHeads.contains reducedName then return #[]
      Mathlib.Meta.FunProp.getTheoremsForFunction reducedName spec.pred
  for thm in thms do
    if ← tryApplyOrPreprocess goal thm.getProof spec recSolve solveSgs unfoldWrappers checkOut
        progFirstOnlyOracleOrPPT then
      return true
  return false

/-- Build a `Turing.MultiTapeTM.ComputableInPolyTime.<name>` rule name. -/
private def ptRule (s : String) : Name :=
  `Turing.MultiTapeTM.ComputableInPolyTime ++ Name.mkSimple s

/-- Syntax-directed rule table for core `ComputableInPolyTime` combinators, shared by `polytime`
and `realize_ppt`. Each entry is `(headConst, candidateRules, eagerPremiseTags)`. -/
private def polyTimeCompRuleTable (outTy encOut : Expr) (includeFlatMapToBits : Bool := false) :
    Array (Name × Array Name × Array Name) :=
  let isListBool := outTy.isAppOfArity ``List 1 && outTy.getAppArgs[0]!.isConstOf ``Bool
  let bits := encOut.isConstOf `Cslib.Encoding.encBits
  let bitsOrMVar := bits || (isListBool && encOut.hasExprMVar)
  let natOrMVar := encOut.isConstOf `Cslib.Encoding.encNat || encOut.hasExprMVar
  let unaryOrMVar := encOut.isConstOf `Turing.MultiTapeTM.encUnary || encOut.hasExprMVar
  let natPair (u b : String) :=
    (if unaryOrMVar then #[ptRule u] else #[]) ++ (if natOrMVar then #[ptRule b] else #[])
  let bitsOrList (b l : String) :=
    (if bitsOrMVar then #[ptRule b] else #[]) ++ (if !bits then #[ptRule l] else #[])
  #[ (``Prod.mk, #[ptRule "prod"], #[]),
     (``Bool.and, #[ptRule "bool_and'"], #[]),
     (``Bool.or, #[ptRule "bool_or'"], #[]),
     (``BEq.beq, #[ptRule "beq"], #[]),
     (``bne, #[ptRule "bne"], #[]),
     (``HAdd.hAdd, natPair "unary_add'" "binary_add'", #[]),
     (``HSub.hSub, natPair "unary_sub'" "binary_sub'", #[]),
     (``HMul.hMul, natPair "unary_mul'" "binary_mul'", #[]),
     (``HDiv.hDiv, natPair "unary_div'" "binary_div'", #[]),
     (``HMod.hMod, natPair "unary_mod'" "binary_mod'", #[]),
     (``Option.elim, #[ptRule "optionElimWithInput"], #[`hvalue]),
     (``Option.map, #[ptRule "optionMapWithInput"], #[`hvalue]),
     (``Option.getD, #[ptRule "optionGetDWithInput"], #[`hvalue]),
     (``Sum.elim, #[ptRule "sumElimWithInput"], #[]),
     (``List.map, bitsOrList "mapToBitsWithInput" "mapWithInput", #[`hlist]),
     (``List.flatMap,
       if includeFlatMapToBits then bitsOrList "flatMapToBitsWithInput" "flatMapWithInput"
       else if !bits then #[ptRule "flatMapWithInput"] else #[], #[`hlist]),
     (``List.filter, if !bits then #[ptRule "filterWithInput"] else #[], #[`hlist]),
     (``List.find?, #[ptRule "findWithInput"], #[`hlist]),
     (``List.reverse, bitsOrList "bitsReverseWithInput" "listReverseWithInput", #[]),
     (``List.all, #[ptRule "allWithInput"], #[`hlist]),
     (``List.any, #[ptRule "bitsAnyWithInput", ptRule "anyWithInput"], #[`hlist]),
     (``List.countP, #[ptRule "countPWithInput"], #[`hlist]),
     (``List.contains, #[ptRule "contains"], #[]),
     (``List.idxOf, #[ptRule "idxOfWithInput"], #[`hlist]),
     (``List.count, if unaryOrMVar then #[ptRule "bitsCountWithInput"] else #[], #[`hlist]),
     (``List.getD,
       if outTy.isConstOf ``Bool then
         #[ptRule "bitsGetDWithInput", ptRule "listGetDWithInput", ptRule "listGetD_binary"]
       else #[ptRule "listGetDWithInput", ptRule "listGetD_binary"], #[`hlist, `hl]),
     (``List.take, bitsOrList "bitsTakeWithInput" "listTakeWithInput", #[`hlist]),
     (``List.drop, bitsOrList "bitsDropWithInput" "listDropWithInput", #[`hlist]),
     (``HAppend.hAppend, bitsOrList "bitsAppend" "listAppend'", #[]),
     (``List.append, bitsOrList "bitsAppend" "listAppend'", #[]),
     (``List.cons, bitsOrList "bitsCons" "cons'", #[]),
     (``Function.update, #[ptRule "pi_update'"], #[`hvalues]) ]

/-- Close a `ComputableInPolyTime` identity leaf via `id'`, `bitsToList`, `listToBits`,
`unary_to_binary`, or componentwise `encProd` coercion. -/
def tryPolyTimeIdentity (goal : MVarId) (encIn encOut : Expr)
    (tryRule : Name → MetaM Bool) (recSolve : MVarId → MetaM Unit) : MetaM Bool := do
  if ← tryRule (ptRule "id'") then return true
  let encLB ← mkAppM `Cslib.Encoding.encList #[mkConst `Cslib.Encoding.encBool]
  if ← tryMeta do
      unless ← withReducible (isDefEq encIn (mkConst `Cslib.Encoding.encBits)) do throwError ""
      unless ← withReducible (isDefEq encOut encLB) do throwError ""
      goal.assign (mkConst (ptRule "bitsToList"))
  then return true
  if ← tryMeta do
      unless ← withReducible (isDefEq encIn encLB) do throwError ""
      unless ← withReducible (isDefEq encOut (mkConst `Cslib.Encoding.encBits)) do throwError ""
      goal.assign (mkConst (ptRule "listToBits"))
  then return true
  if ← isConcreteEncoding encOut `Cslib.Encoding.encNat then
    if ← tryMeta do
        unless ← withReducible (isDefEq encIn (mkConst `Turing.MultiTapeTM.encUnary)) do
          throwError ""
        goal.assign (mkConst (ptRule "unary_to_binary"))
    then return true
  let encInW := (← whnfR (← instantiateMVars encIn)).consumeMData
  let encOutW := (← whnfR (← instantiateMVars encOut)).consumeMData
  if encInW.isAppOfArity `Cslib.Encoding.encProd 4 &&
      encOutW.isAppOfArity `Cslib.Encoding.encProd 4 then
    if ← tryMeta do
        let target := (← instantiateMVars (← goal.getType)).consumeMData
        let #[α, β, e1, e2] := encInW.getAppArgs | throwError ""
        let #[_, _, e1', e2'] := encOutW.getAppArgs | throwError ""
        let idA ← withLocalDeclD `a α fun a => mkLambdaFVars #[a] a
        let idB ← withLocalDeclD `b β fun b => mkLambdaFVars #[b] b
        let h1 ← solveMVar recSolve (← mkAppOptM `Turing.MultiTapeTM.ComputableInPolyTime
          #[α, α, idA, e1, e1'])
        let h2 ← solveMVar recSolve (← mkAppOptM `Turing.MultiTapeTM.ComputableInPolyTime
          #[β, β, idB, e2, e2'])
        let p1 ← mkAppM (ptRule "comp'") #[h1, ← mkAppOptM (ptRule "fst") #[α, β, e1, e2]]
        let p2 ← mkAppM (ptRule "comp'") #[h2, ← mkAppOptM (ptRule "snd") #[α, β, e1, e2]]
        let prf ← mkAppM (ptRule "prod") #[p1, p2]
        unless ← isDefEq (← inferType prf) target do throwError ""
        goal.assign prf
    then return true
  return false

/-- Discharge `enc (f x)` under `encBits` (or an open output encoding metavariable when
`allowMVarOut` is true) via `ComputableInPolyTime.encoding_comp`. -/
def tryPolyTimeEncodingComp (goal : MVarId) (target dom prog encIn encOut : Expr)
    (recSolve : MVarId → MetaM Unit) (allowMVarOut : Bool := true) : MetaM Bool := do
  unless encOut.isConstOf `Cslib.Encoding.encBits || (allowMVarOut && encOut.isMVar) do
    return false
  tryMeta do
    let (encArg, innerTy, innerFn) ← lambdaTelescope prog fun xs b => do
      let b := b.consumeMData
      unless xs.size == 1 && b.isAppOfArity ``DFunLike.coe 6 do throwError "not coe"
      let e := b.getAppArgs[4]!
      if e.containsFVar xs[0]!.fvarId! || e.isConstOf `Cslib.Encoding.encBits then
        throwError "skip"
      let eTy ← whnfR (← inferType e)
      unless eTy.isAppOfArity ``Function.Embedding 2 do throwError "not emb"
      return (e, eTy.getAppArgs[0]!, ← mkLambdaFVars xs b.getAppArgs[5]!)
    if encOut.isMVar then
      unless ← isDefEq encOut (mkConst `Cslib.Encoding.encBits) do throwError "not encBits"
    let hInner ← solveMVar recSolve (← mkAppOptM `Turing.MultiTapeTM.ComputableInPolyTime
      #[dom, innerTy, innerFn, encIn, encArg])
    let prf ← mkAppM (ptRule "encoding_comp") #[hInner]
    unless ← isDefEq (← inferType prf) target do throwError "encoding_comp mismatch"
    goal.assign prf

/-- Apply `ComputableInPolyTime` encoding coercions (`bitsToList`, optional `listToBits`, or
guarded `unary_to_binary`). -/
def tryPolyTimeCoercions (goal : MVarId) (target dom outTy encIn encOut : Expr)
    (allowBitsToList allowListToBits allowUnaryToBinary : Bool)
    (recSolve recNoConv : MVarId → MetaM Unit) : MetaM Bool := do
  let tryCoerce (convRule : Name) (midEnc : Expr) (solver : MVarId → MetaM Unit)
      (reducibleCheck : Bool) : MetaM Bool :=
    tryMeta do
      let hMid ← solveMVar solver (← mkAppOptM `Turing.MultiTapeTM.ComputableInPolyTime
        #[dom, outTy, target.getAppArgs[2]!, encIn, midEnc])
      let prf ← mkAppM (ptRule "comp'") #[mkConst convRule, hMid]
      let ok ← if reducibleCheck then withReducible (isDefEq (← inferType prf) target)
        else isDefEq (← inferType prf) target
      unless ok do throwError "coercion mismatch"
      goal.assign prf
  let isListBool := outTy.isAppOfArity ``List 1 && outTy.getAppArgs[0]!.isConstOf ``Bool
  if allowBitsToList && isListBool && encOut.isAppOfArity `Cslib.Encoding.encList 2 then
    if ← tryMeta do
        unless ← isDefEq encOut.getAppArgs[1]! (mkConst `Cslib.Encoding.encBool) do throwError ""
        unless ← tryCoerce (ptRule "bitsToList") (mkConst `Cslib.Encoding.encBits)
            recNoConv true do
          throwError ""
    then return true
  if allowListToBits && isListBool && encOut.isConstOf `Cslib.Encoding.encBits then
    let encLB ← mkAppM `Cslib.Encoding.encList #[mkConst `Cslib.Encoding.encBool]
    if ← tryCoerce (ptRule "listToBits") encLB recNoConv true then return true
  if allowUnaryToBinary && outTy.isConstOf ``Nat &&
      (← isConcreteEncoding encOut `Cslib.Encoding.encNat) then
    if ← tryCoerce (ptRule "unary_to_binary") (mkConst `Turing.MultiTapeTM.encUnary)
        recSolve false then
      return true
  return false

/-- Dispatch primitive `ComputableInPolyTime` heads (`Decoder.decode`, `not`, `xor`, `Option.some`,
`List.zip`, `List.length`, `List.tail`, `List.replicate`, `getElem?`, `decide`, and
`polyTimeCompRuleTable`) through caller-supplied `tryRule` and `solveSgs` callbacks. -/
def tryPolyTimePrimHead (goal : MVarId) (outTy encOut body : Expr) (xFVar? : Option FVarId)
    (recSolve : MVarId → MetaM Unit) (tryRule : Name → Array Name → MetaM Bool)
    (solveSgs : List MVarId → MetaM Unit) (includeFlatMapToBits : Bool := false)
    (extraRules : Array (Name × Array Name × Array Name) := #[]) : MetaM Bool := do
  let tryComp1 (mkH : MetaM Expr) : MetaM Bool :=
    tryMeta do applyCertWithArg goal (← mkH) polyTimeSpec recSolve
  let tryCompConst (c : Name) : MetaM Bool :=
    tryMeta do
      let e ← mkConstWithFreshMVarLevels c
      let (mvs, _, _) ← forallMetaTelescope (← inferType e)
      applyCertWithArg goal (mkAppN e mvs) polyTimeSpec recSolve
      solveSgs (mvs.toList.map (·.mvarId!))
  if body.isAppOf `Turing.MultiTapeTM.Decoder.decode && body.getAppNumArgs ≥ 3 then
    let dec := body.getAppArgs[2]!
    if !(xFVar?.any (dec.containsFVar ·)) then
      if ← tryComp1 (mkAppM `Turing.MultiTapeTM.Decoder.computableInPolyTime #[dec]) then
        return true
  if body.isAppOf ``not then
    if ← tryComp1 (pure (mkConst (ptRule "bool_not"))) then return true
  if body.isAppOf ``xor then
    if ← tryComp1 (pure (mkConst (ptRule "bool_xor"))) then return true
  if body.isAppOf ``Option.some then
    if ← tryCompConst (ptRule "optionSome") then return true
  if body.isAppOf ``List.zip then
    if ← tryCompConst (ptRule "zip") then return true
  if body.isAppOf ``List.length then
    if ← tryRule (ptRule "length_bits_comp") #[] then return true
    if ← tryCompConst (ptRule "length_list") then return true
  if body.isAppOf ``List.tail then
    let bits := encOut.isConstOf `Cslib.Encoding.encBits
    if bits || encOut.hasExprMVar then
      if ← tryComp1 (pure (mkConst (ptRule "bitsTail"))) then return true
    if !bits then
      if ← tryCompConst (ptRule "listTail") then return true
  if body.isAppOfArity ``List.replicate 3 &&
      (encOut.isConstOf `Cslib.Encoding.encBits || encOut.hasExprMVar) then
    let bit := body.getAppArgs[2]!
    if !(xFVar?.any (bit.containsFVar ·)) then
      if ← tryComp1 (mkAppM (ptRule "bitsReplicate") #[bit]) then return true
  if body.isAppOf ``getElem? then
    for r in #[ptRule "bitsGetElem?", ptRule "getElem?"] do
      if ← tryRule r #[`hlist] then return true
  if body.isAppOf ``decide then
    let p := body.getAppArgs[0]!.consumeMData
    for (h, rs, eager) in #[
        (``And, #[ptRule "decide_and"], #[]),
        (``Or, #[ptRule "decide_or"], #[]),
        (``Not, #[ptRule "decide_not"], #[]),
        (``Eq, #[ptRule "decide_eq'"], #[`hleft]),
        (``Ne, #[ptRule "decide_ne"], #[]),
        (``Membership.mem, #[ptRule "decide_mem"], #[]),
        (``LT.lt, #[ptRule "unary_lt'", ptRule "binary_lt'"], #[]),
        (``LE.le, #[ptRule "unary_le'", ptRule "binary_le'"], #[])] do
      if p.isAppOf h then
        for r in rs do
          if ← tryRule r eager then return true
    if p.isAppOf ``Eq then
      if ← tryRule (ptRule "decide_eq'") #[`hright] then return true
  for (head, rs, eager) in polyTimeCompRuleTable outTy encOut includeFlatMapToBits ++ extraRules do
    if body.isAppOf head then
      for r in rs do
        if ← tryRule r eager then return true
  return false

/-- Collect finite-typed non-`Prop` subterms covering all occurrences of `x`, preferring `Prod`
projection chains (bottom-up on compound expressions). -/
private partial def collectFiniteSubterms (x : FVarId) (inner : Array FVarId) (e : Expr)
    (acc : Array Expr) (isRoot : Bool := false) : MetaM (Option (Array Expr)) := do
  let e := e.consumeMData
  unless e.containsFVar x do return some acc
  let capturesInner := inner.any fun fv => e.containsFVar fv
  let isFin : MetaM Bool := do
    if isRoot || capturesInner || e == .fvar x then return false
    let ty ← instantiateMVars (← inferType e)
    if ty.hasExprMVar || ty.containsFVar x || inner.any fun fv => ty.containsFVar fv then
      return false
    if ← isProp ty then return false
    return (← synthInstance? (← mkAppM `Finite #[ty])).isSome
  if isProdProjOf x e && (← isFin) then
    return some (if acc.any (· == e) then acc else acc.push e)
  if !capturesInner && e == .fvar x then return none
  let descend : MetaM (Option (Array Expr)) := match e with
    | .app f a => do
      let some acc ← collectFiniteSubterms x inner f acc | return none
      collectFiniteSubterms x inner a acc
    | .lam n d b bi => do
      let some acc ← collectFiniteSubterms x inner d acc | return none
      withLocalDecl n bi d fun fv =>
        collectFiniteSubterms x (inner.push fv.fvarId!) (b.instantiate1 fv) acc
    | .letE n t v b _ => do
      let some acc ← collectFiniteSubterms x inner v acc | return none
      withLocalDeclD n t fun fv =>
        collectFiniteSubterms x (inner.push fv.fvarId!) (b.instantiate1 fv) acc
    | .proj _ _ s => collectFiniteSubterms x inner s acc
    | _ => return none
  if let some acc' ← descend then return some acc'
  if ← isFin then return some (if acc.any (· == e) then acc else acc.push e)
  return none

/-- Factor a `ComputableInPolyTime` goal through a tuple of finite-typed subterms
(`ComputableInPolyTime.of_finite ∘ fTuple`) when every occurrence of the input variable lies
inside a finite-typed subterm. -/
def tryPolyTimeFiniteFactor (goal : MVarId) (target dom prog : Expr)
    (recSolve : MVarId → MetaM Unit) (solveSgs : List MVarId → MetaM Unit) : MetaM Bool :=
  tryMeta do
    if (← instantiateMVars (target.getAppArgs[4]!)).hasExprMVar then throwError "mvar"
    let (tupleTy, fTuple, gFin) ← lambdaTelescope prog fun xs body => do
      unless xs.size == 1 do throwError "not unary"
      let b0 := body.consumeMData
      let some subs ← collectFiniteSubterms xs[0]!.fvarId! #[] b0 #[] true
        | throwError "non-finite"
      if subs.isEmpty then throwError "empty"
      let mut tupleExpr := subs.back!
      for i in [1:subs.size] do
        tupleExpr ← mkAppM ``Prod.mk #[subs[subs.size - 1 - i]!, tupleExpr]
      if tupleExpr == b0 then throwError "trivial"
      let tupleTy ← inferType tupleExpr
      let _ ← synthInstance (← mkAppM `Finite #[tupleTy])
      let fTuple ← mkLambdaFVars xs tupleExpr
      let gFin ← withLocalDeclD `t tupleTy fun t => do
        let mut cur := t
        let mut b := b0
        for i in [:subs.size] do
          let proj ← if i + 1 == subs.size then pure cur else mkAppM ``Prod.fst #[cur]
          b := b.replace fun s => if s == subs[i]! then some proj else none
          if i + 1 < subs.size then cur ← mkAppM ``Prod.snd #[cur]
        if b.containsFVar xs[0]!.fvarId! then throwError "residual input"
        mkLambdaFVars #[t] b
      return (tupleTy, fTuple, gFin)
    let encMid ← mkFreshExprMVar (← mkAppM ``Function.Embedding #[tupleTy, listBoolTy])
    let hTuple ← solveMVar recSolve (← mkAppOptM `Turing.MultiTapeTM.ComputableInPolyTime
      #[dom, tupleTy, fTuple, target.getAppArgs[3]!, encMid])
    let mut encMid ← instantiateMVars encMid
    if encMid.isMVar && (← getEnv).contains `Turing.MultiTapeTM.encFinite then
      if let some finInst ← synthInstance? (← mkAppM `Finite #[tupleTy]) then
        let finEnc ← mkAppOptM `Turing.MultiTapeTM.encFinite #[tupleTy, finInst]
        if ← isDefEq encMid finEnc then
          encMid ← instantiateMVars encMid
    if encMid.hasExprMVar then throwError "undetermined finite encoding"
    let hFin ← mkFreshExprMVar (← mkAppOptM `Turing.MultiTapeTM.ComputableInPolyTime
      #[tupleTy, target.getAppArgs[1]!, gFin, encMid, target.getAppArgs[4]!])
    solveSgs (← hFin.mvarId!.applyConst `Turing.MultiTapeTM.ComputableInPolyTime.of_finite)
    let prf ← mkAppM `Turing.MultiTapeTM.ComputableInPolyTime.comp'
      #[← instantiateMVars hFin, hTuple]
    unless ← isDefEq (← inferType prf) target do throwError "finite factor mismatch"
    goal.assign prf

/-- Dispatch `IsOraclePPTOn` on `Sum.elim` directly through public `IsOraclePPTOn.sumElim`,
constructing uncurried `Prod` branch callbacks and guarding against undetermined branch
encodings. -/
def tryOracleSumElim (goal : MVarId) (recSolve : MVarId → MetaM Unit) : MetaM Bool :=
  goal.withContext do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  unless target.isAppOfArity `Cslib.Probability.IsOraclePPTOn 7 do return false
  let #[op, dom, outTy, decOp, encIn, encOut, prog0] := target.getAppArgs | return false
  tryMeta do
    let some (tyL, tyR, sFn, onLeftFn, onRightFn) ←
        lambdaTelescope (← Core.betaReduce (← etaExpand prog0)) fun xs b => do
        unless xs.size == 1 do return none
        let x := xs[0]!
        let b := b.consumeMData
        unless b.isAppOfArity ``Sum.elim 6 do return none
        let #[tyL, tyR, _, fL, fR, discr] := b.getAppArgs | return none
        let mkBr (ty f : Expr) : MetaM Expr := do
          withLocalDeclD `p (← mkAppM ``Prod #[dom, ty]) fun p => do
            mkLambdaFVars #[p] (mkApp (f.replaceFVar x (← mkAppM ``Prod.fst #[p]))
              (← mkAppM ``Prod.snd #[p])).headBeta
        return some (tyL, tyR, ← mkLambdaFVars #[x] discr, ← mkBr tyL fL, ← mkBr tyR fR)
      | throwError "not sumElim"
    let encL ← mkFreshExprMVar (← mkAppM ``Function.Embedding #[tyL, listBoolTy])
    let encR ← mkFreshExprMVar (← mkAppM ``Function.Embedding #[tyR, listBoolTy])
    let hs ← solveMVar recSolve (← mkAppOptM `Turing.MultiTapeTM.ComputableInPolyTime
      #[dom, ← mkAppM ``Sum #[tyL, tyR], sFn, encIn,
        ← mkAppM `Cslib.Encoding.encSum #[encL, encR]])
    let hL ← solveMVar recSolve (← mkAppOptM `Cslib.Probability.IsOraclePPTOn
      #[op, ← mkAppM ``Prod #[dom, tyL],
        outTy, decOp, ← mkAppM `Cslib.Encoding.encProd #[encIn, ← instantiateMVars encL],
        encOut, onLeftFn])
    let hR ← solveMVar recSolve (← mkAppOptM `Cslib.Probability.IsOraclePPTOn
      #[op, ← mkAppM ``Prod #[dom, tyR],
        outTy, decOp, ← mkAppM `Cslib.Encoding.encProd #[encIn, ← instantiateMVars encR],
        encOut, onRightFn])
    let prf ← instantiateMVars (← mkAppM `Cslib.Probability.IsOraclePPTOn.sumElim #[hs, hL, hR])
    if (← instantiateMVars encL).hasExprMVar || (← instantiateMVars encR).hasExprMVar ||
        (prf.hasExprMVar && !(← instantiateMVars target).hasExprMVar) then
      throwError "sumElim: unassigned metavariable"
    unless ← isDefEq (← inferType prf) target do throwError "sumElim mismatch"
    goal.assign prf

/-- Shared entry-point preparation for `realize_ppt` and `realize_oracle_ppt`: unfold wrapper
predicates/encodings, apply `[hints]`, normalize non-zeta redexes, flatten irrefutable matches, and
eliminate `Option`/`Sum` matches. -/
def prepareAndNormalizeGoal (hints : Array Ident)
    (unfoldWrappers : Expr → MetaM Expr) : TacticM Unit := do
  mapGoalAndCertHyps unfoldWrappers
  Cslib.Tactic.prepareCertificateGoal hints (zetaReduceGoal := false)
  mapGoalAndCertHyps unfoldWrappers
  mapGoalAndCertHyps normNoZeta
  for _ in [0:3] do
    let before ← (← getMainGoal).getType
    mapGoalAndCertHyps flattenStructMatches
    try Cslib.Tactic.runOptionMatchToElim (zeta := false)
    catch ex => if ex.isInterrupt then throw ex
    try evalTactic (← `(tactic| sum_match_to_elim))
    catch ex => if ex.isInterrupt then throw ex
    mapGoalAndCertHyps normNoZeta
    mapGoalAndCertHyps flattenStructMatches
    if (← (← getMainGoal).getType) == before then break

end Cslib.Tactic.Realize.PPTCommon
