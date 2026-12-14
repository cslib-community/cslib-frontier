/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Sum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
public meta import CslibFrontier.Tactic.CertificatePreparation
public meta import CslibFrontier.Tactic.FailureNote
public meta import Lean.Elab.Tactic

/-!
# Composing explicit workspace certificates

`space` proves a `ComputableInSpace` goal by the existing budget-preserving `fun_prop` rules.
`space [f, g]` first unfolds `f` and then `g` in the goal, as `unfold f g` and `polytime [f, g]`
do: every occurrence in the goal is unfolded before the search, and a name that does not occur
at its turn is an error. Every form then runs the preparation shared with `polytime`, `ppt`,
`logspace` and `degree` (`Cslib.Tactic.prepareCertificateGoal`): it inlines literal `let`s in the
goal and local encoding `let`s, and adds the certificates stored in local structures as local facts.
The discharger handles reflexive bounds and sums of terms covered by the given budget. Supply
other size inequalities and iteration invariants explicitly.

A local certificate is also reused when its function is not a routine applied to the argument,
for example `h : ComputableInSpace (fun p => edge p.2 p.1.1) …` or the bit of the input at a
computed position. When the first search fails, `space` abstracts certified expressions occurring
in the goal function (never the identity or expressions appearing in the budget), and searches
again with the same budget. For goals whose budget is linear in the encoded input, `space` also
splits `encSum` and paired `encSilentOption` inputs and body-level `ite`, `Option.elim`, and
`Option.casesOn` (unfolding auxiliary matchers) up to depth 5.

This tactic does not assert logarithmic space in the original input: the goal specifies the
encoding and budget. In particular, a Savitch callback is linear-space in the stored state,
while a separate invariant bounds that state's length by a quadratic logarithm.

During the search, `space` does not unfold a primitive encoding, a definition whose body is an
embedding `⟨fun a => …, _⟩` into `List Bool` such as `encProd`, `encList` or `encFinEnum`.
Definitions that merely name an encoding, such as `encTuple := encProd …` or
`encLab := encFinEnum Label`, still unfold. Two different primitive encodings are therefore never
unified by unfolding both: without this, matching `encProd ?e₁ ?e₂` against `encFinEnum (A × B)`
evaluates the enumeration of `A × B` until `maximum recursion depth`, and nested pair encodings
fail exponentially slowly. Nor does it unfold `decide`, which would evaluate the decision
procedure of a condition that a rule does not match. Side conditions are first tried with
reducible unfolding and then with default unfolding while keeping primitive encodings folded (and
skipping comparisons between a word length and an arithmetic expression), so comparing an encoded
input's length against a named budget never evaluates the encodings.

Conditions built from `∧`, `∨` and `≤` (`budget_decideAnd`, `budget_decideOr`, `budget_natLe`) are
added locally on the first search only when the goal function mentions the corresponding connective;
equalities through the canonical finite encoding (`budget_decideEq_encFinite`), together with any
connective hidden behind a reducible alias, are tried only when a first search without them fails:
registered globally, each would be tried, and fail, on every decidable condition.

## Main definitions

* `space`: compose certificates within the goal's explicit workspace budget.
-/

public meta section

open Lean Meta Elab Tactic Turing.MultiTapeTM

/-- Whether an exception is an interrupt or runtime resource limit that must not be swallowed. -/
private def isFatalEx (ex : Exception) : Bool :=
  ex.isInterrupt || ex.isRuntime

/-- Strip metadata wrappers and head-beta redexes until fixpoint. -/
private partial def stripBetaAnnotations (e : Expr) : Expr :=
  let e' := e.cleanupAnnotations.headBeta.cleanupAnnotations
  if e' == e then e else stripBetaAnnotations e'

/-- Whether `e`, the value of a budget at a point, is visibly arithmetic: a sum, a product, a
power, a logarithm or a numeral, after unfolding reducible definitions and local `let`s. -/
private def isArithmetic (e : Expr) : MetaM Bool := do
  let e := (← withConfig (fun c => { c with zetaDelta := true })
    (whnfR (← instantiateMVars e))).cleanupAnnotations
  return e.isAppOf ``HAdd.hAdd || e.isAppOf ``HMul.hMul || e.isAppOf ``HPow.hPow ||
    e.isAppOf ``Nat.log2 || e.isAppOf ``OfNat.ofNat || e.isRawNatLit

/-- Whether `e` is visibly the length of a word. -/
private def isLength (e : Expr) : MetaM Bool := do
  return (← whnfR (← instantiateMVars e)).cleanupAnnotations.isAppOf ``List.length

/-- Whether one of `x` and `y` is visibly a length and the other visibly arithmetic. Comparing
them with the usual unfolding can spend the heartbeat budget evaluating the encoded word. -/
private def clash (x y : Expr) : MetaM Bool := do
  if ← isLength x then
    if ← isArithmetic y then return true
  if ← isArithmetic x then
    return ← isLength y
  return false

/-- Extract `(us, α, u, v)` from `BigOLe.{us} α u v` after reducible WHNF, if applicable. -/
private def matchBigO? (type : Expr) : MetaM (Option (List Level × Expr × Expr × Expr)) := do
  let t := (← whnfR (← instantiateMVars type)).cleanupAnnotations
  unless t.isAppOfArity ``Turing.MultiTapeTM.BigOLe 3 do return none
  let .const _ us := t.getAppFn.cleanupAnnotations | return none
  let args := t.getAppArgs
  return some (us, args[0]!, args[1]!, args[2]!)

/-- The two sides of a bound `u ≼ v`, applied to `a`. -/
private def bigOSides? (type a : Expr) : MetaM (Option (Expr × Expr)) := do
  let some (_, _, u, v) ← matchBigO? type | return none
  return some (stripBetaAnnotations (mkApp u a), stripBetaAnnotations (mkApp v a))

/-- Whether `type` could possibly unfold to a `BigOLe` bound, rejecting visibly incompatible
propositions and data types in O(1) without calling `isDefEq`. Leaves `Exists`, local `let`s,
and non-rejected `Prop` aliases eligible since `BigOLe` unfolds to an existential. -/
private def mayMatchBigO (type : Expr) : MetaM Bool := withNewMCtxDepth do
  let t := (← whnfR (← instantiateMVars type)).cleanupAnnotations
  if t.isAppOfArity ``Turing.MultiTapeTM.BigOLe 3 then return true
  if t.isForall || t.isSort || t.isAppOf ``Turing.MultiTapeTM.ComputableInSpace ||
      t.isAppOf ``Eq || t.isAppOf ``And || t.isAppOf ``Or || t.isAppOf ``Not ||
      t.isAppOf ``Iff || t.isAppOf ``LE.le || t.isAppOf ``LT.lt || t.isAppOf ``Ne ||
      t.isConstOf ``True || t.isConstOf ``False then
    return false
  isProp t

/-- Typed view of a `ComputableInSpace f encIn encOut S` statement, confining positional argument
extraction to one place. -/
private structure SpaceGoal where
  /-- Head application (`ComputableInSpace` with universe levels). -/
  fn : Expr
  /-- Full argument array (length 6). -/
  args : Array Expr
  /-- The function being certified. -/
  func : Expr
  /-- The input encoding `α ↪ List Bool`. -/
  encIn : Expr
  /-- The output encoding `β ↪ List Bool`. -/
  encOut : Expr
  /-- The workspace budget `S : α → ℕ`. -/
  budget : Expr

/-- Rebuild a `ComputableInSpace` goal with a replacement function `g`. -/
private def SpaceGoal.withFunc (sg : SpaceGoal) (g : Expr) : Expr :=
  mkAppN sg.fn (sg.args.set! 2 g)

/-- Parse a fully applied `ComputableInSpace` expression into its named fields. -/
private def parseSpaceGoal? (target : Expr) : Option SpaceGoal := do
  let target := target.cleanupAnnotations
  guard (target.isAppOfArity ``Turing.MultiTapeTM.ComputableInSpace 6)
  let args := target.getAppArgs
  return {
    fn := target.getAppFn
    args
    func := args[2]!
    encIn := args[3]!
    encOut := args[4]!
    budget := args[5]!
  }

/-- `dsimp` theorem table (`Sum.elim`, `Sum.map`, `Option.elim`, `Option.map`) used on case-split
branches. -/
private def branchDsimpThms : SimpTheorems :=
  #[``Sum.elim, ``Sum.map, ``Option.elim, ``Option.map].foldl
    (init := {}) SimpTheorems.addDeclToUnfoldCore

/-- Immutable per-invocation configuration shared across `fun_prop`, `dsimp`, and branch splits. -/
private structure SpaceCtx where
  emptyDsimpCtx : Simp.Context
  congrTheorems : SimpCongrTheorems
  funPropCtx : Mathlib.Meta.FunProp.Context
  funPropBaseState : Mathlib.Meta.FunProp.State

/-- Default constants unfolded by `fun_prop`, precomputed once per module load. -/
private def defaultConstToUnfold : NameSet :=
  .ofArray Mathlib.Meta.FunProp.defaultNamesToUnfold

/-- Whether `pf` has no unassigned expression or universe-level metavariables. -/
private def isClosedProof (pf : Expr) : MetaM (Option Expr) := do
  let pf ← instantiateMVars pf
  if pf.hasExprMVar || pf.hasLevelMVar then return none
  return some pf

/-- Try closing `BigOLe.{us} α u v` by `BigOLe.refl`, rolling back on failure. -/
private def tryBigORefl (reducible : Bool) (us : List Level) (α u v : Expr) :
    MetaM (Option Expr) := do
  let s ← saveState
  let ok ← if reducible then withReducible (isDefEq u v) else isDefEq u v
  if ok then
    if let some pf ← isClosedProof (mkApp2 (mkConst ``Turing.MultiTapeTM.BigOLe.refl us) α u) then
      return some pf
  s.restore
  return none

/-- Try closing `target` with a local declaration without mutating outer metavariables in
`decl.type` (including via `let`-bound metavariables in `mvarLets`), rolling back on failure. -/
private def tryDeclAsTarget (reducible : Bool) (mvarLets : FVarIdSet) (decl : LocalDecl)
    (target : Expr) : MetaM (Option Expr) := do
  let s ← saveState
  let declType ← instantiateMVars decl.type
  let check :=
    if reducible then withReducible (isDefEq declType target) else isDefEq declType target
  let declHasMVar := declType.hasExprMVar || declType.hasLevelMVar ||
    (!mvarLets.isEmpty && declType.hasAnyFVar (mvarLets.contains ·))
  let ok ← if declHasMVar then withNewMCtxDepth check else check
  if ok then
    if let some pf ← isClosedProof decl.toExpr then
      return some pf
  s.restore
  return none

/-- Try proving `BigOLe.{us} α u v` pointwise via `BigOLe.of_le`, `dsimp`, and
`assumption <|> omega` inside a fresh metavariable context. -/
private def tryBigOOmega (emptyDsimpCtx : Simp.Context) (us : List Level) (α u v : Expr) :
    MetaM (Option Expr) := do
  let s ← saveState
  let pf? ← try
    withNewMCtxDepth do
      withLocalDeclD `a α fun a => do
        let ua := stripBetaAnnotations (mkApp u a)
        let va := stripBetaAnnotations (mkApp v a)
        let (leTy', dsimpStats) ← Meta.dsimp (mkNatLE ua va) emptyDsimpCtx
        Simp.reportDiag dsimpStats.diag
        let mvar ← mkFreshExprSyntheticOpaqueMVar leTy'
        let g := mvar.mvarId!
        let assumed ← try
          withReducibleAndInstances (withAssignableSyntheticOpaque g.assumption)
          pure true
        catch ex =>
          if isFatalEx ex then throw ex
          pure false
        unless assumed do
          Lean.recordExtraModUse (isMeta := false) `Init.Omega
          if let some g' ← g.falseOrByContra then
            g'.withContext do
              let gType ← g'.getType
              let gAux ← mkFreshExprSyntheticOpaqueMVar gType
              Lean.Elab.Tactic.Omega.omega (← getLocalHyps).toList gAux.mvarId! {}
              let e ← mkAuxTheorem gType (← instantiateMVarsProfiling gAux) (zetaDelta := true)
              g'.assign e
        let lam ← mkLambdaFVars #[a] (← instantiateMVars mvar)
        isClosedProof (mkApp4 (mkConst ``Turing.MultiTapeTM.BigOLe.of_le us) α u v lam)
  catch ex =>
    if isFatalEx ex then throw ex
    pure none
  if pf?.isNone then s.restore
  return pf?

/-- Try discharging an `autoParam α stx` side condition by evaluating its tactic syntax on
`target.consumeTypeAnnotations`, rolling back on failure. -/
private def tryAutoParam (target : Expr) : MetaM (Option Expr) := do
  let some (.const tacticDecl ..) := target.consumeMData.getAutoParamTactic? | return none
  let .ok tacticSyntax := evalSyntaxConstant (← getEnv) (← getOptions) tacticDecl | return none
  let s ← saveState
  let pf? ← try
    let mvar ← mkFreshExprSyntheticOpaqueMVar target.consumeTypeAnnotations `space.autoParam
    let runTac : TermElabM (Option Expr) :=
      Term.withoutErrToSorry do
        instantiateMVarDeclMVars mvar.mvarId!
        let rem ← Term.withSynthesize (postpone := .no) do
          Tactic.run mvar.mvarId!
            (Tactic.withoutRecover (Tactic.evalTactic tacticSyntax *> Tactic.pruneSolvedGoals))
        unless rem.isEmpty do return none
        isClosedProof mvar
    let (res?, _) ← runTac.run {} {}
    pure res?
  catch ex =>
    if isFatalEx ex then throw ex
    pure none
  if pf?.isNone then s.restore
  return pf?

/-- Core side-condition discharger of `space`, run directly in `MetaM` inside `withEncodingGuard`:
handles `optParam`, `autoParam`, reducible local assumptions, reducible `BigOLe.refl`, pointwise
`omega` via `BigOLe.of_le`, and default-transparency `BigOLe.refl`/assumptions while keeping
primitive encodings folded (avoiding encoding-evaluation blowups and `Environment.synthCache`
resets). -/
private def spaceDischargeCore (emptyDsimpCtx : Simp.Context) (target : Expr)
    (targetHasMVar : Bool) : MetaM (Option Expr) := do
  if let some val := target.consumeMData.getOptParamDefault? then
    if let some val ← isClosedProof val then
      return some val
  if let some pf ← tryAutoParam target then
    return some pf
  let bigO? ← matchBigO? target
  -- 1. O(1) syntactic or closed reducible reflexivity (handles `S ≼ S` without scanning `lctx`).
  if let some (us, α, u, v) := bigO? then
    if u == v then
      if let some pf ← isClosedProof (mkApp2 (mkConst ``Turing.MultiTapeTM.BigOLe.refl us) α u) then
        return some pf
    if !u.hasExprMVar && !v.hasExprMVar then
      if let some pf ← tryBigORefl (reducible := true) us α u v then return some pf
  -- 2. Single-pass `lctx` filter + reducible local assumption.
  let mut mvarLets : FVarIdSet := {}
  let mut cands : Array LocalDecl := #[]
  for decl in ← getLCtx do
    if targetHasMVar then
      if let some val := decl.value? then
        let val ← instantiateMVars val
        if val.hasExprMVar || val.hasLevelMVar ||
            (!mvarLets.isEmpty && val.hasAnyFVar (mvarLets.contains ·)) then
          mvarLets := mvarLets.insert decl.fvarId
    if decl.isImplementationDetail then continue
    if bigO?.isSome then
      unless ← mayMatchBigO decl.type do continue
    else
      unless ← withNewMCtxDepth (isProp decl.type) do continue
    cands := cands.push decl
    if let some pf ← tryDeclAsTarget (reducible := true) mvarLets decl target then return some pf
  if let some (us, α, u, v) := bigO? then
    -- 2b. Reducible reflexivity when the goal itself has a metavariable (e.g., inferred budget).
    if u.hasExprMVar || v.hasExprMVar then
      if let some pf ← tryBigORefl (reducible := true) us α u v then return some pf
    -- 3. Pointwise `BigOLe.of_le` closed by beta/zeta/proj `dsimp` + `assumption <|> omega`.
    if !targetHasMVar then
      if let some pf ← tryBigOOmega emptyDsimpCtx us α u v then return some pf
    -- 4. Default-transparency reflexivity and hypotheses with primitive encodings still folded.
    withLocalDeclD `a α fun a => do
      let ua := stripBetaAnnotations (mkApp u a)
      let va := stripBetaAnnotations (mkApp v a)
      if !(← clash ua va) then
        if let some pf ← tryBigORefl (reducible := false) us α u v then return some pf
      for decl in cands do
        let ok ← match ← bigOSides? decl.type a with
          | some (u', v') =>
            if ← clash ua u' then pure false else pure !(← clash va v')
          | none => pure true
        if ok then
          if let some pf ← tryDeclAsTarget (reducible := false) mvarLets decl target then
            return some pf
      return none
  else
    -- Non-`BigOLe` default-transparency local assumption.
    for decl in cands do
      if let some pf ← tryDeclAsTarget (reducible := false) mvarLets decl target then return some pf
    return none

private def spaceDischarge (emptyDsimpCtx : Simp.Context) (target : Expr) :
    MetaM (Option Expr) := do
  let target ← instantiateMVars target
  let targetHasMVar := target.hasExprMVar || target.hasLevelMVar
  if targetHasMVar then
    spaceDischargeCore emptyDsimpCtx target true
  else
    withNewMCtxDepth (spaceDischargeCore emptyDsimpCtx target false)

/-- Rules that `space` adds as local hypotheses, which `fun_prop` tries after the registered rules,
when a first search without them fails. Registered, each would be tried, and fail, on every
decidable condition. -/
private def spaceFallbacks : Array Name := #[
  ``ComputableInSpace.budget_decideEq_encFinite, ``ComputableInSpace.budget_decideAnd,
  ``ComputableInSpace.budget_decideOr, ``ComputableInSpace.budget_natLe]

/-- Replace in `e` every instance `body[x := v]` of the body of the function `f`, for a bound
variable `v` in scope, by the application `f v`. -/
private partial def foldInstances (f body : Expr) (e : Expr) (depth : Nat) : Expr :=
  match (List.range depth).find? fun j => e == body.instantiate1 (.bvar j) with
  | some j => mkApp f (.bvar j)
  | none =>
    match e with
    | .app a b => .app (foldInstances f body a depth) (foldInstances f body b depth)
    | .lam n t b bi =>
      .lam n (foldInstances f body t depth) (foldInstances f body b (depth + 1)) bi
    | .forallE n t b bi =>
      .forallE n (foldInstances f body t depth) (foldInstances f body b (depth + 1)) bi
    | .letE n t v b nd =>
      .letE n (foldInstances f body t depth) (foldInstances f body v depth)
        (foldInstances f body b (depth + 1)) nd
    | .mdata d b => .mdata d (foldInstances f body b depth)
    | .proj n i b => .proj n i (foldInstances f body b depth)
    | e => e

/-- A local certificate `h : ComputableInSpace (fun x => t) …` whose function is not the identity
or a single constant applied to `x`, such as `fun p => edge p.2 p.1.1`. `fun_prop` uses a local
certificate of a variable only when the variable is applied to the argument. -/
private def compositeCertificate? (decl : LocalDecl) : MetaM (Option Expr) := do
  if decl.isImplementationDetail || decl.isLet then return none
  let some sg := parseSpaceGoal? (← instantiateMVars decl.type) | return none
  let f := sg.func.cleanupAnnotations
  let .lam _ _ body _ := f | return none
  let body := body.cleanupAnnotations
  unless body.hasLooseBVars do return none
  if body == .bvar 0 then return none
  if let .app fn arg := body then
    if arg.cleanupAnnotations == .bvar 0 && !fn.hasLooseBVars then return none
  return some f

/-- Beta-reduce the functions of the local certificates and reduce projections of tuples in
them, so that a certificate obtained by substitution states the expression it certifies. Returns
whether any hypothesis changed. -/
private def normalizeCertificates (emptyDsimpCtx : Simp.Context) : TacticM Bool :=
  withMainContext do
  let mut changed := false
  for decl in ← getLCtx do
    if decl.isImplementationDetail || decl.isLet then continue
    let some sg := parseSpaceGoal? (← instantiateMVars decl.type) | continue
    unless sg.func.cleanupAnnotations.isLambda do continue
    let (f', stats) ← Meta.dsimp sg.func emptyDsimpCtx
    Simp.reportDiag stats.diag
    if f' != sg.func then
      try
        liftMetaTactic1 fun goal =>
          goal.replaceLocalDeclDefEq decl.fvarId (sg.withFunc f')
        changed := true
      catch ex =>
        if isFatalEx ex then throw ex
  return changed

/-- Rewrite the function `g` of a goal `ComputableInSpace g encIn encOut S`, and nothing else:
the budget `S` has to stay the budget of the local certificates. -/
private def rewriteFunction (k : Expr → MetaM Expr) : TacticM Unit :=
  liftMetaTactic1 fun goal => do
    let some sg := parseSpaceGoal? (← instantiateMVars (← goal.getType)) | return some goal
    let g' ← k sg.func
    if g' == sg.func then return some goal
    return some (← goal.replaceTargetDefEq (sg.withFunc g'))

/-- Abstract certified expressions in the goal's function so that `fun_prop` can use their
certificates. Only abstracts certificates that occur in the goal's function and not in its budget,
skipping any whose generalization is not type-correct. Returns whether any abstraction occurred. -/
private def abstractCertificates : TacticM Bool := do
  let mut skipped : Array Expr := #[]
  let mut changed := false
  repeat
    if (← getGoals).isEmpty then break
    let goal ← getMainGoal
    let found ← goal.withContext do
      let some sg := parseSpaceGoal? (← instantiateMVars (← goal.getType)) | return none
      let mut best : Option Expr := none
      for decl in ← getLCtx do
        let some f ← compositeCertificate? decl | continue
        if skipped.contains f then continue
        let .lam _ _ body _ := f | continue
        -- Never abstract an expression appearing in the budget or absent from the goal function.
        if (sg.budget.find? (· == f)).isSome then continue
        if foldInstances f body sg.func 0 == sg.func then continue
        if best.all (·.sizeWithoutSharing < f.sizeWithoutSharing) then best := some f
      return best
    let some f := found | break
    let .lam _ _ body _ := f | break
    let s ← saveState
    try
      rewriteFunction fun g => pure (foldInstances f body g 0)
      let goal ← getMainGoal
      let hyps ← goal.withContext do
        (← getLCtx).foldlM (init := #[]) fun acc decl => do
          if !decl.isImplementationDetail && !decl.isLet then
            if ((← instantiateMVars decl.type).find? (· == f)).isSome then
              return acc.push decl.fvarId
          return acc
      if hyps.isEmpty then
        s.restore (restoreInfo := true)
        skipped := skipped.push f
        continue
      let (_, _, goal) ← goal.generalizeHyp #[{ expr := f, xName? := some `certified }] hyps
      replaceMainGoal [goal]
      changed := true
    catch ex =>
      if isFatalEx ex then throw ex
      s.restore (restoreInfo := true)
      skipped := skipped.push f
  return changed

/-- Whether `S` is definitionally the linear budget `fun x => (encIn x).length`, probed inside a
fresh metavariable context so outer metavariables are never mutated. -/
private def isLinearBudget (encIn S : Expr) : MetaM Bool := withNewMCtxDepth do
  let encIn ← instantiateMVars encIn
  let S ← instantiateMVars S
  let encTy := (← whnfR (← inferType encIn)).cleanupAnnotations
  unless encTy.isAppOfArity ``Function.Embedding 2 do return false
  let α := encTy.getAppArgs[0]!
  let linS ← withLocalDeclD `x α fun x => do
    let word ← mkAppM ``DFunLike.coe #[encIn, x]
    mkLambdaFVars #[x] (mkApp2 (mkConst ``List.length [0]) (mkConst ``Bool) word)
  isDefEq S linS

/-- Add fallback rules as local hypotheses directly in `MetaM` without invoking `evalTactic`. -/
private def addFallbackRules (names : Array Name) : TacticM Unit := do
  if names.isEmpty then return
  liftMetaTactic1 fun goal => do
    let mut g := goal
    for n in names do
      let val ← mkConstWithLevelParams n
      let (_, g') ← g.note (← mkFreshUserName `spaceFallback) val
      g := g'
    return some g

/-- Return whichever of the `∧`/`∨`/`≤` fallback rules are directly referenced in the goal's
function, avoiding a wasted failed first search on goals containing those connectives. -/
private def eagerFallbacksForGoal : TacticM (Array Name) := withMainContext do
  let some sg := parseSpaceGoal? (← instantiateMVars (← getMainTarget)) | return #[]
  let (hasAnd, hasOr, hasLe) := sg.func.foldConsts (false, false, false) fun c (a, o, l) =>
    (a || c == ``And, o || c == ``Or, l || c == ``LE.le || c == ``GE.ge)
  let mut rs : Array Name := #[]
  if hasAnd then rs := rs.push ``ComputableInSpace.budget_decideAnd
  if hasOr then rs := rs.push ``ComputableInSpace.budget_decideOr
  if hasLe then rs := rs.push ``ComputableInSpace.budget_natLe
  return rs

/-- Run `Mathlib.Meta.FunProp.funProp` directly in `MetaM` using `sctx`, preserving `fun_prop`'s
exact diagnostic error format. -/
private def runSpaceFunProp (sctx : SpaceCtx) : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
    let goalType ← goal.getType
    let (r?, s) ← Mathlib.Meta.FunProp.funProp goalType sctx.funPropCtx |>.run
      sctx.funPropBaseState
    if let some r := r? then
      goal.assign r.proof
      replaceMainGoal []
    else
      let mut msg := s!"`fun_prop` was unable to prove `{← Meta.ppExpr goalType}`\n\n"
      msg := msg ++ "Issues:"
      msg := s.msgLog.foldl (init := msg) (fun msg m => msg ++ "\n  " ++ m)
      throwError msg

/-- Run `fun_prop` with certificate normalization, abstraction, and fallback rules on the current
goal. -/
private def spaceCore (sctx : SpaceCtx) : TacticM Unit := do
  if (← getGoals).isEmpty then throwError "no goals to be solved"
  withMainContext do
    let goal ← getMainGoal
    goal.withContext do
      let goalType ← goal.getType
      withReducible <| forallTelescopeReducing (← whnfR goalType) fun _ type => do
        unless (← Mathlib.Meta.FunProp.getFunProp? type).isSome do
          let hint :=
            if let some n := type.cleanupAnnotations.getAppFn.constName?
            then s!" Consider marking `{n}` with `@[fun_prop]`."
            else ""
          throwError "`{← ppExpr type}` is not a `fun_prop` goal!{hint}"
    let s ← saveState
    try
      addFallbackRules (← eagerFallbacksForGoal)
      runSpaceFunProp sctx
    catch ex =>
      if isFatalEx ex then throw ex
      s.restore (restoreInfo := true)
      let normChanged ← normalizeCertificates sctx.emptyDsimpCtx
      let composite ← withMainContext do
        (← getLCtx).anyM fun decl => return (← compositeCertificate? decl).isSome
      let absChanged ← if composite then abstractCertificates else pure false
      if normChanged || absChanged then
        let s' ← saveState
        try
          addFallbackRules (← eagerFallbacksForGoal)
          runSpaceFunProp sctx
          return
        catch ex' =>
          if isFatalEx ex' then throw ex'
          s'.restore (restoreInfo := true)
      addFallbackRules spaceFallbacks
      runSpaceFunProp sctx

/-- Unfold a projection on a structure literal or an auxiliary matcher (`match_1`, etc.) at the
head of the goal's function so case-analysis dispatch sees `Sum.casesOn` / `Option.casesOn`. -/
private def normalizeGoalHead (goal : MVarId) : MetaM MVarId := goal.withContext do
  let some sg := parseSpaceGoal? (← instantiateMVars (← goal.getType)) | return goal
  let g0 := sg.func.cleanupAnnotations
  let mut g ← if g0.isLambda then pure g0 else whnfR g0
  for _ in [:4] do
    let gNext ← match g.cleanupAnnotations with
      | .lam n dom body _ =>
        withLocalDeclD n dom fun x => do
          let b0 := stripBetaAnnotations (body.instantiate1 x)
          if b0.getAppFn.constName? matches some ``ite | some ``Option.elim |
              some ``Option.casesOn | some ``Sum.elim | some ``Sum.casesOn then
            return ← mkLambdaFVars #[x] b0
          let b := (← whnfR b0).cleanupAnnotations
          if (← Meta.matchMatcherApp? b).isSome then
            if let some headName := b.getAppFn.constName? then
              let b' ← Core.betaReduce (← Meta.deltaExpand b (· == headName))
              return ← mkLambdaFVars #[x] b'
          return ← mkLambdaFVars #[x] b
      | _ => pure g
    if gNext == g then break
    g := gNext
  if g == g0 then return goal
  goal.replaceTargetDefEq (sg.withFunc g)

/-- Branching rules applicable to a linear-space input encoding (`encSum` bare/paired or
`encSilentOption` in the second pair component). -/
private def inputEncodingBranchRules (goal : MVarId) (encIn : Expr) : MetaM (Array Name) :=
  goal.withContext do
    let e := (← whnf (← instantiateMVars encIn)).cleanupAnnotations
    if e.isAppOf ``Turing.MultiTapeTM.encSum then
      return #[``ComputableInSpace.sumElim_of_branches]
    if e.isAppOf ``Turing.MultiTapeTM.encProd && e.getAppNumArgs >= 4 then
      let args := e.getAppArgs
      let mut rs : Array Name := #[]
      let e1 := (← whnf (← instantiateMVars args[2]!)).cleanupAnnotations
      let e2 := (← whnf (← instantiateMVars args[3]!)).cleanupAnnotations
      if e1.isAppOf ``Turing.MultiTapeTM.encSum then
        rs := rs.push ``ComputableInSpace.sumElimFst_of_branches
      if e2.isAppOf ``Turing.MultiTapeTM.encSum then
        rs := rs.push ``ComputableInSpace.sumElimSnd_of_branches
      else if e2.isAppOf ``Turing.MultiTapeTM.encSilentOption then
        rs := rs.push ``ComputableInSpace.optionElimSnd_of_branches
      return rs
    return #[]

/-- Simplify and solve each remaining branch subgoal with `solveSubgoal`. -/
private def finishBranches (sctx : SpaceCtx) (solveSubgoal : TacticM Unit) (goals : List MVarId) :
    TacticM Unit := do
  if goals.isEmpty then setGoals []; return
  let branchCtx ← Simp.mkContext (config := { failIfUnchanged := false })
    (simpTheorems := #[branchDsimpThms]) (congrTheorems := sctx.congrTheorems)
  for subgoal in goals do
    if ← subgoal.isAssigned then continue
    let subgoal ← try
      let (g?, stats) ← Meta.dsimpGoal subgoal branchCtx
      Simp.reportDiag stats.diag
      match g? with
      | some g => pure g
      | none => continue
    catch ex =>
      if isFatalEx ex then throw ex
      pure subgoal
    setGoals [subgoal]
    solveSubgoal
  setGoals []

/-- Try applying a branch-splitting rule and solving all resulting branches. -/
private def tryBranchRule (sctx : SpaceCtx) (solveSubgoal : TacticM Unit) (rule : Name) :
    TacticM Bool := do
  let s ← saveState
  try
    Term.withoutErrToSorry <| withoutRecover do
      let goals ← (← getMainGoal).applyConst rule (cfg := { newGoals := .nonDependentOnly })
      finishBranches sctx solveSubgoal goals
    return true
  catch ex =>
    if isFatalEx ex then throw ex
    s.restore (restoreInfo := true)
    return false

/-- Try applying an eliminator rule whose first premise is the scrutinee, requiring the scrutinee
to resolve its output encoding before discharging the remaining branch premises. -/
private def tryElimRule (sctx : SpaceCtx) (solveSubgoal : TacticM Unit) (rule : Name) :
    TacticM Bool := do
  let s ← saveState
  try
    Term.withoutErrToSorry <| withoutRecover do
      let goals ← (← getMainGoal).applyConst rule (cfg := { newGoals := .nonDependentOnly })
      match goals with
      | scrut :: rest =>
        let encOut? : Option Expr ← scrut.withContext do
          return (parseSpaceGoal? (← instantiateMVars (← scrut.getType))).map (·.encOut)
        setGoals [scrut]
        solveSubgoal
        let encResolved ← match encOut? with
          | some encOut => scrut.withContext do
            let encOut ← instantiateMVars encOut
            return !encOut.hasExprMVar && !encOut.hasLevelMVar
          | none => pure true
        if encResolved then
          finishBranches sctx solveSubgoal rest
        else
          throwError "unresolved output encoding metavariable"
      | [] => setGoals []
    return true
  catch ex =>
    if isFatalEx ex then throw ex
    s.restore (restoreInfo := true)
    return false

/-- Head constant of the lambda body of a `ComputableInSpace` goal, if any. -/
private def bodyHeadConst? (goal : MVarId) : MetaM (Option Name) := goal.withContext do
  let some sg := parseSpaceGoal? (← instantiateMVars (← goal.getType)) | return none
  let .lam _ _ body _ := sg.func.cleanupAnnotations | return none
  return (stripBetaAnnotations body).getAppFn.constName?

/-- Bounded recursive solver: tries `spaceCore`, then splits linear-space `Sum`/`Option` input
encodings or body-level `ite`/`Option` eliminators up to `depth`. -/
private partial def spaceSolve (sctx : SpaceCtx) (depth : Nat) : TacticM Unit := do
  if (← getGoals).isEmpty then throwError "no goals to be solved"
  focus <| withMainContext do
    let s0 ← saveState
    try
      Term.withoutErrToSorry <| withoutRecover (spaceCore sctx)
      return
    catch coreErr =>
      if isFatalEx coreErr || depth == 0 then throw coreErr
      s0.restore (restoreInfo := true)
      let recurse := spaceSolve sctx (depth - 1)
      let goal ← getMainGoal
      let encInAndLin : Option (Expr × Bool) ← goal.withContext do
        let some sg := parseSpaceGoal? (← instantiateMVars (← goal.getType)) | return none
        return some (sg.encIn, ← isLinearBudget sg.encIn sg.budget)
      let lin := (encInAndLin.map Prod.snd).getD false
      -- 1. Linear-space input-encoding dispatch (`encSum` bare/paired, `encSilentOption` snd).
      if let some (encIn, true) := encInAndLin then
        for r in ← inputEncodingBranchRules goal encIn do
          if ← tryBranchRule sctx recurse r then return
      -- 2. Normalize goal head (projections, matchers), then split `ite`/`Option`.
      let goalBefore ← getMainGoal
      let goal' ← try
        normalizeGoalHead goalBefore
      catch ex =>
        if isFatalEx ex then throw ex
        pure goalBefore
      if goal' != goalBefore then
        replaceMainGoal [goal']
        let sNorm ← saveState
        try
          Term.withoutErrToSorry <| withoutRecover (spaceCore sctx)
          return
        catch ex =>
          if isFatalEx ex then throw ex
          sNorm.restore (restoreInfo := true)
      match ← bodyHeadConst? (← getMainGoal) with
      | some ``ite =>
        if ← tryElimRule sctx recurse ``ComputableInSpace.budget_ite then return
      | some ``Option.elim =>
        if lin then
          if ← tryElimRule sctx recurse ``ComputableInSpace.linear_optionElim then return
      | some ``Option.casesOn =>
        if lin then
          if ← tryElimRule sctx recurse ``ComputableInSpace.linear_optionCasesOn then return
      | _ => pure ()
      s0.restore (restoreInfo := true)
      throw coreErr

/-- Execute the `space` tactic body after matching its optional unfold list. -/
private def runSpaceTac (defs : Array Ident) : TacticM Unit := do
  if (← getGoals).isEmpty then throwError "no goals to be solved"
  focus <| withMainContext do
    let target := Cslib.Tactic.stripLets (← instantiateMVars (← getMainTarget))
    unless target.isAppOf ``Turing.MultiTapeTM.ComputableInSpace do
      throwError "space expects a ComputableInSpace goal with an explicit budget"
    Cslib.Tactic.prepareCertificateGoal defs
    Cslib.Tactic.withFailureNote m!"space composes `@[fun_prop]` rules for `ComputableInSpace` \
        within the goal's budget. Supply a certificate for each local routine, unfold a program \
        definition with `space [f]`, and supply a nontrivial input-length allowance \
        `(fun a => (encIn a).length) ≼ S` as a hypothesis." do
      Cslib.Tactic.withEncodingGuard (extraBlocked := #[``Decidable.decide]) do
        let congrTheorems ← getSimpCongrTheorems
        let emptyDsimpCtx ← Simp.mkContext (simpTheorems := #[]) (congrTheorems := congrTheorems)
        let env ← getEnv
        let sctx : SpaceCtx := {
          emptyDsimpCtx
          congrTheorems
          funPropCtx := {
            config := { maxSteps := 256 }
            disch := spaceDischarge emptyDsimpCtx
            constToUnfold := defaultConstToUnfold
          }
          funPropBaseState := {
            morTheorems := Mathlib.Meta.FunProp.morTheoremsExt.getState env
            transitionTheorems := Mathlib.Meta.FunProp.transitionTheoremsExt.getState env
          }
        }
        let goal ← getMainGoal
        let goalType ← instantiateMVars (← goal.getType)
        if goalType.hasExprMVar || goalType.hasLevelMVar then
          spaceSolve sctx 5
        else
          let pf ← withNewMCtxDepth do
            let inner ← goal.withContext do
              mkFreshExprSyntheticOpaqueMVar goalType (← goal.getTag)
            setGoals [inner.mvarId!]
            spaceSolve sctx 5
            unless (← getGoals).isEmpty do
              throwError "space left unsolved goals"
            let pf ← instantiateMVars inner
            if pf.hasExprMVar || pf.hasLevelMVar then
              throwError "space produced an incomplete proof with metavariables"
            pure pf
          goal.assign pf
          setGoals []

/-- Compose explicit space certificates within the goal's budget.

`space [f, g]` first unfolds the definitions `f` and then `g` in the goal, as `unfold f g` does;
a name that does not occur at its turn is an error. Before searching, every form also inlines
literal `let`s in the goal, replaces local encoding `let`s by their values and adds the
certificates stored in fields of local structures as local facts, as `polytime` does. -/
syntax (name := spaceTac) "space" (" [" ident,* "]")? : tactic

elab_rules : tactic
  | `(tactic| space $[[$defs,*]]?) => runSpaceTac ((defs.map (·.getElems)).getD #[])

end
