/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.FirstOrder.Projection
public import CslibFrontier.Logics.FirstOrder.Reduction.QuantifierFree
public import CslibFrontier.Tactic.FailureNote
public import CslibFrontier.Tactic.FirstOrder.Simp

/-!
# Automation for first-order interpretations and reductions

A first-order reduction through an explicit interpretation is proved by syntactic side
conditions and a semantic argument. The tactics of this file prove the former and unfold the
latter, so that a new reduction costs only its semantic argument.

* `fo_qf` proves quantifier-freeness of formulas (`BoundedFormula.IsQF`,
  `BoundedFormula.IsAtomic`), interpretations (`Interpretation.IsQF`), projection formulas
  (`ProjectionFormula.IsQF`) and projections (`Projection.IsQF`) built from Boolean connectives,
  equality, relation symbols, the combinators of `CslibFrontier.Logics.FirstOrder.Basic`,
  relabeling,
  finite conjunctions and disjunctions, pullback and composition. It searches the Aesop rule set
  `FirstOrder`. A concrete interpretation or projection, defined as a structure instance, is
  split into its domain and relation definitions, with a case for each relation symbol of a
  concrete vocabulary. `fo_qf [defs]` adds the named definitions as local Aesop unfold rules for
  that call, unfolding them wherever the search meets them (including inside relation formulas
  after their symbol is split). Imported ordered-projection modules register projection-formula
  and numeric-guard combinators in the same rule set.
* `fo_iso_closed` runs the same search on closure of a class under isomorphism (`IsoClosed`),
  whose lemmas are registered in the rule set `FirstOrder` too.
* `fo_simp`, defined in `CslibFrontier.Tactic.FirstOrder.Simp` and re-exported here, simplifies
  with the simp set `fo_realize`, unfolding the realization of formulas, projection formulas and
  the relations of interpreted structures to propositions about the input structure. The
  relation and domain formulas of concrete interpretations and projections are unfolded by the
  simprocs `reduceInterpretationDomain`, `reduceInterpretationRel`,
  `reduceProjectionNumeric` and `reduceProjectionRel`, and `reduceFunVecCons` expands finite-tuple
  lambdas indexing into `Matrix.vecCons` into explicit tuple literals.
  Composites `J.comp I` are not unfolded
  into raw pullback formulas: the domains, relations and input relations of composite
  interpretations and projections are rewritten through the iterated interpretation or projection
  (`Interpretation.realize_comp_domain`, `Interpretation.relMap_comp_model`,
  `Projection.comp_numeric_domain`, `Projection.comp_numeric_rel`,
  `Projection.relMap_comp_inputStructure`), simplifying directly to the full tuple domain
  `ι → M` when `I.domain` holds of every tuple
  (`Interpretation.realize_comp_domain_tupleStructure`,
  `Interpretation.realize_comp_rel_tupleStructure`,
  `Projection.realize_comp_rel_tupleStructure`).
* `fo_reduction I` reduces a goal `FO.QFReduces K K'` or `FO.Reduces K K'` to the semantic
  statement about the interpretation `I`, proving the side conditions it can. When `K'` is
  closed under isomorphism and the domain formula of `I` always holds, the semantic statement is
  about the input universe itself (`FO.QFReduces.of_unitStructure`,
  `FO.Reduces.of_unitStructure`) for one-dimensional `I`, or about the full tuple domain `ι → M`
  (`FO.QFReduces.of_tupleStructure`, `FO.Reduces.of_tupleStructure`) for higher-dimensional or
  composite `I`.

Relation symbols inside the formulas of an interpretation should be written as terms of their
declared type `L.Relations n`, such as Mathlib's `Language.adj`, rather than as bare constructors
such as `.adj`, whose type is the inductive type of symbols: `simp` cannot instantiate its lemmas
at terms that are well typed only after unfolding the language. Patterns `| .adj => …` in the
definition of the relations are unaffected.

## Main definitions

* `fo_qf`, `fo_iso_closed`, `fo_reduction`: the tactics above.
* `reduceInterpretationDomain`, `reduceInterpretationRel`, `reduceProjectionNumeric`,
  `reduceProjectionRel`, `reduceFunVecCons`: simprocs unfolding concrete interpretations,
  projections, and finite-tuple lambdas over `Matrix.vecCons`.

## Implementation notes

The simprocs unfold a projection of `Interpretation` or `Projection` only when its argument
unfolds to a structure instance, and a relation definition only when the match on the relation
symbol reduces, so they never expose auxiliary matchers; for quantifier-freeness, composites are
unfolded too. `fo_qf` and `fo_iso_closed` share one search: on goals without outer metavariables,
they first try a direct syntax-directed pass over the `FirstOrder` global rule set, and fall back
to `Aesop.search` with `FirstOrder` alone and `enableSimp := false` (`useDefaultSimpSet := false`):
the default simp set would rewrite the formulas whose shape the rules inspect. Optional
`fo_qf [defs]` hints are resolved once and added as local `Aesop.RuleBuilder.unfoldCore` rules
without modifying the global rule set; when no unfold rules are present, Aesop's `unfold`
normalization pass is disabled as well. Relation symbols are split by a safe rule, as Aesop's
normalisation rules may not produce several goals.

## References

The organization follows the `polytime` automation of `CslibFrontier.Tactic.PolyTime`: an Aesop
rule set declared in `CslibFrontier.Tactic.FirstOrder.Init` and populated where lemmas are proved.
-/

public section

open Lean Meta Elab Tactic Parser.Tactic

namespace Cslib.Tactic.FirstOrder

mutual

/-- Unfold `e` one definition at a time until it is an application of the constructor `ctor`.
With `stopAtComp`, composites of interpretations and projections are not unfolded. -/
private meta partial def unfoldToInstance? (stopAtComp : Bool) (ctor : Name) (e : Expr) :
    MetaM (Option Expr) := do
  let e ← whnfCore e
  if e.isAppOf ctor then return some e
  if stopAtComp && (e.isAppOf ``Cslib.Logic.FO.Interpretation.comp ||
      e.isAppOf ``Cslib.Logic.FO.Projection.comp) then
    return none
  if let some e ← reduceProjOfInstance? stopAtComp e then
    return ← unfoldToInstance? stopAtComp ctor e
  let some e ← unfoldDefinition? e | return none
  unfoldToInstance? stopAtComp ctor e

/-- The field of a structure instance selected by a projection, when the projection is applied to
a term unfolding to a structure instance and the field applied to the remaining arguments reduces
without a stuck match. Class projections are left alone. -/
private meta partial def reduceProjOfInstance? (stopAtComp : Bool) (e : Expr) :
    MetaM (Option Expr) := do
  let .const fn _ := e.getAppFn | return none
  let some info ← getProjectionFnInfo? fn | return none
  if info.fromClass then return none
  let args := e.getAppArgs
  let some struct := args[info.numParams]? | return none
  let some struct ← withDefault <| unfoldToInstance? stopAtComp info.ctorName struct
    | return none
  let some field := struct.getAppArgs[info.numParams + info.i]? | return none
  let result ← whnfCore (mkAppN field args[info.numParams + 1:]).headBeta
  if ← isMatcherApp result then return none
  return some result

end

/-- The projections of interpretations and projections that the automation unfolds. -/
private meta def isUnfoldedProjection (e : Expr) : Bool :=
  e.isAppOf ``Cslib.Logic.FO.Interpretation.domain ||
    e.isAppOf ``Cslib.Logic.FO.Interpretation.rel ||
    e.isAppOf ``Cslib.Logic.FO.Projection.numeric || e.isAppOf ``Cslib.Logic.FO.Projection.rel

/-- Unfold a projection of a concrete structure instance, other than a composite, with an explicit
equality proof so that `simp` can use the result when discharging side conditions at reducible
transparency. -/
private meta def reduceConcreteProjection (e : Expr) : SimpM Simp.Step := do
  let some e' ← reduceProjOfInstance? true e | return .continue
  return .visit { expr := e', proof? := some (← mkExpectedTypeHint (← mkEqRefl e') (← mkEq e e')) }

/-- Unfold the domain formula of a concrete interpretation, other than a composite. -/
simproc [fo_realize] reduceInterpretationDomain (Cslib.Logic.FO.Interpretation.domain _) :=
  reduceConcreteProjection

/-- Unfold a relation definition of a concrete interpretation at a relation symbol, other than a
composite. -/
simproc [fo_realize] reduceInterpretationRel (Cslib.Logic.FO.Interpretation.rel _ _) :=
  reduceConcreteProjection

/-- Unfold the numeric interpretation of a concrete projection, other than a composite. -/
simproc [fo_realize] reduceProjectionNumeric (Cslib.Logic.FO.Projection.numeric _) :=
  reduceConcreteProjection

/-- Unfold a relation definition of a concrete projection at a relation symbol, other than a
composite. -/
simproc [fo_realize] reduceProjectionRel (Cslib.Logic.FO.Projection.rel _ _) :=
  reduceConcreteProjection

attribute [fo_realize] Matrix.cons_val_succ

/-- Check whether `body` applies `Matrix.vecCons` directly to `fvar`. -/
private meta def hasVecAppTo (fvar : FVarId) (body : Expr) : Bool :=
  (body.find? fun e =>
    e.isAppOfArity ``Matrix.vecCons 5 && e.appArg!.isFVarOf fvar).isSome

/-- Expand `e : Fin n → α` (with `α : Type u`) into an explicit tuple literal
`![e 0, …, e (n - 1)]`, returning the resulting expression and a proof of `e = ![…]`. -/
private meta def mkVecLiteralProof (n : Nat) (e : Expr) : MetaM (Expr × Expr) := do
  match n with
  | 0 =>
    let proof ← mkAppM ``Matrix.empty_eq #[e]
    return ((← inferType proof).appArg!, proof)
  | k + 1 =>
    let finSucc ← mkAppM ``Fin #[mkNatLit (k + 1)]
    let zeroFin ← withDefault <| mkNumeral finSucc 0
    let head := (mkApp e zeroFin).headBeta
    let finK ← mkAppM ``Fin #[mkNatLit k]
    let tailLam ← withLocalDecl `j .default finK fun j => do
      let jSucc ← mkAppM ``Fin.succ #[j]
      mkLambdaFVars #[j] ((mkApp e jSucc).headBeta)
    let (tailRes, tailProof) ← mkVecLiteralProof k tailLam
    let step1 ← mkEqSymm (← mkAppM ``Matrix.cons_head_tail #[e])
    let step1 ← mkExpectedTypeHint step1 (← mkEq e (← mkAppM ``Matrix.vecCons #[head, tailLam]))
    let consHead ← mkAppOptM ``Matrix.vecCons #[none, some (mkNatLit k), some head]
    let step2 ← mkCongrArg consHead tailProof
    let proof ← mkEqTrans step1 step2
    return (← mkAppM ``Matrix.vecCons #[head, tailRes], proof)

/-- Expand a non-dependent value-valued lambda `fun i : Fin n => … ![a₀, …, aₙ₋₁] i …`
(`Fin n → α` with `α : Type u`, `α` not `Prop`) into an explicit tuple literal `![…, …]`, so
relation arguments produced by `ProjectionFormula.realize_posLit` and `realize_negLit` simplify to
concrete `![…]` tuples. -/
simproc ↓ [fo_realize] reduceFunVecCons (fun _ : Fin _ => _) := fun e => do
  let .lam name dom body bi := e | return .continue
  if (body.find? fun s => s.isAppOfArity ``Matrix.vecCons 5).isNone then return .continue
  let .forallE _ domTy bodyTy _ ← whnfR (← inferType e) | return .continue
  if bodyTy.hasLooseBVars then return .continue
  let .sort (.succ _) ← whnf (← inferType bodyTy) | return .continue
  if (← whnf bodyTy).isProp then return .continue
  let dom' ← whnfR domTy
  unless dom'.isAppOfArity ``Fin 1 do return .continue
  let some n ← (do
    let nExpr ← withDefault <| whnfD dom'.appArg!
    if let some k := nExpr.rawNatLit? then return some k
    return nExpr.nat?) | return .continue
  let matchesVec ← withLocalDecl name bi dom fun fvar =>
    return hasVecAppTo fvar.fvarId! (body.instantiate1 fvar)
  unless matchesVec do return .continue
  try
    let (res, proof) ← mkVecLiteralProof n e
    return .visit { expr := res, proof? := some proof }
  catch _ =>
    return .continue

/-! ### Quantifier-freeness -/

open FirstOrder.Language in
attribute [aesop safe apply (rule_sets := [FirstOrder])]
  BoundedFormula.IsQF.falsum BoundedFormula.IsQF.imp BoundedFormula.isQF_bot
  BoundedFormula.IsQF.top BoundedFormula.IsQF.not BoundedFormula.IsQF.inf BoundedFormula.IsQF.sup
  BoundedFormula.IsQF.relabel BoundedFormula.IsAtomic.equal BoundedFormula.IsAtomic.rel
  BoundedFormula.IsAtomic.relabel

-- An atomic formula is quantifier-free, but a quantifier-free formula need not be atomic.
attribute [aesop unsafe 50% apply (rule_sets := [FirstOrder])]
  FirstOrder.Language.BoundedFormula.IsAtomic.isQF

/-- Cheap syntactic check for whether `e` mentions an unfolded interpretation/projection accessor or
a matcher constant. -/
private meta def hasUnfoldCandidate (env : Environment) (e : Expr) : Bool :=
  (e.find? fun
    | .const n _ =>
      n == ``Cslib.Logic.FO.Interpretation.domain ||
      n == ``Cslib.Logic.FO.Interpretation.rel ||
      n == ``Cslib.Logic.FO.Projection.numeric ||
      n == ``Cslib.Logic.FO.Projection.rel ||
      isMatcherCore env n
    | _ => false).isSome

/-- Unfold concrete interpretation/projection projections and concrete matchers in `target`,
returning `none` when nothing changes. -/
private meta def unfoldGoalTarget? (target : Expr) : MetaM (Option Expr) := do
  let env ← getEnv
  unless hasUnfoldCandidate env target do return none
  let target' ← Meta.transform target (post := fun e => do
    if isUnfoldedProjection e then
      if let some e ← reduceProjOfInstance? false e then return .visit e
    if e.consumeMData.getAppFn.constName?.any (isMatcherCore env) then
      if let .reduced e ← reduceMatcher? e then return .visit e
    return .continue)
  if target' == target then return none
  return some target'

/-- Unfold the domain and relation definitions of concrete interpretations and projections,
composites included, and reduce concrete `match` expressions exposed by unfolding hints: their
quantifier-freeness follows from that of the unfolded formulas. -/
@[aesop norm tactic (rule_sets := [FirstOrder])]
private meta def unfoldDefinitions : TacticM Unit := liftMetaTactic1 fun goal => do
  let target ← instantiateMVars (← goal.getType)
  let some target' ← unfoldGoalTarget? target
    | throwError "no interpretation, projection, or matcher to unfold"
  goal.replaceTargetDefEq target'

/-- Split a relation symbol of a concrete vocabulary into its constructors. -/
@[aesop safe tactic (rule_sets := [FirstOrder])]
private meta def casesRelationSymbol : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    unless (← instantiateMVars decl.type).consumeMData.isAppOf ``FirstOrder.Language.Relations do
      continue
    try
      let subgoals ← goal.cases decl.fvarId
      replaceMainGoal (subgoals.map (·.mvarId)).toList
      return
    catch _ => pure ()
  throwError "no relation symbol of a concrete vocabulary"

/-- Strip leading universal binders to inspect a declaration's conclusion head constant. -/
private meta partial def conclusionHeadName? (e : Expr) : Option Name :=
  match e.consumeMData with
  | .forallE _ _ b _ => conclusionHeadName? b
  | t => t.getAppFn.constName?

/-- Run `act`, returning `none` and restoring `MetaM` state on failure while rethrowing interrupts
and heartbeat exhaustion. -/
private meta def tryFastValM {α : Type} (act : MetaM α) : MetaM (Option α) := do
  let saved ← saveState
  try return some (← act)
  catch ex =>
    if ex.isInterrupt || ex.isMaxHeartbeat then throw ex
    saved.restore; return none

/-- Run `act`, restoring `MetaM` state on failure while rethrowing interrupts and heartbeat
exhaustion. -/
private meta def tryFastM (act : MetaM Unit) : MetaM Bool :=
  Option.isSome <$> tryFastValM act

mutual

/-- Solve subgoals produced by one syntax-directed `FirstOrder` rule step: solve `Prop` subgoals
first, synthesize typeclass instances, and verify all deferred non-`Prop` goals are assigned. -/
private meta partial def solveFastSubgoals (grs : Aesop.GlobalRuleSet) (unfoldDecls : NameSet)
    (simpCtx? : Option Simp.Context) (depth : Nat) (sgs : List MVarId) : MetaM Unit := do
  let mut deferred : Array MVarId := #[]
  for sg in sgs do
    if ← sg.isAssigned then continue
    let isDefer ← sg.withContext do
      let ty ← instantiateMVars (← sg.getType)
      if (← isClass? ty).isSome then return true
      return !(← isProp ty)
    if isDefer then
      deferred := deferred.push sg
    else
      solveFirstOrderFast grs unfoldDecls simpCtx? depth sg
  for dg in deferred do
    if ← dg.isAssigned then continue
    dg.withContext do
      let ty ← instantiateMVars (← dg.getType)
      if let some inst ← synthInstance? ty then
        dg.assign inst
      else
        throwError "fast path left unassigned parameter"

/-- Apply one `FirstOrder` `DiscrTree` rule (`apply` or `constructors`) and recurse on subgoals. -/
private meta partial def tryFirstOrderRule {α : Type} (grs : Aesop.GlobalRuleSet)
    (unfoldDecls : NameSet) (simpCtx? : Option Simp.Context) (depth : Nat) (goal : MVarId)
    (r : Aesop.Rule α) : MetaM Bool := do
  if grs.erased.contains r.name then return false
  match r.tac with
  | .apply (.const decl) md =>
    tryFastM do
      let sgs ← withTransparency md (goal.applyConst decl)
      solveFastSubgoals grs unfoldDecls simpCtx? depth sgs
  | .constructors ctors md =>
    for ctor in ctors do
      if ← tryFastM do
          let sgs ← withTransparency md (goal.applyConst ctor)
          solveFastSubgoals grs unfoldDecls simpCtx? depth sgs
      then return true
    return false
  | _ => return false

/-- Direct syntax-directed solver over the `FirstOrder` global rule set, avoiding `Aesop` rule-set
construction and `builtin` rule overhead (`destructProducts`, full-context `assumption`,
`applyHyps`) on structural quantifier-freeness and isomorphism-closure goals. Falls back cleanly
to `Aesop.search` if any goal requires general search. -/
private meta partial def solveFirstOrderFast (grs : Aesop.GlobalRuleSet) (unfoldDecls : NameSet)
    (simpCtx? : Option Simp.Context) (depth : Nat) (goal : MVarId) : MetaM Unit := do
  if depth == 0 then throwError "fast path depth exceeded"
  let (_, goal) ← goal.intros
  let mut goal := goal
  let mut target ← goal.withContext do instantiateMVars (← goal.getType)
  for _ in [0:8] do
    let mut changed := false
    if let some simpCtx := simpCtx? then
      if (target.find? fun | .const n _ => unfoldDecls.contains n | _ => false).isSome then
        let (e, r) ← goal.withContext do
          let e ← deltaExpand target unfoldDecls.contains
          let (r, stats) ← Simp.main e simpCtx
          Meta.Simp.reportDiag stats.diag
          return (e, r)
        if r.expr != target then
          if e != target then
            goal ← goal.replaceTargetDefEq e
          if r.expr != e then
            goal ← match r.proof? with
              | some pf => goal.replaceTargetEq r.expr pf
              | none => goal.replaceTargetDefEq r.expr
          target := r.expr
          changed := true
    if let some target' ← goal.withContext do unfoldGoalTarget? target then
      let target' ← goal.withContext do
        zetaReduce (← Core.betaReduce target') (zetaDelta := false)
      goal ← goal.replaceTargetDefEq target'
      target := target'
      changed := true
    unless changed do break
  goal.withContext do
    let lctx ← getLCtx
    for decl in lctx do
      if decl.isImplementationDetail then continue
      if (← instantiateMVars decl.type).consumeMData.isAppOf ``FirstOrder.Language.Relations then
        if let some sgs ← tryFastValM (goal.cases decl.fvarId) then
          for sg in sgs do
            solveFirstOrderFast grs unfoldDecls simpCtx? (depth - 1) sg.mvarId
          return
    let target := target.consumeMData
    if target.isConstOf ``True then
      goal.assign (mkConst ``True.intro)
      return
    if target.isAppOfArity ``And 2 then
      let sgs ← goal.applyConst ``And.intro
      solveFastSubgoals grs unfoldDecls simpCtx? (depth - 1) sgs
      return
    let safeMatches := (← Aesop.getUnify grs.safeRules.byTarget target).qsort fun a b =>
      Aesop.Rule.compareByPriorityThenName a b == .lt
    for r in safeMatches do
      if r.extra.penalty < 10 then
        if ← tryFirstOrderRule grs unfoldDecls simpCtx? (depth - 1) goal r then return
    if let some tgtHead := target.getAppFn.constName? then
      for decl in lctx do
        if decl.isImplementationDetail then continue
        let dHead? := conclusionHeadName? (← instantiateMVars decl.type)
        if dHead? == some tgtHead then
          if ← tryFastM do
              let sgs ← goal.apply decl.toExpr
              solveFastSubgoals grs unfoldDecls simpCtx? (depth - 1) sgs
          then return
        else if dHead? == some ``Cslib.Logic.FO.Interpretation.IsQF then
          for proj in #[``Cslib.Logic.FO.Interpretation.IsQF.domain,
              ``Cslib.Logic.FO.Interpretation.IsQF.rel] do
            if ← tryFastM do
                let p ← mkAppM proj #[decl.toExpr]
                let sgs ← goal.apply p
                solveFastSubgoals grs unfoldDecls simpCtx? (depth - 1) sgs
            then return
        else if dHead? == some ``Cslib.Logic.FO.Projection.IsQF then
          for proj in #[``Cslib.Logic.FO.Projection.IsQF.numeric,
              ``Cslib.Logic.FO.Projection.IsQF.rel] do
            if ← tryFastM do
                let p ← mkAppM proj #[decl.toExpr]
                let sgs ← goal.apply p
                solveFastSubgoals grs unfoldDecls simpCtx? (depth - 1) sgs
            then return
    for r in safeMatches do
      if r.extra.penalty ≥ 10 then
        if ← tryFirstOrderRule grs unfoldDecls simpCtx? (depth - 1) goal r then return
    let unsafeMatches := (← Aesop.getUnify grs.unsafeRules.byTarget target).qsort fun a b =>
      Aesop.Rule.compareByPriorityThenName a b == .lt
    for r in unsafeMatches do
      if ← tryFirstOrderRule grs unfoldDecls simpCtx? (depth - 1) goal r then return
    throwError "fast path did not close goal"

end

/-- The search shared by `fo_qf` and `fo_iso_closed`: first attempts a direct syntax-directed pass
over the global `FirstOrder` rule set, falling back to `Aesop.search` with `FirstOrder` alone,
without Aesop's simplifier, with optional local rules `extraRules`, appending `note` to its error
when it fails. -/
private meta def searchFirstOrder (note : MessageData)
    (extraRules : Array Aesop.LocalRuleSetMember := #[])
    (unfoldDecls : NameSet := {}) : TacticM Unit :=
  Cslib.Tactic.withFailureNote note do
    let goal ← getMainGoal
    let hasOuterMVar ← goal.withContext do
      if (← instantiateMVars (← goal.getType)).hasMVar then return true
      for decl in ← getLCtx do
        if decl.isImplementationDetail then continue
        if (← instantiateMVars decl.type).hasMVar then return true
        if let some v := decl.value? then
          if (← instantiateMVars v).hasMVar then return true
      return false
    if !hasOuterMVar then
      let (grs, _, _) ← Aesop.Frontend.getGlobalRuleSet `FirstOrder
      let simpCtx? ← if unfoldDecls.isEmpty then pure none else
        some <$> Simp.mkContext (config := { zeta := true, zetaDelta := false, decide := false })
      if ← tryFastM do
          solveFirstOrderFast grs unfoldDecls simpCtx? 64 goal
          unless ← goal.isAssigned do
            throwError "fast path left goal unassigned"
          let proof ← instantiateMVars (mkMVar goal)
          unless (← getMVars proof).isEmpty do
            throwError "fast path left unassigned metavariables"
      then
        replaceMainGoal []
        return
    goal.withContext do
      let rsNames :=
        (← Aesop.getDefaultRuleSetNames).erase Aesop.defaultRuleSetName |>.insert `FirstOrder
      let rss ← Aesop.Frontend.getGlobalRuleSets rsNames.toArray
      let options : Aesop.Options :=
        { terminal := true, enableSimp := false, useDefaultSimpSet := false, enableUnfold := false }
      let mut ruleSet ← Aesop.mkLocalRuleSet rss (← options.toOptions')
      for member in extraRules do
        ruleSet := ruleSet.add member
      let options :=
        if ruleSet.unfoldRules.isEmpty then options
        else { options with enableUnfold := true }
      let (goals, _) ← Aesop.search goal (some ruleSet) options
      replaceMainGoal goals.toList

/-- `fo_qf` proves that a formula, interpretation, projection formula or projection built from the
usual constructors is quantifier-free, searching the Aesop rule set `FirstOrder`. It fails if it
cannot close the goal.

`fo_qf [defs]` adds each named definition as a local Aesop unfold rule for this call, unfolding it
wherever the search meets it without changing the global rule set. Unknown, non-unfoldable, or
recursive names are errors; a hint that does not occur in any search goal is not reported. -/
syntax (name := foQF) "fo_qf" (" [" ident,* "]")? : tactic

/-- `fo_iso_closed` proves that a class of structures is closed under isomorphism from a lemma
registered in the Aesop rule set `FirstOrder` or a hypothesis. It runs the same search as `fo_qf`
and fails if it cannot close the goal. -/
syntax (name := foIsoClosed) "fo_iso_closed" : tactic

/-- Elaborate `fo_qf`: resolve any unfold hints, then run the shared search with a note on
failure. -/
@[tactic foQF] meta def evalFoQF : Tactic := fun stx => do
  let (extraRules, unfoldDecls) ← match stx with
    | `(tactic| fo_qf [$ids,*]) =>
      withMainContext do
        let mut rules := #[]
        let mut decls : NameSet := {}
        for id in ids.getElems do
          let (rule, decl) ← withRef id do
            let decl ← realizeGlobalConstNoOverloadWithInfo id
            pure (← Aesop.RuleBuilder.unfoldCore decl, decl)
          rules := rules.push rule
          decls := decls.insert decl
        pure (rules, decls)
    | `(tactic| fo_qf) => pure (#[], {})
    | _ => throwUnsupportedSyntax
  searchFirstOrder m!"fo_qf proves quantifier-freeness from the rules of the Aesop rule set \
    `FirstOrder` and hypotheses. Use `fo_qf [defs]` to unfold a local definition, assume `IsQF` \
    for an abstract formula or interpretation, or register a lemma for a new combinator with \
    `@[aesop safe apply (rule_sets := [FirstOrder])]`." extraRules unfoldDecls

/-- Elaborate `fo_iso_closed`: the shared search, with a note on failure. -/
@[tactic foIsoClosed] meta def evalFoIsoClosed : Tactic := fun _ =>
  searchFirstOrder m!"fo_iso_closed proves `IsoClosed K` from lemmas of the Aesop rule set \
    `FirstOrder` and hypotheses. Assume it, or prove it for `K` and register the lemma with \
    `@[aesop safe apply (rule_sets := [FirstOrder])]`."

/-! ### Reductions -/

/-- `fo_reduction I` proves a goal `FO.QFReduces K K'` or `FO.Reduces K K'` through the
interpretation `I`, leaving the semantic statement, simplified by `fo_simp`:

* `∀ M [Finite M], M ∈ K ↔ ⟨M, I.unitStructure M⟩ ∈ K'`, about the input universe itself, when
  `I` is one-dimensional, `fo_simp` proves that its domain formula holds of every element of every
  finite structure, and `fo_iso_closed` proves that `K'` is closed under isomorphism;
* `∀ M [Finite M], M ∈ K ↔ ⟨ι → M, I.tupleStructure M⟩ ∈ K'`, about the full tuple domain, when
  `I` has coordinate type `ι`, `fo_simp` proves that its domain formula holds of every tuple of
  every finite structure, and `fo_iso_closed` proves that `K'` is closed under isomorphism;
* `∀ M [Finite M], M ∈ K ↔ Bundled.of (I.Model M) ∈ K'` otherwise.

For `FO.QFReduces`, quantifier-freeness of `I` is proved by `fo_qf`, or left as a goal after the
semantic one. `fo_reduction I [h₁, h₂]` passes simp lemmas, such as membership lemmas for `K` and
`K'`, to the simplification of the semantic goal; errors in them are reported, and a goal they do
not change is left as it is. The interpretation is a single term; write `fo_reduction (J.comp I)`
for a compound one. On a goal of another form, `fo_reduction` fails. -/
syntax (name := foReduction) "fo_reduction " term:max (simpArgs)? : tactic

macro_rules
  | `(tactic| fo_reduction $I $[[$args,*]]?) =>
    let args := args.map (·.getElems) |>.getD #[]
    `(tactic| (
      first
        | (refine Cslib.Logic.FO.QFReduces.of_unitStructure $I ?sem ?qf ?iso ?dom
           case' iso => fo_iso_closed
           case' dom => (intro _ _ _ _; fo_simp; done))
        | (refine Cslib.Logic.FO.QFReduces.of_tupleStructure $I ?sem ?qf ?iso ?dom
           case' iso => fo_iso_closed
           case' dom => (intro _ _ _ _; fo_simp; done))
        | refine Cslib.Logic.FO.QFReduces.of_interpretation $I ?sem ?qf
        | (refine Cslib.Logic.FO.Reduces.of_unitStructure $I ?sem ?iso ?dom
           case' iso => fo_iso_closed
           case' dom => (intro _ _ _ _; fo_simp; done))
        | (refine Cslib.Logic.FO.Reduces.of_tupleStructure $I ?sem ?iso ?dom
           case' iso => fo_iso_closed
           case' dom => (intro _ _ _ _; fo_simp; done))
        | refine Cslib.Logic.FO.Reduces.of_interpretation $I ?sem
        | fail "fo_reduction: expected `FO.Reduces K K'` or `FO.QFReduces K K'` through this \
            interpretation"
      try case' qf => fo_qf
      case' sem => simp -failIfUnchanged only [fo_realize, $args,*]))

end Cslib.Tactic.FirstOrder
