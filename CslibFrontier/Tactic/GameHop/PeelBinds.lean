/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Tactic.GameHop.Core
public import CslibFrontier.Languages.Probabilistic.Norm
public meta import Lean.Elab.Tactic
public meta import CslibFrontier.Tactic.BindChain

/-!
# Peeling coupled random draws (`peel_binds`)

Implements `peel_binds` on top of `CslibFrontier.Tactic.BindChain` and
`CslibFrontier.Tactic.GameHop.Core`, keeping `BindChain` decoupled from `game_trans`.

## Main definitions

* `peel_binds`: peel coupled leading `PMF.bind` and `Game.runStatelessOracle` stages with support
  hypotheses.
-/

public meta section

namespace Cslib.Tactic.GameHop

open Lean Meta Elab Tactic
open Cslib.Crypto Cslib.Probability
open BindChain

/-! ### Bind-stage representation and independent-stage commutation -/

private inductive StageHead where
  | pmfBind (α β μ : Expr)
  | statelessOracle (α o prog : Expr)

private structure ParsedStage where
  head : StageHead
  binderName : Name
  cont : Expr

/-- Read relation-specific stage metadata from the shared sampler parser. -/
private def parseStage? (ctx : BindChain.Context) (e : Expr) :
    MetaM (Option ParsedStage) := do
  let some sample ← sample? ctx (← stripSpineLetsM e) | return none
  let bName := match sample.cont.cleanupAnnotations with
    | .lam n _ _ _ => n
    | _ => .anonymous
  if sample.comm?.isNone then
    let α ← outcomeType sample.head ctx.tacticName
    let β ← outcomeType e ctx.tacticName
    return some {
      head := .pmfBind α β sample.head
      binderName := bName
      cont := sample.cont }
  if sample.head.isAppOfArity ``Game.runStatelessOracle 3 then
    let args := sample.head.getAppArgs
    return some {
      head := .statelessOracle args[0]! args[1]! args[2]!
      binderName := bName
      cont := sample.cont }
  return none

/-- Commutation rules for the samplers understood by `peel_binds`. -/
private def bindContext : MetaM BindChain.Context := do
  let rule ← commOfExpr (← mkConstWithFreshMVarLevels ``Game.bind_runStatelessOracle_comm)
    (mkIdent ``Game.bind_runStatelessOracle_comm) (tacticName := "peel_binds")
  return {
    comms := #[rule]
    tacticName := "peel_binds"
    swapSamplers? := some fun left right k => do
      let ls := left.getAppArgs
      let rs := right.getAppArgs
      mkAppM ``Game.runStatelessOracle_comm #[ls[1]!, ls[2]!, rs[1]!, rs[2]!, k]
  }

/-- The sampler pattern of a stage, for the shared independent-draw search. -/
private def ParsedStage.toPat (ctx : BindChain.Context) (stage : ParsedStage) :
    MetaM Pat := do
  match stage.head with
  | .pmfBind _ _ μ => return { head := μ }
  | .statelessOracle α o prog =>
    let head ← mkAppOptM ``Game.runStatelessOracle #[some α, some o, some prog]
    let some pat ← samplerPat? ctx head
      | throwError "peel_binds: internal error: unrecognized stateless-oracle sampler"
    return pat

/-! ### Target decomposition for relational PMF / Game goals -/

private structure BinaryPMFTarget where
  lhs : Expr
  rhs : Expr
  /-- Rebuild the proposition with updated `(lhs', rhs')`. -/
  rebuild : Expr → Expr → MetaM Expr

/-- Decompose a proposition into `(L, R, rebuild)` for `Game.advantage`, `Encryption.advantage`,
`Experiment.advantage`, `CloseTo`, or `PMF` equality. -/
private def decomposePMFTarget? (prop : Expr) : MetaM (Option BinaryPMFTarget) := do
  let p0 ← GameHop.expandGameAbbrevs prop
  let p := p0.cleanupAnnotations
  if p.isAppOfArity ``CloseTo 4 then
    let args := p.getAppArgs
    let α := args[0]!
    let L := args[1]!
    let R := args[2]!
    let B := args[3]!
    return some {
      lhs := L
      rhs := R
      rebuild := fun L' R' => mkAppOptM ``CloseTo #[some α, some L', some R', some B]
    }
  if p.isAppOfArity ``Eq 3 then
    let args := p.getAppArgs
    let T := args[0]!
    let L := args[1]!
    let R := args[2]!
    if (← whnfR T).isAppOf ``PMF then
      return some {
        lhs := L
        rhs := R
        rebuild := fun L' R' => mkAppOptM ``Eq #[some T, some L', some R']
      }
  if p.isAppOfArity ``LE.le 4 then
    let args := p.getAppArgs
    let ty := args[0]!
    let inst := args[1]!
    let lhsLe := args[2]!.cleanupAnnotations
    let rhsLe := args[3]!.cleanupAnnotations
    if lhsLe.isAppOfArity ``Game.advantage 2 then
      let aargs := lhsLe.getAppArgs
      return some {
        lhs := aargs[0]!
        rhs := aargs[1]!
        rebuild := fun L' R' => do
          let adv ← mkAppM ``Game.advantage #[L', R']
          return mkApp4 p.getAppFn ty inst adv rhsLe
      }
    if lhsLe.isAppOfArity ``NNReal.toReal 1 then
      let inner := lhsLe.getAppArgs[0]!.cleanupAnnotations
      if inner.isAppOfArity ``Game.advantage 2 then
        let aargs := inner.getAppArgs
        return some {
          lhs := aargs[0]!
          rhs := aargs[1]!
          rebuild := fun L' R' => do
            let adv ← mkAppM ``Game.advantage #[L', R']
            let coeAdv := mkApp (mkConst ``NNReal.toReal) adv
            return mkApp4 p.getAppFn ty inst coeAdv rhsLe
        }
  return none

/-- Lift `hL? : L = L'` and `hR? : R = R'` to a propositional equality `oldProp = newProp`. -/
private def mkRebuildEq (origProp : Expr) (dec : BinaryPMFTarget)
    (L' R' : Expr) (hL? hR? : Option Expr) : MetaM (Expr × Expr) := do
  let newProp ← dec.rebuild L' R'
  let uL ← getLevel (← inferType dec.lhs)
  let uR ← getLevel (← inferType dec.rhs)
  let mut curProp ← dec.rebuild dec.lhs dec.rhs
  let mut hAcc? : Option Expr := none
  if origProp != curProp then
    hAcc? := some (← castEqProof origProp curProp (← mkEqRefl curProp))
  if let some hL := hL? then
    let ctxL ← withLocalDeclD `_L (← inferType dec.lhs) fun xL => do
      mkLambdaFVars #[xL] (← dec.rebuild xL dec.rhs)
    let midProp ← dec.rebuild L' dec.rhs
    let hStep := mkApp6 (mkConst ``congrArg [uL, .succ .zero])
      (← inferType dec.lhs) (mkSort .zero) dec.lhs L' ctxL (← castEqProof dec.lhs L' hL)
    hAcc? ← chainEqOpt origProp midProp hAcc? (some hStep)
    curProp := midProp
  if let some hR := hR? then
    let ctxR ← withLocalDeclD `_R (← inferType dec.rhs) fun xR => do
      mkLambdaFVars #[xR] (← dec.rebuild L' xR)
    let hStep := mkApp6 (mkConst ``congrArg [uR, .succ .zero])
      (← inferType dec.rhs) (mkSort .zero) dec.rhs R' ctxR (← castEqProof dec.rhs R' hR)
    hAcc? ← chainEqOpt origProp newProp hAcc? (some hStep)
  let hFinal := hAcc?.getD (mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkSort .zero) newProp)
  return (newProp, ← castEqProof origProp newProp hFinal)

/-! ### `peel_binds` syntax and elaborator -/

private inductive PeelMode where
  | advNNReal (B : Expr)
  | advReal (B : Expr)
  | closeTo (α B : Expr)
  | eqPMF (T : Expr)

private def classifyPeelGoal? (prop : Expr) :
    MetaM (Option (PeelMode × BinaryPMFTarget)) := do
  let p0 ← GameHop.expandGameAbbrevs prop
  let some dec ← decomposePMFTarget? p0 | return none
  let p := p0.cleanupAnnotations
  if p.isAppOfArity ``CloseTo 4 then
    let args := p.getAppArgs
    return some (.closeTo args[0]! args[3]!, dec)
  if p.isAppOfArity ``Eq 3 then
    let args := p.getAppArgs
    return some (.eqPMF args[0]!, dec)
  if p.isAppOfArity ``LE.le 4 then
    let args := p.getAppArgs
    let lhsLe := args[2]!.cleanupAnnotations
    let B := args[3]!
    if lhsLe.isAppOfArity ``Game.advantage 2 then
      return some (.advNNReal B, dec)
    if lhsLe.isAppOfArity ``NNReal.toReal 1 then
      let inner := lhsLe.getAppArgs[0]!.cleanupAnnotations
      if inner.isAppOfArity ``Game.advantage 2 then
        return some (.advReal B, dec)
  return none

private def stagesDirectlyMatch (sL sR : ParsedStage) : MetaM Bool := do
  match sL.head, sR.head with
  | .pmfBind αL _ μL, .pmfBind αR _ μR =>
    withNewMCtxDepth <| withReducibleAndInstances (isDefEq αL αR <&&> isDefEq μL μR)
  | .statelessOracle αL oL progL, .statelessOracle αR oR progR =>
    withNewMCtxDepth <|
      withReducibleAndInstances (isDefEq αL αR <&&> isDefEq oL oR <&&> isDefEq progL progR)
  | _, _ => return false

/-- Bring an independent stage matching `target` to the front of `e`, preserving the
support-restricted relation for the caller to peel. -/
private def trySwapMatch? (ctx : BindChain.Context) (target : ParsedStage) (e : Expr) :
    MetaM (Option (Expr × Expr)) := do
  let pat ← target.toPat ctx
  for depth in ← findDepths ctx pat e do
    if depth == 0 then continue
    if let some result ← observing? (hoistAt ctx pat e depth) then return some result
  return none

/-- Inner implementation of `peelOneStage?`; callers wrap this in `saveState`/`restore` so any
speculative target replacement is rolled back cleanly when returning `none`. -/
private def peelOneStageCore? (goal : MVarId) (reqName? : Option Name) :
    MetaM (Option MVarId) := goal.withContext do
  let origTarget ← instantiateMVars (← goal.getType)
  let some (mode, dec) ← classifyPeelGoal? origTarget | return none
  let ctx ← bindContext
  let (LNorm, hLNorm?) ← normalizeBindHead dec.lhs
  let (RNorm, hRNorm?) ← normalizeBindHead dec.rhs
  let mut curGoal := goal
  let mut curL := LNorm
  let mut curR := RNorm
  if hLNorm?.isSome || hRNorm?.isSome || (← GameHop.expandGameAbbrevs origTarget) != origTarget then
    let (normProp, hNormEq) ← mkRebuildEq origTarget dec LNorm RNorm hLNorm? hRNorm?
    curGoal ← curGoal.replaceTargetEq normProp hNormEq
  let some sLInit ← parseStage? ctx curL | return none
  let some sRInit ← parseStage? ctx curR | return none
  let mut sL := sLInit
  let mut sR := sRInit
  if !(← stagesDirectlyMatch sL sR) then
    if let some (RSwapped, hRSwap) ← trySwapMatch? ctx sL curR then
      let curProp ← instantiateMVars (← curGoal.getType)
      let some (_, decCur) ← classifyPeelGoal? curProp | return none
      let (swappedProp, hPropEq) ← mkRebuildEq curProp decCur curL RSwapped none (some hRSwap)
      curGoal ← curGoal.replaceTargetEq swappedProp hPropEq
      curR := RSwapped
      let some sR' ← parseStage? ctx curR | return none
      sR := sR'
    else if let some (LSwapped, hLSwap) ← trySwapMatch? ctx sR curL then
      let curProp ← instantiateMVars (← curGoal.getType)
      let some (_, decCur) ← classifyPeelGoal? curProp | return none
      let (swappedProp, hPropEq) ← mkRebuildEq curProp decCur LSwapped curR (some hLSwap) none
      curGoal ← curGoal.replaceTargetEq swappedProp hPropEq
      curL := LSwapped
      let some sL' ← parseStage? ctx curL | return none
      sL := sL'
    else
      return none
  let chosenName : Name := match reqName? with
    | some n => if n == `_ then `x else n
    | none =>
      if !sL.binderName.isAnonymous && !sL.binderName.isInternal then sL.binderName
      else if !sR.binderName.isAnonymous && !sR.binderName.isInternal then sR.binderName
      else `x
  let memName : Name :=
    if reqName? == some `_ then `_
    else Name.appendAfter chosenName "_mem"
  -- Construct the lemma application directly with `mkAppN` so uninstantiated bound metavariables
  -- `B` (such as `?ε_i` from `game_trans`) never trigger `mkAppOptM`'s metavariable check.
  let lemmaApp ← match sL.head, sR.head, mode with
    | .pmfBind αL _ μL, .pmfBind _ _ _, .advNNReal B => do
      let u ← getDecLevel αL
      pure (mkAppN (mkConst ``Game.advantage_bind_le_of_support [u]) #[αL, μL, sL.cont, sR.cont, B])
    | .pmfBind αL _ μL, .pmfBind _ _ _, .advReal B => do
      let u ← getDecLevel αL
      pure (mkAppN (mkConst ``Game.coe_advantage_bind_le_of_support [u])
        #[αL, μL, sL.cont, sR.cont, B])
    | .pmfBind αL βL μL, .pmfBind _ _ _, .closeTo _ B => do
      let u ← getDecLevel αL
      let v ← getDecLevel βL
      pure (mkAppN (mkConst ``CloseTo.bind_right [u, v]) #[αL, βL, μL, sL.cont, sR.cont, B])
    | .pmfBind αL βL μL, .pmfBind _ _ _, .eqPMF _ => do
      let u ← getDecLevel αL
      let v ← getDecLevel βL
      pure (mkAppN (mkConst ``Cslib.Probability.PMF.bind_congr_on_support [u, v])
        #[αL, βL, μL, sL.cont, sR.cont])
    | .statelessOracle αL oL progL, .statelessOracle _ _ _, .advNNReal B =>
      pure (mkAppN (mkConst ``Game.advantage_runStatelessOracle_le_of_support [])
        #[αL, oL, progL, sL.cont, sR.cont, B])
    | .statelessOracle αL oL progL, .statelessOracle _ _ _, .advReal B =>
      pure (mkAppN (mkConst ``Game.coe_advantage_runStatelessOracle_le_of_support [])
        #[αL, oL, progL, sL.cont, sR.cont, B])
    | .statelessOracle αL oL progL, .statelessOracle _ _ _, .closeTo _ B =>
      pure (mkAppN (mkConst ``Game.closeTo_runStatelessOracle [])
        #[αL, oL, progL, sL.cont, sR.cont, B])
    | .statelessOracle αL oL progL, .statelessOracle _ _ _, .eqPMF _ =>
      pure (mkAppN (mkConst ``Game.runStatelessOracle_congr_on_support [])
        #[αL, oL, progL, sL.cont, sR.cont])
    | _, _, _ => return none
  let .forallE _ premiseTy _ _ ← whnf (← inferType lemmaApp) | return none
  let g1MVar ← mkFreshExprSyntheticOpaqueMVar premiseTy (← curGoal.getTag)
  curGoal.assign (mkApp lemmaApp g1MVar)
  let (_, g2) ← g1MVar.mvarId!.intro chosenName
  let (_, g3) ← g2.intro memName
  -- Head-beta-reduce `(fun x => ...) x` on the peeled continuations only.
  g3.withContext do
    let t3 ← instantiateMVars (← g3.getType)
    if let some (_, dec3) ← classifyPeelGoal? t3 then
      let L3 := dec3.lhs.headBeta
      let R3 := dec3.rhs.headBeta
      if L3 != dec3.lhs || R3 != dec3.rhs then
        let newT3 ← dec3.rebuild L3 R3
        return some (← g3.replaceTargetDefEq newT3)
    return some g3

/-- Peel a single coupled stage from `goal`, using `reqName?` if provided.
Returns `some newGoal` on success, or restores `Meta.SavedState` and returns `none` if the leading
stages cannot be coupled (preventing leaked metavariables from head normalization or swaps). -/
private def peelOneStage? (goal : MVarId) (reqName? : Option Name) :
    MetaM (Option MVarId) := do
  let saved ← saveState
  match ← peelOneStageCore? goal reqName? with
  | some newGoal => return some newGoal
  | none =>
    saved.restore
    return none

/-- Binder name or `_` placeholder accepted by `peel_binds`. -/
syntax peelBinder := ident <|> "_"

/-- Peel shared leading `PMF.bind` and `Game.runStatelessOracle` stages on `Game.advantage`,
`Encryption.advantage`, `Experiment.advantage`, `CloseTo`, or `PMF` equality goals, introducing
each draw `x` and its support witness `x_mem : x ∈ μ.support`.

* `peel_binds` peels all shared leading stages. When they differ, it brings a matching
  independent stage to the front from anywhere in the opposite sampling chain. Matching leading
  draws keep their original order, including repeated draws of the same distribution.
* `peel_binds x₁ x₂ ...` peels exactly those stages using the given binder names (`_` names the
  draw `x` and leaves its support witness inaccessible).

Normalization follows the alignment path. An unmatched continuation stays in its original form
so that a supplied continuation bound still applies directly. -/
syntax (name := peelBinds) "peel_binds" (ppSpace colGt peelBinder)* : tactic

elab_rules : tactic
  | `(tactic| peel_binds $binders*) => withMainContext do
    let mut goal ← getMainGoal
    let origTarget ← instantiateMVars (← goal.getType)
    unless (← classifyPeelGoal? origTarget).isSome do
      throwError "peel_binds: expected a `Game.advantage`, `Encryption.advantage`, `CloseTo`, \
        or `PMF` equality goal{indentExpr origTarget}"
    if binders.isEmpty then
      let mut count := 0
      while true do
        match ← peelOneStage? goal none with
        | some g' =>
          goal := g'
          count := count + 1
        | none => break
      if count == 0 then
        throwError "peel_binds: leading stages do not match and cannot be aligned by independent \
          reordering{indentExpr (← goal.getType)}"
      replaceMainGoal [goal]
    else
      for bStx in binders do
        let bName : Name ← match bStx with
          | `(peelBinder| $id:ident) => pure id.getId
          | `(peelBinder| _) => pure `_
          | _ => throwUnsupportedSyntax
        match ← peelOneStage? goal (some bName) with
        | some g' => goal := g'
        | none =>
          throwError "peel_binds: could not peel stage `{bName}`; leading distributions do not \
            match and cannot be aligned by independent reordering\
            {indentExpr (← goal.getType)}"
      replaceMainGoal [goal]

end Cslib.Tactic.GameHop

end
