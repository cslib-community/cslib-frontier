/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public meta import Lean.Elab.Tactic

/-!
# Log-space solver for positive real multiplicative, power, exponential, and logarithmic relations

On `(0, ∞)`, `Real.log` is a strict order-preserving group isomorphism carrying multiplication,
division, inversion, natural/integer/real powers, square roots, and exponentials to linear
combinations of logarithms. `real_log` automates this reduction for `=`, `≤`, and `<` goals on `ℝ`:

* `real_log` / `real_log [h₁, ...]`: lifts positive `=`, `≤`, or `<` goals on `ℝ` (and any supplied
  multiplicative hypotheses `hᵢ`) into log-space via `Real.log_injOn_pos`, `Real.log_le_log_iff`,
  and `Real.log_lt_log_iff`, expands `Real.log` across `*`, `/`, `⁻¹`, `^`, `Real.rpow`,
  `Real.sqrt`, `Real.exp`, and `1` while auto-discharging positivity/nonzero side conditions,
  supplies `0 < Real.log b` / `0 ≤ Real.log b` sign facts for log bases `b > 1` or `b ≥ 1`,
  optionally factors composite positive integer literals inside `Real.log` into primes, and closes
  the resulting real linear/polynomial goal via `ring`, `linarith`, `nlinarith`, and `field_simp`.

## Main definitions

* `real_log`: close `=`, `≤`, or `<` goals on `ℝ` involving `Real.log`, `Real.exp`, `Real.rpow`,
  `Real.sqrt`, powers, products, and quotients.
-/

public section

namespace Cslib.Tactic.RealLog

meta section

open Lean Meta Elab Tactic

private inductive RelKind where | eq | le | lt deriving BEq

private def runMetaTactic (g : MVarId) (stx : TSyntax `tactic) : MetaM (Option (List MVarId)) := do
  let s ← saveState
  let msgs ← Core.getMessageLog
  Core.setMessageLog {}
  try
    let (rem, _) ← runTactic g stx
    let hasErr := (← Core.getMessageLog).hasErrors
    Core.setMessageLog msgs
    if !hasErr then return some rem
    s.restore; return none
  catch _ => s.restore; Core.setMessageLog msgs; return none

private def closesMeta (g : MVarId) (stx : TSyntax `tactic) : MetaM Bool := do
  let s ← saveState
  match ← runMetaTactic g stx with
  | some [] => return true
  | _ => s.restore; return false

private def runSingleMeta (g : MVarId) (stx : TSyntax `tactic) : MetaM (Option MVarId) := do
  let s ← saveState
  match ← runMetaTactic g stx with
  | some [g'] => return some g'
  | _ => s.restore; return none

private def tryMeta (k : MetaM Bool) : MetaM Bool := do
  let s ← saveState
  try if ← k then return true else s.restore; return false
  catch _ => s.restore; return false

private def canonInst (cls : Expr) : MetaM Expr := withLCtx {} {} (synthInstance cls)
private def canonLE : MetaM Expr := canonInst (mkApp (mkConst ``LE [Level.zero]) (mkConst ``Real))
private def canonLT : MetaM Expr := canonInst (mkApp (mkConst ``LT [Level.zero]) (mkConst ``Real))
private def canonPreorder : MetaM Expr :=
  canonInst (mkApp (mkConst ``Preorder [Level.zero]) (mkConst ``Real))
private def mkRealLit (n : Nat) : MetaM Expr := withLCtx {} {} (mkNumeral (mkConst ``Real) n)
private def mkRealLE (a b : Expr) : MetaM Expr := do
  pure (mkApp4 (mkConst ``LE.le [Level.zero]) (mkConst ``Real) (← canonLE) a b)
private def mkRealLT (a b : Expr) : MetaM Expr := do
  pure (mkApp4 (mkConst ``LT.lt [Level.zero]) (mkConst ``Real) (← canonLT) a b)
private def mkRealBinOp (opCls opFn : Name) (a b : Expr) : MetaM Expr := do
  let r := mkConst ``Real
  let ls := [Level.zero, Level.zero, Level.zero]
  pure (mkApp6 (mkConst opFn ls) r r r (← canonInst (mkApp3 (mkConst opCls ls) r r r)) a b)

private def hasDivInv (e : Expr) : Bool :=
  (e.find? fun t => t.isConstOf ``HDiv.hDiv || t.isConstOf ``Inv.inv).isSome

private partial def hasNonCanonDivInv (e : Expr) : MetaM Bool := do
  let t := e.cleanupAnnotations
  let r := mkConst ``Real
  if t.isAppOfArity ``HDiv.hDiv 6 then
    let ls := [Level.zero, Level.zero, Level.zero]
    if (← withNewMCtxDepth (isDefEq (t.getArg! 0) r)) &&
        (← withNewMCtxDepth (isDefEq (t.getArg! 1) r)) &&
        !(← withNewMCtxDepth (isDefEq (t.getArg! 3)
          (← canonInst (mkApp3 (mkConst ``HDiv ls) r r r)))) then
      return true
  else if t.isAppOfArity ``Inv.inv 3 then
    if (← withNewMCtxDepth (isDefEq (t.getArg! 0) r)) &&
        !(← withNewMCtxDepth (isDefEq (t.getArg! 1)
          (← canonInst (mkApp (mkConst ``Inv [Level.zero]) r)))) then
      return true
  match t with
  | .app f a => return (← hasNonCanonDivInv f) || (← hasNonCanonDivInv a)
  | _ => return false

private def parseRealRel? (ty : Expr) : MetaM (Option (RelKind × Expr × Expr)) := do
  let ty := ty.cleanupAnnotations
  if hasDivInv ty && (← hasNonCanonDivInv ty) then return none
  let isReal (α : Expr) := withNewMCtxDepth (isDefEq α (mkConst ``Real))
  if let some (α, l, r) := ty.eq? then
    if ← isReal α then return some (.eq, l, r)
  else if ty.isAppOfArity ``LE.le 4 then
    if (← isReal (ty.getArg! 0)) && (← withNewMCtxDepth (isDefEq (ty.getArg! 1) (← canonLE))) then
      return some (.le, ty.getArg! 2, ty.getArg! 3)
  else if ty.isAppOfArity ``LT.lt 4 then
    if (← isReal (ty.getArg! 0)) && (← withNewMCtxDepth (isDefEq (ty.getArg! 1) (← canonLT))) then
      return some (.lt, ty.getArg! 2, ty.getArg! 3)
  return none

private def hasLogConst (e : Expr) : Bool := (e.find? (·.isConstOf ``Real.log)).isSome

private def hasNestedLog (e : Expr) : Bool :=
  (e.find? fun t => t.isAppOfArity ``Real.log 1 && hasLogConst (t.getArg! 0)).isSome

private partial def hasTopLog (e : Expr) : Bool :=
  let t := e.cleanupAnnotations
  if t.isAppOfArity ``Real.log 1 then true
  else if t.isAppOfArity ``Real.exp 1 || t.isAppOfArity ``Real.sqrt 1 ||
      t.isAppOfArity ``Real.rpow 2 || t.isAppOfArity ``HPow.hPow 6 then false
  else match t with | .app f a => hasTopLog f || hasTopLog a | _ => false

private partial def hasOuterMulOp (e : Expr) : Bool :=
  let t := e.cleanupAnnotations
  if t.isAppOfArity ``Real.log 1 then false
  else if t.isAppOfArity ``Real.exp 1 || t.isAppOfArity ``Real.sqrt 1 ||
      t.isAppOfArity ``Real.rpow 2 then true
  else match t with | .app f a => hasOuterMulOp f || hasOuterMulOp a | _ => false

private def hasCast (e : Expr) : Bool :=
  (e.find? fun t => t.isConstOf ``Nat.cast || t.isConstOf ``Int.cast).isSome

private def checkProofType (pf expectedTy : Expr) (allowMVar : Bool := false) :
    MetaM (Option Expr) := do
  let pf ← instantiateMVars pf
  if !allowMVar && pf.hasMVar then return none
  if !(← withNewMCtxDepth (isDefEq (← instantiateMVars (← inferType pf))
      (← instantiateMVars expectedTy))) then return none
  return some pf

private def assignChecked (g : MVarId) (pf : Expr) (allowMVar : Bool := false) : MetaM Bool :=
  g.withContext do
    let some pf ← checkProofType pf (← g.getType) allowMVar | return false
    g.assign pf; return true

private def tryProveSide (ty : Expr) (tactics? : Option (Array (TSyntax `tactic)) := none) :
    MetaM (Option Expr) :=
  withDefault do
    let m ← mkFreshExprSyntheticOpaqueMVar ty
    let g := m.mvarId!
    if (← try g.assumption; pure true catch _ => pure false) then
      if let some pf ← checkProofType m ty then return some pf
    let t := ty.cleanupAnnotations
    let tactics ← match tactics? with
      | some ts => pure ts
      | none =>
        if t.isEq then pure #[← `(tactic| norm_num)]
        else if t.isAppOfArity ``Ne 3 then
          pure #[← `(tactic| positivity), ← `(tactic| exact ne_of_gt (by linarith))]
        else
          let base := #[← `(tactic| positivity), ← `(tactic| linarith)]
          if !t.hasFVar then do pure (#[← `(tactic| norm_num)] ++ base) else pure base
    for stx in tactics do
      if ← closesMeta g stx then return ← checkProofType m ty
    return none

private def provePos (e : Expr) : MetaM (Option Expr) := do
  if !(← withNewMCtxDepth (isDefEq (← inferType e) (mkConst ``Real))) then return none
  tryProveSide (← mkRealLT (← mkRealLit 0) e)

private def smallestProperFactor (n : Nat) : Option Nat :=
  if n < 4 || n > 1000000 then none
  else
    let rec go (d : Nat) : Nat → Option Nat
      | 0 => none
      | fuel + 1 =>
        if d * d > n then none
        else if n % d == 0 then some d
        else go (if d == 2 then 3 else d + 2) fuel
    go 2 1005

private def factorLogStep (e : Expr) : SimpM Simp.Step := do
  let e := e.cleanupAnnotations
  if !e.isAppOfArity ``Real.log 1 then return .continue
  let arg := e.getArg! 0
  let argC := arg.cleanupAnnotations
  if !argC.isAppOfArity ``OfNat.ofNat 3 then return .continue
  let some n := (argC.getArg! 1).rawNatLit? | return .continue
  let some p := smallestProperFactor n | return .continue
  let pExpr ← mkRealLit p; let qExpr ← mkRealLit (n / p); let zeroExpr ← mkRealLit 0
  let some hEq ← tryProveSide (← mkEq arg (← mkRealBinOp ``HMul ``HMul.hMul pExpr qExpr))
    | return .continue
  let some hpNe ← tryProveSide (mkApp3 (mkConst ``Ne [Level.one]) (mkConst ``Real) pExpr zeroExpr)
    | return .continue
  let some hqNe ← tryProveSide (mkApp3 (mkConst ``Ne [Level.one]) (mkConst ``Real) qExpr zeroExpr)
    | return .continue
  let pf ← mkEqTrans (← mkCongrArg (mkConst ``Real.log) hEq)
    (mkApp4 (mkConst ``Real.log_mul) pExpr qExpr hpNe hqNe)
  let rhs ← mkRealBinOp ``HAdd ``HAdd.hAdd
    (mkApp (mkConst ``Real.log) pExpr) (mkApp (mkConst ``Real.log) qExpr)
  let some pf ← checkProofType pf (← mkEq e rhs) | return .continue
  return .visit { expr := rhs, proof? := some pf }

private def mkLogSimpCtx : MetaM Simp.Context := do
  let mut thms : SimpTheorems := {}
  for nm in #[``Real.log_mul, ``Real.log_div, ``Real.log_inv, ``Real.log_pow,
      ``Real.log_zpow, ``Real.log_rpow, ``Real.log_sqrt, ``Real.log_exp, ``Real.log_one,
      ``zero_sub] do
    thms ← thms.addConst nm
  Simp.mkContext { failIfUnchanged := false, zetaDelta := false } #[thms]

private def expandLogsExpr (ctx : Simp.Context) (factorLogs : Bool) (e : Expr) :
    MetaM Simp.Result := do
  let base := Simp.mkDefaultMethodsCore #[]
  let preMethod := if factorLogs then fun expr => do
      match ← factorLogStep expr with | .continue none => base.pre expr | step => return step
    else base.pre
  return (← Simp.main e ctx
    (methods := { base with pre := preMethod, discharge? := fun ty => tryProveSide ty })).1

private def expandLogsAtTarget (ctx : Simp.Context) (factorLogs : Bool) (g : MVarId) :
    MetaM MVarId :=
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    applySimpResultToTarget g ty (← expandLogsExpr ctx factorLogs ty)

private def expandLogsAtFVar (ctx : Simp.Context) (factorLogs : Bool) (g : MVarId) (fvar : FVarId) :
    MetaM (MVarId × FVarId) :=
  g.withContext do
    let ty ← instantiateMVars (← fvar.getType)
    let some (fv', g') ←
        applySimpResultToLocalDecl g fvar (← expandLogsExpr ctx factorLogs ty) false
      | return (g, fvar)
    return (g', fv')

private partial def collectLogBases (e : Expr) (acc : Array Expr := #[]) : MetaM (Array Expr) := do
  if acc.size >= 16 then return acc
  let t := e.cleanupAnnotations
  let mut out := acc
  if t.isAppOfArity ``Real.log 1 then
    let b := t.getArg! 0
    if !b.hasLooseBVars && !b.hasMVar then
      if !(← out.anyM fun s => withNewMCtxDepth (isDefEq s b)) then out := out.push b
  match t with
  | .app f a => collectLogBases a (← collectLogBases f out)
  | .lam _ d b _ | .forallE _ d b _ => collectLogBases b (← collectLogBases d out)
  | .letE _ ty v b _ => collectLogBases b (← collectLogBases v (← collectLogBases ty out))
  | _ => return out

private def hasCompositeLogLit (e : Expr) : Bool :=
  (e.find? fun t =>
    let t := t.cleanupAnnotations
    t.isAppOfArity ``Real.log 1 &&
      let a := (t.getArg! 0).cleanupAnnotations
      a.isAppOfArity ``OfNat.ofNat 3 &&
        ((a.getArg! 1).rawNatLit?.bind smallestProperFactor).isSome).isSome

private def addLogSignFacts (g : MVarId) (extraFVars : Array FVarId) : MetaM MVarId :=
  g.withContext do
    let mut bases ← collectLogBases (← instantiateMVars (← g.getType))
    for fv in extraFVars do
      if let some d := (← getLCtx).find? fv then
        bases ← collectLogBases (← instantiateMVars d.type) bases
    let oneExpr ← mkRealLit 1
    let mut gCur := g
    for b in bases do
      let signTacs ← if !b.hasFVar then
        do pure (some #[← `(tactic| norm_num), ← `(tactic| linarith)])
      else do pure (some #[← `(tactic| linarith)])
      let res? ← gCur.withContext do
        if !(← withNewMCtxDepth (isDefEq (← inferType b) (mkConst ``Real))) then return none
        if let some hGt ← tryProveSide (← mkRealLT oneExpr b) signTacs then
          return some (mkApp2 (mkConst ``Real.log_pos) b hGt)
        if let some hGe ← tryProveSide (← mkRealLE oneExpr b) signTacs then
          return some (mkApp2 (mkConst ``Real.log_nonneg) b hGe)
        return none
      if let some pf := res? then
        let (_, gNext) ← (← gCur.assert (← mkFreshUserName `hlog_sign)
          (← gCur.withContext (inferType pf)) pf).intro1P
        gCur := gNext
    return gCur

private def dsimpDefsAt (defIds : Array Ident) (g : MVarId) (hyp? : Option Name := none) :
    MetaM MVarId := do
  let mut gCur := g
  for id in defIds do
    let stx ← match hyp? with
      | none => `(tactic| try dsimp only [$id:ident])
      | some n => `(tactic| try dsimp only [$id:ident] at $(mkIdent n):ident)
    gCur := (← runSingleMeta gCur stx).getD gCur
  return gCur

private def elaborateHints (hints : Array (TSyntax `term)) (g : MVarId) :
    TacticM (Array Ident × Array (TSyntax `term × Expr × Expr)) :=
  g.withContext do
    let mut defIds : Array Ident := #[]
    let mut termHints : Array (TSyntax `term × Expr × Expr) := #[]
    for hStx in hints do
      let isDef ← if !hStx.raw.isIdent then pure false else
        let id := hStx.raw.getId
        match (← getLCtx).findFromUserName? id with
        | some ldecl => pure ldecl.isLet
        | none =>
          try match (← getEnv).find? (← resolveGlobalConstNoOverloadCore id) with
            | some ci => pure !(← isProp ci.type)
            | none => pure false
          catch _ => pure false
      if isDef then defIds := defIds.push (mkIdent hStx.raw.getId)
      else
        let pf ← withoutRecover <| Term.withoutErrToSorry do
          let e ← elabTerm hStx none (mayPostpone := false)
          Term.synthesizeSyntheticMVarsNoPostponing
          instantiateMVars e
        let ty ← instantiateMVars (← inferType pf)
        if pf.hasMVar || ty.hasMVar then
          throwErrorAt hStx "real_log: hint contains unresolved metavariables"
        termHints := termHints.push (hStx, pf, ty)
    return (defIds, termHints)

private def processHints (ctx : Simp.Context) (factorLogs liftLogHints : Bool)
    (defIds : Array Ident) (termHints : Array (TSyntax `term × Expr × Expr)) (g : MVarId) :
    TacticM (MVarId × Array FVarId × Array FVarId) := do
  let mut gCur ← dsimpDefsAt defIds g
  let mut directAdded : Array FVarId := #[]
  let mut liftAdded : Array FVarId := #[]
  for (hStx, pf, ty) in termHints do
    let (gNext, dFVs, lFVs) ← gCur.withContext do
      let hintName ← mkFreshUserName `hlog_hint
      let (fv, g1) ← (← gCur.assert hintName ty pf).intro1P
      let g1 ← dsimpDefsAt defIds g1 (some hintName)
      let findHint (gM : MVarId) (fb : FVarId) : MetaM FVarId :=
        gM.withContext do return (((← getLCtx).findFromUserName? hintName).map (·.fvarId)).getD fb
      let fv ← findHint g1 fv
      let tyPre ← g1.withContext do instantiateMVars (← fv.getType)
      let g1 ← if hasCast tyPre then
        pure ((← runSingleMeta g1
          (← `(tactic| try push_cast at $(mkIdent hintName):ident))).getD g1)
      else pure g1
      let fv ← findHint g1 fv
      let ty1 ← g1.withContext do instantiateMVars (← fv.getType)
      let mut gTmp := g1
      let mut outDirect : Array FVarId := #[]
      let mut outLift : Array FVarId := #[]
      let some _ ← gTmp.withContext (parseRealRel? ty1)
        | throwErrorAt hStx
            "real_log: expected hint to be an equality or inequality on ℝ, got{indentExpr ty1}"
      let hasLog := hasLogConst ty1
      let mut fvMain := fv
      if hasLog then
        let (g2, fv') ← expandLogsAtFVar ctx factorLogs gTmp fv
        gTmp := g2; fvMain := fv'
      outDirect := outDirect.push fvMain
      let some (rk, l, r) ← gTmp.withContext do
          parseRealRel? (← instantiateMVars (← fvMain.getType))
        | throwErrorAt hStx "real_log: hint failed canonical ℝ relation check after expansion"
      let isRawLog := l.cleanupAnnotations.isAppOfArity ``Real.log 1 ||
        r.cleanupAnnotations.isAppOfArity ``Real.log 1
      let mut didLift := false
      if !hasTopLog ty1 || liftLogHints || (rk == .eq && !isRawLog) then
        let logPf? ← gTmp.withContext do
          let ltZ := mkApp3 (mkConst ``LT.lt [Level.zero]) (mkConst ``Real) (← canonLT)
            (← mkRealLit 0)
          match rk with
          | .eq =>
            let rPos? ← if let some hl ← provePos l then
              pure (some (← mkEqMP (← mkCongrArg ltZ (mkFVar fvMain)) hl)) else pure none
            return some (← mkAppM ``congrArg #[mkConst ``Real.log, mkFVar fvMain], rPos?)
          | .le | .lt =>
            let some hl ← provePos l | return none
            let logNm := if rk == .le then ``Real.log_le_log else ``Real.log_lt_log
            let posNm := if rk == .le then ``lt_of_lt_of_le else ``lt_trans
            let rPos ← mkAppOptM posNm #[some (mkConst ``Real), some (← canonPreorder),
              some (← mkRealLit 0), some l, some r, some hl, some (mkFVar fvMain)]
            return some (mkApp4 (mkConst logNm) l r hl (mkFVar fvMain), some rPos)
        if let some (logPf, rPos?) := logPf? then
          didLift := true
          if let some rPos := rPos? then
            let (_, gPos) ← (← gTmp.assert (← mkFreshUserName `hlog_rpos)
              (← gTmp.withContext (inferType rPos)) rPos).intro1P
            gTmp := gPos
          let (fvLog, g2) ← (← gTmp.assert (← mkFreshUserName `hlog_img)
            (← gTmp.withContext (inferType logPf)) logPf).intro1P
          let (g3, fvLog') ← expandLogsAtFVar ctx factorLogs g2 fvLog
          gTmp := g3; outDirect := outDirect.push fvLog'; outLift := outLift.push fvLog'
      if !didLift || hasLog then outLift := outLift.push fvMain
      return (gTmp, outDirect, outLift)
    gCur := gNext; directAdded := directAdded ++ dFVs; liftAdded := liftAdded ++ lFVs
  return (gCur, directAdded, liftAdded)

private def getFVarNames (g : MVarId) (fvs : Array FVarId) : MetaM (Array Name) :=
  g.withContext do
    let lctx ← getLCtx
    return fvs.filterMap fun fv => (lctx.find? fv).map (·.userName)

private def tryTacticAtNames (pred : Expr → Bool) (mkGoalTac? : Option (MetaM (TSyntax `tactic)))
    (mkHypTac : Ident → MetaM (TSyntax `tactic)) (g : MVarId) (names : Array Name) :
    MetaM MVarId := do
  let mut gCur := g
  if let some mkGoalTac := mkGoalTac? then
    if ← gCur.withContext do return pred (← instantiateMVars (← gCur.getType)) then
      gCur := (← runSingleMeta gCur (← mkGoalTac)).getD gCur
  for n in names do
    let need ← gCur.withContext do
      return ((← getLCtx).findFromUserName? n).any fun d => pred d.type
    if need then gCur := (← runSingleMeta gCur (← mkHypTac (mkIdent n))).getD gCur
  return gCur

private def tryPushCastAt := tryTacticAtNames hasCast (some `(tactic| try push_cast))
  (fun n => `(tactic| try push_cast at $n:ident))
private def tryRingNfAt := tryTacticAtNames (fun _ => true) (some `(tactic| try ring_nf))
  (fun n => `(tactic| try ring_nf at $n:ident))
private def tryFieldSimpHyps := tryTacticAtNames hasDivInv none
  (fun n => `(tactic| try field_simp at $n:ident))

private def anyInGoalAndNames (pred : Expr → Bool) (g : MVarId) (names : Array Name) :
    MetaM Bool :=
  g.withContext do
    if pred (← instantiateMVars (← g.getType)) then return true
    for n in names do
      if let some d := (← getLCtx).findFromUserName? n then
        if pred (← instantiateMVars d.type) then return true
    return false

private def tryCloseFast (rk : RelKind) (names : Array Name) (g : MVarId) : MetaM Bool := do
  if rk == .eq then
    if ← closesMeta g (← `(tactic| ring)) then return true
  if ← closesMeta g (← `(tactic| linarith)) then return true
  if ← anyInGoalAndNames hasDivInv g names then
    if ← tryMeta do
        closesMeta (← tryFieldSimpHyps g names)
          (← `(tactic| ((try field_simp); all_goals linarith))) then return true
  return false

private def tryCloseNlin (names : Array Name) (g : MVarId) : MetaM Bool := do
  if ← tryMeta (do closesMeta (← tryRingNfAt g names) (← `(tactic| nlinarith))) then return true
  if ← closesMeta g (← `(tactic| nlinarith)) then return true
  if ← anyInGoalAndNames hasDivInv g names then
    return ← tryMeta do
      closesMeta (← tryFieldSimpHyps g names)
        (← `(tactic| ((try field_simp); all_goals nlinarith)))
  return false

private def finishPrepared (ctx : Simp.Context) (factorLogs : Bool) (added : Array FVarId)
    (g : MVarId) : TacticM (MVarId × Array Name × Bool) := do
  let g1 ← expandLogsAtTarget ctx factorLogs g
  let names ← getFVarNames g1 added
  let comp ← anyInGoalAndNames hasCompositeLogLit g1 names
  return (← tryPushCastAt g1 names, names, comp)

private def pushCastGoal (g : MVarId) : MetaM MVarId := do
  if ← g.withContext do return hasCast (← instantiateMVars (← g.getType)) then
    return (← runSingleMeta g (← `(tactic| try push_cast))).getD g
  return g

private def prepareLift? (ctx : Simp.Context) (factorLogs : Bool) (added : Array FVarId)
    (g0 : MVarId) : TacticM (Option (RelKind × MVarId × Array Name × Bool)) := do
  let g0 ← pushCastGoal g0
  let some (rk', l, r) ← g0.withContext do parseRealRel? (← instantiateMVars (← g0.getType))
    | return none
  if l.cleanupAnnotations.isAppOfArity ``Real.log 1 ||
      r.cleanupAnnotations.isAppOfArity ``Real.log 1 then return none
  let some hl ← g0.withContext (provePos l) | return none
  let some hr ← g0.withContext (provePos r) | return none
  let some gLog ← g0.withContext do
    let bridgePf ← match rk' with
      | .eq => mkAppOptM ``Real.log_injOn_pos #[some l, some hl, some r, some hr]
      | .le =>
        mkAppM ``Iff.mp #[← mkAppOptM ``Real.log_le_log_iff #[some l, some r, some hl, some hr]]
      | .lt =>
        mkAppM ``Iff.mp #[← mkAppOptM ``Real.log_lt_log_iff #[some l, some r, some hl, some hr]]
    let logL := mkApp (mkConst ``Real.log) l; let logR := mkApp (mkConst ``Real.log) r
    let logTy ← match rk' with
      | .eq => mkEq logL logR | .le => mkRealLE logL logR | .lt => mkRealLT logL logR
    let mLog ← mkFreshExprSyntheticOpaqueMVar logTy
    if !(← assignChecked g0 (mkApp bridgePf mLog) (allowMVar := true)) then return none
    return some mLog.mvarId!
    | return none
  let (g2, names, comp) ← finishPrepared ctx factorLogs added gLog
  return some (rk', g2, names, comp)

private def trySolveWith (ctx : Simp.Context) (factorLogs allowNlin : Bool)
    (defIds : Array Ident) (termHints : Array (TSyntax `term × Expr × Expr)) (g : MVarId) :
    TacticM (Bool × Bool) := do
  let gTy0 ← g.withContext do instantiateMVars (← g.getType)
  let liftLogHints := hasNestedLog gTy0 || (hasLogConst gTy0 && !hasTopLog gTy0)
  let (g0, directAdded, liftAdded) ← processHints ctx factorLogs liftLogHints defIds termHints g
  let g0Ty ← g0.withContext do instantiateMVars (← g0.getType)
  let some (rk, l0, r0) ← g0.withContext (parseRealRel? g0Ty) | return (false, false)
  let isLogSide (e : Expr) := e.cleanupAnnotations.isAppOfArity ``Real.log 1
  let tryDirect := hasTopLog g0Ty && (isLogSide l0 || isLogSide r0 || !hasOuterMulOp g0Ty)
  let runPrepared (rkP : RelKind) (g2 : MVarId) (added : Array FVarId) (names : Array Name)
      (comp : Bool) : TacticM Bool := do
    if rkP == .eq then
      if ← tryCloseFast rkP names g2 then return true
    else
      if ← closesMeta g2 (← `(tactic| linarith)) then return true
    let g3 ← if rkP != .eq then addLogSignFacts g2 added else pure g2
    if rkP != .eq then
      if ← tryCloseFast rkP names g3 then return true
    if allowNlin || (!factorLogs && !comp) then return ← tryCloseNlin names g3
    return false
  let s ← saveState
  if tryDirect then
    let (g2, names, comp) ← finishPrepared ctx factorLogs directAdded (← pushCastGoal g0)
    if ← runPrepared rk g2 directAdded names comp then return (true, comp)
    s.restore; return (false, comp)
  else
    match ← prepareLift? ctx factorLogs liftAdded g0 with
    | none => s.restore; return (false, false)
    | some (rk', g2, names, comp) =>
      if ← runPrepared rk' g2 liftAdded names comp then return (true, comp)
      s.restore; return (false, comp)

private def clearMVarPropHyps (g : MVarId) : MetaM MVarId := do
  let toClear ← g.withContext do
    let mut acc : Array FVarId := #[]
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail then continue
      let ty ← instantiateMVars ldecl.type
      if ty.hasExprMVar && (← isProp ty) then acc := acc.push ldecl.fvarId
    return acc
  let mut gCur := g
  for fv in toClear.reverse do
    if let some g' ← (try return some (← gCur.clear fv) catch _ => return none) then gCur := g'
  return gCur

/-- `real_log` / `real_log [h₁, ...]` closes `=`, `≤`, and `<` goals on `ℝ` involving `Real.log`,
`Real.exp`, `Real.rpow`, `Real.sqrt`, powers, products, and quotients by lifting positive relations
and hints into log-space, expanding logarithms while discharging positivity side conditions, and
closing the resulting linear/polynomial real relation. -/
syntax (name := realLog) "real_log" (" [" term,* "]")? : tactic

@[inherit_doc realLog]
elab_rules : tactic
  | `(tactic| real_log $[ [ $[$hs:term],* ] ]?) => withMainContext do
    let goal ← getMainGoal
    let gTy ← instantiateMVars (← goal.getType)
    if gTy.hasExprMVar then
      throwError "real_log: goal contains unresolved metavariables"
    let some _ ← parseRealRel? gTy
      | throwError "real_log: expected an equality or inequality on ℝ, got{indentExpr gTy}"
    let (defIds, termHints) ← elaborateHints (hs.getD #[]) goal
    let pf? ← withNewMCtxDepth do
      let m0 ← mkFreshExprSyntheticOpaqueMVar gTy
      let gIso ← clearMVarPropHyps m0.mvarId!
      let logCtx ← gIso.withContext mkLogSimpCtx
      let s0 ← saveState
      let (ok1, sawComp) ← trySolveWith logCtx false false defIds termHints gIso
      let mut ok := ok1
      if !ok && sawComp then
        s0.restore
        ok := (← trySolveWith logCtx true true defIds termHints gIso).1
      if !ok then return none
      checkProofType m0 gTy
    match pf? with
    | some pf =>
      if !(← assignChecked goal pf) then throwError "real_log: internal proof type mismatch"
      replaceMainGoal []
    | none =>
      throwError "real_log: could not close goal as a positive multiplicative or log relation on ℝ"

end

end Cslib.Tactic.RealLog
