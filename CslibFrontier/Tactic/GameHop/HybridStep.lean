/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Hybrid
public import CslibFrontier.Tactic.GameHop.Common

/-!
# Tactic for hybrid telescoping game hops

Discharges or reduces `q`-step hybrid telescoping bounds on `Game.advantage`,
`(Game.advantage : ℝ)`, `Encryption.advantage`, `Experiment.advantage`, and `Game.succProbability`
goals, supporting `Fin q` sums, `Finset.range q` sums, uniform `q * ε` bounds, and uniformly
sampled hybrid averages (`Game.advantage_hybrid_average`) ([AroraBarak09], Section 9.3).

## Main definitions

* `hybrid_step`: construct and discharge `q`-step hybrid telescoping bounds.

## Main results

* `Cslib.Crypto.Game.advantage_hybrid_le_fin_sum`,
  `Cslib.Crypto.Game.coe_advantage_hybrid_le_fin_sum`: `Fin q`-indexed hybrid telescopes in `ℝ≥0`
  and `ℝ`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Section 9.3.
-/

public section

namespace Cslib.Crypto.Game

open Probability
open scoped NNReal

/-- `Fin q`-indexed hybrid telescope: the advantage between `H 0` and `H q` is at most the sum of
adjacent advantages over `i : Fin q`. -/
theorem advantage_hybrid_le_fin_sum (H : ℕ → Game) (q : ℕ) :
    advantage (H 0) (H q) ≤ ∑ i : Fin q, advantage (H i.val) (H (i.val + 1)) :=
  (advantage_hybrid_le_sum H q).trans_eq
    (Fin.sum_univ_eq_sum_range (fun i => advantage (H i) (H (i + 1))) q).symm

/-- Real-valued `Fin q`-indexed hybrid telescope. -/
theorem coe_advantage_hybrid_le_fin_sum (H : ℕ → Game) (q : ℕ) :
    (advantage (H 0) (H q) : ℝ) ≤ ∑ i : Fin q, (advantage (H i.val) (H (i.val + 1)) : ℝ) := by
  have h := NNReal.coe_le_coe.mpr (advantage_hybrid_le_fin_sum H q)
  simpa only [NNReal.coe_sum] using h

end Cslib.Crypto.Game

namespace Cslib.Tactic.GameHop.HybridStep

open Lean Meta Elab Tactic
open Cslib.Crypto Cslib.Probability
open Cslib.Tactic.GameHop.Common

private inductive BoundShape
  | finSum (q f : Expr) | rangeSum (q f : Expr) | mulConst (q ε : Expr) (swapped : Bool) | other

private meta def evalStep (H idx : Expr) : MetaM (Expr × Expr) := do
  return ((mkApp H idx).headBeta, (mkApp H (← mkAppM ``HAdd.hAdd #[idx, mkNatLit 1])).headBeta)

private meta def mkFinTele (mode : GoalMode) (H q : Expr) : MetaM Expr :=
  match mode with
  | .advNNReal => mkAppM ``Game.advantage_hybrid_le_fin_sum #[H, q]
  | .advReal => mkAppM ``Game.coe_advantage_hybrid_le_fin_sum #[H, q]
  | _ => failure

private meta def mkFinSumLe (mode : GoalMode) (H q stepPrf : Expr) : MetaM Expr := do
  let finQ ← mkAppM ``Fin #[q]
  let univFinQ ← mkAppOptM ``Finset.univ #[some finQ, none]
  let hStepSum ← withLocalDeclD `i finQ fun i => do
    withLocalDeclD `_hi (← mkAppM ``Membership.mem #[univFinQ, i]) fun hmem =>
      mkLambdaFVars #[i, hmem] (mkApp stepPrf i)
  mkAppM ``le_trans #[← mkFinTele mode H q, ← mkAppM ``Finset.sum_le_sum #[hStepSum]]

private meta def mkFinStepTy (mode : GoalMode) (H q : Expr) (mkBound : Expr → Expr)
    (revStep : Bool := false) : MetaM Expr := do
  withLocalDeclD `i (← mkAppM ``Fin #[q]) fun i => do
    let (hi, hi1) ← evalStep H (← mkAppM ``Fin.val #[i])
    let (a, b) := if revStep then (hi1, hi) else (hi, hi1)
    mkForallFVars #[i] (← rebuildGoalProp mode a b (some (mkBound i)))

private meta def assignLeTrans (goal : MVarId) (prf rhs : Expr) : MetaM MVarId := do
  let bM ← mkFreshExprSyntheticOpaqueMVar
    (← mkAppM ``LE.le #[(← inferType prf).getAppArgs[3]!, rhs]) `bound
  goal.assign (← mkAppM ``le_trans #[prf, bM])
  return bM.mvarId!

private meta partial def extractNatCast? (e : Expr) : MetaM (Option Expr) := do
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``Nat.cast 3 then return some c.getAppArgs[2]!
  if c.isAppOfArity ``NNReal.toReal 1 then return ← extractNatCast? c.getAppArgs[0]!
  if c.isAppOfArity ``OfNat.ofNat 3 then
    if let some n := c.getAppArgs[1]!.rawNatLit? then return some (mkNatLit n)
  return none

private meta def classifyBound (B : Expr) : MetaM BoundShape := do
  let c := B.cleanupAnnotations
  if c.isAppOfArity ``Finset.sum 5 then
    let a := c.getAppArgs; let idxTy := (← whnfR a[0]!).cleanupAnnotations
    let s := a[3]!.cleanupAnnotations
    if idxTy.isAppOfArity ``Fin 1 && s.isAppOfArity ``Finset.univ 2 then
      return .finSum idxTy.getAppArgs[0]! a[4]!
    if s.isAppOfArity ``Finset.range 1 then return .rangeSum s.getAppArgs[0]! a[4]!
  if c.isAppOfArity ``HMul.hMul 6 then
    let (a, b) := (c.getAppArgs[4]!, c.getAppArgs[5]!)
    if let some q ← extractNatCast? a then return .mulConst q b false
    if let some q ← extractNatCast? b then return .mulConst q a true
  return .other

private meta partial def findHybridHole? (lhs rhs : Expr) :
    MetaM (Option ((Expr → Expr) × Expr × Bool)) := do
  let (l, r) := (lhs.cleanupAnnotations, rhs.cleanupAnnotations)
  if ← defEqInst l r then return none
  let isZero (e : Expr) : MetaM Bool := do
    if e.isConstOf ``Nat.zero then return true
    return e.isAppOfArity ``OfNat.ofNat 3 && e.getAppArgs[1]!.rawNatLit? == some 0 &&
      (← whnfR e.getAppArgs[0]!).isConstOf ``Nat
  if (← whnfR (← inferType l)).isConstOf ``Nat then
    if ← isZero l then return some (id, r, false)
    if ← isZero r then return some (id, l, true)
    return none
  if l.isApp && r.isApp then
    if ← defEqInst l.appFn! r.appFn! then
      if let some (ctx, q, rev) ← findHybridHole? l.appArg! r.appArg! then
        return some (fun x => mkApp l.appFn! (ctx x), q, rev)
    else if ← defEqInst l.appArg! r.appArg! then
      if let some (ctx, q, rev) ← findHybridHole? l.appFn! r.appFn! then
        return some (fun x => mkApp (ctx x) l.appArg!, q, rev)
  return none

private meta def extractAppHeadAt? (e idx fvar : Expr) : MetaM (Option Expr) := do
  let c := e.cleanupAnnotations
  if c.isApp && !c.appFn!.containsFVar fvar.fvarId! then
    if ← defEqInst c.appArg! idx then return some c.appFn!
  return none

private meta def inferFamilyFromUsing? (uTy : Expr) : MetaM (Option (Expr × Expr)) := do
  let .forallE n dom body bi := (← whnfR uTy).cleanupAnnotations | return none
  let domW := (← whnfR dom).cleanupAnnotations
  if domW.isAppOfArity ``Fin 1 then
    return ← withLocalDecl n bi dom fun i => do
      let some info ← parseGoal? (body.instantiate1 i) | return none
      let iv ← mkAppM ``Fin.val #[i]
      if let some h ← extractAppHeadAt? info.lhs iv i then return some (h, domW.getAppArgs[0]!)
      if let some h ← extractAppHeadAt? info.rhs iv i then return some (h, domW.getAppArgs[0]!)
      return none
  if domW.isConstOf ``Nat then
    return ← withLocalDecl n bi dom fun i => do
      let .forallE _ hltTy b2 _ := (← whnfR (body.instantiate1 i)).cleanupAnnotations | return none
      let hlt := hltTy.cleanupAnnotations
      if hlt.isAppOfArity ``LT.lt 4 && !hlt.getAppArgs[3]!.containsFVar i.fvarId! then
        if ← defEqInst hlt.getAppArgs[2]! i then
          let some info ← parseGoal? b2 | return none
          if let some h ← extractAppHeadAt? info.lhs i i then return some (h, hlt.getAppArgs[3]!)
          if let some h ← extractAppHeadAt? info.rhs i i then return some (h, hlt.getAppArgs[3]!)
      return none
  return none

private meta def inferFamilyFromBound? (B : Expr) : MetaM (Option (Expr × Expr)) := do
  let checkSum (q f : Expr) (isFin : Bool) : MetaM (Option (Expr × Expr)) := do
    let .lam n dom body bi := f.cleanupAnnotations | return none
    withLocalDecl n bi dom fun i => do
      let b := (body.instantiate1 i).cleanupAnnotations
      let adv := if b.isAppOfArity ``NNReal.toReal 1 then b.getAppArgs[0]!.cleanupAnnotations else b
      if !adv.isAppOfArity ``Game.advantage 2 then return none
      let idx ← if isFin then mkAppM ``Fin.val #[i] else pure i
      if let some h ← extractAppHeadAt? adv.getAppArgs[0]! idx i then return some (h, q)
      if let some h ← extractAppHeadAt? adv.getAppArgs[1]! idx i then return some (h, q)
      return none
  match ← classifyBound B with
  | .finSum q f => checkSum q f true | .rangeSum q f => checkSum q f false | _ => return none

private meta def alignEndpoints (goal : MVarId) (info : ParsedGoal) (H0 Hq : Expr) :
    TacticM (MVarId × ParsedGoal × List MVarId) := goal.withContext do
  let closeEq (g : MVarId) : TacticM Bool := g.withContext do
    if ← tryAutoCloseBound g then return true
    let saved ← saveState
    try
      Term.withoutErrToSorry do
        setGoals [g]; evalTactic (← `(tactic| simp only [Game.hybridFamily_zero,
          Game.hybridFamily_self]))
        unless (← getUnsolvedGoals).isEmpty do failure
      return true
    catch _ => saved.restore; return false
  let mut extra : List MVarId := []; let mut hL? : Option Expr := none
  let mut hR? : Option Expr := none
  if !(← defEqInst info.lhs H0) then
    let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq info.lhs H0) `endpoint_start
    if !(← closeEq m.mvarId!) then extra := extra ++ [m.mvarId!]
    hL? := some m
  if !(← defEqInst info.rhs Hq) then
    let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq info.rhs Hq) `endpoint_end
    if !(← closeEq m.mvarId!) then extra := extra ++ [m.mvarId!]
    hR? := some m
  let (g', i') ← replaceGoalSides goal info
    (if hL?.isSome then H0 else info.lhs) (if hR?.isSome then Hq else info.rhs) hL? hR?
  return (g', i', extra)

private meta def tryCloseStepGoalWith (stepGoal : MVarId) (uStx : Syntax) : TacticM Bool :=
  stepGoal.withContext do
    let res? ← runCleanProbe? (fun _ => pure true) do
      let gTy ← instantiateMVars (← stepGoal.getType)
      if let some prf ← tryElabExpected? uStx gTy then stepGoal.assign prf; return ()
      let some (uExpr, uTy) ← tryElabStandalone? uStx | failure
      let (fvars, inner) ← stepGoal.intros
      inner.withContext do
        let some iInfo ← parseGoal? (← instantiateMVars (← inner.getType)) | failure
        let iBound ← iInfo.bound!
        let .forallE _ dom _ _ := (← whnfR uTy).cleanupAnnotations | failure
        let domW := (← whnfR dom).cleanupAnnotations
        let hInst ← match fvars.size with
          | 1 =>
            let iE := mkFVar fvars[0]!
            if domW.isAppOfArity ``Fin 1 then pure (mkApp uExpr iE)
            else if domW.isConstOf ``Nat then
              pure (mkApp2 uExpr (← mkAppM ``Fin.val #[iE]) (← mkAppM ``Fin.isLt #[iE]))
            else failure
          | 2 =>
            let (iE, hiE) := (mkFVar fvars[0]!, mkFVar fvars[1]!)
            if domW.isConstOf ``Nat then pure (mkApp2 uExpr iE hiE)
            else if domW.isAppOfArity ``Fin 1 then pure (mkApp uExpr (← mkAppM ``Fin.mk #[iE, hiE]))
            else failure
          | _ => failure
        let some hInfo ← parseGoal? (← instantiateMVars (← inferType hInst)) | failure
        let direct ← defEqInst hInfo.lhs iInfo.lhs <&&> defEqInst hInfo.rhs iInfo.rhs
        let rev ← if direct then pure false
          else defEqInst hInfo.lhs iInfo.rhs <&&> defEqInst hInfo.rhs iInfo.lhs
        unless direct || rev do failure
        let mut al := hInst; let mut alB ← hInfo.bound!
        if rev then
          let hComm ← mkAppM ``Game.advantage_comm #[iInfo.lhs, iInfo.rhs]
          let hc ← match hInfo.mode with
            | .advReal => mkCongrArg (mkConst ``NNReal.toReal) hComm | .advNNReal => pure hComm
            | _ => failure
          al ← mkAppM ``Eq.trans_le #[hc, al]
        match hInfo.mode, iInfo.mode with
        | .advNNReal, .advReal =>
          let hIff ← mkAppOptM ``NNReal.coe_le_coe
            #[some (← mkAppM ``Game.advantage #[iInfo.lhs, iInfo.rhs]), some alB]
          al ← mkAppM ``Iff.mpr #[hIff, al]; alB := mkApp (mkConst ``NNReal.toReal) alB
        | .advNNReal, .advNNReal | .advReal, .advReal => pure ()
        | _, _ => failure
        if iBound.isMVar then unless ← isDefEq iBound alB do failure
        else unless ← defEqInst alB iBound do failure
        inner.assign al
    return res?.isSome

private meta def tryCloseExactStepGoal (stepGoal : MVarId) : MetaM Bool := do
  let saved ← saveState
  try
    let (_, inner) ← stepGoal.intros
    let ok ← inner.withContext do
      let p := (← instantiateMVars (← inner.getType)).cleanupAnnotations
      if !p.isAppOfArity ``LE.le 4 then return false
      let (lhs, rhs) := (p.getAppArgs[2]!, p.getAppArgs[3]!)
      if ← defEqInst lhs rhs then inner.assign (← mkAppM ``le_refl #[lhs]); return true
      let unwrap (e : Expr) := if e.isAppOfArity ``NNReal.toReal 1 then
        (true, e.getAppArgs[0]!.cleanupAnnotations) else (false, e.cleanupAnnotations)
      let ((r1, lA), (r2, rA)) := (unwrap lhs, unwrap rhs)
      if r1 == r2 && lA.isAppOfArity ``Game.advantage 2 && rA.isAppOfArity ``Game.advantage 2 then
        let (la, ra) := (lA.getAppArgs, rA.getAppArgs)
        if (← defEqInst la[0]! ra[1]!) && (← defEqInst la[1]! ra[0]!) then
          let hc ← mkAppM ``Game.advantage_comm #[la[0]!, la[1]!]
          let hEq ← if r1 then mkCongrArg (mkConst ``NNReal.toReal) hc else pure hc
          inner.assign (← mkAppM ``le_of_eq #[hEq])
          return true
      return false
    if ok then return true
    saved.restore; return false
  catch _ => saved.restore; return false

private meta def tryAutoCloseTrailingBound (boundGoal : MVarId) : TacticM Bool := do
  if ← tryAutoCloseBound boundGoal then return true
  let saved ← saveState
  try
    Term.withoutErrToSorry do
      setGoals [boundGoal]
      evalTactic (← `(tactic|
        first
        | (apply Finset.sum_le_sum; intro _ _; first | exact le_rfl |
            (rw [Game.advantage_comm]; exact le_rfl))
        | ((try simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]);
           first | exact le_rfl | (apply le_of_eq; first | ring1 | (push_cast; ring1)))))
      unless (← getUnsolvedGoals).isEmpty do failure
    return true
  catch _ => saved.restore; return false

private meta def mkUniformHybridPrf (mode : GoalMode) (H q ε stepPrf : Expr) : MetaM Expr := do
  match mode with
  | .advNNReal =>
    let stepNat ← withLocalDeclD `i (mkConst ``Nat) fun i => do
      withLocalDeclD `hi (← mkAppM ``LT.lt #[i, q]) fun hi => do
        mkLambdaFVars #[i, hi] (mkApp stepPrf (← mkAppM ``Fin.mk #[i, hi]))
    mkAppM ``Game.advantage_hybrid_le #[H, q, ε, stepNat]
  | .advReal =>
    let hSum ← mkFinSumLe .advReal H q stepPrf
    let finQ ← mkAppM ``Fin #[q]; let univFinQ ← mkAppOptM ``Finset.univ #[some finQ, none]
    let hConst ← mkAppOptM ``Finset.sum_const
      #[some finQ, some (mkConst ``Real), some univFinQ, none, some ε]
    let smulFn ← withLocalDeclD `k (mkConst ``Nat) fun k => do
      mkLambdaFVars #[k] (← mkAppM ``HSMul.hSMul #[k, ε])
    let hEq ← mkEqTrans (← mkEqTrans hConst (← mkCongrArg smulFn
      (← mkEqTrans (← mkAppOptM ``Finset.card_univ #[some finQ, none])
        (← mkAppM ``Fintype.card_fin #[q])))) (← mkAppM ``nsmul_eq_mul #[q, ε])
    mkAppM ``le_trans #[hSum, ← mkAppM ``le_of_eq #[hEq]]
  | _ => failure

private meta def matchUniformUsingStep? (H q uTy : Expr) (targetMode : GoalMode) :
    MetaM (Option (GoalMode × Expr)) :=
  forallTelescope uTy fun xs uBody => do
    if xs.isEmpty then return none
    let some uInfo ← parseGoal? uBody | return none
    let some uBound := uInfo.bound? | return none
    if xs.any fun x => uBound.containsFVar x.fvarId! then return none
    unless (match uInfo.mode, targetMode with
      | .advNNReal, .advNNReal | .advReal, .advReal | .advNNReal, .advReal => true | _, _ => false)
      do return none
    let checkIdx (idx : Expr) : MetaM Bool := do
      let (hi, hi1) ← evalStep H idx
      return ((← defEqInst uInfo.lhs hi) && (← defEqInst uInfo.rhs hi1)) ||
        ((← defEqInst uInfo.lhs hi1) && (← defEqInst uInfo.rhs hi))
    let ok ← if xs.size == 1 then
        let dw := (← whnfR (← inferType xs[0]!)).cleanupAnnotations
        if dw.isAppOfArity ``Fin 1 then
          if ← defEqInst dw.getAppArgs[0]! q then checkIdx (← mkAppM ``Fin.val #[xs[0]!])
          else pure false
        else pure false
      else if xs.size == 2 then
        let d0 := (← whnfR (← inferType xs[0]!)).cleanupAnnotations
        let d1 := (← whnfR (← inferType xs[1]!)).cleanupAnnotations
        if d0.isConstOf ``Nat && d1.isAppOfArity ``LT.lt 4 then
          if (← defEqInst d1.getAppArgs[2]! xs[0]!) && (← defEqInst d1.getAppArgs[3]! q) then
            checkIdx xs[0]!
          else pure false
        else pure false
      else pure false
    return if ok then some (uInfo.mode, uBound) else none

private meta def tryHybridAverage? (goal : MVarId) (info : ParsedGoal)
    (H? q? : Option Expr) (usingStxs : Array Syntax) (isEqGoal : Bool := false) :
    TacticM (Option (List MVarId)) := goal.withContext do
  let some bound := info.bound? | return none
  let saved ← saveState
  try
    let .mulConst cap advExpr false ← classifyBound bound | return none
    let advInn := if advExpr.isAppOfArity ``NNReal.toReal 1 then
      advExpr.getAppArgs[0]!.cleanupAnnotations else advExpr.cleanupAnnotations
    if !advInn.isAppOfArity ``Game.advantage 2 then return none
    let (H, q, rev) ← match H?, q? with
      | some H, some q =>
        let (H0, Hq) := ((mkApp H (mkNatLit 0)).headBeta, (mkApp H q).headBeta)
        pure (H, q, !(← defEqInst info.lhs H0) &&
          ((← defEqInst info.rhs H0) || (← defEqInst info.lhs Hq)))
      | some H, none =>
        let H0 := (mkApp H (mkNatLit 0)).headBeta
        pure (H, cap, !(← defEqInst info.lhs H0) && (← defEqInst info.rhs H0))
      | _, _ =>
        let some (ctx, q, r) ← findHybridHole? info.lhs info.rhs | return none
        let fam ← withLocalDeclD `i (mkConst ``Nat) fun i => mkLambdaFVars #[i] (ctx i)
        pure (fam, q, r)
    let (H0, Hq) := ((mkApp H (mkNatLit 0)).headBeta, (mkApp H q).headBeta)
    let (curGoal, curInfo, epGoals) ← if isEqGoal then
        let mut g := goal; let mut curL := info.lhs; let mut curR := info.rhs
        if rev then
          let hc ← mkAppM ``Game.advantage_comm #[curL, curR]
          let hc' ← match info.mode with
            | .advReal => mkCongrArg (mkConst ``NNReal.toReal) hc | _ => pure hc
          let lhs' ← match info.mode with
            | .advReal => pure (mkApp (mkConst ``NNReal.toReal)
                (← mkAppM ``Game.advantage #[curR, curL]))
            | _ => mkAppM ``Game.advantage #[curR, curL]
          let g' ← mkFreshExprSyntheticOpaqueMVar (← mkEq lhs' bound) (← g.getTag)
          g.assign (← mkEqTrans hc' g'); g := g'.mvarId!; curL := info.rhs; curR := info.lhs
        if !(← defEqInst curL H0) || !(← defEqInst curR Hq) then saved.restore; return none
        pure (g, { info with lhs := curL, rhs := curR }, ([] : List MVarId))
      else
        let (g1, i1) ← if rev then flipGoal goal info else pure (goal, info)
        alignEndpoints g1 i1 H0 Hq
    curGoal.withContext do
      let hleTy ← mkAppM ``LE.le #[q, cap]
      let hleM ← mkFreshExprSyntheticOpaqueMVar hleTy `hle
      let mut openGoals := epGoals; let mut hleClosed := false
      if ← defEqInst q cap then hleM.mvarId!.assign (← mkAppM ``le_refl #[q]); hleClosed := true
      else for uStx in usingStxs do
        if let some prf ← tryElabExpected? uStx hleTy then
          hleM.mvarId!.assign prf; hleClosed := true; break
      unless hleClosed do openGoals := openGoals ++ [hleM.mvarId!]
      let hAvg ← mkAppM ``Game.advantage_hybrid_average #[H, q, cap, hleM]
      let hAvgE ← match curInfo.mode with
        | .advReal => mkCongrArg (mkConst ``NNReal.toReal) hAvg
        | .advNNReal => pure hAvg | _ => failure
      let mkFinal (hEq : Expr) := if isEqGoal then pure hEq else mkAppM ``le_of_eq #[hEq]
      let hGoal ← mkFinal hAvgE
      let hGoalTy ← instantiateMVars (← inferType hGoal)
      if (← withNewMCtxDepth (isDefEq hGoalTy (← curGoal.getType))) &&
          (← isDefEq hGoalTy (← curGoal.getType)) then
        curGoal.assign hGoal; return some openGoals
      let avgRhs := (← inferType hAvgE).getAppArgs[2]!
      let eqM ← mkFreshExprSyntheticOpaqueMVar (← mkEq avgRhs (← curInfo.bound!))
      let savedEq ← saveState
      let ok ← try
        Term.withoutErrToSorry do
          setGoals [eqM.mvarId!]
          evalTactic (← `(tactic|
            simp only [NNReal.coe_mul, NNReal.coe_natCast, Fin.isLt, ↓reduceIte]))
          unless (← getUnsolvedGoals).isEmpty do failure
        pure true
      catch _ => savedEq.restore; pure false
      if ok then curGoal.assign (← mkFinal (← mkEqTrans hAvgE eqM)); return some openGoals
      saved.restore; return none
  catch _ => saved.restore; return none

/-- Optional hybrid family `H` and optional step count `q` (written `H` or `H, q`). -/
syntax hybridStepSpec := term ("," term)?

/-- Construct and discharge a `q`-step hybrid telescoping bound on a `Game.advantage`,
`(Game.advantage : ℝ)`, `Encryption.advantage`, `Experiment.advantage`, or `Game.succProbability`
goal ([AroraBarak09], Section 9.3). -/
syntax (name := hybridStep) "hybrid_step" (ppSpace colGt hybridStepSpec)? : tactic

@[tactic_alt hybridStep]
syntax (name := hybridStepUsing) "hybrid_step" (ppSpace colGt hybridStepSpec)?
  " using " gameHopUsingArg : tactic

private meta def runHybridStep (spec? : Option (TSyntax ``hybridStepSpec))
    (usingStx? : Option (TSyntax ``gameHopUsingArg)) : TacticM Unit := withMainContext do
  let origGoals ← getUnsolvedGoals; let mainGoal ← getMainGoal
  let (hStx?, qStx?) ← match spec? with
    | none => pure (none, none)
    | some stx => match stx with
      | `(hybridStepSpec| $h:term , $q:term) => pure (some h.raw, some q.raw)
      | `(hybridStepSpec| $h:term) => pure (some h.raw, none)
      | _ => throwUnsupportedSyntax
  let usingStxs ← extractUsingArray usingStx?
  let elabHQ : TacticM (Option Expr × Option Expr) := do
    let H? ← match hStx? with
      | some s =>
        let e ← Term.elabTermEnsuringType s (some (← mkArrow (mkConst ``Nat) (mkConst ``Game)))
        Term.synthesizeSyntheticMVarsNoPostponing; pure (some (← instantiateMVars e))
      | none => pure none
    let q? ← match qStx? with
      | some s =>
        let e ← Term.elabTermEnsuringType s (some (mkConst ``Nat))
        Term.synthesizeSyntheticMVarsNoPostponing; pure (some (← instantiateMVars e))
      | none => pure none
    return (H?, q?)
  -- Support exact `Game.advantage L R = cap * Game.advantage ...` goals directly.
  let origTy ← instantiateMVars (← mainGoal.getType); let unfolded ← expandGameAbbrevs origTy
  if let some (_, eqL, eqR) := unfolded.cleanupAnnotations.eq? then
    let eqInfo? : Option ParsedGoal :=
      if eqL.isAppOfArity ``Game.advantage 2 then
        let a := eqL.getAppArgs
        some { mode := .advNNReal, lhs := a[0]!, rhs := a[1]!, bound? := some eqR }
      else if eqL.isAppOfArity ``NNReal.toReal 1 &&
          eqL.getAppArgs[0]!.cleanupAnnotations.isAppOfArity ``Game.advantage 2 then
        let a := eqL.getAppArgs[0]!.cleanupAnnotations.getAppArgs
        some { mode := .advReal, lhs := a[0]!, rhs := a[1]!, bound? := some eqR }
      else none
    if let some eqInfo := eqInfo? then
      let gEq ← if unfolded != origTy then mainGoal.replaceTargetDefEq unfolded else pure mainGoal
      let (H?, q?) ← elabHQ
      if let some avgG ← tryHybridAverage? gEq eqInfo H? q? usingStxs (isEqGoal := true) then
        setGoals (avgG ++ origGoals.drop 1); return
  let (curGoal0, info0) ← prepareGoal "hybrid_step" mainGoal (allowCloseTo := false)
  curGoal0.withContext do
    let bound0 ← info0.bound!
    let (H0?, q0?) ← elabHQ
    let mut H? := H0?; let mut q? := q0?
    if let some avgG ← tryHybridAverage? curGoal0 info0 H? q? usingStxs then
      setGoals (avgG ++ origGoals.drop 1); return
    let mut wantFlip := false
    if let some (ctx, eq, eRev) ← findHybridHole? info0.lhs info0.rhs then
      let eH ← withLocalDeclD `i (mkConst ``Nat) fun i => mkLambdaFVars #[i] (ctx i)
      if H?.isNone then H? := some eH; wantFlip := eRev
      if q?.isNone then q? := some eq
    if H?.isNone || q?.isNone then
      if let some (bH, bq) ← inferFamilyFromBound? bound0 then
        if H?.isNone then H? := some bH
        if q?.isNone then q? := some bq
    if H?.isNone || q?.isNone then
      for uStx in usingStxs do
        if let some (_, uTy) ← tryElabStandalone? uStx then
          if let some (uH, uq) ← inferFamilyFromUsing? uTy then
            if H?.isNone then H? := some uH
            if q?.isNone then q? := some uq
    if q?.isNone then
      match ← classifyBound bound0 with
      | .finSum q _ | .rangeSum q _ | .mulConst q _ _ => q? := some q | .other => pure ()
    if let (some H, none) := (H?, q?) then
      for (target, rev) in [(info0.rhs, false), (info0.lhs, true)] do
        if q?.isSome then break
        let qM ← mkFreshExprMVar (mkConst ``Nat)
        if ← withReducibleAndInstances (isDefEq (mkApp H qM).headBeta target) then
          let qI ← instantiateMVars qM
          if !qI.hasExprMVar then q? := some qI; wantFlip := rev
    let some H := H?
      | throwError "hybrid_step: could not infer hybrid family `H`; supply it via `hybrid_step H`"
    let some q := q?
      | throwError "hybrid_step: could not infer step count `q`; supply it via `hybrid_step H, q`"
    let (H0, Hq) := ((mkApp H (mkNatLit 0)).headBeta, (mkApp H q).headBeta)
    if !wantFlip && !(← defEqInst info0.lhs H0) && (← defEqInst info0.rhs H0) then wantFlip := true
    let (curGoal1, info1) ← if wantFlip then flipGoal curGoal0 info0 else pure (curGoal0, info0)
    let (curGoal2, info2, epGoals) ← alignEndpoints curGoal1 info1 H0 Hq
    curGoal2.withContext do
      let bound2 ← info2.bound!
      let mut stepGoals : List MVarId := []
      let mut trailingBound? : Option MVarId := none
      let mut usedUsingIdx? : Option Nat := none
      match ← classifyBound bound2 with
      | .finSum qB fB =>
        unless ← defEqInst qB q do
          throwError "hybrid_step: sum upper bound index `{qB}` does not match step count `{q}`"
        let stepM ← mkFreshExprSyntheticOpaqueMVar
          (← mkFinStepTy info2.mode H q fun i => fB.beta #[i]) `hstep
        curGoal2.assign (← mkFinSumLe info2.mode H q stepM)
        if !(← tryCloseExactStepGoal stepM.mvarId!) then stepGoals := [stepM.mvarId!]
      | .rangeSum qB fB =>
        unless ← defEqInst qB q do
          throwError "hybrid_step: range upper bound `{qB}` does not match step count `{q}`"
        let hTele ← match info2.mode with
          | .advNNReal => mkAppM ``Game.advantage_hybrid_le_sum #[H, q]
          | .advReal =>
            let h0 ← mkAppM ``Game.advantage_hybrid_le_sum #[H, q]
            let ha := (← inferType h0).getAppArgs
            let hCoe ← mkAppM ``Iff.mpr #[← mkAppOptM ``NNReal.coe_le_coe
              #[some ha[2]!, some ha[3]!], h0]
            let fn ← withLocalDeclD `i (mkConst ``Nat) fun i => do
              let (hi, hi1) ← evalStep H i
              mkLambdaFVars #[i] (← mkAppM ``Game.advantage #[hi, hi1])
            mkAppM ``le_trans #[hCoe, ← mkAppM ``le_of_eq
              #[← mkAppM ``NNReal.coe_sum #[← mkAppM ``Finset.range #[q], fn]]]
          | _ => failure
        let stepTy ← withLocalDeclD `i (mkConst ``Nat) fun i => do
          withLocalDeclD `hi (← mkAppM ``LT.lt #[i, q]) fun hi => do
            let (hiE, hi1E) ← evalStep H i
            mkForallFVars #[i, hi] (← rebuildGoalProp info2.mode hiE hi1E (some (fB.beta #[i])))
        let stepM ← mkFreshExprSyntheticOpaqueMVar stepTy `hstep
        let hStepSum ← withLocalDeclD `i (mkConst ``Nat) fun i => do
          let memTy ← mkAppM ``Membership.mem #[← mkAppM ``Finset.range #[q], i]
          withLocalDeclD `hi memTy fun hm => do
            mkLambdaFVars #[i, hm] (mkApp2 stepM i
              (← mkAppM ``Iff.mp #[← mkAppOptM ``Finset.mem_range #[some q, some i], hm]))
        curGoal2.assign (← mkAppM ``le_trans #[hTele, ← mkAppM ``Finset.sum_le_sum #[hStepSum]])
        if !(← tryCloseExactStepGoal stepM.mvarId!) then stepGoals := [stepM.mvarId!]
      | .mulConst qB εB swapped =>
        if ← defEqInst qB q then
          let stepM ← mkFreshExprSyntheticOpaqueMVar
            (← mkFinStepTy info2.mode H q fun _ => εB) `hstep
          let prf ← mkUniformHybridPrf info2.mode H q εB stepM
          let concl ← inferType prf
          if !swapped && (← withNewMCtxDepth (isDefEq concl (← curGoal2.getType))) &&
              (← isDefEq concl (← curGoal2.getType)) then
            curGoal2.assign prf; stepGoals := [stepM.mvarId!]
          else
            trailingBound? := some (← assignLeTrans curGoal2 prf bound2)
            stepGoals := [stepM.mvarId!]
        else trailingBound? := some (← assignLeTrans curGoal2 (← mkFinTele info2.mode H q) bound2)
      | .other =>
        -- Iterate ALL `usingStxs` so reversed `using [hB, hstep]` recognizes `hstep`.
        let mut usedUsing := false; let finQ ← mkAppM ``Fin #[q]
        let fTy ← mkArrow finQ (match info2.mode with
          | .advNNReal => mkConst ``NNReal | _ => mkConst ``Real)
        for uIdx in [0:usingStxs.size] do
          if usedUsing then break
          for revStep in [false, true] do
            if usedUsing then break
            let probe? ← runCleanProbe?
              (fun (p, fV) => pure (!p.hasSorry && !fV.hasSorry && !fV.hasExprMVar)) do
                let fM ← mkFreshExprMVar fTy
                let sTy ← mkFinStepTy info2.mode H q (mkApp fM) revStep
                let v ← Term.elabTermEnsuringType usingStxs[uIdx]! (some sTy)
                Term.synthesizeSyntheticMVarsNoPostponing
                return (← instantiateMVars v, ← instantiateMVars fM)
            if let some (stepPrf0, fVal) := probe? then
              let stepPrf ← if !revStep then pure stepPrf0 else
                withLocalDeclD `i finQ fun iV => do
                  let (hi, hi1) ← evalStep H (← mkAppM ``Fin.val #[iV])
                  let hc ← mkAppM ``Game.advantage_comm #[hi, hi1]
                  let hc' ← match info2.mode with
                    | .advReal => mkCongrArg (mkConst ``NNReal.toReal) hc | _ => pure hc
                  mkLambdaFVars #[iV] (← mkAppM ``Eq.trans_le #[hc', mkApp stepPrf0 iV])
              let prf ← match fVal.cleanupAnnotations with
                | .lam _ _ body _ =>
                  if !body.hasLooseBVars then mkUniformHybridPrf info2.mode H q body stepPrf
                  else mkFinSumLe info2.mode H q stepPrf
                | _ => mkFinSumLe info2.mode H q stepPrf
              trailingBound? := some (← assignLeTrans curGoal2 prf bound2)
              usedUsing := true; usedUsingIdx? := some uIdx
        -- Fallback for `∀ i < q` / coerced uniform step bounds with validated endpoints & mode.
        for uIdx in [0:usingStxs.size] do
          if usedUsing then break
          if let some (_, uTy) ← tryElabStandalone? usingStxs[uIdx]! then
            if let some (uMode, uBound) ← matchUniformUsingStep? H q uTy info2.mode then
              let εE := match uMode, info2.mode with
                | .advNNReal, .advReal => mkApp (mkConst ``NNReal.toReal) uBound | _, _ => uBound
              let stepM ← mkFreshExprSyntheticOpaqueMVar
                (← mkFinStepTy info2.mode H q fun _ => εE) `hstep
              trailingBound? := some (← assignLeTrans curGoal2
                (← mkUniformHybridPrf info2.mode H q εE stepM) bound2)
              stepGoals := [stepM.mvarId!]; usedUsing := true
        unless usedUsing do
          trailingBound? := some (← assignLeTrans curGoal2 (← mkFinTele info2.mode H q) bound2)
      let mut remSteps : List MVarId := []
      for sg in stepGoals do
        let mut closed := false
        for uStx in usingStxs do
          if ← tryCloseStepGoalWith sg uStx then closed := true; break
        if !closed then
          remSteps := remSteps ++ [← sg.replaceTargetDefEq (← instantiateMVars (← sg.getType))]
      let mut finalGoals := epGoals ++ remSteps
      if let some bG := trailingBound? then
        let mut bClosed ← tryAutoCloseTrailingBound bG
        if !bClosed then
          for idx in [0:usingStxs.size] do
            if usedUsingIdx? == some idx then continue
            if let some prf ← tryElabExpected? usingStxs[idx]!
                (← instantiateMVars (← bG.getType)) then
              bG.assign prf; bClosed := true; break
        if !bClosed then
          finalGoals := finalGoals ++ [← bG.replaceTargetDefEq (← instantiateMVars (← bG.getType))]
      setGoals (finalGoals ++ origGoals.drop 1)

elab_rules : tactic
  | `(tactic| hybrid_step $[$spec?]?) => runHybridStep spec? none
  | `(tactic| hybrid_step $[$spec?]? using $uStx) => runHybridStep spec? (some uStx)

end Cslib.Tactic.GameHop.HybridStep

end
