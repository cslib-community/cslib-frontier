/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Derivative
public meta import Lean.Elab.Tactic.Omega
public meta import CslibFrontier.Tactic.PolyDegreeUtil

/-!
# Structural upper bounds on `Polynomial.natDegree` and `Polynomial.degree`

Provides the `nat_degree` tactic for univariate `Polynomial.natDegree` and `Polynomial.degree`
upper-bound goals.

## Main definitions

* `nat_degree`: reduce a univariate `Polynomial.natDegree` or `Polynomial.degree` upper-bound goal.
-/

public section

namespace Cslib.Tactic.NatDegree

/-- Internal tactic bridge lemma deriving `p.natDegree ≤ n - 1` from
`p.degree < (n : WithBot ℕ)`. -/
protected theorem natDegree_le_pred_of_degree_lt {R : Type*} [Semiring R]
    {p : Polynomial R} {n : ℕ} (h : p.degree < (n : WithBot ℕ)) :
    p.natDegree ≤ n - 1 :=
  (Polynomial.natDegree_le_iff_coeff_eq_zero).2 fun m hm =>
    (Polynomial.degree_lt_iff_coeff_zero p n).1 h m (Nat.le_of_pred_lt hm)

end Cslib.Tactic.NatDegree

end

public meta section

namespace Cslib.Tactic.NatDegree

open Lean Meta Elab Tactic Polynomial
open PolyDegreeUtil

private def app2 (c : Name) (a b : Expr) : MetaM Expr := mkAppM c #[a, b]
private def mkMVar (ty : Expr) : MetaM Expr := mkFreshExprSyntheticOpaqueMVar ty
private def mkNd (R inst p : Expr) : MetaM Expr :=
  mkAppOptM ``Polynomial.natDegree #[some R, some inst, some p]

private def degInfo? (isNat : Bool) (e : Expr) : Option (Expr × Expr × Expr) :=
  match_expr e.consumeMData with
  | Polynomial.natDegree R inst p => if isNat then some (R, inst, p.consumeMData) else none
  | Polynomial.degree R inst p => if !isNat then some (R, inst, p.consumeMData) else none
  | _ => none

private def polyDegArg? (e : Expr) : Option Expr :=
  (degInfo? true e <|> degInfo? false e).map (·.2.2)

private def withBotNat? (e : Expr) : MetaM (Option Expr) := do
  let some n := (match_expr e.consumeMData with
    | WithBot.some _ n => some n | Nat.cast _ _ n => some n | _ => none) | return none
  if !(← withNewMCtxDepth (isDefEq (← inferType n) (mkConst ``Nat))) then return none
  let coe ← mkAppOptM ``WithBot.some #[some (mkConst ``Nat), some n]
  return if ← withNewMCtxDepth (isDefEq coe e) then some n else none

/-- Find a local hypothesis proving `p.natDegree ≤ b` (`natDegree` `≤`/`=`/`<` or `degree <`,
direct or quantified) whose RHS is not another polynomial degree, returning `(b, pf, fromWB)`. -/
private def lookupLocalBound? (p : Expr) (avoid : Array Expr) :
    MetaM (Option (Expr × Expr × Bool)) := do
  if ← inAtoms avoid p then return none
  let lctx ← getLCtx
  let extract (b : Expr) : MetaM (Expr × Expr × (Expr → MetaM Expr) × Bool) := do
    if let some (_, l, r) := b.le? then
      let some (_, _, q) := degInfo? true l | failure
      return (q, r, pure, false)
    if let some (_, l, r) := b.eq? then
      let some (_, _, q) := degInfo? true l | failure
      return (q, r, fun pf => mkAppM ``le_of_eq #[pf], false)
    if let some (_, l, r) := b.lt? then
      if let some (_, _, q) := degInfo? true l then
        return (q, ← app2 ``HSub.hSub r (mkNatLit 1),
          fun pf => mkAppM ``Nat.le_sub_one_of_lt #[pf], false)
      if let some (_, _, q) := degInfo? false l then
        let some n ← withBotNat? r | failure
        return (q, ← app2 ``HSub.hSub n (mkNatLit 1),
          fun pf => mkAppM ``NatDegree.natDegree_le_pred_of_degree_lt #[pf], true)
    failure
  for decl? in lctx.decls.toArray.reverse do
    let some d := decl? | continue
    if d.isImplementationDetail || d.isAuxDecl then continue
    if let some res ← observing? (withNewMCtxDepth do
      let (mvs, _, body) ← forallMetaTelescopeReducing (← instantiateMVars d.type)
      let (q, rhs, wrap, fromWB) ← extract body.consumeMData
      guard (← withTransparency .reducible (isDefEq q p))
      dischargeBoundMVars lctx mvs (allowTypeclasses := false)
      let rhs' ← instantiateMVars rhs
      let pf ← instantiateMVars (← wrap (mkAppN d.toExpr mvs))
      guard (!rhs'.hasMVar && !pf.hasMVar && (polyDegArg? rhs').isNone)
      return (rhs', pf, fromWB)) then return some res
  return none

/-- Peel `-a`, `c • a`, or `map f a`, returning `(inner, leComb, ltComb, stepProof)`. -/
private def peelUnary? (p : Expr) : MetaM (Option (Expr × Name × Name × Expr)) := do
  match_expr p with
  | Neg.neg _ _ a =>
    return some (a, ``le_of_eq_of_le, ``lt_of_eq_of_lt, ← mkAppM ``Polynomial.natDegree_neg #[a])
  | HSMul.hSMul _ _ _ _ c a =>
    observing? do
      let pf ← mkAppOptM ``Polynomial.natDegree_smul_le #[none, none, none, none, some c, some a]
      let some (_, lhs, _) := (← inferType pf).le? | failure
      let some (_, _, p') := degInfo? true lhs | failure
      guard (← withNewMCtxDepth (isDefEq p' p))
      return (a, ``le_trans, ``lt_of_le_of_lt, pf)
  | Polynomial.map _ _ _ _ f a =>
    let pf ← mkAppOptM ``Polynomial.natDegree_map_le #[none, none, none, none, some f, some a]
    return some (a, ``le_trans, ``lt_of_le_of_lt, pf)
  | _ => return none

/-- Synthesize `(bound, proof, changed)` with `proof : p.natDegree ≤ bound`. -/
private partial def boundOf (atoms avoid : Array Expr) (useHypBounds : Bool)
    (R inst : Expr) (allowAtom : Bool) (p : Expr) : MetaM (Expr × Expr × Bool) := do
  let p := p.consumeMData
  let go := boundOf atoms avoid useHypBounds R inst true
  let mkZero (eq : Expr) := return (mkNatLit 0, ← mkAppM ``le_of_eq #[eq], true)
  let mkAtom : MetaM (Expr × Expr × Bool) := do
    if let some (b, pf, fromWB) ← lookupLocalBound? p avoid then
      if useHypBounds || fromWB then return (b, pf, true)
    let nd ← mkNd R inst p; return (nd, ← mkAppM ``le_refl #[nd], false)
  if allowAtom && ((← inAtoms atoms p) || (← inAtoms avoid p)) then return ← mkAtom
  if let some (a, leComb, _, h) ← peelUnary? p then
    let (R', inst') := match (← inferType h).le?.bind fun (_, _, r) => degInfo? true r with
      | some (R', inst', _) => (R', inst') | none => (R, inst)
    let (da, pa, _) ← boundOf atoms avoid useHypBounds R' inst' true a
    return (da, ← app2 leComb h pa, true)
  match natVal? p with
  | some 0 => return ← mkZero (← mkAppOptM ``Polynomial.natDegree_zero #[some R, some inst])
  | some 1 => return ← mkZero (← mkAppOptM ``Polynomial.natDegree_one #[some R, some inst])
  | _ => pure ()
  let fallback : MetaM (Expr × Expr × Bool) := do
    if let some (b, pf, _) ← lookupLocalBound? p avoid then return (b, pf, true)
    if let some p' ← expandNonAtom? avoid p then return ← go p'
    mkAtom
  let tryZero (m : MetaM Expr) := do
    match ← observing? m with | some eq => mkZero eq | none => fallback
  let boundOrHyp (x : Expr) : MetaM (Expr × Expr) := do
    let (dx, px, ch) ← go x
    if ch then return (dx, px)
    return match ← lookupLocalBound? x avoid with | some (b, pf, _) => (b, pf) | none => (dx, px)
  match_expr p with
  | Polynomial.X _ _ =>
    return (mkNatLit 1, ← mkAppOptM ``Polynomial.natDegree_X_le #[some R, some inst], true)
  | Nat.cast _ _ n => tryZero (mkAppOptM ``natDegree_natCast #[some R, some inst, some n])
  | Int.cast _ _ z => tryZero (mkAppOptM ``natDegree_intCast #[some R, none, some z])
  | HAdd.hAdd _ _ _ _ a b =>
    let (da, pa, _) ← go a; let (db, pb, _) ← go b
    let (d, pf) ← combineAddSubBound ``Polynomial.natDegree_add_le none a b da pa db pb
    return (d, pf, true)
  | HSub.hSub _ _ _ _ a b =>
    let (da, pa, _) ← go a; let (db, pb, _) ← go b
    let (d, pf) ← combineAddSubBound ``Polynomial.natDegree_sub_le none a b da pa db pb
    return (d, pf, true)
  | HMul.hMul _ _ _ _ a b =>
    let (da, pa, _) ← go a; let (db, pb, _) ← go b
    let hmul ← mkAppOptM ``Polynomial.natDegree_mul_le #[some R, some inst, some a, some b]
    let pf ← app2 ``le_trans hmul (← app2 ``Nat.add_le_add pa pb)
    let (d, pf') ← simplifyAddZeroBound da db pf
    return (d, pf', true)
  | HPow.hPow _ _ _ _ a n =>
    let (da, pa) ← boundOrHyp a
    let hpow ← mkAppOptM ``Polynomial.natDegree_pow_le #[some R, some inst, some a, some n]
    let (d, pf') ← simplifyMulBound n da
      (← app2 ``le_trans hpow (← app2 ``Nat.mul_le_mul_left n pa))
    return (d, pf', true)
  | Polynomial.comp _ _ a b =>
    let (da, pa) ← boundOrHyp a; let (db, pb) ← boundOrHyp b
    let hcmp ← mkAppOptM ``Polynomial.natDegree_comp_le #[some R, some inst, some a, some b]
    let (d, pf') ← simplifyMulBound da db (← app2 ``le_trans hcmp (← app2 ``Nat.mul_le_mul pa pb))
    return (d, pf', true)
  | Finset.prod _ _ _ s f =>
    let .forallE n iTy _ bi ← whnfForall (← inferType f) | return ← fallback
    let res? ← observing? <| withLocalDecl n bi iTy fun i => do
      withLocalDeclD `hi (← app2 ``Membership.mem s i) fun hi => do
        let (di, pi, _) ← boundOf atoms avoid true R inst true (f.beta #[i])
        let di ← instantiateMVars di
        if di.containsFVar hi.fvarId! then failure
        let hfun ← mkLambdaFVars #[i, hi] pi
        let hprod ← app2 ``Polynomial.natDegree_prod_le s f
        if !di.containsFVar i.fvarId! then
          let card ← mkAppM ``Finset.card #[s]
          let ndf ← mkLambdaFVars #[i] (← mkNd R inst (f.beta #[i]))
          let hsmul ← mkAppM ``Finset.sum_le_card_nsmul #[s, ndf, di, hfun]
          let pf ← app2 ``le_of_le_of_eq (← app2 ``le_trans hprod hsmul)
            (← app2 ``smul_eq_mul card di)
          let (d, pf') ← simplifyMulBound card di pf
          return (d, pf', true)
        return (← app2 ``Finset.sum s (← mkLambdaFVars #[i] di),
          ← app2 ``le_trans hprod (← mkAppM ``Finset.sum_le_sum #[hfun]), true)
    if let some res := res? then return res else fallback
  | DFunLike.coe _ _ _ _ fn arg =>
    match_expr fn.consumeMData with
    | Polynomial.C _ _ =>
      mkZero (← mkAppOptM ``Polynomial.natDegree_C #[some R, some inst, some arg])
    | Polynomial.monomial _ _ n =>
      return (n, ← mkAppOptM ``Polynomial.natDegree_monomial_le
        #[some R, some inst, some arg, some n], true)
    | Polynomial.derivative _ _ =>
      let (da, pa, _) ← go arg
      let pf ← app2 ``le_trans (← mkAppM ``Polynomial.natDegree_derivative_le #[arg])
        (← app2 ``Nat.sub_le_sub_right pa (mkNatLit 1))
      return (← app2 ``HSub.hSub da (mkNatLit 1), pf, true)
    | _ => fallback
  | _ => fallback

private def tryCloseNatGoal (g : MVarId) : TacticM (List MVarId) :=
  tryCloseNatGoalWith (fun m => do
    let thms ← #[``Finset.card_univ, ``Fintype.card_fin, ``Finset.mem_univ, ``Finset.mem_range,
      ``Finset.card_range, ``Finset.card_erase_of_mem].foldlM (·.addConst ·) ({} : SimpTheorems)
    return (m, #[thms])) g

private def splitBinGoal (strict : Bool) (g : MVarId) (rawLem : Name)
    (a b rhs : Expr) : MetaM (List MVarId) := do
  let rel := if strict then ``LT.lt else ``LE.le
  let ga ← mkMVar (← app2 rel (← mkAppM ``Polynomial.natDegree #[a]) rhs)
  let gb ← mkMVar (← app2 rel (← mkAppM ``Polynomial.natDegree #[b]) rhs)
  g.assign (← app2 (if strict then ``lt_of_le_of_lt else ``le_trans) (← app2 rawLem a b)
    (← app2 (if strict then ``max_lt else ``max_le) ga gb))
  return [ga.mvarId!, gb.mvarId!]

private partial def reduceNatGoal (strict : Bool) (atoms avoid : Array Expr)
    (allowAtom : Bool) (degFuel : ℕ) (g : MVarId) : TacticM (List MVarId × Bool) := g.withContext do
  let target := (← instantiateMVars (← g.getType)).consumeMData
  let some (_, lhs, rhs) := (if strict then target.lt? else target.le?) | return ([g], false)
  let some (R, inst, p) := degInfo? true lhs | return ([g], false)
  let combTrans := if strict then ``lt_of_le_of_lt else ``le_trans
  let finish (g : MVarId) := do let rem ← tryCloseNatGoal g; return (rem, rem.isEmpty)
  let commitBound (bound pf : Expr) : TacticM (List MVarId × Bool) := do
    let g' ← assignStep strict g combTrans pf bound rhs
    if (degInfo? true bound).isSome && degFuel > 0 then
      return ((← reduceNatGoal strict atoms avoid true (degFuel - 1) g').1, true)
    return (← tryCloseNatGoal g', true)
  if (← inAtoms atoms p) || (← inAtoms avoid p) then
    let (rem, done) ← finish g
    if done then return ([], true)
    if let some (b, pf, _) ← lookupLocalBound? p avoid then
      let s ← saveState; let (rem', prog') ← commitBound b pf
      if allowAtom || rem'.isEmpty then return (rem', prog')
      restoreState s
    if allowAtom then return (rem, done)
  let recurse (gs : List MVarId) : TacticM (List MVarId × Bool) := do
    let mut out : List MVarId := []
    for sg in gs do out := out ++ (← reduceNatGoal strict atoms avoid true degFuel sg).1
    return (out, true)
  if let some (a, leComb, ltComb, h) ← peelUnary? p then
    return ← recurse [← assignStep strict g (if strict then ltComb else leComb) h
      (← mkAppM ``Polynomial.natDegree #[a]) rhs]
  match_expr p with
  | HAdd.hAdd _ _ _ _ a b => recurse (← splitBinGoal strict g ``Polynomial.natDegree_add_le a b rhs)
  | HSub.hSub _ _ _ _ a b => recurse (← splitBinGoal strict g ``Polynomial.natDegree_sub_le a b rhs)
  | Finset.sum _ _ _ s f =>
    let .forallE n iTy _ bi ← whnfForall (← inferType f) | return ← finish g
    if strict then
      let gPos ← mkMVar (← app2 ``LT.lt (mkNatLit 0) rhs)
      let gLe ← mkMVar (← app2 ``LE.le lhs (← app2 ``HSub.hSub rhs (mkNatLit 1)))
      g.assign (← app2 ``Nat.lt_of_le_pred gPos gLe)
      let (remLe, _) ← reduceNatGoal false atoms avoid false degFuel gLe.mvarId!
      return ((← tryCloseNatGoal gPos.mvarId!) ++ remLe, true)
    let gForall ← mkMVar (← withLocalDecl n bi iTy fun i => do
      withLocalDeclD `hi (← app2 ``Membership.mem s i) fun hi => do
        let nd ← mkAppM ``Polynomial.natDegree #[f.beta #[i]]
        mkForallFVars #[i, hi] (← app2 ``LE.le nd rhs))
    g.assign (← mkAppM ``Polynomial.natDegree_sum_le_of_forall_le #[s, f, gForall])
    recurse [(← gForall.mvarId!.introN 2).2]
  | _ =>
    let rel := if strict then ``LT.lt else ``LE.le
    if let some rem ← tryExpandGoal avoid false p g (fun p' => do app2 rel (← mkNd R inst p') rhs)
        (reduceNatGoal strict atoms avoid allowAtom degFuel) then return (rem, true)
    let (bound, pf, changed) ← boundOf atoms avoid false R inst false p
    if !changed then return ← finish g
    commitBound bound pf

private partial def reduceDegreeLt (atoms avoid : Array Expr) (g : MVarId) :
    TacticM (List MVarId × Bool) := g.withContext do
  let target := (← instantiateMVars (← g.getType)).consumeMData
  let some (_, lhs, rhs) := target.lt? | return ([g], false)
  let some (R, inst, p) := degInfo? false lhs | return ([g], false)
  let some d ← withBotNat? rhs | return ([g], false)
  match_expr p with
  | Finset.sum _ _ _ s f =>
    let .forallE n iTy _ bi ← whnfForall (← inferType f) | return ([g], false)
    let coeD ← mkAppOptM ``WithBot.some #[some (mkConst ``Nat), some d]
    let gForall ← mkMVar (← withLocalDecl n bi iTy fun i => do
      withLocalDeclD `hi (← app2 ``Membership.mem s i) fun hi => do
        mkForallFVars #[i, hi] (← app2 ``LT.lt (← mkAppM ``Polynomial.degree #[f.beta #[i]]) coeD))
    let degF ← withLocalDecl n bi iTy fun i => do
      mkLambdaFVars #[i] (← mkAppOptM ``Polynomial.degree #[some R, some inst, some (f.beta #[i])])
    let hbot ← mkAppOptM ``WithBot.bot_lt_coe #[some (mkConst ``Nat), none, some d]
    let hiff ← mkAppOptM ``Finset.sup_lt_iff
      #[none, none, none, none, some s, some degF, some coeD, some hbot]
    g.assign (← app2 ``lt_of_le_of_lt (← app2 ``Polynomial.degree_sum_le s f)
      (← app2 ``Iff.mpr hiff gForall))
    return ((← reduceDegreeLt atoms avoid (← gForall.mvarId!.introN 2).2).1, true)
  | _ =>
    let mkDeg p' := do
      app2 ``LT.lt (← mkAppOptM ``Polynomial.degree #[some R, some inst, some p']) rhs
    if let some rem ← tryExpandGoal avoid false p g mkDeg (reduceDegreeLt atoms avoid) then
      return (rem, true)
    let s ← saveState; let nd ← mkNd R inst p; let g' ← mkMVar (← app2 ``LT.lt nd d)
    let hcoe ← mkAppOptM ``WithBot.coe_lt_coe #[some (mkConst ``Nat), some nd, some d, none]
    let hdeg ← mkAppOptM ``Polynomial.degree_le_natDegree #[some R, some inst, some p]
    g.assign (← app2 ``lt_of_le_of_lt hdeg (← app2 ``Iff.mpr hcoe g'))
    let (rem, prog) ← reduceNatGoal true atoms avoid false 4 g'.mvarId!
    if prog then return (rem, true)
    restoreState s; return ([g], false)

/-- Reduce a univariate polynomial degree upper-bound goal (`p.natDegree ≤ d`, `p.natDegree < d`,
or `p.degree < d` for `d : ℕ`) structurally through `0`, `1`, casts, `C`, `X`, `monomial`, `+`,
`-`, unary `-`, `*`, `^`, `•`, `map`, `derivative`, `comp`, `Finset.sum`, and `Finset.prod`,
instantiating local `natDegree`/`degree` hypotheses and trying `omega` (with a targeted `Finset`
fallback) on remaining `ℕ` obligations. `nat_degree [f, h]` first simplifies the goal with
`simp only [f, h]`. Subterms appearing in a local hypothesis or on the RHS stay atomic. -/
syntax (name := natDegreeTac) "nat_degree" (" [" Parser.Tactic.simpLemma,+ "]")? : tactic

elab_rules : tactic
  | `(tactic| nat_degree $[ [ $lems,* ] ]?) => focus do
    if let some lems := lems then
      withoutRecover <| evalTactic (← `(tactic| simp only [$lems,*]))
      if (← getUnsolvedGoals).isEmpty then return
    withMainContext do
      let g ← getMainGoal
      let target := (← instantiateMVars (← g.getType)).consumeMData
      let atoms ← collectHypAtoms polyDegArg? (includeLetVals := true)
      let bad :=
        throwError "nat_degree expects a `natDegree` or `degree` bound, got{indentExpr target}"
      let runNat (st : Bool) (lhs rhs : Expr) := do
        if (degInfo? true lhs).isSome then
          reduceNatGoal st atoms (← collectDegreeArgs polyDegArg? rhs) false 4 g else bad
      let (rem, progress) ←
        if let some (_, lhs, rhs) := target.le? then runNat false lhs rhs
        else if let some (_, lhs, rhs) := target.lt? then
          if (degInfo? true lhs).isSome then runNat true lhs rhs
          else if (degInfo? false lhs).isSome then
            if let some d ← withBotNat? rhs then
              reduceDegreeLt atoms (← collectDegreeArgs polyDegArg? d) g
            else bad
          else bad
        else bad
      unless progress do throwError "nat_degree: nothing to decompose in{indentExpr target}"
      replaceMainGoal rem

end Cslib.Tactic.NatDegree

end
