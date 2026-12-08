/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.CommRing
public meta import Lean.Elab.Tactic.Omega

/-!
# Structural upper bounds on `MvPolynomial.totalDegree`

`total_degree` reduces a goal `p.totalDegree ≤ d` structurally through `0`, `1`, `C`, `X`,
`monomial`, `+`, `-`, unary `-`, `*`, `^`, `•`, `rename`, `map`, `Finset.sum`, and `Finset.prod`
(expanding non-atomic local `let`/`set` bindings and core beta/pair projections), simplifying
`0`/`1` bounds, instantiating local `totalDegree` hypotheses in nonlinear/indexed and quantified
positions, and trying `omega` (with a `card`/`length`/`range`/`Finsupp` fallback) on each
remaining `ℕ` obligation. Subterms whose `totalDegree` already appears in a local hypothesis stay
atomic so context bounds are not weakened; unclosed `ℕ` obligations are left as goals.

## Main definitions

* `total_degree`: reduce a `MvPolynomial.totalDegree` upper-bound goal `p.totalDegree ≤ d`.
-/

public section

namespace Cslib.Tactic.TotalDegree

open Lean Meta Elab Tactic

private meta def natVal? (e : Expr) : Option ℕ :=
  match e.consumeMData with
  | .lit (.natVal n) => some n
  | e => match_expr e with
    | Zero.zero _ _ => some 0
    | One.one _ _ => some 1
    | OfNat.ofNat _ n _ => n.rawNatLit?
    | _ => none

private meta def totalDegreeInfo? (e : Expr) : Option (Expr × Expr × Expr × Expr) :=
  match_expr e.consumeMData with
  | MvPolynomial.totalDegree R σ inst p => some (R, σ, inst, p.consumeMData)
  | _ => none

private meta def collectTotalDegreeArgs (e : Expr) : MetaM (Array Expr) := do
  let ref ← IO.mkRef (#[] : Array Expr)
  (← instantiateMVars e).forEach fun sub => do
    if let some (_, _, _, q) := totalDegreeInfo? sub then
      if !q.hasLooseBVars then ref.modify (·.push q)
  ref.get

private meta def collectHypAtoms : MetaM (Array Expr) := do
  let mut out : Array Expr := #[]
  for ldecl in ← getLCtx do
    if !ldecl.isImplementationDetail then out := out ++ (← collectTotalDegreeArgs ldecl.type)
  return out

private meta def inAtoms (atoms : Array Expr) (p : Expr) : MetaM Bool :=
  atoms.anyM fun a => withNewMCtxDepth <| withTransparency .reducible (isDefEq a p)

/-- Expand one layer of core beta/`letE`/`Prod.{fst,snd}` reduction or a local `let`/`set` binding,
without unfolding global definitions. -/
private meta def expandNonAtom? (p : Expr) : MetaM (Option Expr) := do
  let p' := (← whnfCore p).consumeMData
  if p' != p then return some p'
  match_expr p with
  | Prod.fst _ _ q => match_expr (← whnfCore q).consumeMData with
    | Prod.mk _ _ a _ => return some a.consumeMData | _ => pure ()
  | Prod.snd _ _ q => match_expr (← whnfCore q).consumeMData with
    | Prod.mk _ _ _ b => return some b.consumeMData | _ => pure ()
  | _ => pure ()
  if let .fvar id := p.getAppFn then
    if let some val := (← id.getDecl).value? then
      return some (val.beta p.getAppArgs).consumeMData
  return none

/-- Find a local hypothesis proving `p.totalDegree ≤ b` (direct, quantified, or
membership-guarded), without assigning outer metavariables or replacing terms in `avoid`. -/
private meta def lookupLocalBound? (p : Expr) (avoid : Array Expr) :
    MetaM (Option (Expr × Expr)) := do
  if ← inAtoms avoid p then return none
  let lctx ← getLCtx
  for decl? in lctx.decls.toArray.reverse do
    let some d := decl? | continue
    if d.isImplementationDetail || d.isAuxDecl then continue
    if let some res ← observing? (withNewMCtxDepth do
      let (mvs, _, body) ← forallMetaTelescopeReducing (← instantiateMVars d.type)
      let some (_, lhs, rhs) := body.consumeMData.le? | failure
      let some (_, _, _, q) := totalDegreeInfo? lhs | failure
      guard (← withTransparency .reducible (isDefEq q p))
      for mv in mvs do
        if ← mv.mvarId!.isAssigned then continue
        let ty ← instantiateMVars (← mv.mvarId!.getType)
        if (← isClass? ty).isSome then
          let .some inst ← trySynthInstance ty | failure
          guard (← isDefEq mv inst)
        else
          guard (← isProp ty)
          guard (← lctx.anyM fun h => do
            if h.isImplementationDetail then return false
            return (← observing? do
              guard (← isDefEq (← instantiateMVars h.type) ty)
              guard (← isDefEq mv h.toExpr)).isSome)
      let rhs' ← instantiateMVars rhs
      let pf ← instantiateMVars (mkAppN d.toExpr mvs)
      guard (!rhs'.hasMVar && !pf.hasMVar)
      return (rhs', pf)) then return some res
  return none

/-- Peel a degree-preserving unary wrapper (`-a`, `c • a`, `rename f a`, `map φ a`), returning
`(inner, combinerName, stepProof)`. -/
private meta def peelUnary? (p : Expr) : MetaM (Option (Expr × Name × Expr)) := do
  match_expr p with
  | Neg.neg _ _ a =>
    return some (a, ``le_of_eq_of_le, ← mkAppM ``MvPolynomial.totalDegree_neg #[a])
  | HSMul.hSMul _ _ _ _ c a =>
    observing? do
      let sup ← mkAppOptM ``MvPolynomial.support_smul
        #[none, none, none, none, none, some c, some a]
      let pf ← mkAppM ``MvPolynomial.totalDegree_le_of_support_subset #[sup]
      let some (_, lhs, _) := (← inferType pf).le? | failure
      let some (_, _, _, p') := totalDegreeInfo? lhs | failure
      guard (← withNewMCtxDepth (isDefEq p' p))
      return (a, ``le_trans, pf)
  | DFunLike.coe _ _ _ _ fn arg =>
    match_expr fn.consumeMData with
    | MvPolynomial.rename _ _ _ _ f =>
      return some (arg, ``le_trans, ← mkAppM ``MvPolynomial.totalDegree_rename_le #[f, arg])
    | MvPolynomial.map _ _ _ _ _ φ =>
      return some (arg, ``le_trans, ← mkAppM ``MvPolynomial.totalDegree_map_le #[φ, arg])
    | _ => return none
  | _ => return none

private meta def simplifyMulBound (a b pf : Expr) : MetaM (Expr × Expr × Bool) := do
  let fold r lem arg := return (r, ← mkAppM ``le_of_le_of_eq #[pf, ← mkAppM lem #[arg]], true)
  match natVal? a, natVal? b with
  | some 0, _ => fold (mkNatLit 0) ``Nat.zero_mul b
  | _, some 0 => fold (mkNatLit 0) ``Nat.mul_zero a
  | some 1, _ => fold b ``Nat.one_mul b
  | _, some 1 => fold a ``Nat.mul_one a
  | _, _ => return (← mkAppM ``HMul.hMul #[a, b], pf, true)

private meta def combineAddSub (rawLem leLem : Name) (a b da pa db pb : Expr) :
    MetaM (Expr × Expr × Bool) := do
  if natVal? da == some 0 then
    return (db, ← mkAppM leLem #[← mkAppM ``le_trans #[pa, ← mkAppM ``Nat.zero_le #[db]], pb], true)
  else if natVal? db == some 0 then
    return (da, ← mkAppM leLem #[pa, ← mkAppM ``le_trans #[pb, ← mkAppM ``Nat.zero_le #[da]]], true)
  else if da == db then
    return (da, ← mkAppM leLem #[pa, pb], true)
  else
    let pf ← mkAppM ``le_trans #[← mkAppM rawLem #[a, b], ← mkAppM ``max_le_max #[pa, pb]]
    return (← mkAppM ``Max.max #[da, db], pf, true)

/-- Synthesize `(bound, proof, changed)` with `proof : p.totalDegree ≤ bound`. -/
private meta partial def boundOf (atoms avoid : Array Expr) (useHypBounds : Bool)
    (R σ inst : Expr) (allowAtom : Bool) (p : Expr) : MetaM (Expr × Expr × Bool) := do
  let p := p.consumeMData
  let mkAtom : MetaM (Expr × Expr × Bool) := do
    if useHypBounds then
      if let some (b, pf) ← lookupLocalBound? p avoid then return (b, pf, true)
    let td ← mkAppOptM ``MvPolynomial.totalDegree #[some R, some σ, some inst, some p]
    return (td, ← mkAppM ``le_refl #[td], false)
  if allowAtom then
    if ← inAtoms atoms p then return ← mkAtom
  if let some (a, comb, h) ← peelUnary? p then
    let (R', σ', inst') :=
      match (← inferType h).le?.bind fun (_, _, rhs) => totalDegreeInfo? rhs with
      | some (R', σ', inst', _) => (R', σ', inst') | none => (R, σ, inst)
    let (da, pa, _) ← boundOf atoms avoid useHypBounds R' σ' inst' true a
    return (da, ← mkAppM comb #[h, pa], true)
  if let some k := natVal? p then
    if k == 0 || k == 1 then
      let lem := if k == 0 then ``MvPolynomial.totalDegree_zero else ``MvPolynomial.totalDegree_one
      let eq ← mkAppOptM lem #[some R, some σ, some inst]
      return (mkNatLit 0, ← mkAppM ``le_of_eq #[eq], true)
  let fallback : MetaM (Expr × Expr × Bool) := do
    if let some (b, pf) ← lookupLocalBound? p avoid then return (b, pf, true)
    if let some p' ← expandNonAtom? p then
      return ← boundOf atoms avoid useHypBounds R σ inst true p'
    mkAtom
  match_expr p with
  | MvPolynomial.X _ _ _ i =>
    let pf ← mkAppOptM ``MvPolynomial.totalDegree_X_le #[some σ, some R, some inst, some i]
    return (mkNatLit 1, pf, true)
  | HAdd.hAdd _ _ _ _ a b =>
    let (da, pa, _) ← boundOf atoms avoid useHypBounds R σ inst true a
    let (db, pb, _) ← boundOf atoms avoid useHypBounds R σ inst true b
    combineAddSub ``MvPolynomial.totalDegree_add ``MvPolynomial.totalDegree_add_le a b da pa db pb
  | HSub.hSub _ _ _ _ a b =>
    let (da, pa, _) ← boundOf atoms avoid useHypBounds R σ inst true a
    let (db, pb, _) ← boundOf atoms avoid useHypBounds R σ inst true b
    combineAddSub ``MvPolynomial.totalDegree_sub ``MvPolynomial.totalDegree_sub_le a b da pa db pb
  | HMul.hMul _ _ _ _ a b =>
    let (da, pa, _) ← boundOf atoms avoid useHypBounds R σ inst true a
    let (db, pb, _) ← boundOf atoms avoid useHypBounds R σ inst true b
    let pf ← mkAppM ``MvPolynomial.totalDegree_mul_le #[pa, pb]
    if natVal? da == some 0 then
      return (db, ← mkAppM ``le_of_le_of_eq #[pf, ← mkAppM ``Nat.zero_add #[db]], true)
    else if natVal? db == some 0 then
      return (da, ← mkAppM ``le_of_le_of_eq #[pf, ← mkAppM ``Nat.add_zero #[da]], true)
    else return (← mkAppM ``HAdd.hAdd #[da, db], pf, true)
  | HPow.hPow _ _ _ _ a n =>
    let (da, pa, ch) ← boundOf atoms avoid useHypBounds R σ inst true a
    let (da, pa) ← if ch then pure (da, pa) else
      pure <| (← lookupLocalBound? a avoid).getD (da, pa)
    let pf ← mkAppM ``le_trans
      #[← mkAppM ``MvPolynomial.totalDegree_pow #[a, n], ← mkAppM ``Nat.mul_le_mul_left #[n, pa]]
    simplifyMulBound n da pf
  | Finset.prod _ _ _ s f =>
    let .forallE n iTy _ bi ← whnfForall (← inferType f) | return ← fallback
    withLocalDecl n bi iTy fun i => do
      withLocalDeclD `hi (← mkAppM ``Membership.mem #[s, i]) fun hi => do
        let (di, pi, _) ← boundOf atoms avoid true R σ inst true (f.beta #[i])
        let hfun ← mkLambdaFVars #[i, hi] pi
        if !di.containsFVar i.fvarId! then
          let pf ← mkAppM ``MvPolynomial.totalDegree_finsetProd_le_card_mul #[hfun]
          simplifyMulBound (← mkAppM ``Finset.card #[s]) di pf
        else
          return (← mkAppM ``Finset.sum #[s, ← mkLambdaFVars #[i] di],
            ← mkAppM ``MvPolynomial.totalDegree_finsetProd_le #[hfun], true)
  | Finset.sum _ _ _ s f =>
    let .forallE n iTy _ bi ← whnfForall (← inferType f) | return ← fallback
    withLocalDecl n bi iTy fun i => do
      withLocalDeclD `hi (← mkAppM ``Membership.mem #[s, i]) fun hi => do
        let (di, pi, _) ← boundOf atoms avoid true R σ inst true (f.beta #[i])
        if !di.containsFVar i.fvarId! then
          return (di, ← mkAppM ``MvPolynomial.totalDegree_finsetSum_le
            #[← mkLambdaFVars #[i, hi] pi], true)
        else return ← mkAtom
  | DFunLike.coe _ _ _ _ fn arg =>
    match_expr fn.consumeMData with
    | MvPolynomial.C _ _ _ =>
      let eq ← mkAppOptM ``MvPolynomial.totalDegree_C #[some R, some σ, some inst, some arg]
      return (mkNatLit 0, ← mkAppM ``le_of_eq #[eq], true)
    | MvPolynomial.monomial _ _ _ s =>
      let pf ← mkAppM ``MvPolynomial.totalDegree_monomial_le #[s, arg]
      let some (_, _, b) := (← inferType pf).le? | return ← mkAtom
      return (b, pf, true)
    | _ => fallback
  | _ => fallback

private meta def tryCloseNatGoal (g : MVarId) : TacticM (List MVarId) := do
  let tryOmega (g : MVarId) : TacticM Bool := do
    setGoals [g]
    evalTactic (← `(tactic| first | exact le_rfl | exact Nat.zero_le _ | omega))
    return (← getUnsolvedGoals).isEmpty
  let saved ← getGoals
  let s ← saveState
  try if ← tryOmega g then setGoals saved; return [] catch _ => pure ()
  restoreState s
  try
    let mut thms : SimpTheorems := ← ({} : SimpTheorems).addDeclToUnfold ``Finsupp.sum
    for n in #[``Finset.card_univ, ``Fintype.card_fin, ``Finset.mem_range,
        ``Finset.mem_antidiagonal, ``List.length_cons, ``id_eq] do thms ← thms.addConst n
    if (← getEnv).contains `Finsupp.degree_apply then thms ← thms.addConst `Finsupp.degree_apply
    let (some (_, g'), _) ← simpGoal g (← Simp.mkContext (simpTheorems := #[thms]))
      (fvarIdsToSimp := ← g.getNondepPropHyps) | setGoals saved; return []
    if ← tryOmega g' then setGoals saved; return []
  catch _ => pure ()
  restoreState s; setGoals saved; return [g]

private meta def assignStep (g : MVarId) (combName : Name) (stepPf newLhs rhs : Expr) :
    MetaM MVarId := do
  let g' ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LE.le #[newLhs, rhs])
  g.assign (← mkAppM combName #[stepPf, g'])
  return g'.mvarId!

private meta partial def reduceLeGoal (atoms avoid : Array Expr) (allowAtom : Bool) (g : MVarId) :
    TacticM (List MVarId × Bool) := g.withContext do
  let target := (← instantiateMVars (← g.getType)).consumeMData
  let some (_, lhs, rhs) := target.le? | return ([g], false)
  let some (R, σ, inst, p) := totalDegreeInfo? lhs | return ([g], false)
  if ← inAtoms atoms p then
    let rem ← tryCloseNatGoal g
    if rem.isEmpty || allowAtom then return (rem, rem.isEmpty)
  let recurse (gs : List MVarId) : TacticM (List MVarId × Bool) := do
    let mut out : List MVarId := []
    for sg in gs do
      let (rem, _) ← reduceLeGoal atoms avoid true sg
      out := out ++ rem
    return (out, true)
  if let some (a, comb, h) ← peelUnary? p then
    let td ← mkAppM ``MvPolynomial.totalDegree #[a]
    return ← recurse [← assignStep g comb h td rhs]
  match_expr p with
  | HAdd.hAdd _ _ _ _ _ _ => recurse (← g.applyConst ``MvPolynomial.totalDegree_add_le)
  | HSub.hSub _ _ _ _ _ _ => recurse (← g.applyConst ``MvPolynomial.totalDegree_sub_le)
  | Finset.sum _ _ _ _ _ =>
    let gs ← g.applyConst ``MvPolynomial.totalDegree_finsetSum_le
    recurse (← gs.mapM fun sg => return (← sg.introN 2).2)
  | _ =>
    if let some p' ← expandNonAtom? p then
      let s ← saveState
      let newTd ← mkAppOptM ``MvPolynomial.totalDegree #[some R, some σ, some inst, some p']
      let g' ← g.replaceTargetDefEq (← mkAppM ``LE.le #[newTd, rhs])
      let (rem, prog) ← reduceLeGoal atoms avoid allowAtom g'
      if prog then return (rem, true)
      restoreState s
    let (bound, pf, changed) ← boundOf atoms avoid false R σ inst false p
    if !changed then
      let rem ← tryCloseNatGoal g
      return (rem, rem.isEmpty)
    let g' ← assignStep g ``le_trans pf bound rhs
    if (totalDegreeInfo? bound).isSome then return ← recurse [g']
    return (← tryCloseNatGoal g', true)

/-- Reduce a `MvPolynomial.totalDegree` upper-bound goal `p.totalDegree ≤ d` structurally through
`0`, `1`, `C`, `X`, `monomial`, `+`, `-`, unary `-`, `*`, `^`, `•`, `rename`, `map`, `Finset.sum`,
and `Finset.prod` (expanding non-atomic local `let`/`set` bindings and core beta/pair
projections), then attempt `omega` (with a `card`/`length`/`range`/`Finsupp` fallback) on each
remaining `ℕ` bound.

Subterms whose `totalDegree` already appears in a local hypothesis stay atomic so context bounds
are preserved; in nonlinear/indexed and quantified positions, matching local hypotheses are
instantiated automatically. Any reduced `ℕ` obligation that `omega` cannot close is left as a
goal. -/
syntax (name := totalDegreeTac) "total_degree" : tactic

elab_rules : tactic
  | `(tactic| total_degree) => withMainContext do
    let g ← getMainGoal
    let target := (← instantiateMVars (← g.getType)).consumeMData
    let some (_, lhs, rhs) := target.le?
      | throwError "total_degree expects `p.totalDegree ≤ d`, got{indentExpr target}"
    let some _ := totalDegreeInfo? lhs
      | throwError "total_degree expects `p.totalDegree ≤ d`, got{indentExpr target}"
    let (rem, progress) ←
      reduceLeGoal (← collectHypAtoms) (← collectTotalDegreeArgs rhs) false g
    unless progress do
      throwError "total_degree: nothing to decompose in{indentExpr target}"
    replaceMainGoal rem

end Cslib.Tactic.TotalDegree

end
