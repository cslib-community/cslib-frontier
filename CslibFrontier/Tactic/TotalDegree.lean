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
`monomial`, `+`, `-`, unary `-`, `*`, `^`, `•`, `rename`, `map`, `Finset.sum`, and `Finset.prod`,
simplifying `0`/`1` bounds and trying `omega` on each remaining `ℕ` obligation. Subterms whose
`totalDegree` already appears in a local hypothesis stay atomic so context bounds are not weakened;
unclosed `ℕ` obligations are left as goals.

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

private meta def collectHypAtoms : MetaM (Array Expr) := do
  let ref ← IO.mkRef (#[] : Array Expr)
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    (← instantiateMVars ldecl.type).forEach fun e => do
      if let some (_, _, _, q) := totalDegreeInfo? e then
        if !q.hasLooseBVars then ref.modify (·.push q)
  ref.get

private meta def inAtoms (atoms : Array Expr) (p : Expr) : MetaM Bool :=
  atoms.anyM fun a => withNewMCtxDepth <| withTransparency .reducible (isDefEq a p)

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
private meta partial def boundOf (atoms : Array Expr) (R σ inst : Expr) (allowAtom : Bool)
    (p : Expr) : MetaM (Expr × Expr × Bool) := do
  let p := p.consumeMData
  let mkAtom : MetaM (Expr × Expr × Bool) := do
    let td ← mkAppOptM ``MvPolynomial.totalDegree #[some R, some σ, some inst, some p]
    return (td, ← mkAppM ``le_refl #[td], false)
  if allowAtom then
    if ← inAtoms atoms p then return ← mkAtom
  if let some (a, comb, h) ← peelUnary? p then
    let (R', σ', inst') ←
      match (← inferType h).le? with
      | some (_, _, rhs) =>
        match totalDegreeInfo? rhs with
        | some (R', σ', inst', _) => pure (R', σ', inst')
        | none => pure (R, σ, inst)
      | none => pure (R, σ, inst)
    let (da, pa, _) ← boundOf atoms R' σ' inst' true a
    return (da, ← mkAppM comb #[h, pa], true)
  if let some k := natVal? p then
    if k == 0 || k == 1 then
      let lem := if k == 0 then ``MvPolynomial.totalDegree_zero else ``MvPolynomial.totalDegree_one
      let eq ← mkAppOptM lem #[some R, some σ, some inst]
      return (mkNatLit 0, ← mkAppM ``le_of_eq #[eq], true)
  match_expr p with
  | MvPolynomial.X _ _ _ i =>
    let pf ← mkAppOptM ``MvPolynomial.totalDegree_X_le #[some σ, some R, some inst, some i]
    return (mkNatLit 1, pf, true)
  | HAdd.hAdd _ _ _ _ a b =>
    let (da, pa, _) ← boundOf atoms R σ inst true a
    let (db, pb, _) ← boundOf atoms R σ inst true b
    combineAddSub ``MvPolynomial.totalDegree_add ``MvPolynomial.totalDegree_add_le a b da pa db pb
  | HSub.hSub _ _ _ _ a b =>
    let (da, pa, _) ← boundOf atoms R σ inst true a
    let (db, pb, _) ← boundOf atoms R σ inst true b
    combineAddSub ``MvPolynomial.totalDegree_sub ``MvPolynomial.totalDegree_sub_le a b da pa db pb
  | HMul.hMul _ _ _ _ a b =>
    let (da, pa, _) ← boundOf atoms R σ inst true a
    let (db, pb, _) ← boundOf atoms R σ inst true b
    let pf ← mkAppM ``MvPolynomial.totalDegree_mul_le #[pa, pb]
    if natVal? da == some 0 then
      return (db, ← mkAppM ``le_of_le_of_eq #[pf, ← mkAppM ``Nat.zero_add #[db]], true)
    else if natVal? db == some 0 then
      return (da, ← mkAppM ``le_of_le_of_eq #[pf, ← mkAppM ``Nat.add_zero #[da]], true)
    else return (← mkAppM ``HAdd.hAdd #[da, db], pf, true)
  | HPow.hPow _ _ _ _ a n =>
    let (da, pa, _) ← boundOf atoms R σ inst true a
    let pf ← mkAppM ``le_trans
      #[← mkAppM ``MvPolynomial.totalDegree_pow #[a, n], ← mkAppM ``Nat.mul_le_mul_left #[n, pa]]
    if natVal? da == some 0 then
      return (mkNatLit 0, ← mkAppM ``le_of_le_of_eq #[pf, ← mkAppM ``Nat.mul_zero #[n]], true)
    else if natVal? da == some 1 then
      return (n, ← mkAppM ``le_of_le_of_eq #[pf, ← mkAppM ``Nat.mul_one #[n]], true)
    else return (← mkAppM ``HMul.hMul #[n, da], pf, true)
  | Finset.prod _ _ _ s f =>
    let .forallE n iTy _ bi ← whnfForall (← inferType f) | return ← mkAtom
    withLocalDecl n bi iTy fun i => do
      let (di, pi, _) ← boundOf atoms R σ inst true (f.beta #[i])
      withLocalDeclD `hi (← mkAppM ``Membership.mem #[s, i]) fun hi => do
        let hfun ← mkLambdaFVars #[i, hi] pi
        if !di.containsFVar i.fvarId! then
          let pf ← mkAppM ``MvPolynomial.totalDegree_finsetProd_le_card_mul #[hfun]
          let card ← mkAppM ``Finset.card #[s]
          if natVal? di == some 0 then
            return (mkNatLit 0,
              ← mkAppM ``le_of_le_of_eq #[pf, ← mkAppM ``Nat.mul_zero #[card]], true)
          else if natVal? di == some 1 then
            return (card, ← mkAppM ``le_of_le_of_eq #[pf, ← mkAppM ``Nat.mul_one #[card]], true)
          else return (← mkAppM ``HMul.hMul #[card, di], pf, true)
        else
          return (← mkAppM ``Finset.sum #[s, ← mkLambdaFVars #[i] di],
            ← mkAppM ``MvPolynomial.totalDegree_finsetProd_le #[hfun], true)
  | Finset.sum _ _ _ s f =>
    let .forallE n iTy _ bi ← whnfForall (← inferType f) | return ← mkAtom
    withLocalDecl n bi iTy fun i => do
      let (di, pi, _) ← boundOf atoms R σ inst true (f.beta #[i])
      if !di.containsFVar i.fvarId! then
        withLocalDeclD `hi (← mkAppM ``Membership.mem #[s, i]) fun hi => do
          let hfun ← mkLambdaFVars #[i, hi] pi
          return (di, ← mkAppM ``MvPolynomial.totalDegree_finsetSum_le #[hfun], true)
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
    | _ => return ← mkAtom
  | _ => return ← mkAtom

private meta def tryCloseNatGoal (g : MVarId) : TacticM (List MVarId) := do
  let saved ← getGoals
  let s ← saveState
  try
    setGoals [g]
    evalTactic (← `(tactic| first | exact le_rfl | exact Nat.zero_le _ | omega))
    if (← getUnsolvedGoals).isEmpty then setGoals saved; return []
  catch _ => pure ()
  restoreState s; setGoals saved; return [g]

private meta def assignStep (g : MVarId) (combName : Name) (stepPf newLhs rhs : Expr) :
    MetaM MVarId := do
  let g' ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LE.le #[newLhs, rhs])
  g.assign (← mkAppM combName #[stepPf, g'])
  return g'.mvarId!

private meta partial def reduceLeGoal (atoms : Array Expr) (allowAtom : Bool) (g : MVarId) :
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
      let (rem, _) ← reduceLeGoal atoms true sg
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
    let (bound, pf, changed) ← boundOf atoms R σ inst false p
    if !changed then
      let rem ← tryCloseNatGoal g
      return (rem, rem.isEmpty)
    let g' ← assignStep g ``le_trans pf bound rhs
    if (totalDegreeInfo? bound).isSome then return ← recurse [g']
    return (← tryCloseNatGoal g', true)

/-- Reduce a `MvPolynomial.totalDegree` upper-bound goal `p.totalDegree ≤ d` structurally through
`0`, `1`, `C`, `X`, `monomial`, `+`, `-`, unary `-`, `*`, `^`, `•`, `rename`, `map`, `Finset.sum`,
and `Finset.prod`, then attempt `omega` on each remaining `ℕ` bound.

Subterms whose `totalDegree` already appears in a local hypothesis stay atomic so context bounds
are preserved. Any reduced `ℕ` obligation that `omega` cannot close is left as a goal. -/
syntax (name := totalDegreeTac) "total_degree" : tactic

elab_rules : tactic
  | `(tactic| total_degree) => withMainContext do
    let g ← getMainGoal
    let target := (← instantiateMVars (← g.getType)).consumeMData
    let some (_, lhs, _) := target.le?
      | throwError "total_degree expects `p.totalDegree ≤ d`, got{indentExpr target}"
    let some _ := totalDegreeInfo? lhs
      | throwError "total_degree expects `p.totalDegree ≤ d`, got{indentExpr target}"
    let (rem, progress) ← reduceLeGoal (← collectHypAtoms) false g
    unless progress do
      throwError "total_degree: nothing to decompose in{indentExpr target}"
    replaceMainGoal rem

end Cslib.Tactic.TotalDegree

end
