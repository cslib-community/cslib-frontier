/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public meta import Lean.Elab.Tactic

/-!
# Sum matches as eliminators

`fun_prop` and `realize_ppt` cannot see through a `match` on `Sum`: its auxiliary matcher is a
constant of the defining function, and it does not reduce on a stuck discriminant. Polynomial-time
and oracle-PPT rules are therefore stated for `Sum.elim`. The tactic `sum_match_to_elim` rewrites
non-dependent sum `match` expressions, `Sum.casesOn`, and sum combinators in the goal, under
binders and nested, to `Sum.elim`.

Supported forms:

* non-dependent `match` expressions on one or more `Sum` discriminants (with alternatives in any
  order), including applied function-valued matches, nested `Sum`, `Unit`/`PUnit`, and irrefutable
  tuple or structure patterns (`.inl (a, b)`, `.inr (.inl ())`, `.inr (.inr x)`), whose bindings
  reduce to nested `Sum.elim` and projections;
* non-dependent `Sum.casesOn` (including applied function-valued forms);
* `Sum.isLeft`, `Sum.isRight`, `Sum.map`, and `Sum.swap`.

Dependent matches and alternatives that match refutable non-`Sum` payload constructors (such as
`.inl true` or `.inl (some x)`) are left unchanged.
-/

public meta section

namespace Cslib.Tactic

open Lean Meta Elab Tactic

/-- Close `lhs = rhs` by `rfl` after splitting generalized `Sum` (and nested `Sum`/`Unit`)
discriminants. -/
private partial def closeBySumCases (depth : Nat) (goal : MVarId) : List FVarId → MetaM Unit
  | [] => goal.refl
  | fv :: rest => do
    try
      goal.refl
    catch _ =>
      if depth == 0 then goal.refl
      else
        for sub in ← goal.cases fv do
          let rest' := rest.filterMap fun id =>
            match sub.subst.get id with
            | .fvar id' => some id'
            | _ => none
          let extra ← sub.mvarId.withContext do
            let mut acc := []
            for f in sub.fields do
              if let .fvar fid := f then
                let fty ← whnfR (← fid.getType)
                if fty.isAppOfArity ``Sum 2 || fty.isConstOf ``Unit || fty.isConstOf ``PUnit then
                  acc := fid :: acc
            pure acc
          closeBySumCases (depth - 1) sub.mvarId (extra ++ rest')

/-- Prove `lhs = rhs` by case analysis on the `Sum` discriminants. This runs inside `simp`,
whose reducible transparency would not unfold `Sum.elim`. -/
private def eqBySumCases (lhs rhs : Expr) (discrs : Array Expr) : MetaM Expr := withDefault do
  let sumDiscrs ← discrs.filterM fun d => return (← whnfR (← inferType d)).isAppOfArity ``Sum 2
  let goal ← mkFreshExprMVar (← mkEq lhs rhs)
  let (fvars, generalized) ← goal.mvarId!.generalize (sumDiscrs.map fun d => { expr := d })
  closeBySumCases 6 generalized fvars.toList
  instantiateMVars goal

mutual
/-- Convert a non-dependent `MatcherApp` on `Sum` discriminants into nested `Sum.elim`
applications, using `reduceMatcher?` so nested `Sum`, `Unit`, and tuple patterns reduce while
expressions inside branch bodies remain intact. -/
private partial def evalSumMatcher? (m : MatcherApp) (idx : Nat)
    (fixedDiscrs : Array Expr) : MetaM (Option Expr) := do
  if idx > 0 then
    let candidate := fixedDiscrs ++ m.discrs.extract idx m.discrs.size
    if let .reduced res ← reduceMatcher? { m with discrs := candidate }.toExpr then
      return some res.headBeta
  if idx ≥ m.discrs.size then return none
  let discr := m.discrs[idx]!
  expandSumDiscr? m idx fixedDiscrs discr (fun e => pure e) 4

/-- Recursively split a `Sum` (or nested `Sum`/`Unit`/`Prod`) discriminant to reduce `m`. -/
private partial def expandSumDiscr? (m : MatcherApp) (idx : Nat) (fixedDiscrs : Array Expr)
    (discr : Expr) (wrap : Expr → MetaM Expr) (depth : Nat) : MetaM (Option Expr) := do
  let ty ← whnfR (← inferType discr)
  if ty.isAppOfArity ``Sum 2 then
    let α := ty.getArg! 0
    let β := ty.getArg! 1
    let some leftFn ← withLocalDeclD `a α fun a => do
      let inlTerm ← wrap (← mkAppOptM ``Sum.inl #[α, β, a])
      if let some lb ← evalSumMatcher? m (idx + 1) (fixedDiscrs.push inlTerm) then
        return some (← mkLambdaFVars #[a] lb)
      if depth > 0 then
        let wrapL := fun e => do wrap (← mkAppOptM ``Sum.inl #[α, β, e])
        if let some lb ← expandSumDiscr? m idx fixedDiscrs a wrapL (depth - 1) then
          return some (← mkLambdaFVars #[a] lb)
      return none
      | return none
    let some rightFn ← withLocalDeclD `b β fun b => do
      let inrTerm ← wrap (← mkAppOptM ``Sum.inr #[α, β, b])
      if let some rb ← evalSumMatcher? m (idx + 1) (fixedDiscrs.push inrTerm) then
        return some (← mkLambdaFVars #[b] rb)
      if depth > 0 then
        let wrapR := fun e => do wrap (← mkAppOptM ``Sum.inr #[α, β, e])
        if let some rb ← expandSumDiscr? m idx fixedDiscrs b wrapR (depth - 1) then
          return some (← mkLambdaFVars #[b] rb)
      return none
      | return none
    let outTy ← lambdaBoundedTelescope leftFn 1 fun _ body => inferType body
    return some (← mkAppOptM ``Sum.elim #[α, β, outTy, leftFn, rightFn, discr])
  if ty.isConstOf ``Unit || ty.isConstOf ``PUnit then
    let unitTerm ← wrap (← mkAppOptM ``PUnit.unit #[])
    return ← evalSumMatcher? m (idx + 1) (fixedDiscrs.push unitTerm)
  if ty.isAppOfArity ``Prod 2 then
    let prodTerm ← wrap (← mkAppM ``Prod.mk #[← mkAppM ``Prod.fst #[discr],
      ← mkAppM ``Prod.snd #[discr]])
    return ← evalSumMatcher? m (idx + 1) (fixedDiscrs.push prodTerm)
  return none
end

/-- The `Sum.elim` form of `Sum.casesOn`, `Sum.isLeft`, `Sum.isRight`, `Sum.map`, `Sum.swap`, or a
non-dependent `match` on `Sum` discriminants, with its proof. -/
private def sumMatch? (e : Expr) : MetaM (Option Simp.Result) := do
  let e := e.consumeMData
  if e.isAppOf ``Sum.casesOn && e.getAppNumArgs ≥ 6 then
    let args := e.getAppArgs
    let α := args[0]!
    let β := args[1]!
    let motive := args[2]!
    let discr := args[3]!
    let leftFn := args[4]!
    let rightFn := args[5]!
    let remaining := args.extract 6 args.size
    let dep ← lambdaTelescope motive fun xs body =>
      pure (xs.any fun x => body.containsFVar x.fvarId!)
    if dep then return none
    try
      let outTy ← inferType (mkAppN e.getAppFn (args.extract 0 6))
      let elim ← mkAppOptM ``Sum.elim #[α, β, outTy, leftFn, rightFn, discr]
      let rhs := mkAppN elim remaining
      return some { expr := rhs, proof? := some (← eqBySumCases e rhs #[discr]) }
    catch _ => return none
  if e.isAppOfArity ``Sum.isLeft 3 then
    let #[α, β, discr] := e.getAppArgs | return none
    try
      let tFn ← withLocalDeclD `a α fun a => mkLambdaFVars #[a] (mkConst ``Bool.true)
      let fFn ← withLocalDeclD `b β fun b => mkLambdaFVars #[b] (mkConst ``Bool.false)
      let rhs ← mkAppOptM ``Sum.elim #[α, β, mkConst ``Bool, tFn, fFn, discr]
      return some { expr := rhs, proof? := some (← eqBySumCases e rhs #[discr]) }
    catch _ => return none
  if e.isAppOfArity ``Sum.isRight 3 then
    let #[α, β, discr] := e.getAppArgs | return none
    try
      let fFn ← withLocalDeclD `a α fun a => mkLambdaFVars #[a] (mkConst ``Bool.false)
      let tFn ← withLocalDeclD `b β fun b => mkLambdaFVars #[b] (mkConst ``Bool.true)
      let rhs ← mkAppOptM ``Sum.elim #[α, β, mkConst ``Bool, fFn, tFn, discr]
      return some { expr := rhs, proof? := some (← eqBySumCases e rhs #[discr]) }
    catch _ => return none
  if e.isAppOfArity ``Sum.map 7 then
    let #[α, α', β, β', f, g, discr] := e.getAppArgs | return none
    try
      let outTy ← inferType e
      let leftFn ← withLocalDeclD `a α fun a => do
        mkLambdaFVars #[a] (← mkAppOptM ``Sum.inl #[α', β', mkApp f a])
      let rightFn ← withLocalDeclD `b β fun b => do
        mkLambdaFVars #[b] (← mkAppOptM ``Sum.inr #[α', β', mkApp g b])
      let rhs ← mkAppOptM ``Sum.elim #[α, β, outTy, leftFn, rightFn, discr]
      return some { expr := rhs, proof? := some (← eqBySumCases e rhs #[discr]) }
    catch _ => return none
  if e.isAppOfArity ``Sum.swap 3 then
    let #[α, β, discr] := e.getAppArgs | return none
    try
      let outTy ← inferType e
      let leftFn ← withLocalDeclD `a α fun a => do
        mkLambdaFVars #[a] (← mkAppOptM ``Sum.inr #[β, α, a])
      let rightFn ← withLocalDeclD `b β fun b => do
        mkLambdaFVars #[b] (← mkAppOptM ``Sum.inl #[β, α, b])
      let rhs ← mkAppOptM ``Sum.elim #[α, β, outTy, leftFn, rightFn, discr]
      return some { expr := rhs, proof? := some (← eqBySumCases e rhs #[discr]) }
    catch _ => return none
  let some m ← matchMatcherApp? e | return none
  unless m.discrs.size ≥ 1 && m.alts.size ≥ 2 do return none
  unless (← whnfR (← inferType m.discrs[0]!)).isAppOfArity ``Sum 2 do return none
  let dependent ← lambdaTelescope m.motive fun xs body =>
    xs.anyM fun x => do
      return body.containsFVar x.fvarId! ||
        (← xs.anyM fun y => return (← inferType y).containsFVar x.fvarId!)
  if dependent then return none
  try
    let some elim ← withDefault (evalSumMatcher? { m with remaining := #[] } 0 #[])
      | return none
    let rhs := mkAppN elim m.remaining
    return some { expr := rhs, proof? := some (← eqBySumCases e rhs m.discrs) }
  catch _ => return none

/-- Rewrite every supported non-dependent `Sum` match, `Sum.casesOn`, `Sum.isLeft`, `Sum.isRight`,
`Sum.map`, and `Sum.swap` in the goal to `Sum.elim`. -/
syntax (name := sumMatchToElim) "sum_match_to_elim" : tactic

@[inherit_doc sumMatchToElim]
elab_rules : tactic | `(tactic| sum_match_to_elim) => do
  let goal ← getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let didRewrite ← IO.mkRef false
    let methods : Simp.Methods := {
      pre := fun e => do
        match ← sumMatch? e with
        | some r =>
          didRewrite.set true
          return .visit r
        | none => return .continue }
    let cfg : Simp.Config :=
      { Simp.neutralConfig with dsimp := false, zetaHave := false, letToHave := true }
    let (result, _) ← Simp.main target (← Simp.mkContext (config := cfg)) (methods := methods)
    if !(← didRewrite.get) then
      throwError "sum_match_to_elim: no sum match in the goal"
    replaceMainGoal [← applySimpResultToTarget goal target result]

end Cslib.Tactic
