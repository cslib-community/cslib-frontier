/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

/-!
# Ring normalization for `Finset.sum` equalities

`sum_ring` closes equalities involving multilinear `Finset.sum` expressions over commutative
semirings, commutative rings, fields, and modules:

1. Optional `[d₁, …]` simplification runs `try simp only [d₁, …]` before and after sum expansion.
2. Targeted simplification distributes `*`, `/`, `•`, unary `-`, and `^ 2` across `+`/`-` around
   `Finset.sum`, pushes them into sums (`Finset.mul_sum`, `Finset.sum_mul`, `Finset.sum_div`,
   `Finset.smul_sum`, `Finset.sum_smul`, `← Finset.sum_neg_distrib`), splits additive summands
   (`Finset.sum_add_distrib`, `Finset.sum_sub_distrib`), and collapses constant sums
   (`Finset.sum_const_zero`, `Finset.sum_const`, `nsmul_eq_mul`).
3. Nested independent sums are canonically ordered with `Finset.sum_comm` (bounded to tower
   depth `12`), with a bounded equal-domain swap fallback for symmetric `∑ i ∈ s, ∑ j ∈ s`.
4. Additive terms sharing the same canonical binder tower are grouped and merged, matching towers
   are discharged by peeling `Finset.sum_congr rfl` (and one-sided zero towers by
   `Finset.sum_eq_zero`) + `ring` / `abel`, and the remaining outer equation is closed by
   `ring` / `abel`.

## Main definitions

* `sum_ring`: close a `Finset.sum` ring or module equality, with optional `[d₁, …]` unfolding.
-/

public meta section

namespace Cslib.Tactic.SumRing

open Lean Meta Elab Tactic Parser.Tactic

private def maxTowerDepth : Nat := 12

/-- A single `Finset.sum` binder layer `(sumConst, α, β, inst, s, binderName)`. -/
private abbrev SumBinder := Expr × Expr × Expr × Expr × Expr × Name

private def hasFinsetSum (e : Expr) : Bool :=
  (e.find? fun sub => sub.isAppOfArity ``Finset.sum 5).isSome

private def mkRes (pf : Expr) : MetaM (Option Simp.Result) := do
  let some (_, _, rhs) := (← instantiateMVars (← inferType pf)).eq? | return none
  return some { expr := rhs, proof? := some pf }

private def tryApp (name : Name) (args : Array Expr) : MetaM (Option Simp.Result) := do
  let some pf ← observing? do
    let pf ← mkAppM name args
    guard (!pf.hasMVar && !(← inferType pf).hasMVar)
    return pf | return none
  mkRes pf

private def tryDist (addNm subNm : Name) (onLeft : Bool) (a b : Expr) :
    MetaM (Option Simp.Result) := do
  match_expr (if onLeft then b else a) with
  | HAdd.hAdd _ _ _ _ x y =>
    if hasFinsetSum x || hasFinsetSum y then
      return ← tryApp addNm (if onLeft then #[a, x, y] else #[x, y, b])
  | HSub.hSub _ _ _ _ x y =>
    if hasFinsetSum x || hasFinsetSum y then
      return ← tryApp subNm (if onLeft then #[a, x, y] else #[x, y, b])
  | _ => pure ()
  return none

/-- Guarded distributivity and squaring steps that only fire when a `Finset.sum` is present. -/
private def distSumStep? (e : Expr) : MetaM (Option Simp.Result) := do
  match_expr e.consumeMData with
  | HMul.hMul _ _ _ _ a b =>
    if let some r ← tryDist ``mul_add ``mul_sub true a b then return some r
    tryDist ``add_mul ``sub_mul false a b
  | HDiv.hDiv _ _ _ _ a b => tryDist ``add_div ``sub_div false a b
  | HSMul.hSMul _ _ _ _ a b =>
    if let some r ← tryDist ``smul_add ``smul_sub true a b then return some r
    tryDist ``add_smul ``sub_smul false a b
  | Neg.neg _ _ a =>
    match_expr a with
    | HAdd.hAdd _ _ _ _ x y =>
      if hasFinsetSum x || hasFinsetSum y then tryApp ``neg_add #[x, y] else return none
    | HSub.hSub _ _ _ _ x y =>
      if hasFinsetSum x || hasFinsetSum y then tryApp ``neg_sub #[x, y] else return none
    | _ => return none
  | HPow.hPow _ _ _ _ a n =>
    let isTwo := n == mkRawNatLit 2 ||
      (n.isAppOfArity ``OfNat.ofNat 3 && n.getArg! 1 == mkRawNatLit 2)
    if isTwo && hasFinsetSum a then tryApp ``sq #[a] else return none
  | _ => return none

/-- Wrap `pf : body = body'` (with `fv : α` free) into a `Finset.sum` congruence proof. -/
private def mkSumCongr (sumFn α β inst s : Expr) (nx : Name) (bix : BinderInfo)
    (fv body' pf : Expr) : MetaM (Expr × Expr) := do
  let g := Expr.lam nx α (body'.abstract #[fv]) bix
  let rhs := mkApp5 sumFn α β inst s g
  let hfun ← mkAppM ``funext #[← mkLambdaFVars #[fv] pf]
  return (rhs, ← mkCongrArg (mkApp4 sumFn α β inst s) hfun)

/-- Swap two independent adjacent `Finset.sum` layers at depth `k` (`0` = outermost). -/
private def swapSumAt (e : Expr) : Nat → MetaM (Option (Expr × Expr))
  | 0 => do
    let e := e.consumeMData
    unless e.isAppOfArity ``Finset.sum 5 do return none
    let fn := e.getAppFn; let a := e.getAppArgs
    let .lam nx dx bodyx bix := a[4]! | return none
    let bodyx := bodyx.consumeMData
    unless bodyx.isAppOfArity ``Finset.sum 5 do return none
    let ifn := bodyx.getAppFn; let ia := bodyx.getAppArgs
    let .lam ny dy bodyxy biy := ia[4]! | return none
    if ia[0]!.hasLooseBVar 0 || ia[3]!.hasLooseBVar 0 || dy.hasLooseBVar 0 then return none
    let α' := ia[0]!.lowerLooseBVars 1 1; let t := ia[3]!.lowerLooseBVars 1 1
    let instOk ← if !ia[2]!.hasLooseBVar 0 && a[2]! == ia[2]!.lowerLooseBVars 1 1 then pure true
      else withLocalDecl nx bix dx fun fvx =>
        withNewMCtxDepth <| isDefEq a[2]! (ia[2]!.instantiate1 fvx)
    unless instOk do return none
    let .const _ [uγ, uβ] := fn | return none
    let .const _ [uα, _] := ifn | return none
    let f2 := Expr.lam nx dx (Expr.lam ny (dy.lowerLooseBVars 1 1) bodyxy biy) bix
    let pf := mkAppN (mkConst ``Finset.sum_comm [uα, uβ, uγ])
      #[α', a[1]!, a[0]!, a[2]!, a[3]!, t, f2]
    let sw ← withLocalDecl ny biy α' fun fvy => do
      let bX ← withLocalDecl nx bix dx fun fvx =>
        return (bodyxy.instantiateRev #[fvx, fvy]).abstract #[fvx]
      let inner := mkApp5 fn a[0]! a[1]! a[2]! a[3]! (Expr.lam nx dx bX bix)
      return mkApp5 ifn α' a[1]! a[2]! t (Expr.lam ny α' (inner.abstract #[fvy]) biy)
    return some (sw, pf)
  | k + 1 => do
    let e := e.consumeMData
    unless e.isAppOfArity ``Finset.sum 5 do return none
    let fn := e.getAppFn; let a := e.getAppArgs
    let .lam nx dx body bix := a[4]! | return none
    withLocalDecl nx bix dx fun fvx => do
      let some (b', pfb) ← swapSumAt (body.instantiate1 fvx) k | return none
      return some (← mkSumCongr fn a[0]! a[1]! a[2]! a[3]! nx bix fvx b' pfb)

/-- Bubble the outer `Finset.sum` down through an already-sorted inner tower in `O(d)` swaps. -/
private partial def bubbleDown (e : Expr) (depth : Nat) : MetaM (Expr × Option Expr) := do
  if depth >= maxTowerDepth then return (e, none)
  let e := e.consumeMData
  unless e.isAppOfArity ``Finset.sum 5 do return (e, none)
  let a := e.getAppArgs
  let .lam _ _ bodyx _ := a[4]! | return (e, none)
  let bodyx := bodyx.consumeMData
  unless bodyx.isAppOfArity ``Finset.sum 5 do return (e, none)
  let ia := bodyx.getAppArgs
  if ia[0]!.hasLooseBVar 0 || ia[3]!.hasLooseBVar 0 then return (e, none)
  let α' := ia[0]!.lowerLooseBVars 1 1; let t := ia[3]!.lowerLooseBVars 1 1
  let α'R ← whnfR α'; let a0R ← whnfR a[0]!
  unless Expr.lt α'R a0R || (α'R == a0R && Expr.lt t a[3]!) do return (e, none)
  let some (swapped, pf1) ← swapSumAt e 0 | return (e, none)
  let sfn := swapped.getAppFn; let sa := swapped.getAppArgs
  let .lam ny dy inner biy := sa[4]! | return (swapped, some pf1)
  withLocalDecl ny biy dy fun fvy => do
    let (inner', pf2?) ← bubbleDown (inner.instantiate1 fvy) (depth + 1)
    match pf2? with
    | none => return (swapped, some pf1)
    | some pf2 =>
      let (res, hcongr) ← mkSumCongr sfn sa[0]! sa[1]! sa[2]! sa[3]! ny biy fvy inner' pf2
      return (res, some (← mkEqTrans pf1 hcongr))

/-- Phase 2: canonically sort nested independent `Finset.sum` towers via direct `O(d²)` insertion
sort across additive/unary/sum structure (bounded to `maxTowerDepth`). -/
private partial def sortSums (e : Expr) (depth : Nat := 0) : MetaM (Expr × Option Expr) := do
  let e := e.consumeMData
  unless hasFinsetSum e do return (e, none)
  if e.isAppOfArity ``Finset.sum 5 then
    if depth >= maxTowerDepth then return (e, none)
    let fn := e.getAppFn; let a := e.getAppArgs
    let .lam nx dx body bix := a[4]! | return (e, none)
    let (e1, pf1?) ← withLocalDecl nx bix dx fun fvx => do
      let bInst := body.instantiate1 fvx
      let (b', pfb?) ← sortSums bInst (depth + 1)
      match pfb? with
      | none => return (e, none)
      | some pfb =>
        let (e1, h) ← mkSumCongr fn a[0]! a[1]! a[2]! a[3]! nx bix fvx b' pfb
        return (e1, some h)
    let (e2, pf2?) ← bubbleDown e1 depth
    match pf1?, pf2? with
    | none, none => return (e, none)
    | some p1, none => return (e1, some p1)
    | none, some p2 => return (e2, some p2)
    | some p1, some p2 => return (e2, some (← mkEqTrans p1 p2))
  match_expr e with
  | HAdd.hAdd _ _ _ _ x y => sortBin e x y
  | HSub.hSub _ _ _ _ x y => sortBin e x y
  | HMul.hMul _ _ _ _ x y => sortBin e x y
  | HDiv.hDiv _ _ _ _ x y => sortBin e x y
  | HSMul.hSMul _ _ _ _ x y => sortBin e x y
  | Neg.neg _ _ x =>
    let (x', some px) ← sortSums x 0 | return (e, none)
    return (mkApp e.appFn! x', some (← mkCongrArg e.appFn! px))
  | _ => return (e, none)
where
  sortBin (e x y : Expr) : MetaM (Expr × Option Expr) := do
    let (x', px?) ← sortSums x 0; let (y', py?) ← sortSums y 0
    let f := e.appFn!.appFn!
    match px?, py? with
    | none, none => return (e, none)
    | some px, none => return (mkApp2 f x' y, some (← mkCongrFun (← mkCongrArg f px) y))
    | none, some py => return (mkApp2 f x y', some (← mkCongrArg (mkApp f x) py))
    | some px, some py => return (mkApp2 f x' y', some (← mkCongr (← mkCongrArg f px) py))

private def runSortSums (goal : MVarId) : MetaM MVarId :=
  goal.withContext do
    let target ← whnfR (← instantiateMVars (← goal.getType))
    let some (_, lhs, rhs) := target.consumeMData.eq? | return goal
    let (lhs', pL?) ← sortSums lhs
    let (rhs', pR?) ← sortSums rhs
    if pL?.isNone && pR?.isNone then return goal
    let res : Simp.Result := {
      expr := ← mkEq lhs' rhs'
      proof? := some (← match pL?, pR? with
        | some pL, some pR =>
          mkCongr (← mkCongrArg (target.appFn!.appFn!) pL) pR
        | some pL, none => mkCongrFun (← mkCongrArg (target.appFn!.appFn!) pL) rhs
        | none, some pR => mkCongrArg target.appFn! pR
        | none, none => unreachable!) }
    applySimpResultToTarget goal target res

/-- Phase 1: targeted `Simp` pass distributing/pushing linear ops into `Finset.sum` while skipping
subexpressions without `Finset.sum`. -/
private def runPushSimp (goal : MVarId) (collapseConst : Bool) : MetaM MVarId :=
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let mut thms : SimpTheorems := {}
    for nm in [``Finset.mul_sum, ``Finset.sum_mul, ``Finset.sum_div, ``Finset.smul_sum,
        ``Finset.sum_smul, ``Finset.sum_add_distrib, ``Finset.sum_sub_distrib,
        ``Finset.sum_const_zero, ``nsmul_eq_mul, ``smul_eq_mul] do
      thms ← thms.addConst nm
    if collapseConst then
      for nm in [``Finset.sum_const, ``Finset.card_univ] do
        thms ← thms.addConst nm
    thms ← thms.addConst ``Finset.sum_neg_distrib (inv := true)
    let ctx ← Simp.mkContext
      (config := { Simp.neutralConfig with
        beta := true, dsimp := true, zetaHave := false, letToHave := true })
      (simpTheorems := #[thms])
    let defPost := (Simp.mkDefaultMethodsCore #[]).post
    let methods : Simp.Methods := {
      pre := fun e =>
        return if collapseConst || hasFinsetSum e then .continue else .done { expr := e }
      post := fun e => do
        if let some r ← distSumStep? e then return .visit r
        defPost e }
    let (res, _) ← Simp.main target ctx (methods := methods)
    applySimpResultToTarget goal target res

/-- Run a tactic on an isolated goal without clobbering the caller's goal list. -/
private def runIsolated {α : Type} (g : MVarId) (k : TacticM α) : TacticM α := do
  let saved ← getGoals
  try setGoals [g]; k finally setGoals saved

/-- Close an equality goal using structural `rfl`, `ring`, `abel`, or after `smul` expansion. -/
private def closeByRingOrAbel (goal : MVarId) : TacticM Bool := do
  let fast ← goal.withContext do
    if let some (_, l, r) := (← instantiateMVars (← goal.getType)).consumeMData.eq? then
      if l == r then goal.refl; return true
    return false
  if fast then return true
  let tryTac (tac : TacticM Unit) : TacticM Bool := runIsolated goal do
    let s ← saveState
    try
      tac
      if (← getUnsolvedGoals).isEmpty then return true
      restoreState s; return false
    catch _ => restoreState s; return false
  for tac in [
    `(tactic| ring1), `(tactic| abel),
    `(tactic| (simp only [smul_eq_mul, nsmul_eq_mul]; ring1)),
    `(tactic| (simp only [smul_add, smul_sub, add_smul, sub_smul, smul_neg, neg_smul,
      smul_eq_mul, nsmul_eq_mul]; abel))] do
    if ← tryTac (evalTactic (← tac)) then return true
  return false

/-- Extract a leading nested `Finset.sum` tower (up to `maxTowerDepth`). -/
private partial def extractTower (e : Expr) (depth : Nat := 0) : Array SumBinder × Expr :=
  if depth >= maxTowerDepth then (#[], e)
  else
    let e := e.consumeMData
    if e.isAppOfArity ``Finset.sum 5 then
      let a := e.getAppArgs
      let (nm, body) := match a[4]! with
        | .lam n _ b _ => (n, b)
        | f => (`x, mkApp (f.liftLooseBVars 0 1) (.bvar 0))
      let (rest, leaf) := extractTower body (depth + 1)
      (#[(e.getAppFn, a[0]!, a[1]!, a[2]!, a[3]!, nm)] ++ rest, leaf)
    else (#[], e)

private def rebuildTower (tw : Array SumBinder) (body : Expr) : Expr :=
  tw.foldr (init := body) fun (fn, α, β, inst, s, nm) acc =>
    mkApp5 fn α β inst s (Expr.lam nm α acc .default)

private def towerEq (t₁ t₂ : Array SumBinder) : MetaM Bool := do
  if t₁.size != t₂.size then return false
  let rec go (i : Nat) (fvs : Array Expr) : MetaM Bool := do
    if h : i < t₁.size then
      let (_, α₁, _, _, s₁, _) := t₁[i]; let (_, α₂, _, _, s₂, _) := t₂[i]!
      let α₁' := α₁.instantiateRev fvs; let α₂' := α₂.instantiateRev fvs
      let s₁' := s₁.instantiateRev fvs; let s₂' := s₂.instantiateRev fvs
      let ok ← withNewMCtxDepth <| withTransparency .reducible do
        return (← isDefEq α₁' α₂') && (← isDefEq s₁' s₂')
      if !ok then return false
      withLocalDeclD `x α₁' fun x => go (i + 1) (fvs.push x)
    else return true
  go 0 #[]

private partial def collectSummands (e : Expr) (neg : Bool := false) : Array (Bool × Expr) :=
  let e := e.consumeMData
  match_expr e with
  | HAdd.hAdd _ _ _ _ a b => collectSummands a neg ++ collectSummands b neg
  | HSub.hSub _ _ _ _ a b => collectSummands a neg ++ collectSummands b (!neg)
  | Neg.neg _ _ a => collectSummands a (!neg)
  | _ => #[(neg, e)]

private partial def peelClose (step : TacticM Unit) (g : MVarId) (k : Nat) : TacticM Bool := do
  if k == 0 then closeByRingOrAbel g
  else runIsolated g do
    let s ← saveState
    try
      step
      let [g'] ← getUnsolvedGoals | restoreState s; return false
      if ← peelClose step g' (k - 1) then return true
      restoreState s; return false
    catch _ => restoreState s; return false

/-- Prove `sumL = sumR` via `Finset.sum_congr rfl` + `ring`/`abel`, with bounded equal-domain
`Finset.sum_comm` fallback. -/
private def proveTowerEq? (lhs rhs : Expr) (depth : Nat) : TacticM (Option Expr) := do
  let step : TacticM Unit := do evalTactic (← `(tactic| refine Finset.sum_congr rfl fun _ _ => ?_))
  let mvar ← mkFreshExprMVar (← mkEq lhs rhs)
  if ← peelClose step mvar.mvarId! depth then return some (← instantiateMVars mvar)
  if depth >= 2 then
    let (tw, _) := extractTower lhs
    let mut eqPos : Array Nat := #[]
    for r in [:tw.size - 1] do
      let (_, α₁, _, _, s₁, _) := tw[r]!; let (_, α₂, _, _, s₂, _) := tw[r + 1]!
      if !α₂.hasLooseBVar 0 && !s₂.hasLooseBVar 0 then
        let α₂' := α₂.lowerLooseBVars 1 1; let s₂' := s₂.lowerLooseBVars 1 1
        let sameDom ← if α₁ == α₂' && s₁ == s₂' then pure true
          else if !α₁.hasLooseBVars && !α₂'.hasLooseBVars && !s₁.hasLooseBVars && !s₂'.hasLooseBVars
            then withNewMCtxDepth <| withTransparency .reducible do
              return (← isDefEq α₁ α₂') && (← isDefEq s₁ s₂')
          else pure false
        if sameDom then eqPos := eqPos.push r
    let tryPerm (swaps : List Nat) : TacticM (Option Expr) := do
      let mut cur := lhs
      let mut pf? : Option Expr := none
      for r in swaps do
        let some (cur', pfStep) ← swapSumAt cur r | return none
        cur := cur'
        pf? ← match pf? with
          | none => pure (some pfStep)
          | some p => some <$> mkEqTrans p pfStep
      let some pfSwap := pf? | return none
      let mvar ← mkFreshExprMVar (← mkEq cur rhs)
      if ← peelClose step mvar.mvarId! depth then
        return some (← mkEqTrans pfSwap (← instantiateMVars mvar))
      return none
    let mut tries := 0
    for r in eqPos do
      if tries >= 6 then break
      tries := tries + 1
      if let some pf ← tryPerm [r] then return some pf
      if eqPos.contains (r + 1) then
        for seq in [[r, r + 1], [r + 1, r], [r, r + 1, r]] do
          tries := tries + 1
          if let some pf ← tryPerm seq then return some pf
  return none

private def proveTowerZero? (e : Expr) (depth : Nat) : TacticM (Option Expr) := do
  let some zero ← observing? (mkAppOptM ``OfNat.ofNat #[← inferType e, mkRawNatLit 0, none])
    | return none
  let step : TacticM Unit := do evalTactic (← `(tactic| refine Finset.sum_eq_zero fun _ _ => ?_))
  let mvar ← mkFreshExprMVar (← mkEq e zero)
  if ← peelClose step mvar.mvarId! depth then return some (← instantiateMVars mvar)
  return none

private def rwMainWith (pf : Expr) : TacticM Bool := do
  if (← getUnsolvedGoals).isEmpty then return true
  let hName ← mkFreshUserName `hsum
  let (_, g') ← (← getMainGoal).note hName pf
  setGoals [g']
  let id := mkIdent hName
  try evalTactic (← `(tactic| rw [$id:ident])) catch _ => pure ()
  return (← getUnsolvedGoals).isEmpty

/-- Group an expression's additive summands by canonical binder tower and merge each group,
proving `e = mrgExpr` by expanding the merged sums and closing the outer AC equality. -/
private def groupSide (e : Expr) :
    TacticM (Option (Expr × Expr × Array (Array SumBinder × Expr))) := do
  let mut nonSum : Array (Bool × Expr) := #[]
  let mut buckets : Array (Array SumBinder × Array (Bool × Expr)) := #[]
  for (neg, term) in collectSummands e do
    let (tw, body) := extractTower term
    if tw.isEmpty then nonSum := nonSum.push (neg, term)
    else
      let mut placed := false
      for idx in [:buckets.size] do
        if ← towerEq buckets[idx]!.1 tw then
          buckets := buckets.set! idx (buckets[idx]!.1, buckets[idx]!.2.push (neg, body))
          placed := true; break
      if !placed then buckets := buckets.push (tw, #[(neg, body)])
  let combineSigned (terms : Array (Bool × Expr)) : MetaM (Option Expr) := do
    if terms.isEmpty then return none
    let mut acc ← if terms[0]!.1 then mkAppM ``Neg.neg #[terms[0]!.2] else pure terms[0]!.2
    for idx in [1:terms.size] do
      let (n, t) := terms[idx]!
      acc ← if n then mkAppM ``HSub.hSub #[acc, t] else mkAppM ``HAdd.hAdd #[acc, t]
    return some acc
  let mut groups : Array (Array SumBinder × Expr) := #[]
  for (tw, items) in buckets do
    let rec buildBody (i : Nat) (fvs : Array Expr) : MetaM (Option Expr) := do
      if h : i < tw.size then
        let (_, α, _, _, _, nm) := tw[i]
        withLocalDeclD nm (α.instantiateRev fvs) fun fv => buildBody (i + 1) (fvs.push fv)
      else
        let some comb ← combineSigned (items.map fun (n, b) => (n, b.instantiateRev fvs))
          | return none
        return some (comb.abstract fvs)
    let some mergedBody ← buildBody 0 #[] | return none
    groups := groups.push (tw, rebuildTower tw mergedBody)
  let some mrgExpr ← combineSigned (nonSum ++ groups.map fun (_, m) => (false, m)) | return none
  let g ← mkFreshExprMVar (← mkEq e mrgExpr)
  let ok ← runIsolated g.mvarId! do
    let st ← saveState
    try
      try evalTactic (← `(tactic| simp only
        [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]))
      catch _ => pure ()
      if (← getUnsolvedGoals).isEmpty then return true
      if ← closeByRingOrAbel (← getMainGoal) then return true
      restoreState st; return false
    catch _ => restoreState st; return false
  unless ok do return none
  let pf ← mkExpectedTypeHint (← instantiateMVars g) (← mkEq e mrgExpr)
  return some (mrgExpr, pf, groups)

/-- `sum_ring` closes equalities of multilinear `Finset.sum` expressions over commutative
semirings, commutative rings, fields, and modules.

* `sum_ring [d₁, …]` runs `simp only [d₁, …]` on the goal before and after sum expansion. -/
syntax (name := sumRing) "sum_ring" (" [" (simpStar <|> simpErase <|> simpLemma),* "]")? : tactic

elab_rules : tactic
  | `(tactic| sum_ring $[[$args,*]]?) => focus do
    let runUserSimp : TacticM Unit := do
      if let some args := args then
        let elems := args.getElems
        try evalTactic (← `(tactic| simp only [$elems,*])) catch _ => pure ()
    runUserSimp
    if (← getUnsolvedGoals).isEmpty then return
    let goal ← getMainGoal
    let target ← goal.withContext do whnfR (← instantiateMVars (← goal.getType))
    let some (_, lhs0, rhs0) := target.consumeMData.eq?
      | throwError "sum_ring: expected an equality goal, got\n{target}"
    unless hasFinsetSum lhs0 || hasFinsetSum rhs0 do
      throwError "sum_ring: no `Finset.sum` found in goal; use `ring` or `abel` directly"
    let runCore (collapseConst : Bool) : TacticM Bool := do
      let g ← runPushSimp (← getMainGoal) collapseConst
      let g ← runSortSums g
      setGoals [g]
      runUserSimp
      if (← getUnsolvedGoals).isEmpty then return true
      let g ← getMainGoal
      g.withContext do
        let some (_, lhs, rhs) := (← whnfR (← instantiateMVars (← g.getType))).consumeMData.eq?
          | return false
        if lhs == rhs then g.refl; return true
        let (twL, _) := extractTower lhs; let (twR, _) := extractTower rhs
        if !twL.isEmpty && (← towerEq twL twR) then
          if let some pf ← proveTowerEq? lhs rhs twL.size then g.assign pf; return true
        if ← closeByRingOrAbel g then return true
        let some (_, pfL, grpsL) ← groupSide lhs | return false
        let some (_, pfR, grpsR) ← groupSide rhs | return false
        setGoals [g]
        if ← rwMainWith pfL then return true
        if ← rwMainWith pfR then return true
        let mut matchedR : Array Bool := Array.replicate grpsR.size false
        for (tw, eL) in grpsL do
          let mut found := false
          for j in [:grpsR.size] do
            if !matchedR[j]! && (← towerEq tw grpsR[j]!.1) then
              matchedR := matchedR.set! j true; found := true
              if let some pf ← proveTowerEq? eL grpsR[j]!.2 tw.size then
                if ← rwMainWith pf then return true
              break
          if !found then
            if let some pf ← proveTowerZero? eL tw.size then if ← rwMainWith pf then return true
        for j in [:grpsR.size] do
          if !matchedR[j]! then
            if let some pf ← proveTowerZero? grpsR[j]!.2 grpsR[j]!.1.size then
              if ← rwMainWith pf then return true
        closeByRingOrAbel (← getMainGoal)
    let saved ← saveState
    if ← runCore false then return
    restoreState saved
    if ← runCore true then return
    throwError
      "sum_ring: could not close equality after `Finset.sum` normalization:\n{← getMainGoal}"

end Cslib.Tactic.SumRing

end
