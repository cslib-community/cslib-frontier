/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Inequality automation for `Finset.sum` bounds

`sum_bound` closes `≤` inequalities involving `Finset.sum` expressions over ordered semirings,
ordered rings, fields, and normed groups. Optional bracket arguments `sum_bound [a₁, …]` accept
rewrite lemmas, definitions to unfold, and local or polymorphic global inequality/nonnegativity
hints.

## Main definitions

* `sum_bound`: close a `Finset.sum` `≤` inequality, with optional `[a₁, …]` rewrites and hints.
-/

public meta section

namespace Cslib.Tactic.SumBound

open Lean Meta Elab Tactic

/-- `sum_bound` closes `≤` inequalities involving `Finset.sum` expressions.

* `sum_bound [a₁, …]` accepts rewrite lemmas, definitions to unfold, and inequality / nonnegativity
  / membership / subset hints (local terms or polymorphic global theorems). -/
syntax (name := sumBound) "sum_bound" (" [" term,* "]")? : tactic

private structure Ctx where
  simpElems : Array (TSyntax `Lean.Parser.Tactic.simpLemma) := #[]
  globalHints : Array Name := #[]
  hintFVars : Array FVarId := #[]
  valTy? : Option Expr := none
  leInst? : Option Expr := none
  acmInst? : Option Expr := none
  preorder? : Option Expr := none

private def hasFinsetSum (e : Expr) : Bool := (e.find? (·.isAppOfArity ``Finset.sum 5)).isSome
private def hasIte (e : Expr) : Bool := (e.find? (·.isAppOf ``ite)).isSome
private def isUserDecl (d : LocalDecl) : Bool := !d.isImplementationDetail && !d.isAuxDecl
private def mkMVar (ty : Expr) : MetaM Expr := mkFreshExprSyntheticOpaqueMVar ty

private partial def rawNatVal? (e : Expr) : Option Nat :=
  match e.cleanupAnnotations with
  | .lit (.natVal n) => some n
  | t => if t.isAppOfArity ``OfNat.ofNat 3 then (t.getArg! 1).cleanupAnnotations.rawNatLit?
    else if t.isAppOfArity ``Nat.rawCast 3 || t.isAppOfArity ``Nat.cast 3 then
      rawNatVal? (t.getArg! 2) else none

private structure ScanState where
  eval : Std.HashMap Expr (Option (Nat × Nat)) := {}
  free : Std.HashMap (Expr × Nat) Bool := {}
  bad : Std.HashMap Expr Bool := {}
  steps : Nat := 0

private abbrev ScanM := StateT ScanState MetaM
private def letVal? (fv : FVarId) : MetaM (Option Expr) := do
  (((← getLCtx).find? fv).bind LocalDecl.value?).mapM instantiateMVars
private def scanTick : ScanM Bool := do
  let st ← get; if st.steps ≥ 50000 then return true
  set { st with steps := st.steps + 1 }; return false
private def isLibModule (env : Environment) (nm : Name) : Bool :=
  match env.getModuleIdxFor? nm with
  | some idx => env.header.moduleNames[idx]!.getRoot ∈ [`Init, `Std, `Batteries, `Mathlib]
  | none => false
private def unfoldReducible? (t : Expr) (cvis : NameSet) : MetaM (Option (Name × Expr)) := do
  let .const nm lvls := t.getAppFn | return none
  let env ← getEnv
  if cvis.contains nm || isLibModule env nm then return none
  if !(← isReducible nm) then return none
  let some (.defnInfo di) := env.find? nm | return none
  return some (nm, mkAppN (di.value.instantiateLevelParams di.levelParams lvls) t.getAppArgs)
private def betaStep? (t : Expr) : Option (Name × Expr × Expr × (Expr → Expr)) :=
  match t with
  | .letE n ty v b _ => some (n, ty, v, b.instantiate1)
  | _ => match t.getAppFn with
    | .lam n d body _ => if !t.isApp then none else
      let args := t.getAppArgs
      some (n, d, args[0]!, fun fv => mkAppN (body.instantiate1 fv) (args.extract 1 args.size))
    | _ => none

private def evalBinNat (op va ba vb bb : Nat) : Option (Nat × Nat) :=
  let mk (n : Nat) := some (min 201 n, if n == 0 then 0 else min 257 (n.log2 + 1))
  match op with
  | 0 => if vb == 0 then some (1, 1) else if va ≤ 1 then some (va, va) else
      let bits := if va == 2 then vb + 1 else ba * vb
      if vb > 200 || bits > 256 then some (201, 257)
      else some ((List.range vb).foldl (fun p _ => min 201 (p * va)) 1, min 257 bits)
  | 1 => if va ≤ 200 && vb ≤ 200 then mk (va + vb) else some (201, min 257 (max ba bb + 1))
  | 2 => if va == 0 || vb == 0 then some (0, 0)
      else if va ≤ 200 && vb ≤ 200 then mk (va * vb) else some (201, min 257 (ba + bb))
  | 3 => if va ≤ 200 && vb ≤ 200 then mk (va - vb) else if vb ≤ 200 then some (201, ba) else none
  | 4 => if va == 0 then some (0, 0) else if vb > 200 || ba + vb > 256 then some (201, 257)
      else some (if va ≤ 200 && vb ≤ 8 then min 201 (va <<< vb) else 201, min 257 (ba + vb))
  | 5 => if vb > 200 || vb ≥ ba then some (0, 0) else if va ≤ 200 then mk (va >>> vb)
      else some (if ba - vb > 8 then 201 else min 201 (1 <<< (ba - vb)), ba - vb)
  | 6 => if vb == 0 then some (0, 0) else if va ≤ 200 && vb ≤ 200 then mk (va / vb)
      else if ba > bb + 8 then some (201, ba - bb) else none
  | _ => none

/-- Evaluate concrete ground `Nat` terms to `(val_cap_201, bits_cap_257)` (`none` = symbolic).
Memoized in `ScanM` with `withLetDecl` let/beta sharing and `@[reducible]` unfolding. -/
private partial def evalNatInfoM (e : Expr) (vis : FVarIdSet := {}) (cvis : NameSet := {}) :
    ScanM (Option (Nat × Nat)) := do
  let t := e.cleanupAnnotations
  if cvis.isEmpty then if let some r := (← get).eval[t]? then return r
  if ← scanTick then return none
  let cache r := do
    if cvis.isEmpty then modify fun s => { s with eval := s.eval.insert t r }
    return r
  if let some n := rawNatVal? t then
    return ← cache (some (min 201 n, if n == 0 then 0 else min 257 (n.log2 + 1)))
  let a := t.getAppArgs; let fn := t.getAppFn.constName?
  if a.size == 1 && (fn == some ``Nat.succ || fn == some ``Nat.pred) then
    return ← cache ((← evalNatInfoM a[0]! vis cvis).map fun (v, b) =>
      if fn == some ``Nat.succ then
        if v < 200 then (v + 1, (v + 1).log2 + 1) else (201, min 257 (b + 1))
      else if v ≤ 200 then (v - 1, if v ≤ 1 then 0 else (v - 1).log2 + 1) else (201, b))
  let op? := match fn, a.size with
    | some ``Nat.pow, 2 | some ``HPow.hPow, 6 => some 0
    | some ``Nat.add, 2 | some ``HAdd.hAdd, 6 => some 1
    | some ``Nat.mul, 2 | some ``HMul.hMul, 6 => some 2
    | some ``Nat.sub, 2 | some ``HSub.hSub, 6 => some 3
    | some ``Nat.div, 2 | some ``HDiv.hDiv, 6 => some 6
    | some ``Nat.shiftLeft, 2 | some ``ShiftLeft.shiftLeft, 4 | some ``HShiftLeft.hShiftLeft, 6 =>
      some 4
    | some ``Nat.shiftRight, 2 | some ``ShiftRight.shiftRight, 4
    | some ``HShiftRight.hShiftRight, 6 => some 5
    | _, _ => none
  if let some op := op? then
    let some (va, ba) ← evalNatInfoM a[a.size - 2]! vis cvis | return ← cache none
    let some (vb, bb) ← evalNatInfoM a[a.size - 1]! vis cvis | return ← cache none
    return ← cache (evalBinNat op va ba vb bb)
  if let some (n, ty, v, mkBody) := betaStep? t then
    return ← cache (← withLetDecl n ty v fun fv => evalNatInfoM (mkBody fv) vis cvis)
  if let .fvar fv := t then
    if !vis.contains fv then
      if let some v ← letVal? fv then return ← cache (← evalNatInfoM v (vis.insert fv) {})
    return ← cache none
  if let some (nm, u) ← unfoldReducible? t cvis then
    return ← cache (← evalNatInfoM u vis (cvis.insert nm))
  return ← cache none

private partial def hasFreeVarM (e : Expr) (bd : Nat := 0) (vis : FVarIdSet := {}) :
    ScanM Bool := do
  let t := e.cleanupAnnotations
  if let some r := (← get).free[(t, bd)]? then return r
  if ← scanTick then return false
  let r ← match t with
    | .bvar idx => pure (Nat.ble bd idx)
    | .mvar m => if ← m.isAssigned then hasFreeVarM (← instantiateMVars t) bd vis else pure true
    | .fvar fv => if vis.contains fv then pure false else
      match ← letVal? fv with | some v => hasFreeVarM v 0 (vis.insert fv) | none => pure true
    | .app f a => hasFreeVarM f bd vis <||> hasFreeVarM a bd vis
    | .lam _ d b _ | .forallE _ d b _ => hasFreeVarM d bd vis <||> hasFreeVarM b (bd + 1) vis
    | .letE _ ty v b _ =>
      hasFreeVarM ty bd vis <||> hasFreeVarM v bd vis <||> hasFreeVarM b (bd + 1) vis
    | _ => pure false
  modify fun s => { s with free := s.free.insert (t, bd) r }; return r

private partial def isSafeLibInst (env : Environment) (e : Expr) : Bool :=
  let c := e.cleanupAnnotations.headBeta
  if c.isAppOfArity ``instOfNatNat 1 || c.isAppOfArity ``instOfNat 1 then true
  else match c with
  | .lit _ | .sort _ => true
  | .const nm _ =>
    if let some (.ctorInfo _) := env.find? nm then false
    else isLibModule env nm && nm.getRoot ∉ [`OrderDual, `Lex, `Multiplicative, `Additive]
  | .app f a => isSafeLibInst env f && isSafeLibInst env a
  | _ => false
private def isNatOrIntType (e : Expr) : Bool :=
  let c := e.cleanupAnnotations; c.isConstOf ``Nat || c.isConstOf ``Int
private def nonCanonArithInst? (t : Expr) : Option Expr :=
  let a := t.getAppArgs
  match t.getAppFn.constName?, a.size with
  | some ``HAdd.hAdd, 6 | some ``HSub.hSub, 6 | some ``HMul.hMul, 6 | some ``HDiv.hDiv, 6
  | some ``HMod.hMod, 6 | some ``HPow.hPow, 6 | some ``HShiftLeft.hShiftLeft, 6
  | some ``HShiftRight.hShiftRight, 6 =>
    if isNatOrIntType a[0]! || isNatOrIntType a[2]! then some a[3]! else none
  | some ``Add.add, 4 | some ``Sub.sub, 4 | some ``Mul.mul, 4 | some ``Div.div, 4
  | some ``Mod.mod, 4 | some ``Pow.pow, 4 | some ``ShiftLeft.shiftLeft, 4
  | some ``ShiftRight.shiftRight, 4 | some ``LE.le, 4 | some ``LT.lt, 4 | some ``Dvd.dvd, 4
  | some ``Neg.neg, 3 | some ``Nat.cast, 3 | some ``NatCast.natCast, 3 =>
    if isNatOrIntType a[0]! then some a[1]! else none
  | some ``OfNat.ofNat, 3 => if isNatOrIntType a[0]! then some a[2]! else none
  | _, _ => none

/-- Unified memoized AST guard: checks huge ground powers/shifts/products/sums (`checkPow`) and/or
non-canonical `Nat`/`Int` arithmetic instances (`checkCanon`), following `let`s, beta-redexes, and
`@[reducible]` defs with step-bounded `ScanM` memoization. -/
private partial def scanUnsafeM (checkPow checkCanon : Bool) (e : Expr)
    (vis : FVarIdSet := {}) (cvis : NameSet := {}) : ScanM Bool := do
  let t := e.cleanupAnnotations
  if cvis.isEmpty then if let some r := (← get).bad[t]? then return r
  if ← scanTick then return true
  let cache r := do
    if cvis.isEmpty then modify fun s => { s with bad := s.bad.insert t r }
    return r
  let go e' vis' cvis' := scanUnsafeM checkPow checkCanon e' vis' cvis'
  if checkCanon then
    if let some inst := nonCanonArithInst? t then
      if !isSafeLibInst (← getEnv) (← instantiateMVars inst) then return ← cache true
  if checkPow then
    if let .lit (.natVal n) := t then if n > 1000000000000000 then return ← cache true
    let a := t.getAppArgs; let fn := t.getAppFn.constName?
    let op? := match fn, a.size with
      | some ``Nat.pow, 2 | some ``Nat.shiftLeft, 2 | some ``Nat.shiftRight, 2 => some none
      | some ``HPow.hPow, 6 =>
        if a[1]!.cleanupAnnotations.isConstOf ``Nat then some none else none
      | some ``ShiftLeft.shiftLeft, 4 | some ``ShiftRight.shiftRight, 4
      | some ``HShiftLeft.hShiftLeft, 6 | some ``HShiftRight.hShiftRight, 6 =>
        some (some a[a.size - 3]!)
      | _, _ => none
    if let some inst? := op? then
      if let some inst := inst? then
        if !isSafeLibInst (← getEnv) (← instantiateMVars inst) then return ← cache true
      let exp := a.back!
      match ← evalNatInfoM exp vis cvis with
      | some (v, _) => if v > 200 then return ← cache true
      | none => if !(← hasFreeVarM exp 0 vis) then return ← cache true
      if let some (_, bits) ← evalNatInfoM t vis cvis then if bits > 256 then return ← cache true
    if (a.size == 2 && fn ∈ [some ``Nat.mul, some ``Nat.add]) ||
        (a.size == 6 && fn ∈ [some ``HMul.hMul, some ``HAdd.hAdd] && isNatOrIntType a[0]!) then
      if let some (_, bits) ← evalNatInfoM t vis cvis then if bits > 256 then return ← cache true
  if let some (n, ty, v, mkBody) := betaStep? t then
    if ← go ty vis cvis <||> go v vis cvis then return ← cache true
    return ← cache (← withLetDecl n ty v fun fv => go (mkBody fv) vis cvis)
  if let some (nm, u) ← unfoldReducible? t cvis then
    return ← cache (← go u vis (cvis.insert nm) <||> t.getAppArgs.anyM (go · vis cvis))
  let r ← match t with
    | .fvar fv => if vis.contains fv then pure false else
      match ← letVal? fv with | some v => go v (vis.insert fv) {} | none => pure false
    | .app _ _ => go t.getAppFn vis cvis <||> t.getAppArgs.anyM (go · vis cvis)
    | .lam _ f a _ | .forallE _ f a _ => go f vis cvis <||> go a vis cvis
    | _ => pure false
  cache r

private def goalType (g : MVarId) : MetaM Expr := g.withContext do instantiateMVars (← g.getType)
private def hasLargePow (e : Expr) : MetaM Bool := (scanUnsafeM true false e).run' {}
private def ctxHasUnsafeArith (g : MVarId) : MetaM Bool := g.withContext <|
  (show ScanM Bool from do
    if ← scanUnsafeM true true (← instantiateMVars (← g.getType)) then return true
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      if ← scanUnsafeM true true (← instantiateMVars d.type) then return true
      if let some v := d.value? then
        if ← scanUnsafeM true true (← instantiateMVars v) then return true
    return false).run' {}
private def isNatOrIntGoal (g : MVarId) : MetaM Bool := g.withContext do
  let ty := (← whnfR (← instantiateMVars (← g.getType))).consumeMData
  return ((ty.le?.map (·.1)) <|> (ty.lt?.map (·.1)) <|> (ty.eq?.map (·.1))).any isNatOrIntType
private def defEqRed (a b : Expr) : MetaM Bool := do
  if a.consumeMData == b.consumeMData then return true
  if ← hasLargePow a <||> hasLargePow b then return false
  withNewMCtxDepth <| withTransparency .reducible (isDefEq a b)
private def goalLeInst? (g : MVarId) : MetaM (Option (Expr × Expr × Expr × Expr)) :=
  g.withContext do
  let ty := (← whnfR (← instantiateMVars (← g.getType))).consumeMData
  if !ty.isAppOfArity ``LE.le 4 then return none
  let a := ty.getAppArgs; return some (a[0]!, a[1]!, a[2]!, a[3]!)
private def goalLe? (g : MVarId) : MetaM (Option (Expr × Expr)) :=
  return (← goalLeInst? g).map fun (_, _, l, r) => (l, r)
private def mkLeWith (ty leInst l r : Expr) : MetaM Expr :=
  return mkApp4 (mkConst ``LE.le [← getDecLevel ty]) ty leInst l r
private def mkLeCtx (ctx : Ctx) (l r : Expr) : MetaM (Option Expr) := do
  let ty ← inferType l
  if let (some vty, some leI) := (ctx.valTy?, ctx.leInst?) then
    if ← defEqRed ty vty then return some (← mkLeWith ty leI l r)
  observing? (mkAppM ``LE.le #[l, r])
private def ctxPreorder? (ctx : Ctx) (ty : Expr) : MetaM (Option Expr) := do
  if let (some vty, some p) := (ctx.valTy?, ctx.preorder?) then
    if ← defEqRed ty vty then return some p
  return none

private def findPreorderMatching (ty leInst : Expr) : MetaM (Option Expr) := do
  let u ← getDecLevel ty
  if leInst.consumeMData.isAppOfArity ``Preorder.toLE 2 then
    return some (leInst.consumeMData.getArg! 1)
  let toP i := mkApp2 (mkConst ``PartialOrder.toPreorder [u]) ty i
  for (cls, f) in [(``Preorder, id), (``PartialOrder, toP),
      (``LinearOrder, fun lo => toP (mkApp2 (mkConst ``LinearOrder.toPartialOrder [u]) ty lo))] do
    if let some inst ← observing? (synthInstance (mkApp (mkConst cls [u]) ty)) then
      let p := f inst
      if ← withNewMCtxDepth <| withTransparency .instances
          (isDefEq (mkApp2 (mkConst ``Preorder.toLE [u]) ty p) leInst) then return some p
  return none

private def mkZeroWith (ty : Expr) (acm? : Option Expr := none) : MetaM (Option Expr) := do
  if let some acm := acm? then
    let u ← getDecLevel ty
    let z := mkApp2 (mkConst ``AddMonoid.toZero [u]) ty
      (mkApp2 (mkConst ``AddCommMonoid.toAddMonoid [u]) ty acm)
    return some (mkApp3 (mkConst ``OfNat.ofNat [u]) ty (mkRawNatLit 0)
      (mkApp2 (mkConst ``Zero.toOfNat0 [u]) ty z))
  return (← observing? (mkAppOptM ``Zero.zero #[some ty, none])) <|>
    (← observing? (mkAppOptM ``OfNat.ofNat #[some ty, some (mkRawNatLit 0), none]))

private def mkOneOf (ty : Expr) : MetaM (Option Expr) := do
  return (← observing? (mkAppOptM ``OfNat.ofNat #[some ty, some (mkRawNatLit 1), none])) <|>
    (← observing? (mkAppOptM ``One.one #[some ty, none]))

private def sumBody (a : Array Expr) : Name × Expr × Expr × BinderInfo :=
  match a[4]! with
  | .lam nx dx body bix => (nx, dx, body, bix)
  | f => (`x, a[0]!, mkApp (f.liftLooseBVars 0 1) (.bvar 0), .default)
private def withSumBinder {α : Type} (a : Array Expr)
    (k : Name → BinderInfo → Expr → Expr → Expr → TacticM α) : TacticM α := do
  let (nx, dx, body, bix) := sumBody a
  withLocalDecl nx bix dx fun fvx => do
    withLocalDeclD `hx (← mkAppM ``Membership.mem #[a[3]!, fvx]) fun fvhx =>
      k nx bix fvx fvhx (body.instantiate1 fvx)
private def isUnivFinset (α s : Expr) : MetaM Bool :=
  return (← observing? do guard (← defEqRed s (← mkAppOptM ``Finset.univ #[some α, none]))).isSome
private def isZeroExpr (e : Expr) : Bool :=
  match e.consumeMData with
  | .lit (.natVal 0) => true
  | e => match_expr e with
    | Zero.zero _ _ => true
    | OfNat.ofNat _ n _ => n.rawNatLit? == some 0
    | _ => false
private def mkSimpCtx (fwd inv : List Name) : MetaM Simp.Context := do
  let env ← getEnv; let mut thms : SimpTheorems := {}
  for nm in fwd do if env.contains nm then thms ← thms.addConst nm
  for nm in inv do if env.contains nm then thms ← thms.addConst nm (inv := true)
  Simp.mkContext
    (config := { Simp.neutralConfig with beta := true, dsimp := true, zetaHave := false })
    (simpTheorems := #[thms])
private def cardSimpNames : List Name :=
  [``Finset.sum_const, ``Finset.sum_const_zero, ``Finset.card_univ, ``Fintype.card_fin,
    ``Finset.card_range, `Nat.card_Ico, `Fintype.card_fun, `Fintype.card_bool, `Fintype.card_prod,
    `Fintype.card_pi, `Fintype.card_coe, `Finset.card_powerset, ``nsmul_eq_mul, ``smul_eq_mul,
    ``one_smul, ``mul_one, ``one_mul, ``mul_zero, ``zero_mul, ``Nat.cast_id, ``Nat.cast_add,
    ``Nat.cast_one, ``Nat.cast_mul, ``Nat.cast_pow, ``Nat.cast_ofNat]
private def pullInvNames : List Name :=
  [``Finset.mul_sum, ``Finset.sum_mul, ``Finset.sum_div, `Finset.smul_sum, `Finset.sum_smul]

/-- Head-guarded definitional equality at `.instances` transparency: handles `NatCast`, `OfNat`,
`AddCommMonoid`, and `Fintype` instance mismatches without unfolding `Norm.norm` (e.g.
`Matrix.l2OpNorm`), huge `Nat.pow` terms, mismatched `FVar`/const heads, or non-instance defs. -/
private partial def safeIsDefEq (a b : Expr) : MetaM Bool := do
  let aC := a.consumeMData; let bC := b.consumeMData
  if aC == bC then return true
  if ← hasLargePow aC <||> hasLargePow bC then return false
  if ← withTransparency .reducible (isDefEq a b) then return true
  let normArg? (e : Expr) := match_expr e with | Norm.norm _ _ x => some x | _ => none
  match normArg? aC, normArg? bC with
  | some x, some y => return ← safeIsDefEq x y
  | some _, none => pure (bC.isMVar || bC.isFVar) <&&> withTransparency .instances (isDefEq a b)
  | none, some _ => pure (aC.isMVar || aC.isFVar) <&&> withTransparency .instances (isDefEq a b)
  | none, none =>
    let isNonLetFV (e : Expr) : MetaM Bool := do
      if let .fvar id := e.getAppFn then return (← id.getDecl).value?.isNone else return false
    if !aC.isMVar && !bC.isMVar then
      if ← (pure bC.getAppFn.isConst <&&> isNonLetFV aC) <||>
          (pure aC.getAppFn.isConst <&&> isNonLetFV bC) then return false
      if !(isZeroExpr aC && isZeroExpr bC) then
        if let (some ca, some cb) := (aC.getAppFn.constName?, bC.getAppFn.constName?) then
          if ca != cb then return false
    withTransparency .instances (isDefEq a b)

private def assignChecked (g : MVarId) (pf : Expr) : MetaM Bool := g.withContext do
  let pty := (← instantiateMVars (← inferType pf)).consumeMData
  let gty := (← goalType g).consumeMData
  if pty == gty then g.assign pf; return true
  if ← hasLargePow pty <||> hasLargePow gty then
    if pty.isAppOfArity ``LE.le 4 && gty.isAppOfArity ``LE.le 4 then
      let pa := pty.getAppArgs; let ga := gty.getAppArgs
      if pa[2]!.consumeMData == ga[2]!.consumeMData &&
          pa[3]!.consumeMData == ga[3]!.consumeMData then
        if ← withNewMCtxDepth (isDefEq pa[0]! ga[0]! <&&> isDefEq pa[1]! ga[1]!) then
          g.assign pf; return true
    return false
  if ← withNewMCtxDepth (isDefEq pty gty) then g.assign pf; return true else return false

private def noLeakedMVars (e : Expr) (innerDepth : Nat) : MetaM Bool := do
  let e ← instantiateMVars e; let mctx ← getMCtx
  for m in ← getMVars e do
    if (mctx.findDecl? m).all (·.depth >= innerDepth) then return false
  if e.hasLevelMVar then
    for lm in (collectLevelMVars {} e).result do
      if mctx.getLevelDepth lm >= innerDepth then return false
  return true

private def shadowClassNames : List Name :=
  [``LE, ``LT, ``Preorder, ``PartialOrder, ``LinearOrder, ``AddCommMonoid, ``AddMonoid, ``Add,
    ``Zero, ``OfNat, ``HAdd, ``HSub, ``HMul, ``HDiv, ``HMod, ``HPow, ``Sub, ``Mul, ``Div, ``Mod,
    ``Pow, ``Neg, ``Dvd, ``ShiftLeft, ``ShiftRight, ``HShiftLeft, ``HShiftRight]

/-- Clear non-dependent `Prop` hyps with metavariables, unused huge-power decls, unused shadowing
`let` instances, and unused non-canonical `Nat`/`Int` arith hyps (transitively in reverse order so
dependent hyps and `let`s peel cleanly). -/
private def clearUnsafeHyps (g : MVarId) (keepFVars : Array FVarId := #[]) : MetaM MVarId := do
  let toClear ← g.withContext do
    let ty0 ← instantiateMVars (← g.getType); let goalBig ← hasLargePow ty0
    (show ScanM (Array FVarId) from do
      let mut bad : FVarIdSet := {}; let mut acc : Array FVarId := #[]
      for d in ← getLCtx do
        let fv := d.fvarId
        if d.isImplementationDetail || keepFVars.contains fv then continue
        let dty ← instantiateMVars d.type; let dval? ← d.value?.mapM instantiateMVars
        let hasBadRef (e : Expr) := bad.any (e.containsFVar ·)
        let isShadow : MetaM Bool :=
          if d.value?.isSome then return (← isClass? dty).any shadowClassNames.contains
          else return false
        let kill ← if ty0.containsFVar fv then pure false else
          pure (hasBadRef dty) <||> liftM isShadow <||>
          (match dval? with
            | some v => pure (hasBadRef v) <||> scanUnsafeM (!goalBig) true v
            | none => pure false) <||> scanUnsafeM (!goalBig) true dty
        if kill then bad := bad.insert fv; acc := acc.push fv
        else if dty.hasMVar then if ← isProp dty then acc := acc.push fv
      return acc.reverse).run' {}
  toClear.foldlM (·.tryClear ·) g

/-- Run `k` with an isolated `Core.MessageLog`, returning `(val, hadErrors)` and restoring it. -/
private def withCleanLog {α : Type} (k : TacticM α) : TacticM (Except String (α × Bool)) := do
  let msgs ← Core.getMessageLog; Core.resetMessageLog
  let res ← try
    let v ← k; pure (Except.ok (v, (← Core.getMessageLog).hasErrors))
  catch ex =>
    pure (Except.error (← try ex.toMessageData.toString catch _ => pure "elaboration failed"))
  Core.setMessageLog msgs; return res

/-- Close `g` inside `withNewMCtxDepth` with isolated message log, `withoutRecover`,
`withoutErrToSorry`, and `clearUnsafeHyps` so outer metavariables and messages never leak. -/
private def tryCloseSafe (g : MVarId) (tac : MVarId → TacticM Bool) : TacticM Bool := do
  let saved ← getGoals
  let pf? ← g.withContext do
    let ty ← instantiateMVars (← g.getType)
    withNewMCtxDepth do
      let innerDepth := (← getMCtx).depth; let s0 ← saveState
      let res ← withCleanLog do
        let mv ← mkMVar ty; let m0 ← clearUnsafeHyps mv.mvarId!
        if ← withoutRecover (Term.withoutErrToSorry (tac m0)) then
          let pf ← instantiateMVars mv
          if !pf.hasSorry then if ← noLeakedMVars pf innerDepth then return some pf
        return none
      match res with | .ok (some pf, false) => return some pf | _ => restoreState s0; return none
  setGoals saved
  if let some pf := pf? then g.assign pf; return true
  return false

private def proveSafe (ty : Expr) (tac : MVarId → TacticM Bool) : TacticM (Option Expr) := do
  let mv ← mkMVar (← instantiateMVars ty)
  if ← tryCloseSafe mv.mvarId! tac then return some (← instantiateMVars mv) else return none
private def evalClose (m : MVarId) (stx : TSyntax `tactic) : TacticM Bool := do
  let s ← saveState
  match ← withCleanLog do
      setGoals [m]; withoutRecover (Term.withoutErrToSorry (evalTactic stx))
      return (← getUnsolvedGoals).isEmpty with
  | .ok (true, false) => return true | _ => restoreState s; return false
private def simpTargetWith (g : MVarId) (fwd inv : List Name) : TacticM (MVarId × Bool) :=
  g.withContext do
    let target ← instantiateMVars (← g.getType)
    if ← hasLargePow target then return (g, false)
    let (res, _) ← Simp.main target (← mkSimpCtx fwd inv) (methods := Simp.mkDefaultMethodsCore #[])
    if res.proof?.isNone then return (g, false)
    return (← applySimpResultToTarget g target res, true)
private def runUserSimp (ctx : Ctx) (g : MVarId) : TacticM MVarId := do
  if ctx.simpElems.isEmpty then return g
  if ← g.withContext (hasLargePow (← goalType g)) then return g
  let saved ← getGoals; let s ← saveState
  let res ← withCleanLog do
    setGoals [g]; let elems := ctx.simpElems
    withoutRecover (Term.withoutErrToSorry (evalTactic (← `(tactic| try simp only [$elems,*]))))
    match ← getUnsolvedGoals with | [g'] => return some g' | [] => return some g | _ => return none
  setGoals saved
  match res with | .ok (some g', false) => return g' | _ => restoreState s; return g
private def tryCloseTac (g : MVarId) (stx : TacticM (TSyntax `tactic)) : TacticM Bool :=
  tryCloseSafe g fun m => do evalClose m (← stx)

private def closeTrivial (g : MVarId) : TacticM Bool := do
  let big ← g.withContext do hasLargePow (← goalType g)
  if let some (ty, leI, l, r) ← goalLeInst? g then
    if ← g.withContext (defEqRed l r) then
      if let some p ← g.withContext (findPreorderMatching ty leI) then
        if let some pf ← g.withContext (observing? (mkAppOptM ``le_refl #[some ty, some p, some l]))
          then if ← assignChecked g pf then return true
    if big && isZeroExpr l && ty.consumeMData.isConstOf ``Nat then
      if let some pf ← g.withContext (observing? (mkAppM ``Nat.zero_le #[r])) then
        if ← assignChecked g pf then return true
  if big then return ← g.withContext do
    let ty ← goalType g
    for d in ← getLCtx do
      if isUserDecl d then
        if ← safeIsDefEq (← instantiateMVars d.type) ty <&&> assignChecked g d.toExpr then
          return true
    return false
  tryCloseTac g `(tactic| first
    | exact le_rfl | rfl | assumption | exact Nat.zero_le _ | exact Finset.mem_univ _)

private def closeMemHyps (g : MVarId) : TacticM Bool :=
  tryCloseSafe g fun m => m.withContext do
    if ← ctxHasUnsafeArith m then return false
    let mut fvars : Array FVarId := #[]
    for d in ← getLCtx do
      if isUserDecl d then
        if (← instantiateMVars d.type).consumeMData.isAppOf ``Membership.mem then
          fvars := fvars.push d.fvarId
    if fvars.isEmpty then
      if !(← goalType m).consumeMData.isAppOf ``Membership.mem then return false
    let sc ← mkSimpCtx [``Finset.mem_filter, ``Finset.mem_range, ``Finset.mem_Ico,
      ``Finset.mem_inter, ``Finset.mem_sdiff, ``Finset.mem_univ, ``true_and] []
    let (some (_, m'), _) ← simpGoal m sc (fvarIdsToSimp := fvars) | return true
    evalClose m' (← `(tactic| first | assumption | omega | linarith | tauto))

private def closeArithFast (g : MVarId) : TacticM Bool := do
  if ← closeTrivial g then return true
  if hasFinsetSum (← goalType g) then return false
  if ← tryCloseSafe g fun m => do
      if ← ctxHasUnsafeArith m then return false
      if ← isNatOrIntGoal m then if ← evalClose m (← `(tactic| omega)) then return true
      evalClose m (← `(tactic| linarith)) then return true
  closeMemHyps g

private def closeArith (g : MVarId) : TacticM Bool := do
  if hasFinsetSum (← goalType g) then
    if ← closeTrivial g then return true
    return ← tryCloseSafe g fun m => do
      if ← ctxHasUnsafeArith m then return false
      if ← evalClose m (← `(tactic| (apply le_of_eq; ring1))) then return true
      evalClose m (← `(tactic| linarith))
  if ← closeArithFast g then return true
  tryCloseSafe g fun m => do
    if ← ctxHasUnsafeArith m then return false
    for stx in [
        `(tactic| (apply le_of_eq; ring1)), `(tactic| nlinarith),
        `(tactic| (gcongr <;> first | assumption | positivity | omega | linarith)),
        `(tactic| (field_simp <;> first
          | exact le_rfl | rfl | ring1 | (apply le_of_eq; ring1)
          | positivity | linarith | nlinarith)),
        `(tactic| (push_cast <;> first
          | exact le_rfl | rfl | ring1 | (apply le_of_eq; ring1)
          | omega | linarith | nlinarith))] do
      if ← evalClose m (← stx) then return true
    return false
private def closeSubset (g : MVarId) : TacticM Bool :=
  tryCloseTac g `(tactic| first
    | assumption | exact Finset.subset_univ _ | exact Finset.filter_subset _ _)

/-- Match a local hypothesis or global hint proving `e ≤ rhs`, discharging side-condition
hypotheses safely without assigning outer metavariables. -/
private def matchBound (ctx : Ctx) (e : Expr) (wantRhs? : Option Expr := none) :
    TacticM (Option (Expr × Expr)) := do
  let lctx ← getLCtx; let mut cands : Array (Sum (Expr × Expr × Bool) Name) := #[]
  for decl? in lctx.decls.toArray.reverse do
    let some d := decl? | continue
    if !isUserDecl d then continue
    let dty ← instantiateMVars d.type
    if ← isProp dty then
      cands := cands.push (.inl (d.toExpr, dty,
        d.userName.getRoot == `hsb || ctx.hintFVars.contains d.fvarId))
  for nm in ctx.globalHints do cands := cands.push (.inr nm)
  let mut best : Option (Expr × Expr) := none
  for cand in cands do
    let res? ← observing? (withNewMCtxDepth do
      let innerDepth := (← getMCtx).depth
      let (val, ty, isHint) ← match cand with
        | .inl x => pure x
        | .inr nm => let c ← mkConstWithFreshMVarLevels nm; pure (c, ← inferType c, true)
      let (mvs, _, body) ← (if isHint then id else withTransparency .reducible)
        (forallMetaTelescopeReducing ty)
      let bodyC := body.consumeMData; guard (bodyC.isAppOfArity ``LE.le 4)
      let ba := bodyC.getAppArgs; let (bty, bleI, lhs, rhs) := (ba[0]!, ba[1]!, ba[2]!, ba[3]!)
      if let (some vty, some leI) := (ctx.valTy?, ctx.leInst?) then
        if ← defEqRed bty vty then
          guard (← withNewMCtxDepth <| withTransparency .instances (isDefEq bleI leI))
      guard (← safeIsDefEq lhs e)
      if let some wr := wantRhs? then guard (← safeIsDefEq rhs wr)
      for mv in mvs do
        if ← mv.mvarId!.isAssigned then continue
        let mty ← instantiateMVars (← mv.mvarId!.getType)
        if (← isClass? mty).isSome then
          let .some inst ← trySynthInstance mty | failure
          guard (← isDefEq mv inst)
        else
          guard (← isProp mty); let mut ok := false
          for h in lctx do
            if !isUserDecl h then continue
            if (← observing? do
              guard (← safeIsDefEq (← instantiateMVars h.type) mty)
              guard (← isDefEq mv h.toExpr)).isSome then ok := true; break
          if !ok then
            let some pf ← proveSafe mty closeArithFast | failure
            guard (← isDefEq mv pf)
      let rhs' ← instantiateMVars rhs; let pf ← instantiateMVars (mkAppN val mvs)
      guard (← noLeakedMVars rhs' innerDepth <&&> noLeakedMVars pf innerDepth)
      guard !(← safeIsDefEq rhs' e)
      return (rhs', pf))
    if let some res := res? then
      if wantRhs?.isSome || !hasFinsetSum res.1 then return some res
      if best.isNone then best := some res
  return best

/-- Prove `0 ≤ e` recursively through sums, `if`, `*`, `positivity`, and local/global hints. -/
private partial def proveNonneg (ctx : Ctx) (e : Expr) (depth : Nat := 0) :
    TacticM (Option Expr) := do
  if depth > 10 then return none
  let e := (← instantiateMVars e).consumeMData; let ety ← inferType e
  let acm? ← if e.isAppOfArity ``Finset.sum 5 then pure (some e.getAppArgs[2]!)
    else if let some vty := ctx.valTy? then
      if ← defEqRed ety vty then pure ctx.acmInst? else pure none
    else pure none
  let some zero ← mkZeroWith ety acm? | return none
  let some goalTy ← mkLeCtx ctx zero e | return none
  if let some pf ← proveSafe goalTy fun m => do
      if ← ctxHasUnsafeArith m then
        if ety.consumeMData.isConstOf ``Nat then
          if let some p ← m.withContext (observing? (mkAppM ``Nat.zero_le #[e])) then
            return ← assignChecked m p
        return false
      evalClose m (← `(tactic| first | assumption | exact Nat.zero_le _)) then return some pf
  if e.isAppOfArity ``Finset.sum 5 then
    let a := e.getAppArgs
    if let some pf ← withSumBinder a fun _ _ fvx fvhx b => do
        let some bp ← proveNonneg ctx b (depth + 1) | return none
        observing? (mkAppOptM ``Finset.sum_nonneg #[some a[0]!, some a[1]!, some a[2]!,
          ← ctxPreorder? ctx a[1]!, some a[4]!, some a[3]!, none,
          some (← mkLambdaFVars #[fvx, fvhx] bp)]) then return some pf
  if e.isAppOf ``ite then
    if let some pf ← proveSafe goalTy fun m => do
      setGoals [m]; evalTactic (← `(tactic| split_ifs))
      for sg in ← getUnsolvedGoals do
        let ok ← sg.withContext do
          let some (_, r) ← goalLe? sg | return false
          if let some p ← proveNonneg ctx r (depth + 1) then return ← assignChecked sg p
          evalClose sg (← if ← ctxHasUnsafeArith sg then
              `(tactic| first | assumption | exact Nat.zero_le _)
            else `(tactic| first | assumption | positivity | omega | linarith))
        unless ok do return false
      return true then return some pf
  if let some pf ← proveSafe goalTy fun m => do
      if ← ctxHasUnsafeArith m then return false
      evalClose m (← `(tactic| positivity)) then return some pf
  if let some (_, pf) ← matchBound ctx zero (some e) then return some pf
  if e.isAppOfArity ``HMul.hMul 6 then
    let a := e.getAppArgs
    if let some px ← proveNonneg ctx a[4]! (depth + 1) then
      if let some py ← proveNonneg ctx a[5]! (depth + 1) then
        return ← observing? (mkAppM ``mul_nonneg #[px, py])
  return none

private def destructTwoSums? (e : Expr) :
    Option (Expr × Array Expr × Name × Expr × BinderInfo × Expr × Array Expr × Name × Expr × Expr ×
      BinderInfo) := do
  let e := e.consumeMData; guard (e.isAppOfArity ``Finset.sum 5)
  let a := e.getAppArgs
  let .lam nx dx bodyx bix := a[4]! | none
  let bodyx := bodyx.consumeMData; guard (bodyx.isAppOfArity ``Finset.sum 5)
  let ia := bodyx.getAppArgs
  let .lam ny dy bodyxy biy := ia[4]! | none
  guard (!ia[0]!.hasLooseBVar 0 && !ia[3]!.hasLooseBVar 0 && !dy.hasLooseBVar 0)
  return (e.getAppFn, a, nx, dx, bix, bodyx.getAppFn, ia, ny, dy, bodyxy, biy)

/-- Swap two independent adjacent `Finset.sum` layers at the head of `e`. -/
private def swapHeadSums (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let some (fn, a, nx, dx, bix, ifn, ia, ny, dy, bodyxy, biy) := destructTwoSums? e | return none
  let α' := ia[0]!.lowerLooseBVars 1 1; let t := ia[3]!.lowerLooseBVars 1 1
  let instOk ← if !ia[2]!.hasLooseBVar 0 && a[2]! == ia[2]!.lowerLooseBVars 1 1 then pure true
    else withLocalDecl nx bix dx fun fvx =>
      withNewMCtxDepth <| isDefEq a[2]! (ia[2]!.instantiate1 fvx)
  unless instOk do return none
  let .const _ [uγ, uβ] := fn | return none
  let .const _ [uα, _] := ifn | return none
  let f2 := Expr.lam nx dx (Expr.lam ny (dy.lowerLooseBVars 1 1) bodyxy biy) bix
  let pf := mkAppN (mkConst ``Finset.sum_comm [uα, uβ, uγ]) #[α', a[1]!, a[0]!, a[2]!, a[3]!, t, f2]
  let sw ← withLocalDecl ny biy α' fun fvy => do
    let bX ← withLocalDecl nx bix dx fun fvx =>
      return (bodyxy.instantiateRev #[fvx, fvy]).abstract #[fvx]
    let inner := mkApp5 fn a[0]! a[1]! a[2]! a[3]! (Expr.lam nx dx bX bix)
    return mkApp5 ifn α' a[1]! a[2]! t (Expr.lam ny α' (inner.abstract #[fvy]) biy)
  return some (sw, pf)

private def mkSumLe (ctx : Ctx) (a : Array Expr) (gfn lam : Expr) : MetaM (Option Expr) := do
  observing? (mkAppOptM ``Finset.sum_le_sum #[some a[0]!, some a[1]!, some a[2]!,
    ← ctxPreorder? ctx a[1]!, some a[4]!, some gfn, some a[3]!, none, some lam])
private def mkSumLeCongr (ctx : Ctx) (sumFn : Expr) (a : Array Expr) (nx : Name) (bix : BinderInfo)
    (fv fvhx body' pf : Expr) : MetaM (Option (Expr × Expr)) := do
  let gfn := Expr.lam nx a[0]! (body'.abstract #[fv]) bix
  let some h ← mkSumLe ctx a gfn (← mkLambdaFVars #[fv, fvhx] pf) | return none
  return some (mkApp5 sumFn a[0]! a[1]! a[2]! a[3]! gfn, h)

/-- Lift a monotone upper-bound step `leaf` recursively through `Finset.sum` and `*`. -/
private partial def liftMonotone (ctx : Ctx) (leaf : Expr → TacticM (Option (Expr × Expr)))
    (e : Expr) (depth : Nat := 0) : TacticM (Option (Expr × Expr)) := do
  if depth > 6 then return none
  let e := e.consumeMData
  if let some res ← leaf e then return some res
  if e.isAppOfArity ``Finset.sum 5 then
    let a := e.getAppArgs
    if let some res ← withSumBinder a fun nx bix fvx fvhx b => do
        let some (b', pf) ← liftMonotone ctx leaf b (depth + 1) | return none
        mkSumLeCongr ctx e.getAppFn a nx bix fvx fvhx b' pf then return some res
  match_expr e with
  | HMul.hMul _ _ _ _ x y =>
    let f := e.appFn!.appFn!
    if let some (y', py) ← liftMonotone ctx leaf y (depth + 1) then
      if let some hx ← proveNonneg ctx x then
        if let some pf ← observing? (mkAppM ``mul_le_mul_of_nonneg_left #[py, hx]) then
          return some (mkApp2 f x y', pf)
    if let some (x', px) ← liftMonotone ctx leaf x (depth + 1) then
      if let some hy ← proveNonneg ctx y then
        if let some pf ← observing? (mkAppM ``mul_le_mul_of_nonneg_right #[px, hy]) then
          return some (mkApp2 f x' y, pf)
    return none
  | _ => return none

/-- Strip `|a| = a` when `0 ≤ a` holds across `*`, `/`, `+`. -/
private partial def stripNonnegAbs (ctx : Ctx) (t : Expr) (d : Nat := 0) :
    TacticM (Expr × Option Expr) := do
  if d > 6 then return (t, none)
  let tC := t.consumeMData
  if tC.isAppOfArity ``abs 4 then
    let inner := tC.getArg! 3
    if let some hnn ← proveNonneg ctx inner then
      if let some pf ← observing? (mkAppM ``abs_of_nonneg #[hnn]) then return (inner, some pf)
    return (t, none)
  let a := tC.getAppArgs
  if a.size == 6 && tC.getAppFn.constName? ∈ [some ``HMul.hMul, some ``HDiv.hDiv, some ``HAdd.hAdd]
      then
    let (x, y) := (a[4]!, a[5]!)
    let (x', px?) ← stripNonnegAbs ctx x (d + 1); let (y', py?) ← stripNonnegAbs ctx y (d + 1)
    let f := tC.appFn!.appFn!
    match px?, py? with
    | none, none => return (t, none)
    | some px, none => return (mkApp2 f x' y, some (← mkCongrFun (← mkCongrArg f px) y))
    | none, some py => return (mkApp2 f x y', some (← mkCongrArg (mkApp f x) py))
    | some px, some py => return (mkApp2 f x' y', some (← mkCongr (← mkCongrArg f px) py))
  return (t, none)

private def simpAbsNormInner (ctx : Ctx) (e : Expr) : TacticM (Expr × Option Expr) := do
  if ← hasLargePow e then return (e, none)
  let sc ← mkSimpCtx
    [``abs_mul, ``abs_div, ``abs_neg, ``abs_pow, ``abs_abs, `norm_mul, `norm_div, `norm_inv,
      `norm_pow, `norm_smul, `norm_star, `Complex.norm_natCast] []
  let (r1, _) ← Simp.main e sc (methods := Simp.mkDefaultMethodsCore #[])
  let (e2, p2?) ← stripNonnegAbs ctx r1.expr
  match r1.proof?, p2? with
  | none, none => return (e, none) | some p1, none => return (r1.expr, some p1)
  | none, some p2 => return (e2, some p2)
  | some p1, some p2 => return (e2, some (← mkEqTrans p1 p2))

/-- Leaf step for triangle inequality: `|∑ …| ≤ ∑ |…|` and `‖∑ …‖ ≤ ∑ ‖…‖`. -/
private partial def pushAbsNorm (ctx : Ctx) (e : Expr) (depth : Nat := 0) :
    TacticM (Option (Expr × Expr)) :=
  liftMonotone ctx (fun t => do
    let (isAbs, inner) ← match_expr t.consumeMData with
      | abs _ _ _ x => pure (true, x.consumeMData)
      | Norm.norm _ _ x => pure (false, x.consumeMData) | _ => return none
    unless inner.isAppOfArity ``Finset.sum 5 do return none
    let a := inner.getAppArgs
    let some tri ← observing? (if isAbs then mkAppM ``Finset.abs_sum_le_sum_abs #[a[4]!, a[3]!]
      else mkAppM ``norm_sum_le #[a[3]!, a[4]!]) | return none
    let some (_, _, mid) := (← instantiateMVars (← inferType tri)).consumeMData.le? | return none
    let mid := mid.consumeMData
    unless mid.isAppOfArity ``Finset.sum 5 do return some (mid, tri)
    let ma := mid.getAppArgs
    let sub? ← withSumBinder ma fun nx bix fvx fvhx b => do
      let hasB := (← matchBound ctx b).isSome
      let (b1, p1?) ← if hasB then pure (b, none)
        else match ← pushAbsNorm ctx b (depth + 1) with
          | some (b', p') => pure (b', some p') | none => pure (b, none)
      let (b2, p2?) ← if p1?.isNone && hasB then pure (b1, none) else simpAbsNormInner ctx b1
      let pfStep? ← match p1?, p2? with
        | none, none => pure none | some p1, none => pure (some p1)
        | none, some p2 => observing? (mkAppM ``le_of_eq #[p2])
        | some p1, some p2 => observing? (mkAppM ``le_of_le_of_eq #[p1, p2])
      let some pfStep := pfStep? | return none
      mkSumLeCongr ctx mid.getAppFn ma nx bix fvx fvhx b2 pfStep
    if let some (res, hsum) := sub? then
      if let some pf ← observing? (mkAppM ``le_trans #[tri, hsum]) then return some (res, pf)
    return some (mid, tri)) e depth

private def shouldSwapForFactor (ctx : Ctx) (e : Expr) : TacticM Bool := do
  let some (_, _, _, _, _, _, _, _, _, bodyxy, _) := destructTwoSums? e | return false
  let hasIndep (idx : Nat) : Bool := match_expr bodyxy.consumeMData with
    | HMul.hMul _ _ _ _ x y => !x.hasLooseBVar idx || !y.hasLooseBVar idx
    | HDiv.hDiv _ _ _ _ _ y => !y.hasLooseBVar idx | _ => false
  if hasIndep 0 then return false else if hasIndep 1 then return true
  let some (sw, _) ← swapHeadSums e | return false
  withSumBinder sw.getAppArgs fun _ _ _ _ inner => return (← matchBound ctx inner).isSome

/-- Widen a non-`univ` `Finset.sum` with nonnegative summand to `Finset.univ`, passing `s` and the
`AddCommMonoid` instance explicitly so no metavariable remains unassigned. -/
private def mkWidenUniv (ctx : Ctx) (t : Expr) : TacticM (Option (Expr × Expr)) := do
  let t := t.consumeMData; unless t.isAppOfArity ``Finset.sum 5 do return none
  let a := t.getAppArgs; if ← isUnivFinset a[0]! a[3]! then return none
  let (nx, dx, body, bix) := sumBody a
  let some hnn ← withLocalDecl nx bix dx fun fvx => do
    let some p ← proveNonneg ctx (body.instantiate1 fvx) | return none
    some <$> mkLambdaFVars #[fvx] p | return none
  let some hst ← observing? (mkAppOptM ``Finset.sum_le_univ_sum_of_nonneg
    #[some a[0]!, some a[1]!, some a[2]!, ← ctxPreorder? ctx a[1]!,
      some a[4]!, none, none, some a[3]!, some hnn]) | return none
  let some (_, _, mid) := (← instantiateMVars (← inferType hst)).consumeMData.le? | return none
  return some (mid, hst)

private def mkLeTrans (ty : Expr) (p? a? : Option Expr) (b c h1 h2 : Expr) : MetaM (Option Expr) :=
  observing? (mkAppOptM ``le_trans #[some ty, p?, a?, some b, some c, some h1, some h2])
private def applyLeStep (g : MVarId) (pf newLhs rhs : Expr) (isEq : Bool := false) :
    MetaM (Option MVarId) := do
  let some (ty, leI, _, _) ← goalLeInst? g | return none
  let mv ← mkMVar (← mkLeWith ty leI newLhs rhs)
  let step? ← if isEq then observing? (mkAppOptM ``le_of_eq_of_le
      #[some ty, none, some newLhs, some rhs, some leI, some pf, some mv])
    else mkLeTrans ty (← g.withContext (findPreorderMatching ty leI)) none newLhs rhs pf mv
  if let some step := step? then if ← assignChecked g step then return some mv.mvarId!
  return none
private def factorAndCollapse (ctx : Ctx) (g : MVarId) : TacticM (MVarId × Bool) := do
  let (g1, c1) ← simpTargetWith g cardSimpNames pullInvNames
  let g2 ← runUserSimp ctx g1; let mut cur := g2; let mut chg := c1 || (g2 != g1)
  if ← cur.isAssigned then return (cur, true)
  let swapped? ← cur.withContext do
    let some (lhs, rhs) ← goalLe? cur | return none
    if ← shouldSwapForFactor ctx lhs then
      if let some (lhs', pf) ← swapHeadSums lhs then return ← applyLeStep cur pf lhs' rhs true
    return none
  if let some g3 := swapped? then
    cur ← runUserSimp ctx (← simpTargetWith g3 cardSimpNames pullInvNames).1; chg := true
  return (cur, chg)
private def cardCandidates (other β : Expr) : MetaM (Array Expr) := do
  let mut out : Array Expr := #[]
  if other.consumeMData.isAppOfArity ``HMul.hMul 6 then
    let a := other.consumeMData.getAppArgs
    if ← defEqRed (← inferType a[5]!) β then out := out.push a[5]!
    if ← defEqRed (← inferType a[4]!) β then out := out.push a[4]!
  if let some one ← mkOneOf β then out := out.push one
  return out.push other
private def tryBranch (k : MVarId → TacticM Bool) (m : MVarId) : TacticM Bool := do
  let s ← saveState; let msgs ← Core.getMessageLog
  if ← k m then return true
  restoreState s; Core.setMessageLog msgs; return false

private partial def solveGoal (ctx : Ctx) (g : MVarId) (depth : Nat := 0) : TacticM Bool := do
  if depth > 8 then return false
  if ← closeTrivial g then return true
  let g ← runUserSimp ctx g
  if ← g.isAssigned <||> closeTrivial g then return true
  let directMatch ← g.withContext do
    if let some (l, r) ← goalLe? g then
      if let some (_, pf) ← matchBound ctx l (some r) then return ← assignChecked g pf
    return false
  if directMatch then return true
  if !(hasFinsetSum (← goalType g)) then if ← closeArith g then return true
  for k in [strategyDirect ctx depth, strategySingle ctx depth,
      strategyCard ctx depth, strategyChain ctx depth] do
    if ← tryBranch k g then return true
  if depth == 0 then return ← tryBranch (strategyLinearAlign ctx) g
  return false
where
  strategyDirect (ctx : Ctx) (depth : Nat) (g : MVarId) : TacticM Bool := g.withContext do
    let some (ty, leI, lhs, rhs) ← goalLeInst? g | return false
    let lhsC := lhs.consumeMData; let rhsC := rhs.consumeMData
    if isZeroExpr lhsC && (depth > 0 || rhsC.isAppOfArity ``Finset.sum 5) then
      if let some pf ← proveNonneg ctx rhsC then return ← assignChecked g pf
    if depth > 0 && (hasIte lhsC || hasIte rhsC) then
      if ← tryCloseSafe g fun m => do
        setGoals [m]; withoutRecover (evalTactic (← `(tactic| split_ifs)))
        for sg in ← getUnsolvedGoals do
          unless ← solveGoal ctx sg (depth + 1) <||>
              evalClose sg (← `(tactic| contradiction)) do return false
        return true then return true
    if lhsC.isAppOfArity ``Finset.sum 5 && rhsC.isAppOfArity ``Finset.sum 5 then
      let al := lhsC.getAppArgs; let ar := rhsC.getAppArgs; let p? ← findPreorderMatching ty leI
      if ← defEqRed al[0]! ar[0]! then
        if ← defEqRed al[3]! ar[3]! then
          let (_, _, bR, _) := sumBody ar
          if let some pf ← withSumBinder al fun _ _ fvx fvhx bL => do
              let mv ← mkMVar (← mkLeWith ty leI bL (bR.instantiate1 fvx))
              if ← solveGoal ctx mv.mvarId! (depth + 1) then
                mkSumLe ctx al ar[4]! (← mkLambdaFVars #[fvx, fvhx] (← instantiateMVars mv))
              else return none then return ← assignChecked g pf
          return false
        if ← isUnivFinset ar[0]! ar[3]! then
          if let some (mid, hst) ← mkWidenUniv ctx lhsC then
            if let some g' ← applyLeStep g hst mid rhs then
              if ← solveGoal ctx g' (depth + 1) then return true
        if let some subTy ← observing? (mkAppM ``LE.le #[al[3]!, ar[3]!]) then
          if let some hsub ← proveSafe subTy closeSubset then
            if let some hnnR ← withSumBinder ar fun _ _ fvx fvht bR => do
                withLocalDeclD `hns (← mkAppM ``Not #[← mkAppM ``Membership.mem #[al[3]!, fvx]])
                  fun fvhns => do
                  let some p ← proveNonneg ctx bR | return none
                  some <$> mkLambdaFVars #[fvx, fvht, fvhns] p then
              if let some hst ← observing? (mkAppOptM ``Finset.sum_le_sum_of_subset_of_nonneg
                  #[some ar[0]!, some ar[1]!, some ar[2]!, p?, some ar[4]!, some al[3]!,
                    some ar[3]!, none, some hsub, some hnnR]) then
                let some (_, midR, _) := (← inferType hst).consumeMData.le? | return false
                let mvPt ← mkMVar (← mkLeWith ty leI lhsC midR)
                if ← solveGoal ctx mvPt.mvarId! (depth + 1) then
                  if let some pf ← mkLeTrans ty p? (some lhsC) midR rhsC mvPt hst then
                    return ← assignChecked g (← instantiateMVars pf)
        return false
      if let some (lhs', pf) ← swapHeadSums lhsC then
        if let some g' ← applyLeStep g pf lhs' rhs true then
          if ← solveGoal ctx g' (depth + 1) then return true
      return false
    let fn := lhsC.getAppFn.constName?
    if fn == rhsC.getAppFn.constName? && (fn == some ``HMul.hMul || fn == some ``HAdd.hAdd) &&
        (hasFinsetSum lhs || hasFinsetSum rhs) then
      return ← tryCloseSafe g fun m => do
        if ← ctxHasUnsafeArith m then return false
        setGoals [m]; withoutRecover (evalTactic (← `(tactic| gcongr)))
        let gs ← getUnsolvedGoals
        if gs.isEmpty then return true else if gs == [m] then return false
        for sg in gs do
          let ok ← sg.withContext do
            if let some (l, r) ← goalLe? sg then
              if isZeroExpr l then
                if let some p ← proveNonneg ctx r then return ← assignChecked sg p
            if ← closeArith sg then return true
            if hasFinsetSum (← goalType sg) then return ← solveGoal ctx sg (depth + 1)
            return false
          unless ok do return false
        return true
    return false

  strategySingle (ctx : Ctx) (depth : Nat) (g : MVarId) : TacticM Bool := g.withContext do
    if depth > 4 then return false
    let some (ty, leI, lhs, rhs) ← goalLeInst? g | return false
    let rhsC := rhs.consumeMData; unless rhsC.isAppOfArity ``Finset.sum 5 do return false
    let a := rhsC.getAppArgs; let α := a[0]!; let s := a[3]!; let p? ← findPreorderMatching ty leI
    let some hnn ← withSumBinder a fun _ _ fvx fvhx b => do
      let some p ← proveNonneg ctx b | return none
      some <$> mkLambdaFVars #[fvx, fvhx] p | return false
    let lctx ← getLCtx; let mut wits : Array Expr := #[]
    for d in lctx do
      if !isUserDecl d then continue
      match_expr (← instantiateMVars d.type).consumeMData with
      | Membership.mem _ _ _ s' _ => if ← defEqRed s' s then wits := wits.push d.toExpr
      | _ => pure ()
    if wits.isEmpty then if ← isUnivFinset α s then
      let (_, _, body, _) := sumBody a; let mut prio := #[]; let mut rest := #[]
      for d in lctx do
        if isUserDecl d then if ← defEqRed (← instantiateMVars d.type) α then
          if lhs.containsFVar d.fvarId || body.containsFVar d.fvarId then prio := prio.push d.toExpr
          else rest := rest.push d.toExpr
      for w in (prio ++ rest).extract 0 4 do
        if let some hw ← observing? (mkAppM ``Finset.mem_univ #[w]) then wits := wits.push hw
    for hw in wits.extract 0 4 do
      let s0 ← saveState
      let some hsingle ← observing? (mkAppOptM ``Finset.single_le_sum #[some a[0]!, some a[1]!,
        some a[2]!, p?, some a[4]!, some a[3]!, none, some hnn, none, some hw]) | continue
      let some (_, termW, _) := (← inferType hsingle).consumeMData.le? | continue
      let mv ← mkMVar (← mkLeWith ty leI lhs termW)
      if let some pf ← mkLeTrans ty p? (some lhs) termW rhsC mv hsingle then
        let gSub ← runUserSimp ctx mv.mvarId!
        let (gSub, _) ← if ← gSub.isAssigned then pure (gSub, true)
          else simpTargetWith gSub [``true_implies, ``and_self] []
        if ← gSub.isAssigned <||> closeArith gSub <||> solveGoal ctx gSub (depth + 1) then
          if ← assignChecked g (← instantiateMVars pf) then return true
      restoreState s0
    return false

  strategyCard (ctx : Ctx) (depth : Nat) (g : MVarId) : TacticM Bool := g.withContext do
    let some (ty, leI, lhs, rhs) ← goalLeInst? g | return false
    let p? ← findPreorderMatching ty leI
    let tryDir (isUpper : Bool) (sumE other : Expr) : TacticM Bool := do
      unless sumE.isAppOfArity ``Finset.sum 5 do return false
      let a := sumE.getAppArgs
      for cand in ← cardCandidates other a[1]! do
        let s0 ← saveState
        let some allTy ← withSumBinder a fun _ _ fvx fvhx b => do
          let leTy ← mkLeWith ty leI (if isUpper then b else cand) (if isUpper then cand else b)
          some <$> mkForallFVars #[fvx, fvhx] leTy | restoreState s0; continue
        let mvAll ← mkMVar allTy
        let lem := if isUpper then ``Finset.sum_le_card_nsmul else ``Finset.card_nsmul_le_sum
        if let some hc ← observing? (mkAppOptM lem #[some a[0]!, some a[1]!, some a[2]!, p?,
            none, some a[3]!, some a[4]!, some cand, some mvAll]) then
          let some (_, lM, rM) := (← inferType hc).consumeMData.le? | restoreState s0; continue
          let mvSide ← mkMVar (← mkLeWith ty leI (if isUpper then rM else other)
            (if isUpper then other else lM))
          let s2 ← runUserSimp ctx (← simpTargetWith mvSide.mvarId! cardSimpNames []).1
          if ← s2.isAssigned <||> closeArith s2 then
            if ← solveGoal ctx (← mvAll.mvarId!.introN 2).2 (depth + 1) then
              let pf? ← if isUpper then mkLeTrans ty p? (some lM) rM other hc mvSide
                else mkLeTrans ty p? (some other) lM rM mvSide hc
              if let some pf := pf? then
                if ← assignChecked g (← instantiateMVars pf) then return true
        restoreState s0
      return false
    if ← tryDir true lhs.consumeMData rhs.consumeMData then return true
    tryDir false rhs.consumeMData lhs.consumeMData

  strategyChain (ctx : Ctx) (depth : Nat) (g : MVarId) : TacticM Bool := do
    let mut cur := g; let mut prog := false
    let stepWith (m : MVarId) (f : Expr → TacticM (Option (Expr × Expr))) := m.withContext do
      let some (lhs, rhs) ← goalLe? m | return none
      let some (lhs', pf) ← f lhs | return none
      applyLeStep m pf lhs' rhs
    if let some g1 ← stepWith cur (pushAbsNorm ctx) then
      cur := g1; prog := true; if ← closeArith cur then return true
    for _ in [:6] do
      let mut cs := false
      if let some g2 ← stepWith cur (liftMonotone ctx (fun t => matchBound ctx t)) then
        cur := g2; prog := true; cs := true; if ← closeArith cur then return true
      let (curF, cf) ← factorAndCollapse ctx cur
      if cf then cur := curF; prog := true
      if ← cur.isAssigned <||> closeArith cur then return true
      let splitAdd ← cur.withContext do
        let some (lhs, rhs) ← goalLe? cur | return false
        let lhsC := lhs.consumeMData
        return lhsC.isAppOfArity ``Finset.sum 5 && (rhs.consumeMData.isAppOf ``HAdd.hAdd ||
          (sumBody lhsC.getAppArgs).2.2.1.consumeMData.isAppOf ``HAdd.hAdd)
      if splitAdd then
        let (curA, ca) ← simpTargetWith cur [``Finset.sum_add_distrib] []
        if ca then
          cur := (← factorAndCollapse ctx curA).1; prog := true
          if ← cur.isAssigned <||> closeArith cur then return true
      if !cs && !cf then
        if let some gW ← stepWith cur (liftMonotone ctx (mkWidenUniv ctx)) then
          cur := gW; prog := true; cs := true; if ← closeArith cur then return true
      if prog then
        for sub in [strategyDirect ctx (depth + 1), strategyCard ctx (depth + 1)] do
          if ← tryBranch sub cur then return true
        if depth == 0 then if ← tryBranch (strategyLinearAlign ctx) cur then return true
      if !cs && !cf then break
    return false

  strategyLinearAlign (ctx : Ctx) (g : MVarId) : TacticM Bool := do
    let (g1, chg) ← simpTargetWith g pullInvNames
      [``Finset.sum_add_distrib, ``Finset.sum_sub_distrib]
    if !chg then return false else solveGoal ctx g1 1

private def isEqProp (ty : Expr) : MetaM Bool :=
  withTransparency .reducible <| forallTelescopeReducing ty fun _ b =>
    pure (b.consumeMData.eq?.isSome || b.consumeMData.iff?.isSome)
private def refreshCtx (ctx : Ctx) (g : MVarId) : MetaM Ctx := g.withContext do
  let some (ty, leI, l, r) ← goalLeInst? g | return ctx
  let findAcm (e : Expr) : MetaM (Option Expr) := do
    let some s := e.find? (·.isAppOfArity ``Finset.sum 5) | return none
    let a := s.getAppArgs; if ← defEqRed a[1]! ty then return some a[2]! else return none
  let acm? := (← findAcm l) <|> (← findAcm r) <|> ctx.acmInst?
  let p? ← findPreorderMatching ty leI
  return { ctx with valTy? := some ty, leInst? := some leI, acmInst? := acm?, preorder? := p? }

private def processArgs (args : Array (TSyntax `term)) (g : MVarId) (innerDepth : Nat) :
    TacticM (Ctx × MVarId) := do
  let mut simpElems : Array (TSyntax `Lean.Parser.Tactic.simpLemma) := #[]
  let mut globalHints : Array Name := #[]; let mut hintFVars : Array FVarId := #[]; let mut cur := g
  for t in args do
    let glob? : Option (Sum Unit Name) ← cur.withContext do
      if !t.raw.isIdent || ((← getLCtx).findFromUserName? t.raw.getId).isSome then return none
      let sG ← saveState
      let nm? := match ← withCleanLog (observing? (resolveGlobalConstNoOverload t)) with
        | .ok (some nm, _) => some nm | _ => none
      restoreState sG
      let some nm := nm? | return none
      let info ← getConstInfo nm; let ty := info.type
      if ← isProp ty then return some (if ← isEqProp ty then Sum.inl () else Sum.inr nm)
      return match info with | .defnInfo _ => some (Sum.inl ()) | _ => none
    match glob? with
    | some (.inl ()) =>
      simpElems := simpElems.push (← `(Lean.Parser.Tactic.simpLemma| $t:term)); continue
    | some (.inr nm) => globalHints := globalHints.push nm; continue
    | none => pure ()
    let res ← cur.withContext do
      let sArg ← saveState
      let r ← withCleanLog <| withNewMCtxDepth <| withoutRecover <| Term.withoutErrToSorry do
        let e ← elabTerm t none; Term.synthesizeSyntheticMVarsNoPostponing
        let e ← instantiateMVars e; let ty ← instantiateMVars (← inferType e)
        let isP ← isProp ty; let isEq ← if isP then isEqProp ty else pure false
        let isLet := e.isFVar && ((← getLCtx).find? e.fvarId!).any (·.isLet)
        let leaked := !((← noLeakedMVars e innerDepth) && (← noLeakedMVars ty innerDepth))
        return (isP, isEq, isLet, e, ty, e.hasSorry || ty.hasSorry, leaked)
      match r with
      | .ok ((isP, isEq, isLet, e, ty, hasS, leaked), false) =>
        if hasS then restoreState sArg; return Except.error "hint contains `sorry`"
        if leaked then restoreState sArg; return Except.error "hint has unresolved metavariables"
        if !isP && !isLet then
          restoreState sArg; return Except.error "expected a lemma, proof, or definition"
        return Except.ok (isP, isEq, isLet, e, ty)
      | .ok (_, true) => restoreState sArg; return Except.error "hint failed to elaborate cleanly"
      | .error msg => restoreState sArg; return Except.error msg
    match res with
    | .error msg => throwError "sum_bound: invalid hint `{t}`: {msg}"
    | .ok (isP, isEq, isLet, e, ty) =>
      if isLet || isEq then simpElems := simpElems.push (← `(Lean.Parser.Tactic.simpLemma| $t:term))
      if isP && e.isFVar then hintFVars := hintFVars.push e.fvarId!
      if isP && !ty.hasMVar && !e.hasMVar && !e.isFVar then
        cur := (← cur.note (← mkFreshUserName `hsb) e).2
  return (← refreshCtx { simpElems, globalHints, hintFVars } cur, cur)

elab_rules : tactic
  | `(tactic| sum_bound $[[$args,*]]?) => focus do
    let g0 ← getMainGoal; let origState ← saveState; let origMsgs ← Core.getMessageLog
    let savedGoals ← getGoals; let type0 ← goalType g0
    let proof ← try
      g0.withContext <| withNewMCtxDepth do
        let innerDepth := (← getMCtx).depth; let inner ← mkMVar type0; let target0 ← whnfR type0
        unless target0.consumeMData.le?.isSome do
          throwError "sum_bound: expected a `≤` inequality goal, got\n{target0}"
        let argArr := match args with | some a => a.getElems | none => #[]
        let (ctx, g1) ← processArgs argArr inner.mvarId! innerDepth
        let g2 ← runUserSimp ctx (← clearUnsafeHyps g1 ctx.hintFVars)
        let finish : TacticM Expr := do
          let pf ← instantiateMVars inner
          unless ← noLeakedMVars pf innerDepth do
            throwError "sum_bound: internal metavariable remained unassigned:\n{g0}"
          return pf
        if ← g2.isAssigned then return ← finish
        let target ← g2.withContext do whnfR (← goalType g2)
        unless hasFinsetSum target do
          throwError "sum_bound: no `Finset.sum` found in goal:\n{target}"
        let ctx ← refreshCtx ctx g2; setGoals [g2]
        if ← solveGoal ctx g2 0 then return ← finish
        throwError "sum_bound: could not close `Finset.sum` inequality:\n{g0}"
    catch ex => restoreState origState; Core.setMessageLog origMsgs; throw ex
    finally setGoals savedGoals
    unless ← assignChecked g0 proof do
      restoreState origState; Core.setMessageLog origMsgs
      throwError "sum_bound: synthesized proof has unexpected type:\n{g0}"
    Core.setMessageLog origMsgs; replaceMainGoal []

end Cslib.Tactic.SumBound

end
