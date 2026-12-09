/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Tactic.StrideOmega

/-!
# Linear-time simplification for chained and conditional `Function.update`

Word-RAM specifications frequently evaluate deep chains of `Function.update` (and conditional
updates `if p then Function.update f a v else f`) at a query address `k`. Simplifying such terms
with `split_ifs <;> repeat rw [Function.update_of_ne (by omega)]` triggers an exponential `2^n`
case split on unrelated conditional writes and generates dozens of redundant `omega` proofs.

`update_simp` peels both unconditional and conditional `Function.update` layers **in a single
linear top-down pass without splitting `if` branches**:

* `Function.update f a v k`: rewrites to `v` if `k = a` holds, and to `f k` if `k ≠ a` holds.
* `(if p then Function.update f a v else f) k`: under the branch assumption `hp : p`, checks
  `k ≠ a` and collapses directly to `f k` without splitting on `p` (essential when `p` guards
  an in-bounds address check such as `q_b < dirSlabsPerBucket n_max`).
* `(if p then Function.update f a v else g) k`: drops the update inside the `then` branch when
  `p → k ≠ a` (leaving `(if p then f else g) k`), or simplifies directly when `p` is provably
  true/false, or collapses `if p then f else f` to `f`. Symmetric rule handles the `else` branch.
* Preserves `let`-sharing for nested maps (`let gm₁ := ...; let gm₂ := ...`) by peeling one head
  binding at a time instead of eagerly zeta-reducing, keeping proof and term sizes `O(depth)`.
* Silently discharges index equality/disequality and guard truth/falsity via local hypotheses,
  `isDefEq`, verified ground `decide`, `omega` with `@[wram_arith]` unfolding, `StrideOmega.prove?`
  (strided 2D bounds and injectivity `b' * S + s ≠ b * S + q₀`), and `Fin.ne_of_val_ne` value
  reduction (`Fin.mk`, `Fin.castAdd`, `Fin` numerals, unfolded definitions), without triggering
  `linter.unnecessaryWramOmega`.
* Supports `Data.write` / `Data.set` / `Data.havoc` projections (`(d.write a v).mem`,
  `(d.set i v).regs`, `(d.write a v).regs`, `(d.set i v).mem`, `(Data.havoc c x v m).mem`),
  general structure projections (`{ s with f := ... }.f k`, `(let x := ...; s).f k`,
  `(if p then s₁ else s₂).f k`), equation-theorem unfolding of recursive definitions, and
  local/global function or structure equality rewrites passed in `[h₁, h₂, ...]`.

## Main definitions

* `update_simp`: tactic simplifying chained/conditional `Function.update` applications in the goal,
  specified hypotheses (`at loc`), or closing via `update_simp [...] using e`.
* `Cslib.Tactic.UpdateSimp.reduceUpdate`: `simp` procedure simplifying `Function.update f a v k`.
-/

public section

namespace Cslib.Tactic.UpdateSimp

universe u v

/-- Collapse `(if p then Function.update f a v else f) k` to `f k` when `p → k ≠ a`,
without splitting on `p`. -/
protected theorem ite_update_of_ne {α : Sort u} {β : Sort v} [DecidableEq α]
    {p : Prop} [Decidable p] (f : α → β) (a : α) (v : β) (k : α) (h : p → k ≠ a) :
    (if p then Function.update f a v else f) k = f k := by
  by_cases hp : p
  · rw [ite_eq_left hp]
    exact Function.update_of_ne (h hp) v f
  · rw [ite_eq_right hp]

/-- Collapse `(if p then f else Function.update f a v) k` to `f k` when `¬p → k ≠ a`,
without splitting on `p`. -/
protected theorem ite_update_else_same_of_ne {α : Sort u} {β : Sort v} [DecidableEq α]
    {p : Prop} [Decidable p] (f : α → β) (a : α) (v : β) (k : α) (h : ¬p → k ≠ a) :
    (if p then f else Function.update f a v) k = f k := by
  by_cases hp : p
  · rw [ite_eq_left hp]
  · rw [ite_eq_right hp]
    exact Function.update_of_ne (h hp) v f

/-- Peel `Function.update` in the `then` branch of `(if p then ... else g) k`
when `p → k ≠ a`. -/
protected theorem ite_update_then_of_ne {α : Sort u} {β : Sort v} [DecidableEq α]
    {p : Prop} [Decidable p] (f g : α → β) (a : α) (v : β) (k : α) (h : p → k ≠ a) :
    (if p then Function.update f a v else g) k = (if p then f else g) k := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left hp]
    exact Function.update_of_ne (h hp) v f
  · rw [ite_eq_right hp, ite_eq_right hp]

/-- Peel `Function.update` in the `else` branch of `(if p then f else ...) k`
when `¬p → k ≠ a`. -/
protected theorem ite_update_else_of_ne {α : Sort u} {β : Sort v} [DecidableEq α]
    {p : Prop} [Decidable p] (f g : α → β) (a : α) (v : β) (k : α) (h : ¬p → k ≠ a) :
    (if p then f else Function.update g a v) k = (if p then f else g) k := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left hp]
  · rw [ite_eq_right hp, ite_eq_right hp]
    exact Function.update_of_ne (h hp) v g

/-- Reduce `(if p then Function.update f a v else g) k` to `if p then v else g k`
when `p → k = a`. -/
protected theorem ite_update_then_of_eq {α : Sort u} {β : Sort v} [DecidableEq α]
    {p : Prop} [Decidable p] (f g : α → β) (a : α) (v : β) (k : α) (h : p → k = a) :
    (if p then Function.update f a v else g) k = if p then v else g k := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left hp, h hp, Function.update_self]
  · rw [ite_eq_right hp, ite_eq_right hp]

/-- Reduce `(if p then f else Function.update g a v) k` to `if p then f k else v`
when `¬p → k = a`. -/
protected theorem ite_update_else_of_eq {α : Sort u} {β : Sort v} [DecidableEq α]
    {p : Prop} [Decidable p] (f g : α → β) (a : α) (v : β) (k : α) (h : ¬p → k = a) :
    (if p then f else Function.update g a v) k = if p then f k else v := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left hp]
  · rw [ite_eq_right hp, ite_eq_right hp, h hp, Function.update_self]

end Cslib.Tactic.UpdateSimp

end

public meta section

namespace Cslib.Tactic.UpdateSimp

open Lean Meta Elab Tactic

/-- Maximum consecutive peeling steps on a single update expression (guards against cycles). -/
private def maxPeelSteps : Nat := 128

/-- Configuration for a single `update_simp` traversal. -/
private structure Config where
  /-- Constants unfolded on sight at the head of an applied function or `ite`. -/
  unfoldDefs : NameSet := {}
  /-- Non-arithmetic function/structure equality proofs (`h : y.mem = ...`,
  `step_mem : ∀ x, (stepData x).mem = ...`, `hs : s' = ⟨...⟩`) used to rewrite heads. -/
  eqRewrites : Array (Expr ⊕ Name) := #[]
  /-- Extra arithmetic hint terms passed to `StrideOmega.prove?`. -/
  extraHints : Array Expr := #[]
  /-- Per-check internal heartbeat cap (`1000` per option unit) for arithmetic probes. -/
  heartbeatCap : Nat := 15_000_000
  /-- Also reduce plain `if p then x else y` values when `p` or `¬p` is provable. -/
  reduceIteVals : Bool := true

/-- Test whether `α` is a `Nat`, `Int`, or `Fin n` type amenable to `omega`/`stride_omega`. -/
private def isArithType (α : Expr) : Bool :=
  α.isConstOf ``Nat || α.isConstOf ``Int || α.isAppOfArity ``Fin 1

/-- Split leading `let` binders `let x₁ := v₁; ...; lhs = rhs` into `(α, lhs', rhs')`,
substituting the `let` values into `α` and `lhs` while preserving `let` sharing around `rhs`. -/
private def splitLetEq? (e : Expr) : Option (Expr × Expr × Expr) := Id.run do
  let mut cur := e.consumeMData
  let mut lets : Array (Name × Expr × Expr) := #[]
  while cur.isLet do
    lets := lets.push (cur.letName!, cur.letType!, cur.letValue!)
    cur := cur.letBody!.consumeMData
  let some (α, lhs, rhs) := cur.eq? | return none
  if lets.isEmpty then
    return some (α, lhs, rhs)
  let rhsWrapped := lets.foldr (fun (n, ty, val) acc => .letE n ty val acc false) rhs
  if !α.hasLooseBVars && !lhs.hasLooseBVars then
    return some (α, lhs, rhsWrapped)
  let closedVals := lets.foldl (init := #[]) fun acc (_, _, val) =>
    acc.push (val.instantiateRev acc)
  return some (α.instantiateRev closedVals, lhs.instantiateRev closedVals, rhsWrapped)

/-- Check whether `ty` is a function or structure equality (possibly universally quantified). -/
private def isMapOrStructEqType (ty : Expr) : MetaM Bool := do
  let ty ← instantiateMVars ty
  forallTelescopeReducing ty fun _ body => do
    let some (α, _, _) := splitLetEq? (← instantiateMVars body) | return false
    let α ← whnf α
    if isArithType α then return false
    if α.isForall then return true
    if let .const n _ := α.getAppFn then
      return isStructure (← getEnv) n
    return false

/-- Match a `(pf, ty)` candidate against `prop` (including symmetric `Eq`/`Ne`, `¬ (a = b)` /
`a = b → False` ↔ `a ≠ b`, quantified hints, and reducible `isDefEq` inside a fresh metavariable
depth). -/
private def matchExactCandidate? (pf ty prop : Expr) (tryDefEq : Bool)
    (allowQuant : Bool := false) : MetaM (Option Expr) := do
  let ty := if ty.isForall && !ty.bindingBody!.hasLooseBVars && ty.bindingBody!.isConstOf ``False
    then mkApp (mkConst ``Not) ty.bindingDomain!
    else ty
  if ty == prop then return some pf
  if prop.isAppOfArity ``Eq 3 then
    let args := prop.getAppArgs
    let sym := mkApp3 prop.getAppFn args[0]! args[2]! args[1]!
    if ty == sym then return some (← mkEqSymm pf)
  if prop.isAppOfArity ``Ne 3 then
    let args := prop.getAppArgs
    let sym := mkApp3 prop.getAppFn args[0]! args[2]! args[1]!
    if ty == sym then return some (← mkAppM ``Ne.symm #[pf])
    if prop.hasFVar || tryDefEq then
      let neq1 :=
        mkApp (mkConst ``Not) (← mkAppOptM ``Eq #[some args[0]!, some args[1]!, some args[2]!])
      let neq2 :=
        mkApp (mkConst ``Not) (← mkAppOptM ``Eq #[some args[0]!, some args[2]!, some args[1]!])
      if ty == neq1 then return some pf
      if ty == neq2 then return some (← mkAppM ``Ne.symm #[pf])
  if prop.isAppOfArity ``Not 1 then
    let inner := prop.appArg!
    if inner.isAppOfArity ``Eq 3 then
      let args := inner.getAppArgs
      let ne1 ← mkAppOptM ``Ne #[some args[0]!, some args[1]!, some args[2]!]
      let ne2 ← mkAppOptM ``Ne #[some args[0]!, some args[2]!, some args[1]!]
      if ty == ne1 then return some pf
      if ty == ne2 then return some (← mkAppM ``Ne.symm #[pf])
  if !tryDefEq || prop.hasMVar || ty.hasMVar then return none
  let saved ← saveState
  try
    let res? ← withNewMCtxDepth do
      let (mvars, _, body) ← if allowQuant && ty.isForall && !ty.isAppOfArity ``Not 1 then
        forallMetaTelescopeReducing ty
      else
        pure (#[], #[], ty)
      let mkPf := do
        unless ← mvars.allM fun m => return (← m.mvarId!.isAssigned) do return none
        return some (← instantiateMVars (mkAppN pf mvars))
      if ← withReducible <| isDefEq body prop then
        if let some pf' ← mkPf then return some (← mkExpectedTypeHint pf' prop)
      if prop.isAppOfArity ``Eq 3 then
        let args := prop.getAppArgs
        let sym := mkApp3 prop.getAppFn args[0]! args[2]! args[1]!
        if ← withReducible <| isDefEq body sym then
          if let some pf' ← mkPf then return some (← mkExpectedTypeHint (← mkEqSymm pf') prop)
      if prop.isAppOfArity ``Ne 3 then
        let args := prop.getAppArgs
        let sym := mkApp3 prop.getAppFn args[0]! args[2]! args[1]!
        if ← withReducible <| isDefEq body sym then
          if let some pf' ← mkPf then
            return some (← mkExpectedTypeHint (← mkAppM ``Ne.symm #[pf']) prop)
      return none
    if res?.isNone then saved.restore
    return res?
  catch _ =>
    saved.restore
    return none

/-- Look up a proof of `prop` in `cfg.extraHints` or the local context (including symmetric
equality/disequality, `¬ (a = b)` / `a = b → False` ↔ `a ≠ b`, and quantified/reducible extra
hints). -/
private def findExactProof? (cfg : Config) (prop : Expr) : MetaM (Option Expr) := do
  let prop ← instantiateMVars prop
  for h in cfg.extraHints do
    let ty ← instantiateMVars (← inferType h)
    if let some pf ← matchExactCandidate? h ty prop true true then
      return some pf
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if let some pf ← matchExactCandidate? d.toExpr ty prop false then
      return some pf
  return none

/-- Guard `tryDecide?` against large ground powers/shifts (`2 ^ 100000`, `1 <<< 100000`)
that could stall kernel/WHNF evaluation. -/
private def hasHugePowOrShift (e : Expr) : Bool :=
  (e.find? fun cur =>
    if cur.isAppOfArity ``HPow.hPow 6 || cur.isAppOfArity ``HShiftLeft.hShiftLeft 6 ||
        cur.isAppOfArity ``Nat.pow 2 || cur.isAppOfArity ``Nat.shiftLeft 2 then
      match cur.appArg!.nat? with
      | some n => n > 64
      | none => !cur.appArg!.hasFVar
    else false).isSome

/-- Try to decide a ground proposition via `decide`, verifying that `decide prop` reduces to
`true` under default transparency inside a fresh metavariable depth and tight heartbeat cap so
false propositions, huge powers, non-reducing instances, and outer mvars are never affected. -/
private def tryDecide? (prop : Expr) : MetaM (Option Expr) := do
  if prop.hasFVar || prop.hasMVar || prop.hasLevelMVar || hasHugePowOrShift prop then return none
  let saved ← saveState
  let attempt : MetaM (Option Expr) := do
    let res? ← withNewMCtxDepth do
      let dec ← mkDecide prop
      unless dec.isAppOfArity ``decide 2 do return none
      unless (← withDefault <| whnf dec).isConstOf ``Bool.true do return none
      let rflTrue ← mkAppOptM ``Eq.refl #[some (mkConst ``Bool), some (mkConst ``Bool.true)]
      let eqProof ← mkExpectedTypeHint rflTrue (← mkEq dec (mkConst ``Bool.true))
      let pf ← instantiateMVars (mkApp3 (mkConst ``of_decide_eq_true) prop dec.appArg! eqProof)
      if pf.hasMVar then return none
      return some pf
    if res?.isNone then saved.restore
    return res?
  tryCatchRuntimeEx
    (withCurrHeartbeats <|
      withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 2_000_000 }) attempt)
    (fun _ => do saved.restore; return none)

/-- Reduce `e.val` for `e : Fin n` structurally through `cfg.unfoldDefs`, `Fin.castAdd`, `Fin.mk`,
and `Fin n` numerals (`k % n`) so `StrideOmega` sees plain `ℕ` atoms (keeping `Fin.val x`). -/
private def finValExpr (cfg : Config) (n e : Expr) : MetaM Expr := do
  let mut cur := e
  let mut curN := n
  for _ in [:8] do
    if cur.isAppOfArity ``Fin.mk 3 then
      return cur.getAppArgs[1]!
    if let some k := cur.nat? then
      return ← mkAppM ``HMod.hMod #[mkNatLit k, curN]
    if cur.isAppOfArity ``Fin.castAdd 3 then
      curN := cur.getAppArgs[0]!
      cur := cur.appArg!
      continue
    if let .const name us := cur.getAppFn then
      if cfg.unfoldDefs.contains name then
        let info ← getConstInfo name
        if info.hasValue && info.levelParams.length == us.length then
          let val ← instantiateValueLevelParams info us
          cur := val.betaRev cur.getAppRevArgs (useZeta := false)
          continue
    break
  mkAppM ``Fin.val #[cur]

/-- Prove `a ≠ b` on `Fin n` via `Fin.ne_of_val_ne` when reducing `.val` through `Fin.mk`,
`Fin.castAdd`, `Fin n` numerals, or `cfg.unfoldDefs` exposes an underlying `ℕ` disequality. -/
private def tryFinValNe? (cfg : Config) (n a b : Expr) : MetaM (Option Expr) := do
  if a.hasMVar || b.hasMVar || n.hasMVar then return none
  let saved ← saveState
  try
    let res? ← withNewMCtxDepth do
      let finAVal ← mkAppM ``Fin.val #[a]
      let finBVal ← mkAppM ``Fin.val #[b]
      let aVal ← finValExpr cfg n a
      let bVal ← finValExpr cfg n b
      if aVal == finAVal && bVal == finBVal then return none
      let valNe ← mkAppM ``Ne #[aVal, bVal]
      let expectedValNe ← mkAppM ``Ne #[finAVal, finBVal]
      let some hVal ←
          Cslib.Tactic.StrideOmega.prove? valNe cfg.unfoldDefs cfg.extraHints cfg.heartbeatCap
        | return none
      unless ← withDefault <| isDefEq valNe expectedValNe do return none
      let hVal ← instantiateMVars (← mkExpectedTypeHint hVal expectedValNe)
      if hVal.hasMVar then return none
      return some (← mkAppOptM ``Fin.ne_of_val_ne #[none, some a, some b, some hVal])
    if res?.isNone then saved.restore
    return res?
  catch _ =>
    saved.restore
    return none

/-- Silently attempt to prove an arithmetic/boolean proposition `prop` using `decide`, exact lookup,
`StrideOmega.prove?`, or `Fin.ne_of_val_ne` value reduction. -/
private def proveProp? (cfg : Config) (prop : Expr) : MetaM (Option Expr) := do
  let prop ← instantiateMVars prop
  if let some h ← tryDecide? prop then
    return some h
  if let some h ← findExactProof? cfg prop then
    return some h
  if prop.isAppOfArity ``Eq 3 then
    let args := prop.getAppArgs
    if args[1]! == args[2]! then
      return some (← mkEqRefl args[1]!)
    if args[0]!.isConstOf ``Nat then
      if let (some m, some n) := (args[1]!.nat?, args[2]!.nat?) then
        if m == n then return some (← mkEqRefl args[1]!)
        return none
  if prop.isAppOfArity ``Ne 3 then
    let args := prop.getAppArgs
    if args[1]! == args[2]! then return none
    if args[0]!.isConstOf ``Nat then
      if let (some m, some n) := (args[1]!.nat?, args[2]!.nat?) then
        if m == n then return none
  if let some h ← Cslib.Tactic.StrideOmega.prove? prop cfg.unfoldDefs cfg.extraHints
      cfg.heartbeatCap then
    return some h
  if prop.isAppOfArity ``Ne 3 then
    let args := prop.getAppArgs
    let ty ← whnfR args[0]!
    if ty.isAppOfArity ``Fin 1 then
      if let some h ← tryFinValNe? cfg ty.appArg! args[1]! args[2]! then
        return some h
  return none

/-- Non-dependent `Function.update f a v` parts when `fn` has arity 6:
`@Function.update α (fun _ => β) inst f a v`. -/
private structure UpdateApp where
  α : Expr
  motive : Expr
  β : Expr
  inst : Expr
  f : Expr
  a : Expr
  v : Expr

private def matchNondepUpdate? (fn : Expr) : Option UpdateApp :=
  if fn.isAppOfArity ``Function.update 6 then
    let args := fn.getAppArgs
    let α := args[0]!
    let motive := args[1]!
    match motive with
    | .lam _ _ body _ =>
      if body.hasLooseBVars then none
      else
        some { α, motive, β := body, inst := args[2]!, f := args[3]!, a := args[4]!, v := args[5]! }
    | _ => none
  else none

/-- Match an `ite` expression `@ite γ p dec t e`. -/
private structure IteApp where
  γ : Expr
  p : Expr
  dec : Expr
  tBranch : Expr
  eBranch : Expr

private def matchIte? (e : Expr) : Option IteApp :=
  if e.isAppOfArity ``ite 5 then
    let args := e.getAppArgs
    some { γ := args[0]!, p := args[1]!, dec := args[2]!, tBranch := args[3]!, eBranch := args[4]! }
  else none

/-- Try rewriting `target` using a single equality proof `pf0` (possibly universally quantified). -/
private def tryRewriteWith (pf0 target : Expr) : MetaM (Option Simp.Result) := do
  let saved ← saveState
  try
    let pfTy ← instantiateMVars (← inferType pf0)
    let (mvars, _, body) ← forallMetaTelescopeReducing pfTy
    let body ← instantiateMVars body
    let some (_, lhs, rhs) := splitLetEq? body | saved.restore; return none
    if ← withReducible <| isDefEq lhs target then
      if ← mvars.allM fun m => return (← m.mvarId!.isAssigned) then
        let pf ← instantiateMVars (mkAppN pf0 mvars)
        let rhs' ← instantiateMVars rhs
        if rhs' != target then
          let pf ← if body.consumeMData.isLet then
            mkExpectedTypeHint pf (← mkEq target rhs')
          else
            pure pf
          return some { expr := rhs', proof? := some pf }
    saved.restore
    return none
  catch _ =>
    saved.restore
    return none

/-- Try rewriting `target` using one of the user-supplied function/structure equalities in
`cfg.eqRewrites`. -/
private def rewriteExpr? (cfg : Config) (target : Expr) : MetaM (Option Simp.Result) := do
  if cfg.eqRewrites.isEmpty then return none
  for item in cfg.eqRewrites do
    let pf0 ← match item with
      | .inl e => pure e
      | .inr name => mkConstWithFreshMVarLevels name
    if let some r ← tryRewriteWith pf0 target then
      return some r
  return none

/-- Unfold one head step of `e` when `e` is a `let`-bound `fvar` or a constant in `cfg.unfoldDefs`,
or rewrite `e` via `cfg.eqRewrites`. For `let` `fvar`s, `allow` filters which expanded heads are
worth unfolding. Recursive definitions unfold via their equation theorems (`getEqnsFor?`) rather
than raw kernel `brecOn` bodies. -/
private def unwrapHead? (cfg : Config) (e : Expr) (allow : Expr → MetaM Bool) :
    MetaM (Option Simp.Result) := do
  if let some r ← rewriteExpr? cfg e then
    return some r
  match e.getAppFn with
  | .fvar fvarId =>
    let some val ← fvarId.getValue? | return none
    let expanded := (← instantiateMVars val).betaRev e.getAppRevArgs
    if ← allow expanded then
      return some { expr := expanded, proof? := none }
    return none
  | .const name us =>
    unless cfg.unfoldDefs.contains name do return none
    if let some eqns ← getEqnsFor? name then
      for eqn in eqns do
        let pf0 ← mkConstWithFreshMVarLevels eqn
        if let some r ← tryRewriteWith pf0 e then
          return some r
      if ← isRecursiveDefinition name then return none
    let info ← getConstInfo name
    unless info.hasValue && info.levelParams.length == us.length do return none
    let val ← instantiateValueLevelParams info us
    let rhs := val.betaRev e.getAppRevArgs (useZeta := false)
    let pf ← mkExpectedTypeHint (← mkEqRefl e) (← mkEq e rhs)
    return some { expr := rhs, proof? := some pf }
  | _ => return none

/-- Test whether `e` is an application of a structure projection function or `Expr.proj`. -/
private def isStructProjApp (e : Expr) : MetaM Bool := do
  if e.isProj then return true
  let .const name _ := e.getAppFn | return false
  let some info ← getProjectionFnInfo? name | return false
  return !info.fromClass

/-- Reduce `Data.mem` / `Data.regs` projections on `Data.write` / `Data.set` / `Data.havoc` / `ite`,
or any non-class structure projection on a constructor / `ite` / unfolded-or-rewritten struct.
Returns `(result, isDataProj)` where `isDataProj` marks `Data.write`/`Data.set`/`Data.havoc`/`ite`
steps that commit even if the outer index cannot peel further. -/
private def reduceProj? (cfg : Config) (fn : Expr) : MetaM (Option (Simp.Result × Bool)) := do
  if let .proj _ idx d := fn then
    if let some field ← projectCore? d idx then
      return some ({ expr := field, proof? := none }, false)
    return none
  let .const projName _ := fn.getAppFn | return none
  let some info ← getProjectionFnInfo? projName | return none
  if info.fromClass then return none
  let args := fn.getAppArgs
  let some d := args[info.numParams]? | return none
  let extra := args.extract (info.numParams + 1) args.size
  let isData := (projName == `Cslib.WordRAM.Data.mem || projName == `Cslib.WordRAM.Data.regs) &&
    args.size == 2
  if isData && projName == `Cslib.WordRAM.Data.mem &&
      d.isAppOfArity `Cslib.WordRAM.Data.havoc 6 then
    let dArgs := d.getAppArgs
    if (← getEnv).contains `Cslib.WordRAM.Data.havoc_mem then
      let pf ← mkAppM `Cslib.WordRAM.Data.havoc_mem #[dArgs[2]!, dArgs[3]!, dArgs[4]!, dArgs[5]!]
      let some (_, _, rhs) := (← inferType pf).eq? | return none
      return some ({ expr := rhs, proof? := some pf }, true)
  if isData && (d.isAppOfArity `Cslib.WordRAM.Data.write 4 ||
      d.isAppOfArity `Cslib.WordRAM.Data.set 4) then
    let isMem := projName == `Cslib.WordRAM.Data.mem
    let isWrite := d.isAppOfArity `Cslib.WordRAM.Data.write 4
    let dArgs := d.getAppArgs
    let thm := match isWrite, isMem with
      | true, true => `Cslib.WordRAM.Data.write_mem
      | true, false => `Cslib.WordRAM.Data.write_regs
      | false, true => `Cslib.WordRAM.Data.set_mem
      | false, false => `Cslib.WordRAM.Data.set_regs
    if (← getEnv).contains thm then
      let pf ← mkAppM thm #[dArgs[1]!, dArgs[2]!, dArgs[3]!]
      let some (_, _, rhs) := (← inferType pf).eq? | return none
      return some ({ expr := rhs, proof? := some pf }, true)
  if let some field ← projectCore? d info.i then
    return some ({ expr := mkAppN field extra, proof? := none }, false)
  if extra.isEmpty then
    let projFn := mkAppN fn.getAppFn (args.extract 0 info.numParams)
    let .forallE _ dom cod _ ← whnf (← inferType projFn) | return none
    if cod.hasLooseBVars then return none
    if let .letE n ty val body _ := d then
      let res := Expr.letE n ty val (mkApp (projFn.liftLooseBVars 0 1) body) false
      return some ({ expr := res, proof? := none }, isData)
    if let some it := matchIte? d then
      let saved ← saveState
      try
        let t' := mkApp projFn it.tBranch
        let e' := mkApp projFn it.eBranch
        let res ← mkAppOptM ``ite #[some cod, some it.p, some it.dec, some t', some e']
        let pf ← withDefault do
          let p ← mkAppOptM ``apply_ite
            #[some dom, some cod, some projFn, some it.p, some it.dec,
              some it.tBranch, some it.eBranch]
          mkExpectedTypeHint p (← mkEq fn res)
        return some ({ expr := res, proof? := some pf }, isData)
      catch _ =>
        saved.restore
        return none
    let allowStruct (e : Expr) : MetaM Bool := do
      if e.isAppOfArity ``ite 5 || e.isLet then return true
      if isData && (e.isAppOfArity `Cslib.WordRAM.Data.write 4 ||
          e.isAppOfArity `Cslib.WordRAM.Data.set 4 ||
          (projName == `Cslib.WordRAM.Data.mem &&
            e.isAppOfArity `Cslib.WordRAM.Data.havoc 6)) then
        return true
      if let .const n _ := e.getAppFn then
        if cfg.unfoldDefs.contains n then return true
      return (← projectCore? e info.i).isSome
    if let some rd ← unwrapHead? cfg d allowStruct then
      let saved ← saveState
      try
        let nextFn := mkApp projFn rd.expr
        let pf? ← rd.proof?.mapM fun p => withDefault do
          mkExpectedTypeHint (← mkCongrArg projFn p) (← mkEq fn nextFn)
        return some ({ expr := nextFn, proof? := pf? }, false)
      catch _ =>
        saved.restore
        return none
  return none

/-- Unfold one head step of `fn` if `fn` is a local `let`-bound `fvar`, a constant in
`cfg.unfoldDefs`, or matches `cfg.eqRewrites`. -/
private def unfoldHeadMap? (cfg : Config) (fn : Expr) : MetaM (Option Simp.Result) := do
  let allowMap (e : Expr) : MetaM Bool := do
    if e.isAppOfArity ``Function.update 6 || e.isAppOfArity ``ite 5 ||
       e.isLet || e.isLambda then
      return true
    if let .const n _ := e.getAppFn then
      if cfg.unfoldDefs.contains n then return true
    if ← isStructProjApp e then return true
    return (← rewriteExpr? cfg e).isSome
  unwrapHead? cfg fn allowMap

/-- Reduce a plain `ite` when both branches match syntactically or the condition is provably
true/false, preserving `it.dec`. -/
private def reduceIte? (cfg : Config) (it : IteApp) : MetaM (Option Simp.Result) := do
  if it.tBranch == it.eBranch then
    let pf ← mkAppOptM ``ite_self #[some it.γ, some it.p, some it.dec, some it.tBranch]
    return some { expr := it.tBranch, proof? := some pf }
  if let some hp ← proveProp? cfg it.p then
    let pf ← mkAppOptM ``ite_eq_left
      #[some it.p, some it.dec, some hp, some it.γ, some it.tBranch, some it.eBranch]
    return some { expr := it.tBranch, proof? := some pf }
  let notP := mkApp (mkConst ``Not) it.p
  if let some hnp ← proveProp? cfg notP then
    let pf ← mkAppOptM ``ite_eq_right
      #[some it.p, some it.dec, some hnp, some it.γ, some it.tBranch, some it.eBranch]
    return some { expr := it.eBranch, proof? := some pf }
  return none

/-- Try proving `k ≠ a` via exact/reducible-defeq lookup (in hints and local context), `decide`,
or `StrideOmega.prove?` (for arithmetic types). -/
private def proveNe? (cfg : Config) (α k a : Expr) : MetaM (Option Expr) := do
  if k == a then return none
  let neProp ← mkAppOptM ``Ne #[some α, some k, some a]
  if let some h ← findExactProof? cfg neProp then return some h
  if !isArithType (← whnfR α) then return none
  proveProp? cfg neProp

private def proveEq? (cfg : Config) (α k a : Expr) : MetaM (Option Expr) := do
  if k == a then return some (← mkEqRefl k)
  let eqProp ← mkEq k a
  if let some h ← findExactProof? cfg eqProp then return some h
  if !isArithType (← whnfR α) then return none
  proveProp? cfg eqProp

/-- Try a conditional proof `p → Q` by opening a local assumption `hp : p`. -/
private def proveUnderHyp? (p : Expr) (build : MetaM (Option Expr)) : MetaM (Option Expr) := do
  withLocalDeclD `hp p fun hp => do
    match ← build with
    | some pf => return some (← mkLambdaFVars #[hp] pf)
    | none => return none

/-- Build `(Function.update f a v) k = v` from `heq : k = a` using core `Function.update_self`. -/
private def mkUpdateEqProof (fn : Expr) (u : UpdateApp) (k heq : Expr) : MetaM Expr := do
  let pSelf ← mkAppOptM ``Function.update_self
    #[some u.α, some u.motive, some u.inst, some u.a, some u.v, some u.f]
  if u.a == k then
    return pSelf
  let pCongr ← mkCongrArg fn heq
  mkEqTrans pCongr pSelf

/-- Peel under a `let`/`have` binder `let x := val; ...`, preserving sharing if `x` still occurs
in the simplified result and attaching a proof whose syntactic type matches `orig`. -/
private def peelUnderLet (orig : Expr) (n : Name) (ty val : Expr)
    (peelBody : Expr → MetaM (Option Simp.Result)) : MetaM (Option Simp.Result) :=
  withLetDecl n ty val (nondep := false) fun x => do
    let some r ← peelBody x | return none
    let e' := r.expr
    let finalE :=
      if e'.containsFVar x.fvarId! then Expr.letE n ty val (e'.abstract #[x]) false else e'
    let rawPf ← match r.proof? with
      | none => mkEqRefl e'
      | some pf => pure pf
    let pfWrapped := Expr.letE n ty val (rawPf.abstract #[x]) false
    let pf ← mkExpectedTypeHint pfWrapped (← mkEq orig finalE)
    return some { expr := finalE, proof? := some pf }

/-- Try a single peeling step on `(fn k)`, preserving local `let` structure to avoid exponential
term duplication on chains like `let gm₁ := if ...; let gm₂ := if ...; ...`. -/
private partial def peelApplied (cfg : Config) (fn k : Expr) (fuel : Nat) :
    MetaM (Option Simp.Result) := do
  if fuel == 0 then return none
  let fn := fn.cleanupAnnotations
  -- 1. Head `let`: `((let x := val; body) k)` is defeq to `let x := val; (body k)`.
  if let .letE n ty val body _ := fn then
    return ← peelUnderLet (mkApp fn k) n ty val fun x =>
      peelApplied cfg (body.instantiate1 x) k (fuel - 1)
  -- 2. Head `lambda`: `((fun x => body) k)` beta-reduces cleanly (peeling nested `let`s too).
  if let .lam _ _ body _ := fn then
    let reduced := body.instantiate1 k
    let rec peelReduced (e : Expr) (f : Nat) : MetaM (Option Simp.Result) := do
      if f == 0 then return none
      match e with
      | .app fn' k' => peelApplied cfg fn' k' (f - 1)
      | .letE n ty val b _ =>
        peelUnderLet e n ty val fun x => peelReduced (b.instantiate1 x) (f - 1)
      | _ => return none
    match ← peelReduced reduced fuel with
    | some r => return some r
    | none => return some { expr := reduced, proof? := none }
  -- 3. `Data.mem`/`Data.regs` and general structure projections (constructors, `ite`, `let`s).
  if let some (pr, isDataProj) ← reduceProj? cfg fn then
    let stepRes ← pr.addExtraArgs #[k]
    match ← peelApplied cfg pr.expr k (fuel - 1) with
    | some r₂ => return some (← stepRes.mkEqTrans r₂)
    | none => if isDataProj then return some stepRes else return none
  -- 4. Direct `Function.update f a v k`.
  if let some u := matchNondepUpdate? fn then
    if u.a == k then
      let pf ← mkUpdateEqProof fn u k (← mkEqRefl k)
      return some { expr := u.v, proof? := some pf }
    if let some hne ← proveNe? cfg u.α k u.a then
      let pf ← mkAppOptM ``Function.update_of_ne
        #[some u.α, some u.motive, some u.inst, some k, some u.a, some hne, some u.v, some u.f]
      let next := mkApp u.f k
      let step : Simp.Result := { expr := next, proof? := some pf }
      match ← peelApplied cfg u.f k (fuel - 1) with
      | some r₂ => return some (← step.mkEqTrans r₂)
      | none => return some step
    if let some heq ← proveEq? cfg u.α k u.a then
      let pf ← mkUpdateEqProof fn u k heq
      return some { expr := u.v, proof? := some pf }
    return none
  -- 5. Conditional `(if p then t else e) k`.
  if let some it := matchIte? fn then
    if let some r ← reduceIte? cfg it then
      let step ← r.addExtraArgs #[k]
      match ← peelApplied cfg r.expr k (fuel - 1) with
      | some r₂ => return some (← step.mkEqTrans r₂)
      | none => return some step
    -- Reduce `Data.mem`/`Data.regs` and structure projections inside `then`/`else` branches.
    let tryBranchProj (inThen : Bool) : MetaM (Option Simp.Result) := do
      let brExpr := if inThen then it.tBranch else it.eBranch
      let some (pr, isDataProj) ← reduceProj? cfg brExpr | return none
      let mkIte (br : Expr) := if inThen then
        mkApp5 fn.getAppFn it.γ it.p it.dec br it.eBranch
      else
        mkApp5 fn.getAppFn it.γ it.p it.dec it.tBranch br
      let pf? ← pr.proof?.mapM fun p => do
        let lam ← withLocalDeclD `br it.γ fun br => mkLambdaFVars #[br] (mkIte br)
        mkCongrFun (← mkCongrArg lam p) k
      let fn' := mkIte pr.expr
      let step : Simp.Result := { expr := mkApp fn' k, proof? := pf? }
      match ← peelApplied cfg fn' k (fuel - 1) with
      | some r₂ => return some (← step.mkEqTrans r₂)
      | none => return if isDataProj then some step else none
    if let some r ← tryBranchProj true then return some r
    if let some r ← tryBranchProj false then return some r
    -- `then` branch is `Function.update f a v`! Collapse under assumption `hp : p` WITHOUT split!
    if let some u := matchNondepUpdate? it.tBranch then
      if let some hfun ← proveUnderHyp? it.p (proveNe? cfg u.α k u.a) then
        if u.f == it.eBranch then
          let pf ← mkAppOptM ``UpdateSimp.ite_update_of_ne
            #[some u.α, some u.β, some u.inst, some it.p, some it.dec,
              some u.f, some u.a, some u.v, some k, some hfun]
          let next := mkApp u.f k
          let step : Simp.Result := { expr := next, proof? := some pf }
          match ← peelApplied cfg u.f k (fuel - 1) with
          | some r₂ => return some (← step.mkEqTrans r₂)
          | none => return some step
        else
          let pf ← mkAppOptM ``UpdateSimp.ite_update_then_of_ne
            #[some u.α, some u.β, some u.inst, some it.p, some it.dec,
              some u.f, some it.eBranch, some u.a, some u.v, some k, some hfun]
          let fn' := mkApp5 fn.getAppFn it.γ it.p it.dec u.f it.eBranch
          let next := mkApp fn' k
          let step : Simp.Result := { expr := next, proof? := some pf }
          match ← peelApplied cfg fn' k (fuel - 1) with
          | some r₂ => return some (← step.mkEqTrans r₂)
          | none => return some step
      if let some hfun ← proveUnderHyp? it.p (proveEq? cfg u.α k u.a) then
        let pf ← mkAppOptM ``UpdateSimp.ite_update_then_of_eq
          #[some u.α, some u.β, some u.inst, some it.p, some it.dec,
            some u.f, some it.eBranch, some u.a, some u.v, some k, some hfun]
        let rhsEqTy ← inferType pf
        let some (_, _, rhs) := rhsEqTy.eq? | return none
        return some { expr := rhs, proof? := some pf }
    -- `else` branch is `Function.update g a v`! Collapse under `hnp : ¬p` WITHOUT splitting!
    let notP := mkApp (mkConst ``Not) it.p
    if let some u := matchNondepUpdate? it.eBranch then
      if let some hfun ← proveUnderHyp? notP (proveNe? cfg u.α k u.a) then
        if u.f == it.tBranch then
          let pf ← mkAppOptM ``UpdateSimp.ite_update_else_same_of_ne
            #[some u.α, some u.β, some u.inst, some it.p, some it.dec,
              some u.f, some u.a, some u.v, some k, some hfun]
          let next := mkApp u.f k
          let step : Simp.Result := { expr := next, proof? := some pf }
          match ← peelApplied cfg u.f k (fuel - 1) with
          | some r₂ => return some (← step.mkEqTrans r₂)
          | none => return some step
        else
          let pf ← mkAppOptM ``UpdateSimp.ite_update_else_of_ne
            #[some u.α, some u.β, some u.inst, some it.p, some it.dec,
              some it.tBranch, some u.f, some u.a, some u.v, some k, some hfun]
          let fn' := mkApp5 fn.getAppFn it.γ it.p it.dec it.tBranch u.f
          let next := mkApp fn' k
          let step : Simp.Result := { expr := next, proof? := some pf }
          match ← peelApplied cfg fn' k (fuel - 1) with
          | some r₂ => return some (← step.mkEqTrans r₂)
          | none => return some step
      if let some hfun ← proveUnderHyp? notP (proveEq? cfg u.α k u.a) then
        let pf ← mkAppOptM ``UpdateSimp.ite_update_else_of_eq
          #[some u.α, some u.β, some u.inst, some it.p, some it.dec,
            some it.tBranch, some u.f, some u.a, some u.v, some k, some hfun]
        let rhsEqTy ← inferType pf
        let some (_, _, rhs) := rhsEqTy.eq? | return none
        return some { expr := rhs, proof? := some pf }
    return none
  -- 6. Single-step unfold of a `let`-bound `fvar` / user-named `def`, or `eqRewrites` rewrite.
  if let some pr ← unfoldHeadMap? cfg fn then
    let stepRes ← pr.addExtraArgs #[k]
    match ← peelApplied cfg pr.expr k (fuel - 1) with
    | some r => return some (← stepRes.mkEqTrans r)
    | none => return none
  return none

/-- Single `Simp.pre` step invoked inside `update_simp`. -/
private def simpPreStep (cfg : Config) (e : Expr) : SimpM Simp.Step := do
  if let .app fn k := e then
    if let some r ← peelApplied cfg fn k maxPeelSteps then
      return .visit r
    if let some (r, true) ← reduceProj? cfg e then
      return .visit r
    -- Lean's default congruence skips the index argument of `Function.update` because its
    -- declared codomain `(fun _ => β) a` has a unreduced beta-redex mentioning `a`. When `fn`
    -- has non-dependent codomain after `headBeta`, simplify `k` first and then peel `fn k'`.
    if k.isApp then
      if let .forallE _ α β _ ← whnfD (← inferType fn) then
        let β' := β.headBeta
        if !β'.hasLooseBVars then
          let kr ← Simp.simp k
          if kr.expr != k then
            let pfk ← kr.getProof
            let pf₁ ← mkAppOptM ``congrArg
              #[some α, some β', some k, some kr.expr, some fn, some pfk]
            let step₁ : Simp.Result := { expr := mkApp fn kr.expr, proof? := some pf₁ }
            match ← peelApplied cfg fn kr.expr maxPeelSteps with
            | some r₂ => return .visit (← step₁.mkEqTrans r₂)
            | none => return .visit step₁
  if cfg.reduceIteVals then
    if let some it := matchIte? e then
      if let some r ← reduceIte? cfg it then
        return .visit r
  return .continue

/-- Reduce a single `Function.update f a v k` expression as a `simp` procedure. -/
def reduceUpdateStep : Simp.Simproc := fun e => do
  let .app fn k := e | return .continue
  let some r ← peelApplied { reduceIteVals := false } fn k maxPeelSteps | return .continue
  return .visit r

/-- Run `update_simp` over a single proposition `e`, returning the `Simp.Result`. -/
private def simpProp (cfg : Config) (e : Expr) : MetaM Simp.Result := do
  let ctx ← Simp.mkContext
    (config := { zeta := false, beta := true, eta := false, decide := false })
  let methods : Simp.Methods := { pre := simpPreStep cfg }
  let (r, _) ← Simp.main e ctx (methods := methods)
  return r

/-- Parse the bracket arguments `update_simp [x₁, x₂, ...]` into constant definitions to unfold,
non-arithmetic function/structure equality rewrites, and extra arithmetic hints. -/
private def parseArgs (args : Array Term) :
    TacticM (NameSet × Array (Expr ⊕ Name) × Array Expr) := do
  let mut defs : NameSet := {}
  let mut eqRws : Array (Expr ⊕ Name) := #[]
  let mut hints : Array Expr := #[]
  for stx in args do
    if stx.raw.isIdent then
      let isLocal ← withMainContext do
        match (← getLCtx).findFromUserName? stx.raw.getId with
        | some decl => return !decl.isImplementationDetail
        | none => return false
      if !isLocal then
        let name? ← try
          some <$> realizeGlobalConstNoOverload stx
        catch _ =>
          pure none
        if let some name := name? then
          let env ← getEnv
          if let some info := env.find? name then
            if info.isDef then
              defs := defs.insert name
              continue
            if ← isMapOrStructEqType info.type then
              eqRws := eqRws.push (.inr name)
              continue
    let (e, isEqRw) ← withMainContext do
      let e ← elabTerm stx none
      return (e, ← isMapOrStructEqType (← inferType e))
    if isEqRw then
      eqRws := eqRws.push (.inl e)
    else
      hints := hints.push e
  return (defs, eqRws, hints)

/-- Simplify chained and conditional `Function.update` applications without splitting `if` guards.

* `update_simp` peels `Function.update f a v k` and `(if p then Function.update f a v else g) k`
  in the goal using local facts, `decide`, `omega` (with `@[wram_arith]` unfolding), and
  `stride_omega` (strided injectivity and bounds), automatically closing trivial equalities
  `lhs = rhs` when `lhs` and `rhs` become definitionally equal.
* `update_simp [d₁, h_eq, h₁]` additionally unfolds head definitions `d₁`, rewrites head maps or
  projected structures using function/structure equalities `h_eq` (e.g. `ym : y.mem = ...` or
  `step_mem : ∀ x, (stepData x).mem = ...`), and supplies arithmetic hints `h₁` to `StrideOmega`.
* `update_simp [...] at h₁ h₂ ⊢` rewrites in the named hypotheses and/or the goal.
* `update_simp [...] using e` simplifies both the goal and `e`'s type and closes the goal with
  `e`, exposing any explicit `?_` holes in `e` as subgoals. -/
syntax (name := updateSimp)
  "update_simp" (" [" term,* "]")? (ppSpace Lean.Parser.Tactic.location)? (" using " term)? : tactic

private def mkConfig (args : Option (Syntax.TSepArray `term ",")) : TacticM Config := do
  recordExtraModUse (isMeta := false) `Init.Omega
  recordExtraModUse (isMeta := false) `CslibFrontier.Tactic.StrideOmega
  recordExtraModUse (isMeta := false) `CslibFrontier.Tactic.UpdateSimp
  let rawArgs := (args.map (·.getElems)).getD #[]
  let (unfoldDefs, eqRewrites, extraHints) ← parseArgs rawArgs
  return { unfoldDefs, eqRewrites, extraHints }

@[inherit_doc updateSimp]
elab_rules : tactic
  | `(tactic| update_simp $[[$_args,*]]? $_loc:location using $_e) =>
    throwError "update_simp: `at` and `using` cannot be combined"
  | `(tactic| update_simp $[[$args,*]]? using $e) => focus do
    let cfg ← mkConfig args
    let g ← getMainGoal
    g.withContext do
      let target ← instantiateMVars (← g.getType)
      let r ← simpProp cfg target
      let g' ← if r.expr != target then applySimpResultToTarget g target r else pure g
      replaceMainGoal [g']
      g'.withContext do
        let target' ← instantiateMVars (← g'.getType)
        let mvarCounterSaved := (← getMCtx).mvarCounter
        let runElab (expected? : Option Expr) : TacticM Expr := do
          let savedMsgs ← Core.getMessageLog
          Core.resetMessageLog
          let v ← try
            let v ← withoutRecover <| Term.withoutErrToSorry <|
              match expected? with | none => elabTerm e none | some ty => elabTermEnsuringType e ty
            withoutRecover <| Term.synthesizeSyntheticMVarsNoPostponing
            instantiateMVars v
          catch ex => Core.setMessageLog savedMsgs; throw ex
          let newMsgs ← Core.getMessageLog
          Core.setMessageLog savedMsgs
          if newMsgs.hasErrors then
            throwError ((newMsgs.toList.find? (·.severity == .error)).map (·.data)
              |>.getD m!"update_simp using: failed to elaborate term")
          Core.setMessageLog (savedMsgs ++ newMsgs)
          return v
        let saved ← saveState
        let eVal ← try runElab none catch _ => saved.restore; runElab (some target')
        let eTy ← instantiateMVars (← inferType eVal)
        let rE ← simpProp cfg eTy
        let eVal' ← match rE.proof? with | some h => mkEqMP h eVal | none => pure eVal
        let eTy' ← instantiateMVars (← inferType eVal')
        unless (← isDefEq eTy' target') do
          throwError "update_simp using: term has simplified type{indentExpr eTy'}\n\
            expected{indentExpr target'}"
        let eVal' ← instantiateMVars eVal'
        let fresh ← (← filterOldMVars (← getMVars eVal') mvarCounterSaved).toList.filterM fun m =>
          return !(← m.isAssigned) && !(← Term.isLetRecAuxMVar m)
        if ← fresh.anyM fun m => return (← m.getKind).isNatural then
          throwError "update_simp using: term has unassigned placeholder(s)"
        tagUntaggedGoals (← g'.getTag) `update_simp fresh
        unless (← g'.checkedAssign eVal') do
          throwTacticEx `update_simp g' m!"attempting to close the goal using{indentExpr eVal'}"
        replaceMainGoal fresh
  | `(tactic| update_simp $[[$args,*]]? $(loc)?) => do
    let cfg ← mkConfig args
    let loc := expandOptLocation (Lean.mkNullNode (loc.toArray.map (·.raw)))
    withLocation loc
      (atLocal := fun fvarId => do
        let g ← getMainGoal
        g.withContext do
          let decl ← fvarId.getDecl
          let ty ← instantiateMVars decl.type
          let r ← simpProp cfg ty
          if r.expr != ty then
            let some (_, g') ← applySimpResultToLocalDecl g fvarId r (mayCloseGoal := true)
              | setGoals []; return
            replaceMainGoal [g'])
      (atTarget := do
        let g ← getMainGoal
        g.withContext do
          let target ← instantiateMVars (← g.getType)
          let r ← simpProp cfg target
          let g' ← if r.expr != target then
            applySimpResultToTarget g target r
          else
            pure g
          let closed ← g'.withContext do
            if let some (_, lhs, rhs) := (← instantiateMVars (← g'.getType)).eq? then
              if lhs == rhs then
                g'.assign (← mkEqRefl lhs)
                return true
            if hasHugePowOrShift r.expr then return false
            let saved ← saveState
            tryCatchRuntimeEx
              (do g'.refl; return true)
              (fun _ => do saved.restore; return false)
          if closed then
            replaceMainGoal []
          else if r.expr == target then
            throwError "update_simp: made no progress on target"
          else
            replaceMainGoal [g'])
      (failed := fun mvarId =>
        throwError "update_simp: made no progress in {mvarId}")

end Cslib.Tactic.UpdateSimp

end

public section

namespace Cslib.Tactic.UpdateSimp

/-- `simp` procedure reducing chained/conditional `Function.update f a v k` applications via
`update_simp`. -/
simproc_decl reduceUpdate (Function.update _ _ _ _) := reduceUpdateStep

end Cslib.Tactic.UpdateSimp

end
