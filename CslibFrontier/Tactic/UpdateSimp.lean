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
  if lets.isEmpty then return some (α, lhs, rhs)
  let rhsWrapped := lets.foldr (fun (n, ty, val) acc => .letE n ty val acc false) rhs
  if !α.hasLooseBVars && !lhs.hasLooseBVars then return some (α, lhs, rhsWrapped)
  let vals := lets.foldl (init := #[]) fun acc (_, _, val) => acc.push (val.instantiateRev acc)
  return some (α.instantiateRev vals, lhs.instantiateRev vals, rhsWrapped)

/-- Check whether `ty` is a function or structure equality (possibly universally quantified). -/
private def isMapOrStructEqType (ty : Expr) : MetaM Bool := do
  forallTelescopeReducing (← instantiateMVars ty) fun _ body => do
    let some (α, _, _) := splitLetEq? (← instantiateMVars body) | return false
    let α ← whnf α
    if isArithType α then return false
    if α.isForall then return true
    let env ← getEnv
    return match α.getAppFn with | .const n _ => isStructure env n | _ => false

/-- Run a speculative probe silently, restoring both `Meta` state and `Core.State.messages` if it
returns `none`, throws, or emits any error or warning. -/
private def runSilentProbe? {α : Type} (act : MetaM (Option α)) : MetaM (Option α) := do
  let saved ← saveState
  let savedMsgs ← Core.getMessageLog
  Core.resetMessageLog
  let restore : MetaM (Option α) := do Core.setMessageLog savedMsgs; saved.restore; return none
  tryCatchRuntimeEx (do
    let res? ← act
    let newMsgs ← Core.getMessageLog
    if res?.isNone || newMsgs.hasErrors || newMsgs.toList.any (·.severity == .warning) then
      restore
    else
      Core.setMessageLog (savedMsgs ++ newMsgs)
      return res?) (fun _ => restore)

/-- Extract `(isShift, base, exp)` from `HPow`/`Nat.pow`/`Int.pow`/`HShiftLeft`/`Nat.shiftLeft`/
`Int.shiftLeft` applications. -/
private def powOrShiftArgs? (e : Expr) : Option (Bool × Expr × Expr) :=
  match e.getAppFn, e.getAppArgs with
  | .const ``HPow.hPow _, #[_, _, _, _, b, k]
  | .const ``Nat.pow _, #[b, k] | .const ``Int.pow _, #[b, k] => some (false, b, k)
  | .const ``HShiftLeft.hShiftLeft _, #[_, _, _, _, b, k]
  | .const ``Nat.shiftLeft _, #[b, k] | .const ``Int.shiftLeft _, #[b, k] => some (true, b, k)
  | _, _ => none

/-- Approximate `(min val 257, min ceilLog2 257)` for ground-through-`let` integer/nat expressions
(`257` marks values or bit-widths exceeding Lean's `256` exponentiation threshold). -/
private partial def natBoundGo (memo : IO.Ref (Std.HashMap Expr (Option (Nat × Nat))))
    (e : Expr) (fuel : Nat) : MetaM (Option (Nat × Nat)) := do
  if fuel == 0 then return none
  let e := e.consumeMData
  if let some r := (← memo.get)[e]? then return r
  let ofNat (n : Nat) : Nat × Nat :=
    (min n 257, if n ≤ 1 then 0 else min ((n - 1).log2 + 1) 257)
  let go (x : Expr) := natBoundGo memo x (fuel - 1)
  let bin (op fb : Nat → Nat → Nat) (a b : Expr) : MetaM (Option (Nat × Nat)) := do
    let (some (v1, b1), some (v2, b2)) := (← go a, ← go b) | return none
    return some (if v1 < 257 && v2 < 257 then ofNat (op v1 v2) else (257, min (fb b1 b2) 257))
  let compute : MetaM (Option (Nat × Nat)) := do
    if let some n := e.nat? then return some (ofNat n)
    if e.isAppOfArity ``OfNat.ofNat 3 then
      if let some n := e.getAppArgs[1]!.rawNatLit? then return some (ofNat n)
    if let .fvar fid := e then return ← (← fid.getValue?).bindM go
    if let .letE n ty val body _ := e then
      return ← withLetDecl n ty val (nondep := false) fun x => go (body.instantiate1 x)
    if e.isAppOfArity ``Nat.succ 1 then
      let some (v, b) ← go e.appArg! | return none
      return some (if v < 257 then ofNat (v + 1) else (257, min (b + 1) 257))
    if e.isAppOfArity ``Neg.neg 3 || e.isAppOfArity ``Int.ofNat 1 ||
        e.isAppOfArity ``Int.negOfNat 1 then return ← go e.appArg!
    if let some (isShift, base, exp) := powOrShiftArgs? e then
      let some (ve, _) ← go exp | return none
      if ve > 256 then return some (257, 257)
      let some (vb, bb) ← go base | return none
      if !isShift && ve == 0 then return some (1, 0)
      if (isShift && vb == 0) || (!isShift && vb ≤ 1) then return some (vb, 0)
      let bits := if isShift then bb + ve else bb * ve
      if bits > 256 then return some (257, 257)
      return some (if bits ≤ 8 then ofNat (if isShift then vb <<< ve else vb ^ ve) else (257, bits))
    match e.getAppFn, e.getAppArgs with
    | .const ``HAdd.hAdd _, #[_, _, _, _, a, b] | .const ``Nat.add _, #[a, b]
    | .const ``Int.add _, #[a, b] | .const ``Int.sub _, #[a, b] => bin (· + ·) (max · · + 1) a b
    | .const ``HSub.hSub _, #[α, _, _, _, a, b] =>
      bin (if α.isConstOf ``Int then (· + ·) else (· - ·)) (max · · + 1) a b
    | .const ``Nat.sub _, #[a, b] => bin (· - ·) (max · · + 1) a b
    | .const ``HMul.hMul _, #[_, _, _, _, a, b] | .const ``Nat.mul _, #[a, b]
    | .const ``Int.mul _, #[a, b] => bin (· * ·) (· + ·) a b
    | _, _ => return none
  let res ← compute
  memo.modify (·.insert e res)
  return res

/-- True when `e` references a non-`let` free variable (after chasing local `let` values). -/
private partial def hasFreeNonLetFVarGo (seen : IO.Ref ExprSet) (cur : Expr) : MetaM Bool := do
  if !cur.hasFVar || (← seen.get).contains cur then return false
  seen.modify (·.insert cur)
  let go := hasFreeNonLetFVarGo seen
  match cur with
  | .fvar fid => if let some v ← fid.getValue? then go v else return true
  | .app f a | .lam _ f a _ | .forallE _ f a _ => return (← go f) || (← go a)
  | .letE _ t v b _ => return (← go t) || (← go v) || (← go b)
  | .mdata _ b | .proj _ _ b => go b
  | _ => return false

/-- Guard `decide`, `StrideOmega.prove?`, `isDefEq`, and `rfl` against huge single-level, nested,
or `let`-bound powers/shifts whose evaluation stalls, warns, or crashes Lean. -/
private partial def hasHugePowOrShiftGo (unfoldDefs : NameSet) (seen : IO.Ref ExprSet)
    (memo : IO.Ref (Std.HashMap Expr (Option (Nat × Nat)))) (cur : Expr) : MetaM Bool := do
  if (← seen.get).contains cur then return false
  seen.modify (·.insert cur)
  let go := hasHugePowOrShiftGo unfoldDefs seen memo
  if let some (_, _, exp) := powOrShiftArgs? cur then
    match ← natBoundGo memo exp 64 with
    | some (ve, _) => if ve > 256 then return true
    | none => if !(← hasFreeNonLetFVarGo (← IO.mkRef {}) exp) then return true
    if let some (_, bits) ← natBoundGo memo cur 64 then
      if bits > 256 then return true
  if let .const name us := cur.getAppFn then
    if unfoldDefs.contains name && !(← isRecursiveDefinition name) then
      let info ← getConstInfo name
      if info.hasValue && info.levelParams.length == us.length then
        if ← go ((← instantiateValueLevelParams info us).betaRev cur.getAppRevArgs false) then
          return true
  match cur with
  | .fvar fid => if let some v ← fid.getValue? then go v else return false
  | .app f a => return (← go f) || (← go a)
  | .lam n t b bi | .forallE n t b bi =>
    if ← go t then return true
    if !b.hasLooseBVars then go b else withLocalDecl n bi t fun x => go (b.instantiate1 x)
  | .letE n t v b _ =>
    if (← go t) || (← go v) then return true
    if !b.hasLooseBVars then go b
    else withLetDecl n t v (nondep := false) fun x => go (b.instantiate1 x)
  | .mdata _ b | .proj _ _ b => go b
  | _ => return false

private def hasHugePowOrShift (unfoldDefs : NameSet) (e : Expr) : MetaM Bool := do
  hasHugePowOrShiftGo unfoldDefs (← IO.mkRef {}) (← IO.mkRef {}) e

/-- Match a `(pf, ty)` candidate against `prop` (including symmetric `Eq`/`Ne`, `¬ (a = b)` /
`a = b → False` ↔ `a ≠ b`, quantified hints, and reducible `isDefEq` inside a fresh metavariable
depth), rejecting proofs with unassigned expression or universe level metavariables. -/
private def matchExactCandidate? (unfoldDefs : NameSet) (pf ty prop : Expr) (tryDefEq : Bool)
    (allowQuant : Bool := false) : MetaM (Option Expr) := do
  let checkPf (e : Expr) : MetaM (Option Expr) := do
    let e ← instantiateMVars e
    if e.hasMVar || e.hasLevelMVar then return none else return some e
  let normNe (e : Expr) : MetaM Expr := do
    let e := if e.isForall && !e.bindingBody!.hasLooseBVars && e.bindingBody!.isConstOf ``False
      then mkApp (mkConst ``Not) e.bindingDomain! else e
    if e.isAppOfArity ``Not 1 && e.appArg!.isAppOfArity ``Eq 3 then
      let a := e.appArg!.getAppArgs
      return ← mkAppOptM ``Ne #[some a[0]!, some a[1]!, some a[2]!]
    return e
  let ty ← normNe ty
  let prop' ← normNe prop
  if ty == prop' then return ← checkPf pf
  if prop'.isAppOfArity ``Eq 3 then
    let a := prop'.getAppArgs
    if ty == mkApp3 prop'.getAppFn a[0]! a[2]! a[1]! then return ← checkPf (← mkEqSymm pf)
  if prop'.isAppOfArity ``Ne 3 then
    let a := prop'.getAppArgs
    if ty == mkApp3 prop'.getAppFn a[0]! a[2]! a[1]! then
      return ← checkPf (← mkAppM ``Ne.symm #[pf])
  if !tryDefEq || prop'.hasMVar || ty.hasMVar ||
      (← hasHugePowOrShift unfoldDefs prop') || (← hasHugePowOrShift unfoldDefs ty) then
    return none
  runSilentProbe? <| withNewMCtxDepth do
    let (mvars, _, body) ← if allowQuant && ty.isForall && !ty.isAppOfArity ``Not 1 then
      forallMetaTelescopeReducing ty else pure (#[], #[], ty)
    let body ← normNe body
    let mkPf := do
      unless ← mvars.allM fun m => return (← m.mvarId!.isAssigned) do return none
      checkPf (mkAppN pf mvars)
    if ← withReducible <| isDefEq body prop' then
      if let some pf' ← mkPf then return some (← mkExpectedTypeHint pf' prop)
    if prop'.isAppOfArity ``Ne 3 then
      let a := prop'.getAppArgs
      if ← withReducible <| isDefEq body (mkApp3 prop'.getAppFn a[0]! a[2]! a[1]!) then
        if let some pf' ← mkPf then
          return some (← mkExpectedTypeHint (← mkAppM ``Ne.symm #[pf']) prop)
    return none

/-- Look up a proof of `prop` in `cfg.extraHints` or the local context (including symmetric
equality/disequality, `¬ (a = b)` / `a = b → False` ↔ `a ≠ b`, and quantified/reducible extra
hints). -/
private def findExactProof? (cfg : Config) (prop : Expr) : MetaM (Option Expr) := do
  let prop ← instantiateMVars prop
  for h in cfg.extraHints do
    let ty ← instantiateMVars (← inferType h)
    if let some pf ← matchExactCandidate? cfg.unfoldDefs h ty prop true true then return some pf
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if let some pf ← matchExactCandidate? cfg.unfoldDefs d.toExpr ty prop false then return some pf
  return none

/-- Try to decide a ground proposition via `decide`, verifying that `decide prop` reduces to
`true` under default transparency inside a fresh metavariable depth and tight heartbeat cap so
false propositions, huge powers, non-reducing instances, and outer mvars are never affected. -/
private def tryDecide? (unfoldDefs : NameSet) (prop : Expr) : MetaM (Option Expr) := do
  if prop.hasFVar || prop.hasMVar || prop.hasLevelMVar || (← hasHugePowOrShift unfoldDefs prop) then
    return none
  runSilentProbe? <| withCurrHeartbeats <|
    withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 2_000_000 }) <|
      withNewMCtxDepth do
        let dec ← mkDecide prop
        unless dec.isAppOfArity ``decide 2 && (← withDefault <| whnf dec).isConstOf ``Bool.true do
          return none
        let rflTrue ← mkAppOptM ``Eq.refl #[some (mkConst ``Bool), some (mkConst ``Bool.true)]
        let eqPf ← mkExpectedTypeHint rflTrue (← mkEq dec (mkConst ``Bool.true))
        let pf ← instantiateMVars (mkApp3 (mkConst ``of_decide_eq_true) prop dec.appArg! eqPf)
        return if pf.hasMVar || pf.hasLevelMVar then none else some pf

/-- Invoke `StrideOmega.prove?` after stripping huge powers/shifts from `prop`, `cfg.extraHints`,
and the local context so `Omega` cannot crash on oversized ground `Nat.pow`/`Nat.shiftLeft`. -/
private def proveStrideOmegaSafe? (cfg : Config) (prop : Expr) : MetaM (Option Expr) := do
  let memo ← IO.mkRef {}
  let huge e := do hasHugePowOrShiftGo cfg.unfoldDefs (← IO.mkRef {}) memo e
  if ← huge prop then return none
  let safeHints ← cfg.extraHints.filterM fun h =>
    return !(← huge (← instantiateMVars (← inferType h)))
  let mut bad : Array FVarId := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let badVal ← match d.value? with | some v => huge (← instantiateMVars v) | none => pure false
    if (← huge (← instantiateMVars d.type)) || badVal then bad := bad.push d.fvarId
  runSilentProbe? do
    let call := Cslib.Tactic.StrideOmega.prove? prop cfg.unfoldDefs safeHints cfg.heartbeatCap
    if bad.isEmpty then call
    else
      let m' ← (← mkFreshExprSyntheticOpaqueMVar prop).mvarId!.tryClearMany bad
      m'.withContext do if bad.any (← getLCtx).contains then return none else call

/-- Reduce `e.val` for `e : Fin n` structurally through `cfg.unfoldDefs`, `Fin.castAdd`, `Fin.mk`,
and `Fin n` numerals (`k % n`) so `StrideOmega` sees plain `ℕ` atoms (keeping `Fin.val x`). -/
private def finValExpr (cfg : Config) (n e : Expr) : MetaM Expr := do
  let mut cur := e
  let mut curN := n
  for _ in [:8] do
    if cur.isAppOfArity ``Fin.mk 3 then return cur.getAppArgs[1]!
    if let some k := cur.nat? then return ← mkAppM ``HMod.hMod #[mkNatLit k, curN]
    if cur.isAppOfArity ``Fin.castAdd 3 then
      curN := cur.getAppArgs[0]!; cur := cur.appArg!; continue
    if let .const name us := cur.getAppFn then
      if cfg.unfoldDefs.contains name then
        let info ← getConstInfo name
        if info.hasValue && info.levelParams.length == us.length then
          cur := (← instantiateValueLevelParams info us).betaRev cur.getAppRevArgs false
          continue
    break
  mkAppM ``Fin.val #[cur]

/-- Prove `a ≠ b` on `Fin n` via `Fin.ne_of_val_ne` when reducing `.val` through `Fin.mk`,
`Fin.castAdd`, `Fin n` numerals, or `cfg.unfoldDefs` exposes an underlying `ℕ` disequality. -/
private def tryFinValNe? (cfg : Config) (n a b : Expr) : MetaM (Option Expr) := do
  if a.hasMVar || b.hasMVar || n.hasMVar then return none
  runSilentProbe? <| withNewMCtxDepth do
    let finAVal ← mkAppM ``Fin.val #[a]
    let finBVal ← mkAppM ``Fin.val #[b]
    let aVal ← finValExpr cfg n a
    let bVal ← finValExpr cfg n b
    if aVal == finAVal && bVal == finBVal then return none
    let valNe ← mkAppM ``Ne #[aVal, bVal]
    let expectedValNe ← mkAppM ``Ne #[finAVal, finBVal]
    let some hVal ← proveStrideOmegaSafe? cfg valNe | return none
    unless ← withDefault <| isDefEq valNe expectedValNe do return none
    let hVal ← instantiateMVars (← mkExpectedTypeHint hVal expectedValNe)
    if hVal.hasMVar || hVal.hasLevelMVar then return none
    return some (← mkAppOptM ``Fin.ne_of_val_ne #[none, some a, some b, some hVal])

/-- Silently attempt to prove an arithmetic/boolean proposition `prop` using `decide`, exact lookup,
`StrideOmega.prove?`, or `Fin.ne_of_val_ne` value reduction. -/
private def proveProp? (cfg : Config) (prop : Expr) : MetaM (Option Expr) := do
  let prop ← instantiateMVars prop
  if let some h ← tryDecide? cfg.unfoldDefs prop then return some h
  if let some h ← findExactProof? cfg prop then return some h
  if prop.isAppOfArity ``Eq 3 then
    let args := prop.getAppArgs
    if args[1]! == args[2]! then return some (← mkEqRefl args[1]!)
    if args[0]!.isConstOf ``Nat then
      if let (some m, some n) := (args[1]!.nat?, args[2]!.nat?) then
        if m == n then return some (← mkEqRefl args[1]!) else return none
  if prop.isAppOfArity ``Ne 3 then
    let args := prop.getAppArgs
    if args[1]! == args[2]! then return none
    if args[0]!.isConstOf ``Nat then
      if let (some m, some n) := (args[1]!.nat?, args[2]!.nat?) then
        if m == n then return none
  if let some h ← proveStrideOmegaSafe? cfg prop then return some h
  if prop.isAppOfArity ``Ne 3 then
    let args := prop.getAppArgs
    let ty ← whnfR args[0]!
    if ty.isAppOfArity ``Fin 1 then
      if let some h ← tryFinValNe? cfg ty.appArg! args[1]! args[2]! then return some h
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
  if !fn.isAppOfArity ``Function.update 6 then none else
    let args := fn.getAppArgs
    match args[1]! with
    | .lam _ _ body _ => if body.hasLooseBVars then none else
      some { α := args[0]!, motive := args[1]!, β := body, inst := args[2]!,
             f := args[3]!, a := args[4]!, v := args[5]! }
    | _ => none

/-- Match an `ite` expression `@ite γ p dec t e`. -/
private structure IteApp where
  γ : Expr
  p : Expr
  dec : Expr
  tBranch : Expr
  eBranch : Expr

private def matchIte? (e : Expr) : Option IteApp :=
  if !e.isAppOfArity ``ite 5 then none else
    let a := e.getAppArgs
    some { γ := a[0]!, p := a[1]!, dec := a[2]!, tBranch := a[3]!, eBranch := a[4]! }

/-- Try rewriting `target` using a single equality proof `pf0` (possibly universally quantified). -/
private def tryRewriteWith (pf0 target : Expr) : MetaM (Option Simp.Result) :=
  runSilentProbe? do
    let pfTy ← instantiateMVars (← inferType pf0)
    let (mvars, _, body) ← forallMetaTelescopeReducing pfTy
    let body ← instantiateMVars body
    let some (_, lhs, rhs) := splitLetEq? body | return none
    unless ← withReducible <| isDefEq lhs target do return none
    unless ← mvars.allM fun m => return (← m.mvarId!.isAssigned) do return none
    let pf ← instantiateMVars (mkAppN pf0 mvars)
    let rhs' ← instantiateMVars rhs
    if rhs' == target || pf.hasMVar || pf.hasLevelMVar || rhs'.hasMVar then return none
    let pf ← if body.consumeMData.isLet then mkExpectedTypeHint pf (← mkEq target rhs') else pure pf
    return some { expr := rhs', proof? := some pf }

/-- Try rewriting `target` using one of the user-supplied function/structure equalities in
`cfg.eqRewrites`. -/
private def rewriteExpr? (cfg : Config) (target : Expr) : MetaM (Option Simp.Result) := do
  for item in cfg.eqRewrites do
    let pf0 ← match item with | .inl e => pure e | .inr name => mkConstWithFreshMVarLevels name
    if let some r ← tryRewriteWith pf0 target then return some r
  return none

/-- Unfold one head step of `e` when `e` is a `let`-bound `fvar` or a constant in `cfg.unfoldDefs`,
or rewrite `e` via `cfg.eqRewrites`. For `let` `fvar`s, `allow` filters which expanded heads are
worth unfolding. Recursive definitions unfold via their equation theorems (`getEqnsFor?`) rather
than raw kernel `brecOn` bodies. -/
private def unwrapHead? (cfg : Config) (e : Expr) (allow : Expr → MetaM Bool) :
    MetaM (Option Simp.Result) := do
  if let some r ← rewriteExpr? cfg e then return some r
  match e.getAppFn with
  | .fvar fvarId =>
    let some val ← fvarId.getValue? | return none
    let expanded := (← instantiateMVars val).betaRev e.getAppRevArgs
    return if ← allow expanded then some { expr := expanded, proof? := none } else none
  | .const name us =>
    unless cfg.unfoldDefs.contains name do return none
    if let some eqns ← getEqnsFor? name then
      for eqn in eqns do
        if let some r ← tryRewriteWith (← mkConstWithFreshMVarLevels eqn) e then return some r
      if ← isRecursiveDefinition name then return none
    let info ← getConstInfo name
    unless info.hasValue && info.levelParams.length == us.length do return none
    let rhs := (← instantiateValueLevelParams info us).betaRev e.getAppRevArgs (useZeta := false)
    return some { expr := rhs, proof? := some (← mkExpectedTypeHint (← mkEqRefl e) (← mkEq e rhs)) }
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
  let isMem := projName == `Cslib.WordRAM.Data.mem
  let dataRule? : Option (Name × Array Expr) :=
    if !isData then none
    else if isMem && d.isAppOfArity `Cslib.WordRAM.Data.havoc 6 then
      let a := d.getAppArgs; some (`Cslib.WordRAM.Data.havoc_mem, #[a[2]!, a[3]!, a[4]!, a[5]!])
    else if d.isAppOfArity `Cslib.WordRAM.Data.write 4 then
      let a := d.getAppArgs
      some (if isMem then `Cslib.WordRAM.Data.write_mem else `Cslib.WordRAM.Data.write_regs,
        #[a[1]!, a[2]!, a[3]!])
    else if d.isAppOfArity `Cslib.WordRAM.Data.set 4 then
      let a := d.getAppArgs
      some (if isMem then `Cslib.WordRAM.Data.set_mem else `Cslib.WordRAM.Data.set_regs,
        #[a[1]!, a[2]!, a[3]!])
    else none
  if let some (thm, thmArgs) := dataRule? then
    if (← getEnv).contains thm then
      let pf ← mkAppM thm thmArgs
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
      return ← runSilentProbe? (α := Simp.Result × Bool) do
        let res ← mkAppOptM ``ite
          #[some cod, some it.p, some it.dec, some (mkApp projFn it.tBranch),
            some (mkApp projFn it.eBranch)]
        let pf ← withDefault do
          let p ← mkAppOptM ``apply_ite
            #[some dom, some cod, some projFn, some it.p, some it.dec,
              some it.tBranch, some it.eBranch]
          mkExpectedTypeHint p (← mkEq fn res)
        return some ({ expr := res, proof? := some pf }, isData)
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
      return ← runSilentProbe? (α := Simp.Result × Bool) do
        let nextFn := mkApp projFn rd.expr
        let pf? ← rd.proof?.mapM fun p => withDefault do
          mkExpectedTypeHint (← mkCongrArg projFn p) (← mkEq fn nextFn)
        return some ({ expr := nextFn, proof? := pf? }, false)
  return none

/-- Unfold one head step of `fn` if `fn` is a local `let`-bound `fvar`, a constant in
`cfg.unfoldDefs`, or matches `cfg.eqRewrites`. -/
private def unfoldHeadMap? (cfg : Config) (fn : Expr) : MetaM (Option Simp.Result) :=
  unwrapHead? cfg fn fun e => do
    if e.isAppOfArity ``Function.update 6 || e.isAppOfArity ``ite 5 || e.isLet || e.isLambda then
      return true
    if let .const n _ := e.getAppFn then if cfg.unfoldDefs.contains n then return true
    if ← isStructProjApp e then return true
    return (← rewriteExpr? cfg e).isSome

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
  if let some hnp ← proveProp? cfg (mkApp (mkConst ``Not) it.p) then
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
private def proveUnderHyp? (p : Expr) (build : MetaM (Option Expr)) : MetaM (Option Expr) :=
  withLocalDeclD `hp p fun hp => do
    (← build).mapM fun pf => mkLambdaFVars #[hp] pf

/-- Build `(Function.update f a v) k = v` from `heq : k = a` using core `Function.update_self`. -/
private def mkUpdateEqProof (fn : Expr) (u : UpdateApp) (k heq : Expr) : MetaM Expr := do
  let pSelf ← mkAppOptM ``Function.update_self
    #[some u.α, some u.motive, some u.inst, some u.a, some u.v, some u.f]
  if u.a == k then return pSelf
  mkEqTrans (← mkCongrArg fn heq) pSelf

/-- Peel under a `let`/`have` binder `let x := val; ...`, preserving sharing if `x` still occurs
in the simplified result and attaching a proof whose syntactic type matches `orig`. -/
private def peelUnderLet (orig : Expr) (n : Name) (ty val : Expr)
    (peelBody : Expr → MetaM (Option Simp.Result)) : MetaM (Option Simp.Result) :=
  withLetDecl n ty val (nondep := false) fun x => do
    let some r ← peelBody x | return none
    let e' := r.expr
    let finalE := if e'.containsFVar x.fvarId! then .letE n ty val (e'.abstract #[x]) false else e'
    let rawPf ← r.proof?.getDM (mkEqRefl e')
    let pf ← mkExpectedTypeHint (.letE n ty val (rawPf.abstract #[x]) false) (← mkEq orig finalE)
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
  let continuePeel (fn' : Expr) (step : Simp.Result) : MetaM (Option Simp.Result) := do
    match ← peelApplied cfg fn' k (fuel - 1) with
    | some r₂ => return some (← step.mkEqTrans r₂)
    | none => return some step
  -- 4. Direct `Function.update f a v k`.
  if let some u := matchNondepUpdate? fn then
    if u.a == k then
      let pf ← mkUpdateEqProof fn u k (← mkEqRefl k)
      return some { expr := u.v, proof? := some pf }
    if let some hne ← proveNe? cfg u.α k u.a then
      let pf ← mkAppOptM ``Function.update_of_ne
        #[some u.α, some u.motive, some u.inst, some k, some u.a, some hne, some u.v, some u.f]
      return ← continuePeel u.f { expr := mkApp u.f k, proof? := some pf }
    if let some heq ← proveEq? cfg u.α k u.a then
      let pf ← mkUpdateEqProof fn u k heq
      return some { expr := u.v, proof? := some pf }
    return none
  -- 5. Conditional `(if p then t else e) k`.
  if let some it := matchIte? fn then
    if let some r ← reduceIte? cfg it then
      return ← continuePeel r.expr (← r.addExtraArgs #[k])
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
    -- Collapse `Function.update` inside the `then` or `else` branch WITHOUT splitting on `it.p`.
    let tryBranchUpdate (inThen : Bool) : MetaM (Option Simp.Result) := do
      let (hyp, br, other) := if inThen then (it.p, it.tBranch, it.eBranch)
        else (mkApp (mkConst ``Not) it.p, it.eBranch, it.tBranch)
      let some u := matchNondepUpdate? br | return none
      let (t', e') := if inThen then (u.f, other) else (other, u.f)
      if let some hfun ← proveUnderHyp? hyp (proveNe? cfg u.α k u.a) then
        if u.f == other then
          let thm := if inThen then ``UpdateSimp.ite_update_of_ne
            else ``UpdateSimp.ite_update_else_same_of_ne
          let pf ← mkAppOptM thm #[some u.α, some u.β, some u.inst, some it.p, some it.dec,
            some u.f, some u.a, some u.v, some k, some hfun]
          return ← continuePeel u.f { expr := mkApp u.f k, proof? := some pf }
        let thm := if inThen then ``UpdateSimp.ite_update_then_of_ne
          else ``UpdateSimp.ite_update_else_of_ne
        let pf ← mkAppOptM thm #[some u.α, some u.β, some u.inst, some it.p, some it.dec,
          some t', some e', some u.a, some u.v, some k, some hfun]
        let fn' := mkApp5 fn.getAppFn it.γ it.p it.dec t' e'
        return ← continuePeel fn' { expr := mkApp fn' k, proof? := some pf }
      if let some hfun ← proveUnderHyp? hyp (proveEq? cfg u.α k u.a) then
        let thm := if inThen then ``UpdateSimp.ite_update_then_of_eq
          else ``UpdateSimp.ite_update_else_of_eq
        let pf ← mkAppOptM thm #[some u.α, some u.β, some u.inst, some it.p, some it.dec,
          some t', some e', some u.a, some u.v, some k, some hfun]
        let some (_, _, rhs) := (← inferType pf).eq? | return none
        return some { expr := rhs, proof? := some pf }
      return none
    if let some r ← tryBranchUpdate true then return some r
    if let some r ← tryBranchUpdate false then return some r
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
    if let some r ← peelApplied cfg fn k maxPeelSteps then return .visit r
    if let some (r, true) ← reduceProj? cfg e then return .visit r
    -- Lean's default congruence skips the index argument of `Function.update` because its
    -- declared codomain `(fun _ => β) a` has a unreduced beta-redex mentioning `a`. When `fn`
    -- has non-dependent codomain after `headBeta`, simplify `k` first and then peel `fn k'`.
    if k.isApp then
      if let .forallE _ α β _ ← whnfD (← inferType fn) then
        let β' := β.headBeta
        if !β'.hasLooseBVars then
          let kr ← Simp.simp k
          if kr.expr != k then
            let pf₁ ← mkAppOptM ``congrArg
              #[some α, some β', some k, some kr.expr, some fn, some (← kr.getProof)]
            let step₁ : Simp.Result := { expr := mkApp fn kr.expr, proof? := some pf₁ }
            match ← peelApplied cfg fn kr.expr maxPeelSteps with
            | some r₂ => return .visit (← step₁.mkEqTrans r₂)
            | none => return .visit step₁
  if cfg.reduceIteVals then
    if let some it := matchIte? e then
      if let some r ← reduceIte? cfg it then return .visit r
  return .continue

/-- Under non-contextual memoizing `simp`, clear binder-local hypotheses not referenced by `e`
so `Simp.State.cache` cannot capture an escaping `dite`/`∀` fvar (`+contextual` isolates cache). -/
private def withSimpSafeLCtx {α : Type} (e : Expr) (k : MetaM α) : SimpM α := do
  let ctx ← Simp.getContext
  if !ctx.config.memoize || ctx.config.contextual then return ← k
  let lctx ← getLCtx
  if lctx.numIndices ≤ ctx.lctxInitIndices then return ← k
  let mut toClear : Array FVarId := #[]
  for d in lctx do
    if d.index ≥ ctx.lctxInitIndices then toClear := toClear.push d.fvarId
  if toClear.isEmpty then return ← k
  let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq e e)
  (← m.mvarId!.tryClearMany toClear).withContext k

/-- Reduce a single `Function.update f a v k` expression as a `simp` procedure. -/
def reduceUpdateStep : Simp.Simproc := fun e => do
  let .app fn k := e | return .continue
  let some r ← withSimpSafeLCtx e (peelApplied { reduceIteVals := false } fn k maxPeelSteps)
    | return .continue
  return .visit r

/-- Run `update_simp` over a single proposition `e`, returning the `Simp.Result`. -/
private def simpProp (cfg : Config) (e : Expr) : MetaM Simp.Result := do
  let ctx ← Simp.mkContext
    (config := { zeta := false, beta := true, eta := false, decide := false })
  let methods : Simp.Methods := { pre := simpPreStep cfg, wellBehavedDischarge := false }
  return (← Simp.main e ctx (methods := methods)).1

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
        return ((← getLCtx).findFromUserName? stx.raw.getId).any (!·.isImplementationDetail)
      if !isLocal then
        let name? ← try some <$> realizeGlobalConstNoOverload stx catch _ => pure none
        if let some name := name? then
          if let some info := (← getEnv).find? name then
            if info.isDef then defs := defs.insert name; continue
            if ← isMapOrStructEqType info.type then eqRws := eqRws.push (.inr name); continue
    let (e, isEqRw) ← withMainContext do
      let e ← elabTerm stx none
      return (e, ← isMapOrStructEqType (← inferType e))
    if isEqRw then eqRws := eqRws.push (.inl e) else hints := hints.push e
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
        let ok ← if eTy' == target' then pure true
          else if (← hasHugePowOrShift cfg.unfoldDefs eTy') ||
              (← hasHugePowOrShift cfg.unfoldDefs target') then pure false
          else pure (← runSilentProbe? do
            if ← isDefEq eTy' target' then return some () else return none).isSome
        unless ok do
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
          let g' ← if r.expr != target then applySimpResultToTarget g target r else pure g
          let closed ← g'.withContext do
            let ty' ← instantiateMVars (← g'.getType)
            if let some (_, lhs, rhs) := ty'.eq? then
              if lhs == rhs then g'.assign (← mkEqRefl lhs); return true
            if ← hasHugePowOrShift cfg.unfoldDefs ty' then return false
            return (← runSilentProbe? (do g'.refl; return some ())).isSome
          if closed then replaceMainGoal []
          else if r.expr == target then throwError "update_simp: made no progress on target"
          else replaceMainGoal [g'])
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
