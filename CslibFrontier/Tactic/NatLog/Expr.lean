/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public meta import CslibFrontier.Tactic.NatLog.GroundSafety
public meta import Mathlib.Data.Nat.Log
public meta import Mathlib.Data.Nat.Size
public meta import Lean.Elab.Tactic.Omega

/-!
# `ℕ` expression builders, parsers, and arithmetic probes for `nat_log`

Canonical `Nat` expression constructors, inequality/operator parsers, exotic-instance filtering,
`Nat.log2` normalization, and bounded `omega` / `ac_rfl` / positivity probes backing
`CslibFrontier.Tactic.NatLog`.
-/

public meta section

namespace Cslib.Tactic.NatLog

open Lean Meta Elab Tactic

/-- Canonical `Nat` type expression. -/
private def natTy : Expr := mkConst ``Nat
private def stdAdd : Expr := mkApp2 (mkConst ``instHAdd [0]) natTy (mkConst ``instAddNat)
private def stdMul : Expr := mkApp2 (mkConst ``instHMul [0]) natTy (mkConst ``instMulNat)
private def stdSub : Expr := mkApp2 (mkConst ``instHSub [0]) natTy (mkConst ``instSubNat)
private def stdDiv : Expr := mkApp2 (mkConst ``instHDiv [0]) natTy (mkConst ``Nat.instDiv)
private def stdMod : Expr := mkApp2 (mkConst ``instHMod [0]) natTy (mkConst ``Nat.instMod)
private def stdPow : Expr :=
  mkApp3 (mkConst ``instHPow [0, 0]) natTy natTy
    (mkApp2 (mkConst ``instPowNat [0]) natTy (mkConst ``instNatPowNat))
private def stdShl : Expr :=
  mkApp2 (mkConst ``instHShiftLeftOfShiftLeft [0]) natTy (mkConst ``Nat.instShiftLeft)
private def stdShr : Expr :=
  mkApp2 (mkConst ``instHShiftRightOfShiftRight [0]) natTy (mkConst ``Nat.instShiftRight)
private def stdLe : Expr := mkConst ``instLENat
private def stdLt : Expr := mkConst ``instLTNat
private def stdMax : Expr := mkConst ``Nat.instMax
private def stdMin : Expr := mkConst ``instMinNat

/-- Apply constant `c` to two explicit arguments via `mkAppM`. -/
def app2 (c : Name) (a b : Expr) : MetaM Expr := mkAppM c #[a, b]
/-- Allocate a fresh synthetic opaque metavariable of type `ty`. -/
def mkMVar (ty : Expr) : MetaM Expr := mkFreshExprSyntheticOpaqueMVar ty
private def mkBinOp (c inst a b : Expr) : Expr := mkApp6 c natTy natTy natTy inst a b
/-- Build canonical `a + b : ℕ`. -/
def mkAdd (a b : Expr) : Expr := mkBinOp (mkConst ``HAdd.hAdd [0, 0, 0]) stdAdd a b
/-- Build canonical `a * b : ℕ`. -/
def mkMul (a b : Expr) : Expr := mkBinOp (mkConst ``HMul.hMul [0, 0, 0]) stdMul a b
/-- Build canonical `a - b : ℕ`. -/
def mkSub (a b : Expr) : Expr := mkBinOp (mkConst ``HSub.hSub [0, 0, 0]) stdSub a b
/-- Build canonical `b ^ e : ℕ`. -/
def mkPow (b e : Expr) : Expr := mkBinOp (mkConst ``HPow.hPow [0, 0, 0]) stdPow b e
/-- Build canonical `a ≤ b` on `ℕ`. -/
def mkLe (a b : Expr) : Expr := mkApp4 (mkConst ``LE.le [0]) natTy stdLe a b
/-- Build canonical `a < b` on `ℕ`. -/
def mkLt (a b : Expr) : Expr := mkApp4 (mkConst ``LT.lt [0]) natTy stdLt a b
/-- Build canonical `max a b : ℕ`. -/
def mkMax (a b : Expr) : Expr := mkApp4 (mkConst ``Max.max [0]) natTy stdMax a b
/-- Build `Nat.log b x`. -/
def mkLog (b x : Expr) : Expr := mkApp2 (mkConst ``Nat.log) b x
/-- Build `Nat.clog b x`. -/
def mkClog (b x : Expr) : Expr := mkApp2 (mkConst ``Nat.clog) b x
/-- Combine `heq : a = b` and `hle : b ≤ c` into `a ≤ c`. -/
def mkLeOfEqLe (heq hle : Expr) : MetaM Expr := do
  app2 ``Nat.le_trans (← mkAppM ``Nat.le_of_eq #[heq]) hle
/-- Combine `hle : a ≤ b` and `heq : b = c` into `a ≤ c`. -/
def mkLeOfLeEq (hle heq : Expr) : MetaM Expr := do
  app2 ``Nat.le_trans hle (← mkAppM ``Nat.le_of_eq #[heq])
/-- Combine `hlt : a < b` and `heq : b = c` into `a < c`. -/
def mkLtOfLtEq (hlt heq : Expr) : MetaM Expr := do
  app2 ``Nat.lt_of_lt_of_le hlt (← mkAppM ``Nat.le_of_eq #[heq])

/-- Unfold a local `let` free variable one step if `e` is one. -/
def expandLet? (e : Expr) : MetaM (Option Expr) := do
  if let .fvar id := e.consumeMData then return (← id.getDecl).value?.map Expr.consumeMData
  return none

/-- Check whether `ty` is definitionally `Nat` at reducible transparency without unfolding opaque
definitions. -/
def isNatTy (ty : Expr) : MetaM Bool := do
  let ty := ty.consumeMData
  if ty.isConstOf ``Nat then return true
  if ty.isSort || ty.isForall then return false
  if let .const nm _ := ty.getAppFn then
    let env ← getEnv
    match env.find? nm with
    | some (.recInfo _) | some (.quotInfo _) | none => pure ()
    | some (.defnInfo _) =>
      if ← condM (!isAuxRecursor env nm && !isMatcherCore env nm && !env.isProjectionFn nm)
          (not <$> isReducible nm) then return false
    | _ => return false
  defEq ty natTy

/-- Extract the concrete `ℕ` value of a canonical `Nat` literal expression. -/
def natVal? (e : Expr) : MetaM (Option ℕ) := do
  let e := e.consumeMData
  match e with
  | .lit (.natVal n) => return some n
  | _ => match_expr e with
    | Zero.zero ty _ => return if ← andM (isNatTy ty) (instEq e (mkNatLit 0)) then some 0 else none
    | One.one ty _ => return if ← andM (isNatTy ty) (instEq e (mkNatLit 1)) then some 1 else none
    | OfNat.ofNat ty n inst =>
      if let some nv := n.rawNatLit? then
        if ← andM (isNatTy ty) (instEq inst (mkApp (mkConst ``instOfNatNat) n)) then
          return some nv
      return none
    | _ => return none

/-- Parse a canonical `ℕ` inequality into `(isStrict, lhs, rhs)`. -/
def parseNatIneq? (e : Expr) : MetaM (Option (Bool × Expr × Expr)) := do
  match_expr (← instantiateMVars e).consumeMData with
  | LE.le ty inst a b => if ← andM (isNatTy ty) (instEq inst stdLe) then
      return some (false, a.consumeMData, b.consumeMData) else return none
  | LT.lt ty inst a b => if ← andM (isNatTy ty) (instEq inst stdLt) then
      return some (true, a.consumeMData, b.consumeMData) else return none
  | _ => return none

private def matchNatBinOp? (op : Name) (stdInst e : Expr) : MetaM (Option (Expr × Expr)) := do
  let e := e.consumeMData
  if !e.isAppOfArity op 6 then return none
  let args := e.getAppArgs
  if ← andM (isNatTy args[0]!) (andM (isNatTy args[1]!)
      (andM (isNatTy args[2]!) (instEq args[3]! stdInst))) then
    return some (args[4]!.consumeMData, args[5]!.consumeMData)
  return none

/-- Parse canonical `a ^ b : ℕ`. -/
def parseNatPow? (e : Expr) := matchNatBinOp? ``HPow.hPow stdPow e
/-- Parse canonical `a * b : ℕ`. -/
def parseNatMul? (e : Expr) := matchNatBinOp? ``HMul.hMul stdMul e
/-- Parse canonical `a + b : ℕ`. -/
def parseNatAdd? (e : Expr) := matchNatBinOp? ``HAdd.hAdd stdAdd e
/-- Parse canonical `a / b : ℕ`. -/
def parseNatDiv? (e : Expr) := matchNatBinOp? ``HDiv.hDiv stdDiv e

/-- Return `true` when `e` is safe to place in the exponent of `b ^ e`. -/
def isSafePowExp (e : Expr) : MetaM Bool := do
  if ← hasUnsafeGroundNat e then return false
  if let some n := natLitRaw? e then return n ≤ groundCap
  match ← groundStat? e with
  | .nonGround _ => return true
  | .bounded (some v) _ _ => return v ≤ 1024
  | _ => return false

/-- Return `true` if `e` contains non-standard `Nat` instances or unsafe ground arithmetic. -/
def hasExoticNatOp (e : Expr) (okInst : IO.Ref (Array Expr))
    (safe : FVarIdSet := {}) (memo? : Option (IO.Ref GroundMemo) := none) : MetaM Bool := do
  if ← hasUnsafeGroundNat e safe memo? then return true
  let bad ← IO.mkRef false; let seen ← IO.mkRef safe
  let checkInst (inst std : Expr) : MetaM Bool := do
    if ← orM (pure (inst == std)) ((·.contains inst) <$> okInst.get) then return true
    if ← instEq inst std then okInst.modify (·.push inst); return true
    return false
  let binOps := #[(``HAdd.hAdd, stdAdd), (``HMul.hMul, stdMul), (``HSub.hSub, stdSub),
    (``HDiv.hDiv, stdDiv), (``HMod.hMod, stdMod), (``HPow.hPow, stdPow),
    (``HShiftLeft.hShiftLeft, stdShl), (``HShiftRight.hShiftRight, stdShr)]
  let relOps := #[(``LE.le, stdLe), (``LT.lt, stdLt), (``Max.max, stdMax), (``Min.min, stdMin),
    (``ShiftLeft.shiftLeft, mkConst ``Nat.instShiftLeft),
    (``ShiftRight.shiftRight, mkConst ``Nat.instShiftRight)]
  let rec visit (fuel : ℕ) (e : Expr) : MetaM Unit := do
    match fuel with
    | 0 => bad.set true
    | f + 1 =>
      (← instantiateMVars e).forEach' fun sub => do
        if ← bad.get then return false
        if sub.hasLooseBVars then return true
        let sub := sub.consumeMData
        if let .fvar id := sub then
          if !(← seen.get).contains id then
            seen.modify (·.insert id)
            if let some v := (← id.getDecl).value? then visit f v
          return false
        if let .letE _ _ v b _ := sub then visit f (b.instantiate1 v); return false
        if let .const name _ := sub.getAppFn then
          let args := sub.getAppArgs
          if args.size == 6 then
            if let some (_, std) := binOps.find? (·.1 == name) then
              if ← andM (isNatTy args[0]!) (andM (isNatTy args[1]!) (andM (isNatTy args[2]!)
                  (not <$> checkInst args[3]! std))) then bad.set true
          else if args.size == 4 then
            if let some (_, std) := relOps.find? (·.1 == name) then
              if ← andM (isNatTy args[0]!) (not <$> checkInst args[1]! std) then bad.set true
          else if name == ``OfNat.ofNat && args.size == 3 then
            let stdOfNat := mkApp (mkConst ``instOfNatNat) args[1]!
            if ← andM (isNatTy args[0]!) (not <$> checkInst args[2]! stdOfNat) then bad.set true
          else if (name == ``Zero.zero || name == ``One.one) && args.size == 2 then
            let lit := mkNatLit (if name == ``Zero.zero then 0 else 1)
            if ← andM (isNatTy args[0]!) (not <$> instEq sub lit) then bad.set true
        return !(← bad.get)
  visit 32 e
  bad.get

/-- Structural congruence followed by guarded reducible `isDefEq` for `Nat` expressions. -/
private partial def exprEq (a b : Expr) : MetaM Bool := do
  let a := a.consumeMData; let b := b.consumeMData
  if a == b then return true
  if let (some (a1, a2), some (b1, b2)) := (← parseNatPow? a, ← parseNatPow? b) then
    if ← andM (exprEq a1 b1) (exprEq a2 b2) then return true
  if let (some (a1, a2), some (b1, b2)) := (← parseNatMul? a, ← parseNatMul? b) then
    if ← andM (exprEq a1 b1) (exprEq a2 b2) then return true
  if let (some (a1, a2), some (b1, b2)) := (← parseNatAdd? a, ← parseNatAdd? b) then
    if ← andM (exprEq a1 b1) (exprEq a2 b2) then return true
  defEq a b

/-- Assign `pf` to `g` after checking that `pf` is closed and matches `g`'s type. -/
def assignChecked (g : MVarId) (pf : Expr) : MetaM Bool := g.withContext do
  let pf ← instantiateMVars pf
  if pf.hasMVar || pf.hasLevelMVar then return false
  let ty ← instantiateMVars (← g.getType)
  let pfTy ← try instantiateMVars (← inferType pf) catch _ => return false
  let ok ←
    if let (some (s1, a1, b1), some (s2, a2, b2)) :=
        (← parseNatIneq? pfTy, ← parseNatIneq? ty) then
      if s1 == s2 then andM (exprEq a1 a2) (exprEq b1 b2) else pure false
    else defEq pfTy ty
  if !ok then return false
  g.assign pf
  return true

/-- Parse `Nat.log b x` (`false`) or `Nat.clog b x` (`true`). -/
def parseLog? (e : Expr) : Option (Bool × Expr × Expr) :=
  match_expr e.consumeMData with
  | Nat.log b x => some (false, b.consumeMData, x.consumeMData)
  | Nat.clog b x => some (true, b.consumeMData, x.consumeMData)
  | _ => none

/-- Parse `Nat.size x`. -/
def parseSize? (e : Expr) : Option Expr :=
  match_expr e.consumeMData with | Nat.size x => some x.consumeMData | _ => none

/-- Collect safe `ℕ` inequality hypotheses `(isStrict, lhs, rhs, proof)` from the local context. -/
def natIneqHyps : MetaM (Array (Bool × Expr × Expr × Expr)) := do
  let mut out := #[]
  for ldecl in (← getLCtx).decls.toArray.reverse do
    let some d := ldecl | continue
    if d.isImplementationDetail || d.isAuxDecl then continue
    let ty ← instantiateMVars d.type
    if !ty.hasMVar then
      if let some (isSt, l, r) ← parseNatIneq? ty then
        if !(← hasUnsafeGroundNat ty) then out := out.push (isSt, l, r, d.toExpr)
  return out

private def hasLog2Const (e : Expr) : Bool := (e.find? (·.isConstOf ``Nat.log2)).isSome

/-- Rewrite `Nat.log2` occurrences in the goal and local inequality hypotheses to `Nat.log 2`. -/
def normalizeLog2 (g : MVarId) : TacticM MVarId := g.withContext do
  let target ← instantiateMVars (← g.getType)
  let mut hasAny := !target.hasMVar && hasLog2Const target
  if !hasAny then
    for ldecl in ← getLCtx do
      if !ldecl.isImplementationDetail && !ldecl.isAuxDecl && hasLog2Const ldecl.type then
        hasAny := true; break
  if !hasAny then return g
  let hyps ← natIneqHyps
  let cfg : Simp.Config := {
    zeta := false, zetaDelta := false, beta := false, eta := false, etaStruct := .none,
    iota := false, proj := false, arith := false, decide := false, ground := false,
    failIfUnchanged := false }
  let thms ← ({} : SimpTheorems).addConst ``Nat.log2_eq_log_two
  let ctx ← Simp.mkContext cfg (simpTheorems := #[thms])
  let okInst ← IO.mkRef (#[] : Array Expr)
  let mut cur := g
  if ← condM (!target.hasMVar && hasLog2Const target) (not <$> hasExoticNatOp target okInst) then
    let (res, _) ← simp target ctx
    if res.expr != target then
      if let some pf := res.proof? then cur ← cur.replaceTargetEq res.expr pf
  for (_, _, _, pf) in hyps do
    cur ← cur.withContext do
      let hty ← instantiateMVars (← inferType pf)
      if ← orM (pure (hty.hasMVar || !hasLog2Const hty)) (hasExoticNatOp hty okInst) then return cur
      let (res, _) ← simp hty ctx
      if res.expr == hty then return cur
      let some heq := res.proof? | return cur
      return (← cur.note (← mkFreshUserName `_natLogSafe) (← mkEqMP heq pf)).2
  return cur

/-- Run tactic `stx` silently on `g` after clearing exotic/unsafe local hypotheses, rolling back
state and messages on failure. -/
private def tryTacticSilent (g : MVarId) (stx : TSyntax `tactic) : TacticM Bool := do
  let saved ← getGoals
  let s ← saveState
  let savedMsgs := (← getThe Core.State).messages
  let pf? ← g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let okInst ← IO.mkRef (#[] : Array Expr)
    let fvarMemo ← IO.mkRef ({} : GroundMemo)
    if ← hasExoticNatOp ty okInst {} (some fvarMemo) then return none
    withNewMCtxDepth do
      try
        let mv ← mkMVar ty
        let mut badHyps : Array FVarId := #[]; let mut badSet : FVarIdSet := {}
        let mut safe : FVarIdSet := {}
        for ldecl in (← getLCtx).decls do
          let some d := ldecl | continue
          if d.isImplementationDetail || d.isAuxDecl ||
              (d.userName.hasMacroScopes && d.userName.getRoot == `_natLogSafe) then continue
          let hty ← instantiateMVars d.type
          let val? ← d.value?.mapM instantiateMVars
          let dep := !badSet.isEmpty && (hty.hasAnyFVar badSet.contains ||
            (val?.any fun v => v.hasAnyFVar badSet.contains))
          let chk e := orM (pure e.hasMVar) (hasExoticNatOp e okInst safe (some fvarMemo))
          let chkVal : MetaM Bool := match val? with | some v => chk v | none => pure false
          let bad ← if dep then pure true
            else if hty.isSort || hty.isConstOf ``Nat then chkVal
            else orM (chk hty) chkVal
          if bad then badHyps := badHyps.push d.fvarId; badSet := badSet.insert d.fvarId
          else safe := safe.insert d.fvarId
        let m0 ← badHyps.foldrM (init := mv.mvarId!) fun id cur => cur.tryClear id
        let lctx0 ← m0.withContext getLCtx
        if badHyps.any lctx0.contains then return none
        setGoals [m0]
        withoutRecover (evalTactic stx)
        if (← getUnsolvedGoals).isEmpty then
          let pf ← instantiateMVars mv
          if !pf.hasMVar && !pf.hasLevelMVar then return some pf
      catch _ => pure ()
      return none
  modifyThe Core.State fun st => { st with messages := savedMsgs }
  setGoals saved
  if let some pf := pf? then
    if ← assignChecked g pf then return true
  restoreState s
  return false

/-- Prove concrete `a ≤ b` by `Nat.le_of_ble_eq_true`. -/
def mkLitLe (a b : Expr) : MetaM Expr := do
  mkAppOptM ``Nat.le_of_ble_eq_true #[some a, some b, some (← mkEqRefl (mkConst ``Bool.true))]

/-- Prove concrete `a < b` by `mkLitLe (a + 1) b`. -/
private def mkLitLt (a b : Expr) : MetaM Expr := mkLitLe (mkAdd a (mkNatLit 1)) b

/-- Close a `ℕ` inequality goal quickly via literals, reflexivity, zero-lower-bound, or `omega`. -/
def tryOmega (g : MVarId) : TacticM Bool := do
  let ty ← g.withContext do instantiateMVars (← g.getType)
  let some (isSt, a, b) ← g.withContext (parseNatIneq? ty) | return false
  if !isSt then
    if let (some av, some bv) := (← g.withContext (natVal? a), ← g.withContext (natVal? b)) then
      if av ≤ bv then return ← assignChecked g (← g.withContext (mkLitLe a b))
      return false
    if ← g.withContext (defEq a b) then
      return ← assignChecked g (← g.withContext (mkAppM ``Nat.le_refl #[a]))
    if (← g.withContext (natVal? a)) == some 0 then
      return ← assignChecked g (← g.withContext (mkAppM ``Nat.zero_le #[b]))
  tryTacticSilent g (← `(tactic| omega))

/-- Close `a ≤ b` by `Nat.le_of_eq (by ac_rfl)` when both sides are `+` or `*`. -/
def tryAcLe (g : MVarId) : TacticM Bool := do
  let ty ← g.withContext do instantiateMVars (← g.getType)
  let some (false, a, b) ← g.withContext (parseNatIneq? ty) | return false
  let isAC (e : Expr) : MetaM Bool :=
    orM (Option.isSome <$> parseNatAdd? e) (Option.isSome <$> parseNatMul? e)
  if !(← g.withContext (andM (isAC a) (isAC b))) then return false
  withTransparency .reducible <| tryTacticSilent g (← `(tactic| exact Nat.le_of_eq (by ac_rfl)))

/-- Attempt to prove `ty` by running `tac` on a fresh metavariable, restoring state on failure. -/
def proveBy? (tac : MVarId → TacticM Bool) (ty : Expr) : TacticM (Option Expr) := do
  let s ← saveState
  let mv ← mkMVar ty
  if ← tac mv.mvarId! then return some (← instantiateMVars mv)
  restoreState s
  return none

/-- Attempt to prove a `ℕ` inequality `ty` via `tryOmega`. -/
def proveNat? (ty : Expr) : TacticM (Option Expr) := proveBy? tryOmega ty

/-- Attempt to prove `lo < b` for a candidate log/power base `b`. -/
def proveBaseLt? (lo : ℕ) (b : Expr) : TacticM (Option Expr) := do
  if let some n ← natVal? b then
    if n > lo then return some (← mkLitLt (mkNatLit lo) b) else return none
  proveNat? (mkLt (mkNatLit lo) b)

/-- Attempt to prove `0 < e` quickly via literals, multiplication positivity, or `omega`. -/
partial def provePosFast? (e : Expr) : TacticM (Option Expr) := do
  if let some n ← natVal? e then
    if n > 0 then return some (← mkLitLt (mkNatLit 0) e) else return none
  if let some (x, y) ← parseNatMul? e then
    if let (some hx, some hy) := (← provePosFast? x, ← provePosFast? y) then
      return some (← mkAppM ``Nat.mul_pos #[hx, hy])
  proveNat? (mkLt (mkNatLit 0) e)

/-- Attempt to prove `x ≠ 0`. -/
def proveNeZero? (x : Expr) : TacticM (Option Expr) := do
  if let some n ← natVal? x then
    if n > 0 then return some (← mkAppM ``Nat.succ_ne_zero #[mkNatLit (n - 1)])
  (← provePosFast? x).mapM fun hpos => mkAppM ``Nat.ne_of_gt #[hpos]

/-- Compute `Nat.log b n` in meta code (up to exponent 64). -/
def natLogVal (b n : ℕ) : ℕ :=
  let rec go (fuel acc : ℕ) : ℕ :=
    match fuel with | 0 => acc | f + 1 => if n < b ^ (acc + 1) then acc else go f (acc + 1)
  if b ≤ 1 || n == 0 then 0 else go 64 0

/-- Compute `Nat.clog b n` in meta code (up to exponent 64). -/
def natClogVal (b n : ℕ) : ℕ :=
  let rec go (fuel acc : ℕ) : ℕ :=
    match fuel with | 0 => acc | f + 1 => if n ≤ b ^ acc then acc else go f (acc + 1)
  if b ≤ 1 || n ≤ 1 then 0 else go 64 0

/-- Push `x` onto `arr` if below `cap` and not already equivalent to an existing element. -/
def pushUniqBy {α : Type} (eq : α → α → MetaM Bool) (arr : Array α) (x : α)
    (cap : ℕ := 12) : MetaM (Array α) := do
  if arr.size ≥ cap then return arr
  for y in arr do if ← eq y x then return arr
  return arr.push x

/-- Componentwise `defEq` on expression pairs. -/
def pairEq (p q : Expr × Expr) : MetaM Bool := andM (defEq p.1 q.1) (defEq p.2 q.2)

/-- Pairwise `defEq` on the first two components of `(base, arg, atom)` triples. -/
def tripleEq : Expr × Expr × Expr → Expr × Expr × Expr → MetaM Bool
  | (b₁, x₁, _), (b₂, x₂, _) => andM (defEq b₁ b₂) (defEq x₁ x₂)

end Cslib.Tactic.NatLog

end
