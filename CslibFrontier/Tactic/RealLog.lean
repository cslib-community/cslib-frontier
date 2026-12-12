/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Positivity
public meta import Lean.Elab.Tactic

/-!
# Log-space solver for positive real multiplicative, power, exponential, and logarithmic relations

On `(0, ∞)`, `Real.log` is a strict order-preserving group isomorphism carrying multiplication,
division, inversion, natural/integer/real powers, square roots, and exponentials to linear
combinations of logarithms. `real_log` automates this reduction for `=`, `≤`, and `<` goals on `ℝ`:

* `real_log` / `real_log [h₁, ...]`: lifts positive `=`, `≤`, or `<` goals on `ℝ` (and any supplied
  multiplicative hypotheses `hᵢ`) into log-space via `Real.log_injOn_pos`, `Real.log_le_log_iff`,
  and `Real.log_lt_log_iff`, expands `Real.log` across `*`, `/`, `⁻¹`, `^`, `Real.rpow`,
  `Real.sqrt`, `Real.exp`, and `1` while auto-discharging positivity/nonzero side conditions,
  supplies `0 < Real.log b` / `0 ≤ Real.log b` sign facts for log bases `b > 1` or `b ≥ 1`,
  optionally factors composite positive integer literals inside `Real.log` into prime powers, and
  closes the resulting real linear/polynomial goal via `ring`, `linarith`, `nlinarith`, and
  `field_simp`.

## Main definitions

* `real_log`: close `=`, `≤`, or `<` goals on `ℝ` involving `Real.log`, `Real.exp`, `Real.rpow`,
  `Real.sqrt`, powers, products, and quotients.
-/

public section

namespace Cslib.Tactic.RealLog

meta section

open Lean Meta Elab Tactic

private inductive RelKind where | eq | le | lt

private def RelKind.beq : RelKind → RelKind → Bool
  | .eq, .eq | .le, .le | .lt, .lt => true
  | _, _ => false

private instance : BEq RelKind := ⟨RelKind.beq⟩

private def realExpr : Expr := mkConst ``Real
private def natExpr : Expr := mkConst ``Nat
private def intExpr : Expr := mkConst ``Int
private def ratExpr : Expr := mkConst ``Rat
private def zeroLs : List Level := [Level.zero]
private def zeroLs3 : List Level := [Level.zero, Level.zero, Level.zero]
private def natLTInst : Expr := mkConst ``instLTNat
private def natLEInst : Expr := mkConst ``instLENat
private def natHAddInst : Expr :=
  mkApp2 (mkConst ``instHAdd zeroLs) natExpr (mkConst ``instAddNat)

/-- Per-invocation cache of canonical `ℝ` typeclass instances and common literals. -/
private structure RealCacheData where
  instMap : Std.HashMap Expr Expr := {}
  instByName : Std.HashMap Name Expr := {}
  zeroExpr? : Option Expr := none
  oneExpr? : Option Expr := none

private abbrev RealCache := IO.Ref RealCacheData

private def getCanonInst (rc : RealCache) (cls : Expr) : MetaM Expr := do
  if let some inst := (← rc.get).instMap.get? cls then return inst
  let inst ← withLCtx {} {} (synthInstance cls)
  rc.modify fun s => { s with instMap := s.instMap.insert cls inst }
  return inst

private def canonRealClass (rc : RealCache) (nm : Name) : MetaM Expr := do
  if let some inst := (← rc.get).instByName.get? nm then return inst
  let inst ← withLCtx {} {} <| withNewMCtxDepth do
    let c ← mkConstWithFreshMVarLevels nm
    let (mvars, bis, _) ← forallMetaTelescope (← inferType c)
    if _ : 0 < mvars.size then
      discard <| isDefEq mvars[0]! realExpr
    for i in [1:mvars.size] do
      if bis[i]!.isInstImplicit then
        let ty ← instantiateMVars (← inferType mvars[i]!)
        mvars[i]!.mvarId!.assign (← synthInstance ty)
    let cls ← instantiateMVars (mkAppN c mvars)
    instantiateMVars (← synthInstance cls)
  rc.modify fun s => { s with instByName := s.instByName.insert nm inst }
  return inst

private def canonRealBinClass (rc : RealCache) (nm : Name) (rhs : Expr := realExpr) :
    MetaM Expr :=
  getCanonInst rc (mkApp3 (mkConst nm zeroLs3) realExpr rhs realExpr)

private def canonLE (rc : RealCache) : MetaM Expr := canonRealClass rc ``LE
private def canonLT (rc : RealCache) : MetaM Expr := canonRealClass rc ``LT
private def canonPreorder (rc : RealCache) : MetaM Expr := canonRealClass rc ``Preorder
private def canonPartialOrder (rc : RealCache) : MetaM Expr := canonRealClass rc ``PartialOrder
private def canonNatCast (rc : RealCache) : MetaM Expr := canonRealClass rc ``NatCast

private def mkNatLeLitPf (a b : Nat) : Expr :=
  mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkRawNatLit a) (mkRawNatLit b)
    (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))

private def mkAtLeastTwoPf (n : Nat) : Expr :=
  mkApp2 (mkConst ``Nat.AtLeastTwo.mk) (mkRawNatLit n) (mkNatLeLitPf 2 n)

private def mkRealZero (rc : RealCache) : MetaM Expr := do
  if let some e := (← rc.get).zeroExpr? then return e
  let e ← withLCtx {} {} (mkNumeral realExpr 0)
  rc.modify fun s => { s with zeroExpr? := some e }
  return e

private def mkRealOne (rc : RealCache) : MetaM Expr := do
  if let some e := (← rc.get).oneExpr? then return e
  let e ← withLCtx {} {} (mkNumeral realExpr 1)
  rc.modify fun s => { s with oneExpr? := some e }
  return e

private def mkRealLit (rc : RealCache) (n : Nat) : MetaM Expr := do
  if n == 0 then return ← mkRealZero rc
  if n == 1 then return ← mkRealOne rc
  let inst := mkApp4 (mkConst ``instOfNatAtLeastTwo zeroLs) realExpr (mkRawNatLit n)
    (← canonNatCast rc) (mkAtLeastTwoPf n)
  return mkApp3 (mkConst ``OfNat.ofNat zeroLs) realExpr (mkRawNatLit n) inst

private def mkRealLE (rc : RealCache) (a b : Expr) : MetaM Expr :=
  return mkApp4 (mkConst ``LE.le zeroLs) realExpr (← canonLE rc) a b

private def mkRealLT (rc : RealCache) (a b : Expr) : MetaM Expr :=
  return mkApp4 (mkConst ``LT.lt zeroLs) realExpr (← canonLT rc) a b

private def mkRealBinOp (rc : RealCache) (op cls : Name) (a b : Expr) : MetaM Expr :=
  return mkApp6 (mkConst op zeroLs3) realExpr realExpr realExpr (← canonRealBinClass rc cls) a b

private def mkRealHMul (rc : RealCache) (a b : Expr) : MetaM Expr :=
  mkRealBinOp rc ``HMul.hMul ``HMul a b

private def mkRealHAdd (rc : RealCache) (a b : Expr) : MetaM Expr :=
  mkRealBinOp rc ``HAdd.hAdd ``HAdd a b

private def mkRealHSub (rc : RealCache) (a b : Expr) : MetaM Expr :=
  mkRealBinOp rc ``HSub.hSub ``HSub a b

private def mkRealHDiv (rc : RealCache) (a b : Expr) : MetaM Expr :=
  mkRealBinOp rc ``HDiv.hDiv ``HDiv a b

private def mkRealNeg (rc : RealCache) (a : Expr) : MetaM Expr :=
  return mkApp3 (mkConst ``Neg.neg zeroLs) realExpr (← canonRealClass rc ``Neg) a

private def mkRealHPowNat (rc : RealCache) (a n : Expr) : MetaM Expr :=
  return mkApp6 (mkConst ``HPow.hPow zeroLs3) realExpr natExpr realExpr
    (← canonRealBinClass rc ``HPow natExpr) a n

private def isRealExpr (e : Expr) : MetaM Bool := do
  if e == realExpr then return true
  withNewMCtxDepth (isDefEq e realExpr)

private def isSameInst (a b : Expr) : MetaM Bool := do
  if a == b then return true
  withNewMCtxDepth (isDefEq a b)

private def isCanonRealUnary (rc : RealCache) (t : Expr) (cls : Name) : MetaM Bool := do
  if !(← isRealExpr (t.getArg! 0)) then return false
  isSameInst (t.getArg! 1) (← canonRealClass rc cls)

private def isCanonRealBin (rc : RealCache) (t : Expr) (cls : Name) (rhs : Expr := realExpr) :
    MetaM Bool := do
  if !(← isRealExpr (t.getArg! 0)) then return false
  let okRhs ← if rhs == realExpr then isRealExpr (t.getArg! 1) else pure (t.getArg! 1 == rhs)
  if !okRhs then return false
  if !(← isRealExpr (t.getArg! 2)) then return false
  isSameInst (t.getArg! 3) (← canonRealBinClass rc cls rhs)

/-- Extract a natural numeral from `OfNat.ofNat ℝ n inst` with canonical `ℝ` instance. -/
private def canonRealNatLit? (rc : RealCache) (e : Expr) : MetaM (Option Nat) := do
  let t := e.cleanupAnnotations
  if !t.isAppOfArity ``OfNat.ofNat 3 then return none
  if !(← isRealExpr (t.getArg! 0)) then return none
  let some n := (t.getArg! 1).rawNatLit? | return none
  if n == 0 then
    return if ← isSameInst t (← mkRealZero rc) then some 0 else none
  if n == 1 then
    return if ← isSameInst t (← mkRealOne rc) then some 1 else none
  let inst := (t.getArg! 2).cleanupAnnotations
  if inst.isAppOfArity ``instOfNatAtLeastTwo 4 && inst.getArg! 0 == realExpr then
    if inst.getArg! 2 == (← canonNatCast rc) then return some n
  if ← isSameInst t (← mkRealLit rc n) then return some n
  return none

/-- Extract a natural numeral from a canonical `ℕ` literal expression. -/
private def canonNatVal? (e : Expr) : MetaM (Option Nat) := do
  let t := e.cleanupAnnotations
  if let some n := t.rawNatLit? then return some n
  if t.isAppOfArity ``OfNat.ofNat 3 && t.getArg! 0 == natExpr then
    if let some n := (t.getArg! 1).rawNatLit? then
      let inst := (t.getArg! 2).cleanupAnnotations
      if inst.isAppOfArity ``instOfNatNat 1 then return some n
      if ← isSameInst t (mkNatLit n) then return some n
  return none

private def runMetaTactic (g : MVarId) (stx : TSyntax `tactic) : MetaM (Option (List MVarId)) := do
  let s ← saveState
  let msgs ← Core.getMessageLog
  Core.setMessageLog {}
  try
    let (rem, _) ← runTactic g stx
    let hasErr := (← Core.getMessageLog).hasErrors
    Core.setMessageLog msgs
    if !hasErr then return some rem
    s.restore; return none
  catch _ => s.restore; Core.setMessageLog msgs; return none

private def closesMeta (g : MVarId) (stx : TSyntax `tactic) : MetaM Bool := do
  let s ← saveState
  match ← runMetaTactic g stx with
  | some [] => return true
  | _ => s.restore; return false

private def runSingleMeta (g : MVarId) (stx : TSyntax `tactic) : MetaM (Option MVarId) := do
  let s ← saveState
  match ← runMetaTactic g stx with
  | some [g'] => return some g'
  | _ => s.restore; return none

private def tryMeta (k : MetaM Bool) : MetaM Bool := do
  let s ← saveState
  try if ← k then return true else s.restore; return false
  catch _ => s.restore; return false

private def hasDivInv (e : Expr) : Bool :=
  (e.find? fun t => t.isConstOf ``HDiv.hDiv || t.isConstOf ``Inv.inv).isSome

private def isNumericLitExpr (e : Expr) : Bool :=
  let t := e.cleanupAnnotations
  t.isAppOfArity ``OfNat.ofNat 3 ||
    (t.isAppOfArity ``Neg.neg 3 && (t.getArg! 2).cleanupAnnotations.isAppOfArity ``OfNat.ofNat 3)

private def hasSymbolicDivInv (e : Expr) : Bool :=
  (e.find? fun t =>
    let t := t.cleanupAnnotations
    (t.isAppOfArity ``HDiv.hDiv 6 && !isNumericLitExpr (t.getArg! 5)) ||
      (t.isAppOfArity ``Inv.inv 3 && !isNumericLitExpr (t.getArg! 2))).isSome

private partial def hasNonCanonDivInv (rc : RealCache) (e : Expr) : MetaM Bool :=
  (go e).run' {}
where
  go (e : Expr) : StateRefT (Std.HashSet Expr) MetaM Bool := do
    let t := e.cleanupAnnotations
    if (← get).contains t then return false
    modify (·.insert t)
    if t.isAppOfArity ``HDiv.hDiv 6 then
      let a0 := t.getArg! 0; let a1 := t.getArg! 1; let a2 := t.getArg! 2; let inst := t.getArg! 3
      if !a0.hasLooseBVars && !a1.hasLooseBVars && !a2.hasLooseBVars && !inst.hasLooseBVars then
        if ← isRealExpr a0 then
          if ← isRealExpr a1 then
            if !(← isRealExpr a2) then return true
            if !(← isSameInst inst (← canonRealBinClass rc ``HDiv)) then return true
    else if t.isAppOfArity ``Inv.inv 3 then
      let a0 := t.getArg! 0; let inst := t.getArg! 1
      if !a0.hasLooseBVars && !inst.hasLooseBVars then
        if ← isRealExpr a0 then
          if !(← isSameInst inst (← canonRealClass rc ``Inv)) then return true
    match t with
    | .app f a => if ← go f then return true else go a
    | .lam _ d b _ | .forallE _ d b _ => if ← go d then return true else go b
    | .letE _ ty v b _ =>
      if ← go ty then return true else if ← go v then return true else go b
    | .proj _ _ s => go s
    | _ => return false

private def parseRealRel? (rc : RealCache) (ty : Expr) :
    MetaM (Option (RelKind × Expr × Expr)) := do
  let ty := ty.cleanupAnnotations
  if hasDivInv ty then
    if ← hasNonCanonDivInv rc ty then return none
  if let some (α, l, r) := ty.eq? then
    if ← isRealExpr α then return some (.eq, l, r)
  else if ty.isAppOfArity ``LE.le 4 then
    if ← isCanonRealUnary rc ty ``LE then return some (.le, ty.getArg! 2, ty.getArg! 3)
  else if ty.isAppOfArity ``LT.lt 4 then
    if ← isCanonRealUnary rc ty ``LT then return some (.lt, ty.getArg! 2, ty.getArg! 3)
  return none

private def hasLogConst (e : Expr) : Bool := (e.find? (·.isConstOf ``Real.log)).isSome

private def hasNestedLog (e : Expr) : Bool :=
  (e.find? fun t => t.isAppOfArity ``Real.log 1 && hasLogConst (t.getArg! 0)).isSome

private def hasTopLog (e : Expr) : Bool :=
  (e.findExt? fun u =>
    let t := u.cleanupAnnotations
    if t.isAppOfArity ``Real.log 1 then .found
    else if t.isAppOfArity ``Real.exp 1 || t.isAppOfArity ``Real.sqrt 1 ||
        t.isAppOfArity ``Real.rpow 2 || t.isAppOfArity ``HPow.hPow 6 then .done
    else if t.isApp then .visit
    else .done).isSome

private def hasOuterMulOp (e : Expr) : Bool :=
  (e.findExt? fun u =>
    let t := u.cleanupAnnotations
    if t.isAppOfArity ``Real.log 1 then .done
    else if t.isAppOfArity ``Real.exp 1 || t.isAppOfArity ``Real.sqrt 1 ||
        t.isAppOfArity ``Real.rpow 2 then .found
    else if t.isApp then .visit
    else .done).isSome

private def hasCast (e : Expr) : Bool :=
  (e.find? fun t => t.isConstOf ``Nat.cast || t.isConstOf ``Int.cast).isSome

private def checkProofType (pf expectedTy : Expr) (allowMVar : Bool := false) :
    MetaM (Option Expr) := do
  let pf ← instantiateMVars pf
  if !allowMVar && pf.hasMVar then return none
  let pfTy ← instantiateMVars (← inferType pf)
  let expTy ← instantiateMVars expectedTy
  if pfTy != expTy then
    if !(← withNewMCtxDepth (isDefEq pfTy expTy)) then return none
  return some pf

private def assignChecked (g : MVarId) (pf : Expr) (allowMVar : Bool := false) : MetaM Bool :=
  g.withContext do
    let some pf ← checkProofType pf (← g.getType) allowMVar | return false
    g.assign pf; return true

/-- Fast zero-TCI builders for canonical `ℝ` positivity/order/nonzero lemmas. -/
private def canonGwzOrder (rc : RealCache) : MetaM (Expr × Expr × Expr) :=
  return (← canonRealClass rc ``GroupWithZero, ← canonPartialOrder rc,
    ← canonRealClass rc ``PosMulReflectLT)

private def canonAmCharZero (rc : RealCache) : MetaM (Expr × Expr × Expr × Expr × Expr) :=
  return (← canonRealClass rc ``AddMonoidWithOne, ← canonPartialOrder rc,
    ← canonRealClass rc ``AddLeftMono, ← canonRealClass rc ``ZeroLEOneClass,
    ← canonRealClass rc ``CharZero)

private def canonMwzOrder (rc : RealCache) : MetaM (Expr × Expr × Expr × Expr) :=
  return (← canonRealClass rc ``MonoidWithZero, ← canonPreorder rc,
    ← canonRealClass rc ``ZeroLEOneClass, ← canonRealClass rc ``PosMulMono)

private def mkZeroLtOnePf (rc : RealCache) : MetaM Expr := do
  let zeroI ← canonRealClass rc ``Zero
  let nz1I ← getCanonInst rc (mkApp3 (mkConst ``NeZero zeroLs) realExpr zeroI (← mkRealOne rc))
  return mkApp6 (mkConst ``zero_lt_one zeroLs) realExpr zeroI (← canonRealClass rc ``One)
    (← canonPartialOrder rc) (← canonRealClass rc ``ZeroLEOneClass) nz1I

private def mkOfNatPosPf (rc : RealCache) (n : Nat) : MetaM Expr :=
  return mkApp7 (mkConst ``Nat.ofNat_pos zeroLs) realExpr (← canonRealClass rc ``Semiring)
    (← canonPartialOrder rc) (← canonRealClass rc ``IsOrderedRing)
    (← canonRealClass rc ``Nontrivial) (mkRawNatLit n) (mkAtLeastTwoPf n)

private def mkOneLtOfNatPf (rc : RealCache) (n : Nat) : MetaM Expr := do
  let (amI, poI, alI, z1I, czI) ← canonAmCharZero rc
  return mkApp8 (mkConst ``Nat.one_lt_ofNat zeroLs) realExpr amI poI alI z1I czI
    (mkRawNatLit n) (mkAtLeastTwoPf n)

private def mkPreorder2 (rc : RealCache) (nm : Name) (a b h : Expr) : MetaM Expr :=
  return mkApp5 (mkConst nm zeroLs) realExpr (← canonPreorder rc) a b h

private def mkPreorder3 (rc : RealCache) (nm : Name) (a b c h1 h2 : Expr) : MetaM Expr :=
  return mkApp7 (mkConst nm zeroLs) realExpr (← canonPreorder rc) a b c h1 h2

private def mkMulOrderPf (rc : RealCache) (nm monoCls : Name) (a b ha hb : Expr) : MetaM Expr :=
  return mkApp8 (mkConst nm zeroLs) realExpr (← canonRealClass rc ``MulZeroClass) a b
    (← canonPreorder rc) (← canonRealClass rc monoCls) ha hb

private def mkDivOrderPf (rc : RealCache) (nm : Name) (a b ha hb : Expr) : MetaM Expr := do
  let (gwzI, poI, pmrI) ← canonGwzOrder rc
  return mkApp8 (mkConst nm zeroLs) realExpr gwzI poI pmrI a b ha hb

private def mkInvOrderPf (rc : RealCache) (strict : Bool) (a ha : Expr) : MetaM Expr := do
  let (gwzI, poI, pmrI) ← canonGwzOrder rc
  let iff := mkApp5 (mkConst (if strict then ``inv_pos else ``inv_nonneg) zeroLs)
    realExpr gwzI poI pmrI a
  let invA := mkApp3 (mkConst ``Inv.inv zeroLs) realExpr (← canonRealClass rc ``Inv) a
  let zE ← mkRealZero rc
  let lhs ← if strict then mkRealLT rc zE invA else mkRealLE rc zE invA
  let rhs ← if strict then mkRealLT rc zE a else mkRealLE rc zE a
  return mkApp4 (mkConst ``Iff.mpr) lhs rhs iff ha

private def mkPowPosPf (rc : RealCache) (a n ha : Expr) : MetaM Expr :=
  return mkApp8 (mkConst ``pow_pos zeroLs) realExpr (← canonRealClass rc ``MonoidWithZero)
    (← canonPartialOrder rc) a (← canonRealClass rc ``PosMulStrictMono)
    (← canonRealClass rc ``ZeroLEOneClass) ha n

private def mkPowNonnegPf (rc : RealCache) (a n ha : Expr) : MetaM Expr := do
  let (mwzI, prI, z1I, pmI) ← canonMwzOrder rc
  return mkApp8 (mkConst ``pow_nonneg zeroLs) realExpr mwzI prI a z1I pmI ha n

private def mkZPowOrderPf (rc : RealCache) (nm : Name) (a z ha : Expr) : MetaM Expr := do
  let (gwzI, poI, pmrI) ← canonGwzOrder rc
  return mkApp8 (mkConst nm zeroLs) realExpr gwzI poI pmrI a
    (← canonRealClass rc ``ZeroLEOneClass) ha z

private def mkAddPosCore (rc : RealCache) (nm monoCls : Name) (a b ha hb : Expr) : MetaM Expr :=
  return mkApp9 (mkConst nm zeroLs) realExpr b (← mkRealZero rc) a
    (← canonRealClass rc ``AddZeroClass) (← canonPreorder rc)
    (← canonRealClass rc monoCls) ha hb

private def mkAddNonnegPf (rc : RealCache) (a b ha hb : Expr) : MetaM Expr :=
  return mkApp8 (mkConst ``add_nonneg zeroLs) realExpr a b
    (← canonRealClass rc ``AddZeroClass) (← canonPreorder rc)
    (← canonRealClass rc ``AddLeftMono) ha hb

private def mkNatCastNonnegPf (rc : RealCache) (n : Expr) : MetaM Expr :=
  return mkApp5 (mkConst ``Nat.cast_nonneg zeroLs) realExpr (← canonRealClass rc ``Semiring)
    (← canonPartialOrder rc) (← canonRealClass rc ``IsOrderedRing) n

private def mkNatCastPosPf (rc : RealCache) (n hNatPos : Expr) : MetaM Expr := do
  let iff := mkApp6 (mkConst ``Nat.cast_pos zeroLs) realExpr (← canonRealClass rc ``Semiring)
    (← canonPartialOrder rc) (← canonRealClass rc ``IsOrderedRing)
    (← canonRealClass rc ``Nontrivial) n
  let castN := mkApp3 (mkConst ``Nat.cast zeroLs) realExpr (← canonNatCast rc) n
  let natLT := mkApp4 (mkConst ``LT.lt zeroLs) natExpr natLTInst (mkNatLit 0) n
  return mkApp4 (mkConst ``Iff.mpr) (← mkRealLT rc (← mkRealZero rc) castN) natLT iff hNatPos

private def mkNatOneOrderCastPf (rc : RealCache) (strict : Bool) (n hNat : Expr) : MetaM Expr := do
  let (amI, poI, alI, z1I, czI) ← canonAmCharZero rc
  let iff := mkApp7 (mkConst (if strict then ``Nat.one_lt_cast else ``Nat.one_le_cast) zeroLs)
    realExpr amI poI alI z1I czI n
  let castN := mkApp3 (mkConst ``Nat.cast zeroLs) realExpr (← canonNatCast rc) n
  let realRel ← if strict then mkRealLT rc (← mkRealOne rc) castN
    else mkRealLE rc (← mkRealOne rc) castN
  let natRel := mkApp4 (mkConst (if strict then ``LT.lt else ``LE.le) zeroLs) natExpr
    (if strict then natLTInst else natLEInst) (mkNatLit 1) n
  return mkApp4 (mkConst ``Iff.mpr) realRel natRel iff hNat

private def mkPowNeZeroPf (rc : RealCache) (a n ha : Expr) : MetaM Expr :=
  return mkApp6 (mkConst ``pow_ne_zero zeroLs) realExpr (← canonRealClass rc ``MonoidWithZero)
    a (← canonRealClass rc ``IsReduced) n ha

private def mkOneLeMulPf (rc : RealCache) (a b ha hb : Expr) : MetaM Expr := do
  let (mwzI, prI, z1I, pmI) ← canonMwzOrder rc
  return mkApp9 (mkConst ``one_le_mul_of_one_le_of_one_le zeroLs) realExpr mwzI prI a b z1I pmI
    ha hb

private def mkOneLePowPf (rc : RealCache) (a n ha : Expr) : MetaM Expr := do
  let (mwzI, prI, z1I, pmI) ← canonMwzOrder rc
  return mkApp8 (mkConst ``one_le_pow₀ zeroLs) realExpr mwzI prI a z1I pmI ha n

private def mkCastOfNatEq (rc : RealCache) (n : Nat) : MetaM Expr :=
  return mkApp4 (mkConst ``Nat.cast_ofNat zeroLs) realExpr (mkRawNatLit n)
    (← canonNatCast rc) (mkAtLeastTwoPf n)

/-- Fast local-context index + per-goal side-condition memoization. -/
private structure SideState where
  rootNumIndices : Nat := 0
  rootDeclsSize : Nat := 0
  posMap : Std.HashMap Expr Expr := {}
  nonnegMap : Std.HashMap Expr Expr := {}
  neZeroMap : Std.HashMap Expr Expr := {}
  gtOneMap : Std.HashMap Expr Expr := {}
  geOneMap : Std.HashMap Expr Expr := {}
  natPosMap : Std.HashMap Expr Expr := {}
  natGeOneMap : Std.HashMap Expr Expr := {}
  natGtOneMap : Std.HashMap Expr Expr := {}
  hasLogPos : Std.HashSet Expr := {}
  hasLogNonneg : Std.HashSet Expr := {}
  posMemo : Std.HashMap Expr (Option Expr) := {}
  nonnegMemo : Std.HashMap Expr (Option Expr) := {}
  gtOneMemo : Std.HashMap Expr (Option Expr) := {}
  geOneMemo : Std.HashMap Expr (Option Expr) := {}
  neZeroMemo : Std.HashMap Expr (Option Expr) := {}
  sideMemo : Std.HashMap Expr (Option Expr) := {}

private abbrev SideCache := IO.Ref SideState

private def isRootLCtx (sc : SideCache) : MetaM Bool := do
  let st ← sc.get
  let lctx ← getLCtx
  return lctx.numIndices == st.rootNumIndices && lctx.decls.size == st.rootDeclsSize

private def buildSideCache (rc : RealCache) : MetaM SideCache := do
  let lctx ← getLCtx
  let mut st : SideState := { rootNumIndices := lctx.numIndices, rootDeclsSize := lctx.decls.size }
  let mut ltEdges : Array (Expr × Expr × Expr) := #[]
  let mut leEdges : Array (Expr × Expr × Expr) := #[]
  let mut natLtEdges : Array (Expr × Expr × Expr) := #[]
  let mut natLeEdges : Array (Expr × Expr × Expr) := #[]
  let zE ← mkRealZero rc
  let oE ← mkRealOne rc
  let leI ← canonLE rc
  let ltI ← canonLT rc
  let insertNew (m : Std.HashMap Expr Expr) (k v : Expr) :=
    if m.contains k then m else m.insert k v
  for d in lctx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.hasExprMVar then continue
    let t := ty.cleanupAnnotations
    let pf := d.toExpr
    if t.isAppOfArity ``LT.lt 4 then
      let α := t.getArg! 0; let inst := t.getArg! 1; let l := t.getArg! 2; let r := t.getArg! 3
      if α == realExpr then
        if ← isSameInst inst ltI then
          match ← canonRealNatLit? rc l with
          | some 0 =>
            st := { st with posMap := insertNew st.posMap r pf }
            let rc' := r.cleanupAnnotations
            if rc'.isAppOfArity ``Real.log 1 then
              st := { st with hasLogPos := st.hasLogPos.insert (rc'.getArg! 0) }
          | some 1 => st := { st with gtOneMap := insertNew st.gtOneMap r pf }
          | some k =>
            if k ≥ 2 && !st.gtOneMap.contains r then
              let h1r ← mkPreorder3 rc ``lt_trans oE l r (← mkOneLtOfNatPf rc k) pf
              st := { st with gtOneMap := st.gtOneMap.insert r h1r }
          | none => ltEdges := ltEdges.push (l, r, pf)
      else if α == natExpr then
        if ← isSameInst inst natLTInst then
          match ← canonNatVal? l with
          | some 0 => st := { st with natPosMap := insertNew st.natPosMap r pf }
          | some 1 => st := { st with natGtOneMap := insertNew st.natGtOneMap r pf }
          | some k =>
            if k ≥ 2 && !st.natGtOneMap.contains r then
              let h2r := mkApp5 (mkConst ``Nat.lt_of_le_of_lt) (mkNatLit 2) l r
                (mkNatLeLitPf 2 k) pf
              let h1r := mkApp5 (mkConst ``Nat.lt_trans) (mkNatLit 1) (mkNatLit 2) r
                (mkNatLeLitPf 2 2) h2r
              st := { st with natGtOneMap := st.natGtOneMap.insert r h1r }
          | none => natLtEdges := natLtEdges.push (l, r, pf)
    else if t.isAppOfArity ``LE.le 4 then
      let α := t.getArg! 0; let inst := t.getArg! 1; let l := t.getArg! 2; let r := t.getArg! 3
      if α == realExpr then
        if ← isSameInst inst leI then
          match ← canonRealNatLit? rc l with
          | some 0 =>
            st := { st with nonnegMap := insertNew st.nonnegMap r pf }
            let rc' := r.cleanupAnnotations
            if rc'.isAppOfArity ``Real.log 1 then
              st := { st with hasLogNonneg := st.hasLogNonneg.insert (rc'.getArg! 0) }
          | some 1 => st := { st with geOneMap := insertNew st.geOneMap r pf }
          | some k =>
            if k ≥ 2 && !st.gtOneMap.contains r then
              let h1r ← mkPreorder3 rc ``lt_of_lt_of_le oE l r (← mkOneLtOfNatPf rc k) pf
              st := { st with gtOneMap := st.gtOneMap.insert r h1r }
          | none => leEdges := leEdges.push (l, r, pf)
      else if α == natExpr then
        if ← isSameInst inst natLEInst then
          match ← canonNatVal? l with
          | some 1 => st := { st with natGeOneMap := insertNew st.natGeOneMap r pf }
          | some k =>
            if k ≥ 2 && !st.natGtOneMap.contains r then
              let h1r := mkApp5 (mkConst ``Nat.le_trans) (mkNatLit 2) l r (mkNatLeLitPf 2 k) pf
              st := { st with natGtOneMap := st.natGtOneMap.insert r h1r }
          | none => natLeEdges := natLeEdges.push (l, r, pf)
    else if t.isAppOfArity ``Ne 3 then
      if t.getArg! 0 == realExpr then
        if (← canonRealNatLit? rc (t.getArg! 2)) == some 0 then
          st := { st with neZeroMap := insertNew st.neZeroMap (t.getArg! 1) pf }
  -- Bounded 3-round transitive closure over LCtx ℝ and ℕ inequalities (`0 < a ≤ b`, `1 < a ≤ b`).
  for _ in [:3] do
    let mut changed := false
    for (l, r, pf) in ltEdges do
      if !st.posMap.contains r then
        if let some hl := st.posMap.get? l then
          st := { st with posMap := st.posMap.insert r (← mkPreorder3 rc ``lt_trans zE l r hl pf) }
          changed := true
        else if let some hl := st.nonnegMap.get? l then
          st := { st with
            posMap := st.posMap.insert r (← mkPreorder3 rc ``lt_of_le_of_lt zE l r hl pf) }
          changed := true
      if !st.gtOneMap.contains r then
        if let some hl := st.gtOneMap.get? l then
          st := { st with
            gtOneMap := st.gtOneMap.insert r (← mkPreorder3 rc ``lt_trans oE l r hl pf) }
          changed := true
        else if let some hl := st.geOneMap.get? l then
          st := { st with
            gtOneMap := st.gtOneMap.insert r (← mkPreorder3 rc ``lt_of_le_of_lt oE l r hl pf) }
          changed := true
    for (l, r, pf) in leEdges do
      if !st.posMap.contains r then
        if let some hl := st.posMap.get? l then
          st := { st with
            posMap := st.posMap.insert r (← mkPreorder3 rc ``lt_of_lt_of_le zE l r hl pf) }
          changed := true
      if !st.gtOneMap.contains r then
        if let some hl := st.gtOneMap.get? l then
          st := { st with
            gtOneMap := st.gtOneMap.insert r (← mkPreorder3 rc ``lt_of_lt_of_le oE l r hl pf) }
          changed := true
      if !st.geOneMap.contains r && !st.gtOneMap.contains r then
        if let some hl := st.geOneMap.get? l then
          st := { st with
            geOneMap := st.geOneMap.insert r (← mkPreorder3 rc ``le_trans oE l r hl pf) }
          changed := true
    for (l, r, pf) in natLtEdges do
      if !st.natPosMap.contains r then
        let h := mkApp5 (mkConst ``Nat.lt_of_le_of_lt) (mkNatLit 0) l r
          (mkApp (mkConst ``Nat.zero_le) l) pf
        st := { st with natPosMap := st.natPosMap.insert r h }; changed := true
      if !st.natGtOneMap.contains r then
        if let some hl := st.natGtOneMap.get? l then
          let h := mkApp5 (mkConst ``Nat.lt_trans) (mkNatLit 1) l r hl pf
          st := { st with natGtOneMap := st.natGtOneMap.insert r h }; changed := true
        else if let some hl := st.natGeOneMap.get? l <|> st.natPosMap.get? l then
          let h := mkApp5 (mkConst ``Nat.lt_of_le_of_lt) (mkNatLit 1) l r hl pf
          st := { st with natGtOneMap := st.natGtOneMap.insert r h }; changed := true
    for (l, r, pf) in natLeEdges do
      if !st.natPosMap.contains r then
        if let some hl := st.natPosMap.get? l then
          let h := mkApp5 (mkConst ``Nat.lt_of_lt_of_le) (mkNatLit 0) l r hl pf
          st := { st with natPosMap := st.natPosMap.insert r h }; changed := true
      if !st.natGtOneMap.contains r then
        if let some hl := st.natGtOneMap.get? l then
          let h := mkApp5 (mkConst ``Nat.lt_of_lt_of_le) (mkNatLit 1) l r hl pf
          st := { st with natGtOneMap := st.natGtOneMap.insert r h }; changed := true
      if !st.natGeOneMap.contains r && !st.natGtOneMap.contains r then
        if let some hl := st.natGeOneMap.get? l then
          let h := mkApp5 (mkConst ``Nat.le_trans) (mkNatLit 1) l r hl pf
          st := { st with natGeOneMap := st.natGeOneMap.insert r h }; changed := true
    if !changed then break
  IO.mkRef st

private def mkRat (num : Int) (den : Nat) : Int × Nat :=
  let g := Nat.gcd num.natAbs den
  (num / g, den / g)

/-- Evaluate closed canonical `ℝ` rational expressions to `(num, den)` with `den > 0`. -/
private partial def evalClosedRat? (rc : RealCache) (e : Expr) :
    MetaM (Option (Int × Nat)) :=
  (go e).run' {}
where
  go (e : Expr) : StateRefT (Std.HashMap Expr (Option (Int × Nat))) MetaM (Option (Int × Nat)) := do
    let t := e.cleanupAnnotations
    if t.hasFVar then return none
    if let some r := (← get).get? t then return r
    let res ← evalCore t
    modify (·.insert t res)
    return res
  evalCore (t : Expr) :
      StateRefT (Std.HashMap Expr (Option (Int × Nat))) MetaM (Option (Int × Nat)) := do
    if t.isAppOfArity ``OfNat.ofNat 3 then
      return (← canonRealNatLit? rc t).map fun n => (Int.ofNat n, 1)
    if t.isAppOfArity ``OfScientific.ofScientific 5 then
      if !(← isCanonRealUnary rc t ``OfScientific) then return none
      match ← canonNatVal? (t.getArg! 2), ← canonNatVal? (t.getArg! 4) with
      | some m, some e =>
        if e > 12 then return none
        let signArg := (t.getArg! 3).cleanupAnnotations
        if signArg.isConstOf ``Bool.true then
          return some (mkRat (Int.ofNat m) (10 ^ e))
        else if signArg.isConstOf ``Bool.false then
          return some (Int.ofNat (m * 10 ^ e), 1)
        else return none
      | _, _ => return none
    if t.isAppOfArity ``Nat.cast 3 then
      if !(← isCanonRealUnary rc t ``NatCast) then return none
      return (← canonNatVal? (t.getArg! 2)).map fun n => (Int.ofNat n, 1)
    if t.isAppOfArity ``Neg.neg 3 then
      if !(← isCanonRealUnary rc t ``Neg) then return none
      return (← go (t.getArg! 2)).map fun (n, d) => (-n, d)
    if t.isAppOfArity ``Inv.inv 3 then
      if !(← isCanonRealUnary rc t ``Inv) then return none
      match ← go (t.getArg! 2) with
      | some (n, d) =>
        if n > 0 then return some (Int.ofNat d, n.toNat)
        else if n < 0 then return some (-Int.ofNat d, (-n).toNat)
        else return none
      | none => return none
    if t.isAppOfArity ``HAdd.hAdd 6 then
      if !(← isCanonRealBin rc t ``HAdd) then return none
      match ← go (t.getArg! 4), ← go (t.getArg! 5) with
      | some (n1, d1), some (n2, d2) => return some (mkRat (n1 * d2 + n2 * d1) (d1 * d2))
      | _, _ => return none
    if t.isAppOfArity ``HSub.hSub 6 then
      if !(← isCanonRealBin rc t ``HSub) then return none
      match ← go (t.getArg! 4), ← go (t.getArg! 5) with
      | some (n1, d1), some (n2, d2) => return some (mkRat (n1 * d2 - n2 * d1) (d1 * d2))
      | _, _ => return none
    if t.isAppOfArity ``HMul.hMul 6 then
      if !(← isCanonRealBin rc t ``HMul) then return none
      match ← go (t.getArg! 4), ← go (t.getArg! 5) with
      | some (n1, d1), some (n2, d2) => return some (mkRat (n1 * n2) (d1 * d2))
      | _, _ => return none
    if t.isAppOfArity ``HDiv.hDiv 6 then
      if !(← isCanonRealBin rc t ``HDiv) then return none
      match ← go (t.getArg! 4), ← go (t.getArg! 5) with
      | some (n1, d1), some (n2, d2) =>
        if n2 == 0 then return none
        let (num, den) := if n2 > 0 then (n1 * d2, d1 * n2.toNat) else (-n1 * d2, d1 * (-n2).toNat)
        return some (mkRat num den)
      | _, _ => return none
    return none

private def isCanonNatAddOne (nc : Expr) : MetaM (Option Expr) := do
  if nc.isAppOfArity ``HAdd.hAdd 6 && nc.getArg! 0 == natExpr && nc.getArg! 1 == natExpr &&
      nc.getArg! 2 == natExpr then
    if ← isSameInst (nc.getArg! 3) natHAddInst then
      if (← canonNatVal? (nc.getArg! 5)) == some 1 then
        return some (nc.getArg! 4)
  return none

mutual

/-- Structural zero-TCI prover for `0 < e` on canonical `ℝ` expressions. -/
private partial def provePosStruct? (rc : RealCache) (sc : SideCache) (e : Expr) :
    MetaM (Option Expr) := do
  let e ← instantiateMVars e
  let atRoot ← isRootLCtx sc
  if atRoot then
    if let some res := (← sc.get).posMemo.get? e then return res
  let res ← go e
  if atRoot then
    sc.modify fun s => { s with posMemo := s.posMemo.insert e res }
  return res
where
  go (e : Expr) : MetaM (Option Expr) := do
    let st ← sc.get
    if let some pf := st.posMap.get? e then return some pf
    if let some pf := st.gtOneMap.get? e then
      return some (← mkPreorder3 rc ``lt_trans (← mkRealZero rc) (← mkRealOne rc) e
        (← mkZeroLtOnePf rc) pf)
    if let some pf := st.geOneMap.get? e then
      return some (← mkPreorder3 rc ``lt_of_lt_of_le (← mkRealZero rc) (← mkRealOne rc) e
        (← mkZeroLtOnePf rc) pf)
    let t := e.cleanupAnnotations
    if t.isAppOfArity ``OfNat.ofNat 3 then
      match ← canonRealNatLit? rc t with
      | some 1 => return some (← mkZeroLtOnePf rc)
      | some n => if n ≥ 2 then return some (← mkOfNatPosPf rc n) else return none
      | none => return none
    if t.isAppOfArity ``Real.exp 1 then
      return some (mkApp (mkConst ``Real.exp_pos) (t.getArg! 0))
    if t.isAppOfArity ``Real.sqrt 1 then
      let x := t.getArg! 0
      let some hx ← provePosStruct? rc sc x | return none
      return some (mkApp4 (mkConst ``Iff.mpr)
        (← mkRealLT rc (← mkRealZero rc) t) (← mkRealLT rc (← mkRealZero rc) x)
        (mkApp (mkConst ``Real.sqrt_pos) x) hx)
    if t.isAppOfArity ``Real.rpow 2 then
      let some ha ← provePosStruct? rc sc (t.getArg! 0) | return none
      return some (mkApp3 (mkConst ``Real.rpow_pos_of_pos) (t.getArg! 0) ha (t.getArg! 1))
    if t.isAppOfArity ``Real.log 1 then
      let some hb ← proveGtOneStruct? rc sc (t.getArg! 0) | return none
      return some (mkApp2 (mkConst ``Real.log_pos) (t.getArg! 0) hb)
    if t.isAppOfArity ``HMul.hMul 6 then
      if ← isCanonRealBin rc t ``HMul then
        let a := t.getArg! 4; let b := t.getArg! 5
        let some ha ← provePosStruct? rc sc a | return none
        let some hb ← provePosStruct? rc sc b | return none
        return some (← mkMulOrderPf rc ``mul_pos ``PosMulStrictMono a b ha hb)
      return none
    if t.isAppOfArity ``HDiv.hDiv 6 then
      if ← isCanonRealBin rc t ``HDiv then
        let a := t.getArg! 4; let b := t.getArg! 5
        let some ha ← provePosStruct? rc sc a | return none
        let some hb ← provePosStruct? rc sc b | return none
        return some (← mkDivOrderPf rc ``div_pos a b ha hb)
      return none
    if t.isAppOfArity ``Inv.inv 3 then
      if ← isCanonRealUnary rc t ``Inv then
        let a := t.getArg! 2
        let some ha ← provePosStruct? rc sc a | return none
        return some (← mkInvOrderPf rc true a ha)
      return none
    if t.isAppOfArity ``HPow.hPow 6 then
      let a := t.getArg! 4; let b := t.getArg! 5
      if ← isCanonRealBin rc t ``HPow natExpr then
        let some ha ← provePosStruct? rc sc a | return none
        return some (← mkPowPosPf rc a b ha)
      if ← isCanonRealBin rc t ``HPow intExpr then
        let some ha ← provePosStruct? rc sc a | return none
        return some (← mkZPowOrderPf rc ``zpow_pos a b ha)
      if ← isCanonRealBin rc t ``HPow then
        let some ha ← provePosStruct? rc sc a | return none
        return some (mkApp3 (mkConst ``Real.rpow_pos_of_pos) a ha b)
      return none
    if t.isAppOfArity ``HAdd.hAdd 6 then
      if ← isCanonRealBin rc t ``HAdd then
        let a := t.getArg! 4; let b := t.getArg! 5
        if let some ha ← provePosStruct? rc sc a then
          if let some hb ← provePosStruct? rc sc b then
            return some (← mkAddPosCore rc ``add_pos ``AddLeftStrictMono a b ha hb)
          if let some hb ← proveNonnegStruct? rc sc b then
            return some (← mkAddPosCore rc ``add_pos_of_pos_of_nonneg ``AddLeftMono a b ha hb)
        if let some hb ← provePosStruct? rc sc b then
          if let some ha ← proveNonnegStruct? rc sc a then
            return some (← mkAddPosCore rc ``add_pos_of_nonneg_of_pos ``AddLeftStrictMono a b ha hb)
      return none
    if t.isAppOfArity ``Nat.cast 3 then
      if ← isCanonRealUnary rc t ``NatCast then
        let n := t.getArg! 2
        if let some h := st.natPosMap.get? n <|> st.natGeOneMap.get? n then
          return some (← mkNatCastPosPf rc n h)
        if let some h := st.natGtOneMap.get? n then
          let hPos := mkApp5 (mkConst ``Nat.lt_trans) (mkNatLit 0) (mkNatLit 1) n
            (mkApp (mkConst ``Nat.zero_lt_succ) (mkNatLit 0)) h
          return some (← mkNatCastPosPf rc n hPos)
        let nc := n.cleanupAnnotations
        if nc.isAppOfArity ``Nat.succ 1 then
          return some (← mkNatCastPosPf rc n (mkApp (mkConst ``Nat.zero_lt_succ) (nc.getArg! 0)))
        if let some m ← isCanonNatAddOne nc then
          return some (← mkNatCastPosPf rc n (mkApp (mkConst ``Nat.succ_pos) m))
        if let some k ← canonNatVal? nc then
          if k ≥ 1 then return some (← mkNatCastPosPf rc n (mkNatLeLitPf 1 k))
      return none
    return none

/-- Structural zero-TCI prover for `0 ≤ e` on canonical `ℝ` expressions. -/
private partial def proveNonnegStruct? (rc : RealCache) (sc : SideCache) (e : Expr) :
    MetaM (Option Expr) := do
  let e ← instantiateMVars e
  let atRoot ← isRootLCtx sc
  if atRoot then
    if let some res := (← sc.get).nonnegMemo.get? e then return res
  let res ← go e
  if atRoot then
    sc.modify fun s => { s with nonnegMemo := s.nonnegMemo.insert e res }
  return res
where
  go (e : Expr) : MetaM (Option Expr) := do
    let st ← sc.get
    if let some pf := st.nonnegMap.get? e then return some pf
    let t := e.cleanupAnnotations
    if t.isAppOfArity ``Nat.cast 3 then
      if ← isCanonRealUnary rc t ``NatCast then
        return some (← mkNatCastNonnegPf rc (t.getArg! 2))
    if t.isAppOfArity ``Real.sqrt 1 then
      return some (mkApp (mkConst ``Real.sqrt_nonneg) (t.getArg! 0))
    if (← canonRealNatLit? rc t) == some 0 then
      return some (mkApp3 (mkConst ``le_refl zeroLs) realExpr (← canonPreorder rc) t)
    if let some hp ← provePosStruct? rc sc e then
      return some (← mkPreorder2 rc ``le_of_lt (← mkRealZero rc) e hp)
    if t.isAppOfArity ``Real.log 1 then
      if let some hb ← proveGeOneStruct? rc sc (t.getArg! 0) then
        return some (mkApp2 (mkConst ``Real.log_nonneg) (t.getArg! 0) hb)
    if t.isAppOfArity ``HMul.hMul 6 then
      if ← isCanonRealBin rc t ``HMul then
        let a := t.getArg! 4; let b := t.getArg! 5
        let some ha ← proveNonnegStruct? rc sc a | return none
        let some hb ← proveNonnegStruct? rc sc b | return none
        return some (← mkMulOrderPf rc ``mul_nonneg ``PosMulMono a b ha hb)
    if t.isAppOfArity ``HDiv.hDiv 6 then
      if ← isCanonRealBin rc t ``HDiv then
        let a := t.getArg! 4; let b := t.getArg! 5
        let some ha ← proveNonnegStruct? rc sc a | return none
        let some hb ← proveNonnegStruct? rc sc b | return none
        return some (← mkDivOrderPf rc ``div_nonneg a b ha hb)
    if t.isAppOfArity ``Inv.inv 3 then
      if ← isCanonRealUnary rc t ``Inv then
        let a := t.getArg! 2
        let some ha ← proveNonnegStruct? rc sc a | return none
        return some (← mkInvOrderPf rc false a ha)
    if t.isAppOfArity ``HPow.hPow 6 then
      let a := t.getArg! 4; let b := t.getArg! 5
      if ← isCanonRealBin rc t ``HPow natExpr then
        if let some ha ← proveNonnegStruct? rc sc a then
          return some (← mkPowNonnegPf rc a b ha)
      if ← isCanonRealBin rc t ``HPow intExpr then
        if let some ha ← proveNonnegStruct? rc sc a then
          return some (← mkZPowOrderPf rc ``zpow_nonneg a b ha)
      if ← isCanonRealBin rc t ``HPow then
        if let some ha ← proveNonnegStruct? rc sc a then
          return some (mkApp3 (mkConst ``Real.rpow_nonneg) a ha b)
    if t.isAppOfArity ``HAdd.hAdd 6 then
      if ← isCanonRealBin rc t ``HAdd then
        let a := t.getArg! 4; let b := t.getArg! 5
        let some ha ← proveNonnegStruct? rc sc a | return none
        let some hb ← proveNonnegStruct? rc sc b | return none
        return some (← mkAddNonnegPf rc a b ha hb)
    return none

/-- Structural zero-TCI prover for `1 < e` on canonical `ℝ` expressions. -/
private partial def proveGtOneStruct? (rc : RealCache) (sc : SideCache) (e : Expr) :
    MetaM (Option Expr) := do
  let e ← instantiateMVars e
  let atRoot ← isRootLCtx sc
  if atRoot then
    if let some res := (← sc.get).gtOneMemo.get? e then return res
  let res ← go e
  if atRoot then
    sc.modify fun s => { s with gtOneMemo := s.gtOneMemo.insert e res }
  return res
where
  go (e : Expr) : MetaM (Option Expr) := do
    let st ← sc.get
    if let some pf := st.gtOneMap.get? e then return some pf
    let t := e.cleanupAnnotations
    if let some n ← canonRealNatLit? rc t then
      if n ≥ 2 then return some (← mkOneLtOfNatPf rc n)
      return none
    if t.isAppOfArity ``Nat.cast 3 then
      if ← isCanonRealUnary rc t ``NatCast then
        let n := t.getArg! 2
        if let some h := st.natGtOneMap.get? n then
          return some (← mkNatOneOrderCastPf rc true n h)
        if let some k ← canonNatVal? n then
          if k ≥ 2 then return some (← mkNatOneOrderCastPf rc true n (mkNatLeLitPf 2 k))
      return none
    if t.isAppOfArity ``Real.exp 1 then
      let x := t.getArg! 0
      if let some hx ← provePosStruct? rc sc x then
        return some (mkApp4 (mkConst ``Iff.mpr)
          (← mkRealLT rc (← mkRealOne rc) t) (← mkRealLT rc (← mkRealZero rc) x)
          (mkApp (mkConst ``Real.one_lt_exp_iff) x) hx)
    return none

/-- Structural zero-TCI prover for `1 ≤ e` on canonical `ℝ` expressions. -/
private partial def proveGeOneStruct? (rc : RealCache) (sc : SideCache) (e : Expr) :
    MetaM (Option Expr) := do
  let e ← instantiateMVars e
  let atRoot ← isRootLCtx sc
  if atRoot then
    if let some res := (← sc.get).geOneMemo.get? e then return res
  let res ← go e
  if atRoot then
    sc.modify fun s => { s with geOneMemo := s.geOneMemo.insert e res }
  return res
where
  go (e : Expr) : MetaM (Option Expr) := do
    let st ← sc.get
    if let some pf := st.geOneMap.get? e then return some pf
    if let some pf ← proveGtOneStruct? rc sc e then
      return some (← mkPreorder2 rc ``le_of_lt (← mkRealOne rc) e pf)
    let t := e.cleanupAnnotations
    if (← canonRealNatLit? rc t) == some 1 then
      return some (mkApp3 (mkConst ``le_refl zeroLs) realExpr (← canonPreorder rc) t)
    if t.isAppOfArity ``Nat.cast 3 then
      if ← isCanonRealUnary rc t ``NatCast then
        let n := t.getArg! 2
        if let some h := st.natGeOneMap.get? n <|> st.natPosMap.get? n then
          return some (← mkNatOneOrderCastPf rc false n h)
        let nc := n.cleanupAnnotations
        if nc.isAppOfArity ``Nat.succ 1 then
          return some (← mkNatOneOrderCastPf rc false n
            (mkApp (mkConst ``Nat.zero_lt_succ) (nc.getArg! 0)))
        if let some m ← isCanonNatAddOne nc then
          return some (← mkNatOneOrderCastPf rc false n (mkApp (mkConst ``Nat.succ_pos) m))
        if let some k ← canonNatVal? nc then
          if k ≥ 1 then return some (← mkNatOneOrderCastPf rc false n (mkNatLeLitPf 1 k))
    if t.isAppOfArity ``Real.exp 1 then
      if let some hx ← proveNonnegStruct? rc sc (t.getArg! 0) then
        return some (mkApp2 (mkConst ``Real.one_le_exp) (t.getArg! 0) hx)
    if t.isAppOfArity ``HMul.hMul 6 then
      if ← isCanonRealBin rc t ``HMul then
        let a := t.getArg! 4; let b := t.getArg! 5
        if let some ha ← proveGeOneStruct? rc sc a then
          if let some hb ← proveGeOneStruct? rc sc b then
            return some (← mkOneLeMulPf rc a b ha hb)
    if t.isAppOfArity ``HPow.hPow 6 then
      let a := t.getArg! 4; let b := t.getArg! 5
      if ← isCanonRealBin rc t ``HPow natExpr then
        if let some ha ← proveGeOneStruct? rc sc a then
          return some (← mkOneLePowPf rc a b ha)
      if ← isCanonRealBin rc t ``HPow then
        if let some ha ← proveGeOneStruct? rc sc a then
          if let some hb ← proveNonnegStruct? rc sc b then
            return some (mkApp4 (mkConst ``Real.one_le_rpow) a b ha hb)
    return none

end

/-- Structural zero-TCI prover for `e ≠ 0` on canonical `ℝ` expressions. -/
private partial def proveNeZeroStruct? (rc : RealCache) (sc : SideCache) (e : Expr) :
    MetaM (Option Expr) := do
  let e ← instantiateMVars e
  let atRoot ← isRootLCtx sc
  if atRoot then
    if let some res := (← sc.get).neZeroMemo.get? e then return res
  let res ← go e
  if atRoot then
    sc.modify fun s => { s with neZeroMemo := s.neZeroMemo.insert e res }
  return res
where
  go (e : Expr) : MetaM (Option Expr) := do
    if let some pf := (← sc.get).neZeroMap.get? e then return some pf
    if let some hp ← provePosStruct? rc sc e then
      return some (← mkPreorder2 rc ``ne_of_gt e (← mkRealZero rc) hp)
    let t := e.cleanupAnnotations
    if t.isAppOfArity ``HPow.hPow 6 then
      if ← isCanonRealBin rc t ``HPow natExpr then
        if let some ha ← proveNeZeroStruct? rc sc (t.getArg! 4) then
          return some (← mkPowNeZeroPf rc (t.getArg! 4) (t.getArg! 5) ha)
    return none

/-- Check whether a type is a numeric (`ℝ`/`ℕ`/`ℤ`/`ℚ`) order/equality proposition relevant to
`linarith`/`nlinarith`. -/
private def isNumTypeCore (α : Expr) : Bool :=
  α == realExpr || α == natExpr || α == intExpr || α == ratExpr

private def isNumType (α : Expr) : MetaM Bool := do
  let t := α.cleanupAnnotations
  if isNumTypeCore t then return true
  if let .const nm _ := t.getAppFn then
    if ← isReducible nm then
      return isNumTypeCore (← whnfR t).cleanupAnnotations
  return false

private partial def isOrderProp (e : Expr) : MetaM Bool := do
  let t := e.cleanupAnnotations
  if t.isAppOfArity ``LE.le 4 || t.isAppOfArity ``LT.lt 4 ||
      t.isAppOfArity ``GE.ge 4 || t.isAppOfArity ``GT.gt 4 then
    return ← isNumType (t.getArg! 0)
  if let some (α, _, _) := t.eq? then
    return ← isNumType α
  if t.isAppOfArity ``Ne 3 then
    return ← isNumType (t.getArg! 0)
  if t.isAppOfArity ``Not 1 then
    return ← isOrderProp (t.getArg! 0)
  if t.isAppOfArity ``And 2 then
    if ← isOrderProp (t.getArg! 0) then return true
    return ← isOrderProp (t.getArg! 1)
  if let .const nm _ := t.getAppFn then
    if ← isReducible nm then
      let w := (← whnfR t).cleanupAnnotations
      if w != t then return ← isOrderProp w
  return false

/-- Collect non-Prop free variables occurring in `e`. -/
private def collectValFVars (lctx : LocalContext) (e : Expr) (acc : Std.HashSet FVarId := {}) :
    Std.HashSet FVarId :=
  (collectFVars {} e).fvarIds.foldl (init := acc) fun a fv =>
    match lctx.find? fv with
    | some d => if d.isImplementationDetail then a else a.insert fv
    | none => a

/-- Partition ambient `ℝ` order hypotheses into progressive tiers:
`must` (0 ambient), `subset` (ambient hyps whose fvars are `⊆ seeds`), and `oneHop` (1-hop
overlap, capped at 16 hyps), plus `droppedAfterOneHop` flag. -/
private structure HypTiers where
  must : List Expr
  subset : List Expr
  oneHop : List Expr
  hasSubsetNew : Bool
  hasOneHopNew : Bool
  droppedAfterOneHop : Bool

private def collectHypTiers (g : MVarId) (mustInclude : Array FVarId)
    (extraSeed? : Option Expr := none) : MetaM HypTiers :=
  g.withContext do
    let lctx ← getLCtx
    let mustSet : Std.HashSet FVarId := mustInclude.foldl (·.insert ·) {}
    let mut seeds := collectValFVars lctx (← instantiateMVars (← g.getType))
    if let some e := extraSeed? then seeds := collectValFVars lctx e seeds
    let mut mustExprs : Array Expr := #[]
    for fv in mustInclude do
      if let some d := lctx.find? fv then
        mustExprs := mustExprs.push d.toExpr
        seeds := collectValFVars lctx (← instantiateMVars d.type) seeds
    let mut subExprs : Array Expr := mustExprs
    let mut subSet : Std.HashSet FVarId := {}
    let mut rest : Array (FVarId × Expr × Std.HashSet FVarId) := #[]
    let mut totalNonMust := 0
    let mut skippedNonOrder := false
    for d in lctx do
      if d.isImplementationDetail || mustSet.contains d.fvarId then continue
      let ty ← instantiateMVars d.type
      if ty.hasExprMVar then
        if ← isProp ty then skippedNonOrder := true
        continue
      if !(← isOrderProp ty) then
        if ty.cleanupAnnotations.isAppOf ``Subtype then
          skippedNonOrder := true
        else if ← isProp ty then
          skippedNonOrder := true
        continue
      totalNonMust := totalNonMust + 1
      let fvs := collectValFVars lctx ty
      if fvs.all (seeds.contains ·) then
        subSet := subSet.insert d.fvarId
        subExprs := subExprs.push d.toExpr
      else
        rest := rest.push (d.fvarId, d.toExpr, fvs)
    let mut oneHopExprs : Array Expr := subExprs
    let mut oneHopAdded := 0
    for (_, expr, fvs) in rest do
      if oneHopAdded >= 16 then break
      if fvs.any (seeds.contains ·) then
        oneHopExprs := oneHopExprs.push expr
        oneHopAdded := oneHopAdded + 1
    return {
      must := mustExprs.toList
      subset := subExprs.toList
      oneHop := oneHopExprs.toList
      hasSubsetNew := subSet.size > 0
      hasOneHopNew := oneHopAdded > 0
      droppedAfterOneHop := skippedNonOrder || subSet.size + oneHopAdded < totalNonMust
    }

/-- Run `Mathlib.Tactic.Linarith.linarith` directly in `MetaM` without syntax elaboration. -/
private def runLinarithDirect (g : MVarId) (onlyOn : Bool) (hyps : List Expr)
    (nlin : Bool := false) : MetaM Bool := do
  let s ← saveState
  try
    let baseCfg : Mathlib.Tactic.Linarith.LinarithConfig := {
      discharger := liftMetaFinishingTactic fun dg =>
        Mathlib.Tactic.AtomM.run .reducible (Mathlib.Tactic.Ring.proveEq dg)
    }
    let cfg := if nlin then
      { baseCfg with
        preprocessors := baseCfg.preprocessors.concat Mathlib.Tactic.Linarith.nlinarithExtras }
      else baseCfg
    Mathlib.Tactic.Linarith.linarith onlyOn hyps cfg g
    return true
  catch _ =>
    s.restore; return false

private def trySmallTiers (g : MVarId) (tiers : HypTiers) (nlin : Bool) : MetaM Bool := do
  if !tiers.must.isEmpty then
    if ← runLinarithDirect g true tiers.must nlin then return true
  if tiers.hasSubsetNew || tiers.must.isEmpty then
    if ← runLinarithDirect g true tiers.subset nlin then return true
  return false

/-- Tiered `linarith`: try `must` only, then `subset`, then `oneHop`, and full only if allowed. -/
private def closesLinarithFast (g : MVarId) (mustInclude : Array FVarId)
    (nlin : Bool := false) (extraSeed? : Option Expr := none) (allowFull : Bool := true)
    (skipSmall : Bool := false) : MetaM Bool := do
  let tiers ← collectHypTiers g mustInclude extraSeed?
  if !skipSmall then
    if ← trySmallTiers g tiers nlin then return true
  if allowFull then
    if tiers.hasOneHopNew then
      if ← runLinarithDirect g true tiers.oneHop nlin then return true
    if tiers.droppedAfterOneHop then
      return ← runLinarithDirect g false [] nlin
  return false

/-- Run `Mathlib.Tactic.Ring.proveEq` directly in `MetaM` without syntax elaboration. -/
private def closesRingDirect (g : MVarId) : MetaM Bool := do
  let s ← saveState
  try
    g.withContext <| Mathlib.Tactic.AtomM.run .reducible (Mathlib.Tactic.Ring.proveEq g)
    return true
  catch _ =>
    s.restore; return false

/-- Direct `MetaM` `positivity` call without creating an `MVarId` or running `runTactic`. -/
private def tryPositivityDirect (ty : Expr) : MetaM (Option Expr) := do
  let s ← saveState
  try
    let pf ← Mathlib.Meta.Positivity.solve ty
    if let some pf' ← checkProofType pf ty then return some pf'
    s.restore; return none
  catch _ =>
    s.restore; return none

/-- Prove a positivity, nonzero, or order side condition using structural zero-TCI rules first,
then direct `positivity` / pruned `linarith` / `norm_num`, with per-goal memoization. -/
private def tryProveSide (rc : RealCache) (sc : SideCache) (ty : Expr)
    (tactics? : Option (Array (TSyntax `tactic)) := none) :
    MetaM (Option Expr) := do
  let ty ← instantiateMVars ty
  let useMemo ← if tactics?.isNone then isRootLCtx sc else pure false
  if useMemo then
    if let some res := (← sc.get).sideMemo.get? ty then return res
  let res ← withDefault do
    let t := ty.cleanupAnnotations
    -- 1. Zero-TCI structural fast path
    if t.isAppOfArity ``LT.lt 4 then
      if ← isCanonRealUnary rc t ``LT then
        let r := t.getArg! 3
        match ← canonRealNatLit? rc (t.getArg! 2) with
        | some 0 =>
          if let some pf ← provePosStruct? rc sc r then
            if let some pf' ← checkProofType pf ty then return some pf'
        | some 1 =>
          if let some pf ← proveGtOneStruct? rc sc r then
            if let some pf' ← checkProofType pf ty then return some pf'
        | _ => pure ()
    else if t.isAppOfArity ``LE.le 4 then
      if ← isCanonRealUnary rc t ``LE then
        let r := t.getArg! 3
        match ← canonRealNatLit? rc (t.getArg! 2) with
        | some 0 =>
          if let some pf ← proveNonnegStruct? rc sc r then
            if let some pf' ← checkProofType pf ty then return some pf'
        | some 1 =>
          if let some pf ← proveGeOneStruct? rc sc r then
            if let some pf' ← checkProofType pf ty then return some pf'
        | _ => pure ()
    else if t.isAppOfArity ``Ne 3 then
      if ← isRealExpr (t.getArg! 0) then
        if (← canonRealNatLit? rc (t.getArg! 2)) == some 0 then
          if let some pf ← proveNeZeroStruct? rc sc (t.getArg! 1) then
            if let some pf' ← checkProofType pf ty then return some pf'
    -- 2. Direct assumption check
    let m ← mkFreshExprSyntheticOpaqueMVar ty
    let g := m.mvarId!
    if (← try g.assumption; pure true catch _ => pure false) then
      if let some pf ← checkProofType m ty then return some pf
    -- 3. Caller-specified tactics (e.g. sign checks) or fast direct positivity/linarith fallbacks
    match tactics? with
    | some ts =>
      for stx in ts do
        if ← closesMeta g stx then return ← checkProofType m ty
      return none
    | none =>
      if t.isEq then
        if ← closesMeta g (← `(tactic| norm_num)) then return ← checkProofType m ty
        return none
      if t.isAppOfArity ``Ne 3 then
        if let some pf ← tryPositivityDirect ty then return some pf
        let isRealNeZero ←
          if ← isRealExpr (t.getArg! 0) then
            pure ((← canonRealNatLit? rc (t.getArg! 2)) == some 0)
          else pure false
        if isRealNeZero then
          let posTy ← mkRealLT rc (← mkRealZero rc) (t.getArg! 1)
          let mPos ← mkFreshExprSyntheticOpaqueMVar posTy
          if ← closesLinarithFast mPos.mvarId! #[] false (some (t.getArg! 1)) then
            let pf ← mkPreorder2 rc ``ne_of_gt (t.getArg! 1) (← mkRealZero rc) mPos
            if let some pf' ← checkProofType pf ty then return some pf'
        else
          if ← closesMeta g (← `(tactic| exact ne_of_gt (by linarith))) then
            return ← checkProofType m ty
        return none
      if !t.hasFVar then
        if ← closesMeta g (← `(tactic| norm_num)) then return ← checkProofType m ty
      if let some pf ← tryPositivityDirect ty then return some pf
      if ← closesLinarithFast g #[] false (some ty) then return ← checkProofType m ty
      return none
  if useMemo then
    sc.modify fun s => { s with sideMemo := s.sideMemo.insert ty res }
  return res

private def provePos (rc : RealCache) (sc : SideCache) (e : Expr) : MetaM (Option Expr) := do
  if !(← isRealExpr (← inferType e)) then return none
  let ty ← mkRealLT rc (← mkRealZero rc) e
  if let some pf ← provePosStruct? rc sc e then
    if let some pf' ← checkProofType pf ty then return some pf'
  tryProveSide rc sc ty

/-- Extract smallest prime factor `p` with full exponent `k` (`p ^ k ‖ n`) and quotient
`q = n / p^k` for composite `4 ≤ n ≤ 1000000`. -/
private def factorPrimePower (n : Nat) : Option (Nat × Nat × Nat) :=
  if n < 4 || n > 1000000 then none
  else
    let rec findP (d : Nat) : Nat → Option Nat
      | 0 => none
      | fuel + 1 =>
        if d * d > n then none
        else if n % d == 0 then some d
        else findP (if d == 2 then 3 else d + 2) fuel
    match findP 2 1005 with
    | none => none
    | some p =>
      let rec peel (rem k : Nat) : Nat → Nat × Nat
        | 0 => (k, rem)
        | fuel + 1 =>
          if rem % p == 0 then peel (rem / p) (k + 1) fuel else (k, rem)
      let (k, q) := peel n 0 25
      some (p, k, q)

/-- Zero-tactic prime-power factorization step for `Real.log (ofNat(n) : ℝ)`:
turns `Real.log (p^k)` into `k * Real.log p` in one step and `Real.log (p^k * q)` into
`k * Real.log p + Real.log q` (or `Real.log p + Real.log q` for `k = 1`). -/
private def factorLogStep (rc : RealCache) (e : Expr) : SimpM Simp.Step := do
  let e := e.cleanupAnnotations
  if !e.isAppOfArity ``Real.log 1 then return .continue
  let some n ← canonRealNatLit? rc (e.getArg! 0) | return .continue
  let some (p, k, q) := factorPrimePower n | return .continue
  let pReal ← mkRealLit rc p
  let srI ← canonRealClass rc ``Semiring
  let nsrI ← canonRealClass rc ``NonAssocSemiring
  let hCastN ← mkCastOfNatEq rc n
  let hCastP ← mkCastOfNatEq rc p
  let pNat := mkNatLit p; let kNat := mkNatLit k
  let logFn := mkConst ``Real.log
  let mkLogPowEq : MetaM (Expr × Expr) := do
    let kReal ← mkRealLit rc k
    let mulFn := mkLambda `x .default realExpr (← mkRealHMul rc (.bvar 0) (mkApp logFn pReal))
    let pf ← mkEqTrans (mkApp2 (mkConst ``Real.log_pow) pReal kNat)
      (← mkCongrArg mulFn (← mkCastOfNatEq rc k))
    return (← mkRealHMul rc kReal (mkApp logFn pReal), pf)
  let mkCastPowEq : MetaM Expr := do
    let hCastPow := mkApp4 (mkConst ``Nat.cast_pow zeroLs) realExpr srI pNat kNat
    let powFn := mkLambda `x .default realExpr (← mkRealHPowNat rc (.bvar 0) kNat)
    mkEqTrans hCastPow (← mkCongrArg powFn hCastP)
  let (rhs, pf) ←
    if q == 1 then
      let hEq ← mkEqTrans (← mkEqSymm hCastN) (← mkCastPowEq)
      let (rhs, hLogPow) ← mkLogPowEq
      pure (rhs, ← mkEqTrans (← mkCongrArg logFn hEq) hLogPow)
    else
      let qReal ← mkRealLit rc q; let qNat := mkNatLit q
      let hCastQ ← mkCastOfNatEq rc q
      let hqNe ← mkPreorder2 rc ``ne_of_gt qReal (← mkRealZero rc) (← mkOfNatPosPf rc q)
      let hpNe ← mkPreorder2 rc ``ne_of_gt pReal (← mkRealZero rc) (← mkOfNatPosPf rc p)
      let hMulApp := mkApp4 (mkConst ``HMul.hMul zeroLs3) realExpr realExpr realExpr
        (← canonRealBinClass rc ``HMul)
      if k == 1 then
        let hCastMul := mkApp4 (mkConst ``Nat.cast_mul zeroLs) realExpr nsrI pNat qNat
        let hMul ← mkCongr (← mkCongrArg hMulApp hCastP) hCastQ
        let hEq ← mkEqTrans (← mkEqSymm hCastN) (← mkEqTrans hCastMul hMul)
        let pf ← mkEqTrans (← mkCongrArg logFn hEq)
          (mkApp4 (mkConst ``Real.log_mul) pReal qReal hpNe hqNe)
        pure (← mkRealHAdd rc (mkApp logFn pReal) (mkApp logFn qReal), pf)
      else
        let natHPow ← getCanonInst rc (mkApp3 (mkConst ``HPow zeroLs3) natExpr natExpr natExpr)
        let pkNat := mkApp6 (mkConst ``HPow.hPow zeroLs3) natExpr natExpr natExpr natHPow pNat kNat
        let hCastMul := mkApp4 (mkConst ``Nat.cast_mul zeroLs) realExpr nsrI pkNat qNat
        let hMul ← mkCongr (← mkCongrArg hMulApp (← mkCastPowEq)) hCastQ
        let hEq ← mkEqTrans (← mkEqSymm hCastN) (← mkEqTrans hCastMul hMul)
        let pkReal ← mkRealHPowNat rc pReal kNat
        let hLogMul ← mkEqTrans (← mkCongrArg logFn hEq)
          (mkApp4 (mkConst ``Real.log_mul) pkReal qReal (← mkPowNeZeroPf rc pReal kNat hpNe) hqNe)
        let (kLogP, hLogPk) ← mkLogPowEq
        let addLeftFn := mkLambda `x .default realExpr
          (← mkRealHAdd rc (.bvar 0) (mkApp logFn qReal))
        let pf ← mkEqTrans hLogMul (← mkCongrArg addLeftFn hLogPk)
        pure (← mkRealHAdd rc kLogP (mkApp logFn qReal), pf)
  let some pf ← checkProofType pf (← mkEq e rhs) | return .continue
  return .visit { expr := rhs, proof? := some pf }

private def mkLogSimpCtx : MetaM Simp.Context := do
  let mut thms : SimpTheorems := {}
  for nm in #[``Real.log_mul, ``Real.log_div, ``Real.log_inv, ``Real.log_pow,
      ``Real.log_zpow, ``Real.log_rpow, ``Real.log_sqrt, ``Real.log_exp, ``Real.log_one,
      ``zero_sub] do
    thms ← thms.addConst nm
  Simp.mkContext { failIfUnchanged := false, zetaDelta := false } #[thms]

private def expandLogsExpr (rc : RealCache) (sc : SideCache) (ctx : Simp.Context)
    (factorLogs : Bool) (factoredRef? : Option (IO.Ref Bool)) (e : Expr) : MetaM Simp.Result := do
  let base := Simp.mkDefaultMethodsCore #[]
  let preMethod := if factorLogs then fun expr => do
      match ← factorLogStep rc expr with
      | .continue none => base.pre expr
      | step =>
        if let some r := factoredRef? then r.set true
        return step
    else base.pre
  return (← Simp.main e ctx
    (methods := { base with pre := preMethod, discharge? := fun ty => tryProveSide rc sc ty })).1

private def expandLogsAtTarget (rc : RealCache) (sc : SideCache) (ctx : Simp.Context)
    (factorLogs : Bool) (factoredRef? : Option (IO.Ref Bool)) (g : MVarId) : MetaM MVarId :=
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    applySimpResultToTarget g ty (← expandLogsExpr rc sc ctx factorLogs factoredRef? ty)

private def expandLogsAtFVar (rc : RealCache) (ctx : Simp.Context)
    (factorLogs : Bool) (factoredRef? : Option (IO.Ref Bool)) (g : MVarId) (fvar : FVarId) :
    MetaM (MVarId × FVarId) :=
  g.withContext do
    let scLocal ← buildSideCache rc
    let ty ← instantiateMVars (← fvar.getType)
    let res ← expandLogsExpr rc scLocal ctx factorLogs factoredRef? ty
    let some (fv', g') ← applySimpResultToLocalDecl g fvar res false
      | return (g, fvar)
    return (g', fv')

private partial def collectLogBases (e : Expr) (acc : Array Expr := #[]) : MetaM (Array Expr) :=
  return (← (go e).run ({}, acc)).2.2
where
  go (e : Expr) : StateRefT (Std.HashSet Expr × Array Expr) MetaM Unit := do
    let (seen, out) ← get
    if out.size >= 16 then return
    let t := e.cleanupAnnotations
    if seen.contains t then return
    set (seen.insert t, out)
    if t.isAppOfArity ``Real.log 1 then
      let b := t.getArg! 0
      if !b.hasLooseBVars && !b.hasMVar then
        let (_, out) ← get
        if !out.contains b then
          if !(← out.anyM fun s => withNewMCtxDepth (isDefEq s b)) then
            modify fun (s, a) => (s, a.push b)
    match t with
    | .app f a => go f; go a
    | .lam _ d b _ | .forallE _ d b _ => go d; go b
    | .letE _ ty v b _ => go ty; go v; go b
    | _ => pure ()

private def hasCompositeLogLit (e : Expr) : Bool :=
  (e.find? fun t =>
    let t := t.cleanupAnnotations
    t.isAppOfArity ``Real.log 1 &&
      let a := (t.getArg! 0).cleanupAnnotations
      a.isAppOfArity ``OfNat.ofNat 3 &&
        ((a.getArg! 1).rawNatLit?.bind factorPrimePower).isSome).isSome

private def lctxHasAmbientCompositeLog (g : MVarId) : MetaM Bool :=
  g.withContext do
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      if hasCompositeLogLit (← instantiateMVars d.type) then return true
      if let some v := d.value? then
        if hasCompositeLogLit (← instantiateMVars v) then return true
    return false

/-- Add `0 < Real.log b` or `0 ≤ Real.log b` facts for log bases `b` appearing in the goal or
added hints, returning the updated goal, refreshed `SideCache`, and newly added `FVarId`s. -/
private def addLogSignFacts (rc : RealCache) (sc : SideCache) (g : MVarId)
    (extraFVars : Array FVarId) (allowFull : Bool := false) :
    MetaM (MVarId × SideCache × Array FVarId) :=
  g.withContext do
    let mut bases ← collectLogBases (← instantiateMVars (← g.getType))
    for fv in extraFVars do
      if let some d := (← getLCtx).find? fv then
        bases ← collectLogBases (← instantiateMVars d.type) bases
    let oneExpr ← mkRealOne rc
    let mut gCur := g
    let mut scCur := sc
    let mut added : Array FVarId := #[]
    for b in bases do
      if (← scCur.get).hasLogPos.contains b then continue
      let hasNn := (← scCur.get).hasLogNonneg.contains b
      let res? ← gCur.withContext do
        if !(← isRealExpr (← inferType b)) then return none
        let gtTy ← mkRealLT rc oneExpr b
        let geTy ← mkRealLE rc oneExpr b
        -- 1. Zero-TCI structural `1 < b`
        if let some hGt ← proveGtOneStruct? rc scCur b then
          if let some hGt' ← checkProofType hGt gtTy then
            return some (mkApp2 (mkConst ``Real.log_pos) b hGt')
        -- 2. Closed rational prefilter: skip `< 1`; handle `= 1` (`1 ≤ b`) and `> 1` (`1 < b`).
        if let some (num, den) ← evalClosedRat? rc b then
          let denI : Int := Int.ofNat den
          if num < denI then return none
          if num > denI then
            if let some hGt ← tryProveSide rc scCur gtTy (some #[← `(tactic| norm_num)]) then
              return some (mkApp2 (mkConst ``Real.log_pos) b hGt)
            return none
          if hasNn then return none
          if let some hGe ← tryProveSide rc scCur geTy (some #[← `(tactic| norm_num)]) then
            return some (mkApp2 (mkConst ``Real.log_nonneg) b hGe)
          return none
        -- 3. Try `1 < b` first (so `0 < Real.log b` is available for `<` goals and `field_simp`),
        --    falling back to `1 ≤ b` only when `1 < b` fails and `0 ≤ Real.log b` is not in `lctx`.
        let tryBound (ty : Expr) (logThm : Name) : MetaM (Option Expr) := do
          let m ← mkFreshExprSyntheticOpaqueMVar ty
          if !b.hasFVar then
            if ← closesMeta m.mvarId! (← `(tactic| norm_num)) then
              if let some pf ← checkProofType m ty then
                return some (mkApp2 (mkConst logThm) b pf)
          if ← closesLinarithFast m.mvarId! extraFVars false (some b) (allowFull := allowFull) then
            if let some pf ← checkProofType m ty then
              return some (mkApp2 (mkConst logThm) b pf)
          return none
        if let some pf ← tryBound gtTy ``Real.log_pos then return some pf
        if hasNn then return none
        if let some hGe ← proveGeOneStruct? rc scCur b then
          if let some hGe' ← checkProofType hGe geTy then
            return some (mkApp2 (mkConst ``Real.log_nonneg) b hGe')
        tryBound geTy ``Real.log_nonneg
      if let some pf := res? then
        let signName ← gCur.withContext (mkFreshUserName `hlog_sign)
        let (fv, gNext) ← (← gCur.assert signName
          (← gCur.withContext (inferType pf)) pf).intro1P
        gCur := gNext
        scCur ← gCur.withContext (buildSideCache rc)
        added := added.push fv
    return (gCur, scCur, added)

private def dsimpDefsAt (defIds : Array Ident) (g : MVarId) (hyp? : Option Name := none) :
    MetaM MVarId := do
  if defIds.isEmpty then return g
  let mut gCur := g
  for id in defIds do
    let stx1 ← match hyp? with
      | none => `(tactic| try dsimp only [$id:ident])
      | some n => `(tactic| try dsimp only [$id:ident] at $(mkIdent n):ident)
    gCur := (← runSingleMeta gCur stx1).getD gCur
  return gCur

private def elaborateHints (hints : Array (TSyntax `term)) (g : MVarId) :
    TacticM (Array Ident × Array (TSyntax `term × Expr × Expr)) :=
  g.withContext do
    let mut defIds : Array Ident := #[]
    let mut termHints : Array (TSyntax `term × Expr × Expr) := #[]
    for hStx in hints do
      let isDef ← if !hStx.raw.isIdent then pure false else
        let id := hStx.raw.getId
        match (← getLCtx).findFromUserName? id with
        | some ldecl => pure ldecl.isLet
        | none =>
          try match (← getEnv).find? (← resolveGlobalConstNoOverloadCore id) with
            | some ci => pure !(← isProp ci.type)
            | none => pure false
          catch _ => pure false
      if isDef then defIds := defIds.push (mkIdent hStx.raw.getId)
      else
        let pf ← withoutRecover <| Term.withoutErrToSorry do
          let e ← elabTerm hStx none (mayPostpone := false)
          Term.synthesizeSyntheticMVarsNoPostponing
          instantiateMVars e
        let ty ← instantiateMVars (← inferType pf)
        if pf.hasMVar || ty.hasMVar then
          throwErrorAt hStx "real_log: hint contains unresolved metavariables"
        termHints := termHints.push (hStx, pf, ty)
    return (defIds, termHints)

private def processHints (rc : RealCache) (ctx : Simp.Context) (factorLogs liftLogHints : Bool)
    (factoredRef? : Option (IO.Ref Bool)) (defIds : Array Ident)
    (termHints : Array (TSyntax `term × Expr × Expr)) (g : MVarId) :
    TacticM (MVarId × Array FVarId × Array FVarId × SideCache) := do
  let mut gCur ← dsimpDefsAt defIds g
  let mut directAdded : Array FVarId := #[]
  let mut liftAdded : Array FVarId := #[]
  for (hStx, pf, ty) in termHints do
    let (gNext, dFVs, lFVs) ← gCur.withContext do
      let hintName ← mkFreshUserName `hlog_hint
      let (fv, g1) ← (← gCur.assert hintName ty pf).intro1P
      let g1 ← dsimpDefsAt defIds g1 (some hintName)
      let findHint (gM : MVarId) (fb : FVarId) : MetaM FVarId :=
        gM.withContext do return (((← getLCtx).findFromUserName? hintName).map (·.fvarId)).getD fb
      let fv ← findHint g1 fv
      let tyPre ← g1.withContext do instantiateMVars (← fv.getType)
      let g1 ← if hasCast tyPre then
        pure ((← runSingleMeta g1
          (← `(tactic| try push_cast at $(mkIdent hintName):ident))).getD g1)
      else pure g1
      let fv ← findHint g1 fv
      let ty1 ← g1.withContext do instantiateMVars (← fv.getType)
      let mut gTmp := g1
      let mut outDirect : Array FVarId := #[]
      let mut outLift : Array FVarId := #[]
      let some _ ← gTmp.withContext (parseRealRel? rc ty1)
        | throwErrorAt hStx
            "real_log: expected hint to be an equality or inequality on ℝ, got{indentExpr ty1}"
      let hasLog := hasLogConst ty1
      let mut fvMain := fv
      if hasLog then
        let (g2, fv') ← expandLogsAtFVar rc ctx factorLogs factoredRef? gTmp fv
        gTmp := g2; fvMain := fv'
      outDirect := outDirect.push fvMain
      let some (rk, l, r) ← gTmp.withContext do
          parseRealRel? rc (← instantiateMVars (← fvMain.getType))
        | throwErrorAt hStx "real_log: hint failed canonical ℝ relation check after expansion"
      let isRawLog := l.cleanupAnnotations.isAppOfArity ``Real.log 1 ||
        r.cleanupAnnotations.isAppOfArity ``Real.log 1
      let mut didLift := false
      if !hasTopLog ty1 || liftLogHints || (rk == .eq && !isRawLog) then
        let logPf? ← gTmp.withContext do
          let scStep ← buildSideCache rc
          let ltZ := mkApp3 (mkConst ``LT.lt zeroLs) realExpr (← canonLT rc) (← mkRealZero rc)
          match rk with
          | .eq =>
            let rPos? ← if let some hl ← provePos rc scStep l then
              pure (some (← mkEqMP (← mkCongrArg ltZ (mkFVar fvMain)) hl)) else pure none
            return some (← mkAppM ``congrArg #[mkConst ``Real.log, mkFVar fvMain], rPos?)
          | .le | .lt =>
            let some hl ← provePos rc scStep l | return none
            let logNm := if rk == .le then ``Real.log_le_log else ``Real.log_lt_log
            let posNm := if rk == .le then ``lt_of_lt_of_le else ``lt_trans
            let rPos ← mkPreorder3 rc posNm (← mkRealZero rc) l r hl (mkFVar fvMain)
            return some (mkApp4 (mkConst logNm) l r hl (mkFVar fvMain), some rPos)
        if let some (logPf, rPos?) := logPf? then
          didLift := true
          if let some rPos := rPos? then
            let rPosName ← gTmp.withContext (mkFreshUserName `hlog_rpos)
            let (_, gPos) ← (← gTmp.assert rPosName
              (← gTmp.withContext (inferType rPos)) rPos).intro1P
            gTmp := gPos
          let imgName ← gTmp.withContext (mkFreshUserName `hlog_img)
          let (fvLog, g2) ← (← gTmp.assert imgName
            (← gTmp.withContext (inferType logPf)) logPf).intro1P
          let (g3, fvLog') ← expandLogsAtFVar rc ctx factorLogs factoredRef? g2 fvLog
          gTmp := g3; outDirect := outDirect.push fvLog'; outLift := outLift.push fvLog'
      if !didLift || hasLog then outLift := outLift.push fvMain
      return (gTmp, outDirect, outLift)
    gCur := gNext; directAdded := directAdded ++ dFVs; liftAdded := liftAdded ++ lFVs
  let sc ← gCur.withContext (buildSideCache rc)
  return (gCur, directAdded, liftAdded, sc)

private def getFVarNames (g : MVarId) (fvs : Array FVarId) : MetaM (Array Name) :=
  g.withContext do
    let lctx ← getLCtx
    return fvs.filterMap fun fv => (lctx.find? fv).map (·.userName)

private def resolveFVarNames (g : MVarId) (names : Array Name) : MetaM (Array FVarId) :=
  g.withContext do
    let lctx ← getLCtx
    return names.filterMap fun n => (lctx.findFromUserName? n).map (·.fvarId)

private def tryTacticAtNames (pred : Expr → Bool) (mkGoalTac? : Option (MetaM (TSyntax `tactic)))
    (mkHypTac : Ident → MetaM (TSyntax `tactic)) (g : MVarId) (names : Array Name) :
    MetaM MVarId := do
  let mut gCur := g
  if let some mkGoalTac := mkGoalTac? then
    if ← gCur.withContext do return pred (← instantiateMVars (← gCur.getType)) then
      gCur := (← runSingleMeta gCur (← mkGoalTac)).getD gCur
  for n in names do
    let need ← gCur.withContext do
      return ((← getLCtx).findFromUserName? n).any fun d => pred d.type
    if need then gCur := (← runSingleMeta gCur (← mkHypTac (mkIdent n))).getD gCur
  return gCur

private def tryPushCastAt := tryTacticAtNames hasCast (some `(tactic| try push_cast))
  (fun n => `(tactic| try push_cast at $n:ident))
private def tryFieldSimpHyps := tryTacticAtNames hasDivInv none
  (fun n => `(tactic| try field_simp at $n:ident))

/-- Run `ring_nf` at the goal and named hints, returning `(g', changed)` so callers skip redundant
solvers when `ring_nf` was a no-op. -/
private def tryRingNfAt (g : MVarId) (names : Array Name) : MetaM (MVarId × Bool) := do
  let mut gCur := g
  let mut changed := false
  let ty0 ← gCur.withContext do instantiateMVars (← gCur.getType)
  if let some g1 ← runSingleMeta gCur (← `(tactic| try ring_nf)) then
    if (← g1.withContext do instantiateMVars (← g1.getType)) != ty0 then
      gCur := g1; changed := true
  let getHypTy? (gM : MVarId) (n : Name) : MetaM (Option Expr) :=
    gM.withContext do
      match (← getLCtx).findFromUserName? n with
      | some d => pure (some (← instantiateMVars d.type))
      | none => pure none
  for n in names do
    if let some tyH0 ← getHypTy? gCur n then
      if let some g1 ← runSingleMeta gCur (← `(tactic| try ring_nf at $(mkIdent n):ident)) then
        if (← getHypTy? g1 n) != some tyH0 then
          gCur := g1; changed := true
  return (gCur, changed)

private def anyInGoalAndNames (pred : Expr → Bool) (g : MVarId) (names : Array Name) :
    MetaM Bool :=
  g.withContext do
    if pred (← instantiateMVars (← g.getType)) then return true
    for n in names do
      if let some d := (← getLCtx).findFromUserName? n then
        if pred (← instantiateMVars d.type) then return true
    return false

private def closeAfterFieldSimp (g : MVarId) (rk : RelKind) (added : Array FVarId)
    (names : Array Name) (nlin : Bool) : MetaM Bool :=
  tryMeta do
    let addedNames ← getFVarNames g added
    let g1 ← tryFieldSimpHyps g names
    let some rem ← runMetaTactic g1 (← `(tactic| try field_simp)) | return false
    for sub in rem do
      if rk == .eq && !nlin then
        if ← closesRingDirect sub then continue
      let addedSub ← resolveFVarNames sub addedNames
      if !(← closesLinarithFast sub addedSub nlin) then return false
    return true

private def tryCloseFast (rk : RelKind) (added : Array FVarId) (names : Array Name)
    (g : MVarId) (skipSmall : Bool := false) : MetaM Bool := do
  if rk == .eq then
    if ← closesRingDirect g then return true
  if ← closesLinarithFast g added false none true skipSmall then return true
  if ← anyInGoalAndNames hasSymbolicDivInv g names then
    if ← closeAfterFieldSimp g rk added names false then return true
  return false

/-- Extract coefficient `c` such that `e = c * logB` structurally, without invoking `nlinarith`. -/
private partial def extractLogCoeff (rc : RealCache) (logB : Expr) (e : Expr) :
    MetaM (Option Expr) :=
  (go e).run' {}
where
  go (e : Expr) : StateRefT (Std.HashMap Expr (Option Expr)) MetaM (Option Expr) := do
    let t := e.cleanupAnnotations
    if let some r := (← get).get? t then return r
    let res ← goCore t
    modify (·.insert t res)
    return res
  goCore (t : Expr) : StateRefT (Std.HashMap Expr (Option Expr)) MetaM (Option Expr) := do
    if t == logB then return some (← mkRealOne rc)
    if !hasLogConst t then
      if (← canonRealNatLit? rc t) == some 0 then return some (← mkRealZero rc)
      return none
    if t.isAppOfArity ``HAdd.hAdd 6 then
      if ← isCanonRealBin rc t ``HAdd then
        let some ca ← go (t.getArg! 4) | return none
        let some cb ← go (t.getArg! 5) | return none
        return some (← mkRealHAdd rc ca cb)
    if t.isAppOfArity ``HSub.hSub 6 then
      if ← isCanonRealBin rc t ``HSub then
        let some ca ← go (t.getArg! 4) | return none
        let some cb ← go (t.getArg! 5) | return none
        return some (← mkRealHSub rc ca cb)
    if t.isAppOfArity ``Neg.neg 3 then
      if ← isCanonRealUnary rc t ``Neg then
        let some ca ← go (t.getArg! 2) | return none
        return some (← mkRealNeg rc ca)
    if t.isAppOfArity ``HMul.hMul 6 then
      if ← isCanonRealBin rc t ``HMul then
        let a := t.getArg! 4; let b := t.getArg! 5
        if !hasLogConst a then
          if b.cleanupAnnotations == logB then return some a
          if let some cb ← go b then return some (← mkRealHMul rc a cb)
        else if !hasLogConst b then
          if a.cleanupAnnotations == logB then return some b
          if let some ca ← go a then return some (← mkRealHMul rc ca b)
    if t.isAppOfArity ``HDiv.hDiv 6 then
      if ← isCanonRealBin rc t ``HDiv then
        let a := t.getArg! 4; let b := t.getArg! 5
        if !hasLogConst b then
          if let some ca ← go a then return some (← mkRealHDiv rc ca b)
    return none

/-- Prove `a = b` via `rfl` if syntactically equal, else `Ring.proveEq`. -/
private def proveRealEqRing? (a b : Expr) : MetaM (Option Expr) := do
  if a == b then return some (← mkEqRefl a)
  let eqTy ← mkEq a b
  let m ← mkFreshExprSyntheticOpaqueMVar eqTy
  if ← closesRingDirect m.mvarId! then return ← checkProofType m eqTy
  return none

/-- Fast single-log-base reduction: turn `cL * log b ≤ cR * log b` into linear `cL ≤ cR` when
`0 ≤ log b` (or `<` when `0 < log b`), avoiding `nlinarith` completely. -/
private def tryCancelCommonLog? (rc : RealCache) (sc : SideCache) (rk : RelKind)
    (added : Array FVarId) (g : MVarId) : MetaM Bool := do
  if rk == .eq then return false
  tryMeta <| g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let some (rk', lhs, rhs) ← parseRealRel? rc ty | return false
    if rk' != rk then return false
    let bases ← collectLogBases ty
    if bases.size != 1 then return false
    let b := bases[0]!
    let logB := mkApp (mkConst ``Real.log) b
    let some cL ← extractLogCoeff rc logB lhs | return false
    let some cR ← extractLogCoeff rc logB rhs | return false
    let zE ← mkRealZero rc; let oE ← mkRealOne rc
    let ltI ← canonLT rc; let leI ← canonLE rc
    let mut hPos? : Option Expr := none
    let mut hNonneg? : Option Expr := none
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let dt := (← instantiateMVars d.type).cleanupAnnotations
      if dt.isAppOfArity ``LT.lt 4 && dt.getArg! 0 == realExpr && dt.getArg! 3 == logB then
        if ← isSameInst (dt.getArg! 1) ltI then
          if (← canonRealNatLit? rc (dt.getArg! 2)) == some 0 then
            hPos? := some d.toExpr; break
      if dt.isAppOfArity ``LE.le 4 && dt.getArg! 0 == realExpr && dt.getArg! 3 == logB then
        if ← isSameInst (dt.getArg! 1) leI then
          if (← canonRealNatLit? rc (dt.getArg! 2)) == some 0 then
            hNonneg? := some d.toExpr
    if hPos?.isNone then
      if let some hGt ← proveGtOneStruct? rc sc b then
        if let some hGt' ← checkProofType hGt (← mkRealLT rc oE b) then
          hPos? := some (mkApp2 (mkConst ``Real.log_pos) b hGt')
    if rk == .lt && hPos?.isNone then return false
    if rk == .le && hPos?.isNone && hNonneg?.isNone then
      if let some hGe ← proveGeOneStruct? rc sc b then
        if let some hGe' ← checkProofType hGe (← mkRealLE rc oE b) then
          hNonneg? := some (mkApp2 (mkConst ``Real.log_nonneg) b hGe')
      if hNonneg?.isNone then return false
    let coeffTy ← if rk == .le then mkRealLE rc cL cR else mkRealLT rc cL cR
    let mCoeff ← mkFreshExprSyntheticOpaqueMVar coeffTy
    let coeffClosed ← (do
      if ← closesLinarithFast mCoeff.mvarId! added false then return true
      if hasDivInv coeffTy then
        if ← closeAfterFieldSimp mCoeff.mvarId! rk added #[] false then return true
      return false)
    if !coeffClosed then return false
    let cLlog ← mkRealHMul rc cL logB
    let cRlog ← mkRealHMul rc cR logB
    let some hEqL ← proveRealEqRing? lhs cLlog | return false
    let some hEqR ← proveRealEqRing? cRlog rhs | return false
    let mulI ← canonRealClass rc ``Mul
    let zeroI ← canonRealClass rc ``Zero
    let prI ← canonPreorder rc
    let hMid ← if rk == .le then do
        let hNn ← match hNonneg?, hPos? with
          | some h, _ => pure h
          | none, some hp => mkPreorder2 rc ``le_of_lt zE logB hp
          | none, none => return false
        pure (mkApp10 (mkConst ``mul_le_mul_of_nonneg_right zeroLs)
          realExpr mulI zeroI prI logB cL cR (← canonRealClass rc ``MulPosMono) mCoeff hNn)
      else do
        let some hp := hPos? | return false
        pure (mkApp10 (mkConst ``mul_lt_mul_of_pos_right zeroLs)
          realExpr mulI zeroI prI logB cL cR (← canonRealClass rc ``MulPosStrictMono) mCoeff hp)
    let hFull := if rk == .le then
        let h1 := mkApp7 (mkConst ``le_of_eq_of_le zeroLs) realExpr lhs cLlog cRlog leI hEqL hMid
        mkApp7 (mkConst ``le_of_le_of_eq zeroLs) realExpr lhs cRlog rhs leI h1 hEqR
      else
        let h1 := mkApp7 (mkConst ``lt_of_eq_of_lt zeroLs) realExpr lhs cLlog cRlog ltI hEqL hMid
        mkApp7 (mkConst ``lt_of_lt_of_eq zeroLs) realExpr lhs cRlog rhs ltI h1 hEqR
    assignChecked g hFull

private def tryCloseNlin (rc : RealCache) (sc : SideCache) (rk : RelKind)
    (added : Array FVarId) (names : Array Name) (g : MVarId) : MetaM Bool := do
  -- 1. Single-log-base linear reduction (`cL * log b ≤ cR * log b` -> `cL ≤ cR` via `linarith`).
  if ← tryCancelCommonLog? rc sc rk added g then return true
  -- 2. Small tiered `nlinarith` (`must`, then `subset`).
  let tiers ← collectHypTiers g added
  if ← trySmallTiers g tiers true then return true
  -- 3. Clear symbolic divisions with `field_simp` before expensive `ring_nf`/full `nlinarith`.
  let hasSymDiv ← anyInGoalAndNames hasSymbolicDivInv g names
  if hasSymDiv then
    if ← closeAfterFieldSimp g rk added names true then return true
  -- 4. `ring_nf` + tiered `nlinarith` (only when `ring_nf` changed the goal or a hint).
  let sR ← saveState
  let (gR, ringChanged) ← tryRingNfAt g names
  let mut tR? : Option HypTiers := none
  if ringChanged then
    let addedR ← resolveFVarNames gR (← getFVarNames g added)
    let tR ← collectHypTiers gR addedR
    tR? := some tR
    if ← trySmallTiers gR tR true then return true
    if tR.hasOneHopNew then
      if ← runLinarithDirect gR true tR.oneHop true then return true
  -- 5. Larger context fallbacks (`oneHop` on `g`, then full on changed `gR` and `g`).
  if tiers.hasOneHopNew then
    let sH ← saveState
    sR.restore
    if ← runLinarithDirect g true tiers.oneHop true then return true
    sH.restore
  if let some tR := tR? then
    if tR.droppedAfterOneHop then
      if ← runLinarithDirect gR false [] true then return true
  sR.restore
  if tiers.droppedAfterOneHop then
    if ← runLinarithDirect g false [] true then return true
  -- 6. Numeric-denominator `field_simp` fallback (symbolic denominators were handled in step 3).
  if !hasSymDiv then
    if ← anyInGoalAndNames hasDivInv g names then
      if ← closeAfterFieldSimp g rk added names false then return true
      if ← closeAfterFieldSimp g rk added names true then return true
  return false

private def finishPrepared (rc : RealCache) (sc : SideCache) (ctx : Simp.Context)
    (factorLogs : Bool) (factoredRef? : Option (IO.Ref Bool)) (added : Array FVarId) (g : MVarId) :
    TacticM (MVarId × SideCache × Array FVarId × Array Name × Bool) := do
  let g1 ← expandLogsAtTarget rc sc ctx factorLogs factoredRef? g
  let names ← getFVarNames g1 added
  let comp ← anyInGoalAndNames hasCompositeLogLit g1 names
  let g2 ← tryPushCastAt g1 names
  if g2 != g1 then
    let sc2 ← g2.withContext (buildSideCache rc)
    let added2 ← resolveFVarNames g2 names
    return (g2, sc2, added2, names, comp)
  return (g2, sc, added, names, comp)

private def pushCastGoal (g : MVarId) : MetaM MVarId := do
  if ← g.withContext do return hasCast (← instantiateMVars (← g.getType)) then
    return (← runSingleMeta g (← `(tactic| try push_cast))).getD g
  return g

private def prepareLift? (rc : RealCache) (sc : SideCache) (ctx : Simp.Context)
    (factorLogs : Bool) (factoredRef? : Option (IO.Ref Bool)) (added : Array FVarId) (g0 : MVarId) :
    TacticM (Option (RelKind × MVarId × SideCache × Array FVarId × Array Name × Bool)) := do
  let g0 ← pushCastGoal g0
  let some (rk', l, r) ← g0.withContext do parseRealRel? rc (← instantiateMVars (← g0.getType))
    | return none
  if l.cleanupAnnotations.isAppOfArity ``Real.log 1 ||
      r.cleanupAnnotations.isAppOfArity ``Real.log 1 then return none
  let some hl ← g0.withContext (provePos rc sc l) | return none
  let some hr ← g0.withContext (provePos rc sc r) | return none
  let some gLog ← g0.withContext do
    let logL := mkApp (mkConst ``Real.log) l; let logR := mkApp (mkConst ``Real.log) r
    let (bridgePf, logTy) ← match rk' with
      | .eq => pure (mkApp4 (mkConst ``Real.log_injOn_pos) l hl r hr, ← mkEq logL logR)
      | .le =>
        let iff := mkApp4 (mkConst ``Real.log_le_log_iff) l r hl hr
        let ltTy ← mkRealLE rc logL logR
        pure (mkApp3 (mkConst ``Iff.mp) ltTy (← mkRealLE rc l r) iff, ltTy)
      | .lt =>
        let iff := mkApp4 (mkConst ``Real.log_lt_log_iff) l r hl hr
        let ltTy ← mkRealLT rc logL logR
        pure (mkApp3 (mkConst ``Iff.mp) ltTy (← mkRealLT rc l r) iff, ltTy)
    let mLog ← mkFreshExprSyntheticOpaqueMVar logTy
    if !(← assignChecked g0 (mkApp bridgePf mLog) (allowMVar := true)) then return none
    return some mLog.mvarId!
    | return none
  let (g2, sc2, added2, names, comp) ←
    finishPrepared rc sc ctx factorLogs factoredRef? added gLog
  return some (rk', g2, sc2, added2, names, comp)

private def trySolveWith (rc : RealCache) (ctx : Simp.Context) (factorLogs allowNlin : Bool)
    (factoredRef? : Option (IO.Ref Bool)) (defIds : Array Ident)
    (termHints : Array (TSyntax `term × Expr × Expr)) (g : MVarId) :
    TacticM (Bool × Bool) := do
  let gTy0 ← g.withContext do instantiateMVars (← g.getType)
  let liftLogHints := hasNestedLog gTy0 || (hasLogConst gTy0 && !hasTopLog gTy0)
  let (g0, directAdded, liftAdded, sc) ←
    processHints rc ctx factorLogs liftLogHints factoredRef? defIds termHints g
  let g0Ty ← g0.withContext do instantiateMVars (← g0.getType)
  let some (rk, l0, r0) ← g0.withContext (parseRealRel? rc g0Ty) | return (false, false)
  let isLogSide (e : Expr) := e.cleanupAnnotations.isAppOfArity ``Real.log 1
  let tryDirect := hasTopLog g0Ty && (isLogSide l0 || isLogSide r0 || !hasOuterMulOp g0Ty)
  let runPrepared (rkP : RelKind) (g2 : MVarId) (sc2 : SideCache) (added : Array FVarId)
      (names : Array Name) (comp : Bool) : TacticM Bool := do
    if rkP == .eq then
      if ← tryCloseFast rkP added names g2 then return true
    else
      if ← closesLinarithFast g2 added false none false then return true
    let (g3, sc3, signFVs) ← if rkP != .eq then addLogSignFacts rc sc2 g2 added false
      else pure (g2, sc2, #[])
    let added3 := added ++ signFVs
    if rkP != .eq then
      if ← tryCloseFast rkP added3 names g3 (skipSmall := signFVs.isEmpty) then return true
    if allowNlin || (!factorLogs && !comp) then
      if ← tryCloseNlin rc sc3 rkP added3 names g3 then return true
    if rkP != .eq then
      let (g4, sc4, extraSigns) ← addLogSignFacts rc sc3 g3 added3 true
      if !extraSigns.isEmpty then
        let added4 := added3 ++ extraSigns
        if ← tryCloseFast rkP added4 names g4 then return true
        if allowNlin || (!factorLogs && !comp) then
          return ← tryCloseNlin rc sc4 rkP added4 names g4
    return false
  let s ← saveState
  if tryDirect then
    let (g2, sc2, added2, names, comp) ←
      finishPrepared rc sc ctx factorLogs factoredRef? directAdded (← pushCastGoal g0)
    if ← runPrepared rk g2 sc2 added2 names comp then return (true, comp)
    s.restore; return (false, comp)
  else
    match ← prepareLift? rc sc ctx factorLogs factoredRef? liftAdded g0 with
    | none => s.restore; return (false, false)
    | some (rk', g2, sc2, added2, names, comp) =>
      if ← runPrepared rk' g2 sc2 added2 names comp then return (true, comp)
      s.restore; return (false, comp)

private def clearMVarPropHyps (g : MVarId) : MetaM MVarId := do
  let toClear ← g.withContext do
    let mut acc : Array FVarId := #[]
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail then continue
      let ty ← instantiateMVars ldecl.type
      if ty.hasExprMVar then
        if ← isProp ty then acc := acc.push ldecl.fvarId
    return acc
  let mut gCur := g
  for fv in toClear.reverse do
    if let some g' ← (try return some (← gCur.clear fv) catch _ => return none) then gCur := g'
  return gCur

/-- `real_log` / `real_log [h₁, ...]` closes `=`, `≤`, and `<` goals on `ℝ` involving `Real.log`,
`Real.exp`, `Real.rpow`, `Real.sqrt`, powers, products, and quotients by lifting positive relations
and hints into log-space, expanding logarithms while discharging positivity side conditions, and
closing the resulting linear/polynomial real relation. -/
syntax (name := realLog) "real_log" (" [" term,* "]")? : tactic

@[inherit_doc realLog]
elab_rules : tactic
  | `(tactic| real_log $[ [ $[$hs:term],* ] ]?) => withMainContext do
    let rc : RealCache ← IO.mkRef {}
    let goal ← getMainGoal
    let gTy ← instantiateMVars (← goal.getType)
    if gTy.hasExprMVar then
      throwError "real_log: goal contains unresolved metavariables"
    let some _ ← parseRealRel? rc gTy
      | throwError "real_log: expected an equality or inequality on ℝ, got{indentExpr gTy}"
    let (defIds, termHints) ← elaborateHints (hs.getD #[]) goal
    let pf? ← withNewMCtxDepth do
      let m0 ← mkFreshExprSyntheticOpaqueMVar gTy
      let gIso ← clearMVarPropHyps m0.mvarId!
      let logCtx ← gIso.withContext mkLogSimpCtx
      let ambientComp ← lctxHasAmbientCompositeLog gIso
      let s0 ← saveState
      let ok ← if !ambientComp then do
        let factoredRef ← IO.mkRef false
        let (ok1, _) ← trySolveWith rc logCtx true true (some factoredRef) defIds termHints gIso
        if ok1 then pure true
        else if ← factoredRef.get then
          s0.restore
          pure (← trySolveWith rc logCtx false true none defIds termHints gIso).1
        else pure false
      else do
        let (ok1, sawComp) ← trySolveWith rc logCtx false false none defIds termHints gIso
        if ok1 then pure true
        else if sawComp then
          s0.restore
          pure (← trySolveWith rc logCtx true true none defIds termHints gIso).1
        else pure false
      if !ok then return none
      checkProofType m0 gTy
    match pf? with
    | some pf =>
      if !(← assignChecked goal pf) then throwError "real_log: internal proof type mismatch"
      replaceMainGoal []
    | none =>
      throwError "real_log: could not close goal as a positive multiplicative or log relation on ℝ"

end

end Cslib.Tactic.RealLog
