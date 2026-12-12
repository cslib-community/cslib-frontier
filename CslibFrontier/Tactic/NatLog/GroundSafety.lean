/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public meta import Mathlib.Data.Nat.Log
public meta import Mathlib.Data.Nat.Size
public meta import Lean.Elab.Tactic.Omega

/-!
# Ground-expression overflow and transparency guards for `nat_log`

Prevents `nat_log` from forcing Lean's kernel or `omega` to evaluate huge ground natural-number
expressions (such as `2 ^ 1000000` hidden behind `let` bindings or reducible definitions), and
provides guarded definitional-equality checks (`defEq`, `instEq`) for `CslibFrontier.Tactic.NatLog`.
-/

public meta section

namespace Cslib.Tactic.NatLog

open Lean Meta Elab Tactic

/-- Maximum ground natural number value evaluated eagerly by `nat_log`. -/
def groundCap : ℕ := 700000

/-- Maximum bit-width / AST-node count allowed for compound ground arithmetic. -/
private def compoundBitCap : ℕ := 4096

/-- Extract a raw natural-number literal without running `isDefEq`. -/
def natLitRaw? (e : Expr) : Option ℕ :=
  match e.consumeMData with
  | .lit (.natVal n) => some n
  | e => if e.isAppOfArity ``OfNat.ofNat 3 then e.getAppArgs[1]!.rawNatLit?
    else if e.isAppOfArity ``Zero.zero 2 then some 0
    else if e.isAppOfArity ``One.one 2 then some 1 else none

/-- Compute `a ^ b` returning `none` if the result exceeds `groundCap`. -/
private def powBounded (a b : ℕ) : Option ℕ := Id.run do
  if a ≤ 1 then return some (if a == 0 && b == 0 then 1 else a)
  let mut acc := 1
  for _ in [:b] do
    acc := acc * a
    if acc > groundCap then return none
  return some acc

/-- Extract the two operands of a recognized binary `Nat` arithmetic or shift application. -/
private def exactBinArgs? (nm : Name) (args : Array Expr) : Option (Expr × Expr) :=
  if args.size == 6 && (nm == ``HAdd.hAdd || nm == ``HSub.hSub || nm == ``HMul.hMul ||
      nm == ``HDiv.hDiv || nm == ``HPow.hPow || nm == ``HShiftLeft.hShiftLeft ||
      nm == ``HShiftRight.hShiftRight) then some (args[4]!, args[5]!)
  else if args.size == 4 &&
      (nm == ``ShiftLeft.shiftLeft || nm == ``ShiftRight.shiftRight) then
    some (args[2]!, args[3]!)
  else if args.size == 2 && (nm == ``Nat.add || nm == ``Nat.sub || nm == ``Nat.mul ||
      nm == ``Nat.div || nm == ``Nat.pow || nm == ``Nat.shiftLeft || nm == ``Nat.shiftRight) then
    some (args[0]!, args[1]!)
  else none

/-- Abstract size and groundness classification of a `ℕ` expression. -/
inductive GroundStat
  /-- Contains an open (non-`let`) free variable. -/
  | nonGround (nodes : ℕ)
  /-- Ground expression bounded in bit-width and optional concrete value. -/
  | bounded (val? : Option ℕ) (bits nodes : ℕ)
  /-- Ground expression whose concrete value is not statically known. -/
  | unknownGround (bits nodes : ℕ)
  /-- Exceeded bit-width, node, or recursion fuel budget. -/
  | overflow

/-- AST node count tracked by a `GroundStat` value. -/
private def GroundStat.nodes : GroundStat → ℕ
  | .nonGround n | .bounded _ _ n | .unknownGround _ n => n
  | .overflow => compoundBitCap + 1

private def capVal (n : ℕ) : Option ℕ := if n ≤ groundCap then some n else none

/-- Short-circuiting monadic conditional returning `false` when `c` is `false`. -/
def condM (c : Bool) (m : MetaM Bool) : MetaM Bool := if c then m else pure false

/-- Memoization map caching `GroundStat` per local `let` free variable. -/
abbrev GroundMemo := Std.HashMap FVarId GroundStat

/-- Check whether `e` mentions an open (non-`let`) free variable or loose bound variable,
returning `none` if the `let`-unfolding fuel is exhausted rather than silently returning `false`. -/
private def hasOpenFVar? (e : Expr) : MetaM (Option Bool) := do
  if e.hasLooseBVars then return some true
  if !e.hasFVar then return some false
  let found ← IO.mkRef false
  let exhausted ← IO.mkRef false
  let seen ← IO.mkRef ({} : FVarIdSet)
  let rec go : ℕ → Expr → MetaM Unit
    | 0, _ => exhausted.set true
    | f + 1, e => do
      (← instantiateMVars e).forEach' fun sub => do
        if (← found.get) || (← exhausted.get) || !sub.hasFVar then return false
        if let .fvar id := sub then
          if !(← seen.get).contains id then
            seen.modify (·.insert id)
            if let some v := (← id.getDecl).value? then go f v else found.set true
          return false
        return true
  go 32 e
  if ← found.get then return some true
  if ← exhausted.get then return none
  return some false

private def skipConst (nm : Name) : Bool :=
  nm == ``Nat || nm == ``LE.le || nm == ``LT.lt || nm == ``OfNat.ofNat || nm == ``Nat.log ||
    nm == ``Nat.clog || nm == ``Nat.size || nm == ``Nat.log2 || nm == ``HPow.hPow ||
    nm == ``HAdd.hAdd || nm == ``HMul.hMul || nm == ``HSub.hSub || nm == ``HDiv.hDiv ||
    nm == ``instLENat || nm == ``instLTNat || nm == ``instOfNatNat || nm == ``instHPow ||
    nm == ``instPowNat || nm == ``instNatPowNat || nm == ``instHAdd || nm == ``instAddNat ||
    nm == ``instHMul || nm == ``instMulNat

private def isNatLikeTy (ty : Expr) : MetaM Bool :=
  let rec go : ℕ → Expr → MetaM Bool
    | 0, _ => return true
    | f + 1, ty => do
      let ty := (← instantiateMVars ty).consumeMData
      if ty.isConstOf ``Nat || ty.isConstOf ``Int then return true
      if let .letE _ _ v b _ := ty then return ← go f (b.instantiate1 v)
      let fn := ty.getAppFn; let args := ty.getAppArgs
      if let .lam .. := fn then
        if !args.isEmpty then return ← go f (fn.beta args)
      if let .fvar id := fn then
        if let some v := (← id.getDecl).value? then
          return ← go f (if args.isEmpty then v else v.beta args)
      if let .const nm _ := fn then
        if ← condM (!skipConst nm) (isReducible nm) then
          if let some v := ((← getEnv).find? nm).bind ConstantInfo.value? then
            return ← go f (if args.isEmpty then v else v.beta args)
      return false
  go 16 ty

/-- Classify `e`'s groundness and bit-width using shared `fvarMemo`. -/
private def groundStatWith (fvarMemo : IO.Ref GroundMemo) (e : Expr) : MetaM GroundStat := do
  let budget ← IO.mkRef (512 : ℕ)
  let rec go : ℕ → Expr → MetaM GroundStat
    | 0, _ => return .overflow
    | f + 1, e => do
      let rem ← budget.get
      if rem == 0 then return .overflow
      budget.set (rem - 1)
      let e := (← instantiateMVars e).consumeMData
      if let .fvar id := e then
        if let some st := (← fvarMemo.get)[id]? then return st
        let st ← match (← id.getDecl).value? with | some v => go f v | none => pure (.nonGround 1)
        fvarMemo.modify (·.insert id st)
        return st
      if let .letE _ _ v b _ := e then return ← go f (b.instantiate1 v)
      if let some n := natLitRaw? e then
        return .bounded (capVal n) (if n ≤ 2 then 1 else n.log2 + 1) 1
      let fn := e.getAppFn; let args := e.getAppArgs
      if let .const nm _ := fn then
        if ← condM (args.isEmpty && !skipConst nm) (isReducible nm) then
          if let some v := ((← getEnv).find? nm).bind ConstantInfo.value? then
            if !v.isLambda && !v.isForall then return ← go f v
        if nm == ``Nat.succ && args.size == 1 then
          return match ← go f args[0]! with
            | .overflow => .overflow
            | .nonGround n => if n < compoundBitCap then .nonGround (n + 1) else .overflow
            | .unknownGround ba n =>
              if ba < groundCap && n < compoundBitCap then .unknownGround (ba + 1) (n + 1)
              else .overflow
            | .bounded va? ba n =>
              if ba < groundCap && n < compoundBitCap then
                .bounded (va?.bind fun a => capVal (a + 1)) (ba + 1) (n + 1)
              else .overflow
        if (nm == ``Nat.log || nm == ``Nat.clog) && args.size == 2 then
          let sa ← go f args[0]!; let sb ← go f args[1]!
          let nd := sa.nodes + sb.nodes + 1
          if nd > compoundBitCap then return .overflow
          return match sa, sb with
            | .overflow, _ | _, .overflow => .overflow
            | .nonGround _, _ | _, .nonGround _ => .nonGround nd
            | .bounded _ _ _, .bounded _ bx _ => .bounded (capVal (bx + 1)) ((bx + 1).log2 + 1) nd
            | _, _ => .unknownGround 1024 nd
        if (nm == ``Nat.size || nm == ``Nat.log2) && args.size == 1 then
          let sa ← go f args[0]!
          if sa.nodes ≥ compoundBitCap then return .overflow
          return match sa with
            | .overflow => .overflow
            | .nonGround n => .nonGround (n + 1)
            | .bounded _ bx n => .bounded (capVal (bx + 1)) ((bx + 1).log2 + 1) (n + 1)
            | .unknownGround _ n => .unknownGround 1024 (n + 1)
        if let some (a, b) := exactBinArgs? nm args then
          let sa ← go f a; let sb ← go f b
          let nd := sa.nodes + sb.nodes + 1
          if nd > compoundBitCap then return .overflow
          let map2 (va? vb? : Option ℕ) (op : ℕ → ℕ → Option ℕ) :=
            va?.bind fun x => vb?.bind (op x)
          let both (k : Option ℕ → ℕ → Option ℕ → ℕ → Bool → GroundStat) :=
            match sa, sb with
            | .overflow, _ | _, .overflow => .overflow
            | .bounded va? ba _, .bounded vb? bb _ => k va? ba vb? bb false
            | .bounded _ ba _, .unknownGround bb _ | .unknownGround ba _, .bounded _ bb _
            | .unknownGround ba _, .unknownGround bb _ => k none ba none bb true
            | _, _ => .nonGround nd
          let expOp (k : Option ℕ → ℕ → ℕ → Bool → GroundStat) :=
            match sa, sb with
            | .overflow, _ | _, .overflow | _, .bounded none _ _ | _, .unknownGround _ _ =>
              .overflow
            | .bounded va? ba _, .bounded (some ev) _ _ => k va? ba ev false
            | .unknownGround ba _, .bounded (some ev) _ _ => k none ba ev true
            | _, _ => .nonGround nd
          let mk (unk : Bool) (v? : Option ℕ) (bits : ℕ) :=
            if unk then .unknownGround bits nd else .bounded v? bits nd
          if nm == ``HAdd.hAdd || nm == ``Nat.add then
            return both fun va? ba vb? bb unk =>
              if max ba bb < groundCap then mk unk (map2 va? vb? fun x y => capVal (x + y))
                (max ba bb + 1) else .overflow
          else if nm == ``HSub.hSub || nm == ``Nat.sub || nm == ``HDiv.hDiv || nm == ``Nat.div then
            return both fun va? ba _ _ unk => mk unk va? ba
          else if nm == ``HMul.hMul || nm == ``Nat.mul then
            return both fun va? ba vb? bb unk =>
              if ba + bb ≤ compoundBitCap then
                mk unk (map2 va? vb? fun x y => capVal (x * y)) (ba + bb) else .overflow
          else if nm == ``HPow.hPow || nm == ``Nat.pow then
            return expOp fun va? ba ev unk =>
              let bits := max 1 (ba * ev)
              if bits ≤ (if !unk && ba ≤ 2 then groundCap else compoundBitCap) then
                mk unk (va?.bind (powBounded · ev)) bits else .overflow
          else if nm == ``HShiftLeft.hShiftLeft || nm == ``ShiftLeft.shiftLeft ||
              nm == ``Nat.shiftLeft then
            return expOp fun va? ba sv unk =>
              if ba + sv ≤ (if !unk && ba ≤ 2 then groundCap else compoundBitCap) then
                mk unk (va?.bind fun x => (powBounded 2 sv).bind fun p => capVal (x * p)) (ba + sv)
              else .overflow
          else if nm == ``HShiftRight.hShiftRight || nm == ``ShiftRight.shiftRight ||
              nm == ``Nat.shiftRight then
            return expOp fun va? ba _ unk => mk unk va? ba
      match ← hasOpenFVar? e with
      | some true => return .nonGround 1
      | some false => return .unknownGround 1024 1
      | none => return .overflow
  go 128 e

/-- Classify `e`'s groundness and bit-width with a fresh memo table. -/
def groundStat? (e : Expr) : MetaM GroundStat := do
  groundStatWith (← IO.mkRef ({} : GroundMemo)) e

private def mayNeedUnsafeCheck (hasLet : Bool) (e : Expr) : Bool :=
  (e.find? fun sub => match sub with
    | .fvar _ => hasLet
    | .letE .. | .mvar _ => true
    | .const nm _ => !skipConst nm || nm == ``HPow.hPow || nm == ``Nat.pow ||
        nm == ``HMul.hMul || nm == ``Nat.mul || nm == ``HShiftLeft.hShiftLeft ||
        nm == ``ShiftLeft.shiftLeft || nm == ``Nat.shiftLeft ||
        nm == ``HShiftRight.hShiftRight || nm == ``ShiftRight.shiftRight ||
        nm == ``Nat.shiftRight
    | _ => false).isSome

/-- Return `true` if `e` contains a ground `Nat` arithmetic subterm that could overflow or stall
reduction if evaluated. -/
def hasUnsafeGroundNat (e : Expr) (seenInit : FVarIdSet := {})
    (fvarMemo? : Option (IO.Ref GroundMemo) := none) : MetaM Bool := do
  let hasLet := (← getLCtx).decls.any fun d? => d?.any (·.value?.isSome)
  if !mayNeedUnsafeCheck hasLet e then return false
  let bad ← IO.mkRef false; let seen ← IO.mkRef seenInit; let seenConst ← IO.mkRef ({} : NameSet)
  let fvarMemo ← fvarMemo?.getDM (IO.mkRef ({} : GroundMemo))
  let rec visit : ℕ → Expr → MetaM Unit
    | 0, _ => bad.set true
    | f + 1, e => do
      (← instantiateMVars e).forEach' fun sub => do
        if ← bad.get then return false
        let sub := sub.consumeMData
        if let .fvar id := sub then
          if ← condM hasLet (not <$> (·.contains id) <$> seen.get) then
            seen.modify (·.insert id)
            if let some v := (← id.getDecl).value? then visit f v
          return false
        if let .letE _ _ v b _ := sub then visit f (b.instantiate1 v); return false
        if let .const nm _ := sub then
          if ← condM (!skipConst nm)
              (andM (not <$> (·.contains nm) <$> seenConst.get) (isReducible nm)) then
            seenConst.modify (·.insert nm)
            if let some v := ((← getEnv).find? nm).bind ConstantInfo.value? then
              if !v.isLambda && !v.isForall then visit f v
          return false
        if let .const nm _ := sub.getAppFn then
          let isPowOrShl := nm == ``HPow.hPow || nm == ``Nat.pow ||
            nm == ``HShiftLeft.hShiftLeft || nm == ``ShiftLeft.shiftLeft || nm == ``Nat.shiftLeft
          let isShr := nm == ``HShiftRight.hShiftRight || nm == ``ShiftRight.shiftRight ||
            nm == ``Nat.shiftRight
          let isMul := nm == ``HMul.hMul || nm == ``Nat.mul
          let isLetArith := hasLet && (nm == ``HAdd.hAdd || nm == ``Nat.add ||
            nm == ``HSub.hSub || nm == ``Nat.sub || nm == ``HDiv.hDiv || nm == ``Nat.div)
          if isPowOrShl || isShr || isMul || isLetArith then
            let args := sub.getAppArgs
            if let some (base, exp) := exactBinArgs? nm args then
              if isMul || isLetArith then
                if ← condM (hasLet || (!base.hasFVar && !exp.hasFVar))
                    (orM (pure (args.size != 6)) (isNatLikeTy args[0]!)) then
                  if let .overflow ← groundStatWith fvarMemo sub then bad.set true; return false
              else if hasLet || !exp.hasFVar then
                match ← groundStatWith fvarMemo exp with
                | .overflow | .unknownGround _ _ | .bounded none _ _ => bad.set true; return false
                | _ => pure ()
                if ← condM (isPowOrShl && (hasLet || !base.hasFVar))
                    (orM (pure (args.size != 6)) (isNatLikeTy args[0]!)) then
                  if let .overflow ← groundStatWith fvarMemo sub then bad.set true; return false
        return !(← bad.get)
  visit 32 e
  bad.get

/-- Ground-safe definitional equality check at `.reducible` transparency. -/
def defEq (a b : Expr) : MetaM Bool := do
  if a == b then return true
  if ← orM (hasUnsafeGroundNat a) (hasUnsafeGroundNat b) then return false
  withNewMCtxDepth (withTransparency .reducible (isDefEq a b))

/-- Ground-safe definitional equality check at `.instances` transparency. -/
def instEq (a b : Expr) : MetaM Bool := do
  if a == b then return true
  if ← orM (hasUnsafeGroundNat a) (hasUnsafeGroundNat b) then return false
  withNewMCtxDepth (withTransparency .instances (isDefEq a b))

end Cslib.Tactic.NatLog

end
