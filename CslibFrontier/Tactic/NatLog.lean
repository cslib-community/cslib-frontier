/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Size
public meta import Lean.Elab.Tactic.Omega

/-!
# Inequalities involving `Nat.log`, `Nat.clog`, `Nat.log2`, `Nat.size`, and `ℕ` exponentiation

Provides the `nat_log` tactic for `ℕ` inequality goals (`≤`, `<`) involving `Nat.log`, `Nat.clog`,
`Nat.log2`, `Nat.size`, and exponentiation `b ^ k`.

## Main definitions

* `nat_log`: close a `ℕ` inequality goal (`≤`, `<`) involving `Nat.log`, `Nat.clog`, `Nat.log2`,
  `Nat.size`, and `^`.
-/

public section

namespace Cslib.Tactic.NatLog

open Lean Meta Elab Tactic

private meta def natTy : Expr := mkConst ``Nat
private meta def stdAdd : Expr := mkApp2 (mkConst ``instHAdd [0]) natTy (mkConst ``instAddNat)
private meta def stdMul : Expr := mkApp2 (mkConst ``instHMul [0]) natTy (mkConst ``instMulNat)
private meta def stdSub : Expr := mkApp2 (mkConst ``instHSub [0]) natTy (mkConst ``instSubNat)
private meta def stdDiv : Expr := mkApp2 (mkConst ``instHDiv [0]) natTy (mkConst ``Nat.instDiv)
private meta def stdMod : Expr := mkApp2 (mkConst ``instHMod [0]) natTy (mkConst ``Nat.instMod)
private meta def stdPow : Expr :=
  mkApp3 (mkConst ``instHPow [0, 0]) natTy natTy
    (mkApp2 (mkConst ``instPowNat [0]) natTy (mkConst ``instNatPowNat))
private meta def stdShl : Expr :=
  mkApp2 (mkConst ``instHShiftLeftOfShiftLeft [0]) natTy (mkConst ``Nat.instShiftLeft)
private meta def stdShr : Expr :=
  mkApp2 (mkConst ``instHShiftRightOfShiftRight [0]) natTy (mkConst ``Nat.instShiftRight)
private meta def stdLe : Expr := mkConst ``instLENat
private meta def stdLt : Expr := mkConst ``instLTNat
private meta def stdMax : Expr := mkConst ``Nat.instMax
private meta def stdMin : Expr := mkConst ``instMinNat

private meta def app2 (c : Name) (a b : Expr) : MetaM Expr := mkAppM c #[a, b]
private meta def mkMVar (ty : Expr) : MetaM Expr := mkFreshExprSyntheticOpaqueMVar ty
private meta def mkBinOp (c inst a b : Expr) : Expr := mkApp6 c natTy natTy natTy inst a b
private meta def mkAdd (a b : Expr) : Expr := mkBinOp (mkConst ``HAdd.hAdd [0, 0, 0]) stdAdd a b
private meta def mkMul (a b : Expr) : Expr := mkBinOp (mkConst ``HMul.hMul [0, 0, 0]) stdMul a b
private meta def mkSub (a b : Expr) : Expr := mkBinOp (mkConst ``HSub.hSub [0, 0, 0]) stdSub a b
private meta def mkPow (b e : Expr) : Expr := mkBinOp (mkConst ``HPow.hPow [0, 0, 0]) stdPow b e
private meta def mkLe (a b : Expr) : Expr := mkApp4 (mkConst ``LE.le [0]) natTy stdLe a b
private meta def mkLt (a b : Expr) : Expr := mkApp4 (mkConst ``LT.lt [0]) natTy stdLt a b
private meta def mkMax (a b : Expr) : Expr := mkApp4 (mkConst ``Max.max [0]) natTy stdMax a b
private meta def mkLog (b x : Expr) : Expr := mkApp2 (mkConst ``Nat.log) b x
private meta def mkClog (b x : Expr) : Expr := mkApp2 (mkConst ``Nat.clog) b x
private meta def mkLeOfEqLe (heq hle : Expr) : MetaM Expr := do
  app2 ``Nat.le_trans (← mkAppM ``Nat.le_of_eq #[heq]) hle
private meta def mkLeOfLeEq (hle heq : Expr) : MetaM Expr := do
  app2 ``Nat.le_trans hle (← mkAppM ``Nat.le_of_eq #[heq])
private meta def mkLtOfLtEq (hlt heq : Expr) : MetaM Expr := do
  app2 ``Nat.lt_of_lt_of_le hlt (← mkAppM ``Nat.le_of_eq #[heq])

private meta def groundCap : ℕ := 700000
private meta def compoundBitCap : ℕ := 4096

private meta def natLitRaw? (e : Expr) : Option ℕ :=
  match e.consumeMData with
  | .lit (.natVal n) => some n
  | e => if e.isAppOfArity ``OfNat.ofNat 3 then e.getAppArgs[1]!.rawNatLit?
    else if e.isAppOfArity ``Zero.zero 2 then some 0
    else if e.isAppOfArity ``One.one 2 then some 1 else none

private meta def powBounded (a b : ℕ) : Option ℕ := Id.run do
  if a ≤ 1 then return some (if a == 0 && b == 0 then 1 else a)
  let mut acc := 1
  for _ in [:b] do
    acc := acc * a
    if acc > groundCap then return none
  return some acc

private meta def exactBinArgs? (nm : Name) (args : Array Expr) : Option (Expr × Expr) :=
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

private meta inductive GroundStat
  | nonGround (nodes : ℕ)
  | bounded (val? : Option ℕ) (bits nodes : ℕ)
  | unknownGround (bits nodes : ℕ)
  | overflow

private meta def GroundStat.nodes : GroundStat → ℕ
  | .nonGround n | .bounded _ _ n | .unknownGround _ n => n
  | .overflow => compoundBitCap + 1

private meta def capVal (n : ℕ) : Option ℕ := if n ≤ groundCap then some n else none
private meta def condM (c : Bool) (m : MetaM Bool) : MetaM Bool := if c then m else pure false
private meta abbrev GroundMemo := Std.HashMap FVarId GroundStat

private meta def hasOpenFVar (e : Expr) : MetaM Bool := do
  if e.hasLooseBVars then return true
  if !e.hasFVar then return false
  let found ← IO.mkRef false; let seen ← IO.mkRef ({} : FVarIdSet)
  let rec go : ℕ → Expr → MetaM Unit
    | 0, _ => pure ()
    | f + 1, e => do
      (← instantiateMVars e).forEach' fun sub => do
        if (← found.get) || !sub.hasFVar then return false
        if let .fvar id := sub then
          if !(← seen.get).contains id then
            seen.modify (·.insert id)
            if let some v := (← id.getDecl).value? then go f v else found.set true
          return false
        return true
  go 32 e; found.get

private meta def skipConst (nm : Name) : Bool :=
  nm == ``Nat || nm == ``LE.le || nm == ``LT.lt || nm == ``OfNat.ofNat || nm == ``Nat.log ||
    nm == ``Nat.clog || nm == ``Nat.size || nm == ``Nat.log2 || nm == ``HPow.hPow ||
    nm == ``HAdd.hAdd || nm == ``HMul.hMul || nm == ``HSub.hSub || nm == ``HDiv.hDiv ||
    nm == ``instLENat || nm == ``instLTNat || nm == ``instOfNatNat || nm == ``instHPow ||
    nm == ``instPowNat || nm == ``instNatPowNat || nm == ``instHAdd || nm == ``instAddNat ||
    nm == ``instHMul || nm == ``instMulNat

private meta def isNatLikeTy (ty : Expr) : MetaM Bool :=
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

private meta def groundStatWith (fvarMemo : IO.Ref GroundMemo) (e : Expr) : MetaM GroundStat := do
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
      return if ← hasOpenFVar e then .nonGround 1 else .unknownGround 1024 1
  go 128 e

private meta def groundStat? (e : Expr) : MetaM GroundStat := do
  groundStatWith (← IO.mkRef ({} : GroundMemo)) e

private meta def mayNeedUnsafeCheck (hasLet : Bool) (e : Expr) : Bool :=
  (e.find? fun sub => match sub with
    | .fvar _ => hasLet
    | .letE .. | .mvar _ => true
    | .const nm _ => !skipConst nm || nm == ``HPow.hPow || nm == ``Nat.pow ||
        nm == ``HMul.hMul || nm == ``Nat.mul || nm == ``HShiftLeft.hShiftLeft ||
        nm == ``ShiftLeft.shiftLeft || nm == ``Nat.shiftLeft ||
        nm == ``HShiftRight.hShiftRight || nm == ``ShiftRight.shiftRight ||
        nm == ``Nat.shiftRight
    | _ => false).isSome

private meta def hasUnsafeGroundNat (e : Expr) (seenInit : FVarIdSet := {})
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

private meta def defEq (a b : Expr) : MetaM Bool := do
  if a == b then return true
  if ← orM (hasUnsafeGroundNat a) (hasUnsafeGroundNat b) then return false
  withNewMCtxDepth (withTransparency .reducible (isDefEq a b))

private meta def instEq (a b : Expr) : MetaM Bool := do
  if a == b then return true
  if ← orM (hasUnsafeGroundNat a) (hasUnsafeGroundNat b) then return false
  withNewMCtxDepth (withTransparency .instances (isDefEq a b))

private meta def expandLet? (e : Expr) : MetaM (Option Expr) := do
  if let .fvar id := e.consumeMData then return (← id.getDecl).value?.map Expr.consumeMData
  return none

private meta def isNatTy (ty : Expr) : MetaM Bool := do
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

private meta def natVal? (e : Expr) : MetaM (Option ℕ) := do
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

private meta def parseNatIneq? (e : Expr) : MetaM (Option (Bool × Expr × Expr)) := do
  match_expr (← instantiateMVars e).consumeMData with
  | LE.le ty inst a b => if ← andM (isNatTy ty) (instEq inst stdLe) then
      return some (false, a.consumeMData, b.consumeMData) else return none
  | LT.lt ty inst a b => if ← andM (isNatTy ty) (instEq inst stdLt) then
      return some (true, a.consumeMData, b.consumeMData) else return none
  | _ => return none

private meta def matchNatBinOp? (op : Name) (stdInst e : Expr) : MetaM (Option (Expr × Expr)) := do
  let e := e.consumeMData
  if !e.isAppOfArity op 6 then return none
  let args := e.getAppArgs
  if ← andM (isNatTy args[0]!) (andM (isNatTy args[1]!)
      (andM (isNatTy args[2]!) (instEq args[3]! stdInst))) then
    return some (args[4]!.consumeMData, args[5]!.consumeMData)
  return none

private meta def parseNatPow? (e : Expr) := matchNatBinOp? ``HPow.hPow stdPow e
private meta def parseNatMul? (e : Expr) := matchNatBinOp? ``HMul.hMul stdMul e
private meta def parseNatAdd? (e : Expr) := matchNatBinOp? ``HAdd.hAdd stdAdd e
private meta def parseNatDiv? (e : Expr) := matchNatBinOp? ``HDiv.hDiv stdDiv e

private meta def isSafePowExp (e : Expr) : MetaM Bool := do
  if ← hasUnsafeGroundNat e then return false
  if let some n := natLitRaw? e then return n ≤ groundCap
  match ← groundStat? e with
  | .nonGround _ => return true
  | .bounded (some v) _ _ => return v ≤ 1024
  | _ => return false

private meta def hasExoticNatOp (e : Expr) (okInst : IO.Ref (Array Expr))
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

private meta partial def exprEq (a b : Expr) : MetaM Bool := do
  let a := a.consumeMData; let b := b.consumeMData
  if a == b then return true
  if let (some (a1, a2), some (b1, b2)) := (← parseNatPow? a, ← parseNatPow? b) then
    if ← andM (exprEq a1 b1) (exprEq a2 b2) then return true
  if let (some (a1, a2), some (b1, b2)) := (← parseNatMul? a, ← parseNatMul? b) then
    if ← andM (exprEq a1 b1) (exprEq a2 b2) then return true
  if let (some (a1, a2), some (b1, b2)) := (← parseNatAdd? a, ← parseNatAdd? b) then
    if ← andM (exprEq a1 b1) (exprEq a2 b2) then return true
  defEq a b

private meta def assignChecked (g : MVarId) (pf : Expr) : MetaM Bool := g.withContext do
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

private meta def parseLog? (e : Expr) : Option (Bool × Expr × Expr) :=
  match_expr e.consumeMData with
  | Nat.log b x => some (false, b.consumeMData, x.consumeMData)
  | Nat.clog b x => some (true, b.consumeMData, x.consumeMData)
  | _ => none

private meta def parseSize? (e : Expr) : Option Expr :=
  match_expr e.consumeMData with | Nat.size x => some x.consumeMData | _ => none

private meta def natIneqHyps : MetaM (Array (Bool × Expr × Expr × Expr)) := do
  let mut out := #[]
  for ldecl in (← getLCtx).decls.toArray.reverse do
    let some d := ldecl | continue
    if d.isImplementationDetail || d.isAuxDecl then continue
    let ty ← instantiateMVars d.type
    if !ty.hasMVar then
      if let some (isSt, l, r) ← parseNatIneq? ty then
        if !(← hasUnsafeGroundNat ty) then out := out.push (isSt, l, r, d.toExpr)
  return out

private meta def hasLog2Const (e : Expr) : Bool := (e.find? (·.isConstOf ``Nat.log2)).isSome

private meta def normalizeLog2 (g : MVarId) : TacticM MVarId := g.withContext do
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

private meta def tryTacticSilent (g : MVarId) (stx : TSyntax `tactic) : TacticM Bool := do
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

private meta def mkLitLe (a b : Expr) : MetaM Expr := do
  mkAppOptM ``Nat.le_of_ble_eq_true #[some a, some b, some (← mkEqRefl (mkConst ``Bool.true))]
private meta def mkLitLt (a b : Expr) : MetaM Expr := mkLitLe (mkAdd a (mkNatLit 1)) b

private meta def tryOmega (g : MVarId) : TacticM Bool := do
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

private meta def tryAcLe (g : MVarId) : TacticM Bool := do
  let ty ← g.withContext do instantiateMVars (← g.getType)
  let some (false, a, b) ← g.withContext (parseNatIneq? ty) | return false
  let isAC (e : Expr) : MetaM Bool :=
    orM (Option.isSome <$> parseNatAdd? e) (Option.isSome <$> parseNatMul? e)
  if !(← g.withContext (andM (isAC a) (isAC b))) then return false
  withTransparency .reducible <| tryTacticSilent g (← `(tactic| exact Nat.le_of_eq (by ac_rfl)))

private meta def proveBy? (tac : MVarId → TacticM Bool) (ty : Expr) : TacticM (Option Expr) := do
  let s ← saveState
  let mv ← mkMVar ty
  if ← tac mv.mvarId! then return some (← instantiateMVars mv)
  restoreState s
  return none

private meta def proveNat? (ty : Expr) : TacticM (Option Expr) := proveBy? tryOmega ty

private meta def proveBaseLt? (lo : ℕ) (b : Expr) : TacticM (Option Expr) := do
  if let some n ← natVal? b then
    if n > lo then return some (← mkLitLt (mkNatLit lo) b) else return none
  proveNat? (mkLt (mkNatLit lo) b)

private meta partial def provePosFast? (e : Expr) : TacticM (Option Expr) := do
  if let some n ← natVal? e then
    if n > 0 then return some (← mkLitLt (mkNatLit 0) e) else return none
  if let some (x, y) ← parseNatMul? e then
    if let (some hx, some hy) := (← provePosFast? x, ← provePosFast? y) then
      return some (← mkAppM ``Nat.mul_pos #[hx, hy])
  proveNat? (mkLt (mkNatLit 0) e)

private meta def proveNeZero? (x : Expr) : TacticM (Option Expr) := do
  if let some n ← natVal? x then
    if n > 0 then return some (← mkAppM ``Nat.succ_ne_zero #[mkNatLit (n - 1)])
  (← provePosFast? x).mapM fun hpos => mkAppM ``Nat.ne_of_gt #[hpos]

private meta def natLogVal (b n : ℕ) : ℕ :=
  let rec go (fuel acc : ℕ) : ℕ :=
    match fuel with | 0 => acc | f + 1 => if n < b ^ (acc + 1) then acc else go f (acc + 1)
  if b ≤ 1 || n == 0 then 0 else go 64 0

private meta def natClogVal (b n : ℕ) : ℕ :=
  let rec go (fuel acc : ℕ) : ℕ :=
    match fuel with | 0 => acc | f + 1 => if n ≤ b ^ acc then acc else go f (acc + 1)
  if b ≤ 1 || n ≤ 1 then 0 else go 64 0

private meta def pushUniqBy {α : Type} (eq : α → α → MetaM Bool) (arr : Array α) (x : α)
    (cap : ℕ := 12) : MetaM (Array α) := do
  if arr.size ≥ cap then return arr
  for y in arr do if ← eq y x then return arr
  return arr.push x

private meta def pairEq (p q : Expr × Expr) : MetaM Bool := andM (defEq p.1 q.1) (defEq p.2 q.2)
private meta def tripleEq (p q : Expr × Expr × Expr) : MetaM Bool :=
  andM (defEq p.1 q.1) (defEq p.2.1 q.2.1)

private meta structure Atoms where
  logs : Array (Expr × Expr × Expr) := #[]
  clogs : Array (Expr × Expr × Expr) := #[]
  sizes : Array (Expr × Expr) := #[]
  pows : Array (Expr × Expr) := #[]

private meta def collectAtomsFrom (e : Expr) (acc : Atoms) : MetaM Atoms := do
  let ref ← IO.mkRef acc
  (← instantiateMVars e).forEach fun sub => do
    if sub.hasLooseBVars || sub.hasMVar then return
    if let some (isClog, b, x) := parseLog? sub then
      let st ← ref.get
      if isClog then ref.set { st with clogs := ← pushUniqBy tripleEq st.clogs (b, x, sub) }
      else ref.set { st with logs := ← pushUniqBy tripleEq st.logs (b, x, sub) }
    else if let some x := parseSize? sub then
      let st ← ref.get
      ref.set { st with sizes := ← pushUniqBy (fun p q => defEq p.1 q.1) st.sizes (x, sub) }
    else if let some (b, k) ← parseNatPow? sub then
      let st ← ref.get
      ref.set { st with pows := ← pushUniqBy pairEq st.pows (b, k) }
  ref.get

private meta def collectAllAtoms (target : Expr) : MetaM Atoms := do
  let mut rel := collectFVars {} (← instantiateMVars target)
  let mut propTys : Array Expr := #[]
  let mut natLets : Array (FVarId × Expr × Expr) := #[]
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail || ldecl.isAuxDecl then continue
    let ty ← instantiateMVars ldecl.type
    if ← orM (pure ty.hasMVar) (hasUnsafeGroundNat ty) then continue
    if ← isProp ty then propTys := propTys.push ty; rel := collectFVars rel ty
    if let some val := ldecl.value? then
      let val ← instantiateMVars val
      if ← condM (!val.hasMVar) (andM (isNatTy ty) (not <$> hasUnsafeGroundNat val)) then
        natLets := natLets.push (ldecl.fvarId, ldecl.toExpr, val)
  for (id, _, val) in natLets.reverse do
    if rel.fvarSet.contains id then rel := collectFVars rel val
  let mut acc : Atoms := {}
  -- Prefer `let` fvar aliases (`set nu := Nat.clog 2 lam`) so `omega` matches nonlinear `nu * β`.
  for (id, e, val) in natLets do
    if rel.fvarSet.contains id then
      if let some (isClog, b, x) := parseLog? val then
        if isClog then acc := { acc with clogs := ← pushUniqBy tripleEq acc.clogs (b, x, e) }
        else acc := { acc with logs := ← pushUniqBy tripleEq acc.logs (b, x, e) }
      else if let some x := parseSize? val then
        acc := { acc with sizes := ← pushUniqBy (fun p q => defEq p.1 q.1) acc.sizes (x, e) }
  acc ← collectAtomsFrom target acc
  for ty in propTys do acc ← collectAtomsFrom ty acc
  for (id, _, val) in natLets do
    if rel.fvarSet.contains id then acc ← collectAtomsFrom val acc
  return acc

private meta def addFact (g : MVarId) (facts : IO.Ref (Array Expr)) (pf : Expr) :
    MetaM MVarId := do
  let ty ← instantiateMVars (← inferType pf)
  if ty.hasMVar then return g
  if ← hasExoticNatOp ty (← IO.mkRef #[]) then return g
  for prev in ← facts.get do if ← defEq prev ty then return g
  facts.modify (·.push ty)
  return (← g.note (← mkFreshUserName `_natLogSafe) pf).2

/-- Saturate `g` with bounded `Nat.log` / `Nat.clog` / `^` bridge and monotonicity facts, then
try `omega`. Returns `true` iff `g` is closed. -/
private meta def saturateAndClose (g : MVarId) : TacticM Bool := do
  if ← tryOmega g then return true
  if ← tryAcLe g then return true
  let s ← saveState
  let closed ← g.withContext do
    let target ← instantiateMVars (← g.getType)
    let atoms ← collectAllAtoms target
    let facts ← IO.mkRef (#[] : Array Expr)
    let mut cur := g
    let addIn (cur : MVarId) (mkPf : MetaM Expr) : MetaM MVarId :=
      cur.withContext do addFact cur facts (← mkPf)
    -- 1. Extract exponent inequalities from local `b ^ k1 ≤ b ^ k2` hypotheses.
    for (isSt, a, b, pf) in ← natIneqHyps do
      if !isSt then
        if let (some (b1, k1), some (b2, k2)) := (← parseNatPow? a, ← parseNatPow? b) then
          if ← defEq b1 b2 then
            if let some hb ← proveBaseLt? 1 b1 then
              cur ← addIn cur do
                let hiff ← mkAppOptM ``Nat.pow_le_pow_iff_right
                  #[some b1, some k1, some k2, some hb]
                app2 ``Iff.mp hiff pf
    if ← tryOmega cur then return true
    -- 2. Unary facts on `Nat.log b x`.
    for (b, x, _) in atoms.logs do
      cur ← addIn cur (mkAppM ``Nat.log_le_self #[b, x])
      if let some hb ← proveBaseLt? 1 b then
        cur ← addIn cur (mkAppM ``Nat.lt_pow_succ_log_self #[hb, x])
        if let some hx0 ← proveNeZero? x then
          cur ← addIn cur (mkAppM ``Nat.pow_log_le_self #[b, hx0])
        if let some hbx ← proveNat? (mkLe b x) then
          cur ← addIn cur (mkAppM ``Nat.log_pos #[hb, hbx])
    -- 3. Unary bridge facts between `Nat.clog b x` and `Nat.log b x`.
    let mut logList : Array (Expr × Expr) := atoms.logs.map fun (b, x, _) => (b, x)
    for (b, x, _) in atoms.clogs do
      logList ← pushUniqBy pairEq logList (b, x)
      cur ← addIn cur (mkAppM ``Nat.log_le_clog #[b, x])
      if let some hb ← proveBaseLt? 1 b then
        cur ← addIn cur do
          let hlt ← mkAppM ``Nat.lt_pow_succ_log_self #[hb, x]
          mkAppM ``Nat.clog_le_of_le_pow #[← mkAppM ``Nat.le_of_lt #[hlt]]
    if ← tryOmega cur then return true
    -- 4. Pairwise monotonicity on `Nat.log` and `Nat.clog`.
    let addMono (cur : MVarId) (arr : Array (Expr × Expr)) (thm : Name) : TacticM MVarId := do
      let arr := if arr.size > 8 then arr.extract 0 8 else arr
      let mut cur := cur
      for i in [:arr.size] do
        let (b1, x1) := arr[i]!
        for j in [:arr.size] do
          if i == j then continue
          let (b2, x2) := arr[j]!
          if ← andM (defEq b1 b2) (not <$> defEq x1 x2) then
            if let some hle ← cur.withContext (proveNat? (mkLe x1 x2)) then
              cur ← addIn cur (mkAppOptM thm #[some b1, none, none, some hle])
      return cur
    cur ← addMono cur logList ``Nat.log_mono_right
    cur ← addMono cur (atoms.clogs.map fun (b, x, _) => (b, x)) ``Nat.clog_mono_right
    if ← tryOmega cur then return true
    -- 5. Unary & pairwise monotonicity on `a ^ k`.
    let mut powList := if atoms.pows.size > 8 then atoms.pows.extract 0 8 else atoms.pows
    for p in (← cur.withContext (collectAllAtoms target)).pows do
      powList ← pushUniqBy pairEq powList p 8
    powList := (← powList.filterM fun (a, k) => cur.withContext do
      andM (not <$> hasUnsafeGroundNat (mkPow a k)) (isSafePowExp k)).reverse
    let mut powPos : Array (Option Expr) := #[]
    for (a, k) in powList do
      let ha0? ← cur.withContext (proveBaseLt? 0 a)
      powPos := powPos.push ha0?
      if let some ha0 := ha0? then cur ← addIn cur (mkAppM ``Nat.one_le_pow #[k, a, ha0])
      if (← natVal? a) == some 2 then cur ← addIn cur (mkAppOptM ``Nat.lt_two_pow_self #[some k])
    if ← tryOmega cur then return true
    for i in [:powList.size] do
      let (a1, k1) := powList[i]!
      let mut ha0? := powPos[i]!; let mut triedHa0 := ha0?.isSome
      for j in [:powList.size] do
        if i == j then continue
        let (a2, k2) := powList[j]!
        if ← andM (defEq a1 a2) (not <$> defEq k1 k2) then
          if !triedHa0 then triedHa0 := true; ha0? ← cur.withContext (proveBaseLt? 0 a1)
          let some ha0 := ha0? | break
          if let some hle ← cur.withContext (proveNat? (mkLe k1 k2)) then
            cur ← addIn cur (mkAppM ``Nat.pow_le_pow_right #[ha0, hle])
            if let some ha1 ← cur.withContext (proveBaseLt? 1 a1) then
              if let some hlt ← cur.withContext (proveNat? (mkLt k1 k2)) then
                cur ← addIn cur (mkAppM ``Nat.pow_lt_pow_right #[ha1, hlt])
                if (← natVal? a1) == some 2 then
                  cur ← addIn cur do
                    let hpow ← mkAppM ``Nat.pow_le_pow_right #[mkConst ``Nat.two_pos, hlt]
                    let heq ← mkAppOptM ``Nat.pow_succ' #[some (mkNatLit 2), some k1]
                    mkLeOfEqLe (← mkEqSymm heq) hpow
    tryOmega cur
  if !closed then restoreState s
  return closed

private meta def weakenStrict (isSt : Bool) (pf : Expr) : MetaM Expr :=
  if isSt then mkAppM ``Nat.le_of_lt #[pf] else pure pf

private meta def lookupUpperPow? (b e : Expr) : MetaM (Option (Expr × Bool × Expr)) := do
  for (isSt, l, r, pf) in ← natIneqHyps do
    if ← defEq l e then
      if let some (b', u) ← parseNatPow? r then
        if ← defEq b' b then return some (u, isSt, pf)
  return none

private meta def lookupLowerPow? (b e : Expr) : MetaM (Option (Expr × Expr)) := do
  for (isSt, l, r, pf) in ← natIneqHyps do
    if ← defEq r e then
      if let some (b', exp) ← parseNatPow? l then
        if ← defEq b' b then return some (exp, ← weakenStrict isSt pf)
  return none

private meta def findAtomFor (arr : Array (Expr × Expr × Expr)) (b x : Expr) :
    MetaM (Option (Expr × Expr)) := do
  for (b', x', atomE) in arr do if ← andM (defEq b' b) (defEq x' x) then return some (x', atomE)
  return none

private meta def findSizeAtom (arr : Array (Expr × Expr)) (x : Expr) :
    MetaM (Option (Expr × Expr)) := do
  for (x', atomE) in arr do if ← defEq x' x then return some (x', atomE)
  return none

/-- Synthesize `(u, isStrict, pf)` with `pf : e ≤ b ^ u` (or `e < b ^ u` when `isStrict`). -/
private meta partial def upperPow (b : Expr) (hb? : Option Expr) (hb0 : Expr)
    (atoms rhsAtoms : Atoms) (wantStrict : Bool) (fuel : ℕ) (e : Expr)
    (visited : Array Expr := #[]) (allowSelfPow : Bool := true) :
    TacticM (Option (Expr × Bool × Expr)) := do
  if fuel == 0 then return none
  let e := e.consumeMData
  if let some (b', k) ← parseNatPow? e then
    if ← defEq b' b then return some (k, false, ← mkAppM ``Nat.le_refl #[e])
  let bVal ← natVal? b
  if let (some bv, some nv) := (bVal, ← natVal? e) then
    if bv ≥ 2 && nv ≥ 1 && nv ≤ 10000000 then
      let k := natClogVal bv nv
      return some (mkNatLit k, false, ← mkLitLe e (mkPow b (mkNatLit k)))
  if let some res ← lookupUpperPow? b e then return some res
  if bVal == some 2 then
    if let some (x', atomE) ← findSizeAtom rhsAtoms.sizes e then
      return some (atomE, true, ← mkAppM ``Nat.lt_size_self #[x'])
  if !wantStrict then
    if let some hb := hb? then
      if let some (x', atomE) ← findAtomFor rhsAtoms.clogs b e then
        return some (atomE, false, ← mkAppM ``Nat.le_pow_clog #[hb, x'])
  if let some hb := hb? then
    if let some (x', atomE) ← findAtomFor rhsAtoms.logs b e then
      return some (mkAdd atomE (mkNatLit 1), true,
        ← mkAppM ``Nat.lt_pow_succ_log_self #[hb, x'])
  let chainLocal (allowSelf : Bool) : TacticM (Option (Expr × Bool × Expr)) := do
    if ← orM (pure (decide (visited.size ≥ 3))) (visited.anyM (fun v => defEq v e)) then return none
    for (isSt, l, r, pf) in ← natIneqHyps do
      if !(← defEq l e) then continue
      if let some (u, sR, pR) ←
          upperPow b hb? hb0 atoms rhsAtoms (wantStrict && !isSt) (fuel - 1) r (visited.push e)
            allowSelf then
        if isSt then
          return some (u, true, ← app2 ``Nat.lt_of_lt_of_le pf (← weakenStrict sR pR))
        else if sR then return some (u, true, ← app2 ``Nat.lt_of_le_of_lt pf pR)
        else return some (u, false, ← app2 ``Nat.le_trans pf pR)
    return none
  if let some res ← chainLocal false then return some res
  if let some (x, y) ← parseNatMul? e then
    let some (u, sX, pX) ←
        upperPow b hb? hb0 atoms rhsAtoms false (fuel - 1) x visited allowSelfPow
      | return none
    let some (v, sY, pY) ←
        upperPow b hb? hb0 atoms rhsAtoms (wantStrict && !sX) (fuel - 1) y visited allowSelfPow
      | return none
    let (u, sX, pX) ←
      if wantStrict && !sX && !sY then
        pure ((← upperPow b hb? hb0 atoms rhsAtoms true (fuel - 1) x visited allowSelfPow).getD
          (u, sX, pX))
      else pure (u, sX, pX)
    let uv := mkAdd u v
    let haddSym ← mkEqSymm (← mkAppM ``Nat.pow_add #[b, u, v])
    if sX then
      let p1 ← mkAppM ``Nat.mul_le_mul_left #[x, ← weakenStrict sY pY]
      let hv0 ← mkAppOptM ``Nat.pow_pos #[some b, some v, some hb0]
      let p2 ← mkAppM ``Nat.mul_lt_mul_of_pos_right #[pX, hv0]
      return some (uv, true, ← mkLtOfLtEq (← app2 ``Nat.lt_of_le_of_lt p1 p2) haddSym)
    if sY then
      let p1 ← mkAppM ``Nat.mul_le_mul_right #[y, pX]
      let hu0 ← mkAppOptM ``Nat.pow_pos #[some b, some u, some hb0]
      let p2 ← mkAppM ``Nat.mul_lt_mul_of_pos_left #[pY, hu0]
      return some (uv, true, ← mkLtOfLtEq (← app2 ``Nat.lt_of_le_of_lt p1 p2) haddSym)
    return some (uv, false, ← mkLeOfLeEq (← mkAppM ``Nat.mul_le_mul #[pX, pY]) haddSym)
  if let some (x, k) ← parseNatPow? e then
    let some (u, sX, pX) ←
        upperPow b hb? hb0 atoms rhsAtoms wantStrict (fuel - 1) x visited allowSelfPow
      | return none
    let uk := mkMul u k
    let hmulSym ← mkEqSymm (← mkAppM ``Nat.pow_mul #[b, u, k])
    if sX then
      if let some hk0 ← proveNeZero? k then
        return some (uk, true, ← mkLtOfLtEq (← mkAppM ``Nat.pow_lt_pow_left #[pX, hk0]) hmulSym)
    let pp ← mkAppM ``Nat.pow_le_pow_left #[← weakenStrict sX pX, k]
    return some (uk, false, ← mkLeOfLeEq pp hmulSym)
  if let some (x, y) ← parseNatAdd? e then
    if let some hb := hb? then
      if ← condM (!wantStrict) ((· == some 1) <$> natVal? y) then
        if let some (x', atomE) ← findAtomFor atoms.logs b x then
          return some (mkAdd atomE (mkNatLit 1), false,
            ← mkAppM ``Nat.succ_le_of_lt #[← mkAppM ``Nat.lt_pow_succ_log_self #[hb, x']])
      if let (some (u, sX, pX), some (v, sY, pY)) :=
          (← upperPow b hb? hb0 atoms rhsAtoms false (fuel - 1) x visited allowSelfPow,
           ← upperPow b hb? hb0 atoms rhsAtoms false (fuel - 1) y visited allowSelfPow) then
        if ← condM (bVal == some 2 && !wantStrict)
            (andM ((· == some 1) <$> natVal? y) (defEq u x)) then
          return some (x, false,
            ← mkAppM ``Nat.succ_le_of_lt #[← mkAppOptM ``Nat.lt_two_pow_self #[some x]])
        let liftPow (isSt : Bool) (pf huv : Expr) : MetaM Expr := do
          let hpow ← mkAppM ``Nat.pow_le_pow_right #[hb0, huv]
          if isSt then app2 ``Nat.lt_of_lt_of_le pf hpow else app2 ``Nat.le_trans pf hpow
        let (m, hXm, hYm) ←
          if let some huv ← proveNat? (mkLe u v) then
            pure (v, ← liftPow sX pX huv, pY)
          else if let some hvu ← proveNat? (mkLe v u) then
            pure (u, pX, ← liftPow sY pY hvu)
          else
            let hx ← liftPow sX pX (← mkAppM ``Nat.le_max_left #[u, v])
            let hy ← liftPow sY pY (← mkAppM ``Nat.le_max_right #[u, v])
            pure (mkMax u v, hx, hy)
        let bm := mkPow b m
        let h2Eq ← mkEqSymm (← mkAppM ``Nat.two_mul #[bm])
        let h2b ← mkLeOfLeEq (← mkAppM ``Nat.mul_le_mul_right #[bm, hb])
          (← mkEqSymm (← mkAppOptM ``Nat.pow_succ' #[some b, some m]))
        if sX || sY then
          let hadd ← if sX then mkAppM ``Nat.add_lt_add_of_lt_of_le #[hXm, ← weakenStrict sY hYm]
            else mkAppM ``Nat.add_lt_add_of_le_of_lt #[hXm, hYm]
          return some (mkAdd m (mkNatLit 1), true,
            ← app2 ``Nat.lt_of_lt_of_le (← mkLtOfLtEq hadd h2Eq) h2b)
        let hsum ← mkLeOfLeEq (← mkAppM ``Nat.add_le_add #[hXm, hYm]) h2Eq
        return some (mkAdd m (mkNatLit 1), false, ← app2 ``Nat.le_trans hsum h2b)
  if !wantStrict then
    if let some hb := hb? then
      if let some (x', atomE) ← findAtomFor atoms.clogs b e then
        return some (atomE, false, ← mkAppM ``Nat.le_pow_clog #[hb, x'])
  if !wantStrict && bVal.isNone then
    if let some hle ← proveNat? (mkLe e b) then
      return some (mkNatLit 1, false,
        ← mkLeOfLeEq hle (← mkEqSymm (← mkAppM ``Nat.pow_one #[b])))
  if let some e' ← expandLet? e then
    if let some res ← upperPow b hb? hb0 atoms rhsAtoms wantStrict (fuel - 1) e' visited
        allowSelfPow then return some res
  if allowSelfPow then
    if let some res ← chainLocal true then return some res
  if let some hb := hb? then
    if let some (x', atomE) ← findAtomFor atoms.logs b e then
      return some (mkAdd atomE (mkNatLit 1), true,
        ← mkAppM ``Nat.lt_pow_succ_log_self #[hb, x'])
    if allowSelfPow && wantStrict then
      return some (mkAdd (mkLog b e) (mkNatLit 1), true,
        ← mkAppM ``Nat.lt_pow_succ_log_self #[hb, e])
  if allowSelfPow && bVal == some 2 then
    return some (e, true, ← mkAppOptM ``Nat.lt_two_pow_self #[some e])
  return none

/-- Synthesize `(l, pf)` with `pf : b ^ l ≤ e`. -/
private meta partial def lowerPow (b : Expr) (atoms : Atoms) (fuel : ℕ) (e : Expr) :
    TacticM (Option (Expr × Expr)) := do
  if fuel == 0 then return none
  let e := e.consumeMData
  if let some (b', k) ← parseNatPow? e then
    if ← defEq b' b then return some (k, ← mkAppM ``Nat.le_refl #[e])
  let bVal ← natVal? b
  if let (some bv, some nv) := (bVal, ← natVal? e) then
    if bv ≥ 2 && nv ≥ 1 && nv ≤ 10000000 then
      let k := natLogVal bv nv
      return some (mkNatLit k, ← mkLitLe (mkPow b (mkNatLit k)) e)
  if let some res ← lookupLowerPow? b e then return some res
  if let some (x, y) ← parseNatMul? e then
    let some (l1, p1) ← lowerPow b atoms (fuel - 1) x | return none
    let some (l2, p2) ← lowerPow b atoms (fuel - 1) y | return none
    return some (mkAdd l1 l2, ← mkLeOfEqLe
      (← mkAppM ``Nat.pow_add #[b, l1, l2]) (← mkAppM ``Nat.mul_le_mul #[p1, p2]))
  if let some (x, k) ← parseNatPow? e then
    let some (l, p) ← lowerPow b atoms (fuel - 1) x | return none
    return some (mkMul l k, ← mkLeOfEqLe
      (← mkAppM ``Nat.pow_mul #[b, l, k]) (← mkAppM ``Nat.pow_le_pow_left #[p, k]))
  if let some e' ← expandLet? e then
    if let some res ← lowerPow b atoms (fuel - 1) e' then return some res
  if bVal == some 2 then
    if let some (x', atomE) ← findSizeAtom atoms.sizes e then
      if let some hxpos ← provePosFast? x' then
        let hsp ← app2 ``Iff.mpr (← mkAppOptM ``Nat.size_pos #[some x']) hxpos
        let hsub ← mkAppM ``Nat.sub_lt #[hsp, mkConst ``Nat.one_pos]
        let exp := mkSub atomE (mkNatLit 1)
        return some (exp, ← app2 ``Iff.mp (← mkAppOptM ``Nat.lt_size #[some exp, some x']) hsub)
  if let some he0 ← proveNeZero? e then
    return some (mkLog b e, ← mkAppM ``Nat.pow_log_le_self #[b, he0])
  return none

private meta def tryOmegaMulComm (g : MVarId) : TacticM Bool := do
  let s ← saveState
  let closed ← g.withContext do
    let pairs ← IO.mkRef (#[] : Array (Expr × Expr))
    (← instantiateMVars (← g.getType)).forEach fun sub => do
      if sub.hasLooseBVars || sub.hasMVar then return
      if let some (x, y) ← parseNatMul? sub then
        if ← andM (Option.isNone <$> natVal? x) (Option.isNone <$> natVal? y) then
          pairs.modify (·.push (x, y))
    let ps ← pairs.get
    if ps.isEmpty then return false
    let mut cur := g
    let facts ← IO.mkRef (#[] : Array Expr)
    for (x, y) in ps.extract 0 6 do
      cur ← cur.withContext do addFact cur facts (← mkAppM ``Nat.mul_comm #[x, y])
    tryOmega cur
  if !closed then restoreState s
  return closed

private meta def proveExpFast? (ty : Expr) : TacticM (Option Expr) := do
  if let some pf ← proveNat? ty then return some pf
  if let some pf ← proveBy? tryAcLe ty then return some pf
  proveBy? tryOmegaMulComm ty

private meta def tryBasePowBound (isSt : Bool) (lhs rhs : Expr) (atoms : Atoms)
    (g : MVarId) : TacticM Bool := do
  let mut bases : Array Expr := #[]
  let mut rhsAtoms ← collectAtomsFrom rhs {}
  let rhsFVars := (collectFVars {} rhs).fvarSet
  for ldecl in ← getLCtx do
    if !ldecl.isImplementationDetail && !ldecl.isAuxDecl && rhsFVars.contains ldecl.fvarId then
      if let some val := ldecl.value? then rhsAtoms ← collectAtomsFrom val rhsAtoms
  let goalAtoms ← collectAtomsFrom lhs rhsAtoms
  for (b, _, _) in goalAtoms.logs ++ goalAtoms.clogs do bases ← pushUniqBy defEq bases b
  for (b, _) in goalAtoms.pows do bases ← pushUniqBy defEq bases b
  bases ← pushUniqBy defEq bases (mkNatLit 2)
  let runExp (go : Expr → TacticM (Option Expr)) (expTy : Expr) (mkPf : Expr → MetaM Expr) := do
    if let some hul ← go expTy then assignChecked g (← mkPf hul) else return false
  let mut deferred : Array (Expr × (Expr → MetaM Expr)) := #[]
  for b in bases do
    let some hb0 ← proveBaseLt? 0 b | continue
    let hb? ← proveBaseLt? 1 b
    let some (u, sL, pfL) ← upperPow b hb? hb0 atoms rhsAtoms isSt 8 lhs | continue
    let some (l, pfR) ← lowerPow b atoms 8 rhs | continue
    let cand? : Option (Expr × (Expr → MetaM Expr)) :=
      if !isSt || sL then some (mkLe u l, fun hul => do
        let r ← app2 ``Nat.le_trans (← mkAppM ``Nat.pow_le_pow_right #[hb0, hul]) pfR
        if isSt then app2 ``Nat.lt_of_lt_of_le pfL r
        else app2 ``Nat.le_trans (← weakenStrict sL pfL) r)
      else hb?.map fun hb => (mkLt u l, fun hul => do
        app2 ``Nat.lt_of_le_of_lt pfL
          (← app2 ``Nat.lt_of_lt_of_le (← mkAppM ``Nat.pow_lt_pow_right #[hb, hul]) pfR))
    if let some (expTy, mkPf) := cand? then
      if ← runExp proveExpFast? expTy mkPf then return true
      deferred := deferred.push (expTy, mkPf)
  for (expTy, mkPf) in deferred do
    if ← runExp (proveBy? saturateAndClose) expTy mkPf then return true
  return false

private meta partial def solveGoal (fuel : ℕ) (g : MVarId) (norm : Bool := false) :
    TacticM Bool := g.withContext do
  if fuel == 0 then return false
  if norm then return ← solveGoal fuel (← normalizeLog2 g) false
  if ← tryOmega g then return true
  if ← tryAcLe g then return true
  let target ← instantiateMVars (← g.getType)
  let some (isSt, lhs, rhs) ← parseNatIneq? target | return false
  let tryStep (newTy : Expr) (wrap : Expr → MetaM Expr) : TacticM Bool := do
    let s ← saveState
    let g' ← mkMVar newTy
    if ← solveGoal (fuel - 1) g'.mvarId! then
      if ← assignChecked g (← wrap (← instantiateMVars g')) then return true
    restoreState s
    return false
  -- Galois reductions for top-level `Nat.clog`, `Nat.log`, and `Nat.size`.
  if let some (true, b, x) := parseLog? lhs then
    if ← condM (!isSt) (isSafePowExp rhs) then
      if ← tryStep (mkLe x (mkPow b rhs)) (fun h =>
          mkAppOptM ``Nat.clog_le_of_le_pow #[some b, some x, some rhs, some h]) then return true
  if let some (false, b, x) := parseLog? rhs then
    let isPowLogSelf ← match ← parseNatPow? lhs with
      | some (b', k) => match parseLog? k with
        | some (false, b'', rhs') => andM (defEq b' b'') (defEq rhs' rhs)
        | _ => pure false
      | none => pure false
    if ← condM (!isSt && !isPowLogSelf) (isSafePowExp lhs) then
      if let some hb ← proveBaseLt? 1 b then
        if ← tryStep (mkLe (mkPow b lhs) x) (fun h =>
            mkAppOptM ``Nat.le_log_of_pow_le #[some b, some lhs, some x, some hb, some h]) then
          return true
  if let some (false, b, x) := parseLog? lhs then
    if ← condM isSt (isSafePowExp rhs) then
      if let some hr0 ← proveNeZero? rhs then
        if ← tryStep (mkLt x (mkPow b rhs)) (fun h =>
            mkAppOptM ``Nat.log_lt_of_lt_pow' #[some b, some rhs, some x, some hr0, some h]) then
          return true
    else if ← condM (!isSt) (isSafePowExp rhs) then
      let rhs1 := mkAdd rhs (mkNatLit 1)
      let hr1 ← mkAppM ``Nat.succ_ne_zero #[rhs]
      if ← tryStep (mkLt x (mkPow b rhs1)) (fun h => do
          let hlt ← mkAppOptM ``Nat.log_lt_of_lt_pow' #[some b, some rhs1, some x, some hr1, some h]
          mkAppM ``Nat.le_of_lt_succ #[hlt]) then return true
  if let some (true, b, x) := parseLog? rhs then
    if ← condM isSt (isSafePowExp lhs) then
      if let some hb ← proveBaseLt? 1 b then
        let hiff ← mkAppOptM ``Nat.lt_clog_iff_pow_lt #[some b, some hb, some x, some lhs]
        if ← tryStep (mkLt (mkPow b lhs) x) (fun h => app2 ``Iff.mpr hiff h) then return true
    else if ← condM (!isSt) (isSafePowExp lhs) then
      if let some h1 ← proveNat? (mkLe (mkNatLit 1) lhs) then
        if let some hb ← proveBaseLt? 1 b then
          let lhs1 := mkSub lhs (mkNatLit 1)
          let hiff ← mkAppOptM ``Nat.lt_clog_iff_pow_lt #[some b, some hb, some x, some lhs1]
          if ← tryStep (mkLt (mkPow b lhs1) x) (fun h => do
              let hsucc ← mkAppM ``Nat.succ_le_of_lt #[← app2 ``Iff.mpr hiff h]
              mkLeOfEqLe (← mkEqSymm (← mkAppM ``Nat.sub_add_cancel #[h1])) hsucc) then
            return true
  if let some x := parseSize? lhs then
    if ← condM (!isSt) (isSafePowExp rhs) then
      let hiff ← mkAppOptM ``Nat.size_le #[some x, some rhs]
      if ← tryStep (mkLt x (mkPow (mkNatLit 2) rhs)) (fun h => app2 ``Iff.mpr hiff h) then
        return true
  if isSt then
    if let some (b, k) ← parseNatPow? lhs then
      if ← tryStep (mkLt k (mkClog b rhs)) (fun h => mkAppM ``Nat.pow_lt_of_lt_clog #[h]) then
        return true
  -- Division clearing (`lhs ≤ a / c`) and direct same-base peel (`a ^ k1 ≤ a ^ k2`).
  if !isSt then
    if let some (a, c) ← parseNatDiv? rhs then
      if let some hc0 ← provePosFast? c then
        let hiff ← mkAppOptM ``Nat.le_div_iff_mul_le #[some c, some lhs, some a, some hc0]
        if ← tryStep (mkLe (mkMul lhs c) a) (fun h => app2 ``Iff.mpr hiff h) then
          return true
    if let (some (a1, k1), some (a2, k2)) := (← parseNatPow? lhs, ← parseNatPow? rhs) then
      if ← defEq a1 a2 then
        if let some ha0 ← proveBaseLt? 0 a1 then
          if ← tryStep (mkLe k1 k2) (fun h => mkAppM ``Nat.pow_le_pow_right #[ha0, h]) then
            return true
  -- Composable base-`b` upper/lower exponential bound synthesis.
  if ← tryBasePowBound isSt lhs rhs (← collectAllAtoms target) g then return true
  -- Expand local `let` bindings at top level and retry once.
  let lhs' := (← expandLet? lhs).getD lhs
  let rhs' := (← expandLet? rhs).getD rhs
  if lhs' != lhs || rhs' != rhs then
    let s ← saveState
    let g' ← g.replaceTargetDefEq (if isSt then mkLt lhs' rhs' else mkLe lhs' rhs')
    if ← solveGoal (fuel - 1) g' then return true
    restoreState s
  saturateAndClose g

/-- Close a `ℕ` inequality goal (`≤`, `<`) involving `Nat.log`, `Nat.clog`, `Nat.log2`,
`Nat.size`, and exponentiation `b ^ k` via Galois connections, log/power monotonicity
saturation, division clearing, and composable base-`b` exponential bounds. -/
syntax (name := natLogTac) "nat_log" : tactic

elab_rules : tactic
  | `(tactic| nat_log) => withMainContext do
    let g ← getMainGoal
    let target ← instantiateMVars (← g.getType)
    if (← parseNatIneq? target).isNone then
      throwError "nat_log expects a `ℕ` inequality (`≤`, `<`), got{indentExpr target}"
    if ← hasUnsafeGroundNat target then
      throwError "nat_log could not close{indentExpr target}"
    let s ← saveState
    let savedMsgs := (← getThe Core.State).messages
    let ok ← try solveGoal 3 g true catch _ => pure false
    unless ok do
      restoreState s
      modifyThe Core.State fun st => { st with messages := savedMsgs }
      throwError "nat_log could not close{indentExpr target}"
    replaceMainGoal []

end Cslib.Tactic.NatLog

end
