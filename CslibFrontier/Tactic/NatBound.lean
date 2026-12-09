/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public meta import Lean.Elab.Tactic.Omega

/-!
# Nonlinear monotone inequalities on `ℕ`

`nat_bound` closes inequality goals `lhs ≤ rhs` and `lhs < rhs` on `ℕ` built from `+`, `*`, `^`,
and `/` using hypotheses already in context (plus optional hint terms `nat_bound [h₁, h₂]`).

`omega` treats variable products, powers, and quotients as opaque atoms, while `gcongr` and
`bound` require the left- and right-hand sides to match structurally. `nat_bound` bridges these
gaps using only Lean core `Nat` lemmas:

1. **Goal and division preprocessing:** reduces `a ≤ b / c` (`Nat.le_div_iff_mul_le`), and harvests
   local `≤` / `<` hypotheses, `let`-bindings, and `Nat.div_le_self` / `Nat.div_mul_le_self`.
2. **Directed monotone substitution:** rewrites bounded subterms of `lhs` (upper bounds) and `rhs`
   (lower bounds) through `+`, `*`, and `^` when the replaced atom is absent from the other side's
   bases.
3. **Canonical power-monomial normalization:** distributes products over small sums, splits
   `(a * b) ^ k`, collapses `(a ^ m) ^ n`, folds power-of-two bases, and merges equal bases.
4. **Monomial and sum-of-products domination:** compares normalized monomials factor-by-factor,
   absorbs numeric coefficients into literal or bounded variable bases, drops positive excess RHS
   factors, and dominates multi-term LHS sums by coefficient budgets or power-of-base splitting.

All solver sub-calls and hint elaborations run under `withNewMCtxDepth` with non-canonical `ℕ`
instances, huge ground `Nat.pow` exponents, and metavariable-bearing hypotheses guarded or cleared
so outer metavariables are never assigned, only canonical `ℕ` instances are matched or built, and
failure restores the proof state.

## Main definitions

* `nat_bound`, `nat_bound [h₁, h₂, …]`: close a nonlinear monotone `ℕ` inequality (`≤` or `<`).
-/

public meta section

namespace Cslib.Tactic.NatBound

open Lean Meta Elab Tactic

private structure NBState where
  instCache : Std.HashMap (Expr × Expr) Bool := {}
  unsafeCache : Std.HashMap Expr Bool := {}

private abbrev NBM := ReaderT (IO.Ref NBState) TermElabM

private def mkNat : Expr := mkConst ``Nat
private def mkInst2 (op inst : Name) : Expr := mkApp2 (mkConst op [0]) mkNat (mkConst inst)
private def stdLENat : Expr := mkConst ``instLENat
private def stdLTNat : Expr := mkConst ``instLTNat
private def stdHAddNat : Expr := mkInst2 ``instHAdd ``instAddNat
private def stdHSubNat : Expr := mkInst2 ``instHSub ``instSubNat
private def stdHMulNat : Expr := mkInst2 ``instHMul ``instMulNat
private def stdHDivNat : Expr := mkInst2 ``instHDiv ``Nat.instDiv
private def stdHModNat : Expr := mkInst2 ``instHMod ``Nat.instMod
private def stdPowNat : Expr := mkInst2 ``instPowNat ``instNatPowNat
private def stdHPowNat : Expr := mkApp3 (mkConst ``instHPow [0, 0]) mkNat mkNat stdPowNat
private def stdShiftLeftNat : Expr := mkConst ``Nat.instShiftLeft
private def stdShiftRightNat : Expr := mkConst ``Nat.instShiftRight
private def stdHShiftLeftNat : Expr := mkInst2 ``instHShiftLeftOfShiftLeft ``Nat.instShiftLeft
private def stdHShiftRightNat : Expr := mkInst2 ``instHShiftRightOfShiftRight ``Nat.instShiftRight
private def stdMaxNat : Expr := mkConst ``Nat.instMax
private def stdMinNat : Expr := mkConst ``instMinNat

private def mkBin (op inst a b : Expr) : Expr := mkApp6 op mkNat mkNat mkNat inst a b
private def mkAdd (a b : Expr) : Expr := mkBin (mkConst ``HAdd.hAdd [0, 0, 0]) stdHAddNat a b
private def mkSub (a b : Expr) : Expr := mkBin (mkConst ``HSub.hSub [0, 0, 0]) stdHSubNat a b
private def mkMul (a b : Expr) : Expr := mkBin (mkConst ``HMul.hMul [0, 0, 0]) stdHMulNat a b
private def mkPow (a b : Expr) : Expr := mkBin (mkConst ``HPow.hPow [0, 0, 0]) stdHPowNat a b
private def mkRel (strict : Bool) (a b : Expr) : Expr :=
  mkApp4 (mkConst (if strict then ``LT.lt else ``LE.le) [0]) mkNat
    (if strict then stdLTNat else stdLENat) a b
private def mkNatEq (a b : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) mkNat a b

private def natLit? (e : Expr) : Option ℕ :=
  match e.consumeMData with
  | .lit (.natVal n) => some n
  | .const ``Nat.zero _ => some 0
  | e => match_expr e with
    | OfNat.ofNat α n inst =>
      if α == mkNat && inst == mkApp (mkConst ``instOfNatNat) n then n.rawNatLit? else none
    | _ => none

private def isDefEqNoZeta (t : TransparencyMode) (a b : Expr) : MetaM Bool :=
  withNewMCtxDepth <| withConfig (fun c => { c with zeta := false, zetaDelta := false }) <|
    withTransparency t <| isDefEq a b

private def isNatTy (t : Expr) : MetaM Bool :=
  if t == mkNat then pure true else isDefEqNoZeta .reducible t mkNat

private def isStdInst (inst stdInst : Expr) : NBM Bool := do
  if inst == stdInst then return true
  let ref ← read
  if let some b := (← ref.get).instCache[(inst, stdInst)]? then return b
  let b ← isDefEqNoZeta .instances inst stdInst
  ref.modify fun st => { st with instCache := st.instCache.insert (inst, stdInst) b }
  return b

private def isStdNat3 (t1 t2 t3 inst stdInst : Expr) : NBM Bool := do
  if (← isNatTy t1) && (← isNatTy t2) && (← isNatTy t3) then isStdInst inst stdInst
  else return false

private def matchNatRel? (e : Expr) : NBM (Option (Bool × Expr × Expr)) := do
  match ((← instantiateMVars e).cleanupAnnotations.consumeMData).getAppFnArgs with
  | (n, #[α, inst, a, b]) =>
    if !(← isNatTy α) then return none
    if n == ``LE.le then if ← isStdInst inst stdLENat then return some (false, a, b)
    if n == ``LT.lt then if ← isStdInst inst stdLTNat then return some (true, a, b)
    if n == ``GE.ge then if ← isStdInst inst stdLENat then return some (false, b, a)
    if n == ``GT.gt then if ← isStdInst inst stdLTNat then return some (true, b, a)
    return none
  | _ => return none

private def matchBinOp? (hOp cOp : Name) (stdInst e : Expr) : NBM (Option (Expr × Expr)) := do
  match e.consumeMData.getAppFnArgs with
  | (n, #[t1, t2, t3, inst, a, b]) =>
    if n == hOp then if ← isStdNat3 t1 t2 t3 inst stdInst then return some (a, b)
    return none
  | (n, #[a, b]) => return if n == cOp then some (a, b) else none
  | _ => return none

private def matchAdd? (e : Expr) := matchBinOp? ``HAdd.hAdd ``Nat.add stdHAddNat e
private def matchSub? (e : Expr) := matchBinOp? ``HSub.hSub ``Nat.sub stdHSubNat e
private def matchMul? (e : Expr) := matchBinOp? ``HMul.hMul ``Nat.mul stdHMulNat e
private def matchPow? (e : Expr) := matchBinOp? ``HPow.hPow ``Nat.pow stdHPowNat e
private def matchDiv? (e : Expr) := matchBinOp? ``HDiv.hDiv ``Nat.div stdHDivNat e

private def hasAnyPow (e : Expr) : Bool :=
  (e.find? fun t => t.isConstOf ``HPow.hPow || t.isConstOf ``Nat.pow ||
    t.isConstOf ``Pow.pow).isSome

private partial def hasPow (e : Expr) : Bool :=
  match e.consumeMData.getAppFnArgs with
  | (``HPow.hPow, #[_, _, _, _, _, _]) | (``Nat.pow, #[_, _]) => true
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``Nat.add, #[a, b])
  | (``HMul.hMul, #[_, _, _, _, a, b]) | (``Nat.mul, #[a, b]) => hasPow a || hasPow b
  | _ => false

/-! ### Safety guards: non-canonical `ℕ` instances, huge ground powers & shifts -/

private def hasOpenFVar (e : Expr) : MetaM Bool := do
  let e ← instantiateMVars e
  if !e.hasFVar then return false
  let found ← IO.mkRef false; let seen ← IO.mkRef ({} : FVarIdSet)
  let rec visit : ℕ → Expr → MetaM Unit
    | 0, _ => pure ()
    | f + 1, e => do
      (← instantiateMVars e).forEach' fun sub => do
        if (← found.get) || !sub.hasFVar then return false
        if let .fvar id := sub then
          if !(← seen.get).contains id then
            seen.modify (·.insert id)
            if let some v := (← id.getDecl).value? then visit f v else found.set true
          return false
        return true
  visit 32 e; found.get

private def evalGroundBounds? (e : Expr) : NBM (Option (Option ℕ × ℕ)) :=
  let optOp (f : ℕ → ℕ → ℕ) (va vb : Option ℕ) :=
    match va, vb with
    | some x, some y => if f x y ≤ 10000 then some (f x y) else none
    | _, _ => none
  let rec go : ℕ → Expr → NBM (Option (Option ℕ × ℕ))
    | 0, _ => pure none
    | f + 1, e => do
      let e := e.consumeMData
      if let .fvar id := e then
        return ← match (← id.getDecl).value? with | some v => go f v | none => pure none
      if let .letE _ _ v b _ := e then return ← go f (b.instantiate1 v)
      if let some n := natLit? e then
        let bw := if n ≤ 1 then 1 else Nat.log2 n + 1
        return if bw ≤ 2048 then some (if n ≤ 10000 then some n else none, bw) else none
      if let (``Nat.succ, #[a]) := e.getAppFnArgs then
        if let some (va, ba) ← go f a then
          if ba + 1 ≤ 2048 then return some (optOp (· + ·) va (some 1), ba + 1)
      if let some (a, b) ← matchAdd? e then
        if let (some (va, ba), some (vb, bb)) := (← go f a, ← go f b) then
          if max ba bb + 1 ≤ 2048 then return some (optOp (· + ·) va vb, max ba bb + 1)
      if let some (a, b) ← matchSub? e then
        if let (some (va, ba), some (vb, _)) := (← go f a, ← go f b) then
          return some (optOp (· - ·) va vb, ba)
      if let some (a, b) ← matchMul? e then
        if let (some (va, ba), some (vb, bb)) := (← go f a, ← go f b) then
          if ba + bb ≤ 2048 then return some (optOp (· * ·) va vb, ba + bb)
      if let some (a, b) ← matchPow? e then
        if let (some (_, ba), some (some ev, _)) := (← go f a, ← go f b) then
          if ba ≤ 1 then return some (none, 1)
          if ba * ev ≤ 2048 then return some (none, ba * ev)
      if let some (a, b) ← matchBinOp? ``HShiftLeft.hShiftLeft ``Nat.shiftLeft
          stdHShiftLeftNat e then
        if let (some (_, ba), some (some sv, _)) := (← go f a, ← go f b) then
          if ba + sv ≤ 2048 then return some (none, ba + sv)
      for m in #[matchDiv?, matchBinOp? ``HShiftRight.hShiftRight ``Nat.shiftRight
          stdHShiftRightNat] do
        if let some (a, b) ← m e then
          if let (some (_, ba), some _) := (← go f a, ← go f b) then return some (none, ba)
      return none
  go 16 e

private def evalSmallGroundNat? (e : Expr) : NBM (Option ℕ) :=
  return (← evalGroundBounds? e).bind (·.1)

private def isGround (e : Expr) : NBM Bool := do
  return !e.hasLooseBVars && !(← hasOpenFVar e)

private def hasUnsafeNatOp (e : Expr) : NBM Bool := do
  let e ← instantiateMVars e; let ref ← read
  if let some b := (← ref.get).unsafeCache[e]? then return b
  let bad ← IO.mkRef false; let seen ← IO.mkRef ({} : FVarIdSet)
  let binOps := #[(``HAdd.hAdd, stdHAddNat), (``HMul.hMul, stdHMulNat), (``HSub.hSub, stdHSubNat),
    (``HDiv.hDiv, stdHDivNat), (``HMod.hMod, stdHModNat), (``HPow.hPow, stdHPowNat),
    (``HShiftLeft.hShiftLeft, stdHShiftLeftNat), (``HShiftRight.hShiftRight, stdHShiftRightNat)]
  let relOps := #[(``LE.le, stdLENat), (``LT.lt, stdLTNat), (``GE.ge, stdLENat),
    (``GT.gt, stdLTNat), (``Max.max, stdMaxNat), (``Min.min, stdMinNat),
    (``ShiftLeft.shiftLeft, stdShiftLeftNat), (``ShiftRight.shiftRight, stdShiftRightNat)]
  let checkStd (ok : Bool) (inst std : Expr) : NBM Unit := do
    if ok && !(← isStdInst inst std) then bad.set true
  let checkPow (base exp : Expr) : NBM Unit := do
    if !(← isGround exp) then return
    let some ev ← evalSmallGroundNat? exp | bad.set true; return
    if ← isGround base then
      let some (_, bw) ← evalGroundBounds? base | bad.set true; return
      if bw > 1 && bw * ev > 2048 then bad.set true
    else if ev > 2048 then bad.set true
  let checkShift (base? : Option Expr) (sh : Expr) : NBM Unit := do
    if !(← isGround sh) then return
    let some sv ← evalSmallGroundNat? sh | bad.set true; return
    if sv > 2048 then bad.set true; return
    if let some base := base? then if ← isGround base then
      let some (_, bw) ← evalGroundBounds? base | bad.set true; return
      if bw + sv > 2048 then bad.set true
  let rec visit : ℕ → Expr → NBM Unit
    | 0, _ => bad.set true
    | f + 1, e => do
      (← instantiateMVars e).forEach' fun sub => do
        if ← bad.get then return false
        let sub := sub.consumeMData
        if let .fvar id := sub then
          if !(← seen.get).contains id then
            seen.modify (·.insert id)
            if let some v := (← id.getDecl).value? then visit f v
          return false
        if let .letE _ _ v b _ := sub then
          if !v.hasLooseBVars then visit f v
          if !sub.hasLooseBVars then visit f (b.instantiate1 v); return false
          return true
        if let .const name _ := sub.getAppFn then
          let args := sub.getAppArgs
          if args.size == 6 then
            if !(args[:4].any (·.hasLooseBVars)) then
              for (op, std) in binOps do if name == op then
                checkStd ((← isNatTy args[0]!) && (← isNatTy args[1]!) && (← isNatTy args[2]!))
                  args[3]! std
            if name == ``HPow.hPow then checkPow args[4]! args[5]!
            else if name == ``HShiftLeft.hShiftLeft then checkShift (some args[4]!) args[5]!
            else if name == ``HShiftRight.hShiftRight then checkShift none args[5]!
          else if args.size == 2 then
            if name == ``Nat.pow then checkPow args[0]! args[1]!
            else if name == ``Nat.shiftLeft then checkShift (some args[0]!) args[1]!
            else if name == ``Nat.shiftRight then checkShift none args[1]!
          else if args.size == 5 && name == ``Pow.pow then
            if !(args[:3].any (·.hasLooseBVars)) then
              checkStd ((← isNatTy args[0]!) && (← isNatTy args[1]!)) args[2]! stdPowNat
            checkPow args[3]! args[4]!
          else if args.size == 4 && !args[0]!.hasLooseBVars && !args[1]!.hasLooseBVars then
            for (op, std) in relOps do if name == op then checkStd (← isNatTy args[0]!) args[1]! std
            if name == ``ShiftLeft.shiftLeft then checkShift (some args[2]!) args[3]!
            else if name == ``ShiftRight.shiftRight then checkShift none args[3]!
          else if name == ``OfNat.ofNat && args.size == 3 && !sub.hasLooseBVars then
            checkStd (← isNatTy args[0]!) args[2]! (mkApp (mkConst ``instOfNatNat) args[1]!)
          else if (name == ``Zero.zero || name == ``One.one) && args.size == 2 &&
              !sub.hasLooseBVars then
            checkStd (← isNatTy args[0]!) sub (mkNatLit (if name == ``Zero.zero then 0 else 1))
        return !(← bad.get)
  visit 32 e
  let res ← bad.get
  ref.modify fun st => { st with unsafeCache := st.unsafeCache.insert e res }
  return res

private def isBigGroundExp (exp : Expr) : NBM Bool := do
  if !(← isGround exp) then return false
  return (← evalSmallGroundNat? exp).all (· > 64)

private def hasBigGroundPow (e : Expr) : NBM Bool := do
  if !hasAnyPow e then return false
  let found ← IO.mkRef false
  e.forEach' fun sub => do
    if ← found.get then return false
    match sub.consumeMData.getAppFnArgs with
    | (``HPow.hPow, #[_, _, _, _, _, exp]) | (``Pow.pow, #[_, _, _, _, exp])
    | (``Nat.pow, #[_, exp]) => if ← isBigGroundExp exp then found.set true
    | _ => pure ()
    return !(← found.get)
  found.get

private def defEqSafe (a b : Expr) : NBM Bool := do
  if a == b then return true
  if (← hasUnsafeNatOp a) || (← hasUnsafeNatOp b) ||
      (← hasBigGroundPow a) || (← hasBigGroundPow b) then return false
  isDefEqNoZeta .reducible a b

private def castType (same : Bool) (ty pf : Expr) : Expr :=
  if same then pf else mkApp2 (mkConst ``id [0]) ty pf

private partial def containsBaseAtom (haystack needle : Expr) (inExp : Bool := false) :
    NBM Bool := do
  if ← defEqSafe haystack needle then return true
  for m in #[matchAdd?, matchMul?, matchDiv?] do
    if let some (a, b) ← m haystack then
      return (← containsBaseAtom a needle inExp) || (← containsBaseAtom b needle inExp)
  if let some (a, k) ← matchPow? haystack then
    return (← containsBaseAtom a needle inExp) || (inExp && (← containsBaseAtom k needle true))
  return false

/-! ### Isolated solver primitives & relation combinators -/

private def runIsolated (prop : Expr) (tac : TacticM Unit) (clearAllProps : Bool := false) :
    NBM (Option Expr) := do
  let prop ← instantiateMVars prop
  if prop.hasExprMVar || (← hasUnsafeNatOp prop) then return none
  let s : Term.SavedState ← (saveState : TermElabM _)
  let msgs0 ← Core.getMessageLog; Core.resetMessageLog
  try
    withNewMCtxDepth do
      let g ← mkFreshExprSyntheticOpaqueMVar prop
      let mut badHyps : Array FVarId := #[]; let mut badSet : FVarIdSet := {}
      for decl? in (← getLCtx).decls do
        let some d := decl? | continue
        if d.isImplementationDetail || d.isAuxDecl then continue
        let hty ← instantiateMVars d.type
        let dep := !badSet.isEmpty && (hty.hasAnyFVar badSet.contains ||
          (d.value?.any fun v => v.hasAnyFVar badSet.contains))
        let bad ← if dep || hty.hasExprMVar then pure true
          else if ← hasUnsafeNatOp hty then pure true
          else match d.value? with
            | some v => do
              let v ← instantiateMVars v; if v.hasExprMVar then pure true else hasUnsafeNatOp v
            | none => pure false
        if bad then badHyps := badHyps.push d.fvarId; badSet := badSet.insert d.fvarId
      let mut gId ← badHyps.foldrM (init := g.mvarId!) fun id cur => cur.tryClear id
      let lctx0 ← gId.withContext getLCtx
      if badHyps.any lctx0.contains then (restoreState s : TermElabM _); return none
      if clearAllProps then
        for fv in ← gId.getNondepPropHyps do gId ← gId.tryClear fv
      let rest ← Tactic.run gId (withoutRecover tac)
      guard rest.isEmpty
      guard !(← Core.getMessageLog).hasErrors
      let pf ← instantiateMVars g
      guard (!pf.hasExprMVar && !pf.hasLevelMVar && !pf.hasSorry)
      return some (castType ((← inferType pf) == prop) prop pf)
  catch _ => (restoreState s : TermElabM _); return none
  finally Core.setMessageLog msgs0

private def mkLitLe (a b : Expr) : MetaM Expr := do
  mkAppOptM ``Nat.le_of_ble_eq_true #[some a, some b, some (← mkEqRefl (mkConst ``Bool.true))]

private def proveLitRel? (strict : Bool) (a b : ℕ) : MetaM (Option Expr) := do
  if !(if strict then a < b else a ≤ b) then return none
  let aE := if strict then mkAdd (mkNatLit a) (mkNatLit 1) else mkNatLit a
  return some (← mkLitLe aE (mkNatLit b))

private def tryOmegaProp (prop : Expr) : NBM (Option Expr) := do
  if let some (false, a, b) ← matchNatRel? prop then
    if ← defEqSafe a b then
      return some (castType (a == b) prop (← mkAppM ``Nat.le_refl #[a]))
    if natLit? a == some 0 then
      return some (castType (a == mkNatLit 0) prop (← mkAppM ``Nat.zero_le #[b]))
  runIsolated prop (evalTactic (← `(tactic| omega)))

private def exactPow2? (n : ℕ) (minP : ℕ := 2) : Option ℕ :=
  if n < 2 || n > 1048576 then none
  else let p := Nat.log2 n; if p ≥ minP && 2 ^ p == n then some p else none

private partial def collectPow2Bases (e : Expr) (inPow : Bool := false)
    (acc : Array (ℕ × ℕ) := #[]) : Array (ℕ × ℕ) :=
  if inPow then
    if let some n := natLit? e then
      match exactPow2? n with
      | some p => if !acc.contains (n, p) then acc.push (n, p) else acc
      | none => acc
    else match e.consumeMData.getAppFnArgs with
      | (``HPow.hPow, #[_, _, _, _, a, _]) | (``Nat.pow, #[a, _]) => collectPow2Bases a true acc
      | (``HMul.hMul, #[_, _, _, _, a, b]) | (``Nat.mul, #[a, b]) =>
        collectPow2Bases b true (collectPow2Bases a true acc)
      | _ => acc
  else match e.consumeMData.getAppFnArgs with
    | (``HPow.hPow, #[_, _, _, _, a, _]) | (``Nat.pow, #[a, _]) => collectPow2Bases a true acc
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``Nat.add, #[a, b])
    | (``HMul.hMul, #[_, _, _, _, a, b]) | (``Nat.mul, #[a, b]) =>
      collectPow2Bases b false (collectPow2Bases a false acc)
    | _ => acc

private def mkPow2Rewrite (B p : ℕ) : MetaM Expr :=
  withLocalDeclD `k mkNat fun k => do
    let f ← withLocalDeclD `x mkNat fun x => mkLambdaFVars #[x] (mkPow x k)
    let h1 ← mkAppOptM ``congrArg #[some mkNat, some mkNat, some (mkNatLit B),
      some (mkPow (mkNatLit 2) (mkNatLit p)), some f, some (← mkEqRefl (mkNatLit B))]
    let h2 ← mkEqSymm (← mkAppM ``Nat.pow_mul #[mkNatLit 2, mkNatLit p, k])
    mkLambdaFVars #[k] (← mkEqTrans h1 h2)

private def simpExprWith (e : Expr) (consts : Array (Name × Bool)) (extra : Array Expr := #[]) :
    MetaM Simp.Result := do
  let mut st : SimpTheorems := {}
  for (n, inv) in consts do st ← st.addConst n (inv := inv)
  for i in [:extra.size] do st ← st.add (.other (Name.mkSimple s!"_nb{i}")) #[] extra[i]!
  let ctx ← Simp.mkContext
    (config := { zeta := false, zetaDelta := false, decide := false, ground := false })
    (simpTheorems := #[st]) (congrTheorems := ← getSimpCongrTheorems)
  return (← withTransparency .reducible <| Meta.simp e ctx).1

private def simpStep (e pf : Expr) (consts : Array (Name × Bool)) (extra : Array Expr := #[]) :
    MetaM (Expr × Expr) := do
  let r ← simpExprWith e consts extra
  return (r.expr, ← mkEqTrans pf (← r.getProof))

private def closeEqGrind (a b : Expr) : NBM (Option Expr) := do
  if ← defEqSafe a b then
    return some (castType (a == b) (mkNatEq a b) (← mkAppM ``Eq.refl #[a]))
  runIsolated (mkNatEq a b)
    (withConfig (fun c => { c with zeta := false, zetaDelta := false }) <|
      evalTactic (← `(tactic| grind)))
    (clearAllProps := true)

private def powBaseConsts : Array (Name × Bool) := #[
  (``Nat.mul_pow, false), (``Nat.pow_mul, true), (``Nat.pow_one, false), (``Nat.pow_zero, false),
  (``Nat.one_pow, false), (``Nat.mul_one, false), (``Nat.one_mul, false), (``Nat.zero_mul, false),
  (``Nat.mul_zero, false), (``Nat.add_zero, false), (``Nat.zero_add, false)]

private def powAddConsts : Array (Name × Bool) := #[
  (``Nat.pow_add, false), (``Nat.pow_one, false), (``Nat.pow_zero, false)]

private def proveNatEqCore? (a b : Expr) : NBM (Option Expr) := do
  if ← defEqSafe a b then
    return some (castType (a == b) (mkNatEq a b) (← mkAppM ``Eq.refl #[a]))
  let mut pow2Pfs : Array Expr := #[]
  for (B, p) in collectPow2Bases b false (collectPow2Bases a false) do
    pow2Pfs := pow2Pfs.push (← mkPow2Rewrite B p)
  let finish (a' pfA b' pfB : Expr) : NBM (Option Expr) := do
    let some hMid ← closeEqGrind a' b' | return none
    return some (← mkEqTrans pfA (← mkEqTrans hMid (← mkEqSymm pfB)))
  let (a0, pfA0) ← simpStep a (← mkAppM ``Eq.refl #[a]) powBaseConsts pow2Pfs
  let (b0, pfB0) ← simpStep b (← mkAppM ``Eq.refl #[b]) powBaseConsts pow2Pfs
  if let some pf ← finish a0 pfA0 b0 pfB0 then return some pf
  if !(hasAnyPow a || hasAnyPow b) then return none
  let (a1, pfA1) ← simpStep a0 pfA0 powAddConsts
  let (b1, pfB1) ← simpStep b0 pfB0 powAddConsts
  finish a1 pfA1 b1 pfB1

private def proveNatEq? (a b : Expr) : NBM (Option Expr) := do
  if a == b then return some (← mkAppM ``Eq.refl #[a])
  if !(← hasUnsafeNatOp a) && !(← hasUnsafeNatOp b) then return ← proveNatEqCore? a b
  -- Abstract unsafe ground powers (or their large exponents) as opaque `ℕ` variables so `simp`,
  -- `grind`, and kernel defEq never evaluate huge `Nat.pow` terms.
  let atoms ← IO.mkRef (#[] : Array Expr)
  let addAtom (t : Expr) : NBM Unit := do
    if !(← atoms.get).contains t then atoms.modify (·.push t)
  let rec collect : ℕ → Expr → NBM Unit
    | 0, _ => pure ()
    | f + 1, e => do
      if let some (base, exp) ← matchPow? e then
        if !e.hasLooseBVars && (← hasUnsafeNatOp e) then
          if ← hasUnsafeNatOp base then collect f base; collect f exp; return
          if !exp.hasLooseBVars && !(← hasOpenFVar exp) then
            let bigExp : Bool := match ← evalSmallGroundNat? exp with
              | some v => decide (v > 2048) | none => true
            if bigExp then addAtom exp; return
          addAtom e; return
        collect f base; collect f exp; return
      for m in #[matchAdd?, matchMul?] do
        if let some (x, y) ← m e then collect f x; collect f y; return
  collect 32 a; collect 32 b
  let ps ← atoms.get
  if ps.isEmpty then return none
  let decls := ps.mapIdx fun i _ => (Name.mkSimple s!"_nbP{i}", fun _ => pure mkNat)
  withLocalDeclsD decls fun xs => do
    let rec subst : ℕ → Expr → NBM Expr
      | 0, e => pure e
      | f + 1, e => do
        for i in [:ps.size] do
          if ps[i]! == e then return xs[i]!
        let e' := e.consumeMData
        for m in #[matchAdd?, matchMul?, matchPow?] do
          if let some (x, y) ← m e' then
            return mkApp2 e'.appFn!.appFn! (← subst f x) (← subst f y)
        return e
    let a' ← subst 32 a; let b' ← subst 32 b
    if (← hasUnsafeNatOp a') || (← hasUnsafeNatOp b') then return none
    let some pf' ← proveNatEqCore? a' b' | return none
    let pfTyped := mkApp2 (mkConst ``id [0]) (mkNatEq a' b') pf'
    let pf := mkAppN (← mkLambdaFVars xs pfTyped) ps
    if (← inferType pf) == mkNatEq a b then return some pf
    return none

private partial def provePos? (e : Expr) : NBM (Option Expr) := do
  if let some n := natLit? e then
    return ← if n > 0 then proveLitRel? true 0 n else pure none
  if let some (a, b) ← matchMul? e then
    if let (some ha, some hb) := (← provePos? a, ← provePos? b) then
      return some (← mkAppM ``Nat.mul_pos #[ha, hb])
  if let some (b, k) ← matchPow? e then
    if let some hb ← provePos? b then
      return some (← mkAppOptM ``Nat.pow_pos #[some b, some k, some hb])
  if let some (a, b) ← matchAdd? e then
    if let some ha ← provePos? a then
      return some (← mkAppM ``Nat.lt_of_lt_of_le #[ha, ← mkAppM ``Nat.le_add_right #[a, b]])
    if let some hb ← provePos? b then
      return some (← mkAppM ``Nat.lt_of_lt_of_le #[hb, ← mkAppM ``Nat.le_add_left #[b, a]])
  tryOmegaProp (mkRel true (mkNatLit 0) e)

private def mkRelTrans (s1 s2 : Bool) (h1 h2 : Expr) : MetaM Expr :=
  mkAppM (match s1, s2 with
    | false, false => ``Nat.le_trans | true, false => ``Nat.lt_of_lt_of_le
    | false, true => ``Nat.lt_of_le_of_lt | true, true => ``Nat.lt_trans) #[h1, h2]

private def toLe (strict : Bool) (h : Expr) : MetaM Expr :=
  if strict then mkAppM ``Nat.le_of_lt #[h] else pure h

private def combineMulRel (wantStrict : Bool) (l1 : Expr) (s1 : Bool) (h1 : Expr)
    (r2 h2 : Expr) : NBM (Bool × Expr) := do
  if wantStrict && s1 then
    if let some hPos2 ← provePos? r2 then
      return (true, ← mkAppM ``Nat.lt_of_le_of_lt
        #[← mkAppM ``Nat.mul_le_mul_left #[l1, h2],
          ← mkAppM ``Nat.mul_lt_mul_of_pos_right #[h1, hPos2]])
  return (false, ← mkAppM ``Nat.mul_le_mul #[← toLe s1 h1, h2])

private def mkCongrMulLeft (c eqPf : Expr) : MetaM Expr := do
  let fn ← withLocalDeclD `x mkNat fun x => mkLambdaFVars #[x] (mkMul c x)
  mkAppM ``congrArg #[fn, eqPf]

private def minAbsorbExp? (strict : Bool) (c1 c2 B : ℕ) : Option ℕ :=
  if B < 2 || c2 == 0 then none
  else Id.run do
    let mut pow := B
    for k in [1:32] do
      if (if strict then c1 < c2 * pow else c1 ≤ c2 * pow) then return some k
      pow := pow * B
    return none

/-! ### Pure canonical power-monomial representation -/

private structure Mono where
  coeff : ℕ
  factors : Array (Expr × Expr)

private instance : Inhabited Mono := ⟨{ coeff := 0, factors := #[] }⟩

private def mkPowOpt (b e : Expr) : Expr :=
  if natLit? e == some 1 then b else mkPow b e

private def prodExpr (fs : Array (Expr × Expr)) : Expr :=
  if fs.isEmpty then mkNatLit 1
  else (fs.extract 0 (fs.size - 1)).foldr (fun (b, e) acc => mkMul (mkPowOpt b e) acc)
    (mkPowOpt fs.back!.1 fs.back!.2)

private def monoExpr (m : Mono) : Expr :=
  if m.factors.isEmpty then mkNatLit m.coeff
  else let p := prodExpr m.factors; if m.coeff == 1 then p else mkMul (mkNatLit m.coeff) p

private def sumExpr (ms : Array Mono) : Expr :=
  if ms.isEmpty then mkNatLit 0
  else (ms.extract 0 (ms.size - 1)).foldr (fun m acc => mkAdd (monoExpr m) acc) (monoExpr ms.back!)

private def insertFactorPure (fs : Array (Expr × Expr)) (b e : Expr) :
    NBM (Array (Expr × Expr)) := do
  let bigE ← isBigGroundExp e
  for i in [:fs.size] do
    let (b0, e0) := fs[i]!
    let eqB ← if b0 == b then pure true
      else if bigE || (← isBigGroundExp e0) then pure false else defEqSafe b0 b
    if eqB then return fs.set! i (b, mkAdd e0 e)
  return match fs.findIdx? (Expr.lt b ·.1) with
    | some i => fs.insertIdx! i (b, e) | none => fs.push (b, e)

private def mulMonoPure (m1 m2 : Mono) : NBM Mono := do
  let mut fs := m2.factors
  for (b, e) in m1.factors do fs ← insertFactorPure fs b e
  return { coeff := m1.coeff * m2.coeff, factors := fs }

private def powMonoPure (m : Mono) (k : Expr) : NBM Mono := do
  let mut fs : Array (Expr × Expr) := #[]
  for (b, e) in m.factors do
    let ek := match natLit? e, natLit? k with
      | some 1, _ => k
      | _, some 1 => e
      | some ev, some kv =>
        if ev ≤ 2048 && kv ≤ 2048 && ev * kv ≤ 2048 then mkNatLit (ev * kv) else mkMul e k
      | _, _ => mkMul e k
    fs ← insertFactorPure fs b ek
  match natLit? k with
  | some kv =>
    if m.coeff == 1 || kv == 0 then return { coeff := 1, factors := fs }
    if kv ≤ 6 && m.coeff ≤ 100000 && m.coeff ^ kv ≤ 100000 &&
        !(m.coeff == 2 && fs.any (natLit? ·.1 == some 2)) then
      return { coeff := m.coeff ^ kv, factors := fs }
  | none => if m.coeff == 1 then return { coeff := 1, factors := fs }
  if let some p := exactPow2? m.coeff then
    return { coeff := 1, factors := ← insertFactorPure fs (mkNatLit 2) (mkMul (mkNatLit p) k) }
  return { coeff := 1, factors := ← insertFactorPure fs (mkNatLit m.coeff) k }

private def addMonosPure (ms1 ms2 : Array Mono) : NBM (Array Mono) := do
  let mut out := ms2
  for m in ms1 do
    if m.coeff == 0 then continue
    let mut merged := false
    for i in [:out.size] do
      let f1 := m.factors; let f2 := out[i]!.factors
      if f1.size == f2.size then
        let eq ← (Array.range f1.size).allM fun j => do
          let (b1, e1) := f1[j]!; let (b2, e2) := f2[j]!
          if b1 == b2 && e1 == e2 then return true
          if (← isBigGroundExp e1) || (← isBigGroundExp e2) then return false
          return (← defEqSafe b1 b2) && (← defEqSafe e1 e2)
        if eq then
          out := out.set! i { out[i]! with coeff := out[i]!.coeff + m.coeff }
          merged := true; break
    if !merged then out := out.push m
  return out

private partial def toSumOfMonos (e : Expr) (expandMul : Bool := true) (inMul : Bool := false) :
    NBM (Array Mono) := do
  if let some n := natLit? e then return if n == 0 then #[] else #[{ coeff := n, factors := #[] }]
  if !(inMul && !expandMul) then
    if let some (a, b) ← matchAdd? e then
      return ← addMonosPure (← toSumOfMonos a expandMul inMul) (← toSumOfMonos b expandMul inMul)
  if let some (a, b) ← matchMul? e then
    let msA ← toSumOfMonos a expandMul true; let msB ← toSumOfMonos b expandMul true
    if msA.size * msB.size ≤ 16 then
      let mut out : Array Mono := #[]
      for mA in msA do for mB in msB do out ← addMonosPure #[← mulMonoPure mA mB] out
      return out
    return #[← mulMonoPure { coeff := 1, factors := #[(a, mkNatLit 1)] }
      { coeff := 1, factors := #[(b, mkNatLit 1)] }]
  if let some (a, k) ← matchPow? e then
    if natLit? k == some 0 then return #[{ coeff := 1, factors := #[] }]
    if let some (u, v) ← matchMul? a then
      let mU ← toSumOfMonos (mkPow u k) expandMul true
      let mV ← toSumOfMonos (mkPow v k) expandMul true
      if mU.size == 1 && mV.size == 1 then return #[← mulMonoPure mU[0]! mV[0]!]
    let msA ← toSumOfMonos a expandMul true
    if msA.size == 1 then return #[← powMonoPure msA[0]! k]
    return #[{ coeff := 1, factors := #[(a, k)] }]
  return #[{ coeff := 1, factors := #[(e, mkNatLit 1)] }]

/-! ### Context harvesting & directed monotone substitution -/

private structure NatHyp where
  strict : Bool
  lhs : Expr
  rhs : Expr
  pf : Expr
  dir : Int := 0

private instance : Inhabited NatHyp :=
  ⟨{ strict := false, lhs := default, rhs := default, pf := default }⟩

private def collectNatHyps (goalLhs : Expr) : NBM (Array NatHyp) := do
  let mut out : Array NatHyp := #[]; let mut letHyps : Array NatHyp := #[]
  for decl? in (← getLCtx).decls.toArray.reverse do
    let some d := decl? | continue
    if d.isImplementationDetail || d.isAuxDecl then continue
    let ty ← instantiateMVars d.type
    if ty.hasExprMVar then continue
    if let some (strict, a, b) ← matchNatRel? ty then
      out := out.push { strict, lhs := a, rhs := b, pf := d.toExpr }
      if strict then
        out := out.push { strict := false, lhs := a, rhs := b, pf := ← toLe true d.toExpr }
    else if d.isLet && (← isNatTy ty) then
      let v ← instantiateMVars d.value
      if !v.hasExprMVar then
        let isMPD := (← matchMul? v).isSome || (← matchPow? v).isSome || (← matchDiv? v).isSome
        if isMPD || (← matchAdd? v).isSome then
          let pf ← mkAppM ``Nat.le_refl #[v]
          letHyps := letHyps.push { strict := false, lhs := d.toExpr, rhs := v, pf, dir := 1 }
          if isMPD then
            letHyps := letHyps.push { strict := false, lhs := v, rhs := d.toExpr, pf, dir := -1 }
  out := out ++ letHyps
  let divs ← IO.mkRef (#[] : Array (Expr × Expr))
  let scanDivs (e : Expr) : NBM Unit := e.forEach fun sub => do
    if !sub.hasLooseBVars then if let some p ← matchDiv? sub then divs.modify (·.push p)
  scanDivs goalLhs
  for lh in letHyps do if lh.dir > 0 then scanDivs lh.rhs
  for (a, b) in ← divs.get do
    for lem in #[``Nat.div_le_self, ``Nat.div_mul_le_self] do
      let pf ← mkAppM lem #[a, b]
      if let some (_, la, ra) ← matchNatRel? (← inferType pf) then
        out := out.push { strict := false, lhs := la, rhs := ra, pf }
  return out

private partial def monoRewrite (e src dst h : Expr) (rev : Bool := false)
    (exactOnly : Bool := false) : NBM (Option (Expr × Expr)) := do
  if e == dst then return none
  if e == src then return some (dst, h)
  if !exactOnly then if ← defEqSafe e src then
    return some (dst, castType false (if rev then mkRel false dst e else mkRel false e dst) h)
  let rwBin (a b : Expr) (mk : Expr → Expr → Expr) (rL rR rB : Name) (lSwap : Bool) :
      NBM (Option (Expr × Expr)) := do
    match (← monoRewrite a src dst h rev exactOnly), (← monoRewrite b src dst h rev exactOnly) with
    | none, none => return none
    | some (a', ha), none =>
      return some (mk a' b, ← mkAppM rL (if lSwap then #[b, ha] else #[ha, b]))
    | none, some (b', hb) =>
      return some (mk a b', ← mkAppM rR (if lSwap then #[a, hb] else #[hb, a]))
    | some (a', ha), some (b', hb) => return some (mk a' b', ← mkAppM rB #[ha, hb])
  if let some (a, b) ← matchAdd? e then
    return ← rwBin a b mkAdd ``Nat.add_le_add_right ``Nat.add_le_add_left ``Nat.add_le_add false
  if let some (a, b) ← matchMul? e then
    return ← rwBin a b mkMul ``Nat.mul_le_mul_right ``Nat.mul_le_mul_left ``Nat.mul_le_mul true
  if let some (a, k) ← matchPow? e then
    let ex := exactOnly || (← isBigGroundExp k)
    let ra? ← monoRewrite a src dst h rev ex
    let rk? ← if rev || hasPow dst then pure none else monoRewrite k src dst h rev ex
    match ra?, rk? with
    | none, none => return none
    | some (a', ha), none => return some (mkPow a' k, ← mkAppM ``Nat.pow_le_pow_left #[ha, k])
    | none, some (k', hk) =>
      if let some hp ← provePos? a then
        return some (mkPow a k', ← mkAppM ``Nat.pow_le_pow_right #[hp, hk])
    | some (a', ha), some (k', hk) =>
      let h1 ← mkAppM ``Nat.pow_le_pow_left #[ha, k]
      if let some hp ← provePos? a' then
        let h2 ← mkAppM ``Nat.pow_le_pow_right #[hp, hk]
        return some (mkPow a' k', ← mkAppM ``Nat.le_trans #[h1, h2])
      return some (mkPow a' k, h1)
  return none

private partial def monoRewriteStrict (e src dst h : Expr) : NBM (Option (Expr × Expr)) := do
  if ← defEqSafe e src then return some (dst, castType (e == src) (mkRel true e dst) h)
  if let some (a, b) ← matchMul? e then
    if let some (a', ha) ← monoRewriteStrict a src dst h then
      if let some hb ← provePos? b then
        return some (mkMul a' b, ← mkAppM ``Nat.mul_lt_mul_of_pos_right #[ha, hb])
    if let some (b', hb) ← monoRewriteStrict b src dst h then
      if let some ha ← provePos? a then
        return some (mkMul a b', ← mkAppM ``Nat.mul_lt_mul_of_pos_left #[hb, ha])
  return none

private def monoSubstLhs (lhs rhs : Expr) (hyps : Array NatHyp) (skipStrictSrc : Bool := false) :
    NBM (Expr × Expr) := do
  let isComp (e : Expr) : Bool := e.isApp && (natLit? e).isNone
  let rank (i : ℕ) : ℕ :=
    (if hasPow hyps[i]!.rhs then 0 else 2) + (if isComp hyps[i]!.lhs then 0 else 1)
  let order := (Array.range hyps.size).qsort fun i j =>
    rank i < rank j || (rank i == rank j && i < j)
  let mut cur := lhs; let mut pf ← mkAppM ``Nat.le_refl #[lhs]; let mut used : Array ℕ := #[]
  for _ in [:8] do
    let mut progressed := false
    for idx in order do
      let hyp := hyps[idx]!
      if hyp.strict || hyp.dir < 0 || used.contains idx || (natLit? hyp.lhs).isSome then continue
      if skipStrictSrc then
        if ← hyps.anyM fun h => do
            if h.strict then defEqSafe h.lhs hyp.lhs else return false then
          continue
      if (← containsBaseAtom rhs hyp.lhs (hyp.dir != 0)) ||
          (← containsBaseAtom hyp.rhs hyp.lhs (hyp.dir != 0)) then continue
      if let some (next, step) ← monoRewrite cur hyp.lhs hyp.rhs hyp.pf then
        cur := next; pf ← mkAppM ``Nat.le_trans #[pf, step]
        used := used.push idx; progressed := true; break
    if !progressed then break
  return (cur, pf)

/-! ### Monomial & sum-of-products domination solver -/

private def bridgeEqRel (strict : Bool) (lhs eL eR rhs pf : Expr) : NBM (Option Expr) := do
  let some hL ← proveNatEq? lhs eL | return none
  let some hR ← proveNatEq? eR rhs | return none
  let h1 ← mkRelTrans false strict (← mkAppM ``Nat.le_of_eq #[hL]) pf
  return some (← mkRelTrans strict false h1 (← mkAppM ``Nat.le_of_eq #[hR]))

mutual

private partial def proveRel (depth : ℕ) (hyps : Array NatHyp) (strict : Bool) (lhs rhs : Expr)
    (allowBranch : Bool := true) (subBudget : ℕ := 2) : NBM (Option Expr) := do
  for hyp in hyps do
    if (!strict || hyp.strict) then
      if (← defEqSafe hyp.lhs lhs) && (← defEqSafe hyp.rhs rhs) then
        let pf ← if strict then pure hyp.pf else toLe hyp.strict hyp.pf
        return some (castType (hyp.lhs == lhs && hyp.rhs == rhs) (mkRel strict lhs rhs) pf)
  if let some pf ← tryOmegaProp (mkRel strict lhs rhs) then return some pf
  if depth == 0 then return none
  if !strict then
    if let some (b, c) ← matchDiv? rhs then
      if let some hpos ← provePos? c then
        if let some hmul ←
            proveRel (depth - 1) hyps false (mkMul lhs c) b allowBranch subBudget then
          let iff ← mkAppOptM ``Nat.le_div_iff_mul_le #[some c, some lhs, some b, some hpos]
          return some (← mkAppM ``Iff.mpr #[iff, hmul])
  if let some pf ← proveNormalized depth hyps strict lhs rhs false 0 then return some pf
  if strict then
    let (lhs1, hsub1) ← monoSubstLhs lhs rhs hyps (skipStrictSrc := true)
    for hyp in hyps do
      if !hyp.strict || (natLit? hyp.lhs).isSome then continue
      if (← containsBaseAtom rhs hyp.lhs) || (← containsBaseAtom hyp.rhs hyp.lhs) then continue
      if let some (lhs2, hst) ← monoRewriteStrict lhs1 hyp.lhs hyp.rhs hyp.pf then
        if let some pf2 ← proveRel (depth - 1) hyps false lhs2 rhs false subBudget then
          return some (← mkRelTrans true false (← mkRelTrans false true hsub1 hst) pf2)
  let (lhs', hsub) ← monoSubstLhs lhs rhs hyps
  if lhs != lhs' then
    if let some pf2 ← proveRel (depth - 1) hyps strict lhs' rhs allowBranch subBudget then
      return some (← mkRelTrans false strict hsub pf2)
  if subBudget > 0 then
    if let some pf ← proveNormalized depth hyps strict lhs rhs true subBudget then return some pf
  if allowBranch then
    for hyp in hyps do
      if hyp.strict || hyp.dir < 0 || (natLit? hyp.lhs).isSome then continue
      if (← containsBaseAtom rhs hyp.lhs (hyp.dir != 0)) ||
          (← containsBaseAtom hyp.rhs hyp.lhs (hyp.dir != 0)) then continue
      if let some (lhs1, hstep) ← monoRewrite lhs hyp.lhs hyp.rhs hyp.pf then
        if lhs != lhs1 && lhs1 != lhs' then
          if let some pf2 ← proveRel (depth - 1) hyps strict lhs1 rhs false (min subBudget 1) then
            return some (← mkRelTrans false strict hstep pf2)
    for hyp in hyps do
      if hyp.strict || hyp.dir > 0 || (natLit? hyp.rhs).isSome || (natLit? hyp.lhs).isSome then
        continue
      if (← containsBaseAtom lhs hyp.rhs (hyp.dir != 0)) ||
          (← containsBaseAtom hyp.lhs hyp.rhs (hyp.dir != 0)) then continue
      if let some (rhs', hrhs) ← monoRewrite rhs hyp.rhs hyp.lhs hyp.pf (rev := true) then
        if rhs != rhs' then
          if let some pf2 ←
              proveRel (depth - 1) hyps strict lhs rhs' (hyp.dir < 0) (min subBudget 1) then
            return some (← mkRelTrans strict false pf2 hrhs)
  return none

private partial def proveNormalized (depth : ℕ) (hyps : Array NatHyp) (strict : Bool)
    (lhs rhs : Expr) (subProdOnly : Bool := false) (subBudget : ℕ := 0) : NBM (Option Expr) := do
  let mut prevPair : Option (Expr × Expr) := none
  for expandMul in (if subProdOnly then #[false] else #[false, true]) do
    let msL ← toSumOfMonos lhs expandMul; let msR ← toSumOfMonos rhs expandMul
    let eL := sumExpr msL; let eR := sumExpr msR
    if prevPair == some (eL, eR) then continue
    prevPair := some (eL, eR)
    if !subProdOnly then
      if let some pf ← tryOmegaProp (mkRel strict eL eR) then
        if let some res ← bridgeEqRel strict lhs eL eR rhs pf then return some res
      if let some pf ← proveSumRel depth hyps strict msL msR then
        if let some res ← bridgeEqRel strict lhs eL eR rhs pf then return some res
      if !strict then
        for hyp in hyps do
          if !hyp.strict then
            if ← defEqSafe hyp.rhs rhs then
              if ← defEqSafe eL (sumExpr (← toSumOfMonos hyp.lhs expandMul)) then
                if let some hEq ← proveNatEq? lhs hyp.lhs then
                  let pf ← mkAppM ``Nat.le_trans #[← mkAppM ``Nat.le_of_eq #[hEq], hyp.pf]
                  return some (castType (hyp.rhs == rhs) (mkRel false lhs rhs) pf)
    if msL.size == 1 && subProdOnly && depth > 1 && subBudget > 0 then
      let mL := msL[0]!
      if mL.coeff > 0 then
        for hyp in hyps do
          if hyp.strict || hyp.dir < 0 || (natLit? hyp.lhs).isSome then continue
          let msH ← toSumOfMonos hyp.lhs false
          if msH.size != 1 then continue
          let mH := msH[0]!
          if mH.coeff == 0 || mH.factors.isEmpty then continue
          if ← containsBaseAtom hyp.rhs hyp.lhs then continue
          if !(← mH.factors.allM fun (bH, _) =>
              mL.factors.anyM fun (bL, _) => defEqSafe bL bH) then continue
          let dropsAtom ← mH.factors.anyM fun (bH, eH) => do
            if !(← containsBaseAtom rhs bH) && !(← containsBaseAtom hyp.rhs bH) then return true
            if (natLit? bH).isSome && (natLit? eH).isNone then
              if !(← containsBaseAtom rhs eH true) && !(← containsBaseAtom hyp.rhs eH true) then
                return true
            return false
          if !dropsAtom then continue
          let isNonTrivH := mH.factors.size ≥ 2 || mH.coeff > 1 ||
            (mH.factors.size == 1 && natLit? mH.factors[0]!.2 != some 1)
          let exps := if subBudget == 1 then (if isNonTrivH then #[1] else #[])
            else if isNonTrivH then #[1, 2] else #[2]
          for c in exps do
            if mH.coeff > 1 && (mH.coeff > 100000 || mH.coeff ^ c > 100000) then continue
            let mHc ← if c == 1 then pure mH else powMonoPure mH (mkNatLit c)
            let mut qFs := mL.factors; let mut ok := true; let mut exactMatch := true
            for (bH, eH) in mHc.factors do
              let some idx ← qFs.findIdxM? fun (bL, _) => defEqSafe bL bH | ok := false; break
              let (bL, eL) := qFs[idx]!
              if ← defEqSafe eL eH then qFs := qFs.eraseIdx! idx
              else if (← tryOmegaProp (mkRel false eH eL)).isSome then
                if (← tryOmegaProp (mkRel false eL eH)).isSome then qFs := qFs.eraseIdx! idx
                else qFs := qFs.set! idx (bL, mkSub eL eH); exactMatch := false
              else ok := false; break
            if !ok then break
            let qE := monoExpr { coeff := (mL.coeff + mHc.coeff - 1) / mHc.coeff, factors := qFs }
            let (hLhs, hRhs, hPf) ← if c == 1 then pure (hyp.lhs, hyp.rhs, hyp.pf)
              else
                let cL := mkNatLit c
                pure (mkPow hyp.lhs cL, mkPow hyp.rhs cL,
                  ← mkAppM ``Nat.pow_le_pow_left #[hyp.pf, cL])
            if let some h1 ← proveNormalized (depth - 1) hyps false lhs (mkMul qE hLhs) false 0 then
              let h12 ← mkAppM ``Nat.le_trans #[h1, ← mkAppM ``Nat.mul_le_mul_left #[qE, hPf]]
              if let some h3 ←
                  proveRel (depth - 1) hyps strict (mkMul qE hRhs) rhs false (subBudget - 1) then
                return some (← mkRelTrans false strict h12 h3)
            if exactMatch then break
  return none

private partial def proveSumRel (depth : ℕ) (hyps : Array NatHyp) (strict : Bool)
    (msL msR : Array Mono) : NBM (Option Expr) := do
  if msL.isEmpty || msR.isEmpty then return none
  if msL.size == 1 && msR.size == 1 then return ← proveMonoRel depth hyps strict msL[0]! msR[0]!
  if !strict then if let some pf ← proveSumByBudget depth hyps msL msR then return some pf
  if msR.size == 1 then return ← proveSumByPowSplit depth hyps strict msL msR[0]!
  return none

private partial def proveSumByBudget (depth : ℕ) (hyps : Array NatHyp)
    (msL msR : Array Mono) : NBM (Option Expr) := do
  let subDepth := min depth 2
  let mut rem := msR.map (·.coeff)
  let mut matched : Array (ℕ × ℕ × Expr) := #[]
  for mL in msL do
    let mut found : Option (ℕ × ℕ × Expr) := none
    for j in [:msR.size] do
      if rem[j]! == 0 then continue
      let cands := if mL.coeff ≤ rem[j]! && mL.coeff > 0 then #[mL.coeff, 1, rem[j]!]
        else #[1, rem[j]!]
      for u in cands do
        if u > rem[j]! || u == 0 then continue
        let targetM : Mono := { coeff := u, factors := msR[j]!.factors }
        if let some pf ← proveMonoRel subDepth hyps false mL targetM then
          found := some (j, u, pf); break
      if found.isSome then break
    let some (j, u, pf) := found | return none
    rem := rem.set! j (rem[j]! - u); matched := matched.push (j, u, pf)
  let rec buildSum (i : ℕ) : NBM (Expr × Expr) := do
    let (j, u, pf) := matched[i]!; let bE := monoExpr { coeff := u, factors := msR[j]!.factors }
    if i + 1 == msL.size then return (bE, pf)
    let (rE, rPf) ← buildSum (i + 1)
    return (mkAdd bE rE, ← mkAppM ``Nat.add_le_add #[pf, rPf])
  let (bSum, hSum) ← buildSum 0
  let some hTail ← tryOmegaProp (mkRel false bSum (sumExpr msR)) | return none
  return some (← mkAppM ``Nat.le_trans #[hSum, hTail])

private partial def proveSumByPowSplit (depth : ℕ) (hyps : Array NatHyp) (strict : Bool)
    (msL : Array Mono) (mR : Mono) : NBM (Option Expr) := do
  let totalCoeff := msL.foldl (fun acc m => acc + m.coeff) 0
  if msL.size ≤ 1 || mR.coeff == 0 || totalCoeff == 0 then return none
  let subDepth := min depth 2
  for idx in [:mR.factors.size] do
    let (b, e) := mR.factors[idx]!
    let some B := natLit? b | continue
    let some k := minAbsorbExp? strict totalCoeff mR.coeff B | continue
    let kLit := mkNatLit k
    let some _ ← tryOmegaProp (mkRel false kLit e) | continue
    let splitFs := mR.factors.set! idx (b, mkSub e kLit)
    let mut pfs : Array (Expr × Expr) := #[]
    for mL in msL do
      let termTarget : Mono := { coeff := mL.coeff, factors := splitFs }
      if let some pf ← proveMonoRel subDepth hyps false mL termTarget then
        pfs := pfs.push (monoExpr termTarget, pf)
      else break
    if pfs.size != msL.size then continue
    let rec sumCopies (i : ℕ) : NBM (Expr × Expr) := do
      let (tE, tPf) := pfs[i]!; if i + 1 == pfs.size then return (tE, tPf)
      let (rE, rPf) ← sumCopies (i + 1)
      return (mkAdd tE rE, ← mkAppM ``Nat.add_le_add #[tPf, rPf])
    let (copiesE, hCopies) ← sumCopies 0
    let lhsSplit : Mono := { coeff := totalCoeff, factors := splitFs }
    let some hCopiesLe ← tryOmegaProp (mkRel false copiesE (monoExpr lhsSplit)) | continue
    if let some h2 ← proveMonoRel subDepth hyps strict lhsSplit mR then
      return some (← mkRelTrans false strict (← mkAppM ``Nat.le_trans #[hCopies, hCopiesLe]) h2)
  return none

private partial def matchFactorPair (depth : ℕ) (hyps : Array NatHyp)
    (sameBaseOnly : Bool) (bL eL bR eR : Expr) : NBM (Option Expr) := do
  let big ← (· || ·) <$> isBigGroundExp eL <*> isBigGroundExp eR
  let eqB ← if bL == bR then pure true else if big then pure false else defEqSafe bL bR
  let eqE ← if eL == eR then pure true else if big then pure false else defEqSafe eL eR
  if eqB then
    if eqE then return some (← mkAppM ``Nat.le_refl #[mkPow bL eL])
    if let some hEq ← tryOmegaProp (mkNatEq eL eR) then
      let fn ← withLocalDeclD `x mkNat fun x => mkLambdaFVars #[x] (mkPow bL x)
      return some (← mkAppM ``Nat.le_of_eq #[← mkAppM ``congrArg #[fn, hEq]])
    if let some hBpos ← provePos? bL then
      if let some hLe ← proveRel (depth - 1) hyps false eL eR then
        return some (← mkAppM ``Nat.pow_le_pow_right #[hBpos, hLe])
    return none
  if sameBaseOnly then return none
  if let some hB ← proveRel (depth - 1) hyps false bL bR then
    let h1 ← mkAppM ``Nat.pow_le_pow_left #[hB, eL]
    if eqE then return some h1
    if let some hRpos ← provePos? bR then
      if let some hExp ← proveRel (depth - 1) hyps false eL eR then
        return some (← mkAppM ``Nat.le_trans #[h1, ← mkAppM ``Nat.pow_le_pow_right #[hRpos, hExp]])
  return none

private partial def proveMonoRel (depth : ℕ) (hyps : Array NatHyp) (strict : Bool)
    (m1 m2 : Mono) : NBM (Option Expr) := do
  let mut usedR := Array.replicate m2.factors.size false
  let mut usedL := Array.replicate m1.factors.size false
  let mut pairs : Array (ℕ × Option ℕ × Expr) := #[]
  let mut cAbsorbed : Option (ℕ × Option ℕ × Bool × Expr) := none
  let c1Lit := mkNatLit m1.coeff; let c2Lit := mkNatLit m2.coeff
  -- Pass 0: absorb constant into a literal `B ≥ 2` or bounded variable `bR` (`c1 ≤/< c2 * bR^k`).
  if (if strict then m1.coeff ≥ m2.coeff else m1.coeff > m2.coeff) then
    for rIdx in [:m2.factors.size] do
      let (bR, eR) := m2.factors[rIdx]!; let bigR ← isBigGroundExp eR
      let matchL? ← (Array.range m1.factors.size).findM? fun i => do
        if usedL[i]! then return false
        let (bL, eL) := m1.factors[i]!
        if bL == bR then return true
        if bigR || (← isBigGroundExp eL) then return false else defEqSafe bL bR
      for absSt in (if strict then #[true, false] else #[false]) do
        let (k, bPowK, hLit) ← match natLit? bR with
          | some B =>
            let some k := minAbsorbExp? absSt m1.coeff m2.coeff B | continue
            let bPowK := mkPow bR (mkNatLit k)
            let lhsLit := if absSt then mkAdd c1Lit (mkNatLit 1) else c1Lit
            pure (k, bPowK, ← mkLitLe lhsLit (mkMul c2Lit bPowK))
          | none =>
            let mut varAbs? : Option (ℕ × Expr × Expr) := none
            if let some hLit1 ← tryOmegaProp (mkRel absSt c1Lit (mkMul c2Lit bR)) then
              let hEq1 ← mkCongrMulLeft c2Lit (← mkEqSymm (← mkAppM ``Nat.pow_one #[bR]))
              varAbs? := some (1, mkPow bR (mkNatLit 1),
                ← mkRelTrans absSt false hLit1 (← mkAppM ``Nat.le_of_eq #[hEq1]))
            else if !absSt then
              for hyp in hyps do
                if hyp.strict then continue
                let some lb := natLit? hyp.lhs | continue
                if m1.coeff > m2.coeff * lb then continue
                if let some (hb, hk) ← matchPow? hyp.rhs then if let some kv := natLit? hk then
                  if kv ≥ 2 && (hb == bR || (!(← isBigGroundExp hk) && (← defEqSafe hb bR))) then
                    let some hC ← proveLitRel? false m1.coeff (m2.coeff * lb) | continue
                    let hMul ← mkAppM ``Nat.mul_le_mul_left #[c2Lit, hyp.pf]
                    varAbs? := some (kv, hyp.rhs, ← mkAppM ``Nat.le_trans #[hC, hMul]); break
            let some res := varAbs? | continue
            pure res
        let kLit := mkNatLit k
        let some hBpos ← provePos? bR | continue
        let res? ← match matchL? with
          | some lIdx =>
            let eL := m1.factors[lIdx]!.2
            if let some hExp ← proveRel (depth - 1) hyps false (mkAdd kLit eL) eR then
              let bPowL := mkPow bR eL
              let hS1 ← if absSt then
                mkAppM ``Nat.mul_lt_mul_of_pos_right
                  #[hLit, ← mkAppOptM ``Nat.pow_pos #[some bR, some eL, some hBpos]]
              else mkAppM ``Nat.mul_le_mul_right #[bPowL, hLit]
              let hEq ← mkEqTrans (← mkAppM ``Nat.mul_assoc #[c2Lit, bPowK, bPowL])
                (← mkCongrMulLeft c2Lit (← mkEqSymm (← mkAppM ``Nat.pow_add #[bR, kLit, eL])))
              let hS2 ← mkAppM ``Nat.mul_le_mul_left
                #[c2Lit, ← mkAppM ``Nat.pow_le_pow_right #[hBpos, hExp]]
              pure (some (← mkRelTrans absSt false
                (← mkRelTrans absSt false hS1 (← mkAppM ``Nat.le_of_eq #[hEq])) hS2))
            else pure none
          | none =>
            if let some hExp ← proveRel (depth - 1) hyps false kLit eR then
              let hS2 ← mkAppM ``Nat.mul_le_mul_left
                #[c2Lit, ← mkAppM ``Nat.pow_le_pow_right #[hBpos, hExp]]
              pure (some (← mkRelTrans absSt false hLit hS2))
            else pure none
        if let some pf := res? then
          cAbsorbed := some (rIdx, matchL?, absSt, pf); usedR := usedR.set! rIdx true
          if let some lIdx := matchL? then usedL := usedL.set! lIdx true
          break
      if cAbsorbed.isSome then break
  if cAbsorbed.isNone && m1.coeff > m2.coeff then return none
  -- Pass 1 (same base) then Pass 2 (monotone base/exponent).
  for sameBaseOnly in #[true, false] do
    for lIdx in [:m1.factors.size] do
      if usedL[lIdx]! then continue
      let (bL, eL) := m1.factors[lIdx]!
      for rIdx in [:m2.factors.size] do
        if usedR[rIdx]! then continue
        let (bR, eR) := m2.factors[rIdx]!
        if let some hp ← matchFactorPair depth hyps sameBaseOnly bL eL bR eR then
          usedL := usedL.set! lIdx true; usedR := usedR.set! rIdx true
          pairs := pairs.push (rIdx, some lIdx, hp); break
  if usedL.any (!·) then
    if depth ≥ 2 then
      for lIdx in [:m1.factors.size] do
        if usedL[lIdx]! then continue
        let bL := m1.factors[lIdx]!.1
        for (bR, _) in m2.factors do
          if ← defEqSafe bL bR then continue
          if let some hB ← tryOmegaProp (mkRel false bL bR) then
            if let some (e1', hStep) ← monoRewrite (monoExpr m1) bL bR hB then
              if let some pf2 ← proveRel (depth - 1) hyps strict e1' (monoExpr m2) false 0 then
                return some (← mkRelTrans false strict hStep pf2)
    return none
  -- Pass 3: excess RHS factors must be positive.
  for rIdx in [:m2.factors.size] do
    if usedR[rIdx]! then continue
    let some hPos ← provePos? (mkPow m2.factors[rIdx]!.1 m2.factors[rIdx]!.2) | return none
    pairs := pairs.push (rIdx, none, hPos)
  let pairMap := pairs.foldl (fun mp (r, ol, pf) => mp.insert r (ol, pf))
    ({} : Std.HashMap ℕ (Option ℕ × Expr))
  let nonAbsR := (Array.range m2.factors.size).filter fun r =>
    match cAbsorbed with | some (ra, _, _, _) => r != ra | none => true
  let rec buildRest (k : ℕ) : NBM (Option (Expr × Expr × Expr)) := do
    if h : k < nonAbsR.size then
      let r := nonAbsR[k]
      let rFac := mkPow m2.factors[r]!.1 m2.factors[r]!.2
      let some (ol, fPf) := pairMap.get? r | return none
      let some (restL, restR, restPf) ← buildRest (k + 1) | return none
      match ol with
      | some lIdx =>
        let lFac := mkPow m1.factors[lIdx]!.1 m1.factors[lIdx]!.2
        return some (mkMul lFac restL, mkMul rFac restR, ← mkAppM ``Nat.mul_le_mul #[fPf, restPf])
      | none =>
        let hAbs ← mkAppM ``Nat.le_mul_of_pos_left #[restR, fPf]
        return some (restL, mkMul rFac restR, ← mkAppM ``Nat.le_trans #[restPf, hAbs])
    else let one := mkNatLit 1; return some (one, one, ← mkAppM ``Nat.le_refl #[one])
  let some (restL, restR, restPf) ← buildRest 0 | return none
  let (headL, headR, headSt, headPf) ← match cAbsorbed with
    | some (rAbs, absL?, absSt, absPf) =>
      let hR := mkMul c2Lit (mkPow m2.factors[rAbs]!.1 m2.factors[rAbs]!.2)
      let hL := match absL? with
        | some lIdx => mkMul c1Lit (mkPow m1.factors[lIdx]!.1 m1.factors[lIdx]!.2)
        | none => c1Lit
      pure (hL, hR, absSt, absPf)
    | none =>
      let wantSt := strict && m1.coeff < m2.coeff
      let some hC ← proveLitRel? wantSt m1.coeff m2.coeff | return none
      pure (c1Lit, c2Lit, wantSt, hC)
  let (combSt, combPf) ← combineMulRel strict headL headSt headPf restR restPf
  if strict && !combSt then return none
  bridgeEqRel strict (monoExpr m1) (mkMul headL restL) (mkMul headR restR) (monoExpr m2) combPf

end

/-! ### Tactic entry point -/

/-- Close a nonlinear monotone inequality `lhs ≤ rhs` or `lhs < rhs` on `ℕ` built from `+`, `*`,
`^`, and `/`, using hypotheses in context and optional hint terms `nat_bound [h₁, h₂, …]`. -/
syntax (name := natBoundTac) "nat_bound" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| nat_bound $[ [ $hints,* ] ]?) => withMainContext do
    let g ← getMainGoal; let target ← instantiateMVars (← g.getType)
    let instCache ← IO.mkRef ({} : NBState)
    let some (strict, lhs, rhs) ← (matchNatRel? target).run instCache
      | throwError "nat_bound expects a `ℕ` inequality (`≤` or `<`), got{indentExpr target}"
    let saved ← saveState; let msgs0 ← Core.getMessageLog; Core.resetMessageLog
    let pf? ← try
      withNewMCtxDepth do
        let hintExprs ← match hints with
          | none => pure #[]
          | some ts => withoutRecover <| Term.withoutErrToSorry do
              ts.getElems.mapM fun t => do
                let e ← instantiateMVars (← elabTerm t none)
                Term.synthesizeSyntheticMVarsNoPostponing
                let e ← instantiateMVars e
                if e.hasSorry then throwError "hint contains sorry"
                return (e, ← instantiateMVars (← inferType e))
        if (← Core.getMessageLog).hasErrors then return none
        let innerG ← mkFreshExprSyntheticOpaqueMVar target
        let mut gId := innerG.mvarId!
        let mut cleared : FVarIdSet := {}
        for fv in ← gId.getNondepPropHyps do
          if (← gId.withContext do instantiateMVars (← fv.getType)).hasExprMVar then
            gId ← gId.tryClear fv; cleared := cleared.insert fv
        for i in [:hintExprs.size] do
          let (h, hTy) := hintExprs[i]!
          let ok := !h.hasExprMVar && !h.hasLevelMVar && !hTy.hasExprMVar && !hTy.hasLevelMVar &&
            !hTy.hasSorry && !h.hasAnyFVar cleared.contains && !hTy.hasAnyFVar cleared.contains
          if ok then if ← gId.withContext (isProp hTy) then
            gId := (← gId.note (Name.mkSimple s!"_nbHint{i}") h hTy).2
        let res? ← gId.withContext do
          (proveRel 4 (← (collectNatHyps lhs).run instCache) strict lhs rhs).run instCache
        let some pf := res? | return none
        let pfTy ← gId.withContext do inferType pf
        let tyOk ← gId.withContext do
          if pfTy == target then return true
          if (← (hasUnsafeNatOp pfTy).run instCache) ||
              (← (hasUnsafeNatOp target).run instCache) then
            match (← (matchNatRel? pfTy).run instCache),
                (← (matchNatRel? target).run instCache) with
            | some (s1, a1, b1), some (s2, a2, b2) => return s1 == s2 && a1 == a2 && b1 == b2
            | _, _ => return false
          withNewMCtxDepth <| withTransparency .instances <| isDefEq pfTy target
        guard tyOk
        gId.assign pf
        let finalPf ← instantiateMVars innerG
        guard (!finalPf.hasExprMVar && !finalPf.hasLevelMVar && !finalPf.hasSorry)
        guard !(← Core.getMessageLog).hasErrors
        return some finalPf
    catch _ => pure none
    finally Core.setMessageLog msgs0
    match pf? with
    | some pf => g.assign pf; replaceMainGoal []
    | none =>
      restoreState saved
      throwError "nat_bound could not prove{indentExpr target}"

end Cslib.Tactic.NatBound

end
