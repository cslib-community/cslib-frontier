/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public meta import CslibFrontier.Tactic.NatLog.Saturate

/-!
# Composable base-`b` exponential bound synthesis for `nat_log`

Synthesizes upper bounds `e ≤ b ^ u` (or `e < b ^ u`) and lower bounds `b ^ l ≤ e` recursively
using a pre-cached table of local `ℕ` inequality hypotheses, then discharges `lhs ≤ rhs` or
`lhs < rhs` via `b ^ u ≤ b ^ l` / `b ^ u < b ^ l`.
-/

public meta section

namespace Cslib.Tactic.NatLog

open Lean Meta Elab Tactic

private def weakenStrict (isSt : Bool) (pf : Expr) : MetaM Expr :=
  if isSt then mkAppM ``Nat.le_of_lt #[pf] else pure pf

private def lookupUpperPow? (ineqHyps : Array (Bool × Expr × Expr × Expr)) (b e : Expr) :
    MetaM (Option (Expr × Bool × Expr)) := do
  for (isSt, l, r, pf) in ineqHyps do
    if ← defEq l e then
      if let some (b', u) ← parseNatPow? r then
        if ← defEq b' b then return some (u, isSt, pf)
  return none

private def lookupLowerPow? (ineqHyps : Array (Bool × Expr × Expr × Expr)) (b e : Expr) :
    MetaM (Option (Expr × Expr)) := do
  for (isSt, l, r, pf) in ineqHyps do
    if ← defEq r e then
      if let some (b', exp) ← parseNatPow? l then
        if ← defEq b' b then return some (exp, ← weakenStrict isSt pf)
  return none

private def findAtomFor (arr : Array (Expr × Expr × Expr)) (b x : Expr) :
    MetaM (Option (Expr × Expr)) := do
  for (b', x', atomE) in arr do if ← andM (defEq b' b) (defEq x' x) then return some (x', atomE)
  return none

private def findSizeAtom (arr : Array (Expr × Expr)) (x : Expr) :
    MetaM (Option (Expr × Expr)) := do
  for (x', atomE) in arr do if ← defEq x' x then return some (x', atomE)
  return none

/-- Synthesize `(u, isStrict, pf)` with `pf : e ≤ b ^ u` (or `e < b ^ u` when `isStrict`),
reusing precomputed `ineqHyps` across recursive calls. -/
private partial def upperPow (ineqHyps : Array (Bool × Expr × Expr × Expr))
    (b : Expr) (hb? : Option Expr) (hb0 : Expr)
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
  if let some res ← lookupUpperPow? ineqHyps b e then return some res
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
    for (isSt, l, r, pf) in ineqHyps do
      if !(← defEq l e) then continue
      if let some (u, sR, pR) ←
          upperPow ineqHyps b hb? hb0 atoms rhsAtoms (wantStrict && !isSt) (fuel - 1) r
            (visited.push e) allowSelf then
        if isSt then
          return some (u, true, ← app2 ``Nat.lt_of_lt_of_le pf (← weakenStrict sR pR))
        else if sR then return some (u, true, ← app2 ``Nat.lt_of_le_of_lt pf pR)
        else return some (u, false, ← app2 ``Nat.le_trans pf pR)
    return none
  if let some res ← chainLocal false then return some res
  if let some (x, y) ← parseNatMul? e then
    let some (u, sX, pX) ←
        upperPow ineqHyps b hb? hb0 atoms rhsAtoms false (fuel - 1) x visited allowSelfPow
      | return none
    let some (v, sY, pY) ←
        upperPow ineqHyps b hb? hb0 atoms rhsAtoms (wantStrict && !sX) (fuel - 1) y visited
          allowSelfPow
      | return none
    let (u, sX, pX) ←
      if wantStrict && !sX && !sY then
        pure ((← upperPow ineqHyps b hb? hb0 atoms rhsAtoms true (fuel - 1) x visited
          allowSelfPow).getD (u, sX, pX))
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
        upperPow ineqHyps b hb? hb0 atoms rhsAtoms wantStrict (fuel - 1) x visited allowSelfPow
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
          (← upperPow ineqHyps b hb? hb0 atoms rhsAtoms false (fuel - 1) x visited allowSelfPow,
           ← upperPow ineqHyps b hb? hb0 atoms rhsAtoms false (fuel - 1) y visited
             allowSelfPow) then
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
    if let some res ← upperPow ineqHyps b hb? hb0 atoms rhsAtoms wantStrict (fuel - 1) e' visited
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

/-- Synthesize `(l, pf)` with `pf : b ^ l ≤ e`, reusing precomputed `ineqHyps` across recursive
calls. -/
private partial def lowerPow (ineqHyps : Array (Bool × Expr × Expr × Expr))
    (b : Expr) (atoms : Atoms) (fuel : ℕ) (e : Expr) :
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
  if let some res ← lookupLowerPow? ineqHyps b e then return some res
  if let some (x, y) ← parseNatMul? e then
    let some (l1, p1) ← lowerPow ineqHyps b atoms (fuel - 1) x | return none
    let some (l2, p2) ← lowerPow ineqHyps b atoms (fuel - 1) y | return none
    return some (mkAdd l1 l2, ← mkLeOfEqLe
      (← mkAppM ``Nat.pow_add #[b, l1, l2]) (← mkAppM ``Nat.mul_le_mul #[p1, p2]))
  if let some (x, k) ← parseNatPow? e then
    let some (l, p) ← lowerPow ineqHyps b atoms (fuel - 1) x | return none
    return some (mkMul l k, ← mkLeOfEqLe
      (← mkAppM ``Nat.pow_mul #[b, l, k]) (← mkAppM ``Nat.pow_le_pow_left #[p, k]))
  if let some e' ← expandLet? e then
    if let some res ← lowerPow ineqHyps b atoms (fuel - 1) e' then return some res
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

private def tryOmegaMulComm (g : MVarId) : TacticM Bool := do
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

private def proveExpFast? (ty : Expr) : TacticM (Option Expr) := do
  if let some pf ← proveNat? ty then return some pf
  if let some pf ← proveBy? tryAcLe ty then return some pf
  proveBy? tryOmegaMulComm ty

/-- Try closing `lhs ≤ rhs` (or `lhs < rhs` when `isSt`) by synthesizing composable base-`b`
upper/lower exponential bounds `lhs ≤ b ^ u` and `b ^ l ≤ rhs` and proving `u ≤ l` (or `u < l`). -/
def tryBasePowBound (isSt : Bool) (lhs rhs : Expr) (atoms : Atoms)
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
  let ineqHyps ← natIneqHyps
  let runExp (go : Expr → TacticM (Option Expr)) (expTy : Expr) (mkPf : Expr → MetaM Expr) := do
    if let some hul ← go expTy then assignChecked g (← mkPf hul) else return false
  let mut deferred : Array (Expr × (Expr → MetaM Expr)) := #[]
  for b in bases do
    let some hb0 ← proveBaseLt? 0 b | continue
    let hb? ← proveBaseLt? 1 b
    let some (u, sL, pfL) ← upperPow ineqHyps b hb? hb0 atoms rhsAtoms isSt 8 lhs | continue
    let some (l, pfR) ← lowerPow ineqHyps b atoms 8 rhs | continue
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

end Cslib.Tactic.NatLog

end
