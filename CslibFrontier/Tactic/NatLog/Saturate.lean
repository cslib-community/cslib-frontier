/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public meta import CslibFrontier.Tactic.NatLog.Expr

/-!
# Atom collection and bounded monotonicity saturation for `nat_log`

Collects `Nat.log`, `Nat.clog`, `Nat.size`, and `^` atoms from the goal and local context, then
saturates the goal with bounded unary/pairwise bridge and monotonicity facts before invoking
`omega`.
-/

public meta section

namespace Cslib.Tactic.NatLog

open Lean Meta Elab Tactic

/-- Collected `Nat.log`, `Nat.clog`, `Nat.size`, and `^` atoms for one goal. -/
structure Atoms where
  /-- `(base, arg, atomExpr)` entries for `Nat.log`. -/
  logs : Array (Expr × Expr × Expr) := #[]
  /-- `(base, arg, atomExpr)` entries for `Nat.clog`. -/
  clogs : Array (Expr × Expr × Expr) := #[]
  /-- `(arg, atomExpr)` entries for `Nat.size`. -/
  sizes : Array (Expr × Expr) := #[]
  /-- `(base, exp)` entries for `b ^ k`. -/
  pows : Array (Expr × Expr) := #[]

/-- Collect log, clog, size, and power atoms from expression `e` into `acc`. -/
def collectAtomsFrom (e : Expr) (acc : Atoms) : MetaM Atoms := do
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

/-- Collect all relevant atoms from `target`, local `Prop` hypotheses, and referenced `Nat` `let`
bindings. -/
def collectAllAtoms (target : Expr) : MetaM Atoms := do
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

/-- Assert `pf` as a fresh `_natLogSafe` local hypothesis unless its type is unsafe or already
recorded in `facts`. -/
def addFact (g : MVarId) (facts : IO.Ref (Array Expr)) (pf : Expr) :
    MetaM MVarId := do
  let ty ← instantiateMVars (← inferType pf)
  if ty.hasMVar then return g
  if ← hasExoticNatOp ty (← IO.mkRef #[]) then return g
  for prev in ← facts.get do if ← defEq prev ty then return g
  facts.modify (·.push ty)
  return (← g.note (← mkFreshUserName `_natLogSafe) pf).2

/-- Saturate `g` with bounded `Nat.log` / `Nat.clog` / `^` bridge and monotonicity facts, then
try `omega`. Returns `true` iff `g` is closed. Accepts precomputed `atoms?` to avoid rescanning
the local context when the caller already collected atoms for `g`. -/
def saturateAndClose (g : MVarId) (atoms? : Option Atoms := none) : TacticM Bool := do
  if ← tryOmega g then return true
  if ← tryAcLe g then return true
  let s ← saveState
  let closed ← g.withContext do
    let target ← instantiateMVars (← g.getType)
    let atoms ← match atoms? with
      | some a => pure a
      | none => collectAllAtoms target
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
    -- 5. Unary & pairwise monotonicity on `a ^ k`, collecting new powers only from added facts.
    let mut powList := if atoms.pows.size > 8 then atoms.pows.extract 0 8 else atoms.pows
    let factAtoms ← cur.withContext do
      let mut acc : Atoms := {}
      for fTy in ← facts.get do
        acc ← collectAtomsFrom fTy acc
      return acc
    for p in factAtoms.pows do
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

end Cslib.Tactic.NatLog

end
