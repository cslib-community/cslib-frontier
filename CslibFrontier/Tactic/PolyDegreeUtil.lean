/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public meta import Lean.Elab.Tactic.Omega

/-!
# Shared polynomial-agnostic helpers for `total_degree` and `nat_degree`

Provides metaprogramming primitives shared by `CslibFrontier.Tactic.TotalDegree` and
`CslibFrontier.Tactic.NatDegree`: literal decoding, atom collection and membership, non-atom
expansion, conjunction splitting, metavariable hypothesis discharge, zero/one bound
simplification, isolated `omega` + `simp` closure, and transitivity step assignment.
-/

public meta section

namespace Cslib.Tactic.PolyDegreeUtil

open Lean Meta Elab Tactic

/-- Extract a natural-number literal from raw `.lit`, `Zero.zero`, `One.one`, or `OfNat.ofNat`. -/
def natVal? (e : Expr) : Option ℕ :=
  match e.consumeMData with
  | .lit (.natVal n) => some n
  | e => match_expr e with
    | Zero.zero _ _ => some 0
    | One.one _ _ => some 1
    | OfNat.ofNat _ n _ => n.rawNatLit?
    | _ => none

/-- Check whether `p` is definitionally equal to any atom in `atoms` at reducible transparency. -/
def inAtoms (atoms : Array Expr) (p : Expr) : MetaM Bool :=
  atoms.anyM fun a => withNewMCtxDepth <| withTransparency .reducible (isDefEq a p)

/-- Collect all closed polynomial arguments extracted by `extractArg` inside `e`. -/
def collectDegreeArgs (extractArg : Expr → Option Expr) (e : Expr) :
    MetaM (Array Expr) := do
  let ref ← IO.mkRef (#[] : Array Expr)
  (← instantiateMVars e).forEach fun sub => do
    if let some q := extractArg sub then
      if !q.hasLooseBVars then ref.modify (·.push q)
  ref.get

/-- Collect polynomial arguments appearing across local context declarations (optionally including
local `let` values). -/
def collectHypAtoms (extractArg : Expr → Option Expr) (includeLetVals : Bool := false) :
    MetaM (Array Expr) := do
  (← getLCtx).foldlM (init := #[]) fun out d => do
    if d.isImplementationDetail then return out
    let out := out ++ (← collectDegreeArgs extractArg d.type)
    if includeLetVals then
      match d.value? with
      | some v => return out ++ (← collectDegreeArgs extractArg v)
      | none => return out
    else
      return out

/-- Expand one layer of core beta/`letE` reduction, and optionally local `let`/`set` bindings
(including local `let`-bound bundled homomorphisms applied via `DFunLike.coe`), without unfolding
global definitions or terms in `avoid`. -/
def expandNonAtom? (avoid : Array Expr) (p : Expr) (unfoldLets : Bool := false) :
    MetaM (Option Expr) := do
  if ← inAtoms avoid p then return none
  let p' := (← whnfCore p).consumeMData
  if p' != p then return some p'
  if unfoldLets then
    if let .fvar id := p.getAppFn then
      if let some val := (← id.getDecl).value? then
        return some (val.beta p.getAppArgs).consumeMData
    match_expr p with
    | DFunLike.coe F α β inst fn arg =>
      if let .fvar id := fn.consumeMData then
        if let some val := (← id.getDecl).value? then
          return some (mkAppN p.getAppFn #[F, α, β, inst, val, arg]).consumeMData
    | _ => pure ()
  return none

/-- Recursively split a conjunction proof `(pf : ty)` into its leaf conjuncts. -/
partial def splitConj (pf ty : Expr) : Array (Expr × Expr) :=
  match_expr ty.consumeMData with
  | And a b =>
    splitConj (mkApp3 (.const ``And.left []) a b pf) a ++
      splitConj (mkApp3 (.const ``And.right []) a b pf) b
  | _ => #[(pf, ty)]

/-- Discharge unassigned metavariables in `mvs` from typeclass synthesis (when `allowTypeclasses`
is `true`) and local `Prop` hypotheses in `lctx`, failing if any metavariable cannot be solved. -/
def dischargeBoundMVars (lctx : LocalContext) (mvs : Array Expr)
    (allowTypeclasses : Bool := true) : MetaM Unit := do
  for mv in mvs do
    if ← mv.mvarId!.isAssigned then continue
    let ty ← instantiateMVars (← mv.mvarId!.getType)
    if allowTypeclasses && (← isClass? ty).isSome then
      let .some inst ← trySynthInstance ty | failure
      guard (← isDefEq mv inst)
    else
      guard (← isProp ty)
      guard (← lctx.anyM fun h => do
        if h.isImplementationDetail || h.isAuxDecl then return false
        return (← observing? do
          guard (← isDefEq (← instantiateMVars h.type) ty)
          guard (← isDefEq mv h.toExpr)).isSome)

/-- Simplify a multiplicative degree bound `pf : deg ≤ a * b` when `a` or `b` is `0` or `1`. -/
def simplifyMulBound (a b pf : Expr) : MetaM (Expr × Expr) := do
  let fold r lem arg :=
    return (r, ← mkAppM ``le_of_le_of_eq #[pf, ← mkAppM lem #[arg]])
  match natVal? a, natVal? b with
  | some 0, _ => fold (mkNatLit 0) ``Nat.zero_mul b
  | _, some 0 => fold (mkNatLit 0) ``Nat.mul_zero a
  | some 1, _ => fold b ``Nat.one_mul b
  | _, some 1 => fold a ``Nat.mul_one a
  | _, _ => return (← mkAppM ``HMul.hMul #[a, b], pf)

/-- Simplify an additive degree bound `pf : deg ≤ da + db` when `da` or `db` is `0`. -/
def simplifyAddZeroBound (da db pf : Expr) : MetaM (Expr × Expr) := do
  if natVal? da == some 0 then
    return (db, ← mkAppM ``le_of_le_of_eq #[pf, ← mkAppM ``Nat.zero_add #[db]])
  if natVal? db == some 0 then
    return (da, ← mkAppM ``le_of_le_of_eq #[pf, ← mkAppM ``Nat.add_zero #[da]])
  return (← mkAppM ``HAdd.hAdd #[da, db], pf)

/-- Combine branch bounds `(da, pa)` and `(db, pb)` for `a ± b` using `rawLem` (`deg(a ± b) ≤
max (deg a) (deg b)`) and optional direct lemma `leLem?` (`deg a ≤ d → deg b ≤ d → deg(a ± b) ≤ d`),
collapsing `0` and equal bounds. -/
def combineAddSubBound (rawLem : Name) (leLem? : Option Name)
    (a b da pa db pb : Expr) : MetaM (Expr × Expr) := do
  let mkEqual (d p1 p2 : Expr) : MetaM (Expr × Expr) := do
    match leLem? with
    | some leLem => return (d, ← mkAppM leLem #[p1, p2])
    | none =>
      let raw ← mkAppM rawLem #[a, b]
      return (d, ← mkAppM ``le_trans #[raw, ← mkAppM ``max_le #[p1, p2]])
  if natVal? da == some 0 then
    mkEqual db (← mkAppM ``le_trans #[pa, ← mkAppM ``Nat.zero_le #[db]]) pb
  else if natVal? db == some 0 then
    mkEqual da pa (← mkAppM ``le_trans #[pb, ← mkAppM ``Nat.zero_le #[da]])
  else if da == db then
    mkEqual da pa pb
  else
    let pf ← mkAppM ``le_trans #[← mkAppM rawLem #[a, b], ← mkAppM ``max_le_max #[pa, pb]]
    return (← mkAppM ``Max.max #[da, db], pf)

/-- Run a closing tactic `k` on an isolated copy of `g` inside `withNewMCtxDepth` with
metavariable-bearing non-dependent `Prop` hypotheses cleared, assigning `g` iff `k` closes it. -/
def runIsolatedNatClose (g : MVarId) (k : MVarId → TacticM Unit) : TacticM Bool := do
  let target ← g.withContext <| instantiateMVars (← g.getType)
  if target.hasMVar then return false
  let saved ← getGoals
  let pf? ← g.withContext <| observing? (withNewMCtxDepth do
    let g' ← mkFreshExprSyntheticOpaqueMVar target
    let mut m := g'.mvarId!
    for fvarId in ← m.getNondepPropHyps do
      if (← m.withContext <| instantiateMVars (← fvarId.getType)).hasMVar then
        m ← m.tryClear fvarId
    k m
    guard (← getUnsolvedGoals).isEmpty
    instantiateMVars g')
  setGoals saved
  if let some pf := pf? then
    g.assign pf
    return true
  return false

/-- Try closing a `ℕ` inequality goal `g` via isolated `le_rfl` / `Nat.zero_le _` / `omega`,
falling back to `mkFallbackSimp` (plus optional `prep?`) followed by `omega`. -/
def tryCloseNatGoalWith (mkFallbackSimp : MVarId → TacticM (MVarId × Array SimpTheorems))
    (g : MVarId) : TacticM (List MVarId) := do
  let omegaTac (m : MVarId) : TacticM Unit := do
    setGoals [m]
    evalTactic (← `(tactic| first | exact le_rfl | exact Nat.zero_le _ | omega))
  if ← runIsolatedNatClose g omegaTac then return []
  if ← runIsolatedNatClose g fun m => do
    let (m, allThms) ← mkFallbackSimp m
    let (some (_, m'), _) ← simpGoal m (← Simp.mkContext (simpTheorems := allThms))
      (fvarIdsToSimp := ← m.getNondepPropHyps) | setGoals []; return
    omegaTac m'
  then return []
  return [g]

/-- Apply a transitivity combiner `comb` (`le_trans`, `le_of_eq_of_le`, `lt_of_le_of_lt`, etc.)
to step `g` to `newLhs ≤ rhs` (or `newLhs < rhs` when `strict` is `true`). -/
def assignStep (strict : Bool) (g : MVarId) (comb : Name)
    (stepPf newLhs rhs : Expr) : MetaM MVarId := do
  let g' ← mkFreshExprSyntheticOpaqueMVar
    (← mkAppM (if strict then ``LT.lt else ``LE.le) #[newLhs, rhs])
  g.assign (← mkAppM comb #[stepPf, g'])
  return g'.mvarId!

/-- Try expanding non-atom `p` in `g` via `expandNonAtom?` and continuing with `cont`, rolling back
if `cont` makes no progress. -/
def tryExpandGoal (avoid : Array Expr) (unfoldLets : Bool) (p : Expr) (g : MVarId)
    (mkTarget : Expr → MetaM Expr) (cont : MVarId → TacticM (List MVarId × Bool)) :
    TacticM (Option (List MVarId)) := do
  let some p' ← expandNonAtom? avoid p unfoldLets | return none
  let s ← saveState
  let (rem, prog) ← cont (← g.replaceTargetDefEq (← mkTarget p'))
  if prog then return some rem
  restoreState s
  return none

end Cslib.Tactic.PolyDegreeUtil

end
