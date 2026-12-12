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
public meta import CslibFrontier.Tactic.NatLog.PowBounds

/-!
# Inequalities involving `Nat.log`, `Nat.clog`, `Nat.log2`, `Nat.size`, and `ℕ` exponentiation

Provides the `nat_log` tactic for `ℕ` inequality goals (`≤`, `<`) involving `Nat.log`, `Nat.clog`,
`Nat.log2`, `Nat.size`, and exponentiation `b ^ k`.

## Main definitions

* `nat_log`: close a `ℕ` inequality goal (`≤`, `<`) involving `Nat.log`, `Nat.clog`, `Nat.log2`,
  `Nat.size`, and `^`.
-/

public meta section

namespace Cslib.Tactic.NatLog

open Lean Meta Elab Tactic

private partial def solveGoal (fuel : ℕ) (g : MVarId) (norm : Bool := false) :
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
  let atoms ← collectAllAtoms target
  if ← tryBasePowBound isSt lhs rhs atoms g then return true
  -- Expand local `let` bindings at top level and retry once.
  let lhs' := (← expandLet? lhs).getD lhs
  let rhs' := (← expandLet? rhs).getD rhs
  if lhs' != lhs || rhs' != rhs then
    let s ← saveState
    let g' ← g.replaceTargetDefEq (if isSt then mkLt lhs' rhs' else mkLe lhs' rhs')
    if ← solveGoal (fuel - 1) g' then return true
    restoreState s
  saturateAndClose g (some atoms)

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
