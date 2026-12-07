/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Realization.While
public meta import Lean.Elab.Tactic.Basic

/-!
# Clients that keep the frontier

A memory client that allocates nowhere ends at the frontier it started from. The domains that
`realize` states after a call name the call's final memory (`(Memory.spec 0).clientState s p`),
and most of them only read its frontier. `KeepsFrontier p` says that `p` never moves the frontier;
it follows from the client syntax (reads, writes, sequencing, maps, conditionals, `iterate` and
`boundedWhile` loops, and calls of clients with a local `KeepsFrontier` fact), which the tactic
`keeps_frontier` walks, unfolding definitions. `frontier_simp` then rewrites every
`((Memory.spec 0).clientState s p).frontier` that it can so prove to `s.frontier`.

## Main definitions

* `KeepsFrontier p`: from every memory, `p` ends at the same frontier.

## Main results

* `keepsFrontier_pure`, `keepsFrontier_read`, `keepsFrontier_write`, `keepsFrontier_bind`,
  `keepsFrontier_map`, `keepsFrontier_ite`, `keepsFrontier_iterate`,
  `keepsFrontier_boundedWhile`: the structural rules.
* `clientState_frontier_of_keepsFrontier`: the rewrite.

## Tactics

* `keeps_frontier`: prove `KeepsFrontier p` from the syntax of `p`.
* `frontier_simp`, `frontier_simp at h`: rewrite the final frontier of frontier-keeping clients.

The predicate and rules are original infrastructure over the memory interpreter.
-/

@[expose] public section

namespace Cslib.WordRAM.Realization

open Cslib.DataStructure

variable {α β δ σ : Type}

/-- From every memory, `p` ends at the frontier it started from. -/
def KeepsFrontier (p : Memory.Prog α) : Prop :=
  ∀ s, ((Memory.spec 0).clientState s p).frontier = s.frontier

/-- The rewrite that `frontier_simp` applies. -/
theorem clientState_frontier_of_keepsFrontier {p : Memory.Prog α} (h : KeepsFrontier p)
    (s : Memory.State) : ((Memory.spec 0).clientState s p).frontier = s.frontier :=
  h s

theorem keepsFrontier_pure (a : α) : KeepsFrontier (pure a : Memory.Prog α) := fun _ => rfl

theorem keepsFrontier_read (a : ℕ) : KeepsFrontier (Memory.read a) := fun _ => rfl

theorem keepsFrontier_write (a v : ℕ) : KeepsFrontier (Memory.write a v) := fun _ => rfl

theorem keepsFrontier_bind {p : Memory.Prog α} {q : α → Memory.Prog β} (hp : KeepsFrontier p)
    (hq : ∀ a, KeepsFrontier (q a)) : KeepsFrontier (p >>= q) := fun s => by
  rw [StateTransitionSpec.clientState_bind, hq, hp]

theorem keepsFrontier_map {f : α → β} {p : Memory.Prog α} (hp : KeepsFrontier p) :
    KeepsFrontier (f <$> p) := by
  rw [← bind_pure_comp]
  exact keepsFrontier_bind hp fun _ => keepsFrontier_pure _

theorem keepsFrontier_ite {c : Prop} [Decidable c] {p q : Memory.Prog α}
    (hp : c → KeepsFrontier p) (hq : ¬c → KeepsFrontier q) :
    KeepsFrontier (if c then p else q) := by
  split
  · exact hp ‹_›
  · exact hq ‹_›

theorem keepsFrontier_iterate {body : δ × σ → Memory.Prog σ} (h : ∀ x, KeepsFrontier (body x))
    (d : δ) (n : ℕ) (a : σ) : KeepsFrontier (iterate body d n a) := by
  induction n generalizing a with
  | zero => exact keepsFrontier_pure a
  | succ n ih => exact keepsFrontier_bind (h (d, a)) ih

theorem keepsFrontier_boundedWhile (guard : δ → σ → Prop) [∀ d a, Decidable (guard d a)]
    {body : δ × σ → Memory.Prog σ} (h : ∀ x, KeepsFrontier (body x)) (d : δ) (n : ℕ) (a : σ) :
    KeepsFrontier (boundedWhile guard body d n a) := by
  induction n generalizing a with
  | zero => exact keepsFrontier_pure a
  | succ n ih =>
    exact keepsFrontier_ite (fun _ => keepsFrontier_bind (h (d, a)) ih)
      fun _ => keepsFrontier_pure a

end Cslib.WordRAM.Realization

public meta section

namespace Cslib.Tactic.KeepsFrontier

open Lean Meta Elab Tactic Cslib.DataStructure Cslib.WordRAM.Realization

/-- A local `KeepsFrontier` fact, possibly quantified, that proves `goal`. -/
def fromLocal? (goal : Expr) : MetaM (Option Expr) := do
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    unless (← instantiateMVars decl.type).getForallBody.isAppOfArity ``KeepsFrontier 2 do
      continue
    let saved ← saveState
    try
      let (xs, _, ty) ← forallMetaTelescopeReducing (← instantiateMVars decl.type)
      if ← isDefEq ty goal then
        let pf ← instantiateMVars (mkAppN decl.toExpr xs)
        unless pf.hasMVar do return some pf
      saved.restore
    catch _ => saved.restore
  return none

/-- Prove `KeepsFrontier p` from the syntax of `p`, unfolding definitions. -/
partial def prove? (p : Expr) (fuel : Nat := 64) : MetaM (Option Expr) := do
  if fuel == 0 then return none
  let goal ← mkAppM ``KeepsFrontier #[p]
  if let some pf ← fromLocal? goal then return some pf
  let attempt (mk : MetaM Expr) : MetaM (Option Expr) := do
    let saved ← saveState
    try
      let pf ← mk
      if ← isDefEq (← inferType pf) goal then return some pf
      saved.restore
      return none
    catch _ =>
      saved.restore
      return none
  let under (ty : Expr) (f : Expr → MetaM Expr) : MetaM (Option Expr) :=
    withLocalDeclD `x ty fun x => do
      let some pf ← prove? (← f x) (fuel - 1) | return none
      return some (← mkLambdaFVars #[x] pf)
  if let some a := (if p.isAppOfArity ``Pure.pure 4 then some p.appArg! else none) then
    if let some pf ← attempt (mkAppM ``keepsFrontier_pure #[a]) then return some pf
  if p.isAppOfArity ``PFunctor.FreeM.lift 2 then
    let op ← whnfR p.appArg!
    if let some a := op.app1? ``Memory.Op.read then
      return ← attempt (mkAppM ``keepsFrontier_read #[a])
    if let some (a, v) := op.app2? ``Memory.Op.write then
      return ← attempt (mkAppM ``keepsFrontier_write #[a, v])
    return none
  if p.isAppOfArity ``Bind.bind 6 then
    let m := p.getArg! 4
    let k := p.getArg! 5
    let some hp ← prove? m (fuel - 1) | return none
    let mTy ← whnfR (← inferType m)
    let some hq ← under mTy.appArg! (fun a => pure (mkApp k a).headBeta) | return none
    return ← attempt (mkAppOptM ``keepsFrontier_bind #[none, none, m, k, hp, hq])
  if p.isAppOfArity ``Functor.map 6 then
    let some hp ← prove? (p.getArg! 5) (fuel - 1) | return none
    return ← attempt (mkAppOptM ``keepsFrontier_map
      #[none, none, p.getArg! 4, p.getArg! 5, hp])
  if p.isAppOfArity ``ite 5 then
    let c := p.getArg! 1
    let some hp ← under c (fun _ => pure (p.getArg! 3)) | return none
    let some hq ← under (mkNot c) (fun _ => pure (p.getArg! 4)) | return none
    return ← attempt (mkAppOptM ``keepsFrontier_ite
      #[none, c, p.getArg! 2, p.getArg! 3, p.getArg! 4, hp, hq])
  if p.isAppOfArity ``iterate 6 then
    let body := p.getArg! 2
    let bTy ← whnfR (← inferType body)
    let some h ← under bTy.bindingDomain! (fun x => pure (mkApp body x).headBeta) | return none
    return ← attempt (mkAppOptM ``keepsFrontier_iterate
      #[none, none, body, h, p.getArg! 3, p.getArg! 4, p.getArg! 5])
  if p.isAppOfArity ``boundedWhile 8 then
    let body := p.getArg! 4
    let bTy ← whnfR (← inferType body)
    let some h ← under bTy.bindingDomain! (fun x => pure (mkApp body x).headBeta) | return none
    return ← attempt (mkAppOptM ``keepsFrontier_boundedWhile
      #[none, none, p.getArg! 2, p.getArg! 3, body, h, p.getArg! 5, p.getArg! 6, p.getArg! 7])
  if let some next ← unfoldDefinition? p then
    return ← prove? next.headBeta (fuel - 1)
  let pR ← whnfR p
  if pR != p then return ← prove? pR (fuel - 1)
  return none

/-- Prove `KeepsFrontier p` from the syntax of `p`: reads, writes, returns, sequencing, maps,
conditionals, `iterate` and `boundedWhile` loops, local `KeepsFrontier` facts, and definitions,
which are unfolded. -/
elab "keeps_frontier" : tactic => liftMetaTactic fun g => do
  let t ← whnfR (← instantiateMVars (← g.getType))
  unless t.isAppOfArity ``KeepsFrontier 2 do
    throwError "keeps_frontier: the goal is not `KeepsFrontier p`"
  let some pf ← prove? t.appArg! | throwError "keeps_frontier: could not show that{indentExpr
    t.appArg!}\nkeeps the frontier"
  g.assign pf
  return []

/-- The proofs `((Memory.spec 0).clientState s p).frontier = s.frontier` for every such subterm
of `e` whose client keeps the frontier. -/
def frontierRewrites (e : Expr) : MetaM (Array Expr) := do
  let mut out := #[]
  let cands : Array Expr := Id.run <| e.foldlM (init := #[]) fun acc sub =>
    if sub.isAppOfArity ``Memory.State.frontier 1 &&
        sub.appArg!.isAppOfArity ``StateTransitionSpec.clientState 6 then acc.push sub
    else acc
  for sub in cands do
    if sub.hasLooseBVars then continue
    let cs := sub.appArg!
    let some h ← prove? (cs.getArg! 5) | continue
    let h ← mkExpectedTypeHint h (← mkAppM ``KeepsFrontier #[cs.getArg! 5])
    out := out.push (← mkAppM ``clientState_frontier_of_keepsFrontier #[h, cs.getArg! 4])
  return out

/-- Rewrite with `frontierRewrites` at the target or at a hypothesis. -/
def frontierSimpAt (g : MVarId) (fvar? : Option FVarId) : MetaM MVarId := g.withContext do
  let mut g := g
  for _ in [0:32] do
    let ty ← match fvar? with
      | some f => instantiateMVars (← f.getType)
      | none => instantiateMVars (← g.getType)
    let eqs ← frontierRewrites ty
    let some eq := eqs[0]? | return g
    let r ← g.rewrite ty eq
    g ← match fvar? with
      | some f => do
        let res ← g.replaceLocalDecl f r.eNew r.eqProof
        pure res.mvarId
      | none => g.replaceTargetEq r.eNew r.eqProof
  return g

end Cslib.Tactic.KeepsFrontier

/-- Rewrite every `((Memory.spec 0).clientState s p).frontier` with `p` frontier-keeping
(`keeps_frontier`) to `s.frontier`, in the goal or at the given hypothesis. -/
syntax "frontier_simp" (" at " ident)? : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| frontier_simp $[at $h:ident]?) => do
    let g ← getMainGoal
    let fvar? ← h.mapM fun h => do return (← Meta.getLocalDeclFromUserName h.getId).fvarId
    let g' ← Cslib.Tactic.KeepsFrontier.frontierSimpAt g fvar?
    if g' == g then throwError "frontier_simp: no frontier of a frontier-keeping client"
    replaceMainGoal [g']
