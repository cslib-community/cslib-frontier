/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public meta import Lean.Elab.Tactic.Omega
public meta import Lean.Meta.Tactic.Revert
public meta import Lean.Meta.Tactic.Intro

/-!
# Nonlinear products as atoms

`omega` reads a product of two non-numeral factors, such as `(n + 1) * ((p + 1) * (p + 1))`, as
an unknown number, but its preprocessing still walks into the factors, and on wide products of
products (the fit conditions of a client that computes `32 * β * γ * (1 + n * m)` from earlier
words) it reaches the maximum recursion depth, an error that `first` does not recover from.

`generalize_products` replaces every maximal product of two natural-number or integer factors
that are not numerals, in the goal and in every hypothesis, by a fresh variable, the same term
(syntactically) by the same variable. Larger products are generalized first, so a product that
also occurs inside a larger one is still one variable elsewhere. This is what `omega` sees
anyway, so no linear consequence is lost; products by numerals (`2 * (m * m)`) stay linear.
`omega_products` is `generalize_products` followed by `omega`.

## Main definitions

* `Cslib.Tactic.ProductAtoms.generalizeProducts`: the goal with its products generalized.
* `generalize_products`, `omega_products`: the tactics.
-/

public meta section

namespace Cslib.Tactic.ProductAtoms

open Lean Meta Elab Tactic

/-- Whether `e` is a natural-number or integer numeral. -/
def isNumeral (e : Expr) : Bool :=
  e.nat?.isSome || e.int?.isSome || e.isRawNatLit

/-- The maximal products of two non-numeral `ℕ` or `ℤ` factors in `e`, without loose bound
variables, added to `acc` without repetition. -/
partial def maximalProducts (e : Expr) (acc : Array Expr) : Array Expr :=
  if e.isAppOfArity ``HMul.hMul 6 && !e.hasLooseBVars &&
      ((e.getArg! 0).isConstOf ``Nat || (e.getArg! 0).isConstOf ``Int) &&
      !isNumeral (e.getArg! 4) && !isNumeral (e.getArg! 5) then
    if acc.contains e then acc else acc.push e
  else
    match e with
    | .app f a => maximalProducts a (maximalProducts f acc)
    | .lam _ t b _ | .forallE _ t b _ => maximalProducts b (maximalProducts t acc)
    | .letE _ t v b _ => maximalProducts b (maximalProducts v (maximalProducts t acc))
    | .mdata _ b | .proj _ _ b => maximalProducts b acc
    | _ => acc

/-- Generalize the maximal nonlinear products of the goal and of its hypotheses, largest first.
The products are abstracted syntactically, not by `kabstract`: unifying wide products with
each other is itself what exceeds the recursion limit. Returns the goal unchanged when there is
none. -/
def generalizeProducts (g : MVarId) : MetaM MVarId := g.withContext do
  let mut terms := maximalProducts (← instantiateMVars (← g.getType)) #[]
  let mut hyps : Array FVarId := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    unless ← isProp ty do continue
    let ts := maximalProducts ty #[]
    unless ts.isEmpty do
      hyps := hyps.push decl.fvarId
      for t in ts do
        unless terms.contains t do terms := terms.push t
  if terms.isEmpty then return g
  let sorted := terms.qsort fun a b => a.approxDepth > b.approxDepth
  let (reverted, g) ← g.revert hyps (preserveOrder := true)
  g.withContext do
    let target ← instantiateMVars (← g.getType)
    let decls ← sorted.mapM fun t => do return (`p, fun _ => inferType t)
    let newTy ← withLocalDeclsD decls fun xs => do
      let body := (sorted.zip xs).foldl (init := target) fun b (t, x) =>
        b.replace fun e => if e == t then some x else none
      mkForallFVars xs body
    let m ← mkFreshExprSyntheticOpaqueMVar newTy (← g.getTag)
    g.assign (mkAppN m sorted)
    let (_, g) ← m.mvarId!.introN sorted.size
    let (_, g) ← g.introNP reverted.size
    return g

end Cslib.Tactic.ProductAtoms

open Lean Elab Tactic Cslib.Tactic.ProductAtoms in
/-- Replace every maximal product of two non-numeral `ℕ` or `ℤ` factors, in the goal and in the
hypotheses, by a fresh variable, so that `omega` treats it as the atom it is without walking into
it. -/
elab (name := evalGeneralizeProducts) "generalize_products" : tactic => liftMetaTactic fun g => do
  return [← generalizeProducts g]

/-- `generalize_products`, then `omega`: linear arithmetic over wide nonlinear products. -/
macro (name := omegaProducts) "omega_products" : tactic => `(tactic| (generalize_products; omega))

end
