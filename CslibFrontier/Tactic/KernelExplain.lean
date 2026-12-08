/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public meta import Lean.Elab.Tactic

/-!
# Explaining a failed kernel check

Tactics that prove a closed goal by `decide +kernel` can say why the goal is false when the
kernel rejects it, by reducing parts of the goal with the kernel's weak head normalization
during elaboration. Nothing is proved with these reductions: they only build the message.

## Main definitions

* `Cslib.Tactic.KernelExplain.kernelWhnf`: the kernel's weak head normal form of a term.
* `Cslib.Tactic.KernelExplain.stringOf`: the value of a closed string term.
* `Cslib.Tactic.KernelExplain.withExplanation`: run a tactic, and on failure replace its error
  by an explanation when there is one.
-/

public meta section

namespace Cslib.Tactic.KernelExplain

open Lean Meta Elab Tactic

/-- The kernel's weak head normal form of `e`. Diagnostics only: nothing is proved with it. -/
def kernelWhnf (e : Expr) : MetaM Expr := do
  ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) e)

/-- The characters of the closed term `l : List Char`, reduced by the kernel; `none` if it does
not reduce to a list of at most `fuel` character literals. -/
private partial def charsOf (fuel : ℕ) (l : Expr) : MetaM (Option (List Char)) := do
  let l ← kernelWhnf l
  match_expr l with
  | List.nil _ => return some []
  | List.cons _ c t =>
    if fuel = 0 then return none
    let some n := (← kernelWhnf (mkApp (mkConst ``Char.toNat) c)).rawNatLit? | return none
    return (← charsOf (fuel - 1) t).map (Char.ofNat n :: ·)
  | _ => return none

/-- The value of the closed term `s : String`, reduced by the kernel, if it has at most `fuel`
characters. -/
def stringOf (fuel : ℕ) (s : Expr) : MetaM (Option String) := do
  if let .lit (.strVal v) ← kernelWhnf s then return if v.length ≤ fuel then some v else none
  return (← charsOf fuel (mkApp (mkConst ``String.toList) s)).map String.ofList

/-- Run `tac`. If it fails with an error and `explain` gives a message, fail with that message
in place of the error. Diagnostics only: `explain` proves nothing, and errors it throws are
ignored. -/
def withExplanation (tac : TacticM Unit) (explain : MetaM (Option MessageData)) :
    TacticM Unit := do
  try tac catch ex =>
    let .error ref _ := ex | throw ex
    let some msg ← (try explain catch _ => pure none) | throw ex
    throw (.error ref msg)

end Cslib.Tactic.KernelExplain
