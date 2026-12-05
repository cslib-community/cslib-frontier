/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Control.Except
public meta import Lean.Elab.Tactic

/-!
# Checking the result of a reader by the kernel

Text readers such as `Cslib.Electrical.Text.parse` return `Except String α`, and tests state
their results as `reader s = .ok a` or `reader s = .error msg`, proved by the kernel. When the
reader rejects a text that the test expects it to accept, `decide +kernel` fails with "failed to
reduce to true or false" and a stuck term, which says neither that the text was rejected nor why.

The tactic `decide_parse` proves such a goal by `decide +kernel`, after rewriting it to
`x.toOption = some a` (`Except.toOption_eq_some_iff`) or `x.error? = some e`
(`Except.error?_eq_some_iff`): the decidable equality of `Except` is not exposed to modules, so
the kernel cannot evaluate `decide (x = .ok a)` in a module, while it can evaluate that of
`Option`. Its proof is that of `decide +kernel`, and what it trusts is the same. Only when
`decide +kernel` fails does the tactic reduce `x` with the kernel's weak head normalization
(`Lean.Kernel.whnf`, during elaboration, without compiled evaluation), and it then reports the
reader's error message, or that the reader succeeded with another value than the one expected.

## Main definitions

* `Cslib.Tactic.decideParse`: the tactic `decide_parse`.
-/

public meta section

namespace Cslib.Tactic.DecideParse

open Lean Meta Elab Tactic

/-- The kernel's weak head normal form of `e`. Diagnostics only: nothing is proved with it.
`decide_step_band` uses it too. -/
def kernelWhnf (e : Expr) : MetaM Expr := do
  ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) e)

/-- Run `tac`. If it fails with an error and `explain` gives a message, fail with that message
in place of the error. Diagnostics only: `explain` proves nothing, and errors it throws are
ignored. `decide_step_band` uses it too. -/
def withExplanation (tac : TacticM Unit) (explain : MetaM (Option MessageData)) :
    TacticM Unit := do
  try tac catch ex =>
    let .error ref _ := ex | throw ex
    let some msg ← (try explain catch _ => pure none) | throw ex
    throw (.error ref msg)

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
private def stringOf (fuel : ℕ) (s : Expr) : MetaM (Option String) := do
  if let .lit (.strVal v) := s then return some v
  return (← charsOf fuel (mkApp (mkConst ``String.toList) s)).map String.ofList

/-- The error `e : ε` of a reader, as a message: the string itself if `ε` is `String` and the
kernel reduces it to at most 10000 characters, and the term otherwise. -/
private def describeError (ε e : Expr) : MetaM MessageData := do
  if (← whnfR ε).isConstOf ``String then
    if let some v ← stringOf 10000 e then return m!"{repr v}"
  return m!"{e}"

/-- Explain why `lhs = rhs` failed for `lhs rhs : Except ε α`: the kernel reduces `lhs` to an
`Except.error` or to an `Except.ok`, and the message says which and compares it with `rhs`.
`none` if `lhs` does not reduce to a constructor. -/
private def explain (ε lhs rhs : Expr) : MetaM (Option MessageData) := do
  let lhs ← kernelWhnf lhs
  let rhs ← whnfR rhs
  match_expr lhs with
  | Except.error _ _ e =>
    let msg := m!"the reader returned the error {← describeError ε e}"
    match_expr rhs with
    | Except.error _ _ e' => return some m!"{msg}, not the expected {← describeError ε e'}"
    | _ => return some msg
  | Except.ok _ _ _ =>
    match_expr rhs with
    | Except.error _ _ e' =>
      return some m!"the reader succeeded, but the error {← describeError ε e'} was expected"
    | _ => return some m!"the reader succeeded, but its result differs from the expected value"
  | _ => return none

end DecideParse

open Lean Meta Elab Tactic DecideParse

/-- `decide_parse` proves a closed goal `x = .ok a` or `x = .error e` with `x : Except ε α`,
typically the result of a text reader, by `decide +kernel` on `x.toOption = some a` or
`x.error? = some e`. If `decide +kernel` fails, it reduces `x` with the kernel's weak head
normalization and reports the reader's error message, or that the reader succeeded with another
result than the expected one, in place of `decide`'s message. -/
syntax (name := decideParse) "decide_parse" : tactic

@[tactic decideParse, inherit_doc decideParse]
def evalDecideParse : Tactic := fun _ => do
  let tgt ← instantiateMVars (← getMainTarget)
  let some (ty, lhs, rhs) := tgt.consumeMData.eq? |
    throwError "decide_parse expects a goal `x = .ok a` or `x = .error e`, got{indentExpr tgt}"
  let some ε := (match_expr ← whnfR ty with | Except ε _ => some ε | _ => none) |
    throwError "decide_parse expects an equation in `Except ε α`, got{indentExpr tgt}"
  let rhs ← whnfR rhs
  let iff ← match_expr rhs with
    | Except.ok _ _ _ => pure ``Except.toOption_eq_some_iff
    | Except.error _ _ _ => pure ``Except.error?_eq_some_iff
    | _ => throwError "decide_parse expects a right-hand side `.ok a` or `.error e`, got\
        {indentExpr rhs}"
  withExplanation
    (do
      evalTactic (← `(tactic| refine ($(mkCIdent iff)).mp ?_))
      evalTactic (← `(tactic| decide +kernel)))
    (return (← explain ε lhs rhs).map (m!"decide_parse: {·}"))

end Cslib.Tactic
