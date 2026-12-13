/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

import CslibFrontier.Tactic.Degree

/-! Tests of `degree`: `[f, g]` unfolding (including strict outer-before-inner order), shared
certificate preparation, option matches at arbitrary degrees, `Option.toList`,
list/Boolean/successor composition, and failure diagnostics. -/

namespace CslibFrontierTests.DegreeTactic

open Turing.MultiTapeTM

/-- A definition by `match` on an option. -/
def bumpOr (o : Option ℕ) (l : List ℕ) : List ℕ :=
  match o with
  | none => l
  | some n => n :: l

-- `degree [bumpOr]` unfolds `bumpOr`, rewrites the `match` to `Option.elim`, and composes.
example : ComputableInDegree (fun p : Option ℕ × List ℕ => bumpOr p.1 p.2)
    (encProd (encSilentOption encUnary) (encList encUnary)) (encList encUnary) 1 1 := by
  degree [bumpOr]

-- General-degree `Option.elim` when a branch has higher cost degree (`d = 2, e = 1`).
def addOr (o : Option ℕ) (n : ℕ) : ℕ :=
  match o with
  | none => n
  | some m => m + n

example : ComputableInDegree (fun p : Option ℕ × ℕ => addOr p.1 p.2)
    (encProd (encSilentOption encNat) encNat) encNat 2 1 := by
  have hadd := computableInDegree_add
  degree [addOr]

-- The head of a list, as an option, and a default.
example : ComputableInDegree (fun l : List ℕ => (l.head?).getD 0)
    (encList encUnary) encUnary 1 1 := by
  degree

-- `Option.toList` without an inhabitant of the element type.
example {α : Type} (enc : α ↪ List Bool) :
    ComputableInDegree (fun p : List α × Option α => p.1 ++ p.2.toList)
      (encProd (encList enc) (encSilentOption enc)) (encList enc) 1 1 := by
  degree

-- Unapplied tuple-matching definition, local `let`, binary `+ 1`, and framed list append.
def stepState : (ℕ × List ℕ) → (ℕ × List ℕ)
  | (addr, acc) => (addr + 1, acc ++ [addr])

example : ComputableInDegree stepState
    (encProd encNat (encList encNat)) (encProd encNat (encList encNat)) 2 1 := by
  let localStep := stepState
  change ComputableInDegree localStep _ _ 2 1
  degree [localStep, stepState]

-- Boolean negation, `cond`, and unary zero testing.
def stepGuard (p : ℕ × Bool) : ℕ :=
  if decide (p.1 = 0) then 0 else p.1 + cond (!p.2) 1 0

example : ComputableInDegree stepGuard (encProd encUnary encBool) encUnary 1 1 := by
  degree [stepGuard]

-- Shared certificate preparation exposes local encoding `let`s and structure-field certificates.
example {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (h : ComputableInDegree f enc encNat 1 1 ∧ ComputableInDegree g enc encNat 1 1) :
    ComputableInDegree (fun a => (f a + 1, g a + 1)) enc (encProd encNat encNat) 1 1 := by
  let input := enc
  change ComputableInDegree _ input _ 1 1
  degree

/-- A helper definition without a `fun_prop` certificate of its own. -/
def addOne (n : ℕ) : ℕ := n + 1

/-- A definition that mentions `addOne` only once it is unfolded. -/
def addTwo (n : ℕ) : ℕ := addOne n + 1

-- `degree [f, g]` unfolds `f` and then `g` in order, as `unfold f g` and `polytime [f, g]` do:
-- a reversed call `degree [addOne, addTwo]` errors before exposing `addOne` and migrates to
-- `degree [addTwo, addOne]`.
example : ComputableInDegree addTwo encNat encNat 1 1 := by
  fail_if_success degree
  fail_if_success degree [addTwo]
  fail_if_success degree [addOne, addTwo]
  degree [addTwo, addOne]

-- Reversed-order hints fail at `unfold` before search.
/--
error: Tactic `unfold` failed to unfold `addOne` in
  ComputableInDegree addTwo encNat encNat 1 1
-/
#guard_msgs in
example : ComputableInDegree addTwo encNat encNat 1 1 := by
  degree [addOne, addTwo]

-- A known name that does not occur in the goal is an error, also when the goal needs no unfolding.
example : ComputableInDegree (fun n : ℕ => n + 1) encNat encNat 1 1 := by
  fail_if_success degree [addOne]
  degree

-- Unknown identifiers in `degree [...]` fail immediately.
/-- error: Unknown identifier `noSuchDef` -/
#guard_msgs in
example : ComputableInDegree (fun n : ℕ => n) encUnary encUnary 1 1 := by
  degree [noSuchDef]

-- Goals not of the form `ComputableInDegree ...` fail immediately.
/--
error: degree expects a goal `ComputableInDegree f encIn encOut d e`, got
  True
-/
#guard_msgs in
example : True := by
  degree

end CslibFrontierTests.DegreeTactic
