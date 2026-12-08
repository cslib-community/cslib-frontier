/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

import CslibFrontier.Tactic.Space
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure

open Turing.MultiTapeTM

example {α : Type} {enc : α ↪ List Bool} {S : α → ℕ} {f g : α → ℕ}
    (hf : ComputableInSpace f enc encNat S) (hg : ComputableInSpace g enc encNat S) :
    ComputableInSpace (fun a => f a + g a + 1) enc encNat S := by space

example : ComputableInSpace (fun p : ℕ × Option ℕ => p.1 + p.2.getD 0)
    (encProd encNat (encSilentOption encNat)) encNat
    (fun p => (encProd encNat (encSilentOption encNat) p).length) := by space

-- A constant needs no allowance for the length of the input.
example {α : Type} {enc : α ↪ List Bool} {S : α → ℕ} :
    ComputableInSpace (fun _ : α => 7) enc encNat S := by space

example {α : Type} {enc : α ↪ List Bool} {S : α → ℕ} {g : α → ℕ} {f : ℕ → ℕ}
    (hg : ComputableInSpace g enc encNat S)
    (hf : ComputableInSpace f encNat encNat (fun n => (encNat n).length)) :
    ComputableInSpace (fun a => f (g a + 1)) enc encNat S := by space

-- `Nat.size` (`natSize`) and `Option.isNone` (`budget_optionIsNone`) compose under bare `space`.
example {α : Type} {enc : α ↪ List Bool} {S : α → ℕ} {f : α → ℕ}
    (hf : ComputableInSpace f enc encNat S) :
    ComputableInSpace (fun a => Nat.size (f a + 1)) enc encNat S := by space

example {α : Type} {enc : α ↪ List Bool} {S : α → ℕ} {o : α → Option ℕ}
    (ho : ComputableInSpace o enc (encOption encNat) S) :
    ComputableInSpace (fun a => (o a).isNone) enc encBool S := by space

-- Tagged sum injections (`InSpace.Sum`) compose under bare `space`.
example {α : Type} {enc : α ↪ List Bool} {S : α → ℕ} {f : α → ℕ}
    (hf : ComputableInSpace f enc encNat S) :
    ComputableInSpace (fun a => (Sum.inl (f a + 1) : ℕ ⊕ Bool))
      enc (encSum encNat encBool) S := by space

-- Fixed-family coordinate projection (`InSpace.Pi.pi_apply`) composes under `space`.
example {α : Type} {enc : α ↪ List Bool} {S : α → ℕ} {f : α → Fin 3 → ℕ}
    (hf : ComputableInSpace f enc (encPi encNat) S) (i : Fin 3) :
    ComputableInSpace (fun a => f a i + 1) enc encNat S := by space

-- Negative regressions: neither `Sum.inl` nor `pi_apply` invents an input-length allowance.
example (_S : ℕ → ℕ) : True := by
  fail_if_success
    have : ComputableInSpace (fun n : ℕ => (Sum.inl n : ℕ ⊕ Bool))
        encNat (encSum encNat encBool) _S := by space
  trivial

example (_S : (Fin 3 → ℕ) → ℕ) (_i : Fin 3) : True := by
  fail_if_success
    have : ComputableInSpace (fun f : Fin 3 → ℕ => f _i) (encPi encNat) encNat _S := by space
  trivial

-- The same certificate preparation as `polytime` exposes fields and encoding `let`s.
example {α : Type} {enc : α ↪ List Bool} {S : α → ℕ} {f g : α → ℕ}
    (h : ComputableInSpace f enc encNat S ∧ ComputableInSpace g enc encNat S) :
    ComputableInSpace (fun a => f a + g a) enc encNat S := by
  let input := enc
  change ComputableInSpace _ input encNat S
  space

/-- A program definition without a certificate of its own. -/
def SpaceTacticHint.addBoth (f g : ℕ → ℕ) (n : ℕ) : ℕ := f n + g n

/-- A program definition that mentions `addBoth` only once it is unfolded. -/
def SpaceTacticHint.addBothSucc (f g : ℕ → ℕ) (n : ℕ) : ℕ := addBoth f g n + 1

open SpaceTacticHint in
-- `space [f, g]` unfolds `f` and then `g` in the goal before the search.
example {S : ℕ → ℕ} {f g : ℕ → ℕ}
    (hf : ComputableInSpace f encNat encNat S) (hg : ComputableInSpace g encNat encNat S) :
    ComputableInSpace (addBothSucc f g) encNat encNat S := by
  fail_if_success space
  fail_if_success space [addBothSucc]
  -- `addBoth` occurs only after `addBothSucc` is unfolded, so the order matters.
  fail_if_success space [addBoth, addBothSucc]
  space [addBothSucc, addBoth]

open SpaceTacticHint in
-- A name that does not occur in the goal is an error, also when the goal needs no unfolding.
example {S : ℕ → ℕ} {f g : ℕ → ℕ}
    (hf : ComputableInSpace f encNat encNat S) (hg : ComputableInSpace g encNat encNat S) :
    ComputableInSpace (fun n => f n + g n) encNat encNat S := by
  fail_if_success space [addBoth]
  space

-- Binary and unary output costs cannot be silently exchanged.
example : True := by
  fail_if_success
    have : ComputableInSpace (fun n : ℕ => n + 1) encNat encUnary
        (fun n => (encNat n).length) := by space
  trivial

namespace SpaceTacticRecord

structure State where
  index : ℕ
  answer : Option Bool

enc_structure encState : State where index : encNat, answer : (encSilentOption encBool)

example {α : Type} {enc : α ↪ List Bool} {S : α → ℕ} {st : α → State}
    (h : ComputableInSpace st enc encState S) :
    ComputableInSpace (fun a => State.mk ((st a).index + 1) (st a).answer)
      enc encState S := by space

-- No input-length allowance may be invented for an arbitrary budget.
example (_S : ℕ → ℕ) : True := by
  fail_if_success
    have : ComputableInSpace (fun n : ℕ => n) encNat encNat _S := by space
  trivial

end SpaceTacticRecord

namespace SpaceTacticSynthCache

private class DecideEq (b₁ b₂ : Bool) : Prop where
  ok : True

local instance (b : Bool) : DecideEq b b := ⟨trivial⟩

-- Regression: `withEncodingGuard` / `withoutEncodingGuard` isolate `Environment.synthCache` across
-- local reducibility edits so blocking `@[implicit_reducible]` `Decidable.decide` neither poisons
-- subsequent tactics or commands (on normal or exceptional exit) nor serves stale pre-guard hits
-- under `debug.synthInstance.checkCacheHits`.
set_option debug.synthInstance.checkCacheHits true in
private def synthCacheGuardOnly : Unit := by
  run_tac do
    let ty ← Lean.Elab.Term.elabTerm (← `(DecideEq (decide True) true)) none
    Cslib.Tactic.withEncodingGuard (extraBlocked := #[``Decidable.decide]) do
      if (← Lean.Meta.synthInstance? ty).isSome then
        throwError "expected guarded synthesis to fail (1)"
      if (← Lean.Meta.synthInstance? ty).isSome then
        throwError "expected guarded synthesis to fail (2)"
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact ()))

-- Command boundary right after synchronous `synthCacheGuardOnly`: the guarded failure must not
-- persist in `Environment.synthCache`, and `space` itself stays clean under cache-hit checking.
set_option debug.synthInstance.checkCacheHits true in
private def synthCacheAfterCommand : Unit :=
  let _ : DecideEq (decide True) true := inferInstance
  let _ : ComputableInSpace (fun n : ℕ => n + 1) encNat encNat
      (fun n => (encNat n).length) := by space
  let _ : DecideEq (decide True) true := inferInstance
  ()

set_option debug.synthInstance.checkCacheHits true in
private def synthCacheBoundaryCheck : Unit := by
  run_tac do
    let ty ← Lean.Elab.Term.elabTerm (← `(DecideEq (decide True) true)) none
    -- 1. Entry stale-hit (`Environment.synthCache` is warm from `synthCacheAfterCommand`) and
    -- normal exit across a tactic boundary.
    Cslib.Tactic.withEncodingGuard (extraBlocked := #[``Decidable.decide]) do
      if (← Lean.Meta.synthInstance? ty).isSome then
        throwError "expected guarded synthesis to ignore pre-guard cache"
      Cslib.Tactic.withoutEncodingGuard do
        if (← Lean.Meta.synthInstance? ty).isNone then
          throwError "expected synthesis to succeed inside withoutEncodingGuard (1)"
        if (← Lean.Meta.synthInstance? ty).isNone then
          throwError "expected synthesis to succeed inside withoutEncodingGuard (2)"
      if (← Lean.Meta.synthInstance? ty).isSome then
        throwError "expected guarded synthesis to fail after withoutEncodingGuard"
    if (← Lean.Meta.synthInstance? ty).isNone then
      throwError "expected unguarded synthesis to succeed after normal exit"
    -- 2. Exceptional exit must not leak guarded failures into `Environment.synthCache`.
    try
      Cslib.Tactic.withEncodingGuard (extraBlocked := #[``Decidable.decide]) do
        if (← Lean.Meta.synthInstance? ty).isSome then
          throwError "expected guarded synthesis to fail before exception"
        throwError "intentional guard failure"
    catch _ => pure ()
    if (← Lean.Meta.synthInstance? ty).isNone then
      throwError "expected unguarded synthesis to succeed after exceptional exit"
    -- 3. Nested `withEncodingGuard` adding `extraBlocked` isolates both entry and exit.
    Cslib.Tactic.withEncodingGuard do
      if (← Lean.Meta.synthInstance? ty).isNone then
        throwError "expected synthesis to succeed under outer guard without decide"
      Cslib.Tactic.withEncodingGuard (extraBlocked := #[``Decidable.decide]) do
        if (← Lean.Meta.synthInstance? ty).isSome then
          throwError "expected synthesis to fail under nested decide guard"
      if (← Lean.Meta.synthInstance? ty).isNone then
        throwError "expected synthesis to succeed after nested decide guard"
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact ()))

end SpaceTacticSynthCache
