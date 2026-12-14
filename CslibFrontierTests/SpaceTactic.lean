/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

import CslibFrontier.Tactic.Space
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ListSlice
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
example : Unit := by
  run_tac do
    let ty ← Lean.Elab.Term.elabTerm (← `(DecideEq (decide True) true)) none
    Cslib.Tactic.withEncodingGuard (extraBlocked := #[``Decidable.decide]) do
      if (← Lean.Meta.synthInstance? ty).isSome then
        throwError "expected guarded synthesis to fail (1)"
      if (← Lean.Meta.synthInstance? ty).isSome then
        throwError "expected guarded synthesis to fail (2)"
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact ()))

-- Command boundary right after the synchronous guard check above: the guarded failure must not
-- persist in `Environment.synthCache`, and `space` itself stays clean under cache-hit checking.
set_option debug.synthInstance.checkCacheHits true in
example : Unit :=
  let _ : DecideEq (decide True) true := inferInstance
  let _ : ComputableInSpace (fun n : ℕ => n + 1) encNat encNat
      (fun n => (encNat n).length) := by space
  let _ : DecideEq (decide True) true := inferInstance
  ()

set_option debug.synthInstance.checkCacheHits true in
example : Unit := by
  run_tac do
    let ty ← Lean.Elab.Term.elabTerm (← `(DecideEq (decide True) true)) none
    -- 1. Entry stale-hit (`Environment.synthCache` is warm from the preceding command) and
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

namespace SpaceTacticCasesAndSlices

-- Linear-space input-encoding splits: bare `encSum`, paired `encSum` (fst/snd), `encSilentOption`.
example : ComputableInSpace
    (Sum.elim (fun n : ℕ => n + 1) (fun b : Bool => if b then 1 else 0))
    (encSum encNat encBool) encNat (fun x => (encSum encNat encBool x).length) := by space

example : ComputableInSpace
    (fun p : (ℕ ⊕ Bool) × ℕ => p.1.elim (fun n => n + p.2) (fun b => if b then p.2 else 0))
    (encProd (encSum encNat encBool) encNat) encNat
    (fun p => (encProd (encSum encNat encBool) encNat p).length) := by space

example : ComputableInSpace
    (fun p : ℕ × (ℕ ⊕ Bool) => p.2.elim (fun n => p.1 + n) (fun b => if b then p.1 else 0))
    (encProd encNat (encSum encNat encBool)) encNat
    (fun p => (encProd encNat (encSum encNat encBool) p).length) := by space

example : ComputableInSpace
    (fun p : ℕ × Option ℕ => p.2.elim p.1 (fun n => p.1 + n))
    (encProd encNat (encSilentOption encNat)) encNat
    (fun p => (encProd encNat (encSilentOption encNat) p).length) := by space

-- Body-level `Option.elim` and `ite` + matcher-unfolding `Option.casesOn` under linear budgets.
example (f : ℕ → Option ℕ)
    (hf : ComputableInSpace f encNat (encOption encNat) (fun n => (encNat n).length)) :
    ComputableInSpace (fun n => (f n).elim 0 (fun m => m + n)) encNat encNat
      (fun n => (encNat n).length) := by space

example (f : ℕ → Option ℕ)
    (hf : ComputableInSpace f encNat (encOption encNat) (fun n => (encNat n).length)) :
    ComputableInSpace (fun p : Bool × ℕ =>
        if p.1 then 0 else match f p.2 with | none => 1 | some m => m + p.2)
      (encProd encBool encNat) encNat (fun p => (encProd encBool encNat p).length) := by space

-- Leading `let` bindings in the goal type are accepted directly by `space`.
example : let E := encProd encNat encNat
    ComputableInSpace (fun p : ℕ × ℕ => p.1 + p.2) E encNat (fun p => (E p).length) := by
  space

-- Curried `@[fun_prop]` list and bitstring combinators compose under bare `space`.
example : ComputableInSpace (fun p : List Bool × List Bool => p.1 ++ p.2)
    (encProd encBits encBits) encBits (fun p => (encProd encBits encBits p).length) := by space

example : ComputableInSpace (fun w : List Bool => w.reverse)
    encBits encBits (fun w => (encBits w).length) := by space

example : ComputableInSpace (fun p : List Bool × ℕ => p.1.getD p.2 false)
    (encProd encBits encNat) encBool (fun p => (encProd encBits encNat p).length) := by space

example : ComputableInSpace (fun w : List Bool => w.length)
    encBits encNat (fun w => (encBits w).length) := by space

example : ComputableInSpace (fun p : List ℕ × List ℕ => p.1 ++ p.2)
    (encProd (encList encNat) (encList encNat)) (encList encNat)
    (fun p => (encProd (encList encNat) (encList encNat) p).length) := by space

example : ComputableInSpace (fun p : List ℕ × ℕ => p.1.drop p.2)
    (encProd (encList encNat) encNat) (encList encNat)
    (fun p => (encProd (encList encNat) encNat p).length) := by space

example : ComputableInSpace (fun p : List ℕ × ℕ => p.1.take p.2)
    (encProd (encList encNat) encNat) (encList encNat)
    (fun p => (encProd (encList encNat) encNat p).length) := by space

-- Safety guard: `compositeCertificate?` never abstracts an identity certificate.
example {S : ℕ → ℕ} (hlin : (fun n => (encNat n).length) ≼ S)
    (_hid : ComputableInSpace (fun n : ℕ => n) encNat encUnary S) :
    ComputableInSpace (fun n : ℕ => decide (n ≤ 3)) encNat encBool S := by space

-- Safety guard: `abstractCertificates` never abstracts an expression occurring in the budget.
example (B : (ℕ → ℕ) → ℕ → ℕ) (hlin : (fun k => (encNat k).length) ≼ B (fun n : ℕ => n * 2))
    (_hf : ComputableInSpace (fun n : ℕ => n * 2) encNat encUnary (B (fun n : ℕ => n * 2))) :
    ComputableInSpace (fun k : ℕ => decide (k * 2 ≤ 3)) encNat encBool
      (B (fun n : ℕ => n * 2)) := by space

-- Safety guard: `isLinearBudget` runs inside `withNewMCtxDepth` and never mutates outer mvars.
example : Unit := by
  run_tac do
    let encTy ← Lean.Elab.Term.elabTerm (← `(ℕ ⊕ Bool → ℕ)) none
    let smvar ← Lean.Meta.mkFreshExprMVar (some encTy)
    let goalTy ← Lean.Elab.Term.elabTerm
      (← `(ComputableInSpace (Sum.elim (fun n : ℕ => n) (fun _ : Bool => 0))
            (encSum encNat encBool) encNat)) none
    let g1 ← Lean.Meta.mkFreshExprMVar (some (Lean.mkApp goalTy smvar))
    let fvar ← Lean.Meta.mkFreshExprMVar (some encTy)
    let wrapS ← Lean.Meta.withLocalDeclD `x (← Lean.Elab.Term.elabTerm (← `(ℕ ⊕ Bool)) none)
      fun x => Lean.Meta.mkLambdaFVars #[x] (Lean.mkApp fvar x)
    let g2 ← Lean.Meta.mkFreshExprMVar (some (Lean.mkApp goalTy wrapS))
    for (g, m) in #[(g1.mvarId!, smvar.mvarId!), (g2.mvarId!, fvar.mvarId!)] do
      let saved ← Lean.Elab.Tactic.getGoals
      Lean.Elab.Tactic.setGoals [g]
      let ok ← try
        Lean.Elab.Tactic.evalTactic (← `(tactic| space))
        pure true
      catch _ => pure false
      Lean.Elab.Tactic.setGoals saved
      if ok then throwError "expected space to reject an outer metavariable budget"
      if ← m.isAssigned then
        throwError "expected space to leave outer budget metavariable unassigned"
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact ()))

-- Negative regressions: linear-budget splits and slice rules never invent input-length allowance.
example (_S : ℕ ⊕ Bool → ℕ) : True := by
  fail_if_success
    have : ComputableInSpace (Sum.elim (fun n : ℕ => n) (fun _ : Bool => 0))
        (encSum encNat encBool) encNat _S := by space
  trivial

example (_S : ℕ × Option ℕ → ℕ) : True := by
  fail_if_success
    have : ComputableInSpace (fun p : ℕ × Option ℕ => p.2.elim p.1 (fun n => n))
        (encProd encNat (encSilentOption encNat)) encNat _S := by space
  trivial

example (_S : ℕ → ℕ) (f : ℕ → Option ℕ)
    (_hf : ComputableInSpace f encNat (encOption encNat) _S) : True := by
  fail_if_success
    have : ComputableInSpace (fun n => match f n with | none => 0 | some m => m)
        encNat encNat _S := by space
  trivial

example (_S : List Bool × ℕ → ℕ) : True := by
  fail_if_success
    have : ComputableInSpace (fun p : List Bool × ℕ => p.1.getD p.2 false)
        (encProd encBits encNat) encBool _S := by space
  trivial

example (_S : List ℕ × ℕ → ℕ) : True := by
  fail_if_success
    have : ComputableInSpace (fun p : List ℕ × ℕ => p.1.drop p.2)
        (encProd (encList encNat) encNat) (encList encNat) _S := by space
  trivial

-- Multi-goal stack regressions: `space` focuses on the main goal and preserves sibling goals across
-- both `tryBranchRule` and `tryElimRule` on unbulleted 2-goal stacks.
set_option linter.style.multiGoal false in
example :
    ComputableInSpace
      (Sum.elim (fun n : ℕ => n + 1) (fun b : Bool => if b then 1 else 0))
      (encSum encNat encBool) encNat (fun x => (encSum encNat encBool x).length) ∧ True := by
  constructor
  space
  trivial

set_option linter.style.multiGoal false in
example (f : ℕ → Option ℕ)
    (hf : ComputableInSpace f encNat (encOption encNat) (fun n => (encNat n).length)) :
    ComputableInSpace (fun n => match f n with | none => 0 | some m => m + n) encNat encNat
      (fun n => (encNat n).length) ∧ True := by
  constructor
  space
  trivial

-- Regression: unfolding `ComputableInSpace` itself fails cleanly (no loose-bvar internal error).
/--
error: `∃ t c,
  (ComputableInTimeAndSpace (fun n => n + 1) encNat encNat t fun a => c * ((fun n => (encNat n).length) a + 1)) ∧
    ∀ (a : ℕ),
      (encNat ((fun n => n + 1) a)).length ≤
        c *
          ((fun n => (encNat n).length) a + 1)` is not a `fun_prop` goal! Consider marking `Exists` with `@[fun_prop]`.

Note: space composes `@[fun_prop]` rules for `ComputableInSpace` within the goal's budget. Supply a certificate for each local routine, unfold a program definition with `space [f]`, and supply a nontrivial input-length allowance `(fun a => (encIn a).length) ≼ S` as a hypothesis.
-/
#guard_msgs in
example : ComputableInSpace (fun n : ℕ => n + 1) encNat encNat
    (fun n => (encNat n).length) := by
  space [ComputableInSpace]

end SpaceTacticCasesAndSlices

section SpaceTacticDischargerRegressions

private def encPairAlias : (ℕ × Bool) ↪ List Bool := encProd encNat encBool
private def pairAliasBudget (p : ℕ × Bool) : ℕ := (encPairAlias p).length
private def namedNatBudget (n : ℕ) : ℕ := 2 * (encNat n).length + 3
private abbrev bigOAbbrev {α : Type*} (u v : α → ℕ) : Prop := u ≼ v
private def bigODef {α : Type*} (u v : α → ℕ) : Prop := u ≼ v

private theorem encNat_le_namedNatBudget :
    (fun n : ℕ => (encNat n).length) ≼ namedNatBudget :=
  ⟨1, fun _ => by dsimp only [namedNatBudget]; omega⟩

-- Guarded default-transparency `BigOLe.refl` keeps primitive encodings folded and preserves
-- `Environment.synthCache`.
set_option debug.synthInstance.checkCacheHits true in
example : ComputableInSpace (fun p : ℕ × Bool => (p.2, p.1 + 1))
    (encProd encNat encBool) (encProd encBool encNat) pairAliasBudget := by
  space

-- Without a `BigOLe` hypothesis, `namedNatBudget` is not closed by reflexivity or `omega`.
example : True := by
  fail_if_success
    have : ComputableInSpace (fun n : ℕ => n + 1) encNat encNat namedNatBudget := by space
  trivial

-- Reducible `abbrev`, semireducible `def`, local `let`, and unfolded `Exists` `BigOLe` hypotheses.
example : ComputableInSpace (fun n : ℕ => n + 1) encNat encNat namedNatBudget := by
  have _h : bigOAbbrev (fun n : ℕ => (encNat n).length) namedNatBudget := encNat_le_namedNatBudget
  space

example : ComputableInSpace (fun n : ℕ => n + 1) encNat encNat namedNatBudget := by
  have _h : bigODef (fun n : ℕ => (encNat n).length) namedNatBudget := encNat_le_namedNatBudget
  space

example : ComputableInSpace (fun n : ℕ => n + 1) encNat encNat namedNatBudget := by
  let P : Prop := bigODef (fun n : ℕ => (encNat n).length) namedNatBudget
  have _h : P := encNat_le_namedNatBudget
  space

example : ComputableInSpace (fun n : ℕ => n + 1) encNat encNat namedNatBudget := by
  have _h : ∃ c : ℕ, ∀ n : ℕ, (encNat n).length ≤ c * (namedNatBudget n + 1) :=
    encNat_le_namedNatBudget
  space

-- Eager `∧`, `∨`, `≤`, `≥` connectives in `decide` conditions.
example : ComputableInSpace
    (fun p : ℕ × ℕ => decide ((p.1 ≤ p.2 ∧ p.2 ≥ 1) ∨ p.1 + 1 ≤ 3))
    (encProd encNat encNat) encBool (fun p => (encProd encNat encNat p).length) := by
  space

-- Pointwise `BigOLe.of_le` via `omega`, including under a shadowed local `[LE ℕ]` instance.
example : ComputableInSpace (fun p : ℕ × ℕ => p.1 + p.2 + 1)
    (encProd encNat encNat) encNat
    (fun p => 2 * (encProd encNat encNat p).length + 5) := by
  space

example [_instBad : LE ℕ] : ComputableInSpace (fun p : ℕ × ℕ => p.1 + p.2 + 1)
    (encProd encNat encNat) encNat
    (fun p => 2 * (encProd encNat encNat p).length + 5) := by
  space

-- `optParam` side condition discharged directly without `infer_param`.
example (f : ℕ → ℕ)
    (_hf : optParam (1 + 1 = 2) rfl →
      ComputableInSpace f encNat encNat (fun n => (encNat n).length)) :
    ComputableInSpace (fun n => f n + 1) encNat encNat (fun n => (encNat n).length) := by
  space

-- Linear-budget `Sum.map` and `Option.map` splits (exercising branch `dsimp` cache).
example : ComputableInSpace
    (Sum.map (fun n : ℕ => n + 1) (fun b : Bool => !b))
    (encSum encNat encBool) (encSum encNat encBool)
    (fun x => (encSum encNat encBool x).length) := by
  space

example : ComputableInSpace
    (fun p : ℕ × Option ℕ => p.2.map (fun n => n + p.1))
    (encProd encNat (encSilentOption encNat)) (encOption encNat)
    (fun p => (encProd encNat (encSilentOption encNat) p).length) := by
  space

-- Empty-goals guard: `space` fails cleanly when called with no goals.
example : Unit := by
  run_tac do
    let saved ← Lean.Elab.Tactic.getGoals
    Lean.Elab.Tactic.setGoals []
    let err? ← try
      Lean.Elab.Tactic.evalTactic (← `(tactic| space))
      pure none
    catch ex => pure (some (← ex.toMessageData.toString))
    Lean.Elab.Tactic.setGoals saved
    unless err? == some "no goals to be solved" do
      throwError s!"expected no-goals error, got: {err?}"
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact ()))

-- Outer-metavariable safety: closed goals leave outer `lctx` mvars (`decl.type`/`decl.value?`)
-- untouched, and failing goals roll back outer budget mvars.
example : Unit := by
  run_tac do
    let mProp ← Lean.Meta.mkFreshExprMVar (some (Lean.mkSort 0))
    let mNat ← Lean.Meta.mkFreshExprMVar (some (Lean.mkConst ``Nat))
    let sTy ← Lean.Elab.Term.elabTerm (← `(ℕ → ℕ)) none
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let mFailS ← Lean.Meta.mkFreshExprMVar (some sTy)
    Lean.Meta.withLocalDeclD `hOuterProp mProp fun _ =>
      Lean.Meta.withLetDecl `letOuterNat (Lean.mkConst ``Nat) mNat fun _ => do
        let closedTy ← Lean.Elab.Term.elabTerm
          (← `(ComputableInSpace (fun n : ℕ => n + 1) encNat encNat
                (fun n => (encNat n).length))) none
        Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
        let gClosed ← Lean.Meta.mkFreshExprMVar (some closedTy)
        let saved ← Lean.Elab.Tactic.getGoals
        Lean.Elab.Tactic.setGoals [gClosed.mvarId!]
        Lean.Elab.Tactic.evalTactic (← `(tactic| space))
        Lean.Elab.Tactic.setGoals saved
        if ← mProp.mvarId!.isAssigned then
          throwError "closed goal mutated outer mvar in lctx decl.type"
        if ← mNat.mvarId!.isAssigned then
          throwError "closed goal mutated outer mvar in lctx decl.value?"
        let failFnTy ← Lean.Elab.Term.elabTerm
          (← `(ComputableInSpace (fun n : ℕ => Nat.gcd n 17) encNat encNat)) none
        Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
        let gFail ← Lean.Meta.mkFreshExprMVar (some (Lean.mkApp failFnTy mFailS))
        Lean.Elab.Tactic.setGoals [gFail.mvarId!]
        let okFail ← try
          Lean.Elab.Tactic.evalTactic (← `(tactic| space))
          pure true
        catch _ => pure false
        Lean.Elab.Tactic.setGoals saved
        if okFail then throwError "expected uncertified goal to fail"
        if ← mFailS.mvarId!.isAssigned then
          throwError "failing goal leaked outer budget mvar assignment"
        if ← mProp.mvarId!.isAssigned then
          throwError "failing goal mutated outer mvar in lctx"
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact ()))

-- Direct `budget_id` goal resolves an outer budget metavariable `?S` cleanly without mutating
-- unrelated outer `lctx` metavariables (`decl.type`, `decl.value?`, or `let`-bound `Prop` aliases).
example : Unit := by
  run_tac do
    let mProp ← Lean.Meta.mkFreshExprMVar (some (Lean.mkSort 0))
    let mLetProp ← Lean.Meta.mkFreshExprMVar (some (Lean.mkSort 0))
    let mNat ← Lean.Meta.mkFreshExprMVar (some (Lean.mkConst ``Nat))
    let sTy ← Lean.Elab.Term.elabTerm (← `(ℕ → ℕ)) none
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let mInfS ← Lean.Meta.mkFreshExprMVar (some sTy)
    Lean.Meta.withLocalDeclD `hOuterProp mProp fun _ =>
      Lean.Meta.withLetDecl `P (Lean.mkSort 0) mLetProp fun pFVar =>
        Lean.Meta.withLetDecl `P2 (Lean.mkSort 0) pFVar fun p2FVar =>
          Lean.Meta.withLocalDeclD `hLetProp p2FVar fun _ =>
            Lean.Meta.withLetDecl `letOuterNat (Lean.mkConst ``Nat) mNat fun _ => do
              let idFnTy ← Lean.Elab.Term.elabTerm
                (← `(ComputableInSpace (fun n : ℕ => n) encNat encNat)) none
              Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
              let gInf ← Lean.Meta.mkFreshExprMVar (some (Lean.mkApp idFnTy mInfS))
              let saved ← Lean.Elab.Tactic.getGoals
              Lean.Elab.Tactic.setGoals [gInf.mvarId!]
              Lean.Elab.Tactic.evalTactic (← `(tactic| space))
              Lean.Elab.Tactic.setGoals saved
              unless ← mInfS.mvarId!.isAssigned do
                throwError "expected direct budget_id goal to resolve ?S"
              let pf ← Lean.instantiateMVars gInf
              if pf.hasExprMVar || pf.hasLevelMVar then
                throwError "direct budget_id proof left unresolved metavariables"
              if ← mProp.mvarId!.isAssigned then
                throwError "budget inference mutated unrelated outer mvar in lctx decl.type"
              if ← mLetProp.mvarId!.isAssigned then
                throwError "budget inference mutated let-bound outer mvar via P/P2 alias"
              if ← mNat.mvarId!.isAssigned then
                throwError "budget inference mutated unrelated outer mvar in lctx decl.value?"
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact ()))

-- `autoParam` side condition discharged directly via its tactic script, and failing `autoParam`
-- rolls back cleanly.
example (f : ℕ → ℕ)
    (_hf : ((_ : 1 + 1 = 2 := by omega) →
      ComputableInSpace f encNat encNat (fun n => (encNat n).length))) :
    ComputableInSpace (fun n => f n + 1) encNat encNat (fun n => (encNat n).length) := by
  space

example (f : ℕ → ℕ)
    (_hf : ((_ : 1 = 2 := by omega) →
      ComputableInSpace f encNat encNat (fun n => (encNat n).length))) : True := by
  fail_if_success
    have : ComputableInSpace (fun n => f n + 1) encNat encNat (fun n => (encNat n).length) := by
      space
  trivial

-- Universe-polymorphic `BigOLe.refl` (syntactic and reducible) and `BigOLe.of_le` (`omega`)
-- discharged via `space` at concrete `Type 1` (`ULift.{1} ℕ`) and parametric `{α : Type u}`.
example (f : ℕ → ℕ)
    (_hf : ((fun x : ULift.{1} ℕ => x.down + 1) ≼ (fun x : ULift.{1} ℕ => x.down + 1)) →
      ((fun x : ULift.{1} ℕ => (x.down, true).1 + 1) ≼ (fun x : ULift.{1} ℕ => x.down + 1)) →
      ((fun x : ULift.{1} ℕ => x.down + 2) ≼ (fun x : ULift.{1} ℕ => 2 * x.down + 5)) →
      ComputableInSpace f encNat encNat (fun n => (encNat n).length)) :
    ComputableInSpace (fun n => f n + 1) encNat encNat (fun n => (encNat n).length) := by
  space

example {α : Type*} (g : α → ℕ) (f : ℕ → ℕ)
    (_hf : ((fun a : α => (g a, true).1) ≼ g) →
      ((fun a : α => g a + 2) ≼ (fun a : α => 2 * g a + 5)) →
      ComputableInSpace f encNat encNat (fun n => (encNat n).length)) :
    ComputableInSpace (fun n => f n + 1) encNat encNat (fun n => (encNat n).length) := by
  space

end SpaceTacticDischargerRegressions
