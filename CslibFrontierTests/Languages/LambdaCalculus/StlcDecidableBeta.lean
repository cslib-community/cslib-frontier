module
-- upstream: local-only (tests)

import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.DecidableBeta
meta import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.DecidableBeta

-- This ordinary-import test module intentionally exports no fixture declarations.
set_option linter.privateModule false
-- Runtime assertions below deliberately execute the verified algorithms.
set_option linter.hashCommand false

open Cslib Cslib.LambdaCalculus.LocallyNameless
open Untyped Term Stlc

private def atom : Ty Unit := .base ()

private theorem variable_typing (x : Nat) :
    Typing [⟨x, atom⟩] (.fvar x) atom :=
  .var (by simp [Context.haswellformed_def]) (by simp)

private theorem identity_typing (Γ : Context Nat (Ty Unit)) (hΓ : HasWellFormed.wf Γ) :
    Typing Γ (.abs (.bvar 0)) (.arrow atom atom) := by
  refine .abs Γ.dom ?_
  intro x hx
  change Typing (⟨x, atom⟩ :: Γ) (.fvar x) atom
  refine .var ?_ (by simp)
  rw [Context.haswellformed_def, List.nodupKeys_cons]
  exact ⟨by simpa [Context.dom] using hx, hΓ⟩

private theorem redex_typing (x : Nat) :
    Typing [⟨x, atom⟩] (.app (.abs (.bvar 0)) (.fvar x)) atom :=
  .app (identity_typing _ (by simp [Context.haswellformed_def])) (variable_typing x)

private theorem beneath_binder_typing :
    Typing ([] : Context Nat (Ty Unit))
      (.abs (.app (.abs (.bvar 0)) (.bvar 0))) (.arrow atom atom) := by
  refine .abs ∅ ?_
  intro x _
  exact redex_typing x

-- The executable procedure contracts a root redex.
/-- info: true -/
#guard_msgs in
#eval (redex_typing 0).betaEquivalent (variable_typing 0)

-- Full normalization traverses below a binder and closes the fresh variable again.
/-- info: true -/
#guard_msgs in
#eval beneath_binder_typing.betaEquivalent
  (identity_typing [] (by simp [Context.haswellformed_def]))

-- Distinct normal variables are rejected, even when typed in different contexts.
/-- info: false -/
#guard_msgs in
#eval (variable_typing 0).betaEquivalent (variable_typing 1)

-- When both children can step, selecting the function leaves the operand unchanged.
/-- info: true -/
#guard_msgs in
#eval match FullBeta.stepOrNormal
    (.app (.app (.abs (.bvar 0)) (.fvar (0 : Nat)))
      (.app (.abs (.bvar 0)) (.fvar 1)))
    (.app (redex_typing 0).lc (redex_typing 1).lc) with
  | .step N _ => decide (N = (.app (.fvar 0) (.app (.abs (.bvar 0)) (.fvar 1)) : Term Nat))
  | .normal _ => false

-- A normal function makes the selector inspect the deferred operand.
/-- info: true -/
#guard_msgs in
#eval match FullBeta.stepOrNormal
    (.app (.fvar (0 : Nat)) (.app (.abs (.bvar 0)) (.fvar 1)))
    (.app (.fvar 0) (redex_typing 1).lc) with
  | .step N _ => decide (N = (.app (.fvar 0) (.fvar 1) : Term Nat))
  | .normal _ => false

-- Reclosing a fresh variable beneath a binder preserves an existing free variable named 0.
/-- info: true -/
#guard_msgs in
#eval match FullBeta.stepOrNormal
    (.abs (.app (.abs (.fvar (0 : Nat))) (.bvar 0)))
    (.abs ∅ _ (fun x _ =>
      .app (.abs ∅ _ (fun _ _ => .fvar 0)) (.fvar x))) with
  | .step N _ => decide (N = (.abs (.fvar 0) : Term Nat))
  | .normal _ => false
