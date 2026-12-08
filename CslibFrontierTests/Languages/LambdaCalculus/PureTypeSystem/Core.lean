module

import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Typing

-- This ordinary-import test module intentionally exports no fixture declarations.
set_option linter.privateModule false

open Cslib.LambdaCalculus.PureTypeSystem

/- Capture avoidance in a lambda body and substitution in its domain annotation. -/
example : Term.subst (fun _ => .bvar 2)
    (.lam (.bvar 0) (.bvar 1) : Term Unit) = .lam (.bvar 2) (.bvar 3) := rfl

/- A free variable inserted under a lambda stays free. -/
example : Term.instantiate (.lam (.sort ()) (.bvar 1) : Term Unit) (.bvar 0) =
    .lam (.sort ()) (.bvar 1) := rfl

/- Full beta reduction includes type annotations, even when the body is unchanged. -/
example (A B t : Term Unit) : Beta (.lam (.app (.lam A (.bvar 0)) B) t) (.lam B t) :=
  .lamDomain (.beta A (.bvar 0) B)

/- A genuine generic derivation, with no assumption on the ambient specification beyond its rule. -/
example {S : Type} (P : Specification S) {Γ : List (Term S)} {A : Term S} {s r : S}
    (hA : Typing P Γ A (.sort s)) (hr : P.rule s s r) :
    Typing P Γ (.lam A (.bvar 0)) (.pi A (A.rename Nat.succ)) :=
  .lam hA (.weaken hA hA) hr (.var hA)

/- Empty contexts contain no declarations. -/
example {S : Type} {n : Nat} {A : Term S} (h : Lookup [] n A) : False := by cases h

private def emptySpecification : Specification Unit where
  axioms _ _ := False
  rule _ _ _ := False

/- A specification with no sort axioms cannot manufacture any typing derivation. -/
example {Γ : List (Term Unit)} {t A : Term Unit} (h : Typing emptySpecification Γ t A) :
    False := by
  induction h <;> assumption
