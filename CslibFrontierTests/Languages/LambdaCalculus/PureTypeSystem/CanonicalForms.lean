module
-- upstream: local-only (tests)

import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.CanonicalForms
import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Generation
import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Conversion

-- This ordinary-import test module intentionally exports no fixture declarations.
set_option linter.privateModule false

open Cslib.LambdaCalculus.PureTypeSystem

private def typeInType : Specification Unit where
  axioms _ _ := True
  rule _ _ _ := True

private theorem universe_typing : Typing typeInType [] (.sort ()) (.sort ()) := .sort trivial

-- Closedness is essential: an open normal inhabitant of a product can be a variable.
example : Typing typeInType [.pi (.sort ()) (.sort ())] (.bvar 0)
    (.pi (.sort ()) (.sort ())) :=
  .var (.pi (s₃ := ()) universe_typing (universe_typing.weaken universe_typing) trivial)

example : Relation.Normal Beta (Term.bvar (S := Unit) 0) := normal_bvar 0

example : ¬ ∃ A t, Term.bvar (S := Unit) 0 = .lam A t := by
  rintro ⟨_, _, h⟩
  cases h

example {S : Type} {P : Specification S} {A : Term S} : ¬ Typing P [] (.bvar 0) A := by
  intro h
  cases h.generation with
  | bvar hl _ => cases hl

example {S : Type} {P : Specification S} {t A B : Term S}
    (h : Typing P [] t (.pi A B)) (hn : Relation.Normal Beta t) :
    ∃ D b, t = .lam D b := h.canonical_lambda hn
