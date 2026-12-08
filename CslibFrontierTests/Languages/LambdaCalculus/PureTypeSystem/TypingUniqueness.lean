module
-- upstream: local-only (tests)

import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.TypingUniqueness
import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Conversion

-- This ordinary-import test module intentionally exports no fixture declarations.
set_option linter.privateModule false

open Cslib.LambdaCalculus.PureTypeSystem

private def typeInType : Specification Unit where
  axioms _ _ := True
  rule _ _ _ := True

private def ambiguous : Specification Bool where
  axioms _ _ := True
  rule _ _ _ := False

private theorem typeInType_functional : typeInType.Functional where
  axiom_unique := by intros; exact Subsingleton.elim _ _
  rule_unique := by intros; exact Subsingleton.elim _ _

example {A B : Term Unit}
    (hA : Typing typeInType [] (.lam (.sort ()) (.bvar 0)) A)
    (hB : Typing typeInType [] (.lam (.sort ()) (.bvar 0)) B) : Conv A B :=
  hA.unique typeInType_functional hB

-- The functionality hypothesis is necessary: one sort may have distinct normal types.
example : Typing ambiguous [] (.sort false) (.sort false) := .sort trivial

example : Typing ambiguous [] (.sort false) (.sort true) := .sort trivial

example : ¬ Conv (Term.sort false) (.sort true) := by
  rw [conv_sort_iff]
  decide
