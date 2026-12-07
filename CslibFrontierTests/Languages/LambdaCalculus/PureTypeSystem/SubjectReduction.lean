module
-- upstream: local-only (tests)

import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.SubjectReduction

-- This ordinary-import test module intentionally exports no fixture declarations.
set_option linter.privateModule false

open Cslib.LambdaCalculus.PureTypeSystem

private def typeInType : Specification Unit where
  axioms _ _ := True
  rule _ _ _ := True

private theorem universe_typing : Typing typeInType [] (.sort ()) (.sort ()) := .sort trivial

private theorem identity_typing :
    Typing typeInType [] (.lam (.sort ()) (.bvar 0)) (.pi (.sort ()) (.sort ())) :=
  .lam (s₃ := ()) universe_typing (universe_typing.weaken universe_typing) trivial
    (.var universe_typing)

-- Subject reduction applies to the non-normalizing type-in-type specification too.
example : Typing typeInType [] (.sort ()) (.sort ()) :=
  (Typing.app identity_typing universe_typing).subject_reduction
    (.beta (.sort ()) (.bvar 0) (.sort ()))
