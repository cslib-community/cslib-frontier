module

import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Morphism

-- This ordinary-import test module intentionally exports no fixture declarations.
set_option linter.privateModule false

open Cslib.LambdaCalculus.PureTypeSystem

private def allSorts (S : Type) : Specification S where
  axioms _ _ := True
  rule _ _ _ := True

-- A sort translation need not be injective: both Boolean sorts collapse to Unit
-- on an actual source derivation, witnessing non-vacuous transport.
example : Typing (allSorts Unit) [] (.sort ()) (.sort ()) :=
  (Typing.sort (P := allSorts Bool) (s := false) (t := true) trivial).map
    { sortMap := fun _ => ()
      map_axioms := fun _ => trivial
      map_rule := fun _ => trivial }
