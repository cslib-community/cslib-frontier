module

import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.TypingScoping

open Cslib.LambdaCalculus.PureTypeSystem

-- An escaping variable in an annotation makes the entire lambda ill-scoped.
example : ¬ Term.Scoped 0 (.lam (.bvar 0) (.bvar 0) : Term Unit) := by
  intro h
  exact Nat.not_lt_zero 0 h.1

-- Every specification excludes a free variable in an empty-context derivation.
example {S : Type} (P : Specification S) (n : Nat) (A : Term S) :
    ¬ Typing P [] (.bvar n) A := by
  intro h
  exact Nat.not_lt_zero n h.scoped.1
