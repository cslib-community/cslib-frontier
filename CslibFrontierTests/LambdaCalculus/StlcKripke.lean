/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.Eta
import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.Kripke
import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.Strengthening

/-! Boundary witnesses for locally nameless STLC: eta capture avoidance, Peirce's type inhabited
when atoms coincide, and rejection of duplicate context bindings. -/

set_option linter.privateModule false

namespace CslibFrontierTests.LambdaCalculus.StlcKripke

open Cslib LambdaCalculus.LocallyNameless Stlc Untyped Untyped.Term Context Ty

-- The eta side condition forbids capturing the function's argument.
example : ¬ Eta (Var := Nat) (abs (app (bvar 0) (bvar 0))) (bvar 0) := by
  intro h
  cases h with
  | eta hc => cases hc

-- Distinctness of the atoms is necessary: Peirce's type is inhabited when they coincide.
example (a : Ty Unit) :
    Typing ([] : Context Nat (Ty Unit))
      (abs (app (bvar 0) (abs (bvar 0)))) (((a ⤳ a) ⤳ a) ⤳ a) := by
  apply Typing.abs ∅
  intro f _
  change Typing [⟨f, (a ⤳ a) ⤳ a⟩] (app (fvar f) (abs (bvar 0))) a
  apply Typing.app (σ := a ⤳ a)
  · exact Typing.var (by simp [haswellformed_def]) (by simp)
  · apply Typing.abs {f}
    intro x hx
    change Typing [⟨x, a⟩, ⟨f, (a ⤳ a) ⤳ a⟩] (fvar x) a
    apply Typing.var
    · simpa [haswellformed_def, List.nodupKeys_cons] using hx
    · simp

-- Repeated declarations remain invalid even if the variable is unused by the term.
example {Base : Type} (τ : Ty Base) (t : Term Nat) :
    ¬ Typing [⟨0, τ⟩, ⟨0, τ⟩] t τ := by
  intro h
  have hw := h.wf
  simp [haswellformed_def, List.NodupKeys, List.keys] at hw

end CslibFrontierTests.LambdaCalculus.StlcKripke
