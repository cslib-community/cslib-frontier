/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.Kripke

open Cslib LambdaCalculus.LocallyNameless Stlc Untyped Untyped.Term Context Ty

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
