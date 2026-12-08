/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.Strengthening

open Cslib LambdaCalculus.LocallyNameless Stlc Untyped Context

-- Repeated declarations remain invalid even if the variable is unused by the term.
example {Base : Type} (τ : Ty Base) (t : Term Nat) :
    ¬ Typing [⟨0, τ⟩, ⟨0, τ⟩] t τ := by
  intro h
  have hw := h.wf
  simp [haswellformed_def, List.NodupKeys, List.keys] at hw
