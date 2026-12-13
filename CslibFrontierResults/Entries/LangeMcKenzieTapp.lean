/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Space.LangeMcKenzieTapp

/-! # Reversible deterministic space equals deterministic space (Lange–McKenzie–Tapp) -/

register_result "lange-mckenzie-tapp-revspace-eq-dspace" where
  title := "Reversible deterministic space equals deterministic space (RevSPACE(s) = DSPACE(s))"
  topic := "space complexity"
  sources := [
    { paper := LangeMcKenzieTapp2000, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.RevSPACE_eq_DSPACE,
    Cslib.Complexity.RevL_eq_L,
    Cslib.Complexity.RevPSPACE_eq_PSPACE
  ]
  review := .recorded
  scope := "Proves RevSPACE enc s = DSPACE enc s for every space bound s : ℕ → ℕ and every \
    injective binary encoding enc : α ↪ List Bool (universe-polymorphic in α), plus \
    RevL enc = L enc and RevPSPACE enc = PSPACE enc, directly on Turing.MultiTapeTM with \
    IsReversible. No space-constructibility or log₂ ≤ s hypothesis is required because the \
    simulation performs reversible iterative deepening on the fence radius S = 0, 1, 2, … via an \
    in-place Euler tour over the finite fenced configuration tree."
