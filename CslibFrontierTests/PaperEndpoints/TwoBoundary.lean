/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.CNF.TwoBoundary

/-! Cases include no internal variables, empty terms, unused variables, and cancellation. -/

-- The concrete counting examples are local to this module.
set_option linter.privateModule false

open Cslib.Logic.PL Cslib.Logic.PL.TwoBoundary

private def repeatedPositive : Fin 2 → DNF (Fin 1) :=
  fun _ => [[(0, true)]]

example : Fintype.card {σ : Fin 1 ⊕ Fin 1 → Bool //
    (query [] 1 repeatedPositive false).eval σ = true} = 3 := by
  decide +kernel

example : Fintype.card {σ : Fin 1 ⊕ Fin 1 → Bool //
    (query [] 1 repeatedPositive true).eval σ = true} = 2 := by
  decide +kernel

example : Fintype.card {x : Fin 1 → Bool //
    CNF.eval x ([] : CNF (Fin 1)) = true ∧
      ∀ j, DNF.eval x (repeatedPositive j) = true} = 1 := by
  decide +kernel

example : query ([] : CNF (Fin 0)) 0 (fun _ => [[]]) false = [] := by
  decide +kernel

example : query ([] : CNF (Fin 0)) 0 (fun _ => [[]]) true = [[]] := by
  decide +kernel

example : query ([] : CNF (Fin 1)) 0 (fun _ => []) false = [] ∧
    query ([] : CNF (Fin 1)) 0 (fun _ => []) true = [] := by
  decide +kernel

-- The second variable is declared but does not occur. Both settings of it are counted.
private def conditionsWithUnused : Fin 2 → DNF (Fin 2) := fun _ => [[(0, true)]]

example :
    Fintype.card {σ : Fin 2 ⊕ Fin 1 → Bool //
      (query [] 1 conditionsWithUnused false).eval σ = true} -
      Fintype.card {σ : Fin 2 ⊕ Fin 1 → Bool //
        (query [] 1 conditionsWithUnused true).eval σ = true} = 2 := by
  rw [← counting_identity [] conditionsWithUnused]
  decide +kernel
