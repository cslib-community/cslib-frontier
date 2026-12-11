/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

import CslibFrontier.Computability.Complexity.Reduction.LogSpaceBoundedAutoreducibility
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Equality
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words

/-!
# Logspace autoreducibility and bounded complement-autoreduction regression examples

Exercises active vs. inactive self-query detection, OR/AND complement-witness autoreductions
with active self-queries, zero-query edge witnesses, impossibility boundaries for `∅` and
`Set.univ`, and `fun_prop` synthesis for logspace word equality.
-/

set_option linter.privateModule false

namespace Cslib.Complexity.LogSpaceBoundedAutoreducibilityTest

open Turing.MultiTapeTM

private def orCount (a : Bool) : ℕ := if a then 1 else 2
private def orQuery (p : Bool × ℕ) : Bool := if p.1 then false else !decide (p.2 = 0)
private def andCount (a : Bool) : ℕ := if a then 2 else 1
private def andQuery (p : Bool × ℕ) : Bool := if p.1 then decide (p.2 = 0) else true

private theorem orQuery_logspace :
    ComputableInLogSpace orQuery (encProd encBool encUnary) encBool := by
  unfold orQuery
  fun_prop

private theorem andQuery_logspace :
    ComputableInLogSpace andQuery (encProd encBool encUnary) encBool := by
  unfold andQuery
  fun_prop

/-- Active vs. inactive self-query detection on `Bool` and variable-length words. -/
example :
    activeSelfQuery encBool orCount orQuery false = true ∧
    activeSelfQuery encBool orCount orQuery true = false ∧
    activeSelfQuery encBool andCount andQuery true = true ∧
    activeSelfQuery encBool andCount andQuery false = false ∧
    activeSelfQuery encBool (fun _ => 0) Prod.fst true = false ∧
    activeSelfQuery encBool (fun _ => 1) (fun p => if p.2 = 0 then !p.1 else p.1) true = false ∧
    activeSelfQuery encBits (fun _ => 1) Prod.fst [] = true ∧
    activeSelfQuery encBits (fun _ => 1) (fun _ => [false]) [false] = true ∧
    activeSelfQuery encBits (fun _ => 1) (fun _ => [false]) [true] = false ∧
    activeSelfQuery encBits (fun _ => 1) (fun _ => [false]) [false, true] = false ∧
    activeSelfQuery encBits (fun _ => 1) (fun _ => [false, true]) [false] = false := by
  decide

private theorem orWitness : LogSpaceKDTTReducible 2 encBool encBool
    ({true} : Set Bool)ᶜ ({true} : Set Bool) := by
  refine ⟨orCount, orQuery, ⟨ComputableInLogSpace.of_finite _, orQuery_logspace, ?_⟩, ?_⟩
  · decide
  · intro a
    cases a
    · exact ⟨fun _ => ⟨1, by decide, by decide⟩, fun _ => by decide⟩
    · simp [orCount, orQuery]

private theorem andWitness : LogSpaceKCTTReducible 2 encBool encBool
    ({true} : Set Bool)ᶜ ({true} : Set Bool) := by
  refine ⟨andCount, andQuery, ⟨ComputableInLogSpace.of_finite _, andQuery_logspace, ?_⟩, ?_⟩
  · decide
  · intro a
    cases a
    · simp [andCount, andQuery]
    · constructor
      · intro h
        exact False.elim (h (by decide))
      · intro h
        have hf := h 1 (by decide)
        change false = true at hf
        cases hf

/-- Active self-queries in OR/AND complement reductions still yield 2-query autoreductions. -/
example : LogSpaceKTruthTableAutoreducible 2 encBool ({true} : Set Bool) ∧
    LogSpaceKTruthTableAutoreducible 2 encBool ({true} : Set Bool) :=
  ⟨orWitness.autoreducible_of_compl, andWitness.autoreducible_of_compl⟩

/-- Zero-query witnesses handle `Set.univ` (OR) and `∅` (AND), while the opposite directions and
complement-witness maps for `∅` / `Set.univ` / `id` are impossible. -/
example (k : ℕ) :
    LogSpaceKTruthTableAutoreducible 0 encBool (Set.univ : Set Bool) ∧
    LogSpaceKTruthTableAutoreducible 0 encBool (∅ : Set Bool) ∧
    (¬ LogSpaceKDTTReducible k encBool encBool (∅ : Set Bool)ᶜ ∅) ∧
    (¬ LogSpaceKCTTReducible k encBool encBool (Set.univ : Set Bool)ᶜ Set.univ) ∧
    (¬ ∀ a : Bool, a ∉ ({true} : Set Bool) ↔ id a ∈ ({true} : Set Bool)) ∧
    (¬ ∃ f : Bool → Bool, ∀ a, a ∉ (∅ : Set Bool) ↔ f a ∈ (∅ : Set Bool)) ∧
    (¬ ∃ f : Bool → Bool, ∀ a, a ∉ (Set.univ : Set Bool) ↔ f a ∈ (Set.univ : Set Bool)) := by
  refine ⟨?_, ?_, ?_, ?_, by decide, by simp, by simp⟩
  · exact (show LogSpaceKDTTReducible 0 encBool encBool (Set.univ : Set Bool)ᶜ Set.univ from
      ⟨fun _ => 0, Prod.fst, ⟨by fun_prop, by fun_prop, fun _ => le_rfl⟩,
        by simp⟩).autoreducible_of_compl
  · exact (show LogSpaceKCTTReducible 0 encBool encBool (∅ : Set Bool)ᶜ ∅ from
      ⟨fun _ => 0, Prod.fst, ⟨by fun_prop, by fun_prop, fun _ => le_rfl⟩,
        by simp⟩).autoreducible_of_compl
  · rintro ⟨r, q, -, h⟩
    simpa using h false
  · rintro ⟨r, q, -, h⟩
    simpa using h false

/-- Logspace equality `fun_prop` synthesis for both raw bit strings and framed lists. -/
example :
    ComputableInLogSpace (fun p : List Bool × List Bool => decide (p.1 = p.2))
      (encProd encBits encBits) encBool ∧
    ComputableInLogSpace (fun p : List Bool × List Bool => decide (p.1 = p.2))
      (encProd (encList encBool) (encList encBool)) encBool :=
  ⟨by fun_prop, by fun_prop⟩

end Cslib.Complexity.LogSpaceBoundedAutoreducibilityTest
