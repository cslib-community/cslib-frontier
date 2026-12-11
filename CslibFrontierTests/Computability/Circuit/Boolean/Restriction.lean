/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Circuit.Boolean.Restriction

set_option linter.privateModule false

/-!
# Tests for Boolean restrictions (`CslibFrontier.Computability.Circuit.Boolean.Restriction`)

Plain-`import` client tests exercising sequential composition, compatibility/join, single-coordinate
and list-accumulated restrictions, function restriction and constant collapse, and syntactic
restriction bridges for decision trees, De Morgan formulas, CNFs, and DNFs.
-/

namespace CslibFrontierTests.Computability.Circuit.Boolean.Restriction

open Cslib Cslib.BitString Cslib.Circuits.Boolean Cslib.Logic.PL
open Cslib.Circuits hiding single
open PartialAssignment

/-! ### Sequential composition, compatibility, and conflict witnesses -/

example :
    ((single (0 : Fin 3) false).comp (single 0 true)) 0 = some false := by
  decide

example :
    ((single (0 : Fin 3) true).comp (single 0 false)) 0 = some true := by
  decide

example : ¬ (single (0 : Fin 3) false).Compatible (single 0 true) := by
  rw [compatible_single_iff]
  decide

example : (single (0 : Fin 3) false).Compatible (single 1 true) := by
  apply compatible_of_disjoint_support
  decide

example :
    (single (0 : Fin 3) false).comp (single 1 true) =
      (single (1 : Fin 3) true).comp (single 0 false) :=
  comp_comm_of_disjoint_support (by decide)

example (x : BitString 3) :
    ((single (0 : Fin 3) false).comp (single 1 true)).Agrees x ↔ x 0 = false ∧ x 1 = true := by
  have hc : (single (0 : Fin 3) false).Compatible (single 1 true) :=
    compatible_of_disjoint_support (by decide)
  rw [hc.agrees_comp_iff, agrees_single_iff, agrees_single_iff]

example :
    (single (0 : Fin 3) false).Compatible (single 0 false) ∧
      ∃ x : BitString 3, (single 0 false).Agrees x ∧ (single 1 true).Agrees x :=
  ⟨Compatible.refl _, compatible_iff_exists_agrees.mp (compatible_of_disjoint_support (by decide))⟩

-- Boundary check on the empty index type `Fin 0`.
example (ρ₁ ρ₂ : PartialAssignment (Fin 0)) :
    ρ₁.Compatible ρ₂ ∧ ρ₁.comp ρ₂ = empty := by
  refine ⟨fun i => i.elim0, funext fun i => i.elim0⟩

/-! ### List-accumulated restrictions -/

example : ofList [((0 : Fin 3), false), (0, true), (2, true)] 0 = some false := by
  decide

example : ofList [((0 : Fin 3), false), (1, true)] =
    (single 0 false).comp (single 1 true) := by
  rw [← ofList_singleton, ← ofList_singleton, ← ofList_append]
  rfl

example : (ofList [((0 : Fin 3), false), (2, true)]).support = {0, 2} := by
  decide

example (x : BitString 3) :
    (ofList [((0 : Fin 3), false), (2, true)]).Agrees x ↔ x 0 = false ∧ x 2 = true := by
  rw [agrees_ofList_of_nodup (by decide)]
  simp

/-! ### Function restriction and constant collapse -/

private def and01 (x : BitString 3) : Bool := x 0 && x 1

example : IsConstAfter and01 (single 0 false) :=
  ⟨false, fun x => by simp [and01]⟩

example : ¬ IsConstAfter and01 (single 0 true) := by
  rw [isConstAfter_iff_eq_of_agrees]
  intro h
  have h1 : (single (0 : Fin 3) true).Agrees ![true, false, false] :=
    (agrees_single_iff _ _ _).mpr rfl
  have h2 : (single (0 : Fin 3) true).Agrees ![true, true, false] :=
    (agrees_single_iff _ _ _).mpr rfl
  have heq := h _ _ h1 h2
  simp [and01] at heq

example : DecisionTree.complexity (restrictFn and01 (single 0 false)) = 0 :=
  isConstAfter_iff_decisionTree_complexity_eq_zero.mp ⟨false, fun x => by simp [and01]⟩

example : DependsOn (restrictFn and01 (single 0 true)) ({(1 : Fin 3)} : Set (Fin 3)) := by
  have hdep : DependsOn and01 ({(0 : Fin 3), 1} : Set (Fin 3)) := by
    intro x y hxy
    simp only [and01, hxy 0 (by simp), hxy 1 (by simp)]
  have hsub :
      ({(0 : Fin 3), 1} : Set (Fin 3)) ∩ {i | single (0 : Fin 3) true i = none} ⊆ {1} := by
    intro i hi
    rcases hi with ⟨rfl | rfl, hnone⟩
    · simp at hnone
    · rfl
  exact (dependsOn_restrictFn hdep (single 0 true)).mono hsub

private def sampleDNF : DNF (Fin 2) := [[(0, true), (1, false)], [(0, false), (1, true)]]

example :
    IsConstAfter (fun x => sampleDNF.eval x) ((single 0 true).comp (single 1 false)) :=
  DNF.isConstAfter_of_nil_mem_restrictBy (by decide)

end CslibFrontierTests.Computability.Circuit.Boolean.Restriction
