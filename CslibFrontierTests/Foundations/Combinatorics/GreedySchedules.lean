/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.BalancedSchedules
import CslibFrontier.Foundations.Combinatorics.GreedySchedules
import CslibFrontier.Foundations.Combinatorics.PartialLabelScores
import CslibFrontier.Foundations.Combinatorics.UniformSchedules
import Mathlib.Tactic.NormNum

set_option linter.privateModule false

namespace Cslib.Tests.GreedySchedules

open Cslib.BalancedSchedules
open Finset

local instance : DecidableEq (Fin 1) := FinEnum.decEq
local instance : DecidableEq (Fin 2) := FinEnum.decEq
local instance : DecidableEq (Fin 64) := FinEnum.decEq

private def edge (v : Fin 2) : Fin 1 × Fin 2 := (0, v)
private abbrev Word := Fin 1 → Fin 2
private def words : List Word := [fun _ => 0, fun _ => 1]
private def initial : (Fin 2 → Option Word) × (Fin 1 → Option Word) :=
  (fun _ => none, fun _ => none)
private def slots : List (Fin 2 ⊕ Fin 1) := [.inl 0, .inl 1, .inr 0]

private def edgeWithEmptyFactor (v : Fin 2) : Fin 2 × Fin 2 := (0, v)

/-- Complete two-variable run produces distinct single-bit words. -/
theorem two_variables_run :
    List.ofFn (fun v => List.ofFn
      ((greedySchedules (T := Fin 1) (G := Fin 2)
        (fun v : Fin 2 => ((0 : Fin 1), v)) 2 0).1 v)) = [[0], [1]] := by
  decide +kernel

-- Normalized partial scores, tie-breaking, repeated/fixed slots, incomplete inputs,
-- empty-scope factors, coordinate enumeration, and empty variable/factor regimes.
example :
    List.ofFn ((greedySchedules (T := Fin 1) (G := Fin 2) edge 2 0).2 0) = [0] ∧
    normalizedPartialScore edge
      (fun v => some ((greedySchedules (T := Fin 1) (G := Fin 2) edge 2 0).1 v))
      (fun f => some ((greedySchedules (T := Fin 1) (G := Fin 2) edge 2 0).2 f)) 2 = 1 / 4 ∧
    normalizedPartialScore edge initial.1 initial.2 2 = 1 ∧
    (((greedyLabelPass edge 2 words.reverse slots initial).1 0).map (fun w => w 0) = some 1 ∧
      ((greedyLabelPass edge 2 words.reverse slots initial).1 1).map (fun w => w 0) = some 0) ∧
    List.ofFn (fun v => ((greedyLabelPass edge 2 words
      [.inl 0, .inl 0, .inl 1, .inr 0, .inl 0] initial).1 v).map (fun w => w 0)) =
      [some 0, some 1] ∧
    ((greedyLabelPass edge 2 words [.inl 0]
      (fun _ => some (fun _ => 1), fun _ => none)).1 0).map (fun w => w 0) = some 1 ∧
    ((greedyLabelPass edge 2 words [.inl 0] initial).1 1 = none ∧
      (greedyLabelPass edge 2 [] slots initial).1 0 = none) ∧
    List.ofFn ((greedySchedules (T := Fin 1) (G := Fin 2)
      edgeWithEmptyFactor 2 1).2 1) = [1] ∧
    List.ofFn ((greedySchedules (T := Fin 1) (G := Fin 2)
      edgeWithEmptyFactor 2 1).2 0) = [0] ∧
    (List.Pi.enum (fun _ : Fin 2 => Fin 2)).map List.ofFn =
      [[0, 0], [0, 1], [1, 0], [1, 1]] ∧
    List.ofFn (fun v => List.ofFn
      ((greedySchedules (T := Fin 0) (G := Fin 2) edge 2 0).1 v)) = [[], []] ∧
    List.ofFn (fun v => List.ofFn ((greedySchedules (T := Fin 1) (G := Fin 2)
      (Fin.elim0 : Fin 0 → Fin 0 × Fin 0) 0 (0 : Fin 2)).1 v)) = [] := by
  refine ⟨?_, (by decide +kernel), (by decide +kernel), (by decide +kernel),
    (by decide +kernel), (by decide +kernel), (by decide +kernel), ?_, ?_, (by decide +kernel),
    (by decide +kernel), (by decide +kernel)⟩
  · dsimp only [greedySchedules]
    simp only [show (0 : Fin 1) = (edge (0 : Fin 2)).1 from rfl]
    rw [@normalizeEmptyFactors_factorOf (Fin 2) inferInstance (Fin 1) (Fin 1) (Fin 2)
      FinEnum.decEq (fun e => (edge e).1) 0 _ (0 : Fin 2)]
    decide +kernel
  · rw [greedySchedules_empty_factor _ _ _ (by decide +kernel)]
    rfl
  · dsimp only [greedySchedules]
    change List.ofFn (normalizeEmptyFactors (T := Fin 1)
      (fun e => (edgeWithEmptyFactor e).1) 1 _ (edgeWithEmptyFactor (0 : Fin 2)).1) = [0]
    rw [@normalizeEmptyFactors_factorOf (Fin 2) inferInstance (Fin 2) (Fin 1) (Fin 2)
      FinEnum.decEq (fun e => (edgeWithEmptyFactor e).1) 1 _ (0 : Fin 2)]
    decide +kernel

-- A genuine matching incidence family satisfies both of the manuscript's size hypotheses.
-- Applying the algorithmic theorem here avoids reducing the entire 128-slot program in a test.
private def matching (v : Fin 64) : Fin 64 × Fin 64 := (v, v)
example : @occupancy (Fin 64) (Fin 2) (Fin.fintype 64)
    (fun a b => @FinEnum.decEq (Fin 2) (@FinEnum.fin 2) a b) (fun v =>
    (greedySchedules (T := Fin 1) (G := Fin 2) matching (1 + 1) 0).1 v 0) 0 *
      Fintype.card (Fin 2) ≤ 2 * Fintype.card (Fin 64) := by
  have hb (e : Fin 64) : #{e' : Fin 64 | (matching e').2 = (matching e).2} ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    exact (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
  have hw (e : Fin 64) : #{e' : Fin 64 | (matching e').1 = (matching e).1} ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    exact (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
  have h := greedySchedules_balanced (T := Fin 1) (G := Fin 2) matching hb hw
    (by decide) (by norm_num [Fintype.card_fun]) (by norm_num) 0
  exact h.2 0 0

end Cslib.Tests.GreedySchedules

/-! ## Consolidated tests from `Combinatorics/BalancedSchedules.lean` -/

namespace CslibFrontierTests.Combinatorics.BalancedSchedules

open Cslib.BalancedSchedules
open scoped BigOperators

-- The uniform two-label schedule has zero collision variance.
example : potential (fun a : Bool => a) = 0 := by
  norm_num [potential, occupancy, Fintype.card_subtype]

-- Concentrating both objects in one label retains both diagonal and off-diagonal collisions.
example : (∑ u : Bool, occupancy (fun _ : Bool => false) u ^ 2) = 4 := by
  norm_num [potential, occupancy, Fintype.card_subtype]
example : potential (fun _ : Bool => false) = 2 := by
  norm_num [potential, occupancy, Fintype.card_subtype]

-- Empty sources and an empty label space cause no division or nonempty-fiber assumption.
example : potential (fun a : Fin 0 => a) = 0 := by
  norm_num [potential, occupancy, Fintype.card_subtype]
example : (∑ u : Bool, occupancy (fun a : Fin 0 => Fin.elim0 a) u) = 0 := by
  norm_num [potential, occupancy, Fintype.card_subtype]

-- A label with no preimage has zero occupancy.
example : occupancy (fun _ : Bool => false) true = 0 := by
  norm_num [potential, occupancy, Fintype.card_subtype]

-- Both incidences of the same original variable use the same variable label.
-- There are two factors and only one original variable, not two Boolean clones.
example (a : Unit → Bool) (d : Bool → Bool) :
    ((fun p : Bool × Unit => (a p.2, d p.1)) (false, ())).1 =
      ((fun p : Bool × Unit => (a p.2, d p.1)) (true, ())).1 := rfl

-- A real nonuniform example satisfies the sharp rational potential criterion.
example : occupancy (fun a : Fin 3 => decide (a.val < 2)) true * 2 ≤ 2 * 3 := by
  decide

-- Dropping the potential/size restriction cannot give a universal twice-the-mean bound.
example : ¬ ∀ label : Fin 3 → Fin 3, ∀ u,
    occupancy label u * Fintype.card (Fin 3) ≤ 2 * Fintype.card (Fin 3) := by
  intro h
  have hbad := h (fun _ => 0) 0
  norm_num [occupancy, Fintype.card_subtype] at hbad

-- The two normalization factors remain independent.
example : (6 : ℚ) ≤ 2 * 4 ∧ (15 : ℚ) ≤ 2 * 30 := by
  exact components_le_of_normalized_le_two (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

-- Heterogeneous scope family with an empty factor (`∅`) and an overlapping variable (`1`).
private def heterogScope : Fin 3 → Finset (Fin 4)
  | 0 => {0, 1}
  | 1 => ∅
  | 2 => {1, 2, 3}

-- Positive and negative computable `DecidableEq` on `ScopeIncidence` (shared variable across
-- distinct factors, distinct variables in the same factor, and identical incidences), plus
-- computable `Fintype.card = 2 + 0 + 3 = 5`.
example :
    (⟨0, 1, by decide⟩ : ScopeIncidence heterogScope) = ⟨0, 1, by decide⟩ ∧
    (⟨0, 1, by decide⟩ : ScopeIncidence heterogScope) ≠ ⟨2, 1, by decide⟩ ∧
    (⟨2, 1, by decide⟩ : ScopeIncidence heterogScope) ≠ ⟨2, 2, by decide⟩ ∧
    Fintype.card (ScopeIncidence heterogScope) = 5 := by
  decide

end CslibFrontierTests.Combinatorics.BalancedSchedules

/-! ## Consolidated tests from `Combinatorics/PartialLabelScores.lean` -/

namespace Cslib.Tests.PartialLabelScores

open Cslib.BalancedSchedules
open scoped BigOperators

-- An unknown index is not resampled when it is read twice.
theorem repeated_index_collision :
    partialCollision (fun _ : Bool => (none : Option Bool)) false false = 1 := by
  norm_num [partialCollision]
example : partialCollision (fun _ : Bool => (none : Option Bool)) false true = 1 / 2 := by
  norm_num [partialCollision]

-- Known equal and known unequal labels give exact indicators, not fractional probabilities.
example : partialCollision (fun _ : Bool => some false) false true = 1 := by
  norm_num [partialCollision]
example : partialCollision (fun b : Bool => some b) false true = 0 := by
  norm_num [partialCollision]

private abbrev Word := Bool → Bool
private def unknown : Bool → Option Word := fun _ => none

-- A whole two-bit label has four possibilities, but its observed coordinate has only two.
example : partialCollision unknown false true = 1 / 4 := by
  norm_num [partialCollision, unknown, Fintype.card_fun]
example : partialCoordinateCollision unknown false false true = 1 / 2 := by
  norm_num [partialCoordinateCollision, partialCollision, unknown]

-- Shared variable: only the factor equality is random. Naive independent incidence
-- sampling would incorrectly give 1/16.
example : partialIncidenceCollision unknown unknown false false false true = 1 / 4 := by
  norm_num [partialIncidenceCollision, partialCollision, unknown, Fintype.card_fun]
example : partialIncidenceCollision unknown unknown false false false true ≠ 1 / 16 := by
  norm_num [partialIncidenceCollision, partialCollision, unknown, Fintype.card_fun]
example : partialIncidenceCollision unknown unknown false true false true = 1 / 16 := by
  norm_num [partialIncidenceCollision, partialCollision, unknown, Fintype.card_fun]

-- Overwriting an already assigned index is not an admissible conditional-expectation step.
example : (𝔼 x : Bool, partialCollision
    (Function.update (fun _ : Bool => some false) false (some x)) false true) = 1 / 2 := by
  norm_num [partialCollision, Function.update, Finset.expect, NNRat.smul_def]
example : partialCollision (fun _ : Bool => some false) false true ≠ (1 / 2 : ℚ) := by
  norm_num [partialCollision]

-- No queries exist in an empty index type; completing that empty function changes nothing.
example (filler : Fin 0 → Bool) : completeLabels (fun _ => none) filler = filler := by
  funext i
  exact Fin.elim0 i

private def edge (v : Bool) : Unit × Bool := ((), v)
private def zeroWord : Word := fun _ => false
private def oneWord : Word := fun _ => true
private def initialVariables (v : Bool) : Option Word := if v then none else some zeroWord
private def initialFactors : Unit → Option Word := fun _ => none
private def candidates : List Word := [zeroWord, id, Bool.not, oneWord]

-- A real two-incidence score: one factor reads two original variables.
example : normalizedPartialScore edge initialVariables initialFactors 2 = 17 / 16 := by
  norm_num [normalizedPartialScore, partialIncidencePotential, partialIncidenceCollision,
    partialGroupPotential, partialCoordinateCollision, partialCollision, edge, initialVariables,
    initialFactors, zeroWord, Fintype.card_fun]

-- The actual computable selector chooses a complementary whole word, balancing both points.
private theorem selected_complement :
    (bestVariableLabel edge initialVariables initialFactors 2 true candidates).map
    (fun word => (word false, word true)) = some (true, true) := by
  norm_num [bestVariableLabel, candidates, List.argmin_cons, normalizedPartialScore,
    partialIncidencePotential, partialIncidenceCollision, partialGroupPotential,
    partialCoordinateCollision, partialCollision, edge, initialVariables, initialFactors,
    zeroWord, oneWord, Function.update, Fintype.card_fun, funext_iff]

-- Empty candidate input is reported rather than silently inventing a label.
example : bestVariableLabel edge initialVariables initialFactors 2 true [] = none := by
  simp only [bestVariableLabel, List.argmin_nil]

-- The concrete candidate table is exhaustive for whole two-bit words.
example : ∀ word : Word, word ∈ candidates := by
  intro word
  cases h0 : word false <;> cases h1 : word true <;>
    simp [candidates, funext_iff, zeroWord, oneWord, h0, h1]

-- Dropping exhaustive enumeration can really increase the normalized score: 31/16 > 17/16.
example : (bestVariableLabel edge initialVariables initialFactors 2 true [zeroWord]).map
    (fun word => normalizedPartialScore edge
      (Function.update initialVariables true (some word)) initialFactors 2) =
        some (31 / 16 : ℚ) := by
  simp only [bestVariableLabel, List.argmin_singleton, Option.map_some]
  norm_num [normalizedPartialScore, partialIncidencePotential, partialIncidenceCollision,
    partialGroupPotential, partialCoordinateCollision, partialCollision, edge, initialVariables,
    initialFactors, zeroWord, Function.update, Fintype.card_fun]

-- Factor selection changes no variable groups. Ties among three unequal factor words
-- are resolved by the supplied list order, so the first mixed word is chosen.
example : (bestFactorLabel (fun f : Bool => (f, ())) (fun _ : Unit => some zeroWord)
    initialVariables 2 true candidates).map (fun word => (word false, word true)) =
      some (false, true) := by
  norm_num [bestFactorLabel, candidates, List.argmin_cons, normalizedPartialScore,
    partialIncidencePotential, partialIncidenceCollision, partialGroupPotential,
    partialCoordinateCollision, partialCollision, initialVariables,
    zeroWord, oneWord, Function.update, Fintype.card_fun, funext_iff]

end Cslib.Tests.PartialLabelScores
