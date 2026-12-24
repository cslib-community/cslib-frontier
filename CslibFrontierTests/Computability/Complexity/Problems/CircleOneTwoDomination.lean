/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Problems.CircleOneTwoDomination.NPComplete

/-!
# Concrete Witnesses for Circle-Graph `[1, 2]`-Domination `NP`-Completeness

Positive and negative decision-problem witnesses, `EUThreeSAT` reduction witnesses (satisfiable,
unsatisfiable, and syntactically malformed inputs), and theorem-surface checks for
`Cslib.Complexity.CircleOneTwoDomination`.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.Computability.Complexity.Problems.CircleOneTwoDomination

open Cslib.Logic.PL Cslib.Complexity Cslib.Complexity.CircleOneTwoDomination
open Turing.MultiTapeTM

/-! ### Direct positive and negative `CircleOneTwoDomination` instances -/

/-- The claw graph `K_{1,3}` with center `0` and leaves `1, 2, 3`. -/
private def claw : Graph :=
  ⟨[0, 1, 2, 3], [(0, 1), (0, 2), (0, 3)]⟩

/-- Explicit circle-chord placement of `K_{1,3}` in `[0, 8)`: chord `0 ↦ (0, 4)` crosses the
three pairwise-nested chords `1 ↦ (1, 7)`, `2 ↦ (2, 6)`, `3 ↦ (3, 5)`. -/
private theorem claw_isCircleChordGraph : IsCircleChordGraph claw.induced := by
  refine ⟨8, fun v => v.val, fun v => if v.val = 0 then 4 else 8 - v.val,
    fun ⟨v, hv⟩ => ?_, fun ⟨u, hu⟩ ⟨v, hv⟩ huv => ?_, fun ⟨u, hu⟩ ⟨v, hv⟩ huv => ?_⟩
  · have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by simpa [claw] using hv
    rcases this with rfl | rfl | rfl | rfl <;> simp
  · have hu' : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by simpa [claw] using hu
    have hv' : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by simpa [claw] using hv
    have hne : u ≠ v := fun h => huv (Subtype.ext h)
    rcases hu' with rfl | rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | simp
  · have hu' : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by simpa [claw] using hu
    have hv' : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by simpa [claw] using hv
    have hne : u ≠ v := fun h => huv (Subtype.ext h)
    rw [Graph.induced_adj, ← Graph.adjBool_eq_true_iff]
    rcases hu' with rfl | rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | simp [claw, Graph.adjBool, ChordsAlternate]

/-- Positive instance: `K_{1,3}` is a circle graph with `[1, 2]`-dominating set `{0}` of size 1. -/
theorem witness_claw_mem :
    (⟨claw, 1⟩ : CircleOneTwoDominationInstance) ∈ CircleOneTwoDomination :=
  ⟨claw_isCircleChordGraph, {0}, by decide, by decide⟩

/-- Negative instance: `K_{1,3}` has no `[1, 2]`-dominating set of size 0. -/
theorem witness_claw_zero_notMem :
    (⟨claw, 0⟩ : CircleOneTwoDominationInstance) ∉ CircleOneTwoDomination := by
  rintro ⟨-, D, hD, hcard⟩
  have hD0 : D = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
  subst hD0
  have h1 := (hD.2 0 (by simp [claw]) (by simp)).1
  simp at h1

/-! ### `EUThreeSAT` reduction witnesses: satisfiable, unsatisfiable, and malformed inputs -/

/-- Satisfiable exact-three distinct-variable formula with one variable repetition:
`(x₀ ∨ x₁ ∨ x₂) ∧ (¬x₀ ∨ x₃ ∨ x₄)`. -/
private def satFormula : CNF ℕ :=
  [[(0, true), (1, true), (2, true)], [(0, false), (3, true), (4, true)]]

private theorem satFormula_mem_EUThreeSAT : satFormula ∈ EUThreeSAT := by
  refine ⟨fun c hc => ?_, ⟨fun v => v = 0 ∨ v = 3, by decide⟩⟩
  simp only [satFormula, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> decide

/-- Positive reduction witness: `toInstance satFormula` lies in `CircleOneTwoDomination` with
target bound `16`. -/
theorem witness_toInstance_sat_mem : toInstance satFormula ∈ CircleOneTwoDomination :=
  (toInstance_mem_iff satFormula).mpr satFormula_mem_EUThreeSAT

example : (toInstance satFormula).bound = 16 := by decide

/-- Unsatisfiable exact-three distinct-variable formula: all 8 clauses over `{x₀, x₁, x₂}`. -/
private def unsatFormula : CNF ℕ :=
  [[(0, true), (1, true), (2, true)], [(0, true), (1, true), (2, false)],
   [(0, true), (1, false), (2, true)], [(0, true), (1, false), (2, false)],
   [(0, false), (1, true), (2, true)], [(0, false), (1, true), (2, false)],
   [(0, false), (1, false), (2, true)], [(0, false), (1, false), (2, false)]]

private theorem unsatFormula_notMem_EUThreeSAT : unsatFormula ∉ EUThreeSAT := by
  rintro ⟨_, τ, hτ⟩
  cases h0 : τ 0 <;> cases h1 : τ 1 <;> cases h2 : τ 2 <;>
    simp [unsatFormula, CNF.eval, Clause.eval, Literal.eval, h0, h1, h2] at hτ

/-- Negative reduction witness: an unsatisfiable `EUThreeSAT` formula maps outside
`CircleOneTwoDomination`. -/
theorem witness_toInstance_unsat_notMem : toInstance unsatFormula ∉ CircleOneTwoDomination := by
  rw [toInstance_mem_iff]
  exact unsatFormula_notMem_EUThreeSAT

/-- Malformed CNF input: satisfiable as raw CNF, but violates distinct variables inside a clause. -/
private def malformedFormula : CNF ℕ :=
  [[(0, true), (0, false), (1, true)]]

/-- Syntax-guard witness: `toInstance` maps malformed formulas to the rejection instance
`⟨⟨[0], []⟩, 0⟩ ∉ CircleOneTwoDomination`. -/
theorem witness_toInstance_malformed_notMem :
    toInstance malformedFormula ∉ CircleOneTwoDomination := by
  rw [toInstance_mem_iff]
  rintro ⟨hexact, -⟩
  have h := hexact [(0, true), (0, false), (1, true)] (by simp [malformedFormula])
  exact absurd h (by decide)

example : toInstance malformedFormula = ⟨⟨[0], []⟩, 0⟩ := by
  have h : EUThreeSAT.syntaxCheck malformedFormula = false := by decide
  simp [toInstance, h]

/-! ### Theorem-surface checks -/

example : CircleOneTwoDomination ∈ NP encCircleOneTwoDomination :=
  CircleOneTwoDomination.mem_NP

example : PolyTimeReducible encCNF encCircleOneTwoDomination EUThreeSAT CircleOneTwoDomination :=
  polyTimeReducible_EUThreeSAT_CircleOneTwoDomination

example : NPHard encCircleOneTwoDomination CircleOneTwoDomination :=
  CircleOneTwoDomination_npHard

example : NPComplete encCircleOneTwoDomination CircleOneTwoDomination :=
  CircleOneTwoDomination_npComplete

end CslibFrontierTests.Computability.Complexity.Problems.CircleOneTwoDomination
