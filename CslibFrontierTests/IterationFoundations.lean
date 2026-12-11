/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Circuit.Iteration
import CslibFrontier.Foundations.Combinatorics.FunctionalGraph.Checkpoints
import CslibFrontier.Foundations.Combinatorics.FunctionalGraph.Cycle
import CslibFrontier.Foundations.Combinatorics.FunctionalGraph.Powers

/-!
# Iteration foundation boundary and axiom checks

Checks `transientDepth` on a non-periodic state (`toZero`), the empty type (`Empty`), necessity
of `0 < L` for checkpoints, non-Boolean circuit iteration, and axiom-freeness of
`Circuit.cost_program_iterate`.
-/

namespace CslibFrontierTests.IterationFoundations

open Cslib Cslib.Circuits Cslib.FunctionalGraph Function

private def toZero : Fin 2 → Fin 2 := fun _ => 0

private theorem toZero_iterate_succ (k : ℕ) (x : Fin 2) : toZero^[k + 1] x = 0 := by
  rw [iterate_succ_apply']; rfl

-- State `1` has transient depth `1` under the constant map onto `0`.
example : transientDepth toZero 1 = 1 := by
  have h0 : toZero^[1] 1 ∈ periodicPts toZero := mk_mem_periodicPts one_pos rfl
  have h1 : (1 : Fin 2) ∉ periodicPts toZero := by
    rintro ⟨p, hp, hper⟩
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
    have := hper.eq
    rw [toZero_iterate_succ] at this
    exact absurd this (by decide)
  have hle := (iterate_mem_periodicPts_iff toZero 1 1).mp h0
  have hpos : transientDepth toZero 1 ≠ 0 := fun h => h1 ((transientDepth_eq_zero_iff _ _).mp h)
  omega

-- Empty-type boundary: the only power is the empty function (`μ + λ = 0 + 1`).
example (f : Empty → Empty) : Nat.card (Set.range fun T : ℕ => f^[T]) = 1 := by
  rw [card_range_iterate]
  simp [maxTransientDepth, cyclePeriod]

-- Necessity of `0 < L` in checkpoint packing: `L = 0` is unsatisfiable.
example (f : ℕ → ℕ) (H : Finset ℕ) (x : ℕ) :
    ¬(Repeats f x 0 ∨ ∃ d < 2 * 0, f^[d] x ∈ H) := by
  rintro (⟨i, j, _, hj, _⟩ | ⟨d, hd, _⟩) <;> omega

-- Non-Boolean circuit iteration (`ℕ` successor) including zero steps and weighted cost.
private abbrev succSignature : Signature where
  Op := Unit
  Arity _ := 1

private def succInterpretation : Interpretation succSignature ℕ := fun _ x => x 0 + 1

private def succCircuit : Circuit succSignature 1 1 :=
  ⟨.gate .empty ⟨(), fun _ => .input 0⟩, fun _ => .gate 0⟩

example :
    (succCircuit.iterate 3).eval succInterpretation ![4] = ![7] ∧
    (succCircuit.iterate 5).program.cost (fun _ => 7) = 35 ∧
    (succCircuit.iterate 0).size = 0 :=
  ⟨by rw [Circuit.eval_iterate]; decide,
   by rw [Circuit.cost_program_iterate]; rfl,
   by simp [succCircuit]⟩

/--
info: 'Cslib.Circuits.Circuit.cost_program_iterate' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Circuit.cost_program_iterate

end CslibFrontierTests.IterationFoundations
