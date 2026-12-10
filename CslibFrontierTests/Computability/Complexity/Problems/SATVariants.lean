/-
Copyright (c) 2026 vhalan anandarajah. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vhalan anandarajah
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Problems.QuantifiedSAT.WidthThree
import CslibFrontier.Computability.Complexity.Problems.SAT.SingleTape

/-!
# Quantified Width-Three SAT and Single-Tape SAT Concrete Witnesses

Consolidated concrete `decide` tests for width-3 QSAT and single-tape SAT family boundaries.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.WidthThree

open Cslib.Complexity Cslib.Complexity.QuantifiedSAT.WidthThree
open Cslib.Logic.PL

example : SigmaPComplete 1 encoding (SigmaWidthThree 1) := sigmaWidthThree_complete (by decide)
example : SigmaPComplete 2 encoding (SigmaWidthThree 2) := sigmaWidthThree_complete (by decide)
example : SigmaPComplete 3 encoding (SigmaWidthThree 3) := sigmaWidthThree_complete (by decide)
example : PiPComplete 3 encoding (PiWidthThree 3) := piWidthThree_complete (by decide)
example : PiPComplete 4 encoding (PiWidthThree 4) := piWidthThree_complete (by decide)

-- These checks distinguish the signs without allowing quantifier choices to mask a reversal.
example : (prenexAt true ⟨[[0]], [[(0, true)]]⟩).matrix.eval (fun _ => true) = true := by decide
example : (prenexAt true ⟨[[0]], [[(0, false)]]⟩).matrix.eval (fun _ => true) = false := by decide
example : (prenexAt false ⟨[[0]], [[(0, true)]]⟩).matrix.eval (fun _ => true) = true := by decide
example : (prenexAt false ⟨[[0]], [[(0, false)]]⟩).matrix.eval (fun _ => true) = false := by decide

-- A unit literal is existentially satisfiable. Two opposite unit clauses are inconsistent.
example : (⟨[[0]], [[(0, true)]]⟩ : Instance) ∈ SigmaWidthThree 1 := by decide
example : (⟨[[0]], [[(0, true)], [(0, false)]]⟩ : Instance) ∉ SigmaWidthThree 1 := by decide

-- The disjunction of opposite signs is universally true. A single literal is not.
example : (⟨[[0]], [[(0, true)], [(0, false)]]⟩ : Instance) ∈ PiWidthThree 1 := by decide
example : (⟨[[0]], [[(0, true)]]⟩ : Instance) ∉ PiWidthThree 1 := by decide

-- CNF and DNF have opposite truth values on empty matrices and empty rows.
example : (⟨[[]], []⟩ : Instance) ∈ SigmaWidthThree 1 := by decide
example : (⟨[[]], [[]]⟩ : Instance) ∉ SigmaWidthThree 1 := by decide
example : (⟨[[], []], []⟩ : Instance) ∉ SigmaWidthThree 2 := by decide
example : (⟨[[], []], [[]]⟩ : Instance) ∈ SigmaWidthThree 2 := by decide

-- Out-of-range widths, an unbound variable and the wrong number of blocks are rejected.
example : (⟨[[0]], [[(0, true), (0, true), (0, true), (0, true)]]⟩ : Instance) ∉
    SigmaWidthThree 1 := by decide
example : (⟨[[0]], [[], [(0, true), (0, true), (0, true), (0, true)]]⟩ : Instance) ∉
    PiWidthThree 1 := by decide
example : (⟨[[0]], [[(1, true)]]⟩ : Instance) ∉ SigmaWidthThree 1 := by decide
example : (⟨[[], []], []⟩ : Instance) ∉ SigmaWidthThree 1 := by decide

end CslibFrontierTests.WidthThree

namespace CslibFrontierTests.SingleTape

open Cslib.Complexity Cslib.Turing

private def haltMachine : SingleTapeTM Bool where
  State := Unit
  q₀ := ()
  tr _ s := (⟨s, none⟩, none)

example : satEqualityFamilyLength 0 = 0 := by
  simpa only [Nat.mul_zero, zero_mul, Nat.le_zero] using satEqualityFamilyLength_le 0

example : ¬ haltMachine.DecidesByHeadInTime id (encCNF '' SAT) true (fun n => n + 1) := by
  simpa only [one_mul] using
    (singleTape_sat_no_linear (tm := haltMachine) (ι := id) (yes := true) (C := 1))

/-- At this family length the quadratic bound excludes a one-step clock for the one-state
machine, even if the clock is unrestricted at other lengths. -/
example {T : ℕ → ℕ} (decides : haltMachine.DecidesByHeadInTime id (encCNF '' SAT) true T) :
    1 < T (satEqualityFamilyLength 26753) := by
  let N := satEqualityFamilyLength 26753
  have hN : 26753 ≤ N := le_satEqualityFamilyLength _
  have bound := singleTape_sat_quadratic_log_lower decides 26753 (by decide)
  change N ^ 2 ≤ 13376 * (Nat.log2 N + 1) * T N at bound
  by_contra! time
  have hlog : Nat.log2 N + 1 ≤ 2 * N := by
    have := Nat.log2_le_self N
    omega
  have hsmall : N ^ 2 ≤ 26752 * N := by
    calc
      _ ≤ 13376 * (Nat.log2 N + 1) * T N := bound
      _ ≤ 13376 * (2 * N) * 1 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hlog) time
      _ = _ := by omega
  rw [pow_two] at hsmall
  have := Nat.le_of_mul_le_mul_right hsmall (by omega)
  omega

end CslibFrontierTests.SingleTape
