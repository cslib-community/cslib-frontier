/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Problems.RationalLinearProgramming
import Mathlib.Tactic.Linarith

/-!
# Tests for rational, real, and single-variable LP feasibility

Representative `module` client checking concrete feasible and infeasible rational systems,
real-versus-rational equivalence, denominator clearing, single-variable boundary cases (empty
system, zero-coefficient rows, multi-variable rejection), and generated `fun_prop` certificates
across an ordinary `import`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Complexity.Problems.RationalLinearProgramming

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Encoding preservation and generated `fun_prop` certificates -/

example (a : List ℚ) (t : ℚ) :
    encRationalLinearInequality ⟨a, t⟩ = encProd (encList encRat) encRat (a, t) :=
  rfl

example :
    ComputableInPolyTime
      (fun c : RationalLinearInequality => (⟨c.coeffs, c.bound⟩ : RationalLinearInequality))
      encRationalLinearInequality encRationalLinearInequality := by
  fun_prop

/-! ### Feasible and infeasible rational/real systems -/

/-- Feasible rational system `x_0 ≥ 1/3` and `x_0 ≤ 1/2`. -/
private abbrev feasibleRatSys : List RationalLinearInequality :=
  [⟨[-1], -(1 / 3)⟩, ⟨[1], 1 / 2⟩]

private theorem feasibleRatSys_mem_rat : feasibleRatSys ∈ RationalLPFeasibility := by
  refine ⟨fun _ => 2 / 5, ?_⟩
  simp only [feasibleRatSys, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.length_singleton, Finset.range_one, Finset.sum_singleton,
    List.getD_cons_zero]
  constructor <;> linarith

example : feasibleRatSys ∈ RealLPFeasibility :=
  realLPFeasibility_eq_rationalLPFeasibility.symm ▸ feasibleRatSys_mem_rat

example : clearRationalSystem feasibleRatSys ∈ LPFeasibility :=
  (clearRationalSystem_mem_iff feasibleRatSys).mpr feasibleRatSys_mem_rat

/-- Infeasible rational system `x_0 ≥ 3/4` and `x_0 ≤ 1/2`. -/
private abbrev infeasibleRatSys : List RationalLinearInequality :=
  [⟨[-1], -(3 / 4)⟩, ⟨[1], 1 / 2⟩]

private theorem infeasibleRatSys_notMem_real : infeasibleRatSys ∉ RealLPFeasibility := by
  rintro ⟨x, hx⟩
  have h1 := hx ⟨[-1], -(3 / 4)⟩ (by simp [infeasibleRatSys])
  have h2 := hx ⟨[1], 1 / 2⟩ (by simp [infeasibleRatSys])
  simp at h1 h2
  linarith

/-! ### Unbounded-index ordered-field transfer witness -/

example : ([⟨[2], 1⟩, ⟨[-2], -1⟩] : List LinearInequality) ∈ LPFeasibility := by
  rw [LPFeasibility.mem_iff_exists_forall_sum_range_le (K := ℝ)]
  refine ⟨fun _ => (1 : ℝ) / 2, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.length_singleton, Finset.range_one, Finset.sum_singleton, List.getD_cons_zero]
  constructor <;> norm_num

/-! ### Single-variable boundary cases -/

/-- The empty system belongs to `SingleVarLPFeasibility` and `SingleVarRationalLPFeasibility`. -/
example : ([] : List LinearInequality) ∈ SingleVarLPFeasibility :=
  ⟨by simp, ⟨0, by simp⟩⟩

example : ([] : List RationalLinearInequality) ∈ SingleVarRationalLPFeasibility :=
  ⟨by simp, ⟨0, by simp⟩⟩

/-- A zero-coefficient row with nonnegative bound is feasible in `SingleVarLPFeasibility`. -/
example : ([⟨[0], 0⟩] : List LinearInequality) ∈ SingleVarLPFeasibility :=
  ⟨by simp, ⟨0, by simp⟩⟩

/-- A zero-coefficient row with negative bound is infeasible. -/
example : ([⟨[0], -1⟩] : List LinearInequality) ∉ SingleVarLPFeasibility := by
  rintro ⟨_, x, hx⟩
  have h := hx ⟨[0], -1⟩ (by simp)
  simp at h
  linarith

/-- A multi-variable row is excluded from `SingleVarLPFeasibility` even when LP-feasible. -/
example : ([⟨[1, 1], 1⟩] : List LinearInequality) ∉ SingleVarLPFeasibility := by
  rintro ⟨hlen, _⟩
  have := hlen ⟨[1, 1], 1⟩ (by simp)
  simp at this

example : feasibleRatSys ∈ SingleVarRationalLPFeasibility :=
  ⟨by simp [feasibleRatSys], feasibleRatSys_mem_rat⟩

example : infeasibleRatSys ∉ SingleVarRationalLPFeasibility := fun ⟨_, hrat⟩ =>
  infeasibleRatSys_notMem_real (realLPFeasibility_eq_rationalLPFeasibility.symm ▸ hrat)

end CslibFrontierTests.Computability.Complexity.Problems.RationalLinearProgramming
