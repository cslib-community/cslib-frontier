/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Foundations.Combinatorics.SharedSummaries
import Mathlib.Data.ZMod.Basic

/-!
# Shared summaries for coupled parity constraints

Each of two blocks contains two bits over `ZMod 2`. Its constraint equates its first bit
with the parity of the other block. Kernel shifts preserve the other block's parity,
so the shared-summary theorem factors the natural-number solution count by the two
parity measurements, including when arbitrary local restrictions are imposed.

This client exercises both relaxed hypotheses: the measurement scalars have characteristic
two, and the weights lie in `ℕ`, which is a commutative semiring but not a ring.
-/

namespace CslibFrontierTests.SharedSummaries

open Cslib
open scoped BigOperators

private def parity : (Bool → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  (LinearMap.proj false : (Bool → ZMod 2) →ₗ[ZMod 2] ZMod 2) +
    (LinearMap.proj true : (Bool → ZMod 2) →ₗ[ZMod 2] ZMod 2)

private def factor (g : Bool) (x : Bool → Bool → ZMod 2) : ℕ :=
  if x g false = parity (x (!g)) then 1 else 0

private theorem factor_shift (g h : Bool) (hne : h ≠ g)
    (x : Bool → Bool → ZMod 2) (delta : Bool → ZMod 2)
    (hdelta : parity delta = 0) :
    factor g (x + Pi.single h delta) = factor g x := by
  have hlocal : (x + Pi.single h delta : Bool → Bool → ZMod 2) g = x g := by
    simp [Ne.symm hne]
  have hmeasure (i : Bool) :
      parity ((x + Pi.single h delta : Bool → Bool → ZMod 2) i) = parity (x i) := by
    by_cases hi : i = h
    · subst i
      simp [hdelta]
    · simp [Pi.single_eq_of_ne hi]
  simp only [factor, hlocal, hmeasure]

private def representative (y : Bool → ZMod 2) : Bool → Bool → ZMod 2 :=
  fun g => Pi.single false (y g)

/-- Count the coupled constraints using parity fibers, with natural-number weights. -/
example (allowed : Bool → Finset (Bool → ZMod 2)) :
    (∑ x ∈ Fintype.piFinset allowed, ∏ g, factor g x) =
      ∑ y ∈ Fintype.piFinset (fun _ : Bool => (Finset.univ : Finset (ZMod 2))),
        SharedSummaries.fiberContribution (fun _ => parity) allowed factor
          (fun y _ => representative y) y := by
  refine SharedSummaries.sum_prod_eq_sum_measurement_fibers
    (fun _ => parity) (fun _ => Finset.univ) (fun _ _ => Finset.mem_univ _)
    allowed factor
    (SharedSummaries.fiber_locality_of_kernel_shifts
      (fun _ => parity) factor factor_shift)
    (fun y _ => representative y) ?_
  intro y hy g
  simp [representative, parity]

/-- Without local restrictions, exactly four of the sixteen assignments satisfy both constraints. -/
example : (∑ x : Bool → Bool → ZMod 2, ∏ g, factor g x) = 4 := by
  decide

end CslibFrontierTests.SharedSummaries
