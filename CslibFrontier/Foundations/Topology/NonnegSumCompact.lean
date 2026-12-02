/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, next to `Convexity.StdSimplex.compactSpace`)

public import CslibFrontier.Init
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Compactness of budget sets of nonnegative vectors

`isCompact_nonneg_sum_le` shows that on a finite index type the nonnegative real vectors with
coordinate sum at most `c` form a compact set: each coordinate lies in `[0, c]`, so the set is a
closed subset of a product of compact intervals. This covers capacity, budget and
sub-probability sets of allocations. For the probability simplex itself (sum exactly `1`) use
Mathlib's `Convexity.StdSimplex.compactSpace` through
`Convexity.StdSimplex.range_toFun_comp_weights`.
-/

public section

/-- On a finite index type, the nonnegative real vectors with coordinate sum at most `c` form a
compact set. -/
theorem isCompact_nonneg_sum_le {ι : Type*} [Fintype ι] (c : ℝ) :
    IsCompact {v : ι → ℝ | (∀ i, 0 ≤ v i) ∧ ∑ i, v i ≤ c} :=
  (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset
    (isClosed_Ici.inter
      (isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const))
    fun _ hv i _ =>
      ⟨hv.1 i, (Finset.single_le_sum (fun k _ => hv.1 k) (Finset.mem_univ i)).trans hv.2⟩
