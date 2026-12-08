/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
module
-- upstream: local-only (test file)

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.IndependentTransversal
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tests for independent transversals

* Alon's theorem applies to the perfect matching `k ~ k + 6` between the two halves of `Fin 12`:
  every vertex has one neighbour in the other part, and parts of size `6 ≥ 2 e` are the smallest
  that the bound admits for `Δ = 1`.
* The average-degree corollary applies to the star joining vertex `0` to the `22` vertices of the
  other half of `Fin 44`. Vertex `0` has degree `22`, so Alon's theorem would need parts of size
  at least `2 e · 22 > 22`, but the average degree of each part is `1` and `22 = 22 · 1`.
-/

public section

open Finset Cslib.Combinatorics.SimpleGraph

namespace Cslib.Tests.IndependentTransversal

/-! ### Alon's theorem on a perfect matching -/

/-- The perfect matching `k ~ k + 6` on `Fin 12`. -/
def matching : SimpleGraph (Fin 12) where
  Adj u v := u.val + 6 = v.val ∨ v.val + 6 = u.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

instance : DecidableRel matching.Adj := fun u v =>
  inferInstanceAs (Decidable (u.val + 6 = v.val ∨ v.val + 6 = u.val))

/-- The two halves of `Fin 12`. -/
def halves (i : Fin 2) : Finset (Fin 12) := {v | v.val / 6 = i.val}

example : ∃ f : Fin 2 → Fin 12, (∀ i, f i ∈ halves i) ∧
    Pairwise fun i j => ¬matching.Adj (f i) (f j) := by
  refine exists_independent_transversal (Δ := 1)
    (by unfold Pairwise Function.onFun; decide +kernel) (by decide +kernel) (by decide +kernel)
    fun i => ?_
  rw [show #(halves i) = 6 by revert i; decide +kernel]
  norm_num
  linarith [Real.exp_one_lt_d9]

/-- Parts of size `5` are too small for `Δ = 1`. -/
example : ¬2 * Real.exp 1 * 1 ≤ 5 := by
  linarith [Real.exp_one_gt_d9]

/-! ### The average-degree corollary on a star -/

/-- The star joining vertex `0` to every vertex `v ≥ 22` of `Fin 44`. -/
def star : SimpleGraph (Fin 44) where
  Adj u v := (u.val = 0 ∧ 22 ≤ v.val) ∨ (v.val = 0 ∧ 22 ≤ u.val)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

instance : DecidableRel star.Adj := fun u v =>
  inferInstanceAs (Decidable ((u.val = 0 ∧ 22 ≤ v.val) ∨ (v.val = 0 ∧ 22 ≤ u.val)))

/-- The two halves of `Fin 44`. -/
def halves₂ (i : Fin 2) : Finset (Fin 44) := {v | v.val / 22 = i.val}

/-- Vertex `0` has `22` neighbours in the union of the parts. -/
example : #{u ∈ univ.biUnion halves₂ | star.Adj 0 u} = 22 := by decide +kernel

example : ∃ f : Fin 2 → Fin 44, (∀ i, f i ∈ halves₂ i) ∧
    Pairwise fun i j => ¬star.Adj (f i) (f j) :=
  exists_independent_transversal_of_sum_degree_le (M := 1)
    (by unfold Pairwise Function.onFun; decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

end Cslib.Tests.IndependentTransversal
