/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazParams
import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazTriangleDAG
import Mathlib.Tactic.NormNum

/-!
# Strict-`module` tests for `RealWPluck.HarnikRazTriangleDAG`

Verifies concrete YES/NO witnesses and disjointness on `(hrYesSet 10, hrNoSet 10)`, plus a
non-trivial quantitative lower bound (`1000000 < S`) on any Triangle-DAG covering
`hrYesSet 10 × hrNoSet 10`.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Monotone.RealWPluck.HarnikRazTriangleDAG

open Cslib.Circuits.Monotone.RealWPluck

/-- Concrete YES/NO witnesses for every `ℓ ≥ 1` (in particular `ℓ = 10`): the zero polynomial graph
belongs to `hrYesSet ℓ`, `hrNoSet ℓ` is nonempty, and no YES element is contained in any NO
element. -/
example (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    let P₀ : Fin (hrD 2 ℓ) → Fin (hrQ 2 ℓ) := fun _ => ⟨0, hrQ_pos 2 ℓ⟩
    padToN (hrN 2 ℓ) (hrGraph 2 ℓ P₀) ∈ hrYesSet ℓ ∧
      (hrNoSet ℓ).Nonempty ∧
      ∀ y ∈ hrNoSet ℓ, ¬ padToN (hrN 2 ℓ) (hrGraph 2 ℓ P₀) ⊆ y := by
  intro P₀
  have hmem : padToN (hrN 2 ℓ) (hrGraph 2 ℓ P₀) ∈ hrYesSet ℓ := by
    rw [hrYesSet]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ P₀)
  exact ⟨hmem, hrNoSet_nonempty hℓ, fun y hy => hrYesSet_not_subset_hrNoSet ℓ hmem hy⟩

/-- Quantitative non-vacuity at `N = hrN 2 10` (`hrEll 2 N = 10`): every Triangle-DAG covering
`hrYesSet 10 × hrNoSet 10` has strictly more than `1000000` internal nodes. -/
example {S : ℕ}
    (T : TriangleDAG (hrN 2 (hrEll 2 (hrN 2 10))) S
      (hrYesSet (hrEll 2 (hrN 2 10))) (hrNoSet (hrEll 2 (hrN 2 10)))) :
    1000000 < S := by
  have hlb := harnikRaz_triangleDAG_size_lb (N := hrN 2 10) le_rfl T
  have hell : hrEll 2 (hrN 2 10) = 10 := hrEll_hrN (k := 2) le_rfl (by omega)
  have h20 := (hrP2_no_sound (k := 2) (ℓ := 10) le_rfl (by decide)).right
  rw [hell] at hlb
  have h1 : (1 - (2 : ℝ) ^ (-(20 : ℤ))) * (4 : ℝ) ^ (10 : ℕ) ≤
      (1 - ((hrQ 2 10 : ℝ) ^ (hrD 2 10))⁻¹) * (4 : ℝ) ^ (10 : ℕ) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hnum : (1000000 : ℝ) < (1 - (2 : ℝ) ^ (-(20 : ℤ))) * (4 : ℝ) ^ (10 : ℕ) := by norm_num
  have hreal : (1000000 : ℝ) < (S : ℝ) := lt_of_lt_of_le hnum (h1.trans hlb)
  exact_mod_cast hreal

end CslibFrontierTests.Computability.Circuit.Monotone.RealWPluck.HarnikRazTriangleDAG
