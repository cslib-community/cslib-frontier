/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.HyperplaneParitySeparation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! # Tests for Hyperplane-Atom Parity Separation -/

public section

namespace CslibFrontierTests.Foundations.BooleanAnalysis.HyperplaneParitySeparation

open Cslib Cslib.BitString

/-- Explicit sharpness check at `n = 3` (`h = 2`): odd-weight sums `1` and `3` separate all
even and odd inputs on `{0, 1}³`. -/
example :
    let w : Fin 2 → Fin 3 → ℝ := fun _ _ => 1
    let c : Fin 2 → ℝ := fun i => (2 * i.val + 1 : ℝ)
    hyperplaneIncidence w c ![false, false, false] ≠
      hyperplaneIncidence w c ![true, true, true] ∧
    signVal (parity 3 ![false, true, false]) *
      (1 - 2 * ∑ i : Fin 2, if (∑ r : Fin 3, w i r * ((![false, true, false] r).toNat : ℝ)) =
        c i then (1 : ℝ) else 0) = 1 :=
  ⟨(hyperplane_parity_separation_sharp (n := 3)).2 _ _ (by decide) (by decide),
    (hyperplane_parity_separation_sharp (n := 3)).1 _⟩

/-- Non-trivial negative-boundary check at `n = 3`: a single hyperplane `w₀ = ![1, 2, 0], c₀ = 2`
cannot separate even and odd parities on `BitString 3` (`y = ![true, true, false]` and
`y' = ![false, false, true]` both yield `∅`), and no single-atom combination separates `n = 3`. -/
example :
    let w : Fin 1 → Fin 3 → ℝ := fun _ => ![1, 2, 0]
    let c : Fin 1 → ℝ := fun _ => 2
    (∃ y y' : BitString 3, parity 3 y = false ∧ parity 3 y' = true ∧
      hyperplaneIncidence w c y = hyperplaneIncidence w c y') ∧
    ¬ ∃ (w' : Fin 1 → Fin 3 → ℝ) (c' : Fin 1 → ℝ) (β₀ : ℝ) (β : Fin 1 → ℝ),
      ∀ y : BitString 3, 0 < signVal (parity 3 y) *
        (β₀ + ∑ i : Fin 1, β i *
          if (∑ r : Fin 3, w' i r * ((y r).toNat : ℝ)) = c' i then 1 else 0) := by
  refine ⟨⟨![true, true, false], ![false, false, true], by decide, by decide, ?_⟩, ?_⟩
  · ext i; fin_cases i; simp [hyperplaneIncidence, Fin.sum_univ_three]
  · rintro ⟨w', c', β₀, β, hpos⟩
    exact absurd (hyperplane_parity_separation_of_pos w' c' β₀ β hpos) (by decide)

/--
info: 'Cslib.BitString.hyperplane_parity_separation'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.hyperplane_parity_separation

/--
info: 'Cslib.BitString.hyperplane_parity_separation_of_pos'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.hyperplane_parity_separation_of_pos

/--
info: 'Cslib.BitString.hyperplane_parity_separation_sharp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.hyperplane_parity_separation_sharp

end CslibFrontierTests.Foundations.BooleanAnalysis.HyperplaneParitySeparation
