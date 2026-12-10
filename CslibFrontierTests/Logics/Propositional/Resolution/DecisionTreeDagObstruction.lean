/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.Resolution.DecisionTreeDagObstruction

/-!
# Boundary and witness tests for `Resolution.DecisionTreeDagObstruction`

Exercises non-vacuity of the `IsSemanticRefutation` + depth-`≤ w` decision-tree interface via a
concrete 3-line semantic refutation of `(x₀) ∧ (¬x₀)` and the unconditional expander Tseitin
obstruction at `n = 54001`, `w = 1`.
-/

namespace CslibFrontierTests.Resolution.DecisionTreeDagObstruction

open Cslib Cslib.Logic.PL

/-- Non-vacuous positive instance: `φ = [[(0, true)], [(0, false)]]` admits a 3-line
`IsSemanticRefutation` whose lines are all decided by depth-`≤ 1` decision trees. -/
example :
    let φ : CNF (Fin 1) := [[(0, true)], [(0, false)]]
    let init : Set (Set (Fin 1 → Bool)) := {A | ∃ c ∈ φ, ∀ z, c.eval z = true → z ∈ A}
    let D : Fin 3 → Set (Fin 1 → Bool) := fun
      | 0 => {z | z 0 = true}
      | 1 => {z | z 0 = false}
      | 2 => ∅
    IsSemanticRefutation init D ∧
      ∀ v : Fin 3, ∃ t : DecisionTree (Fin 1) Bool, t.depth ≤ 1 ∧
        ∀ z : Fin 1 → Bool, z ∈ D v ↔ t.eval z = true := by
  intro φ init D
  refine ⟨⟨fun j => ?_, ⟨2, rfl⟩⟩, fun v => ?_⟩
  · match j with
    | 0 =>
      refine Or.inl ⟨[(0, true)], by simp [φ], fun z hz => ?_⟩
      simpa [D, Clause.eval] using hz
    | 1 =>
      refine Or.inl ⟨[(0, false)], by simp [φ], fun z hz => ?_⟩
      simpa [D, Clause.eval] using hz
    | 2 =>
      refine Or.inr (Or.inr ⟨0, 1, by decide, by decide, fun z ⟨h0, h1⟩ => ?_⟩)
      simp only [D, Set.mem_ofPred_eq] at h0 h1
      rw [h0] at h1
      exact Bool.noConfusion h1
  · match v with
    | 0 =>
      refine ⟨.node 0 (.leaf false) (.leaf true), by decide, fun z => ?_⟩
      cases hz : z 0 <;> simp [D, DecisionTree.eval, hz]
    | 1 =>
      refine ⟨.node 0 (.leaf true) (.leaf false), by decide, fun z => ?_⟩
      cases hz : z 0 <;> simp [D, DecisionTree.eval, hz]
    | 2 =>
      refine ⟨.leaf false, by decide, fun z => by simp [D, DecisionTree.eval]⟩

/-- Concrete expander Tseitin instantiation at `n = 54001`, `w = 1` returning an unsatisfiable
connected-multigraph Tseitin formula with a `3`-pebble `DuplicatorStrategy` and no depth-`1`
`IsSemanticRefutation`. -/
example :
    ∃ m ≤ 120 * 54001, ∃ (ends : Fin m → Sym2 (Fin 54001)) (χ : Fin 54001 → Bool),
      let φ := CNF.tseitinFormula ends χ
      (Multigraph.toSimpleGraph ends).Connected ∧
      φ.length ≤ 2 ^ 120 * 54001 ∧ (∀ c ∈ φ, c.length ≤ 120) ∧ ¬ φ.Satisfiable ∧
      Nonempty (CNF.DuplicatorStrategy φ 3) ∧
      ∀ (s : ℕ) (init : Set (Set (Fin m → Bool))) (D : Fin s → Set (Fin m → Bool)),
        (∀ A ∈ init, ∃ c ∈ φ, ∀ z : Fin m → Bool, c.eval z = true → z ∈ A) →
        IsSemanticRefutation init D →
        (∀ v : Fin s, ∃ t : DecisionTree (Fin m) Bool, t.depth ≤ 1 ∧
          ∀ z : Fin m → Bool, z ∈ D v ↔ t.eval z = true) → False :=
  Tseitin.exists_expander_duplicatorStrategy_and_not_isSemanticRefutation 54001 1
    (by decide) (by decide)

end CslibFrontierTests.Resolution.DecisionTreeDagObstruction
