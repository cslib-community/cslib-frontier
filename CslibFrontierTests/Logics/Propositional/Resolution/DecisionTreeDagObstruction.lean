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
concrete 3-line semantic refutation of `(x₀) ∧ (¬x₀)`, `deleteEdges` parallel-edge preservation,
and the unconditional expander Tseitin obstruction at `n = 54001`, `w = 1`.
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
  refine ⟨⟨fun j => ?_, ⟨2, rfl⟩⟩, fun v => ?_⟩
  · match j with
    | 0 =>
      exact Or.inl ⟨[(0, true)], List.mem_cons_self, fun z hz => by simpa [Clause.eval] using hz⟩
    | 1 =>
      exact Or.inl ⟨[(0, false)], List.mem_cons_of_mem _ List.mem_cons_self,
        fun z hz => by simpa [Clause.eval] using hz⟩
    | 2 =>
      refine Or.inr (Or.inr ⟨0, 1, by decide, by decide, fun z ⟨h1, h2⟩ => ?_⟩)
      exact Bool.false_ne_true (h2.symm.trans h1)
  · match v with
    | 0 =>
      exact ⟨DecisionTree.node 0 (.leaf false) (.leaf true), by decide,
        fun z => by cases h : z 0 <;> simp [h]⟩
    | 1 =>
      exact ⟨DecisionTree.node 0 (.leaf true) (.leaf false), by decide,
        fun z => by cases h : z 0 <;> simp [h]⟩
    | 2 => exact ⟨DecisionTree.leaf false, by decide, fun _ => by simp⟩

/-- Multigraph edge-label deletion preserves adjacency when a parallel edge remains outside `D`,
and disconnects vertices once all parallel edges are deleted. -/
example :
    let ends : Fin 2 → Sym2 (Fin 2) := fun _ => s(0, 1)
    (Tseitin.deleteEdges ends {0}).Adj 0 1 ∧ ¬ (Tseitin.deleteEdges ends {0, 1}).Adj 0 1 := by
  refine ⟨⟨by decide, 1, by decide, rfl⟩, ?_⟩
  rintro ⟨_, e, he, _⟩
  match e with
  | 0 | 1 => exact he (by decide)

/-- Unconditional expander Tseitin family at `n = 54001`, `w = 1`: admits a `3`-pebble
Atserias–Dalmau `DuplicatorStrategy` and has no depth-`1` semantic decision-tree refutation. -/
example :
    ∃ m ≤ 120 * 54001, ∃ φ : CNF (Fin m),
      ¬ φ.Satisfiable ∧ Nonempty (CNF.DuplicatorStrategy φ 3) ∧
      ∀ (s : ℕ) (init : Set (Set (Fin m → Bool))) (D : Fin s → Set (Fin m → Bool)),
        (∀ A ∈ init, ∃ c ∈ φ, ∀ z : Fin m → Bool, c.eval z = true → z ∈ A) →
        IsSemanticRefutation init D →
        (∀ v : Fin s, ∃ t : DecisionTree (Fin m) Bool, t.depth ≤ 1 ∧
          ∀ z : Fin m → Bool, z ∈ D v ↔ t.eval z = true) → False := by
  obtain ⟨m, hm, φ, _, _, hunsat, hS, hno⟩ :=
    Tseitin.exists_expander_duplicatorStrategy_and_not_isSemanticRefutation 54001 1
      (by decide) (by decide)
  exact ⟨m, hm, φ, hunsat, hS, hno⟩

end CslibFrontierTests.Resolution.DecisionTreeDagObstruction
