/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.StabbingPlanes

/-!
# Tests for Stabbing Planes (`SP`) Proof System

Exercises `FarkasCert`, `Tree`, `Tree.not_satisfiable`, `of_resolution`, and
`exists_tseitin_quasipoly` on concrete unsatisfiable CNFs and a 2-vertex odd-charge Tseitin
multigraph from a strict `module` client.
-/

namespace CslibFrontierTests.Logics.Propositional.StabbingPlanes

open Cslib Cslib.Logic.PL Cslib.Logic.PL.StabbingPlanes

/-- A concrete single-leaf `StabbingPlanes.Tree` refuting `[x₀] ∧ [¬x₀]` certifies
unsatisfiability with size `1`, depth `0`, and `maxLeafMul = 1`. -/
example :
    let φ : CNF Unit := [[((), true)], [((), false)]]
    ∃ T : Tree φ [], T.size = 1 ∧ T.depth = 0 ∧ T.maxLeafMul = 1 ∧ ¬ φ.Satisfiable := by
  intro φ
  let T : Tree φ [] := Tree.leaf
    { clauseMul := fun _ => 1
      ctxMul := Fin.elim0
      nonnegMul := 0
      leOneMul := 0
      cert_sound := by
        constructor
        · ext v
          cases v
          simp [φ, Clause.toIneq, Ineq.nonneg, Ineq.leOne, Fin.sum_univ_two]
        · simp [φ, Clause.toIneq, Ineq.nonneg, Ineq.leOne, Fin.sum_univ_two] }
  refine ⟨T, rfl, rfl, ?_, T.not_satisfiable⟩
  simp [T, Tree.maxLeafMul, FarkasCert.maxClauseMul]

/-- Concrete Resolution-to-Stabbing-Planes compilation on `[x₀] ∧ [¬x₀]`. -/
example :
    let φ : CNF (Fin 1) := [[(0, true)], [(0, false)]]
    ∃ T : Tree φ [], T.size ≤ 55 ∧ T.depth ≤ 27 := by
  intro φ
  have h1 : CNF.IsProof φ [[(0, true)]] := CNF.IsProof.nil.mem (by simp [φ])
  have h2 : CNF.IsProof φ [[(0, false)], [(0, true)]] := h1.mem (by simp [φ])
  have h3 : CNF.IsProof φ ([] :: [[(0, false)], [(0, true)]]) := by
    have hr := h2.resolvent (c₁ := [(0, true)]) (c₂ := [(0, false)]) (v := (0 : Fin 1))
      (by simp) (by simp) (by simp) (by simp)
    simpa [Clause.resolvent] using hr
  obtain ⟨T, hsz, hdp⟩ := of_resolution (s := 3) ⟨_, h3, by simp, by decide⟩
  rw [Fintype.card_fin] at hsz hdp
  exact ⟨T, hsz, hdp⟩

/-- Concrete unit-coefficient Stabbing Planes refutation of a 2-vertex, 1-edge odd-charge Tseitin
multigraph via `exists_tseitin_quasipoly`. -/
example :
    let ends : Fin 1 → Sym2 (Fin 2) := fun _ => s((0 : Fin 2), (1 : Fin 2))
    let χ : Fin 2 → Bool := fun v => decide (v = 0)
    ∃ T : Tree (CNF.tseitinFormula ends χ) [],
      T.maxCoeff ≤ 1 ∧ T.depth ≤ 3 ∧ T.size ≤ 16 := by
  intro ends χ
  have hdeg : ∀ v : Fin 2, (Multigraph.incidence ends v).card ≤ 1 := fun v =>
    (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])
  have hodd : parityOn (Finset.univ : Finset (Fin 2)) χ = true := by decide
  obtain ⟨T, hmc, hdp, hsz⟩ := exists_tseitin_quasipoly ends hodd hdeg
  rw [Fintype.card_fin, Fintype.card_fin] at hdp hsz
  exact ⟨T, hmc, hdp.trans (by decide), hsz.trans (by decide)⟩

end CslibFrontierTests.Logics.Propositional.StabbingPlanes
