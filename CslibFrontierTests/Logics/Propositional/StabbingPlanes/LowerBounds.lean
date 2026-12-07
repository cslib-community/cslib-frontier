/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.StabbingPlanes.LowerBounds

/-!
# Tests for Stabbing Planes Communication Extraction and Depth Lower Bounds

Concrete instances exercising `SearchCNF`, `RealProtocol`, `exists_realProtocol_of_tree`,
`exists_protocol_of_tree`, `ecomplexity_searchCNF_le`, `liftCNF`, and the lifted Tseitin
lower bound headline.
-/

namespace CslibFrontierTests.Logics.Propositional.StabbingPlanes.LowerBounds

open Cslib.Logic.PL Cslib.Logic.PL.StabbingPlanes Cslib.Communication

example :
    let φ : CNF (Unit ⊕ Unit) := [[(.inl (), true)], [(.inl (), false)]]
    (∃ P : RealProtocol (Unit → Bool) (Unit → Bool) (Clause (Unit ⊕ Unit)),
      P.Solves (SearchCNF φ) Set.univ Set.univ ∧ P.depth ≤ 1 ∧ P.leafCount ≤ 2) ∧
    (∃ P : Protocol (Unit → Bool) (Unit → Bool) (Clause (Unit ⊕ Unit)),
      P.Solves (SearchCNF φ) Set.univ Set.univ ∧ P.depth ≤ 4) ∧
    Protocol.ecomplexity (SearchCNF φ) Set.univ Set.univ ≤ (4 : ℕ) := by
  intro φ
  let T : Tree φ [] := Tree.leaf
    { clauseMul := fun _ => 1
      ctxMul := Fin.elim0
      nonnegMul := 0
      leOneMul := 0
      cert_sound := by
        constructor
        · ext v
          rcases v with ⟨⟩ | ⟨⟩ <;>
            simp [φ, Clause.toIneq, Ineq.contra, Ineq.nonneg, Ineq.leOne, Fin.sum_univ_two]
        · simp [φ, Clause.toIneq, Ineq.contra, Ineq.nonneg, Ineq.leOne, Fin.sum_univ_two] }
  have hW : T.maxCoeff ≤ 0 := by simp [T, Tree.maxCoeff]
  have hM : T.maxLeafMul ≤ 1 := by simp [T, Tree.maxLeafMul, FarkasCert.maxClauseMul]
  have h4 : T.depth * (Nat.clog 2 (2 * Fintype.card Unit * 0 + 1) + 1) +
      Nat.clog 2 φ.length * (Nat.clog 2 (2 * Fintype.card Unit * φ.length * 1 + 1) + 1) ≤ 4 := by
    simp only [T, φ, Tree.depth, Fintype.card_unique, List.length_cons, List.length_nil]
    decide
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨P, hS, hd, hl⟩ := exists_realProtocol_of_tree T
    refine ⟨P, hS, hd.trans ?_, hl.trans ?_⟩
    · simp only [T, φ, Tree.depth, List.length_cons, List.length_nil]; decide
    · simp only [T, φ, Tree.size, List.length_cons, List.length_nil]; decide
  · obtain ⟨P, hS, hd⟩ := exists_protocol_of_tree T hW hM
    exact ⟨P, hS, hd.trans h4⟩
  · exact (ecomplexity_searchCNF_le T hW hM).trans (Nat.cast_le.2 h4)

example :
    (liftCNF ([[((0 : Fin 1), true)]] : CNF (Fin 1)) 1).eval
      (Sum.elim (Function.uncurry (fun _ _ => true)) (Function.uncurry (fun _ _ => true))) =
      true ∧
    ¬ (liftCNF ([[((0 : Fin 1), true)], [((0 : Fin 1), false)]] : CNF (Fin 1)) 1).Satisfiable := by
  constructor
  · rw [eval_liftCNF_eq_true_iff]
    decide
  · refine not_satisfiable_liftCNF ?_
    rintro ⟨σ, hσ⟩
    cases h : σ 0 <;> simp [CNF.eval, Clause.eval, Literal.eval, h] at hσ

example :
    let ψ : CNF (Fin 1) := [[((0 : Fin 1), true)]]
    (liftCNF ψ 1).length ≤ 4 ∧ ∀ d ∈ liftCNF ψ 1, d.length ≤ 2 := by
  refine ⟨?_, fun d hd => ?_⟩
  · simpa using length_liftCNF_le (ψ := [[((0 : Fin 1), true)]]) (w := 1) (by simp) 1
  · simpa using length_mem_liftCNF_le (ψ := [[((0 : Fin 1), true)]]) (w := 1) (by simp) hd

example : ∃ m, 18000 - 1 ≤ m ∧ m ≤ 120 * 18000 ∧
    let b := 2048 * Nat.clog 2 m
    ∃ φ : CNF ((Fin m × Fin b) ⊕ (Fin m × Fin b)), ¬ φ.Satisfiable := by
  obtain ⟨m, h1, h2, φ, hunsat, -, -, -⟩ :=
    exists_liftedTseitin_boundedCoeff_spDepth_lb 18000 le_rfl
  exact ⟨m, h1, h2, φ, hunsat⟩

end CslibFrontierTests.Logics.Propositional.StabbingPlanes.LowerBounds
