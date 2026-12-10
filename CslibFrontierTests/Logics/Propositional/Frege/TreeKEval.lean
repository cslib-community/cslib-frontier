/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.Frege.TreeKEval

/-!
# Client tests for `Frege/TreeKEval.lean`

Exercises the quantitative depth-`1`, linear-line (`L.length ≤ 4 * ls.length`) Resolution-to-
`PHP.DMFrege` simulation (`Cslib.Logic.PL.CNF.IsProof.dmFrege`) and the depth-preserving,
quadratic-size Hilbert `Frege`-to-`PHP.DMFrege` simulations
(`Cslib.Logic.PL.Frege.IsProof.toDMFrege` and `Cslib.Logic.PL.Frege.IsProof.toDMFrege_of_cnf`)
from a strict `module` client.
-/

namespace CslibFrontierTests.Logics.Propositional.Frege.TreeKEval

open Cslib.Logic.PL

/-- Checked two-premise resolvent witness for `CNF.IsProof.dmFrege`: the 3-line Resolution
refutation of `[[(0, true)], [(0, false)]]` translates into a depth-`1` `PHP.DMFrege` proof of
length at most `4 * 3 = 12` preserving all three translated lines (including `.or []`). -/
example :
    let φ : CNF (Fin 1) := [[(0, true)], [(0, false)]]
    let ls : List (Clause (Fin 1)) := [[], [(0, false)], [(0, true)]]
    ∃ L, PHP.DMFrege.IsProof (φ.map PHP.DMFormula.ofClause) L ∧
      (∀ c ∈ ls, PHP.DMFormula.ofClause c ∈ L) ∧
      PHP.DMFormula.or [] ∈ L ∧
      (∀ f ∈ L, f.depth ≤ 1) ∧ L.length ≤ 12 := by
  let φ : CNF (Fin 1) := [[(0, true)], [(0, false)]]
  have hres : φ.IsProof [[], [(0, false)], [(0, true)]] := by
    have h1 : φ.IsProof [[(0, true)]] := CNF.IsProof.nil.mem List.mem_cons_self
    have h2 : φ.IsProof [[(0, false)], [(0, true)]] :=
      h1.mem (List.mem_cons_of_mem _ List.mem_cons_self)
    simpa [Clause.resolvent] using h2.resolvent 0
      (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
      List.mem_cons_self List.mem_cons_self
  obtain ⟨L, hL, hmem, hdep, hlen⟩ := hres.dmFrege
  exact ⟨L, hL, hmem, hmem [] List.mem_cons_self, hdep, by simpa using hlen⟩

/-- Checked witness for `Frege.IsProof.toDMFrege` and `Frege.IsProof.toDMFrege_of_cnf`: a 5-line
alternation-depth-`≤ 1` Hilbert `Frege` refutation of `[[(0, true), (0, true)], [(0, false)]]`
(using a duplicate-literal clause to exercise `Clause.toFormula` deduplication vs `ofClause`, plus
`IsAxiom.dne` and two `mp` steps) translates into a depth-`≤ 2` `PHP.DMFrege` refutation with
explicit quadratic size bounds. -/
example :
    let Γ : CNF (Fin 1) := [[(0, true), (0, true)], [(0, false)]]
    let c₁ : Frege.Formula (Fin 1) := Clause.toFormula [(0, true), (0, true)]
    let c₂ : Frege.Formula (Fin 1) := Clause.toFormula [(0, false)]
    let ax : Frege.Formula (Fin 1) :=
      .imp (Proposition.neg (Proposition.neg (.atom 0))) (.atom 0)
    let L : List (Frege.Formula (Fin 1)) := [⊥, c₂, .atom 0, ax, c₁]
    (∃ L₁, PHP.DMFrege.IsProof
      ((Γ.map Clause.toFormula).map fun γ => .or [Frege.Formula.toDM γ]) L₁ ∧
      (∀ φ ∈ L, .or [Frege.Formula.toDM φ] ∈ L₁) ∧
      (∀ f ∈ L₁, f.depth ≤ 2) ∧ PHP.DMFrege.proofSize L₁ ≤ 8192 * (Frege.proofSize L) ^ 2) ∧
    (∃ L₂, PHP.DMFrege.IsProof (Γ.map PHP.DMFormula.ofClause) L₂ ∧
      PHP.DMFormula.or [] ∈ L₂ ∧
      (∀ f ∈ L₂, f.depth ≤ 2) ∧
      PHP.DMFrege.proofSize L₂ ≤ 65536 * 3 * (Frege.proofSize L) ^ 2) := by
  let Γ : CNF (Fin 1) := [[(0, true), (0, true)], [(0, false)]]
  let c₁ : Frege.Formula (Fin 1) := Clause.toFormula [(0, true), (0, true)]
  let c₂ : Frege.Formula (Fin 1) := Clause.toFormula [(0, false)]
  let ax : Frege.Formula (Fin 1) :=
    .imp (Proposition.neg (Proposition.neg (.atom 0))) (.atom 0)
  have hc₁_eq : c₁ = Proposition.neg (Proposition.neg (.atom 0)) := rfl
  have hc₂_eq : c₂ = .imp (.atom 0) ⊥ := rfl
  have h1 : Frege.IsProof (Γ.map Clause.toFormula) [c₁] :=
    Frege.IsProof.nil.hyp List.mem_cons_self
  have h2 : Frege.IsProof (Γ.map Clause.toFormula) [ax, c₁] :=
    h1.ax (Frege.IsAxiom.dne (.atom 0))
  have h3 : Frege.IsProof (Γ.map Clause.toFormula) [.atom 0, ax, c₁] :=
    h2.mp (hc₁_eq ▸ List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
  have h4 : Frege.IsProof (Γ.map Clause.toFormula) [c₂, .atom 0, ax, c₁] :=
    h3.hyp (List.mem_cons_of_mem _ List.mem_cons_self)
  have h5 : Frege.IsProof (Γ.map Clause.toFormula) [⊥, c₂, .atom 0, ax, c₁] :=
    h4.mp (List.mem_cons_of_mem _ List.mem_cons_self) (hc₂_eq ▸ List.mem_cons_self)
  have hdep : ∀ φ ∈ [⊥, c₂, .atom 0, ax, c₁], Frege.Formula.altDepth φ ≤ 1 := by
    intro φ hφ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl | rfl | rfl
    · simp [Frege.Formula.altDepth]
    · exact Frege.Formula.altDepth_toFormula_clause_le _
    · simp [Frege.Formula.altDepth]
    · have hax : Frege.Formula.toDM ax = .or [.lit 0 false, .lit 0 true] := by
        simp [ax, Frege.Formula.toDM, PHP.DMFormula.mkImp, PHP.DMFormula.mkOr,
          PHP.DMFormula.flattenOr, PHP.DMFormula.disjuncts]
      rw [Frege.Formula.altDepth, hax]
      refine PHP.DMFormula.depth_or_le fun g hg => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> simp
    · exact Frege.Formula.altDepth_toFormula_clause_le _
  have hw : ∀ c ∈ Γ, c.length ≤ 2 := by
    intro c hc
    simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> decide
  exact ⟨h5.toDMFrege hdep, h5.toDMFrege_of_cnf List.mem_cons_self hdep hw⟩

end CslibFrontierTests.Logics.Propositional.Frege.TreeKEval
