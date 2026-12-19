/-
Copyright (c) 2026 Olivia Daniels, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.ResLogPigeonhole

/-!
# Tests: weak pigeonhole principle, sparsification, and `Res(log)` translation

Non-vacuity and sanity checks for the M5 formalization of TR26-316:

* `CNF.graphPigeonhole` is unsatisfiable on `K_{2, 1}` and satisfiable on a 2-matching.
* `IsSparseBoundaryExpander` holds on a concrete small bipartite graph with a nontrivial subset
  regime (`n = 4, Δ = 1`, checking singletons).
* `restrictSigmaPiSigmaPi` kills a degree-2 bottom monomial on a missing edge.
* A concrete 5-line syntactic `ResSIsProof` refutation of `CNF.pigeonhole 2 1` converts to a
  semantic `Res(log)` refutation and translates via Proposition 7.15 into a semantic `ΣΠΣΠ`-PC
  refutation satisfying the `3 S ^ 2` bound.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.ProofComplexity.WeakPigeonholeResLog

open Finset Module Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.PC Cslib.Logic.PL.SemanticPC

/-- `PHP(K_{2, 1})` is unsatisfiable. -/
example : ¬ (CNF.graphPigeonhole (fun (_ : Fin 2) (_ : Fin 1) => true)).Satisfiable :=
  CNF.not_satisfiable_graphPigeonhole _ (by omega)

/-- `PHP(I_2)` (a 2-matching between 2 pigeons and 2 holes) is satisfiable by the all-`true`
edge assignment. -/
example : (CNF.graphPigeonhole (fun (u v : Fin 2) => decide (u = v))).Satisfiable := by
  refine ⟨fun _ => true, (CNF.eval_graphPigeonhole_eq_true_iff _ _).2 ⟨?_, ?_⟩⟩
  · intro u
    exact ⟨u, by simp, rfl⟩
  · intro u u' v hu hu' _ _
    simp only [decide_eq_true_eq] at hu hu'
    exact hu.trans hu'.symm

/-- Non-vacuity of `IsSparseBoundaryExpander`: on `8` pigeons and `4` holes with `Δ = 1`,
assigning pigeon `u` exclusively to hole `u % 4` satisfies boundary expansion on all sets of size
at most `n / (4 Δ) = 1` as well as left degree `≤ 2` and right degree `≤ 4`. -/
example : IsSparseBoundaryExpander (n := 4) (fun u v => decide (u.val % 4 = v.val)) 1 := by
  refine ⟨fun J hJ => ?_, fun u => ?_, fun v => ?_⟩
  · have hJ1 : #J ≤ 1 := by
      have : (#J : ℝ) ≤ 1 := hJ.trans (by norm_num)
      exact_mod_cast this
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hJ1 with h0 | h1
    · simp [h0]
    · obtain ⟨u, rfl⟩ := Finset.card_eq_one.1 h1
      have hmem : (⟨u.val % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) ∈
          Cslib.Bipartite.uniqueNeighbors
            (fun (u : Fin 8) (v : Fin 4) => decide (u.val % 4 = v.val) = true) {u} := by
        simp [Cslib.Bipartite.mem_uniqueNeighbors, Finset.bipartiteBelow, Finset.filter_singleton]
      have hpos : 1 ≤ #(Cslib.Bipartite.uniqueNeighbors
          (fun (u : Fin 8) (v : Fin 4) => decide (u.val % 4 = v.val) = true) {u}) :=
        Finset.card_pos.2 ⟨_, hmem⟩
      have hpos' : (1 : ℝ) ≤ #(Cslib.Bipartite.uniqueNeighbors
          (fun (u : Fin 8) (v : Fin 4) => decide (u.val % 4 = v.val) = true) {u}) := by
        exact_mod_cast hpos
      simp only [card_singleton, Nat.cast_one, mul_one]
      linarith
  · fin_cases u <;> decide
  · fin_cases v <;> decide

/-- Restricting a degree-2 monomial along a graph that drops edge `(1, 0)` kills it into
`lowDegree (ZMod 2) _ 1`. -/
example :
    let G : Fin 2 → Fin 1 → Bool := fun u _ => decide (u = 0)
    let p : (Fin 2 × Fin 1 → Bool) → ZMod 2 :=
      monomial (ZMod 2) ({(0, 0), (1, 0)} : Finset (Fin 2 × Fin 1))
    p ∘ CNF.extendByFalse G ∈ lowDegree (ZMod 2) {e : Fin 2 × Fin 1 // G e.fst e.snd = true} 1 := by
  intro G p
  refine mem_lowDegree_restrict_of_forall_not_edges G fun S hrepr hcard => ?_
  have hS : S = {(0, 0), (1, 0)} := by
    by_contra hne
    apply hrepr
    dsimp only [p]
    rw [← monomialBasis_apply, Basis.repr_self, Finsupp.single_apply, ite_eq_right hne]
  subst hS
  exact ⟨(1, 0), by simp, by simp [G]⟩

/-- An explicit 5-line syntactic `Res(1)` refutation of `PHP^2_1` (`CNF.pigeonhole 2 1`). -/
private def php21Proof : List (DNF (Fin 2 × Fin 1)) :=
  [ [],
    [[((1, 0), false)]],
    [[((0, 0), false)], [((1, 0), false)]],
    [[((1, 0), true)]],
    [[((0, 0), true)]] ]

private theorem resSIsProof_php21 : ResSIsProof 1 (CNF.pigeonhole 2 1) php21Proof := by
  have hp0 : CNF.pigeonClause 1 (0 : Fin 2) ∈ CNF.pigeonhole 2 1 :=
    CNF.mem_pigeonhole.2 (.inl ⟨0, rfl⟩)
  have hp1 : CNF.pigeonClause 1 (1 : Fin 2) ∈ CNF.pigeonhole 2 1 :=
    CNF.mem_pigeonhole.2 (.inl ⟨1, rfl⟩)
  have hh01 : CNF.holeClause (0 : Fin 2) 1 0 ∈ CNF.pigeonhole 2 1 :=
    CNF.mem_pigeonhole.2 (.inr ⟨0, 1, 0, by decide, rfl⟩)
  have h1 : ResSIsProof 1 (CNF.pigeonhole 2 1) [[[((0, 0), true)]]] :=
    ResSIsProof.nil.mem hp0 le_rfl
  have h2 : ResSIsProof 1 (CNF.pigeonhole 2 1) [[[((1, 0), true)]], [[((0, 0), true)]]] :=
    h1.mem hp1 le_rfl
  have h3 : ResSIsProof 1 (CNF.pigeonhole 2 1)
      [[[((0, 0), false)], [((1, 0), false)]], [[((1, 0), true)]], [[((0, 0), true)]]] :=
    h2.mem hh01 le_rfl
  have h4 : ResSIsProof 1 (CNF.pigeonhole 2 1)
      [[[((1, 0), false)]], [[((0, 0), false)], [((1, 0), false)]],
        [[((1, 0), true)]], [[((0, 0), true)]]] :=
    h3.cut (J := [((0, 0), false)]) (D₁ := [[((1, 0), false)]]) (D₂ := [])
      (by simp) (by simp [Std.Sat.Literal.negate]) (by simp)
  exact h4.cut (J := [((1, 0), false)]) (D₁ := []) (D₂ := [])
    (by simp) (by simp [Std.Sat.Literal.negate]) (by simp)

/-- End-to-end non-vacuity check of syntactic `ResSIsProof` -> semantic `Res(log)` ->
Proposition 7.15 (`exists_sigmaPiSigmaPi_of_resLog`) on `PHP^2_1`. -/
example :
    ∃ π : Fin php21Proof.reverse.length → SigmaPiSigmaPi (Fin 2 × Fin 1),
      IsSemanticRefutation
        ((fun g => {x | g x = 0}) ''
          (evalCubeHom (Fin 2 × Fin 1) (ZMod 2) ''
            {p | p ∈ (CNF.pigeonhole 2 1).toBoolPolys (ZMod 2)}))
        (fun j => {x | (π j).eval x = 0}) ∧
      max (topProductTerms π).ncard (bottomMonomials π).ncard ≤
        3 * (php21Proof.map DNF.symbolSize).sum ^ 2 := by
  have hclog : 1 ≤ Nat.clog 2 (php21Proof.map DNF.symbolSize).sum := by decide
  have hproof : ResSIsProof (Nat.clog 2 (php21Proof.map DNF.symbolSize).sum)
      (CNF.pigeonhole 2 1) php21Proof := resSIsProof_php21.mono_s hclog
  obtain ⟨hsem, hsum⟩ := toSemanticResSRefutation_of_resSIsProof hproof (by simp [php21Proof])
  rw [← hsum] at hsem ⊢
  exact hsem.exists_sigmaPiSigmaPi_of_resLog

end CslibFrontierTests.ProofComplexity.WeakPigeonholeResLog
