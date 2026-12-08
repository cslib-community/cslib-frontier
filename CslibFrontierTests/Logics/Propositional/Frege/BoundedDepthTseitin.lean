/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.Frege.BoundedDepthTseitin

/-!
# Tests for Bounded-Depth `Frege` Lower Bounds and Separations on Grid Tseitin `3-CNF`/`4-CNF`

Ordinary-`import` client checks covering:
* Concrete defining-equation, degree, odd-charge, unsatisfiability, polynomial clause-count
  (`CNF.length_tseitinFormula_le`), and constant clause-width checks (`≤ 4` for the planar `3 × 3`
  2D grid and `≤ 3` for the degree-3 vertex-split 2-layer `3 × 3` grid);
* Direct instantiation of `DMFrege` and canonical Hilbert `Frege` stretched-exponential lower
  bounds, polynomial ordinary `Frege` upper bounds, and both `3-CNF`/`4-CNF` `AC⁰-Frege <_{exp}
  Frege` separations.
-/

open Finset Cslib.Logic.PL Cslib.Logic.PL.Tseitin Cslib.Logic.PL.Frege

/-- Concrete `3 × 3` (`n = 1`) 2D grid defining equation, degree, charge, width-`≤ 4`, polynomial
clause-count bound via `CNF.length_tseitinFormula_le`, and unsatisfiability checks. -/
example :
    gridTseitinCNF 1 = CNF.tseitinFormula (gridEnds 3) (gridCharge 1) ∧
    (∀ n, (gridTseitinCNF n).length ≤ 16 * (2 * n + 1) ^ 2) ∧
    (gridTseitinCNF 1).length ≤ 144 ∧
    (∀ v : GridVertex 3, (Cslib.Multigraph.incidence (gridEnds 3) v).card ≤ 4) ∧
    Cslib.parityOn Finset.univ (gridCharge 1) = true ∧
    ¬ (gridTseitinCNF 1).Satisfiable ∧
    (∀ c ∈ gridTseitinCNF 1, c.length ≤ 4) := by
  have hlen : ∀ n, (gridTseitinCNF n).length ≤ 16 * (2 * n + 1) ^ 2 := fun n => by
    have h := CNF.length_tseitinFormula_le (χ := gridCharge n)
      (card_incidence_gridEnds_le (2 * n + 1))
    have hcard : Fintype.card (GridVertex (2 * n + 1)) * 2 ^ 4 = 16 * (2 * n + 1) ^ 2 := by
      simp only [GridVertex, Fintype.card_prod, Fintype.card_fin, sq]
      change (2 * n + 1) * (2 * n + 1) * 16 = 16 * ((2 * n + 1) * (2 * n + 1))
      ac_rfl
    exact h.trans_eq hcard
  exact ⟨rfl, hlen, hlen 1, card_incidence_gridEnds_le 3, parityOn_gridCharge 1,
    not_satisfiable_gridTseitinCNF 1, fun _ hc => width_le_four_gridTseitinCNF hc⟩

/-- Concrete degree-3 vertex-split 2-layer `3 × 3` (`n = 1`) grid defining equation, degree,
charge, `3-CNF` width-`≤ 3`, polynomial clause-count bound via `CNF.length_tseitinFormula_le`, and
unsatisfiability checks. -/
example :
    grid3TseitinCNF 1 = CNF.tseitinFormula (grid3Ends 3) (grid3Charge 1) ∧
    (∀ n, (grid3TseitinCNF n).length ≤ 16 * (2 * n + 1) ^ 2) ∧
    (grid3TseitinCNF 1).length ≤ 144 ∧
    (∀ v : Grid3Vertex 3, (Cslib.Multigraph.incidence (grid3Ends 3) v).card ≤ 3) ∧
    Cslib.parityOn Finset.univ (grid3Charge 1) = true ∧
    ¬ (grid3TseitinCNF 1).Satisfiable ∧
    (∀ c ∈ grid3TseitinCNF 1, c.length ≤ 3) := by
  have hlen : ∀ n, (grid3TseitinCNF n).length ≤ 16 * (2 * n + 1) ^ 2 := fun n => by
    have h := CNF.length_tseitinFormula_le (χ := grid3Charge n)
      (card_incidence_grid3Ends_le (2 * n + 1))
    have hcard : Fintype.card (Grid3Vertex (2 * n + 1)) * 2 ^ 3 = 16 * (2 * n + 1) ^ 2 := by
      simp only [Grid3Vertex, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, sq]
      change (2 * n + 1) * ((2 * n + 1) * 2) * 8 = (2 * 8) * ((2 * n + 1) * (2 * n + 1))
      ac_rfl
    exact h.trans_eq hcard
  exact ⟨rfl, hlen, hlen 1, card_incidence_grid3Ends_le 3, parityOn_grid3Charge 1,
    not_satisfiable_grid3TseitinCNF 1, fun _ hc => width_le_three_grid3TseitinCNF hc⟩

/-- Concrete depth-stability check for `altDepth_subst_le` on a depth-`≤ 1` clause substitution. -/
example :
    Formula.altDepth
      (Proposition.subst
        (fun b : Bool =>
          Clause.toFormula (if b then [(0, true), (1, true)] else [(2, true)]))
        (.imp (.atom true) (.atom false))) ≤
      Formula.altDepth (.imp (.atom true) (.atom false) : Formula Bool) + 1 :=
  altDepth_subst_le _ (fun _ => Formula.altDepth_toFormula_clause_le _) _

/-- Direct instantiation of the `DMFrege` stretched-exponential lower bounds and Hilbert `Frege`
exponential separations on `3-CNF` and `4-CNF` Tseitin families. -/
example :
    (∀ d, ∃ n₀, ∀ n ≥ n₀, ∀ L : List (PHP.DMFormula (Grid3Edge (2 * n + 1))),
      PHP.DMFrege.IsProof ((grid3TseitinCNF n).map PHP.DMFormula.ofClause) L →
      .or [] ∈ L → (∀ f ∈ L, f.depth ≤ d) →
      2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ (d + 2) : ℝ))) / 512) ≤ PHP.DMFrege.proofSize L) ∧
    (∀ d, ¬ ∃ f : ℕ → ℕ, Cslib.PolynomiallyBounded f ∧ ∀ n s,
      (∃ L, IsProof ((gridTseitinCNF n).map Clause.toFormula) L ∧ ⊥ ∈ L ∧ proofSize L ≤ s) →
      ∃ L', IsProof ((gridTseitinCNF n).map Clause.toFormula) L' ∧ ⊥ ∈ L' ∧
        (∀ φ ∈ L', Formula.altDepth φ ≤ d) ∧ proofSize L' ≤ f s) ∧
    (∀ d, ¬ ∃ f : ℕ → ℕ, Cslib.PolynomiallyBounded f ∧ ∀ n s,
      (∃ L, IsProof ((grid3TseitinCNF n).map Clause.toFormula) L ∧ ⊥ ∈ L ∧ proofSize L ≤ s) →
      ∃ L', IsProof ((grid3TseitinCNF n).map Clause.toFormula) L' ∧ ⊥ ∈ L' ∧
        (∀ φ ∈ L', Formula.altDepth φ ≤ d) ∧ proofSize L' ≤ f s) :=
  ⟨two_pow_le_proofSize_of_grid3Tseitin_dmFrege_refutation,
    not_exists_polynomiallyBounded_bdFrege_simulates_gridTseitin,
    not_exists_polynomiallyBounded_bdFrege_simulates_grid3Tseitin⟩
