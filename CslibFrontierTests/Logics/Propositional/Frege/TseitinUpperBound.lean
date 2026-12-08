/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (client and boundary tests for Frege Tseitin upper bound)

import CslibFrontier.Logics.Propositional.Frege.TseitinUpperBound
import Mathlib.Tactic.FinCases

/-!
# Client and boundary tests for polynomial-size Frege Tseitin refutations

Exercises all three headline theorems of
`CslibFrontier.Logics.Propositional.Frege.TseitinUpperBound` on concrete and boundary instances:

* Isolated odd-charged vertex (`|V| = 1`, `|E| = 0`, `k = 0`): boundary case with no edges.
* Multigraph with a self-loop and parallel edges (`|V| = 2`, `|E| = 3`, `k = 2`): boundary case
  verifying self-loop handling in `Multigraph.incidence`.
* Triangle `K₃` with odd charge (`|V| = 3`, `|E| = 3`, `k = 2`): both `Frege` and `EF` refutation
  bounds.
* Concrete `n = 4392000` instantiation of
  `CNF.exists_expander_tseitin_frege_poly_and_resolution_exp`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.FregeTseitinUpperBound

open Finset Cslib Cslib.Logic.PL Cslib.Logic.PL.Frege

/-- Boundary case: a single odd-charged vertex with zero edges (`k = 0`, `m = 0`). -/
theorem frege_tseitin_single_vertex :
    let ends : Fin 0 → Sym2 (Fin 1) := Fin.elim0
    let χ : Fin 1 → Bool := ![true]
    ∃ C : ℕ, ∃ L, Frege.IsProof ((CNF.tseitinFormula ends χ).map Clause.toFormula) L ∧
      (⊥ : Formula (Fin 0)) ∈ L ∧
      L.length ≤ C * 2 * 2 * 1 ∧
      Frege.proofSize L ≤ C * 2 * 2 * 1 := by
  intro ends χ
  have hdeg : ∀ v : Fin 1, #(Multigraph.incidence ends v) ≤ 0 := fun v => by
    fin_cases v
    decide
  have hχ : parityOn (univ : Finset (Fin 1)) χ = true := by decide
  obtain ⟨C, hC⟩ := Frege.exists_isProof_bot_tseitinFormula
  obtain ⟨L, hL, hbot, hlen, hsym⟩ := hC ends χ hdeg hχ
  simp only [Fintype.card_fin] at hlen hsym
  exact ⟨C, L, hL, hbot, hlen, hsym⟩

/-- Boundary case: 2-vertex multigraph with a self-loop `s(0, 0)` and two parallel edges `s(0, 1)`,
verifying that self-loops are excluded from `Multigraph.incidence`. -/
theorem frege_tseitin_loop_and_parallel :
    let ends : Fin 3 → Sym2 (Fin 2) := ![s(0, 0), s(0, 1), s(0, 1)]
    let χ : Fin 2 → Bool := ![true, false]
    ∃ C : ℕ, ∃ L, Frege.IsProof ((CNF.tseitinFormula ends χ).map Clause.toFormula) L ∧
      (⊥ : Formula (Fin 3)) ∈ L ∧
      L.length ≤ C * 3 * (2 ^ 2 * 3 + 1) * 4 ∧
      Frege.proofSize L ≤ C * 3 * (2 ^ 2 * 3 + 1) * 4 ^ 4 := by
  intro ends χ
  have hdeg : ∀ v : Fin 2, #(Multigraph.incidence ends v) ≤ 2 := fun v => by
    fin_cases v <;> decide
  have hχ : parityOn (univ : Finset (Fin 2)) χ = true := by decide
  obtain ⟨C, hC⟩ := Frege.exists_isProof_bot_tseitinFormula
  obtain ⟨L, hL, hbot, hlen, hsym⟩ := hC ends χ hdeg hχ
  simp only [Fintype.card_fin] at hlen hsym
  exact ⟨C, L, hL, hbot, hlen, hsym⟩

/-- Concrete triangle `K₃` odd-charge Tseitin `Frege` and `EF` refutations. -/
theorem frege_and_ef_tseitin_triangle :
    let ends : Fin 3 → Sym2 (Fin 3) := ![s(0, 1), s(1, 2), s(2, 0)]
    let χ : Fin 3 → Bool := ![true, false, false]
    (∃ C : ℕ, ∃ L, Frege.IsProof ((CNF.tseitinFormula ends χ).map Clause.toFormula) L ∧
      (⊥ : Formula (Fin 3)) ∈ L ∧
      L.length ≤ C * 4 * (2 ^ 2 * 3 + 1) * 4 ∧
      Frege.proofSize L ≤ C * 4 * (2 ^ 2 * 3 + 1) * 4 ^ 4) ∧
    (∃ C : ℕ, EF.RefutableInSize ((CNF.tseitinFormula ends χ).map Clause.toFormula)
      (C * 4 * (2 ^ 2 * 3 + 1) * 4 ^ 4)) := by
  intro ends χ
  have hdeg : ∀ v : Fin 3, #(Multigraph.incidence ends v) ≤ 2 := fun v => by
    fin_cases v <;> decide
  have hχ : parityOn (univ : Finset (Fin 3)) χ = true := by decide
  constructor
  · obtain ⟨C, hC⟩ := Frege.exists_isProof_bot_tseitinFormula
    obtain ⟨L, hL, hbot, hlen, hsym⟩ := hC ends χ hdeg hχ
    simp only [Fintype.card_fin] at hlen hsym
    exact ⟨C, L, hL, hbot, hlen, hsym⟩
  · obtain ⟨C, hC⟩ := EF.refutableInSize_tseitinFormula
    have h := hC ends χ hdeg hχ
    simp only [Fintype.card_fin] at h
    exact ⟨C, h⟩

/-- Concrete instantiation of the expander `Frege`/`EF` vs. `Resolution` separation at
`n = 4392000`. -/
theorem expander_separation_at_threshold :
    ∃ C_line C_sym : ℕ, ∃ m ≤ 120 * 4392000, ∃ φ : CNF (Fin m),
      ¬ φ.Satisfiable ∧
      (∃ L, Frege.IsProof (φ.map Clause.toFormula) L ∧ (⊥ : Formula (Fin m)) ∈ L ∧
        L.length ≤ C_line * 4392000 ^ 2 ∧ Frege.proofSize L ≤ C_sym * 4392000 ^ 5) ∧
      EF.RefutableInSize (φ.map Clause.toFormula) (C_sym * 4392000 ^ 5) ∧
      (∀ s, φ.RefutableInSize s → Real.exp ((4392000 : ℝ) / (960 * 36000 ^ 2)) ≤ s) := by
  obtain ⟨C_line, C_sym, hsep⟩ := CNF.exists_expander_tseitin_frege_poly_and_resolution_exp
  obtain ⟨m, hm, φ, _, _, hunsat, hF, hEF, hRes⟩ := hsep 4392000 le_rfl
  exact ⟨C_line, C_sym, m, hm, φ, hunsat, hF, hEF, hRes⟩

end CslibFrontierTests.FregeTseitinUpperBound
