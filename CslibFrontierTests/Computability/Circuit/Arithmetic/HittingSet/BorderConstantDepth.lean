/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.BorderConstantDepth
import Mathlib.Tactic.Ring

/-!
# Tests for `HittingSet.BorderConstantDepth`

Concrete witnesses exercising border root extraction (`SPFormula.exists_approximates_of_root`),
border Nisan–Wigderson hybrid reduction (`exists_border_root_formula_of_generator_vanishing`), and
instantiations of the unconditional `2 ^ (n ^ ε)` border constant-depth PIT theorems over `ℚ`.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Arithmetic.HittingSet.BorderConstantDepth

open Cslib.Circuits Cslib.Circuits.Arithmetic Filter Finset MvPolynomial
open scoped LaurentSeries

private theorem approximates_pert_diff :
    let H_P : MvPolynomial (Fin 2) ℚ := X 1 - X 0
    let H_F : SPFormula ℚ⸨X⸩ 2 :=
      SPFormula.add
        ![HahnSeries.single (-1 : ℤ) (1 : ℚ), -HahnSeries.single (-1 : ℤ) (1 : ℚ), 1, -1,
          HahnSeries.single (1 : ℤ) (1 : ℚ)]
        ![.input 0, .input 0, .input 1, .input 0, .input 0]
    Approximates H_F.polynomial H_P := by
  intro H_P H_F
  have hpoly : H_F.polynomial =
      map HahnSeries.C H_P + C (HahnSeries.single (1 : ℤ) (1 : ℚ)) * X 0 := by
    simp only [H_F, H_P, SPFormula.polynomial_add, Fin.sum_univ_five, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, SPFormula.polynomial_input, map_sub, map_X, map_neg,
      map_one]
    ring
  rw [hpoly]
  intro m i hi
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_map, coeff_C_mul, coeff_X,
    HahnSeries.coeff_add, HahnSeries.C_apply, HahnSeries.coeff_single]
  have hne : i ≠ 1 := by omega
  split_ifs <;> simp only [mul_one, mul_zero, HahnSeries.coeff_single, HahnSeries.coeff_zero, hne,
    ↓reduceIte, add_zero]

/-- Concrete witness with cancelling `X⁻¹` poles and an `O(X)` error term exercising
`SPFormula.exists_approximates_of_root`. -/
theorem border_root_witness :
    ∃ G_F : SPFormula ℚ⸨X⸩ 1,
      Approximates G_F.polynomial (X 0 : MvPolynomial (Fin 1) ℚ) ∧
      G_F.productDepth ≤ 1 ∧
      G_F.nodeCount ≤ SPFormula.rootCost 6 1 := by
  let H_P : MvPolynomial (Fin 2) ℚ := X 1 - X 0
  let H_F : SPFormula ℚ⸨X⸩ 2 :=
    SPFormula.add
      ![HahnSeries.single (-1 : ℤ) (1 : ℚ), -HahnSeries.single (-1 : ℤ) (1 : ℚ), 1, -1,
        HahnSeries.single (1 : ℤ) (1 : ℚ)]
      ![.input 0, .input 0, .input 1, .input 0, .input 0]
  have hHP : H_P ≠ 0 := by
    intro h
    have h1 := congrArg (eval ![0, 1]) h
    simp [H_P] at h1
  have hroot : aeval (Fin.lastCases (X 0) X : Fin 2 → MvPolynomial (Fin 1) ℚ) H_P = 0 := by
    simp only [H_P, map_sub, aeval_X]
    rw [show (1 : Fin 2) = Fin.last 1 from rfl, show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl,
      Fin.lastCases_last, Fin.lastCases_castSucc, sub_self]
  have hΔ : H_F.productDepth ≤ 0 := by
    simp [H_F, SPFormula.productDepth_add, Fin.forall_fin_succ]
  have hnode : H_F.nodeCount = 6 := by
    simp [H_F, Formula.nodeCount_gate, Fin.sum_univ_five]
  have hdeg : (X 0 : MvPolynomial (Fin 1) ℚ).totalDegree = 1 := totalDegree_X 0
  obtain ⟨G_F, hGapprox, hGΔ, hGnode⟩ :=
    SPFormula.exists_approximates_of_root hΔ approximates_pert_diff hHP hroot
  exact ⟨G_F, hGapprox, hGΔ, by rwa [hnode, hdeg] at hGnode⟩

/-- Concrete witness exercising `exists_border_root_formula_of_generator_vanishing` on a degree-1
multilinear polynomial `f = X 0` and vanishing difference `P = X 1 - X 0`. -/
theorem border_hybrid_vanishing_witness :
    ∃ (H_F : SPFormula ℚ⸨X⸩ 2) (H_P : MvPolynomial (Fin 2) ℚ),
      H_F.productDepth ≤ 1 ∧
      Approximates H_F.polynomial H_P ∧
      H_P ≠ 0 ∧
      aeval (Fin.lastCases (X 0 : MvPolynomial (Fin 1) ℚ) X) H_P = 0 := by
  let f : MvPolynomial (Fin 1) ℚ := X 0
  let S : Fin 2 → (Fin 1 ↪ Fin 1) := fun _ => Function.Embedding.refl (Fin 1)
  let H_P : MvPolynomial (Fin 2) ℚ := X 1 - X 0
  let H_F : SPFormula ℚ⸨X⸩ 2 :=
    SPFormula.add
      ![HahnSeries.single (-1 : ℤ) (1 : ℚ), -HahnSeries.single (-1 : ℤ) (1 : ℚ), 1, -1,
        HahnSeries.single (1 : ℤ) (1 : ℚ)]
      ![.input 0, .input 0, .input 1, .input 0, .input 0]
  have hmul : ∀ i : Fin 1, f.degreeOf i ≤ 1 := fun i => by
    fin_cases i; simp [f]
  have hS : ∀ i j : Fin 2, i ≠ j →
      #(Finset.univ.map (S i) ∩ Finset.univ.map (S j)) ≤ 1 := fun _ _ _ => by
    simp [S]
  have hΔ : H_F.productDepth ≤ 0 := by
    simp [H_F, SPFormula.productDepth_add, Fin.forall_fin_succ]
  have hHP : H_P ≠ 0 := by
    intro h
    have h1 := congrArg (eval ![0, 1]) h
    simp [H_P] at h1
  have hvan : aeval (nwGenerator f S) H_P = 0 := by
    simp [H_P, f, S, nwGenerator]
  obtain ⟨H_F', H_P', hΔ', -, happrox', hne', hroot'⟩ :=
    exists_border_root_formula_of_generator_vanishing hmul hS hΔ approximates_pert_diff hHP hvan
  exact ⟨H_F', H_P', hΔ', happrox', hne', hroot'⟩

/-- Instantiations of the unconditional `2 ^ (n ^ ε)` border constant-depth PIT theorems over `ℚ`
for formulas, simple circuits, and unrestricted multigraph circuits. -/
theorem pit_rpow_rat_witness (Δ c : ℕ) :
    ∀ᶠ n in atTop,
      (IsHittingSet (constantDepthHittingSet ℚ c ⌈(1 / 2 : ℝ)⁻¹⌉₊ n)
          {p | ∃ F : SPFormula ℚ⸨X⸩ n, Approximates F.polynomial p ∧
            F.productDepth ≤ Δ ∧ F.nodeCount ≤ n ^ c} ∧
        ((constantDepthHittingSet ℚ c ⌈(1 / 2 : ℝ)⁻¹⌉₊ n).card : ℝ) ≤
          2 ^ ((n : ℝ) ^ (1 / 2 : ℝ))) ∧
      (IsHittingSet (constantDepthHittingSet ℚ ((c + 2) * (2 * Δ + 1)) ⌈(1 / 2 : ℝ)⁻¹⌉₊ n)
          {p | ∃ C : SPCircuit ℚ⸨X⸩ n, C.IsSimple ∧ Approximates C.polynomial p ∧
            C.productDepth ≤ Δ ∧ C.size ≤ n ^ c} ∧
        ((constantDepthHittingSet ℚ ((c + 2) * (2 * Δ + 1)) ⌈(1 / 2 : ℝ)⁻¹⌉₊ n).card : ℝ) ≤
          2 ^ ((n : ℝ) ^ (1 / 2 : ℝ))) ∧
      (IsHittingSet (constantDepthHittingSet ℚ ((c + 2) * (2 * Δ + 1)) ⌈(1 / 2 : ℝ)⁻¹⌉₊ n)
          {p | ∃ C : SPCircuit ℚ⸨X⸩ n, Approximates C.polynomial p ∧
            C.productDepth ≤ Δ ∧ C.wireCount + C.size ≤ n ^ c} ∧
        ((constantDepthHittingSet ℚ ((c + 2) * (2 * Δ + 1)) ⌈(1 / 2 : ℝ)⁻¹⌉₊ n).card : ℝ) ≤
          2 ^ ((n : ℝ) ^ (1 / 2 : ℝ))) := by
  have hε : (0 : ℝ) < 1 / 2 := by norm_num
  filter_upwards [eventually_isHittingSet_constantDepthHittingSet_border_rpow ℚ Δ c hε,
    eventually_isHittingSet_constantDepthHittingSet_border_circuit_rpow ℚ Δ c hε,
    eventually_isHittingSet_constantDepthHittingSet_border_wireCount_rpow ℚ Δ c hε] with
      n h1 h2 h3
  exact ⟨h1, h2, h3⟩

end CslibFrontierTests.Computability.Circuit.Arithmetic.HittingSet.BorderConstantDepth
