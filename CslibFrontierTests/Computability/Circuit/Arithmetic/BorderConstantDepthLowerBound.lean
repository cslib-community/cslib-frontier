/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Arithmetic.BorderConstantDepthLowerBound
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic

/-!
# Tests for `BorderConstantDepthLowerBound`

Concrete witnesses and field-uniform instantiations exercising `Approximates.smProj`,
`rank_relMatrix_le_of_approximates`, `relRank_le_of_approximates`,
`SPFormula.exists_approximates_of_isProjection`, the characteristic-2 `d = 0` non-vacuity witness,
and field-uniform border lower bounds over `ZMod 2`, `ZMod 3`, and `ℚ`.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Arithmetic.BorderConstantDepthLowerBound

open Cslib.Circuits.Arithmetic MvPolynomial
open scoped LaurentSeries

private theorem approximates_pert (P : MvPolynomial (Fin 2) ℚ) :
    Approximates (map HahnSeries.C P + C (HahnSeries.single (1 : ℤ) (1 : ℚ)) * X 0) P := by
  intro m i hi
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_map, coeff_C_mul, coeff_X,
    HahnSeries.coeff_add, HahnSeries.C_apply, HahnSeries.coeff_single]
  have hne : i ≠ 1 := by omega
  split_ifs <;> simp only [mul_one, mul_zero, HahnSeries.coeff_single, HahnSeries.coeff_zero, hne,
    ↓reduceIte, add_zero]

/-- Concrete Laurent-series perturbation witness exercising `Approximates.smProj`,
`rank_relMatrix_le_of_approximates`, and `relRank_le_of_approximates`. -/
theorem smProj_and_relRank_pert_witness :
    let P : MvPolynomial (Fin 2) ℚ := X 0 * X 1
    let Q := map HahnSeries.C P + C (HahnSeries.single (1 : ℤ) (1 : ℚ)) * X 0
    Approximates (smProj id Finset.univ Q) (smProj id Finset.univ P) ∧
      (relMatrix id {0} {1} P).rank ≤ (relMatrix id {0} {1} Q).rank ∧
      relRank id {0} {1} P ≤ relRank id {0} {1} Q :=
  let P : MvPolynomial (Fin 2) ℚ := X 0 * X 1
  have hQ := approximates_pert P
  ⟨hQ.smProj id Finset.univ, rank_relMatrix_le_of_approximates id {0} {1} hQ,
    relRank_le_of_approximates id {0} {1} hQ⟩

/-- Border projection pullback on a concrete `d = 0` identity-matrix truncation over `ZMod 2`, and
characteristic-2 non-vacuity of the sharp `√d` border formula lower bounds. -/
theorem border_sqrt_zmod2_witness :
    (2 : ℝ) ^ ((2 : ℝ) * (√(0 : ℝ) / 24 - 1 / 2)) ≤ (immFormula (ZMod 2)⸨X⸩ 4 0).nodeCount ∧
      (2 : ℝ) ^ ((2 : ℝ) * (√(0 : ℝ) / 24 - 1 / 2)) ≤
        SPFormula.smCost 0 * (immFormula (ZMod 2)⸨X⸩ 4 0).nodeCount ∧
      ∃ G : SPFormula (ZMod 2)⸨X⸩ (0 * (4 * 4)),
        Approximates (rename (immVarEquiv 4 0) G.polynomial) (imm (ZMod 2) 4 0) ∧
        G.nodeCount ≤ (immFormula (ZMod 2)⸨X⸩ 4 0).nodeCount ∧
        G.productDepth ≤ (immFormula (ZMod 2)⸨X⸩ 4 0).productDepth := by
  have hsm := isSetMultilinear_immFormula (K := (ZMod 2)⸨X⸩) 4 (d := 0)
  have hdep := productDepth_immFormula_le (K := (ZMod 2)⸨X⸩) 4 (d := 0)
  have happrox : Approximates (rename (immVarEquiv 4 0) (immFormula (ZMod 2)⸨X⸩ 4 0).polynomial)
      (imm (ZMod 2) 4 0) := by
    rw [rename_polynomial_immFormula]
    have h1 : imm (ZMod 2)⸨X⸩ 4 0 = map HahnSeries.C (imm (ZMod 2) 4 0) := by simp [imm]
    exact h1 ▸ approximates_map_C (imm (ZMod 2) 4 0)
  refine ⟨?_, ?_, SPFormula.exists_approximates_of_isProjection (immVarEquiv 4 0) (immVarEquiv 4 0)
    happrox (isProjection_imm_of_le le_rfl)⟩
  · simpa only [Nat.cast_ofNat, Nat.cast_zero] using
      hsm.two_rpow_sqrt_le_nodeCount_of_approximates_imm (immVarEquiv 4 0) (k := 2) (by simp)
        (by norm_num) (hdep.trans (by omega)) happrox
  · simpa only [Nat.cast_ofNat, Nat.cast_zero] using
      SPFormula.two_rpow_sqrt_le_of_approximates_imm (immVarEquiv 4 0) (k := 2) (by simp)
        (by norm_num) hdep happrox

/-- Simultaneous field-uniform growing-depth border lower bounds for `detFamily` over `ZMod 2`,
`ZMod 3`, and `ℚ`. -/
theorem detFamily_growing_depth_border_all_chars (c : ℕ) : ∃ m₀ : ℕ, ∀ {m : ℕ}, m₀ ≤ m →
    (∀ C : SPCircuit (ZMod 2)⸨X⸩ ((detFamily (ZMod 2)).vars m),
      C.productDepth ≤ growingDepth m → Approximates C.polynomial ((detFamily (ZMod 2)).poly m) →
      m ^ c < C.wireCount + C.size) ∧
    (∀ C : SPCircuit (ZMod 3)⸨X⸩ ((detFamily (ZMod 3)).vars m),
      C.productDepth ≤ growingDepth m → Approximates C.polynomial ((detFamily (ZMod 3)).poly m) →
      m ^ c < C.wireCount + C.size) ∧
    (∀ C : SPCircuit ℚ⸨X⸩ ((detFamily ℚ).vars m),
      C.productDepth ≤ growingDepth m → Approximates C.polynomial ((detFamily ℚ).poly m) →
      m ^ c < C.wireCount + C.size) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨m₀, hm₀⟩ :=
    SPCircuit.exists_forall_pow_lt_wireCount_of_approximates_detFamily_growing_depth.{0} c
  exact ⟨m₀, fun hm => ⟨hm₀ (ZMod 2) hm, hm₀ (ZMod 3) hm, hm₀ ℚ hm⟩⟩

/-- Simultaneous field-uniform constant-depth border lower bounds for `permFamily` over `ZMod 2`
and `ℚ`. -/
theorem permFamily_const_depth_border_all_chars (Δ c : ℕ) : ∃ m₀ : ℕ, ∀ {m : ℕ}, m₀ ≤ m →
    (∀ C : SPCircuit (ZMod 2)⸨X⸩ ((permFamily (ZMod 2)).vars m),
      C.productDepth ≤ Δ → Approximates C.polynomial ((permFamily (ZMod 2)).poly m) →
      m ^ c < C.wireCount + C.size) ∧
    (∀ C : SPCircuit ℚ⸨X⸩ ((permFamily ℚ).vars m),
      C.productDepth ≤ Δ → Approximates C.polynomial ((permFamily ℚ).poly m) →
      m ^ c < C.wireCount + C.size) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨m₀, hm₀⟩ := SPCircuit.exists_forall_pow_lt_wireCount_of_approximates_permFamily.{0} Δ c
  exact ⟨m₀, fun hm => ⟨hm₀ (ZMod 2) hm, hm₀ ℚ hm⟩⟩

end CslibFrontierTests.Computability.Circuit.Arithmetic.BorderConstantDepthLowerBound
