/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger, Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger, Aviv Bar Natan
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Arithmetic.DepthFive.Schedule
public import CslibFrontier.Computability.Circuit.Arithmetic.DepthThree.NewtonHomogenize
public import CslibFrontier.Computability.Circuit.Arithmetic.DepthThreeFiniteField
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic

/-!
# Tests for Depth-3 Finite-Field Circuits, Newton Homogenization, and Depth-5 Balanced Schedule
-/

public section

namespace CslibFrontierTests.DepthThreeFiniteField

open Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

/-! ### Concrete `DepthThreeCircuit` and `SPCircuit` evaluations over `ZMod 2` -/

/-- A single depth-3 product term `(x₀ + x₁) * (x₀ + 1)` over `ZMod 2`. -/
@[expose] def sampleTerm : DepthThreeTerm (ZMod 2) (Fin 2) where
  fanIn := 2
  term := ⟨![![1, 1], ![1, 0]], ![0, 1]⟩

/-- A single-term depth-3 circuit computing `(x₀ + x₁) * (x₀ + 1)` over `ZMod 2`. -/
@[expose] def sampleCircuit : DepthThreeCircuit (ZMod 2) (Fin 2) where
  terms := [sampleTerm]

/-- Boundary check: empty depth-3 circuit has zero top fan-in and zero total size. -/
@[expose] def emptyCircuit : DepthThreeCircuit (ZMod 2) (Fin 2) where
  terms := []

example : emptyCircuit.topFanIn = 0 := rfl
example : emptyCircuit.totalSize = 0 := rfl
example : sampleCircuit.topFanIn = 1 := rfl
example : sampleCircuit.totalSize = 3 := rfl
example : sampleCircuit.topFanIn ≤ sampleCircuit.totalSize := sampleCircuit.topFanIn_le_totalSize

theorem eval_sampleCircuit (x : Fin 2 → ZMod 2) :
    eval x sampleCircuit.polynomial = (x 0 + x 1) * (x 0 + 1) := by
  simp [sampleCircuit, DepthThreeCircuit.polynomial, sampleTerm, DepthThreeTerm.polynomial,
    Cslib.Circuits.DepthThree.Term.polynomial, Fin.prod_univ_two, Fin.sum_univ_two]

example : eval ![0, 0] sampleCircuit.polynomial = 0 := by rw [eval_sampleCircuit]; decide
example : eval ![0, 1] sampleCircuit.polynomial = 1 := by rw [eval_sampleCircuit]; decide
example : eval ![1, 0] sampleCircuit.polynomial = 0 := by rw [eval_sampleCircuit]; decide

/-- Concrete `SPFormula` computing `x₀ * x₁ + 1` over `ZMod 2`. -/
private noncomputable def sampleFormula : SPFormula (ZMod 2) 2 :=
  .add ![1, 1] ![.mul ![.input 0, .input 1], .const 1]

/-- Concrete `SPCircuit` of `productDepth ≤ 1` computing `x₀ * x₁ + 1` over `ZMod 2`. -/
noncomputable def sampleSP : SPCircuit (ZMod 2) 2 :=
  sampleFormula.toCircuit

theorem productDepth_sampleSP_le : sampleSP.productDepth ≤ 1 := by
  refine (SPCircuit.productDepth_toCircuit_le sampleFormula).trans_eq ?_
  simp [sampleFormula, Fin.univ_succ]

example : ∃ D : DepthThreeCircuit (ZMod 2) (Fin 2),
    D.topFanIn ≤ sampleSP.size + 1 ∧ D.polynomial = sampleSP.polynomial :=
  sampleSP.exists_depthThreeCircuit_of_productDepth_le_one productDepth_sampleSP_le

/-! ### Rank-splitting and projection pullback witnesses -/

example : ∃ (E : Finset (Fin 2 → ZMod 2)) (Q : MvPolynomial (Fin 2) (ZMod 2)),
    E.card * (Fintype.card (ZMod 2)) ^ 2 ≤
      sampleCircuit.topFanIn * (Fintype.card (ZMod 2) - 1) ^ 2 *
        (Fintype.card (ZMod 2)) ^ (Fintype.card (Fin 2)) ∧
    Q.totalDegree ≤ (2 - 1) * (Fintype.card (ZMod 2) - 1) ∧
    ∀ x, x ∉ E → eval x Q = eval x sampleCircuit.polynomial :=
  sampleCircuit.exists_lowDegree_approx 2

example (ρ : Fin 2 → Fin 1 ⊕ ZMod 2) :
    (sampleCircuit.compProjection ρ).topFanIn = 1 :=
  sampleCircuit.topFanIn_compProjection ρ

/-! ### Concrete `MOD_3` evaluation over `ZMod 2` -/

example : eval (![0, 0, 0] : Fin 3 → ZMod 2) (modThree (ZMod 2) 3) = 0 := by
  rw [eval_modThree_of_card_eq_two (ZMod.card 2) 3]
  decide

example : eval (![1, 0, 1] : Fin 3 → ZMod 2) (modThree (ZMod 2) 3) = 1 := by
  rw [eval_modThree_of_card_eq_two (ZMod.card 2) 3]
  decide

example : eval (![1, 1, 1] : Fin 3 → ZMod 2) (modThree (ZMod 2) 3) = 0 := by
  rw [eval_modThree_of_card_eq_two (ZMod.card 2) 3]
  decide

end CslibFrontierTests.DepthThreeFiniteField

namespace CslibFrontierTests.Computability.Circuit.Arithmetic.DepthThree.NewtonHomogenize

open Cslib.Circuits.Arithmetic Cslib.Circuits.DepthFive Cslib.Circuits.DepthThree MvPolynomial

/-- Affine depth-3 term `(x₀ + 1) * (x₁ + 1)` over `ℚ`. -/
@[expose] def affineTerm : DepthThreeTerm ℚ (Fin 2) where
  fanIn := 2
  term := ⟨![![1, 0], ![0, 1]], ![1, 1]⟩

/-- Zero-constant depth-3 term `x₀ * x₁` over `ℚ` (boundary case `d < |Z|`). -/
@[expose] def zeroConstTerm : DepthThreeTerm ℚ (Fin 2) where
  fanIn := 2
  term := ⟨![![1, 0], ![0, 1]], ![0, 0]⟩

/-- Concrete homogeneous `SPFormula` of `productDepth ≤ 1` computing `x₀ * x₁` over `ℚ`. -/
@[expose] def prodFormula : SPFormula ℚ 2 :=
  .mul ![.input 0, .input 1]

/-- Homogenizing `(x₀ + 1) * (x₁ + 1)` at degree `2` produces a homogeneous degree-2 polynomial. -/
theorem isHomogeneous_homogenize_affineTerm :
    (homogenizeDepthThreeTerm affineTerm 2).polynomial.IsHomogeneous 2 := by
  simpa using (homogenizeDepthThreeTerm affineTerm 2).isHomogeneous_polynomial

/-- Homogenizing `x₀ * x₁` at degree `1` (`d < |Z| = 2`) yields `0`. -/
theorem polynomial_homogenize_zeroConstTerm_deg1 :
    (homogenizeDepthThreeTerm zeroConstTerm 1).polynomial = 0 := by
  rw [polynomial_homogenizeDepthThreeTerm]
  have hpoly : zeroConstTerm.polynomial = (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) := by
    rw [DepthThreeTerm.polynomial, Cslib.Circuits.DepthThree.Term.polynomial]
    change ∏ i : Fin 2, _ = _
    simp [zeroConstTerm, Fin.prod_univ_two, Fin.sum_univ_two]
  rw [hpoly]
  have hhom : (X 0 * X 1 : MvPolynomial (Fin 2) ℚ).IsHomogeneous 2 :=
    (isHomogeneous_X ℚ (0 : Fin 2)).mul (isHomogeneous_X ℚ (1 : Fin 2))
  simp [homogeneousComponent_of_mem hhom]

/-- Empty depth-3 circuit boundary check: its degree-2 homogenization computes `0`. -/
theorem polynomial_homogenize_emptyCircuit :
    (homogenizeDepthThreeCircuit (⟨[]⟩ : DepthThreeCircuit ℚ (Fin 2)) 2).polynomial = 0 := by
  rw [polynomial_homogenizeDepthThreeCircuit]
  simp [DepthThreeCircuit.polynomial]

/-- Non-empty depth-3 circuit homogenization correctness and size bound. -/
theorem homogenize_sampleCircuit :
    let D : DepthThreeCircuit ℚ (Fin 2) := ⟨[affineTerm, zeroConstTerm]⟩
    (homogenizeDepthThreeCircuit D 2).polynomial = homogeneousComponent 2 D.polynomial ∧
      (homogenizeDepthThreeCircuit D 2).size ≤
        D.topFanIn * (2 + 2 + Fintype.card (Nat.Partition 2)) +
          (D.terms.map DepthThreeTerm.fanIn).sum * 2 :=
  ⟨polynomial_homogenizeDepthThreeCircuit _ 2, size_homogenizeDepthThreeCircuit_le _ 2⟩

theorem productDepth_prodFormula_le : prodFormula.productDepth ≤ 1 := by
  simp [prodFormula, Fin.univ_succ]

/-- Homogenizing `prodFormula` at degree `2` preserves `X 0 * X 1` and satisfies the linear
`nodeCount` size bound. -/
theorem homogenize_prodFormula :
    (homogenizeSPFormula id prodFormula productDepth_prodFormula_le 2).polynomial =
        X 0 * X 1 ∧
      (homogenizeSPFormula id prodFormula productDepth_prodFormula_le 2).size ≤
        (2 * 2 + 2 + Fintype.card (Nat.Partition 2)) * prodFormula.nodeCount := by
  have hpoly :
      MvPolynomial.rename id prodFormula.polynomial = (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) := by
    simp [prodFormula, SPFormula.polynomial_mul, Fin.prod_univ_two]
  have hhom : (MvPolynomial.rename id prodFormula.polynomial).IsHomogeneous 2 := by
    rw [hpoly]
    exact (isHomogeneous_X ℚ (0 : Fin 2)).mul (isHomogeneous_X ℚ (1 : Fin 2))
  refine ⟨?_, size_homogenizeSPFormula_le id prodFormula productDepth_prodFormula_le 2⟩
  rw [polynomial_homogenizeSPFormula, homogeneousComponent_eq_self hhom, hpoly]

end CslibFrontierTests.Computability.Circuit.Arithmetic.DepthThree.NewtonHomogenize

namespace CslibFrontierTests.DepthFive

open Cslib.Circuits.DepthFive

/-- Parameters with nine layers, three of them differentiated. -/
@[expose] def params₉ : Params := ⟨9, 3, 3, 6, 0, 0, rfl, rfl⟩

/-- The balanced schedule for nine layers is `VUUVUUVUU`. -/
theorem isV_params₉ : (List.finRange 9).map params₉.isV =
    [true, false, false, true, false, false, true, false, false] := by decide

end CslibFrontierTests.DepthFive
