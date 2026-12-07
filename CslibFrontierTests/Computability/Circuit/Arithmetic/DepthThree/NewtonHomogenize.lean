/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Arithmetic.DepthThree.NewtonHomogenize

/-!
# Tests for `CslibFrontier.Computability.Circuit.Arithmetic.DepthThree.NewtonHomogenize`

Concrete instances over `ℚ` exercising:

* `esymm_eq_sum_partition` and `multiset_esymm_eq_sum_partition`;
* `homogenizeDepthThreeTerm` on both an affine product `(x₀ + 1) * (x₁ + 1)` and the boundary case
  `d < |Z|` (`x₀ * x₁` at degree `1`);
* `homogenizeDepthThreeCircuit` (including the empty circuit boundary case);
* `homogenizeSPFormula`, `polynomial_homogenizeSPFormula`,
  `polynomial_homogenizeSPFormula_of_isHomogeneous`, and `size_homogenizeSPFormula_le`.
-/

public section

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

/-- Newton–Girard partition expansion instantiated over `ℚ` on two variables at degree `2`. -/
theorem esymm_fin2_rat :
    esymm (Fin 2) ℚ 2 =
      ∑ μ : Nat.Partition 2, C (newtonCoeff ℚ μ) * psumPart (Fin 2) ℚ μ :=
  esymm_eq_sum_partition (Fin 2) ℚ 2

/-- Multiset specialization of Newton–Girard over `ℚ`. -/
theorem multiset_esymm_fin2_rat (g : Fin 2 → MvPolynomial (Fin 2) ℚ) :
    (Finset.univ.val.map g).esymm 2 =
      ∑ μ : Nat.Partition 2,
        algebraMap ℚ (MvPolynomial (Fin 2) ℚ) (newtonCoeff ℚ μ) *
          (μ.parts.map (fun q => ∑ j : Fin 2, g j ^ q)).prod :=
  multiset_esymm_eq_sum_partition g 2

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
  rw [polynomial_homogenizeSPFormula_of_isHomogeneous id prodFormula productDepth_prodFormula_le
    hhom, hpoly]

end CslibFrontierTests.Computability.Circuit.Arithmetic.DepthThree.NewtonHomogenize
