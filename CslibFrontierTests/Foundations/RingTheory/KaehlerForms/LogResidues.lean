/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.AlgebraicGeometry.SmoothLogResidue
import Mathlib.Tactic.NormNum

/-!
# Subsystem cross-module and non-vacuity tests for logarithmic differentials and residues

Permanent external-module (`module`, using only exported public interfaces, strictly
`Foundations/`-only imports) cross-module and non-vacuity witnesses spanning Track B
(`KaehlerForms.{Basic,Logarithmic,LogPoles,PoincareResidue,CompositeValuation}` and
`AlgebraicGeometry.SmoothLogResidue`), kept strictly disjoint from the inline library witnesses in
`PoincareResidue.lean`, `CompositeValuation.lean`, and `SmoothLogResidue.lean`:

* `ℙ²_ℚ` cross-module pipeline for `(x, 1 + x * y + x ^ 3)`: proves algebraic independence via the
  Jacobian-minor / `wedgeD` bridge (`Basic.lean`), passes through `dlogWedge` (`Logarithmic.lean`)
  to `projectiveSpaceModel ℚ 2` (`SmoothLogResidue.lean`), and feeds the nonzero Poincaré residue
  into `euclidean_valuation_reduction_step` to witness a `GL₂(ℤ)` reduction preserving algebraic
  independence into the residue field.
* `ℙ¹_ℚ` `d = 1` converse valuation witness exercising `exists_dvrStep_of_algebraicIndependent_one`
  directly from a supplied `projectiveSpaceModel ℚ 1` without `HasSmoothModelHierarchy`.
* `d = 2` `DVRChain` determinant-`5` matrix-scaling witness (`M = ![![2, 1], ![1, 3]]`), exercising
  `DVRChain.iteratedPoincareResidue_dlogWedge_matrix_zpow`,
  `DVRChain.iteratedPoincareResidue_dlogWedge_eq_det`, and
  `DVRChain.algebraicIndependent_of_iteratedPoincareResidue_dlogWedge_ne_zero`.
-/

namespace CslibFrontierTests.Foundations.RingTheory.KaehlerForms.LogResidues

open Cslib.ForMathlib.KaehlerForms IsLocalRing

/-- Concrete `ℙ²_ℚ` cross-module pipeline for `f = (x, 1 + x * y + x ^ 3)`: proves
`AlgebraicIndependent ℚ f` via the Jacobian-minor / `wedgeD` bridge, extracts a chart height-`1`
prime of `projectiveSpaceModel ℚ 2` with nonzero Poincaré residue, and applies
`euclidean_valuation_reduction_step` to obtain a `GL₂(ℤ)`-reduced tuple whose residue-field image
remains algebraically independent over `ℚ`. -/
example :
    let A := MvPolynomial (Fin 2) ℚ
    let K := FractionRing A
    let p : Fin 2 → A :=
      ![MvPolynomial.X 0, 1 + MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 ^ 3]
    let f : Fin 2 → K := fun i => algebraMap A K (p i)
    let M := projectiveSpaceModel ℚ 2 K
    AlgebraicIndependent ℚ f ∧
      ∃ (j : Fin M.numCharts) (q : Ideal (M.chart j)) (_ : q.IsPrime) (hq : q.height = 1),
        haveI := M.chartDVR_isDiscreteValuationRing j q hq
        ∃ (u : M.chartDVR j q) (_ : Irreducible u) (G : Matrix.GeneralLinearGroup (Fin 2) ℤ),
          let h : Fin 2 → K := fun k => ∏ i : Fin 2, (f i) ^ (G : Matrix _ _ ℤ) i k
          let h_bar : Fin 1 → ResidueField (M.chartDVR j q) := fun k =>
            residue (M.chartDVR j q) (dvrUnitPartWith (M.chartDVR j q) K ‹Irreducible u›
              (h k.succ) : M.chartDVR j q)
          1 ≤ dvrOrder (M.chartDVR j q) K (h 0) ∧
            dvrOrder (M.chartDVR j q) K (h 1) = 0 ∧
            AlgebraicIndependent ℚ h_bar := by
  intro A K p f M
  have hind_poly : AlgebraicIndependent ℚ p := by
    refine (DiffForm.algebraicIndependent_iff_wedgeD_ne_zero_mvPolynomial p).mpr ?_
    refine (DiffForm.wedgeD_ne_zero_iff_exists_jacobian_minor_ne_zero (R := ℚ) p).mpr
      ⟨Function.Embedding.refl _, ?_⟩
    rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, id_eq, Function.Embedding.refl_apply,
      Cslib.ForMathlib.MvPolynomial.jacobianMatrix, Matrix.of_apply, p,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_add, MvPolynomial.pderiv_X]
    intro h0
    have hev := congrArg (MvPolynomial.eval ![1, 0]) h0
    simp at hev
  have hind : AlgebraicIndependent ℚ f :=
    AlgebraicIndependent.map' hind_poly (f := IsScalarTower.toAlgHom ℚ A K)
      (IsFractionRing.injective A K)
  obtain ⟨j, q, hqp, hq, _, hres⟩ := exists_chart_height_one_poincareResidue_ne_zero M
    ((algebraicIndependent_iff_dlogWedge_ne_zero f).mp hind)
  have : q.IsPrime := hqp
  have := M.chartDVR_isDiscreteValuationRing j q hq
  have : HasLogPoleBasis ℚ (M.chartDVR j q) := HasLogPoleBasis.of_finite_kaehlerDifferential
  obtain ⟨u, hu⟩ := IsDiscreteValuationRing.exists_irreducible (M.chartDVR j q)
  obtain ⟨G, hord0, hord1, hbar, _⟩ := euclidean_valuation_reduction_step hu hres
  exact ⟨hind, j, q, hqp, hq, u, hu, G, hord0, hord1 0, hbar⟩

/-- Concrete `ℙ¹_ℚ` `d = 1` converse valuation witness exercising
`exists_dvrStep_of_algebraicIndependent_one` directly on `projectiveSpaceModel ℚ 1` without
`HasSmoothModelHierarchy`. -/
example :
    let A := MvPolynomial (Fin 1) ℚ
    let K := FractionRing A
    let p : Fin 1 → A := ![MvPolynomial.X 0]
    let f : Fin 1 → K := fun i => algebraMap A K (p i)
    ∃ step : DVRStep ℚ K, dvrOrder step.Ring K (f 0) ≠ 0 ∧
      (DVRChain.cons step (DVRChain.nil _)).iteratedPoincareResidue
        ⟨dlogWedge ℚ K f,
          (DVRChain.cons step (DVRChain.nil _)).dlogWedge_mem_iteratedLogDiffForms f⟩ ≠ 0 := by
  intro A K p f
  have hind_poly : AlgebraicIndependent ℚ p := by
    refine (DiffForm.algebraicIndependent_iff_wedgeD_ne_zero_mvPolynomial p).mpr ?_
    refine (DiffForm.wedgeD_ne_zero_iff_exists_jacobian_minor_ne_zero (R := ℚ) p).mpr
      ⟨Function.Embedding.refl _, ?_⟩
    simp [Cslib.ForMathlib.MvPolynomial.jacobianMatrix, p]
  have hind : AlgebraicIndependent ℚ f :=
    AlgebraicIndependent.map' hind_poly (f := IsScalarTower.toAlgHom ℚ A K)
      (IsFractionRing.injective A K)
  exact exists_dvrStep_of_algebraicIndependent_one (projectiveSpaceModel ℚ 1 K) hind

/-- Concrete `d = 2` `DVRChain` iterated Poincaré residue determinant witness under
`M = ![![2, 1], ![1, 3]]` (`det M = 5`), exercising `iteratedPoincareResidue_dlogWedge_matrix_zpow`,
`iteratedPoincareResidue_dlogWedge_eq_det`, and
`algebraicIndependent_of_iteratedPoincareResidue_dlogWedge_ne_zero`. -/
example {K L : Type} [Field K] [Algebra ℚ K] [Field L] [Algebra ℚ L] [CharZero L]
    (C2 : DVRChain ℚ K L 2) {x y : K}
    (hx : C2.lexValuation.val x = toLex ![1, 0])
    (hy : C2.lexValuation.val y = toLex ![0, 1]) :
    let M : Matrix (Fin 2) (Fin 2) ℤ := ![![2, 1], ![1, 3]]
    let f : Fin 2 → K := fun j => ∏ i : Fin 2, (![x, y] i) ^ M i j
    C2.iteratedPoincareResidue ⟨dlogWedge ℚ K f, C2.dlogWedge_mem_iteratedLogDiffForms f⟩ = 5 ∧
      AlgebraicIndependent ℚ f := by
  intro M f
  have hdetM : M.det = 5 := by
    rw [Matrix.det_fin_two]
    decide
  have hdetXY : (C2.lexValuation.valMatrix ![x, y]).det = 1 := by
    rw [Matrix.det_fin_two]
    simp [LexValuation.valMatrix_apply, hx, hy]
  have hres : C2.iteratedPoincareResidue
      ⟨dlogWedge ℚ K f, C2.dlogWedge_mem_iteratedLogDiffForms f⟩ = 5 := by
    rw [DVRChain.iteratedPoincareResidue_dlogWedge_matrix_zpow,
      DVRChain.iteratedPoincareResidue_dlogWedge_eq_det, hdetM, hdetXY]
    norm_num
  refine ⟨hres, C2.algebraicIndependent_of_iteratedPoincareResidue_dlogWedge_ne_zero ?_⟩
  rw [hres]
  norm_num

end CslibFrontierTests.Foundations.RingTheory.KaehlerForms.LogResidues
