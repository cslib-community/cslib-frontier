/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.AlgebraicGeometry.SmoothLogResidue
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Subsystem boundary and non-vacuity tests for logarithmic differentials and residues

Permanent external-module (`module`, using only exported public interfaces, strictly
`Foundations/`-only imports) boundary and non-vacuity witnesses spanning Track B
(`KaehlerForms.{Basic,Logarithmic,LogPoles,PoincareResidue,CompositeValuation}` and
`AlgebraicGeometry.SmoothLogResidue`):

* `ℙ²_ℚ` witness for `(x, 1 + x * y + x ^ 3)`: proves algebraic independence via the M1B
  Jacobian-minor / `wedgeD` bridge, verifies the Global Nonzero-Residue Theorem on
  `projectiveSpaceModel ℚ 2`, and checks that the Poincaré residue vanishes at the height-`1`
  divisor `(x)` despite `dvrOrder = 1`.
* `DVRChain` iterated Poincaré residue determinant witnesses across `d = 0` (`DVRChain.nil`),
  `d = 1` on `ℚ⟦X⟧ ⊂ ℚ⸨X⸩` (together with the Laurent-series `coeff (-1)` bridge on `X⁻¹`), and
  `d = 2` (`M = ![![2, 1], ![1, 3]]` of determinant `5`), exercising `dlogWedge_matrix_zpow`,
  `iteratedPoincareResidue_dlogWedge_eq_det`, `iteratedPoincareResidue_dlogWedge_matrix_zpow`,
  and `algebraicIndependent_of_iteratedPoincareResidue_dlogWedge_ne_zero`.
-/

namespace CslibFrontierTests.Foundations.RingTheory.KaehlerForms.LogResidues

open Cslib.ForMathlib.KaehlerForms IsLocalRing
open scoped KaehlerDifferential PowerSeries LaurentSeries

/-- Concrete `ℙ²_ℚ` algebraic-independence and global nonzero-residue witness for
`f = (x, 1 + x * y + x ^ 3)`: proves `AlgebraicIndependent ℚ f` via the Jacobian-minor / `wedgeD`
bridge and produces a chart height-`1` prime of `projectiveSpaceModel ℚ 2` with nonzero valuation
order and nonzero Poincaré residue. -/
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
        haveI : HasLogPoleBasis ℚ (M.chartDVR j q) := HasLogPoleBasis.of_finite_kaehlerDifferential
        (∃ i : Fin 2, dvrOrder (M.chartDVR j q) K (f i) ≠ 0) ∧
          poincareResidue ℚ (M.chartDVR j q) K 1 ⟨dlogWedge ℚ K f,
            dlogWedge_mem_logDiffForms ℚ (M.chartDVR j q) K f⟩ ≠ 0 := by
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
  exact ⟨hind, exists_chart_height_one_poincareResidue_ne_zero M
    ((algebraicIndependent_iff_dlogWedge_ne_zero f).mp hind)⟩

/-- Concrete `ℙ²_ℚ` vanishing-residue boundary witness for `f = (x, 1 + x * y + x ^ 3)`:
at the height-`1` divisor `P₁ = Ideal.span {X 0}`, `dvrOrder (f 0) = 1` yet the Poincaré residue
of `dlog f₀ ∧ dlog f₁` vanishes because `f₁ ≡ 1 (mod x)`. -/
example :
    let A := MvPolynomial (Fin 2) ℚ
    let K := FractionRing A
    let p : Fin 2 → A :=
      ![MvPolynomial.X 0, 1 + MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 ^ 3]
    let f : Fin 2 → K := fun i => algebraMap A K (p i)
    let P₁ : Ideal A := Ideal.span {MvPolynomial.X 0}
    ∃ (hP : P₁.IsPrime) (R₁ : Subalgebra A K),
      haveI := hP
      ∃ (_ : IsDiscreteValuationRing R₁) (_ : IsFractionRing R₁ K) (_ : HasLogPoleBasis ℚ R₁),
        IsLocalization.AtPrime R₁ P₁ ∧ dvrOrder R₁ K (f 0) = 1 ∧
        poincareResidue ℚ R₁ K 1 ⟨dlogWedge ℚ K f, dlogWedge_mem_logDiffForms ℚ R₁ K f⟩ = 0 := by
  intro A K p f P₁
  have hP : P₁.IsPrime :=
    (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero 0)).mpr MvPolynomial.prime_X
  let R₁ := Localization.subalgebra K P₁.primeCompl (Ideal.primeCompl_le_nonZeroDivisors P₁)
  have : IsIntegrallyClosed A := UniqueFactorizationMonoid.instIsIntegrallyClosed
  have hDVR : IsDiscreteValuationRing R₁ :=
    isDiscreteValuationRing_of_isLocalization_atPrime_of_height_eq_one P₁
      (Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero 0)) MvPolynomial.prime_X.not_isUnit)
  have : Algebra.EssFiniteType ℚ R₁ :=
    have := Algebra.EssFiniteType.of_isLocalization R₁ P₁.primeCompl
    Algebra.EssFiniteType.comp ℚ A R₁
  have hLPB : HasLogPoleBasis ℚ R₁ := HasLogPoleBasis.of_finite_kaehlerDifferential
  have hu₁ : Irreducible (algebraMap A R₁ (MvPolynomial.X 0)) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr <| by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P₁ R₁, Ideal.map_span, Set.image_singleton]
  have hp_not : p 1 ∈ P₁.primeCompl := fun hmem => by
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
    simpa [p] using congrArg (MvPolynomial.eval ![0, 0]) hq
  let c₁ : R₁ˣ := (IsLocalization.map_units R₁ ⟨p 1, hp_not⟩).unit
  have hc₁_res : residue R₁ (c₁ : R₁) = 1 := by
    rw [← sub_eq_zero, ← map_one (residue R₁), ← map_sub, residue_eq_zero_iff,
      (IsLocalization.map_units R₁ ⟨p 1, hp_not⟩).unit_spec, ← map_one (algebraMap A R₁),
      ← map_sub, ← IsLocalization.AtPrime.map_eq_maximalIdeal P₁ R₁]
    refine Ideal.mem_map_of_mem _ <| Ideal.mem_span_singleton.mpr
      ⟨MvPolynomial.X 1 + MvPolynomial.X 0 ^ 2, ?_⟩
    change (1 + MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 ^ 3 : A) - 1 = _
    ring
  have hf_cons : Fin.cons (algebraMap R₁ K (1 : R₁ˣ) * algebraMap R₁ K
      (algebraMap A R₁ (MvPolynomial.X 0)) ^ (1 : ℤ))
      (fun _ : Fin 1 => algebraMap R₁ K (c₁ : R₁)) = f := by
    ext i
    fin_cases i
    · simp only [Units.val_one, map_one, one_mul, zpow_one,
        ← IsScalarTower.algebraMap_apply A R₁ K]
      rfl
    · change algebraMap R₁ K (c₁ : R₁) = f 1
      rw [(IsLocalization.map_units R₁ ⟨p 1, hp_not⟩).unit_spec,
        ← IsScalarTower.algebraMap_apply A R₁ K]
  refine ⟨hP, R₁, hDVR, inferInstance, hLPB, inferInstance, ?_, ?_⟩
  · change dvrOrder R₁ K (algebraMap A K (MvPolynomial.X 0)) = 1
    rw [IsScalarTower.algebraMap_apply A R₁ K]
    exact dvrOrder_uniformizer R₁ K hu₁
  · rw [← hf_cons, poincareResidue_dlogWedge_single_pole ℚ R₁ K hu₁ 1 1 1 (fun _ => c₁),
      show (fun _ : Fin 1 => Units.map (residue R₁ : R₁ →* ResidueField R₁) c₁) = fun _ => 1 from
        funext fun _ => Units.ext hc₁_res,
      dlogWedgeUnits_eq_ιMulti,
      (exteriorPower.ιMulti (ResidueField R₁) 1).map_coord_zero (0 : Fin 1) (dlog_one _ _),
      smul_zero]

/-- `DVRChain` boundary (`d = 0`), Laurent-series (`d = 1`) compatibility on `ℚ⟦X⟧ ⊂ ℚ⸨X⸩`,
and `d = 2` iterated Poincaré residue determinant witness under `M = ![![2, 1], ![1, 3]]`
(`det M = 5`). -/
example {K L : Type} [Field K] [Algebra ℚ K] [Field L] [Algebra ℚ L] [CharZero L]
    (C2 : DVRChain ℚ K L 2) {x y : K}
    (hx : C2.lexValuation.val x = toLex ![1, 0])
    (hy : C2.lexValuation.val y = toLex ![0, 1]) :
    let g : ℚ⸨X⸩ := HahnSeries.single (-1 : ℤ) (1 : ℚ)
    let M : Matrix (Fin 2) (Fin 2) ℤ := ![![2, 1], ![1, 3]]
    let f : Fin 2 → K := fun j => ∏ i : Fin 2, (![x, y] i) ^ M i j
    (DVRChain.nil (F := ℚ) ℚ).iteratedPoincareResidue
        ⟨dlogWedge ℚ ℚ Fin.elim0,
          (DVRChain.nil (F := ℚ) ℚ).dlogWedge_mem_iteratedLogDiffForms Fin.elim0⟩ = 1 ∧
    (∃ hg : laurentDiffOne ℚ g ∈ logDiffForms ℚ ℚ⟦X⟧ ℚ⸨X⸩ 1,
      powerSeriesResidueFieldEquiv ℚ
        (exteriorPower.zeroEquiv (ResidueField ℚ⟦X⟧) Ω[ResidueField ℚ⟦X⟧⁄ℚ]
          (poincareResidue ℚ ℚ⟦X⟧ ℚ⸨X⸩ 0 ⟨laurentDiffOne ℚ g, hg⟩)) = 1) ∧
    (C2.iteratedPoincareResidue ⟨dlogWedge ℚ K f, C2.dlogWedge_mem_iteratedLogDiffForms f⟩ = 5 ∧
      AlgebraicIndependent ℚ f) := by
  intro g M f
  refine ⟨?_, ?_, ?_⟩
  · rw [DVRChain.iteratedPoincareResidue_dlogWedge_eq_det, Matrix.det_fin_zero, Int.cast_one]
  · have hg : laurentDiffOne ℚ g ∈ logDiffForms ℚ ℚ⟦X⟧ ℚ⸨X⸩ 1 :=
      (laurentDiffOne_mem_logDiffForms_iff ℚ g).mpr fun n hn => by
        simp [g, show n ≠ -1 by omega]
    refine ⟨hg, ?_⟩
    rw [poincareResidue_laurentDiffOne_eq_coeff_neg_one ℚ g hg]
    simp [g]
  · have hdetM : M.det = 5 := by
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
