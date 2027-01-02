/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Lattice.Minimum
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import CslibFrontier.Foundations.Analysis.Lattice.Dual
import CslibFrontier.Foundations.Probability.Gaussian.CoveringTransference
import Mathlib.Tactic.Ring

/-!
# Banaszczyk-Ellipsoid Flatness Theorem

This module derives a quantitative ellipsoid flatness theorem for lattice-point-free sets in `ℝᵈ`
directly from Banaszczyk's covering-radius transference theorem ([Banaszczyk1993], Theorem 2.2,
`Cslib.ForMathlib.ZLattice.minimum_mul_coveringRadius_dual_le`), complementing Khinchin's
compact-convex flatness theorem in `CslibFrontier/Foundations/Geometry/Flatness.lean`.

Whenever `P ⊆ ℝᵈ` avoids `ℤᵈ` and satisfies an affine Euclidean-ball sandwich
`B₂(p, r) ⊆ M⁻¹ (P - v₀) ⊆ B₂(p, R)` with `r > 0` and invertible `M ∈ GL_d(ℝ)`, the point
`p + M⁻¹ v₀` lies at distance strictly greater than `r` from the lattice `M⁻¹(ℤᵈ)`, so
`r < μ(M⁻¹(ℤᵈ))`. By Banaszczyk's transference bound `λ₁(Mᵀ(ℤᵈ)) · μ(M⁻¹(ℤᵈ)) ≤ d / 2`, every
shortest nonzero dual lattice vector `Mᵀ w` (`w ∈ ℤᵈ`) satisfies `‖Mᵀ w‖₂ < d / (2 r)` and yields
lattice width `|w · x - w · y| < d · (R / r)` on `P`.

## Main results

* `Cslib.Geometry.banaszczyk_ellipsoid_flatness`: dual-norm and lattice-width bounds for any
  `w ∈ ℤᵈ` achieving `λ₁(Mᵀ(ℤᵈ))`.
* `Cslib.Geometry.exists_banaszczyk_flat_direction`: existence of a nonzero `w ∈ ℤᵈ` achieving
  `λ₁(Mᵀ(ℤᵈ))` with `‖Mᵀ w‖₂ < d / (2 r)` and `|w · x - w · y| < d · (R / r)` on `P`.

## References

* Builds directly on `Cslib.ForMathlib.ZLattice.minimum_mul_coveringRadius_dual_le` and
  `Cslib.ForMathlib.ZLattice.infDist_le_coveringRadius` by Abdulrahman Diaa in
  `CslibFrontier/Foundations/Probability/Gaussian/CoveringTransference.lean` and
  `CslibFrontier/Foundations/Analysis/Lattice/CoveringRadius.lean`
  (`https://github.com/cslib-community/cslib-frontier`, commit
  `afb58dcd35c298e971644d18891793a2574ce1ad`, Apache-2.0).
* Reuses `ZLattice.dualSubmodule_span_matrix_cols`, `ZLattice.discreteTopology_dualSubmodule`,
  `ZLattice.isZLattice_dualSubmodule`, `ZLattice.dualSubmodule_dualSubmodule`, and
  `ZLattice.ne_bot` by Samuel Schlesinger (`CslibFrontier/Foundations/Analysis/Lattice/Dual.lean`,
  commit `d63a66a98c18b5edcc1ce4ab3b0ffe707b2a69fe`, Apache-2.0; extended by Phillipp Schoppmann in
  `2ac00ccd4a5346f65b6b4482d18b7c99b3e73d6e`).
* Reuses `ZLattice.minimum`, `ZLattice.minimum_pos`, `ZLattice.exists_norm_eq_minimum`, and
  `Cslib.ForMathlib.ZLattice.finite_mem_and_norm_le` by Karn Seth
  (`CslibFrontier/Foundations/Analysis/Lattice/Minimum.lean`, commit
  `0ef58710332415fc6cec5f6f96f57956cb976a29`, Apache-2.0; refactored by Samuel Schlesinger in
  `866c7a39a54c5c32dbddc7ff0e71eaf0afb70314`).
* [W. Banaszczyk, *New Bounds in Some Transference Theorems in the Geometry of
  Numbers*][Banaszczyk1993], Theorem 2.2.
-/

public section

namespace Cslib.Geometry

open InnerProductSpace Matrix
open scoped Matrix RealInnerProductSpace

private noncomputable def basisOfMatrixCols {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let hu : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  e.toBasis.map <| LinearEquiv.ofLinearMap (Matrix.toLin e.toBasis e.toBasis B)
    (Matrix.toLin e.toBasis e.toBasis B⁻¹)
    (by rw [← Matrix.toLin_mul, Matrix.mul_nonsing_inv B hu, Matrix.toLin_one])
    (by rw [← Matrix.toLin_mul, Matrix.nonsing_inv_mul B hu, Matrix.toLin_one])

private theorem span_matrix_cols_eq_span_basis {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) :
    Submodule.span ℤ (Set.range fun j : Fin d =>
      (WithLp.toLp 2 fun i : Fin d => B i j : EuclideanSpace ℝ (Fin d))) =
    Submodule.span ℤ (Set.range (basisOfMatrixCols hB)) := by
  refine congrArg (Submodule.span ℤ) (Set.ext fun x => exists_congr fun j => ?_)
  rw [show basisOfMatrixCols hB j = WithLp.toLp 2 fun i => B i j by
    ext i
    simp [basisOfMatrixCols, Matrix.toLin_apply, Matrix.mulVec, dotProduct,
      EuclideanSpace.basisFun_apply, Pi.single_apply]]

private theorem mem_span_matrix_cols_iff {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ Submodule.span ℤ (Set.range fun j : Fin d =>
      (WithLp.toLp 2 fun i : Fin d => B i j : EuclideanSpace ℝ (Fin d))) ↔
    ∃ z : Fin d → ℤ, x = WithLp.toLp 2 (B *ᵥ fun j => (z j : ℝ)) := by
  rw [Submodule.mem_span_range_iff_exists_fun ℤ]
  refine exists_congr fun z => ?_
  have hsum : ∑ j : Fin d, z j • (WithLp.toLp 2 fun i : Fin d => B i j : EuclideanSpace ℝ (Fin d)) =
      WithLp.toLp 2 (B *ᵥ fun j => (z j : ℝ)) := by
    ext i
    simp [WithLp.ofLp_sum, Finset.sum_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [hsum, eq_comm]

private theorem infDist_gt_of_forall_dist_gt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] (u : E) {r : ℝ}
    (hgt : ∀ y ∈ L, r < dist u y) : r < Metric.infDist u (L : Set E) := by
  have hfin : {y : E | y ∈ L ∧ ‖y - u‖ ≤ ‖u‖}.Finite :=
    (Cslib.ForMathlib.ZLattice.finite_mem_and_norm_le L (‖u‖ + ‖u‖)).subset fun y hy =>
      ⟨hy.1, by simpa [sub_add_cancel] using (norm_add_le (y - u) u).trans (by linarith [hy.2])⟩
  obtain ⟨y₀, hy₀, hmin⟩ := Set.exists_min_image _ (dist u) hfin ⟨0, L.zero_mem, by simp⟩
  refine (hgt y₀ hy₀.1).trans_le ((Metric.le_infDist ⟨0, L.zero_mem⟩).2 fun y hy => ?_)
  by_cases hdy : ‖y - u‖ ≤ ‖u‖
  · exact hmin y ⟨hy, hdy⟩
  · have h0 : ‖y₀ - u‖ ≤ ‖u‖ := by simpa [dist_eq_norm'] using hmin 0 ⟨L.zero_mem, by simp⟩
    rw [dist_eq_norm', dist_eq_norm']
    linarith [not_le.1 hdy]

/-- **Banaszczyk-Ellipsoid Flatness Theorem** (atop [Banaszczyk1993], Theorem 2.2,
`Cslib.ForMathlib.ZLattice.minimum_mul_coveringRadius_dual_le`): if
`B₂(p, r) ⊆ M⁻¹(P - v₀) ⊆ B₂(p, R)` (`r > 0`) and `P ∩ ℤᵈ = ∅`, then any vector `Mᵀ w`
achieving the first minimum of `Mᵀ(ℤᵈ)` (automatically nonzero) satisfies `‖Mᵀ w‖₂ < d / (2 r)`
and `|w · x - w · y| < d * (R / r)` for all `x, y ∈ P`. -/
theorem banaszczyk_ellipsoid_flatness {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.det ≠ 0)
    {v₀ : Fin d → ℝ} {p : EuclideanSpace ℝ (Fin d)} {r R : ℝ} (hr : 0 < r) {P : Set (Fin d → ℝ)}
    (hIn : ∀ x : Fin d → ℝ, ‖WithLp.toLp 2 (M⁻¹ *ᵥ (x - v₀)) - p‖ ≤ r → x ∈ P)
    (hOut : ∀ x ∈ P, ‖WithLp.toLp 2 (M⁻¹ *ᵥ (x - v₀)) - p‖ ≤ R)
    (hFree : ∀ z : Fin d → ℤ, (fun i => (z i : ℝ)) ∉ P) {w : Fin d → ℤ}
    (hmin : ‖WithLp.toLp 2 (Mᵀ *ᵥ fun i => (w i : ℝ))‖ =
      ZLattice.minimum (Submodule.span ℤ (Set.range fun j : Fin d =>
        (WithLp.toLp 2 fun i : Fin d => Mᵀ i j : EuclideanSpace ℝ (Fin d))))) :
    ‖WithLp.toLp 2 (Mᵀ *ᵥ fun i => (w i : ℝ))‖ < (d : ℝ) / (2 * r) ∧
      ∀ x ∈ P, ∀ y ∈ P,
        |((fun i => (w i : ℝ)) ⬝ᵥ x) - ((fun i => (w i : ℝ)) ⬝ᵥ y)| < (d : ℝ) * (R / r) := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 => by
    subst h0
    exact hFree 0 ((Subsingleton.elim _ _ : (fun i : Fin 0 => ((0 : Fin 0 → ℤ) i : ℝ)) = 0).symm ▸
      hIn 0 ((Subsingleton.elim _ _ : WithLp.toLp 2 _ = p).symm ▸ by simpa using hr.le))
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  have hMinv_det : M⁻¹.det ≠ 0 :=
    Matrix.det_nonsing_inv M ▸ congrFun Ring.inverse_eq_inv' M.det ▸ inv_ne_zero hM
  set mw : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Mᵀ *ᵥ fun i => (w i : ℝ))
  let φ (x : Fin d → ℝ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (M⁻¹ *ᵥ (x - v₀)) - p
  let L := Submodule.span ℤ (Set.range (basisOfMatrixCols hMinv_det))
  have hL_eq : L = _ := (span_matrix_cols_eq_span_basis hMinv_det).symm
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin d))) L
  have : DiscreteTopology D := ZLattice.discreteTopology_dualSubmodule L
  have : IsZLattice ℝ D := ZLattice.isZLattice_dualSubmodule L
  have hD_eq : D = Submodule.span ℤ (Set.range fun j : Fin d =>
      (WithLp.toLp 2 fun i : Fin d => Mᵀ i j : EuclideanSpace ℝ (Fin d))) := by
    rw [show D = LinearMap.BilinForm.dualSubmodule (innerₗ _) L from rfl, hL_eq]
    simpa only [Matrix.nonsing_inv_nonsing_inv M hu] using
      ZLattice.dualSubmodule_span_matrix_cols hMinv_det
  let u : EuclideanSpace ℝ (Fin d) := p + WithLp.toLp 2 (M⁻¹ *ᵥ v₀)
  have hcov : r < Cslib.ForMathlib.ZLattice.coveringRadius L :=
    (infDist_gt_of_forall_dist_gt L u fun y hy => by
      obtain ⟨z, rfl⟩ := (mem_span_matrix_cols_iff M⁻¹ y).1 (hL_eq ▸ hy)
      exact lt_of_not_ge fun hle => hFree z (hIn _ (by
        change ‖φ (fun i => (z i : ℝ))‖ ≤ r
        rw [show φ (fun i => (z i : ℝ)) = WithLp.toLp 2 (M⁻¹ *ᵥ fun j => (z j : ℝ)) - u from
          PiLp.ext fun i => by
            simp only [φ, u, PiLp.sub_apply, PiLp.add_apply, Matrix.mulVec_sub, Pi.sub_apply]
            ring, ← dist_eq_norm']
        exact hle))).trans_le (Cslib.ForMathlib.ZLattice.infDist_le_coveringRadius L u)
  have htrans := Cslib.ForMathlib.ZLattice.minimum_mul_coveringRadius_dual_le D
  rw [ZLattice.dualSubmodule_dualSubmodule L, finrank_euclideanSpace_fin, hD_eq, ← hmin] at htrans
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa [finrank_euclideanSpace_fin])
  have hw_pos : 0 < ‖mw‖ := hmin ▸ hD_eq ▸ ZLattice.minimum_pos (ZLattice.ne_bot D)
  have hnorm_lt : ‖mw‖ < (d : ℝ) / (2 * r) :=
    (lt_div_iff₀ (by positivity)).2 (by linarith [mul_lt_mul_of_pos_left hcov hw_pos])
  refine ⟨hnorm_lt, fun x hx y hy => ?_⟩
  have hR_pos : 0 < R := by
    let x₁ := M *ᵥ WithLp.ofLp (p + r • EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd_pos⟩) + v₀
    have hv : ‖φ x₁‖ = r := by
      simp [φ, x₁, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hu, norm_smul, abs_of_pos hr]
    exact hr.trans_le (hv ▸ hOut x₁ (hIn x₁ hv.le))
  have hinner : ((fun i => (w i : ℝ)) ⬝ᵥ x) - ((fun i => (w i : ℝ)) ⬝ᵥ y) =
      inner ℝ mw (φ x - φ y) := by
    rw [show φ x - φ y = WithLp.toLp 2 (M⁻¹ *ᵥ (x - y)) from
        PiLp.ext fun i => by simp [φ, Matrix.mulVec_sub], PiLp.inner_apply, ← dotProduct_sub]
    have hdot : (M⁻¹ *ᵥ (x - y)) ⬝ᵥ (Mᵀ *ᵥ fun k => (w k : ℝ)) =
        (fun k => (w k : ℝ)) ⬝ᵥ (x - y) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
        Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hu, Matrix.one_mulVec, dotProduct_comm]
    simpa only [mw, RCLike.inner_apply, conj_trivial, dotProduct] using hdot.symm
  exact ((Real.norm_eq_abs _ ▸ hinner ▸ norm_inner_le_norm (𝕜 := ℝ) mw (φ x - φ y)).trans
    (mul_le_mul_of_nonneg_left (by linarith [norm_sub_le (φ x) (φ y), hOut x hx, hOut y hy])
      hw_pos.le)).trans_lt
    ((mul_lt_mul_of_pos_right hnorm_lt (by positivity : 0 < 2 * R)).trans_eq
      (by field_simp [hr.ne']))

/-- **Existential Banaszczyk-Ellipsoid Flatness Theorem:** every lattice-point-free set `P`
sandwiched as `B₂(p, r) ⊆ M⁻¹(P - v₀) ⊆ B₂(p, R)` (`r > 0`) admits a nonzero integer direction
`w ∈ ℤᵈ \ {0}` achieving the dual lattice first minimum with `‖Mᵀ w‖₂ < d / (2 r)` and
`width_w(P) < d * (R / r)`. -/
theorem exists_banaszczyk_flat_direction {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.det ≠ 0)
    {v₀ : Fin d → ℝ} {p : EuclideanSpace ℝ (Fin d)} {r R : ℝ} (hr : 0 < r) {P : Set (Fin d → ℝ)}
    (hIn : ∀ x : Fin d → ℝ, ‖WithLp.toLp 2 (M⁻¹ *ᵥ (x - v₀)) - p‖ ≤ r → x ∈ P)
    (hOut : ∀ x ∈ P, ‖WithLp.toLp 2 (M⁻¹ *ᵥ (x - v₀)) - p‖ ≤ R)
    (hFree : ∀ z : Fin d → ℤ, (fun i => (z i : ℝ)) ∉ P) :
    ∃ w : Fin d → ℤ, w ≠ 0 ∧
      ‖WithLp.toLp 2 (Mᵀ *ᵥ fun i => (w i : ℝ))‖ =
        ZLattice.minimum (Submodule.span ℤ (Set.range fun j : Fin d =>
          (WithLp.toLp 2 fun i : Fin d => Mᵀ i j : EuclideanSpace ℝ (Fin d)))) ∧
      ‖WithLp.toLp 2 (Mᵀ *ᵥ fun i => (w i : ℝ))‖ < (d : ℝ) / (2 * r) ∧
      ∀ x ∈ P, ∀ y ∈ P,
        |((fun i => (w i : ℝ)) ⬝ᵥ x) - ((fun i => (w i : ℝ)) ⬝ᵥ y)| < (d : ℝ) * (R / r) := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 => by
    subst h0
    exact hFree 0 ((Subsingleton.elim _ _ : (fun i : Fin 0 => ((0 : Fin 0 → ℤ) i : ℝ)) = 0).symm ▸
      hIn 0 ((Subsingleton.elim _ _ : WithLp.toLp 2 _ = p).symm ▸ by simpa using hr.le))
  let D := Submodule.span ℤ (Set.range (basisOfMatrixCols (Matrix.det_transpose M ▸ hM)))
  have hD_eq : D = _ := (span_matrix_cols_eq_span_basis (Matrix.det_transpose M ▸ hM)).symm
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa [finrank_euclideanSpace_fin])
  obtain ⟨v, hvD, hv0, hvmin⟩ := ZLattice.exists_norm_eq_minimum (ZLattice.ne_bot D)
  obtain ⟨w, rfl⟩ := (mem_span_matrix_cols_iff Mᵀ v).1 (hD_eq ▸ hvD)
  have hw : w ≠ 0 := fun h0 => hv0 (PiLp.ext fun i => by simp [h0, Matrix.mulVec, dotProduct])
  have h := banaszczyk_ellipsoid_flatness hM hr hIn hOut hFree (hD_eq ▸ hvmin)
  exact ⟨w, hw, hD_eq ▸ hvmin, h.1, h.2⟩

/-- Concrete 1D Banaszczyk-ellipsoid flatness witness on the lattice-free interval `[1/4, 3/4]`. -/
private example :
    ∃ w : Fin 1 → ℤ, w ≠ 0 ∧
      ‖WithLp.toLp 2 ((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ *ᵥ fun i => (w i : ℝ))‖ < 2 ∧
      ∀ x ∈ {v : Fin 1 → ℝ | 1 / 4 ≤ v 0 ∧ v 0 ≤ 3 / 4},
        ∀ y ∈ {v : Fin 1 → ℝ | 1 / 4 ≤ v 0 ∧ v 0 ≤ 3 / 4},
          |((fun i => (w i : ℝ)) ⬝ᵥ x) - ((fun i => (w i : ℝ)) ⬝ᵥ y)| < 1 := by
  obtain ⟨w, hw, _, h1, h2⟩ := exists_banaszczyk_flat_direction
    (M := (1 : Matrix (Fin 1) (Fin 1) ℝ)) (by simp) (v₀ := 0)
    (p := WithLp.toLp 2 fun _ => (1 / 2 : ℝ)) (r := 1 / 4) (R := 1 / 4) (by norm_num)
    (P := {v : Fin 1 → ℝ | 1 / 4 ≤ v 0 ∧ v 0 ≤ 3 / 4})
    (fun x hx => abs_le.1 (by
      simpa [EuclideanSpace.norm_eq, Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using hx) |>
        fun h => ⟨by linarith, by linarith⟩)
    (fun x hx => by
      simpa [EuclideanSpace.norm_eq, Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using
        abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    (fun z hz => (le_or_gt (z 0) 0).elim
      (fun h => by linarith [hz.1, Int.cast_nonpos (R := ℝ).2 h])
      (fun h => by linarith [hz.2, show (1 : ℝ) ≤ (z 0 : ℝ) by exact_mod_cast h]))
  exact ⟨w, hw, h1.trans_eq (by norm_num), fun x hx y hy => (h2 x hx y hy).trans_eq (by norm_num)⟩

end Cslib.Geometry
