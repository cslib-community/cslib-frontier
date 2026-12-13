/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LatticeReduction.Reduced
public import CslibFrontier.Foundations.Analysis.Lattice.Sublattice
public import CslibFrontier.Foundations.Probability.Gaussian.SmoothingFiltration

import CslibFrontier.Foundations.Probability.Gaussian.ShiftBounds
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.Int.Log

/-!
# Closure properties, smoothing-minimum bounds, and dyadic scales

This module develops Section 3 of the second paper of `anthropics/formal-math/lattices`
(*Approximate search SVP reduces to SIS and SIVP and, quantumly, to LWE and GapSVP*) atop
`CslibFrontier.Foundations.Analysis.Lattice.Sublattice` and
`CslibFrontier.Foundations.Probability.Gaussian.SmoothingFiltration`.

## Main results

* `ZLattice.discreteTopology_spanDual` and `ZLattice.span_spanDual`: discreteness and span of the
  in-span dual `spanDual Λ`.
* `ZLattice.isSmooth_bot`, `ZLattice.isSmooth_span_singleton_iff`,
  `ZLattice.IsSmooth.of_linearImage`, `ZLattice.gaussianMass_le_mul_starProjection`,
  `ZLattice.IsSmooth.extend`, `ZLattice.IsSmooth.sup`, `ZLattice.IsSmooth.of_forall_gt`,
  `ZLattice.IsSmooth.of_basis_gramSchmidt`: closure properties of `IsSmooth` (Lemma 3.2).
* `ZLattice.isGreatest_smoothTerm`, `ZLattice.isSaturated_smoothTerm`,
  `ZLattice.lt_minimum_quotient_smoothTerm`, `ZLattice.inner_eq_zero_of_mem_smoothTerm`,
  `ZLattice.linearImage_smoothTerm_le`, `ZLattice.smoothTerm_eq_of_le`,
  `ZLattice.smoothTerm_le_take`: structure of `smoothTerm` (Proposition 3.3 and Gram–Schmidt tail
  stripping).
* `ZLattice.isLeast_smoothingMinimum`, `ZLattice.smoothingMinimum_le_iff`,
  `ZLattice.smoothingMinimum_pos`, `ZLattice.smoothingMinimum_bounds_gramSchmidt`,
  `ZLattice.prod_smoothingMinimum_le_prod_gramSchmidt`: smoothing-minimum attainment,
  Gram–Schmidt bounds, and the Gram–Schmidt potential inequality (Lemma 3.7).
* `ZLattice.exists_dyadic_scale_mem`: dyadic scale cover from a `3/4`-reduced basis (Lemma 3.10).

## References

* Section 3 of the second paper of `anthropics/formal-math/lattices`, *Approximate search SVP
  reduces to SIS and SIVP and, quantumly, to LWE and GapSVP*, and
  [P02.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/PaperDefs/P02.lean)
  (Apache-2.0); all proofs here are written natively on `cslib-frontier`'s lattice, Gram–Schmidt,
  LLL, and Gaussian APIs.
-/

public section

namespace ZLattice

open Module ProbabilityTheory InnerProductSpace Filter
open scoped RealInnerProductSpace Topology

section SpanDualHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem starProjection_inner_eq_of_mem {K : Submodule ℝ E} {y : E} (hy : y ∈ K) (x : E) :
    ⟪K.starProjection x, y⟫ = ⟪x, y⟫ := by
  have h := (Submodule.mem_orthogonal K _).1 (K.sub_starProjection_mem_orthogonal x) y hy
  rw [inner_sub_right] at h
  linarith [real_inner_comm (K.starProjection x) y, real_inner_comm x y]

private theorem inner_starProjection_eq_of_mem {K : Submodule ℝ E} {y : E} (hy : y ∈ K) (x : E) :
    ⟪y, K.starProjection x⟫ = ⟪y, x⟫ := by
  rw [real_inner_comm, starProjection_inner_eq_of_mem hy, real_inner_comm]

omit [FiniteDimensional ℝ E] in
private theorem span_saturate {Λ Λ₁ : Submodule ℤ E} (h : Λ₁ ≤ Λ) :
    Submodule.span ℝ ((Λ ⊓ (Submodule.span ℝ (Λ₁ : Set E)).restrictScalars ℤ : Submodule ℤ E) :
        Set E) = Submodule.span ℝ (Λ₁ : Set E) := by
  refine le_antisymm (Submodule.span_le.2 fun _ hx ↦ hx.2) (Submodule.span_mono ?_)
  exact fun _ hx ↦ ⟨h hx, Submodule.subset_span hx⟩

private theorem spanRank_eq_zero_iff (Λ : Submodule ℤ E) : spanRank Λ = 0 ↔ Λ = ⊥ := by
  rw [spanRank, Submodule.finrank_eq_zero, Submodule.span_eq_bot]
  exact ⟨fun h ↦ (Submodule.eq_bot_iff _).2 h,
    fun h x hx ↦ (Submodule.mem_bot ℤ).1 (h ▸ hx)⟩

private theorem starProjection_orth_apply_eq_zero {K : Submodule ℝ E} {x : E} (hx : x ∈ K) :
    Kᗮ.starProjection x = 0 :=
  (Submodule.starProjection_apply_eq_zero_iff Kᗮ).2 (K.le_orthogonal_orthogonal hx)

private theorem quotientLattice_congr_left {Λ₁ Λ₂ Λ : Submodule ℤ E}
    (hsp : Submodule.span ℝ (Λ₁ : Set E) = Submodule.span ℝ (Λ₂ : Set E)) :
    quotientLattice Λ₁ Λ = quotientLattice Λ₂ Λ :=
  congrArg (fun K : Submodule ℝ E ↦
    Λ.map ((Kᗮ.starProjection : E →ₗ[ℝ] E).restrictScalars ℤ)) hsp

private theorem exists_dual_basis_of_discrete (Λ : Submodule ℤ E) [DiscreteTopology Λ] :
    ∃ d : Fin (finrank ℝ (Submodule.span ℝ (Λ : Set E))) → E,
      LinearIndependent ℝ d ∧ Submodule.span ℤ (Set.range d) = spanDual Λ := by
  obtain ⟨b, hb_li, hb_sp⟩ := exists_basis_of_discrete Λ
  let n := finrank ℝ (Submodule.span ℝ (Λ : Set E))
  have hV : Submodule.span ℝ (Λ : Set E) = Submodule.span ℝ (Set.range b) := by
    simpa [Submodule.span_span_of_tower ℤ ℝ] using
      congrArg (fun M : Submodule ℤ E ↦ Submodule.span ℝ (M : Set E)) hb_sp.symm
  let bV : Basis (Fin n) ℝ (Submodule.span ℝ (Λ : Set E)) :=
    (Basis.span hb_li).map (LinearEquiv.ofEq _ _ hV.symm)
  have hbV_coe (i : Fin n) : (bV i : E) = b i := by simp [bV, Basis.span_apply]
  let dV : Fin n → Submodule.span ℝ (Λ : Set E) := fun i ↦
    (InnerProductSpace.toDual ℝ (Submodule.span ℝ (Λ : Set E))).symm
      (bV.dualBasis i).toContinuousLinearMap
  have hd_inner (i j : Fin n) : ⟪(dV i : E), b j⟫ = if i = j then 1 else 0 := by
    rw [← hbV_coe j]
    change ⟪dV i, bV j⟫ = _
    rw [InnerProductSpace.toDual_symm_apply]
    change (bV.dualBasis i) (bV j) = _
    simp [Finsupp.single_apply, eq_comm]
  have hd_li : LinearIndependent ℝ (fun i : Fin n ↦ (dV i : E)) := by
    refine Fintype.linearIndependent_iff.2 fun g hg j ↦ ?_
    have h0 := congrArg (fun u ↦ ⟪u, b j⟫) hg
    simp only [sum_inner, real_inner_smul_left, hd_inner, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, inner_zero_left] at h0
    exact h0
  refine ⟨fun i ↦ (dV i : E), hd_li, le_antisymm (Submodule.span_le.2 ?_) fun y hy ↦ ?_⟩
  · rintro _ ⟨i, rfl⟩
    change (dV i : E) ∈ spanDual Λ
    rw [mem_spanDual]
    refine ⟨(dV i).property, fun x hx ↦ ?_⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 (hb_sp.symm ▸ hx)
    refine ⟨c i, ?_⟩
    simp only [inner_sum, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, hd_inner,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  · rw [mem_spanDual] at hy
    choose z hz using fun j ↦ hy.2 (b j) (hb_sp ▸ Submodule.subset_span ⟨j, rfl⟩)
    have hsum : y = ∑ i, z i • (dV i : E) := by
      have hmem : y - ∑ i, z i • (dV i : E) ∈ Submodule.span ℝ (Λ : Set E) :=
        Submodule.sub_mem _ hy.1 (Submodule.sum_mem _ fun i _ ↦
          Int.cast_smul_eq_zsmul ℝ (z i) (dV i : E) ▸
            Submodule.smul_mem _ (z i : ℝ) (dV i).property)
      have horth (j : Fin n) : ⟪y - ∑ i, z i • (dV i : E), b j⟫ = 0 := by
        rw [inner_sub_left, sum_inner]
        simp only [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, hd_inner, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hz j, sub_self]
      have hmem' : y - ∑ i, z i • (dV i : E) ∈ Submodule.span ℝ (Set.range b) :=
        (SetLike.ext_iff.1 hV _).1 hmem
      obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem'
      refine sub_eq_zero.1 ((inner_self_eq_zero (𝕜 := ℝ)).1 ?_)
      rw [show ⟪y - ∑ i, z i • (dV i : E), y - ∑ i, z i • (dV i : E)⟫ =
            ⟪y - ∑ i, z i • (dV i : E), ∑ j, r j • b j⟫ from congrArg (⟪_, ·⟫) hr.symm,
          inner_sum]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [real_inner_smul_right, horth j, mul_zero]
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The in-span dual lattice `spanDual Λ` is discrete whenever `Λ` is discrete. -/
theorem discreteTopology_spanDual (Λ : Submodule ℤ E) [DiscreteTopology Λ] :
    DiscreteTopology (spanDual Λ) := by
  obtain ⟨d, hd_li, hd_sp⟩ := exists_dual_basis_of_discrete Λ
  exact hd_sp ▸ discreteTopology_span_int hd_li

/-- The real span of `spanDual Λ` equals the real span of `Λ`. -/
theorem span_spanDual (Λ : Submodule ℤ E) [DiscreteTopology Λ] :
    Submodule.span ℝ ((spanDual Λ : Submodule ℤ E) : Set E) = Submodule.span ℝ (Λ : Set E) := by
  obtain ⟨d, hd_li, hd_sp⟩ := exists_dual_basis_of_discrete Λ
  refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 fun _ hy ↦ (mem_spanDual.1 hy).1) ?_
  rw [finrank_span_eq_of_basis hd_li hd_sp]

private theorem spanDual_quotientLattice {Λ₁ Λ : Submodule ℤ E} (hle : Λ₁ ≤ Λ) :
    spanDual (quotientLattice Λ₁ Λ) =
      spanDual Λ ⊓ (Submodule.span ℝ (Λ₁ : Set E))ᗮ.restrictScalars ℤ := by
  ext y
  rw [mem_spanDual, span_quotientLattice hle, Submodule.mem_inf, Submodule.mem_inf, mem_spanDual]
  refine ⟨fun ⟨⟨hyV, hyO⟩, hint⟩ ↦ ⟨⟨hyV, fun x hx ↦ ?_⟩, hyO⟩,
    fun ⟨⟨hyV, hint⟩, hyO⟩ ↦ ⟨⟨hyV, hyO⟩, ?_⟩⟩
  · obtain ⟨n, hn⟩ := hint _ ⟨x, hx, rfl⟩
    exact ⟨n, hn.trans (inner_starProjection_eq_of_mem hyO x)⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨n, hn⟩ := hint x hx
    exact ⟨n, hn.trans (inner_starProjection_eq_of_mem hyO x).symm⟩

private theorem map_starProjection_spanDual_le {Λ₁ Λ : Submodule ℤ E} (hle : Λ₁ ≤ Λ) :
    (spanDual Λ).map
        (((Submodule.span ℝ (Λ₁ : Set E)).starProjection : E →ₗ[ℝ] E).restrictScalars ℤ) ≤
      spanDual Λ₁ := by
  rintro _ ⟨w, hw, rfl⟩
  simp only [SetLike.mem_coe, mem_spanDual] at hw
  rw [mem_spanDual]
  refine ⟨Submodule.starProjection_apply_mem _ _, fun x hx ↦ ?_⟩
  obtain ⟨n, hn⟩ := hw.2 x (hle hx)
  exact ⟨n, hn.trans (starProjection_inner_eq_of_mem (Submodule.subset_span hx) w).symm⟩

end SpanDualHelpers

/-! ### Lemma 3.2: Closure properties of smoothness -/

section SmoothClosure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem isSmooth_bot (ε s : ℝ) : IsSmooth ε s (⊥ : Submodule ℤ E) := by
  intro W hW
  have hbot : W = ⊥ := (Submodule.eq_bot_iff _).2 fun _ hy ↦ by
    simpa using (mem_spanDual.1 (hW hy)).1
  rw [hbot, (spanRank_eq_zero_iff ⊥).2 rfl, pow_zero, gaussianMass,
    tsum_eq_single 0 fun w hw ↦ absurd (Subsingleton.elim w 0) hw]
  simp [gaussianWeight]

private theorem dualSubmodule_intLatticeReal :
    LinearMap.BilinForm.dualSubmodule (innerₗ ℝ) intLatticeReal = intLatticeReal := by
  ext y
  rw [LinearMap.BilinForm.mem_dualSubmodule, mem_intLatticeReal_iff]
  refine ⟨fun hy ↦ ?_, fun ⟨m, hm⟩ x hx ↦ ?_⟩
  · obtain ⟨n, hn⟩ := Submodule.mem_one.1 (hy 1 ((mem_intLatticeReal_iff 1).2 ⟨1, by simp⟩))
    exact ⟨n, by simpa using hn⟩
  · obtain ⟨n, rfl⟩ := (mem_intLatticeReal_iff x).1 hx
    exact Submodule.mem_one.2 ⟨m * n, by simp [← hm, mul_comm]⟩

omit [FiniteDimensional ℝ E] in
/-- Paper 2, Lemma 3.2 (rank one): a line `ℤ ∙ x` (`x ≠ 0`) is `s`-smooth iff
`η_ε(ℤ) · ‖x‖ ≤ s`. -/
theorem isSmooth_span_singleton_iff {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) {x : E} (hx : x ≠ 0) :
    IsSmooth ε s (Submodule.span ℤ {x}) ↔
      smoothingParameter intLatticeReal ε * ‖x‖ ≤ s := by
  refine ⟨fun hS ↦ ?_, isSmooth_span_singleton hε hx⟩
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  let y : E := (‖x‖ ^ 2)⁻¹ • x
  have hy0 : y ≠ 0 := smul_ne_zero (inv_ne_zero (pow_ne_zero 2 hxpos.ne')) hx
  let W : Submodule ℤ E := Submodule.span ℤ {y}
  have hinner_k (k : ℤ) : ⟪k • y, x⟫ = (k : ℝ) := by
    rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    field_simp [hxpos.ne']
  have hW_le : W ≤ spanDual (Submodule.span ℤ {x}) := by
    rw [Submodule.span_singleton_le_iff_mem, mem_spanDual]
    refine ⟨Submodule.smul_mem _ _ (Submodule.subset_span (Submodule.mem_span_singleton_self x)),
      fun u hu ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.1 hu
    refine ⟨k, ?_⟩
    rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right]
    simpa [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left] using (hinner_k k).symm
  have hWrk : spanRank W = 1 := by
    rw [spanRank, Submodule.span_span_of_tower ℤ ℝ, finrank_span_singleton hy0]
  have hmass_le : gaussianMass W (1 / s) 0 ≤ 1 + ε := by simpa [hWrk] using hS W hW_le
  let e : intLatticeReal ≃ W := {
    toFun := fun k ↦ ⟨⌊(k : ℝ)⌋ • y, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self y)⟩
    invFun := fun w ↦ ⟨⟪(w : E), x⟫, by
      obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.1 w.property
      exact (mem_intLatticeReal_iff _).2 ⟨k, (hk ▸ hinner_k k).symm⟩⟩
    left_inv := fun k ↦ Subtype.ext <| by
      obtain ⟨m, hm⟩ := (mem_intLatticeReal_iff (k : ℝ)).1 k.property
      simpa [← hm] using hinner_k m
    right_inv := fun w ↦ Subtype.ext <| by
      obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.1 w.property
      simp [← hk, hinner_k]
  }
  have hmass_eq : gaussianMass intLatticeReal (1 / (s / ‖x‖)) 0 = gaussianMass W (1 / s) 0 := by
    rw [gaussianMass, gaussianMass, ← e.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    obtain ⟨m, hm⟩ := (mem_intLatticeReal_iff (k : ℝ)).1 k.property
    simp only [e, Equiv.coe_fn_mk, sub_zero, gaussianWeight, ← hm, Int.floor_intCast,
      ← Int.cast_smul_eq_zsmul ℝ, y, norm_smul, Real.norm_eq_abs, abs_inv, abs_pow, abs_norm]
    exact congrArg Real.exp (by field_simp [hxpos.ne'])
  have hle : smoothingParameter intLatticeReal ε ≤ s / ‖x‖ := by
    rw [smoothingParameter_le_iff intLatticeReal (div_pos hs hxpos) hε,
      dualSubmodule_intLatticeReal]
    linarith
  exact (le_div_iff₀ hxpos).1 hle

/-- Paper 2, Lemma 3.2 (linear images): if `Λ` is `s`-smooth, `‖A x‖ ≤ μ · ‖x‖` on `span ℝ Λ`,
and `A(Λ) ≤ Λ'` spans `Λ'`, then `Λ'` is `(μ · s)`-smooth. -/
theorem IsSmooth.of_linearImage {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] {ε s μ : ℝ} (hs : 0 < s) (hμ : 0 < μ)
    {Λ : Submodule ℤ E} [DiscreteTopology Λ] (hΛ : IsSmooth ε s Λ)
    {A : E →ₗ[ℝ] E'} (hA : ∀ x ∈ Submodule.span ℝ (Λ : Set E), ‖A x‖ ≤ μ * ‖x‖)
    {Λ' : Submodule ℤ E'} [DiscreteTopology Λ']
    (hle : Λ.map (A.restrictScalars ℤ) ≤ Λ')
    (hspan : ∀ y ∈ Λ', y ∈ Submodule.span ℝ
      ((Λ.map (A.restrictScalars ℤ) : Submodule ℤ E') : Set E')) :
    IsSmooth ε (μ * s) Λ' := by
  set V := Submodule.span ℝ (Λ : Set E)
  set A' : E' →ₗ[ℝ] E := (V.starProjection : E →ₗ[ℝ] E).comp (LinearMap.adjoint A)
  have hadj (w : E') {x : E} (hx : x ∈ V) : ⟪A' w, x⟫ = ⟪w, A x⟫ := by
    change ⟪V.starProjection (LinearMap.adjoint A w), x⟫ = ⟪w, A x⟫
    rw [starProjection_inner_eq_of_mem hx, LinearMap.adjoint_inner_left]
  have hinto : (spanDual Λ').map (A'.restrictScalars ℤ) ≤ spanDual Λ := by
    rintro _ ⟨w, hw, rfl⟩
    simp only [SetLike.mem_coe, mem_spanDual] at hw
    rw [mem_spanDual]
    exact ⟨Submodule.starProjection_apply_mem _ _,
      fun x hx ↦ hadj w (Submodule.subset_span hx) ▸ hw.2 (A x) (hle ⟨x, hx, rfl⟩)⟩
  have hdisj : Disjoint (Submodule.span ℝ (Λ' : Set E')) (LinearMap.ker A') := by
    refine Submodule.disjoint_def.2 fun w hw hker ↦ ?_
    obtain ⟨v, hv, rfl⟩ := (span_map_restrictScalars A Λ ▸ Submodule.span_le.2 hspan hw :
      w ∈ V.map A)
    rw [← inner_self_eq_zero (𝕜 := ℝ), ← hadj (A v) hv, show A' (A v) = 0 from hker,
      inner_zero_left]
  have hnorm (w : E') : ‖A' w‖ ≤ μ * ‖w‖ := by
    by_cases h0 : A' w = 0
    · rw [h0, norm_zero]
      positivity
    have hmem : A' w ∈ V := Submodule.starProjection_apply_mem _ _
    have hsq : ‖A' w‖ * ‖A' w‖ ≤ μ * ‖w‖ * ‖A' w‖ := calc
      ‖A' w‖ * ‖A' w‖ = ⟪w, A (A' w)⟫ := by rw [← hadj w hmem, ← sq, real_inner_self_eq_norm_sq]
      _ ≤ ‖w‖ * (μ * ‖A' w‖) := (real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hA _ hmem) (norm_nonneg _))
      _ = μ * ‖w‖ * ‖A' w‖ := by ring
    exact le_of_mul_le_mul_right hsq (norm_pos_iff.2 h0)
  have : DiscreteTopology (spanDual Λ) := discreteTopology_spanDual Λ
  have : DiscreteTopology (spanDual Λ') := discreteTopology_spanDual Λ'
  intro W hW
  have : DiscreteTopology W := DiscreteTopology.of_subset inferInstance hW
  let W' : Submodule ℤ E := W.map (A'.restrictScalars ℤ)
  have hW'_le : W' ≤ spanDual Λ := (Submodule.map_mono hW).trans hinto
  have : DiscreteTopology W' := DiscreteTopology.of_subset inferInstance hW'_le
  have hinj_span : Function.Injective (A'.domRestrict (Submodule.span ℝ (W : Set E'))) :=
    fun x y hxy ↦ Subtype.ext (sub_eq_zero.1 (Submodule.disjoint_def.1
      (hdisj.mono_left ((Submodule.span_mono (show (W : Set E') ⊆ _ from hW)).trans
        (span_spanDual Λ').le)) _ (Submodule.sub_mem _ x.property y.property)
      (LinearMap.mem_ker.2 ((map_sub A' x.val y.val).trans (sub_eq_zero.2 hxy)))))
  have hrk : spanRank W' = spanRank W := by
    rw [spanRank, spanRank, span_map_restrictScalars, ← LinearMap.range_domRestrict]
    exact (LinearEquiv.ofInjective (A'.domRestrict _) hinj_span).finrank_eq.symm
  have hmass : gaussianMass W (1 / (μ * s)) 0 ≤ gaussianMass W' (1 / s) 0 := by
    refine Summable.tsum_le_tsum_of_inj (fun w : W ↦ ⟨A' w, ⟨w, w.property, rfl⟩⟩)
      (fun w₁ w₂ h ↦ Subtype.ext <| congrArg (Subtype.val : Submodule.span ℝ (W : Set E') → E')
        (hinj_span (a₁ := ⟨w₁, Submodule.subset_span w₁.property⟩)
          (a₂ := ⟨w₂, Submodule.subset_span w₂.property⟩) (congrArg (Subtype.val : W' → E) h)))
      (fun _ _ ↦ (gaussianWeight_pos _ _).le) (fun w ↦ ?_)
      (summable_gaussianWeight W _ (by positivity) 0)
      (summable_gaussianWeight W' _ (by positivity) 0)
    simp only [sub_zero, gaussianWeight]
    refine Real.exp_le_exp.2 ?_
    have hsq : ‖A' (w : E')‖ ^ 2 ≤ μ ^ 2 * ‖(w : E')‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hnorm w) 2
    rw [div_pow, div_pow, one_pow, one_div, one_div, div_inv_eq_mul, div_inv_eq_mul, mul_pow]
    linarith [mul_le_mul_of_nonneg_left hsq (show 0 ≤ Real.pi * s ^ 2 by positivity)]
  exact hmass.trans (hrk ▸ hΛ W' hW'_le)

/-- Projection fiber bound for Gaussian mass: `ρ_t(W) ≤ ρ_t(π_K W) · ρ_t(W ∩ Kᗮ)`. -/
theorem gaussianMass_le_mul_starProjection {W : Submodule ℤ E} [DiscreteTopology W]
    {t : ℝ} (ht : 0 < t) (K : Submodule ℝ E)
    [hQ : DiscreteTopology (W.map ((K.starProjection : E →ₗ[ℝ] E).restrictScalars ℤ))] :
    gaussianMass W t 0 ≤
      gaussianMass (W.map ((K.starProjection : E →ₗ[ℝ] E).restrictScalars ℤ)) t 0 *
        gaussianMass (W ⊓ Kᗮ.restrictScalars ℤ) t 0 := by
  have hker (x : E) : (K.starProjection : E →ₗ[ℝ] E) x = 0 ↔ x ∈ Kᗮ :=
    Submodule.starProjection_apply_eq_zero_iff K
  have hsub (y : E) : y - (K.starProjection : E →ₗ[ℝ] E) y ∈ Kᗮ :=
    K.sub_starProjection_mem_orthogonal y
  have horth_K (x y : E) (hy : y ∈ Kᗮ) : ⟪(K.starProjection : E →ₗ[ℝ] E) x, y⟫ = 0 :=
    (Submodule.mem_orthogonal K _).1 hy _ (Submodule.starProjection_apply_mem K x)
  generalize (K.starProjection : E →ₗ[ℝ] E) = π at hQ hker hsub horth_K ⊢
  let Q : Submodule ℤ E := W.map (π.restrictScalars ℤ)
  let W₀ : Submodule ℤ E := W ⊓ Kᗮ.restrictScalars ℤ
  have : DiscreteTopology W₀ := DiscreteTopology.of_subset inferInstance inf_le_left
  choose σ hσW hσproj using fun q : Q ↦ q.property
  let e : Q × W₀ ≃ W := {
    toFun := fun ⟨q, w₀⟩ ↦ ⟨σ q + w₀.val, W.add_mem (hσW q) w₀.property.1⟩
    invFun := fun w ↦
      let q : Q := ⟨π w.val, ⟨w.val, w.property, rfl⟩⟩
      ⟨q, ⟨w.val - σ q, W.sub_mem w.property (hσW q),
        (hker _).1 (by rw [map_sub, show π (σ q) = (q : E) from hσproj q, sub_self])⟩⟩
    left_inv := fun ⟨q, w₀⟩ ↦ by
      have hq : (⟨π (σ q + w₀.val), ⟨σ q + w₀.val, W.add_mem (hσW q) w₀.property.1, rfl⟩⟩ : Q) =
          q := Subtype.ext (by
        change π (σ q + w₀.val) = (q : E)
        rw [map_add, show π (σ q) = (q : E) from hσproj q, (hker _).2 w₀.property.2, add_zero])
      refine Prod.ext hq (Subtype.ext ?_)
      change σ q + w₀.val - σ _ = w₀.val
      rw [hq]
      exact add_sub_cancel_left (σ q) w₀.val
    right_inv := fun w ↦ Subtype.ext (add_sub_cancel _ _)
  }
  have hsplit (p : Q × W₀) : gaussianWeight t ((e p : E) - 0) =
      gaussianWeight t (p.1 : E) * gaussianWeight t ((p.2 : E) - ((p.1 : E) - σ p.1)) := by
    have horth : ⟪(p.1 : E), (p.2 : E) - ((p.1 : E) - σ p.1)⟫ = 0 := by
      rw [← show π (σ p.1) = (p.1 : E) from hσproj p.1,
        show (p.2 : E) - (π (σ p.1) - σ p.1) = (p.2 : E) + (σ p.1 - π (σ p.1)) by abel]
      exact horth_K _ _ (Kᗮ.add_mem p.2.property.2 (hsub (σ p.1)))
    have hnorm : ‖(e p : E)‖ ^ 2 = ‖(p.1 : E)‖ ^ 2 + ‖(p.2 : E) - ((p.1 : E) - σ p.1)‖ ^ 2 := by
      rw [show (e p : E) = (p.1 : E) + ((p.2 : E) - ((p.1 : E) - σ p.1)) from
        show σ p.1 + (p.2 : E) = _ by abel, norm_add_sq_real, horth]
      ring
    simp only [sub_zero, gaussianWeight, hnorm, ← Real.exp_add]
    exact congrArg Real.exp (by ring)
  let F : Q → W₀ → ℝ := fun q w₀ ↦
    gaussianWeight t (q : E) * gaussianWeight t ((w₀ : E) - ((q : E) - σ q))
  have hsum_prod : Summable (Function.uncurry F) :=
    (e.summable_iff.2 (summable_gaussianWeight W t ht 0)).congr hsplit
  have hsumQ : Summable fun q : Q ↦ gaussianWeight t (q : E) :=
    by simpa only [sub_zero] using summable_gaussianWeight Q t ht 0
  have hle_pt (q : Q) := mul_le_mul_of_nonneg_left
    (gaussianMass_le_gaussianMass_zero W₀ t ht ((q : E) - σ q)) (gaussianWeight_pos t (q : E)).le
  calc gaussianMass W t 0
      = ∑' p : Q × W₀, Function.uncurry F p :=
        ((e.tsum_eq (fun w : W ↦ gaussianWeight t ((w : E) - 0))).symm).trans (tsum_congr hsplit)
    _ = ∑' q : Q, gaussianWeight t (q : E) * gaussianMass W₀ t ((q : E) - σ q) :=
        hsum_prod.tsum_prod.trans (tsum_congr fun q ↦ tsum_mul_left (a := gaussianWeight t (q : E)))
    _ ≤ ∑' q : Q, gaussianWeight t (q : E) * gaussianMass W₀ t 0 :=
        Summable.tsum_le_tsum hle_pt (Summable.of_nonneg_of_le (fun _ ↦
          mul_nonneg (gaussianWeight_pos _ _).le (tsum_nonneg fun _ ↦ (gaussianWeight_pos _ _).le))
          hle_pt (hsumQ.mul_right _)) (hsumQ.mul_right _)
    _ = gaussianMass Q t 0 * gaussianMass W₀ t 0 := by
        rw [tsum_mul_right, show (∑' q : Q, gaussianWeight t (q : E)) = gaussianMass Q t 0 from
          tsum_congr fun _ ↦ by rw [sub_zero]]

/-- Paper 2, Lemma 3.2 (extensions): if `Λ₁ ≤ Λ` is saturated and both `Λ₁` and `Λ / Λ₁` are
`s`-smooth, then `Λ` is `s`-smooth. -/
theorem IsSmooth.extend {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) {Λ₁ Λ : Submodule ℤ E}
    [DiscreteTopology Λ] (hsat : IsSaturated Λ₁ Λ)
    (hΛ₁ : IsSmooth ε s Λ₁) (hq : IsSmooth ε s (quotientLattice Λ₁ Λ)) :
    IsSmooth ε s Λ := by
  have : DiscreteTopology (spanDual Λ) := discreteTopology_spanDual Λ
  have : DiscreteTopology Λ₁ := DiscreteTopology.of_subset inferInstance hsat.1
  have : DiscreteTopology (spanDual Λ₁) := discreteTopology_spanDual Λ₁
  set V₁ := Submodule.span ℝ (Λ₁ : Set E)
  intro W hW
  have : DiscreteTopology W := DiscreteTopology.of_subset inferInstance hW
  let Q := W.map ((V₁.starProjection : E →ₗ[ℝ] E).restrictScalars ℤ)
  let W₀ := W ⊓ V₁ᗮ.restrictScalars ℤ
  have hQ_le : Q ≤ spanDual Λ₁ :=
    (Submodule.map_mono hW).trans (map_starProjection_spanDual_le hsat.1)
  have hW₀_le : W₀ ≤ spanDual (quotientLattice Λ₁ Λ) :=
    spanDual_quotientLattice hsat.1 ▸ inf_le_inf_right _ hW
  have : DiscreteTopology Q := DiscreteTopology.of_subset inferInstance hQ_le
  have hrk : spanRank Q + spanRank W₀ ≤ spanRank W := by
    let SW := Submodule.span ℝ (W : Set E)
    let f : SW →ₗ[ℝ] E := (V₁.starProjection : E →ₗ[ℝ] E).comp SW.subtype
    have hrange : LinearMap.range f = Submodule.span ℝ ((Q : Submodule ℤ E) : Set E) := by
      rw [span_map_restrictScalars]
      ext x
      simp [f, SW, Submodule.mem_map]
    have hker : finrank ℝ (Submodule.span ℝ ((W₀ : Submodule ℤ E) : Set E)) ≤
        finrank ℝ (LinearMap.ker f) := by
      have hle : Submodule.span ℝ ((W₀ : Submodule ℤ E) : Set E) ≤
          (LinearMap.ker f).map SW.subtype := Submodule.span_le.2 fun x (hx : x ∈ W ∧ x ∈ V₁ᗮ) ↦
        ⟨⟨x, Submodule.subset_span hx.1⟩,
          (Submodule.starProjection_apply_eq_zero_iff V₁).2 hx.2, rfl⟩
      exact (Submodule.finrank_mono hle).trans_eq
        (LinearEquiv.finrank_eq ((LinearMap.ker f).equivMapOfInjective SW.subtype
          SW.injective_subtype).symm)
    have hnull := LinearMap.finrank_range_add_finrank_ker f
    rw [hrange] at hnull
    change finrank ℝ (Submodule.span ℝ ((Q : Submodule ℤ E) : Set E)) +
      finrank ℝ (Submodule.span ℝ ((W₀ : Submodule ℤ E) : Set E)) ≤ finrank ℝ SW
    omega
  calc gaussianMass W (1 / s) 0
      ≤ gaussianMass Q (1 / s) 0 * gaussianMass W₀ (1 / s) 0 :=
        gaussianMass_le_mul_starProjection (W := W) (one_div_pos.2 hs) V₁
    _ ≤ (1 + ε) ^ spanRank Q * (1 + ε) ^ spanRank W₀ :=
        mul_le_mul (hΛ₁ Q hQ_le) (hq W₀ hW₀_le) (tsum_nonneg fun _ ↦ (gaussianWeight_pos _ _).le)
          (by positivity)
    _ = (1 + ε) ^ (spanRank Q + spanRank W₀) := (pow_add _ _ _).symm
    _ ≤ (1 + ε) ^ spanRank W := pow_le_pow_right₀ (by linarith) hrk

/-- Equal-rank superlattices inherit smoothness. -/
theorem IsSmooth.of_spanRank_eq {ε s : ℝ} (hs : 0 < s) {Λ Λ₂ : Submodule ℤ E}
    [DiscreteTopology Λ₂] (hΛ : IsSmooth ε s Λ) (hle : Λ ≤ Λ₂)
    (hrk : spanRank Λ = spanRank Λ₂) : IsSmooth ε s Λ₂ := by
  have : DiscreteTopology Λ := DiscreteTopology.of_subset inferInstance hle
  have hsp : Submodule.span ℝ (Λ : Set E) = Submodule.span ℝ (Λ₂ : Set E) :=
    Submodule.eq_of_le_of_finrank_le (Submodule.span_mono (show (Λ : Set E) ⊆ Λ₂ from hle)) hrk.ge
  simpa using hΛ.of_linearImage (A := LinearMap.id) hs one_pos (fun _ _ ↦ by simp)
    (Λ' := Λ₂) (by simpa using hle) fun y hy ↦ by simpa [hsp] using Submodule.subset_span hy

/-- Smoothness is monotone in the width `s`. -/
theorem IsSmooth.mono {ε s s' : ℝ} (hs : 0 < s) {Λ : Submodule ℤ E} [DiscreteTopology Λ]
    (hΛ : IsSmooth ε s Λ) (hle : s ≤ s') : IsSmooth ε s' Λ := by
  have h := hΛ.of_linearImage (A := LinearMap.id) (μ := s' / s) hs (div_pos (hs.trans_le hle) hs)
    (fun x _ ↦ le_mul_of_one_le_left (norm_nonneg _) ((one_le_div hs).2 hle))
    (Λ' := Λ) (by simp) fun y hy ↦ by simpa using Submodule.subset_span hy
  rwa [div_mul_cancel₀ _ hs.ne'] at h

/-- Paper 2, Lemma 3.2 (b): the sum `Λ₁ ⊔ Λ₂` of two `s`-smooth sublattices of a discrete lattice
is `s`-smooth. -/
theorem IsSmooth.sup {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) {Λ Λ₁ Λ₂ : Submodule ℤ E}
    [DiscreteTopology Λ] (h₁ : Λ₁ ≤ Λ) (h₂ : Λ₂ ≤ Λ)
    (hs₁ : IsSmooth ε s Λ₁) (hs₂ : IsSmooth ε s Λ₂) : IsSmooth ε s (Λ₁ ⊔ Λ₂) := by
  have : DiscreteTopology (Λ₁ ⊔ Λ₂ : Submodule ℤ E) :=
    DiscreteTopology.of_subset inferInstance (sup_le h₁ h₂)
  have : DiscreteTopology Λ₂ := DiscreteTopology.of_subset inferInstance h₂
  let M := (Λ₁ ⊔ Λ₂) ⊓ (Submodule.span ℝ (Λ₁ : Set E)).restrictScalars ℤ
  have hsat : IsSaturated M (Λ₁ ⊔ Λ₂) := isSaturated_inf _ _
  have hM_smooth : IsSmooth ε s M := by
    have : DiscreteTopology M := DiscreteTopology.of_subset inferInstance hsat.1
    exact hs₁.of_spanRank_eq hs (le_inf le_sup_left fun _ hx ↦ Submodule.subset_span hx)
      (by rw [spanRank, spanRank, span_saturate le_sup_left])
  have hquot_eq : quotientLattice M (Λ₁ ⊔ Λ₂) = quotientLattice Λ₁ Λ₂ := by
    rw [quotientLattice_congr_left (span_saturate le_sup_left)]
    unfold quotientLattice
    rw [Submodule.map_sup]
    have hzero : Λ₁.map
        (((Submodule.span ℝ (Λ₁ : Set E))ᗮ.starProjection : E →ₗ[ℝ] E).restrictScalars ℤ) = ⊥ :=
      (Submodule.eq_bot_iff _).2 <| by
        rintro _ ⟨x, hx, rfl⟩
        exact starProjection_orth_apply_eq_zero (Submodule.subset_span hx)
    rw [hzero, bot_sup_eq]
  refine hM_smooth.extend hε hs hsat ?_
  have : DiscreteTopology (quotientLattice Λ₁ Λ₂) :=
    hquot_eq ▸ discreteTopology_quotientLattice hsat.1
  rw [hquot_eq]
  simpa using hs₂.of_linearImage hs one_pos
    (A := ((Submodule.span ℝ (Λ₁ : Set E))ᗮ.starProjection : E →ₗ[ℝ] E))
    (fun x _ ↦ by simpa using (Submodule.span ℝ (Λ₁ : Set E))ᗮ.norm_starProjection_apply_le x)
    (Λ' := quotientLattice Λ₁ Λ₂) le_rfl fun _ hy ↦ Submodule.subset_span hy

/-- Paper 2, Lemma 3.2 (right continuity): if `Λ` is `s'`-smooth for all `s' > s > 0`, then `Λ` is
`s`-smooth. -/
theorem IsSmooth.of_forall_gt {ε s : ℝ} (hs : 0 < s) {Λ : Submodule ℤ E} [DiscreteTopology Λ]
    (hΛ : ∀ s' > s, IsSmooth ε s' Λ) : IsSmooth ε s Λ := by
  have : DiscreteTopology (spanDual Λ) := discreteTopology_spanDual Λ
  intro W hW
  have : DiscreteTopology W := DiscreteTopology.of_subset inferInstance hW
  have hsum := summable_gaussianWeight W (1 / s) (one_div_pos.2 hs) 0
  have hlim : Tendsto (fun s' : ℝ ↦ gaussianMass W (1 / s') 0)
      (𝓝[>] s) (𝓝 (gaussianMass W (1 / s) 0)) := by
    unfold gaussianMass
    refine tendsto_tsum_of_dominated_convergence hsum (fun w ↦ ?_) ?_
    · have hc : ContinuousAt (fun t : ℝ ↦ gaussianWeight (1 / t) ((w : E) - 0)) s := by
        simp only [sub_zero, gaussianWeight, one_div, inv_pow, div_inv_eq_mul]
        fun_prop
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s' hs' w
      rw [Real.norm_of_nonneg (gaussianWeight_pos _ _).le]
      simp only [sub_zero, gaussianWeight, one_div, inv_pow, div_inv_eq_mul]
      exact Real.exp_le_exp.2 (by
        have hsq : s ^ 2 ≤ s' ^ 2 := pow_le_pow_left₀ hs.le (le_of_lt hs') 2
        have hmul : Real.pi * ‖(w : E)‖ ^ 2 * s ^ 2 ≤ Real.pi * ‖(w : E)‖ ^ 2 * s' ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        linarith)
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with s' hs' using hΛ s' hs' W hW

/-- Paper 2, Lemma 3.2 (c): if `b : Fin k → E` is a `ℤ`-basis of `Λ` and `η_ε(ℤ) · ‖b*ᵢ‖ ≤ s` for
all `i`, then `Λ` is `s`-smooth. -/
theorem IsSmooth.of_basis_gramSchmidt {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) {k : ℕ} {b : Fin k → E}
    (hli : LinearIndependent ℝ b)
    (hgs : ∀ i, smoothingParameter intLatticeReal ε * ‖gramSchmidt ℝ b i‖ ≤ s) :
    IsSmooth ε s (Submodule.span ℤ (Set.range b)) := by
  induction k with
  | zero => simpa using isSmooth_bot (E := E) ε s
  | succ k ih =>
    have : DiscreteTopology (Submodule.span ℤ (Set.range b)) := discreteTopology_span_int hli
    let Λ := Submodule.span ℤ (Set.range b)
    let b' : Fin k → E := b ∘ Fin.castSucc
    let Λ₁ := Submodule.span ℤ (Set.range b')
    have hli' : LinearIndependent ℝ b' := hli.comp _ (Fin.castSucc_injective k)
    have hsat : IsSaturated Λ₁ Λ := by
      refine ⟨Submodule.span_mono (Set.range_comp_subset_range _ _), fun x hx hxspan ↦ ?_⟩
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hx
      obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
        (Submodule.span_span_of_tower ℤ ℝ (Set.range b') ▸ hxspan)
      have hcomb : ∑ i : Fin (k + 1), ((c i : ℝ) - Fin.lastCases 0 r i) • b i = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib, Int.cast_smul_eq_zsmul, Fin.sum_univ_castSucc,
          Fin.lastCases_last, Fin.lastCases_castSucc, zero_smul, add_zero]
        rw [show (∑ i : Fin k, r i • b i.castSucc) = ∑ i : Fin (k + 1), c i • b i from hr,
          Fin.sum_univ_castSucc (f := fun i ↦ c i • b i), sub_self]
      have hcl : c (Fin.last k) = 0 := by
        simpa using Fintype.linearIndependent_iff.1 hli _ hcomb (Fin.last k)
      rw [Fin.sum_univ_castSucc, hcl, zero_smul, add_zero]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hgs_cast (i : Fin k) : gramSchmidt ℝ b' i = gramSchmidt ℝ b i.castSucc :=
      gramSchmidt_comp b Fin.strictMono_castSucc (by
        rintro a c hac ⟨l, rfl⟩
        exact ⟨⟨c, lt_of_le_of_lt hac l.isLt⟩, rfl⟩) i
    have hΛ₁ : IsSmooth ε s Λ₁ := ih hli' fun i ↦ hgs_cast i ▸ hgs i.castSucc
    have hquot : quotientLattice Λ₁ Λ = Submodule.span ℤ {gramSchmidt ℝ b (Fin.last k)} := by
      have hV₁ : Submodule.span ℝ (Λ₁ : Set E) = Submodule.span ℝ (b '' Set.Iio (Fin.last k)) := by
        rw [Submodule.span_span_of_tower ℤ ℝ, Set.range_comp]
        exact congrArg (Submodule.span ℝ) (congrArg (b '' ·) (Set.ext fun j ↦
          Fin.lastCases (by simp) (fun i ↦ by simp [Fin.castSucc_lt_last]) j))
      have hproj_last : (Submodule.span ℝ (Λ₁ : Set E))ᗮ.starProjection (b (Fin.last k)) =
          gramSchmidt ℝ b (Fin.last k) := by
        refine eq_gramSchmidt_of_sub_mem_of_mem_orthogonal ?_
          (hV₁ ▸ Submodule.starProjection_apply_mem _ _)
        rw [← hV₁]
        have hsum := Submodule.starProjection_add_starProjection_orthogonal
          (K := Submodule.span ℝ (Λ₁ : Set E)) (b (Fin.last k))
        rw [eq_sub_of_add_eq' hsum, sub_right_comm, sub_self, zero_sub]
        exact Submodule.neg_mem _ (Submodule.starProjection_apply_mem _ _)
      refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).2
        ⟨b (Fin.last k), Submodule.subset_span ⟨Fin.last k, rfl⟩, hproj_last⟩)
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hx
      change (Submodule.span ℝ (Λ₁ : Set E))ᗮ.starProjection (∑ i, c i • b i) ∈ _
      rw [Fin.sum_univ_castSucc, map_add, map_sum, Finset.sum_eq_zero (fun i _ ↦ by
        rw [map_zsmul, starProjection_orth_apply_eq_zero
          (Submodule.subset_span (Submodule.subset_span ⟨i, rfl⟩ : b i.castSucc ∈ Λ₁)), smul_zero]),
        zero_add, map_zsmul, hproj_last]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    exact hΛ₁.extend hε hs hsat (hquot ▸
      isSmooth_span_singleton hε (gramSchmidt_ne_zero (Fin.last k) hli) (hgs (Fin.last k)))

end SmoothClosure

/-! ### Proposition 3.3, Lemma 3.7, and Lemma 3.10 -/

section FiltrationProps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem smoothTerm_spec {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) {X : Submodule ℤ E}
    [DiscreteTopology X] :
    IsGreatest {Λ | Λ ≤ X ∧ IsSmooth ε s Λ} (smoothTerm ε X s) ∧
      IsSaturated (smoothTerm ε X s) X := by
  set S : Set (Submodule ℤ E) := {Λ | Λ ≤ X ∧ IsSmooth ε s Λ}
  have hbdd : BddAbove (spanRank '' S) :=
    ⟨spanRank X, Set.forall_mem_image.2 fun _ hΛ ↦
      Submodule.finrank_mono (Submodule.span_mono (show (_ : Set E) ⊆ X from hΛ.1))⟩
  have hne : (spanRank '' S).Nonempty := ⟨0, ⊥, ⟨bot_le, isSmooth_bot ε s⟩, by simp [spanRank]⟩
  obtain ⟨Λ₀, ⟨hΛ₀_le, hΛ₀_sm⟩, hmax⟩ := Nat.sSup_mem hne hbdd
  let M := X ⊓ (Submodule.span ℝ (Λ₀ : Set E)).restrictScalars ℤ
  have hsat : IsSaturated M X := isSaturated_inf X _
  have : DiscreteTopology M := DiscreteTopology.of_subset inferInstance hsat.1
  have hM_sm : IsSmooth ε s M := hΛ₀_sm.of_spanRank_eq hs
    (le_inf hΛ₀_le fun _ hx ↦ Submodule.subset_span hx)
    (by rw [spanRank, spanRank, span_saturate hΛ₀_le])
  have hgreat : IsGreatest S M := by
    refine ⟨⟨hsat.1, hM_sm⟩, fun Λ' ⟨hΛ'_le, hΛ'_sm⟩ x hx ↦ ?_⟩
    have hrk : spanRank (Λ₀ ⊔ Λ') ≤ spanRank Λ₀ :=
      hmax ▸ le_csSup hbdd ⟨Λ₀ ⊔ Λ',
        ⟨sup_le hΛ₀_le hΛ'_le, hΛ₀_sm.sup hε hs hΛ₀_le hΛ'_le hΛ'_sm⟩, rfl⟩
    have hsp : Submodule.span ℝ (Λ₀ : Set E) =
        Submodule.span ℝ ((Λ₀ ⊔ Λ' : Submodule ℤ E) : Set E) :=
      Submodule.eq_of_le_of_finrank_le
        (Submodule.span_mono (SetLike.coe_subset_coe.2 le_sup_left)) hrk
    exact ⟨hΛ'_le hx, hsp.ge (Submodule.subset_span (Submodule.mem_sup_right hx))⟩
  have heq : smoothTerm ε X s = M := hgreat.isLUB.sSup_eq
  exact ⟨heq ▸ hgreat, heq ▸ hsat⟩

theorem isGreatest_smoothTerm {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) {X : Submodule ℤ E}
    [DiscreteTopology X] :
    IsGreatest {Λ | Λ ≤ X ∧ IsSmooth ε s Λ} (smoothTerm ε X s) :=
  (smoothTerm_spec hε hs).1

theorem isSmooth_smoothTerm {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) {X : Submodule ℤ E}
    [DiscreteTopology X] : IsSmooth ε s (smoothTerm ε X s) :=
  (smoothTerm_spec hε hs).1.1.2

theorem isSaturated_smoothTerm {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) {X : Submodule ℤ E}
    [DiscreteTopology X] : IsSaturated (smoothTerm ε X s) X :=
  (smoothTerm_spec hε hs).2

theorem smoothTerm_mono {ε s s' : ℝ} (hε : 0 < ε) (hs : 0 < s) {X : Submodule ℤ E}
    [DiscreteTopology X] (hle : s ≤ s') : smoothTerm ε X s ≤ smoothTerm ε X s' := by
  have : DiscreteTopology (smoothTerm ε X s) :=
    DiscreteTopology.of_subset inferInstance (smoothTerm_le ε X s)
  exact le_smoothTerm (smoothTerm_le ε X s) ((isSmooth_smoothTerm hε hs).mono hs hle)

theorem smoothTerm_eq_of_spanRank_le {ε s s' : ℝ} (hε : 0 < ε) (hs : 0 < s) {X : Submodule ℤ E}
    [DiscreteTopology X] (hle : s ≤ s')
    (hrk : spanRank (smoothTerm ε X s') ≤ spanRank (smoothTerm ε X s)) :
    smoothTerm ε X s' = smoothTerm ε X s :=
  (((isSaturated_smoothTerm hε hs).of_le (smoothTerm_mono hε hs hle)
    (smoothTerm_le ε X s')).eq_of_finrank_span_le hrk).symm

/-- Paper 2, Proposition 3.3 (c): every dual vector `w ∈ spanDual X` of norm `< η_ε(ℤ) / s` is
orthogonal to `smoothTerm ε X s`. -/
theorem inner_eq_zero_of_mem_smoothTerm {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) {X : Submodule ℤ E}
    [DiscreteTopology X] {w : E} (hw : w ∈ spanDual X)
    (hlt : ‖w‖ < smoothingParameter intLatticeReal ε / s) :
    ∀ y ∈ smoothTerm ε X s, ⟪w, y⟫ = 0 := by
  intro y hy
  by_contra hne
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 fun h0 ↦ hne (by simp [h0])
  have : DiscreteTopology (smoothTerm ε X s) :=
    DiscreteTopology.of_subset inferInstance (smoothTerm_le ε X s)
  let G : Submodule ℤ ℝ := (smoothTerm ε X s).map ((innerₗ E w).restrictScalars ℤ)
  have hG_le : G ≤ intLatticeReal := by
    rintro _ ⟨u, hu, rfl⟩
    exact (mem_intLatticeReal_iff _).2 ((mem_spanDual.1 hw).2 u (smoothTerm_le ε X s hu))
  obtain ⟨m, hm⟩ := (IsPrincipalIdealRing.principal (G.comap (Algebra.linearMap ℤ ℝ))).principal
  have hG_eq : G = Submodule.span ℤ {(m : ℝ)} := by
    have hle_rng : G ≤ LinearMap.range (Algebra.linearMap ℤ ℝ) :=
      hG_le.trans fun r hr ↦ (mem_intLatticeReal_iff r).1 hr
    rw [← Submodule.map_comap_eq_of_le hle_rng, hm, Submodule.map_span]
    simp
  have hm0 : m ≠ 0 := by
    rintro rfl
    have hmem : ⟪w, y⟫ ∈ Submodule.span ℤ {((0 : ℤ) : ℝ)} := hG_eq ▸ ⟨y, hy, rfl⟩
    simp [hne] at hmem
  have : DiscreteTopology (Submodule.span ℤ {(m : ℝ)}) := by
    have hrng : Submodule.span ℤ {(m : ℝ)} =
        Submodule.span ℤ (Set.range fun _ : Fin 1 ↦ (m : ℝ)) := by simp
    rw [hrng]
    exact discreteTopology_span_int (Fintype.linearIndependent_iff.2 fun g hg i ↦ by
      fin_cases i
      simpa [hm0] using hg)
  have hsm : IsSmooth ε (‖w‖ * s) (Submodule.span ℤ {(m : ℝ)}) :=
    (isSmooth_smoothTerm hε hs).of_linearImage hs hw_pos (A := innerₗ E w)
      (fun u _ ↦ abs_real_inner_le_norm w u) hG_eq.le
      fun _ hz ↦ Submodule.subset_span (hG_eq.ge hz)
  have hwide := (isSmooth_span_singleton_iff hε (mul_pos hw_pos hs)
    (Int.cast_ne_zero.2 hm0)).1 hsm
  have h1 : (1 : ℝ) ≤ ‖(m : ℝ)‖ :=
    (Real.norm_eq_abs _).symm ▸ (by exact_mod_cast Int.one_le_abs hm0)
  exact hlt.not_ge ((div_le_iff₀ hs).2
    ((le_mul_of_one_le_right (smoothingParameter_nonneg _ _) h1).trans hwide))

/-- Paper 2, Proposition 3.3 (d): if `A` is injective on `span ℝ X` with `‖A y‖ ≤ μ · ‖y‖` on
`span ℝ X_(s)`, then `A(X_(s)) ≤ (A X)_(μ s)`. -/
theorem linearImage_smoothTerm_le {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] {ε s μ : ℝ} (hε : 0 < ε) (hs : 0 < s) (hμ : 0 < μ)
    {X : Submodule ℤ E} [DiscreteTopology X] {A : E →ₗ[ℝ] E'}
    (hinj : Disjoint (Submodule.span ℝ (X : Set E)) (LinearMap.ker A))
    (hA : ∀ y ∈ Submodule.span ℝ ((smoothTerm ε X s : Submodule ℤ E) : Set E), ‖A y‖ ≤ μ * ‖y‖) :
    (smoothTerm ε X s).map (A.restrictScalars ℤ) ≤
      smoothTerm ε (X.map (A.restrictScalars ℤ)) (μ * s) := by
  have : DiscreteTopology (smoothTerm ε X s) :=
    DiscreteTopology.of_subset inferInstance (smoothTerm_le ε X s)
  have hAX_disc : DiscreteTopology (X.map (A.restrictScalars ℤ)) := by
    obtain ⟨b, hli, hsp⟩ := exists_basis_of_discrete X
    have hspX : Submodule.span ℝ (Set.range b) = Submodule.span ℝ (X : Set E) := by
      simpa [Submodule.span_span_of_tower ℤ ℝ] using
        congrArg (fun M : Submodule ℤ E ↦ Submodule.span ℝ (M : Set E)) hsp
    have hmap : X.map (A.restrictScalars ℤ) = Submodule.span ℤ (Set.range (A ∘ b)) := by
      simpa [Submodule.map_span, Set.range_comp] using
        congrArg (Submodule.map (A.restrictScalars ℤ)) hsp.symm
    exact hmap ▸ discreteTopology_span_int (hli.map (hspX.symm ▸ hinj))
  have hle : (smoothTerm ε X s).map (A.restrictScalars ℤ) ≤ X.map (A.restrictScalars ℤ) :=
    Submodule.map_mono (smoothTerm_le ε X s)
  have : DiscreteTopology ((smoothTerm ε X s).map (A.restrictScalars ℤ)) :=
    DiscreteTopology.of_subset hAX_disc hle
  exact le_smoothTerm hle ((isSmooth_smoothTerm hε hs).of_linearImage hs hμ hA le_rfl
    fun _ hy ↦ Submodule.subset_span hy)

/-- Paper 2, Proposition 3.3 (e): if `X_(s) ≤ X' ≤ X` and `0 < s' ≤ s`, then `X'_(s') = X_(s')`. -/
theorem smoothTerm_eq_of_le {ε s s' : ℝ} (hε : 0 < ε) (hs' : 0 < s') (hle' : s' ≤ s)
    {X' X : Submodule ℤ E} [DiscreteTopology X] (hX' : X' ≤ X)
    (hge : smoothTerm ε X s ≤ X') : smoothTerm ε X' s' = smoothTerm ε X s' := by
  have : DiscreteTopology X' := DiscreteTopology.of_subset inferInstance hX'
  exact le_antisymm
    (le_smoothTerm ((smoothTerm_le ε X' s').trans hX') (isSmooth_smoothTerm hε hs'))
    (le_smoothTerm ((smoothTerm_mono hε hs' hle').trans hge) (isSmooth_smoothTerm hε hs'))

private theorem smoothTerm_le_castSucc {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) {k : ℕ}
    {b : Fin (k + 1) → E} (hli : LinearIndependent ℝ b)
    (hlt : s < smoothingParameter intLatticeReal ε * ‖gramSchmidt ℝ b (Fin.last k)‖) :
    smoothTerm ε (Submodule.span ℤ (Set.range b)) s ≤
      Submodule.span ℤ (Set.range (b ∘ Fin.castSucc)) := by
  have : DiscreteTopology (Submodule.span ℤ (Set.range b)) := discreteTopology_span_int hli
  set g := gramSchmidt ℝ b (Fin.last k)
  have hgpos : 0 < ‖g‖ := norm_pos_iff.2 (gramSchmidt_ne_zero (Fin.last k) hli)
  set w : E := (‖g‖ ^ 2)⁻¹ • g
  have hw_dual : w ∈ spanDual (Submodule.span ℤ (Set.range b)) := by
    rw [mem_spanDual]
    refine ⟨Submodule.smul_mem _ _ (by
      rw [Submodule.span_span_of_tower ℤ ℝ, ← span_gramSchmidt ℝ b]
      exact Submodule.subset_span ⟨Fin.last k, rfl⟩), fun x hx ↦ ?_⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hx
    refine ⟨c (Fin.last k), ?_⟩
    rw [real_inner_smul_left,
      inner_gramSchmidt_sum_zsmul b c (fun j hj ↦ absurd hj (Fin.le_last j).not_gt)]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    change (c (Fin.last k) : ℝ) = (‖g‖ ^ 2)⁻¹ * ((c (Fin.last k) : ℝ) * ‖g‖ ^ 2)
    field_simp [hgpos.ne']
  have hw_short : ‖w‖ < smoothingParameter intLatticeReal ε / s := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_pow, abs_norm, sq, mul_inv, mul_assoc,
      inv_mul_cancel₀ hgpos.ne', mul_one, lt_div_iff₀ hs, inv_mul_lt_iff₀ hgpos, mul_comm]
    exact hlt
  intro y hy
  have hzero : ⟪w, y⟫ = 0 := inner_eq_zero_of_mem_smoothTerm hε hs hw_dual hw_short y hy
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 (smoothTerm_le _ _ _ hy)
  rw [← hc, real_inner_smul_left, inner_gramSchmidt_sum_zsmul b c
    (fun j hj ↦ absurd hj (Fin.le_last j).not_gt)] at hzero
  have hclast : c (Fin.last k) = 0 := Int.cast_eq_zero.1 <| by
    have hne : (‖g‖ ^ 2)⁻¹ * ‖g‖ ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hgpos.ne')
    linear_combination hzero - (c (Fin.last k) : ℝ) * hne
  rw [← hc, Fin.sum_univ_castSucc, hclast, zero_smul, add_zero]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Gram–Schmidt tail stripping (Paper 2, Section 3 & Theorem 4.5(b)): if every trailing
Gram–Schmidt vector from index `i` onward satisfies `s < η_ε(ℤ) · ‖b*ⱼ‖`, then `X_(s)` lies in
the `ℤ`-span of the first `i` basis vectors. -/
theorem smoothTerm_le_take {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) {k i : ℕ} {b : Fin k → E}
    (hli : LinearIndependent ℝ b) (hi : i ≤ k)
    (hlt : ∀ j : Fin k, i ≤ (j : ℕ) →
      s < smoothingParameter intLatticeReal ε * ‖gramSchmidt ℝ b j‖) :
    smoothTerm ε (Submodule.span ℤ (Set.range b)) s ≤
      Submodule.span ℤ (Set.range (b ∘ Fin.castLE hi)) := by
  induction k with
  | zero =>
    obtain rfl := Nat.le_zero.1 hi
    exact (smoothTerm_le _ _ _).trans (Submodule.span_mono fun _ ⟨j, _⟩ ↦ j.elim0)
  | succ k ih =>
    rcases hi.eq_or_lt with rfl | hlt_i
    · exact (smoothTerm_le _ _ _).trans (by simp)
    · have hik : i ≤ k := Nat.le_of_lt_succ hlt_i
      have : DiscreteTopology (Submodule.span ℤ (Set.range b)) := discreteTopology_span_int hli
      have hstrip := smoothTerm_le_castSucc hε hs hli (hlt (Fin.last k) (by simpa using hik))
      have heq := smoothTerm_eq_of_le hε hs le_rfl
        (Submodule.span_mono (Set.range_comp_subset_range _ _)) hstrip
      rw [← heq]
      change smoothTerm ε (Submodule.span ℤ (Set.range (b ∘ Fin.castSucc))) s ≤
        Submodule.span ℤ (Set.range ((b ∘ Fin.castSucc) ∘ Fin.castLE hik))
      refine ih (hli.comp _ (Fin.castSucc_injective k)) hik fun j hj ↦ ?_
      have hgs := gramSchmidt_comp (𝕜 := ℝ) b Fin.strictMono_castSucc (by
        rintro a c hac ⟨l, rfl⟩
        exact ⟨⟨c, lt_of_le_of_lt hac l.isLt⟩, rfl⟩) j
      exact hgs.symm ▸ hlt j.castSucc hj

/-- Paper 2, Proposition 3.3 (b): when `X_(s) ≠ X`, `s / η_ε(ℤ) < λ₁(X / X_(s))`. -/
theorem lt_minimum_quotient_smoothTerm {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s)
    {X : Submodule ℤ E} [DiscreteTopology X] (hne : smoothTerm ε X s ≠ X) :
    s / smoothingParameter intLatticeReal ε < minimum (quotientLattice (smoothTerm ε X s) X) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  set N := smoothTerm ε X s
  have hsat : IsSaturated N X := isSaturated_smoothTerm hε hs
  have : DiscreteTopology (quotientLattice N X) := discreteTopology_quotientLattice hsat.1
  have hqne : quotientLattice N X ≠ ⊥ := fun hbot ↦ hne <| by
    have hrk : spanRank N + spanRank (quotientLattice N X) = spanRank X := hsat.finrank_span_add
    rw [hbot, (spanRank_eq_zero_iff ⊥).2 rfl, add_zero] at hrk
    exact hsat.eq_of_finrank_span_le hrk.ge
  obtain ⟨x, hx, hx0, hxnorm⟩ := exists_norm_eq_minimum (L := quotientLattice N X) hqne
  rw [← hxnorm, div_lt_iff₀' (smoothingParameter_pos intLatticeReal hε)]
  by_contra! hle
  have hline : IsSmooth ε s (Submodule.span ℤ {x}) := isSmooth_span_singleton hε hx0 hle
  set P : Submodule ℤ E :=
    X ⊓ (Submodule.span ℤ {x}).comap
      (((Submodule.span ℝ (N : Set E))ᗮ.starProjection : E →ₗ[ℝ] E).restrictScalars ℤ)
  have hNP : N ≤ P := le_inf hsat.1 fun u hu ↦ Submodule.mem_comap.2 <| by
    change (Submodule.span ℝ (N : Set E))ᗮ.starProjection u ∈ Submodule.span ℤ {x}
    rw [starProjection_orth_apply_eq_zero (Submodule.subset_span hu)]
    exact zero_mem _
  have hqP : quotientLattice N P = Submodule.span ℤ {x} := by
    refine le_antisymm (fun _ ⟨_, hu, h⟩ ↦ h ▸ hu.2)
      ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
    obtain ⟨u, huX, hux⟩ := hx
    exact ⟨u, ⟨huX, Submodule.mem_comap.2 (hux.symm ▸ Submodule.mem_span_singleton_self x)⟩, hux⟩
  have : DiscreteTopology P := DiscreteTopology.of_subset inferInstance inf_le_left
  have hPsm : IsSmooth ε s P := (isSmooth_smoothTerm hε hs).extend hε hs
    (hsat.of_le hNP inf_le_left) (hqP.symm ▸ hline)
  have hPle : P ≤ N := le_smoothTerm inf_le_left hPsm
  have hxP : x ∈ quotientLattice N P := hqP.symm ▸ Submodule.mem_span_singleton_self x
  obtain ⟨u, huN, rfl⟩ := Submodule.map_mono hPle hxP
  exact hx0 (starProjection_orth_apply_eq_zero (Submodule.subset_span huN))

/-- Paper 2, Section 3: the `i`-th smoothing minimum `𝔰_i(X)` is attained and strictly positive for
`1 ≤ i ≤ spanRank X`. -/
theorem isLeast_smoothingMinimum {ε : ℝ} (hε : 0 < ε) {X : Submodule ℤ E} [DiscreteTopology X]
    {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ spanRank X) :
    IsLeast {s | 0 < s ∧ i ≤ spanRank (smoothTerm ε X s)} (smoothingMinimum ε X i) := by
  set S : Set ℝ := {s | 0 < s ∧ i ≤ spanRank (smoothTerm ε X s)}
  have hne : S.Nonempty := by
    obtain ⟨b, hli, hsp⟩ := exists_basis_of_discrete X
    let M := ∑ j, ‖gramSchmidt ℝ b j‖
    let s₀ := smoothingParameter intLatticeReal ε * M + 1
    have hs₀ : 0 < s₀ := add_pos_of_nonneg_of_pos
      (mul_nonneg (smoothingParameter_nonneg _ _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
      zero_lt_one
    have hsm : IsSmooth ε s₀ X := hsp ▸ IsSmooth.of_basis_gramSchmidt hε hs₀ hli fun j ↦
      (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun l ↦ ‖gramSchmidt ℝ b l‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j))
        (smoothingParameter_nonneg _ _)).trans (lt_add_one _).le
    exact ⟨s₀, hs₀, hi.trans (Submodule.finrank_mono
      (Submodule.span_mono (show (X : Set E) ⊆ _ from le_smoothTerm le_rfl hsm)))⟩
  have hlow : ∃ δ > 0, δ ∈ lowerBounds S := by
    have : DiscreteTopology (spanDual X) := discreteTopology_spanDual X
    obtain ⟨c, -, hc_sp⟩ := exists_basis_of_discrete (spanDual X)
    let B := ∑ j, ‖c j‖ + 1
    have hB : 0 < B :=
      add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) zero_lt_one
    refine ⟨smoothingParameter intLatticeReal ε / B,
      div_pos (smoothingParameter_pos intLatticeReal hε) hB, fun s ⟨hs, hri⟩ ↦ ?_⟩
    by_contra! hlt
    have hbot : smoothTerm ε X s = ⊥ := (Submodule.eq_bot_iff _).2 fun y hy ↦ by
      have horth (j) : ⟪c j, y⟫ = 0 :=
        inner_eq_zero_of_mem_smoothTerm hε hs (hc_sp ▸ Submodule.subset_span ⟨j, rfl⟩)
          ((lt_of_le_of_lt (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j))
            (lt_add_one _)).trans ((lt_div_iff₀ hs).2 (by linarith [(lt_div_iff₀ hB).1 hlt]))) y hy
      have hmem : y ∈ Submodule.span ℝ (Set.range c) := by
        rw [← Submodule.span_span_of_tower ℤ ℝ, hc_sp, span_spanDual]
        exact Submodule.subset_span (smoothTerm_le ε X s hy)
      obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
      refine (inner_self_eq_zero (𝕜 := ℝ)).1 ?_
      rw [show ⟪y, y⟫ = ⟪∑ j, r j • c j, y⟫ from congrArg (⟪·, y⟫) hr.symm, sum_inner]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [real_inner_smul_left, horth j, mul_zero]
    rw [hbot, (spanRank_eq_zero_iff ⊥).2 rfl] at hri
    omega
  obtain ⟨δ, hδpos, hδlow⟩ := hlow
  have hpos : 0 < smoothingMinimum ε X i := hδpos.trans_le (le_csInf hne hδlow)
  refine ⟨⟨hpos, ?_⟩, fun _ ↦ csInf_le ⟨δ, hδlow⟩⟩
  let r (s : ℝ) : ℕ := spanRank (smoothTerm ε X s)
  let s₁ := Function.argminOn r (Set.Ioi (smoothingMinimum ε X i)) Set.nonempty_Ioi
  have hs₁_gt : smoothingMinimum ε X i < s₁ := Function.argminOn_mem r _ Set.nonempty_Ioi
  have hle_s : smoothTerm ε X s₁ ≤ smoothTerm ε X (smoothingMinimum ε X i) := by
    have : DiscreteTopology (smoothTerm ε X s₁) :=
      DiscreteTopology.of_subset inferInstance (smoothTerm_le ε X s₁)
    refine le_smoothTerm (smoothTerm_le ε X s₁) (IsSmooth.of_forall_gt hpos fun s' hs' ↦ ?_)
    rcases le_total s' s₁ with hle' | hle'
    · rw [smoothTerm_eq_of_spanRank_le hε (hpos.trans hs') hle' (Function.argminOn_le r _ hs')]
      exact isSmooth_smoothTerm hε (hpos.trans hs')
    · exact (isSmooth_smoothTerm hε (hpos.trans hs₁_gt)).mono (hpos.trans hs₁_gt) hle'
  obtain ⟨s₂, ⟨hs₂pos, hs₂rk⟩, hs₂lt⟩ := exists_lt_of_csInf_lt hne hs₁_gt
  exact hs₂rk.trans <| (Submodule.finrank_mono (Submodule.span_mono
    (show (_ : Set E) ⊆ _ from smoothTerm_mono hε hs₂pos hs₂lt.le))).trans
      (Submodule.finrank_mono (Submodule.span_mono (show (_ : Set E) ⊆ _ from hle_s)))

theorem smoothingMinimum_le_iff {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) {X : Submodule ℤ E}
    [DiscreteTopology X] {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ spanRank X) :
    smoothingMinimum ε X i ≤ s ↔ i ≤ spanRank (smoothTerm ε X s) := by
  obtain ⟨⟨hpos, hrk⟩, hleast⟩ := isLeast_smoothingMinimum hε hi1 hi
  exact ⟨fun h ↦ hrk.trans (Submodule.finrank_mono
    (Submodule.span_mono (show (_ : Set E) ⊆ _ from smoothTerm_mono hε hpos h))),
    fun h ↦ hleast ⟨hs, h⟩⟩

theorem smoothingMinimum_pos {ε : ℝ} (hε : 0 < ε) {X : Submodule ℤ E} [DiscreteTopology X]
    {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ spanRank X) : 0 < smoothingMinimum ε X i :=
  (isLeast_smoothingMinimum hε hi1 hi).1.1

/-- Paper 2, Lemma 3.7 (a): for any `ℤ`-basis `b : Fin k → E` of `X` and `i : Fin k`,
`η_ε(ℤ) · inf_{j ≥ i} ‖b*ⱼ‖ ≤ 𝔰_{i+1}(X) ≤ η_ε(ℤ) · sup_{j ≤ i} ‖b*ⱼ‖`. -/
theorem smoothingMinimum_bounds_gramSchmidt {ε : ℝ} (hε : 0 < ε) {k : ℕ} {b : Fin k → E}
    (hli : LinearIndependent ℝ b) {X : Submodule ℤ E} (hspan : Submodule.span ℤ (Set.range b) = X)
    (i : Fin k) :
    (∃ j, i ≤ j ∧ smoothingParameter intLatticeReal ε * ‖gramSchmidt ℝ b j‖ ≤
        smoothingMinimum ε X ((i : ℕ) + 1)) ∧
      ∃ j, j ≤ i ∧ smoothingMinimum ε X ((i : ℕ) + 1) ≤
        smoothingParameter intLatticeReal ε * ‖gramSchmidt ℝ b j‖ := by
  have : DiscreteTopology X := hspan ▸ discreteTopology_span_int hli
  have hrkX : spanRank X = k := finrank_span_eq_of_basis hli hspan
  have hi : (i : ℕ) + 1 ≤ spanRank X := hrkX ▸ i.isLt
  have hη : 0 < smoothingParameter intLatticeReal ε := smoothingParameter_pos intLatticeReal hε
  constructor
  · obtain ⟨j, hj, hmin⟩ := (Finset.Ici i).exists_mem_eq_inf' Finset.nonempty_Ici
      (‖gramSchmidt ℝ b ·‖)
    refine ⟨j, Finset.mem_Ici.1 hj, ?_⟩
    by_contra! hlt
    have hstrip := smoothTerm_le_take hε (smoothingMinimum_pos hε (Nat.le_add_left 1 i) hi)
      hli i.isLt.le fun l hl ↦ hlt.trans_le (mul_le_mul_of_nonneg_left
        (hmin.symm ▸ Finset.inf'_le (‖gramSchmidt ℝ b ·‖) (Finset.mem_Ici.2 hl)) hη.le)
    rw [hspan] at hstrip
    have h1 := (isLeast_smoothingMinimum hε (Nat.le_add_left 1 i) hi).1.2
    have h2 : spanRank (Submodule.span ℤ (Set.range (b ∘ Fin.castLE i.isLt.le))) = i :=
      finrank_span_eq_of_basis (hli.comp _ (Fin.castLE_injective _)) rfl
    have h3 : spanRank (smoothTerm ε X (smoothingMinimum ε X ((i : ℕ) + 1))) ≤ i :=
      (Submodule.finrank_mono (Submodule.span_mono (show (_ : Set E) ⊆ _ from hstrip))).trans_eq h2
    omega
  · obtain ⟨j, hj, hmax⟩ := (Finset.Iic i).exists_mem_eq_sup' Finset.nonempty_Iic
      (‖gramSchmidt ℝ b ·‖)
    refine ⟨j, Finset.mem_Iic.1 hj, ?_⟩
    have hpos : 0 < smoothingParameter intLatticeReal ε * ‖gramSchmidt ℝ b j‖ :=
      mul_pos hη (norm_pos_iff.2 (gramSchmidt_ne_zero j hli))
    let b' : Fin ((i : ℕ) + 1) → E := b ∘ Fin.castLE i.isLt
    have hli' : LinearIndependent ℝ b' := hli.comp _ (Fin.castLE_injective _)
    have hgs' (l : Fin ((i : ℕ) + 1)) :
        gramSchmidt ℝ b' l = gramSchmidt ℝ b (Fin.castLE i.isLt l) :=
      gramSchmidt_comp b (Fin.strictMono_castLE _) (by
        rintro a c hac ⟨m, rfl⟩
        exact ⟨⟨c, lt_of_le_of_lt hac m.isLt⟩, rfl⟩) l
    have hsm : IsSmooth ε (smoothingParameter intLatticeReal ε * ‖gramSchmidt ℝ b j‖)
        (Submodule.span ℤ (Set.range b')) :=
      IsSmooth.of_basis_gramSchmidt hε hpos hli' fun l ↦ mul_le_mul_of_nonneg_left
        (hgs' l ▸ hmax.symm ▸ Finset.le_sup' (‖gramSchmidt ℝ b ·‖)
          (Finset.mem_Iic.2 (Nat.le_of_lt_succ l.isLt))) hη.le
    have hle : Submodule.span ℤ (Set.range b') ≤ smoothTerm ε X _ :=
      le_smoothTerm (hspan ▸ Submodule.span_mono (Set.range_comp_subset_range _ _)) hsm
    rw [smoothingMinimum_le_iff hε hpos (Nat.le_add_left 1 i) hi]
    exact (finrank_span_eq_of_basis hli' rfl).symm.le.trans
      (Submodule.finrank_mono (Submodule.span_mono (show (_ : Set E) ⊆ _ from hle)))

/-- Paper 2, Lemma 3.7 (b) step: `𝔰_{rk X_(s)+1}(X) / η_ε(ℤ) ≤ λ₁(X / X_(s))`. -/
theorem smoothingMinimum_div_le_minimum_quotient {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s)
    {X : Submodule ℤ E} [DiscreteTopology X]
    (hlt : spanRank (smoothTerm ε X s) < spanRank X) :
    smoothingMinimum ε X (spanRank (smoothTerm ε X s) + 1) /
        smoothingParameter intLatticeReal ε ≤
      minimum (quotientLattice (smoothTerm ε X s) X) := by
  have hη : 0 < smoothingParameter intLatticeReal ε := smoothingParameter_pos intLatticeReal hε
  have hs_lt : s < smoothingMinimum ε X (spanRank (smoothTerm ε X s) + 1) :=
    not_le.1 fun h ↦ ((smoothingMinimum_le_iff hε hs (Nat.le_add_left 1 _) hlt).1 h).not_gt
      (Nat.lt_succ_self _)
  rw [div_le_iff₀ hη]
  refine le_of_forall_lt_imp_le_of_dense fun s' hs' ↦ ?_
  have hmpos : 0 < max s s' := hs.trans_le (le_max_left s s')
  have hrk : spanRank (smoothTerm ε X (max s s')) ≤ spanRank (smoothTerm ε X s) :=
    Nat.le_of_lt_succ (not_le.1 fun h ↦
      ((smoothingMinimum_le_iff hε hmpos (Nat.le_add_left 1 _) hlt).2 h).not_gt (max_lt hs_lt hs'))
  have heq : smoothTerm ε X (max s s') = smoothTerm ε X s :=
    smoothTerm_eq_of_spanRank_le hε hs (le_max_left s s') hrk
  have hne : smoothTerm ε X (max s s') ≠ X := fun h ↦ by
    rw [h] at hrk
    omega
  have hfirst := lt_minimum_quotient_smoothTerm hε hmpos hne
  rw [heq] at hfirst
  exact (le_max_right s s').trans ((div_lt_iff₀ hη).1 hfirst).le

private theorem block_prod_le_gramSchmidt {ε s s₁ : ℝ} (hε : 0 < ε) (hs : 0 < s) (hs₁ : 0 < s₁)
    {X : Submodule ℤ E} [DiscreteTopology X]
    (hlt : spanRank (smoothTerm ε X s) < spanRank X)
    (hs₁_eq : s₁ = smoothingMinimum ε X (spanRank (smoothTerm ε X s) + 1))
    (hr₁_gt : spanRank (smoothTerm ε X s) < spanRank (smoothTerm ε X s₁))
    (hr₁_le : spanRank (smoothTerm ε X s₁) ≤ spanRank X)
    [DiscreteTopology (smoothTerm ε X s₁)]
    (hsat' : IsSaturated (smoothTerm ε X s) (smoothTerm ε X s₁))
    [DiscreteTopology (quotientLattice (smoothTerm ε X s) (smoothTerm ε X s₁))]
    {kB : ℕ} {qB : Fin kB → E} (hqB_li : LinearIndependent ℝ qB)
    (hqB_span : Submodule.span ℤ (Set.range qB) =
      quotientLattice (smoothTerm ε X s) (smoothTerm ε X s₁)) :
    ∏ j ∈ Finset.Ioc (spanRank (smoothTerm ε X s)) (spanRank (smoothTerm ε X s₁)),
        smoothingMinimum ε X j / (smoothingParameter intLatticeReal ε * Real.sqrt (spanRank X)) ≤
      ∏ i, ‖gramSchmidt ℝ qB i‖ := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  set B := quotientLattice (smoothTerm ε X s) (smoothTerm ε X s₁)
  have hB_rk : spanRank B = kB := finrank_span_eq_of_basis hqB_li hqB_span
  have hadd : spanRank (smoothTerm ε X s) + spanRank B = spanRank (smoothTerm ε X s₁) :=
    hsat'.finrank_span_add
  have hkB : kB = spanRank (smoothTerm ε X s₁) - spanRank (smoothTerm ε X s) := by omega
  have hmin_le : minimum (quotientLattice (smoothTerm ε X s) X) ≤ minimum B := by
    obtain ⟨x, hxB, hx0, hxn⟩ := exists_norm_eq_minimum (L := B) fun h0 ↦
      (by omega : kB ≠ 0) (hB_rk ▸ h0.symm ▸ (spanRank_eq_zero_iff ⊥).2 rfl)
    exact hxn ▸ minimum_le_norm (Submodule.map_mono (smoothTerm_le ε X s₁) hxB) hx0
  have hprod_pos : 0 < ∏ i, ‖gramSchmidt ℝ qB i‖ :=
    Finset.prod_pos fun i _ ↦ norm_pos_iff.2 (gramSchmidt_ne_zero i hqB_li)
  have hsqrt_pos : 0 < Real.sqrt (spanRank X) :=
    Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < spanRank X))
  have hterm : ∀ j ∈ Finset.Ioc (spanRank (smoothTerm ε X s)) (spanRank (smoothTerm ε X s₁)),
      smoothingMinimum ε X j / (smoothingParameter intLatticeReal ε * Real.sqrt (spanRank X)) ≤
        (∏ i, ‖gramSchmidt ℝ qB i‖) ^ ((kB : ℝ)⁻¹) := fun j hj ↦ by
    rw [Finset.mem_Ioc] at hj
    calc smoothingMinimum ε X j / (smoothingParameter intLatticeReal ε * Real.sqrt (spanRank X))
        ≤ s₁ / smoothingParameter intLatticeReal ε / Real.sqrt (spanRank X) := by
          rw [← div_div]
          exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
            ((smoothingMinimum_le_iff hε hs₁ (by omega) (by omega)).2 hj.2)
            (smoothingParameter_nonneg _ _)) hsqrt_pos.le
      _ ≤ minimum B / Real.sqrt (spanRank X) :=
          div_le_div_of_nonneg_right
            ((hs₁_eq ▸ smoothingMinimum_div_le_minimum_quotient hε hs hlt).trans hmin_le)
            hsqrt_pos.le
      _ ≤ (Real.sqrt kB * (∏ i, ‖gramSchmidt ℝ qB i‖) ^ ((kB : ℝ)⁻¹)) / Real.sqrt (spanRank X) :=
          div_le_div_of_nonneg_right
            (minimum_le_sqrt_mul_prod_gramSchmidt_rpow (by omega) hqB_li hqB_span) hsqrt_pos.le
      _ ≤ (∏ i, ‖gramSchmidt ℝ qB i‖) ^ ((kB : ℝ)⁻¹) := (div_le_iff₀ hsqrt_pos).2
          ((mul_le_mul_of_nonneg_right
            (Real.sqrt_le_sqrt (by exact_mod_cast (by omega : kB ≤ spanRank X)))
            (Real.rpow_nonneg hprod_pos.le _)).trans_eq (mul_comm _ _))
  calc ∏ j ∈ Finset.Ioc (spanRank (smoothTerm ε X s)) (spanRank (smoothTerm ε X s₁)),
          smoothingMinimum ε X j / (smoothingParameter intLatticeReal ε * Real.sqrt (spanRank X))
      ≤ ∏ _j ∈ Finset.Ioc (spanRank (smoothTerm ε X s)) (spanRank (smoothTerm ε X s₁)),
          (∏ i, ‖gramSchmidt ℝ qB i‖) ^ ((kB : ℝ)⁻¹) :=
        Finset.prod_le_prod₀ (fun j hj ↦ div_nonneg
          (smoothingMinimum_pos hε (X := X) (i := j)
            (Nat.one_le_iff_ne_zero.2 (Nat.ne_zero_of_lt (Finset.mem_Ioc.1 hj).1))
            ((Finset.mem_Ioc.1 hj).2.trans hr₁_le)).le
          (mul_nonneg (smoothingParameter_nonneg _ _) hsqrt_pos.le)) hterm
    _ = ∏ i, ‖gramSchmidt ℝ qB i‖ := by
        rw [Finset.prod_const, Nat.card_Ioc, ← hkB,
          Real.rpow_inv_natCast_pow hprod_pos.le (by omega)]

/-- Paper 2, Lemma 3.7 (b): for every `s > 0` and any `ℤ`-basis `q : Fin r → E` of
`quotientLattice (smoothTerm ε X s) X`,
`∏_{i ∈ (rk X_(s), rk X]} 𝔰_i(X) / (η_ε(ℤ) · √(rk X)) ≤ ∏ j, ‖q*ⱼ‖`. -/
theorem prod_smoothingMinimum_le_prod_gramSchmidt {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s)
    {X : Submodule ℤ E} [DiscreteTopology X] {r : ℕ} {q : Fin r → E}
    (hq_li : LinearIndependent ℝ q)
    (hq_span : Submodule.span ℤ (Set.range q) = quotientLattice (smoothTerm ε X s) X) :
    ∏ i ∈ Finset.Ioc (spanRank (smoothTerm ε X s)) (spanRank X),
        smoothingMinimum ε X i / (smoothingParameter intLatticeReal ε * Real.sqrt (spanRank X)) ≤
      ∏ j, ‖gramSchmidt ℝ q j‖ := by
  induction he : spanRank X - spanRank (smoothTerm ε X s) using Nat.strong_induction_on
      generalizing s r with
  | _ m ih =>
    have hsat := isSaturated_smoothTerm (X := X) hε hs
    have hrk_le : spanRank (smoothTerm ε X s) ≤ spanRank X :=
      Submodule.finrank_mono (Submodule.span_mono (show (_ : Set E) ⊆ X from smoothTerm_le ε X s))
    rcases hrk_le.eq_or_lt with htop | hlt
    · have h1 : spanRank (smoothTerm ε X s) +
          spanRank (quotientLattice (smoothTerm ε X s) X) = spanRank X := hsat.finrank_span_add
      have h2 : spanRank (quotientLattice (smoothTerm ε X s) X) = r :=
        finrank_span_eq_of_basis hq_li hq_span
      obtain rfl : r = 0 := by omega
      rw [htop, Finset.Ioc_self, Finset.prod_empty, Finset.univ_eq_empty, Finset.prod_empty]
    set k₀ := spanRank (smoothTerm ε X s)
    set s₁ := smoothingMinimum ε X (k₀ + 1)
    have hs₁ : 0 < s₁ := smoothingMinimum_pos hε (Nat.le_add_left 1 k₀) hlt
    have hr₁_gt : k₀ < spanRank (smoothTerm ε X s₁) :=
      (isLeast_smoothingMinimum hε (Nat.le_add_left 1 k₀) hlt).1.2
    have hr₁_le : spanRank (smoothTerm ε X s₁) ≤ spanRank X :=
      Submodule.finrank_mono (Submodule.span_mono (show (_ : Set E) ⊆ X from smoothTerm_le ε X s₁))
    have hss₁ : s ≤ s₁ := le_of_not_ge fun hge ↦ hr₁_gt.not_ge (Submodule.finrank_mono
      (Submodule.span_mono (show (_ : Set E) ⊆ _ from smoothTerm_mono hε hs₁ hge)))
    have hsat₁ := isSaturated_smoothTerm (X := X) hε hs₁
    have hsat' := hsat.of_le (smoothTerm_mono hε hs hss₁) hsat₁.1
    have : DiscreteTopology (smoothTerm ε X s) := DiscreteTopology.of_subset inferInstance hsat.1
    have : DiscreteTopology (smoothTerm ε X s₁) := DiscreteTopology.of_subset inferInstance hsat₁.1
    have := discreteTopology_quotientLattice hsat'.1
    have := discreteTopology_quotientLattice hsat₁.1
    obtain ⟨b, hb_li, hb_sp⟩ := exists_basis_of_discrete X
    obtain ⟨b₀, hb₀_li, hb₀_sp⟩ := exists_basis_of_discrete (smoothTerm ε X s)
    obtain ⟨b₁, hb₁_li, hb₁_sp⟩ := exists_basis_of_discrete (smoothTerm ε X s₁)
    obtain ⟨qB, hqB_li, hqB_sp⟩ :=
      exists_basis_of_discrete (quotientLattice (smoothTerm ε X s) (smoothTerm ε X s₁))
    obtain ⟨q₁, hq₁_li, hq₁_sp⟩ :=
      exists_basis_of_discrete (quotientLattice (smoothTerm ε X s₁) X)
    have hsplit : ∏ j, ‖gramSchmidt ℝ q j‖ =
        (∏ j, ‖gramSchmidt ℝ qB j‖) * ∏ j, ‖gramSchmidt ℝ q₁ j‖ :=
      mul_left_cancel₀ (Finset.prod_pos fun i _ ↦ norm_pos_iff.2 (gramSchmidt_ne_zero i hb₀_li)).ne'
        (by rw [← hsat.prod_norm_gramSchmidt_eq_mul hb_li hb_sp hb₀_li hb₀_sp hq_li hq_span,
          ← mul_assoc,
          ← hsat'.prod_norm_gramSchmidt_eq_mul hb₁_li hb₁_sp hb₀_li hb₀_sp hqB_li hqB_sp,
          ← hsat₁.prod_norm_gramSchmidt_eq_mul hb_li hb_sp hb₁_li hb₁_sp hq₁_li hq₁_sp])
    rw [hsplit, ← Finset.prod_Ioc_consecutive _ hr₁_gt.le hr₁_le]
    exact mul_le_mul (block_prod_le_gramSchmidt hε hs hs₁ hlt rfl hr₁_gt hr₁_le hsat' hqB_li hqB_sp)
      (ih (spanRank X - spanRank (smoothTerm ε X s₁)) (by omega) hs₁ hq₁_li hq₁_sp rfl)
      (Finset.prod_nonneg fun j hj ↦ div_nonneg
        (smoothingMinimum_pos hε (X := X) (i := j)
          (Nat.one_le_iff_ne_zero.2 (Nat.ne_zero_of_lt (Finset.mem_Ioc.1 hj).1))
          (Finset.mem_Ioc.1 hj).2).le
        (mul_nonneg (smoothingParameter_nonneg _ _) (Real.sqrt_nonneg _)))
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)

/-! ### Lemma 3.10: Dyadic scale cover from a `3/4`-reduced basis -/

omit [FiniteDimensional ℝ E] in
private theorem norm_gramSchmidt_le_of_isReduced {k : ℕ} {b : Fin k → E}
    (hred : Cslib.Algorithms.LatticeReduction.IsReduced (3 / 4) b) {i j : Fin k} (hij : i ≤ j) :
    ‖gramSchmidt ℝ b i‖ ≤ Real.sqrt 2 ^ ((j : ℕ) - (i : ℕ)) * ‖gramSchmidt ℝ b j‖ := by
  have hchain := hred.norm_sq_gramSchmidt_chain (by norm_num) i ((j : ℕ) - (i : ℕ)) (by omega)
  have hidx : (⟨(i : ℕ) + ((j : ℕ) - (i : ℕ)), by omega⟩ : Fin k) = j :=
    Fin.ext (Nat.add_sub_of_le hij)
  rw [hidx, show (4 : ℝ) / (4 * (3 / 4) - 1) = 2 by norm_num] at hchain
  have hrhs : (Real.sqrt 2 ^ ((j : ℕ) - (i : ℕ)) * ‖gramSchmidt ℝ b j‖) ^ 2 =
      2 ^ ((j : ℕ) - (i : ℕ)) * ‖gramSchmidt ℝ b j‖ ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, Real.sq_sqrt (by norm_num)]
  rw [← hrhs] at hchain
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (norm_nonneg _)) two_ne_zero).1 hchain

/-- Paper 2, Lemma 3.10: given a `3/4`-reduced `ℤ`-basis `b : Fin k → E` of `X`, every nonzero
vector `x ∈ X_(s)` (`s > 0`) lies in `X_(η_ε(ℤ) · 2^j)` for some dyadic scale `2^j` within
`[2^{-k} ‖b*ₗ‖, 2^k ‖b*ₗ‖]` of some Gram–Schmidt norm `‖b*ₗ‖`, with `η_ε(ℤ) · 2^j ≤ 2 s`. -/
theorem exists_dyadic_scale_mem {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) {k : ℕ} {b : Fin k → E}
    (hli : LinearIndependent ℝ b) (hred : Cslib.Algorithms.LatticeReduction.IsReduced (3 / 4) b)
    {X : Submodule ℤ E} (hspan : Submodule.span ℤ (Set.range b) = X)
    {x : E} (hx : x ∈ smoothTerm ε X s) (hx0 : x ≠ 0) :
    ∃ j : ℤ, (∃ l : Fin k, (2 : ℝ)⁻¹ ^ k * ‖gramSchmidt ℝ b l‖ ≤ (2 : ℝ) ^ j ∧
        (2 : ℝ) ^ j ≤ (2 : ℝ) ^ k * ‖gramSchmidt ℝ b l‖) ∧
      x ∈ smoothTerm ε X (smoothingParameter intLatticeReal ε * (2 : ℝ) ^ j) ∧
      smoothingParameter intLatticeReal ε * (2 : ℝ) ^ j ≤ 2 * s := by
  have : DiscreteTopology X := hspan ▸ discreteTopology_span_int hli
  have hrkX : spanRank X = k := finrank_span_eq_of_basis hli hspan
  set r := spanRank (smoothTerm ε X s)
  have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.2 fun h0 ↦
    hx0 (by simpa [(spanRank_eq_zero_iff _).1 h0] using hx)
  have hr_le : r ≤ k := hrkX ▸ Submodule.finrank_mono
    (Submodule.span_mono (show (_ : Set E) ⊆ X from smoothTerm_le ε X s))
  let idx : Fin k := ⟨r - 1, by omega⟩
  have hη : 0 < smoothingParameter intLatticeReal ε := smoothingParameter_pos intLatticeReal hε
  obtain ⟨⟨j₁, hle₁, hlo⟩, ⟨j₂, hle₂, hhi⟩⟩ := smoothingMinimum_bounds_gramSchmidt hε hli hspan idx
  have hidx_succ : (idx : ℕ) + 1 = r := Nat.sub_add_cancel hr1
  rw [hidx_succ] at hlo hhi
  set y := smoothingMinimum ε X r / smoothingParameter intLatticeReal ε
  have hy_pos : 0 < y := div_pos (smoothingMinimum_pos hε hr1 (hrkX ▸ hr_le)) hη
  let j : ℤ := Int.clog 2 y
  have hj_lo : y ≤ (2 : ℝ) ^ j := Int.self_le_zpow_clog one_lt_two y
  have hj_hi : (2 : ℝ) ^ j < 2 * y := by
    have hprev : (2 : ℝ) ^ (j - 1) < y := Int.zpow_pred_clog_lt_self one_lt_two hy_pos
    rw [zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0)] at hprev
    linarith
  have hsqrt_le : Real.sqrt 2 ^ (k - 1) ≤ (2 : ℝ) ^ (k - 1) :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩) _
  have habove : ‖gramSchmidt ℝ b idx‖ ≤ (2 : ℝ) ^ k * y :=
    calc ‖gramSchmidt ℝ b idx‖ ≤ Real.sqrt 2 ^ ((j₁ : ℕ) - (idx : ℕ)) * ‖gramSchmidt ℝ b j₁‖ :=
          norm_gramSchmidt_le_of_isReduced hred hle₁
      _ ≤ (2 : ℝ) ^ k * y := by
          gcongr
          · exact (pow_le_pow_right₀ (Real.one_le_sqrt.2 (by norm_num)) (by omega)).trans
              (hsqrt_le.trans (pow_le_pow_right₀ (by norm_num) (Nat.sub_le k 1)))
          · exact (le_div_iff₀' hη).2 hlo
  have hbelow : y ≤ (2 : ℝ) ^ (k - 1) * ‖gramSchmidt ℝ b idx‖ :=
    calc y ≤ Real.sqrt 2 ^ ((idx : ℕ) - (j₂ : ℕ)) * ‖gramSchmidt ℝ b idx‖ :=
          ((div_le_iff₀' hη).2 hhi).trans (norm_gramSchmidt_le_of_isReduced hred hle₂)
      _ ≤ (2 : ℝ) ^ (k - 1) * ‖gramSchmidt ℝ b idx‖ := by
          gcongr
          exact (pow_le_pow_right₀ (Real.one_le_sqrt.2 (by norm_num)) (by omega)).trans hsqrt_le
  have hsm_pos : 0 < smoothingMinimum ε X r := smoothingMinimum_pos hε hr1 (hrkX ▸ hr_le)
  have hsm_le_s : smoothingMinimum ε X r ≤ s :=
    (smoothingMinimum_le_iff hε hs hr1 (hrkX ▸ hr_le)).2 le_rfl
  have hx_at_sm : x ∈ smoothTerm ε X (smoothingMinimum ε X r) :=
    (smoothTerm_eq_of_spanRank_le hε hsm_pos hsm_le_s
      (isLeast_smoothingMinimum hε hr1 (hrkX ▸ hr_le)).1.2) ▸ hx
  refine ⟨j, ⟨idx, ?_, ?_⟩,
    smoothTerm_mono hε hsm_pos ((div_le_iff₀' hη).1 hj_lo) hx_at_sm, ?_⟩
  · rw [inv_pow, inv_mul_le_iff₀ (by positivity)]
    exact habove.trans (mul_le_mul_of_nonneg_left hj_lo (by positivity))
  · calc (2 : ℝ) ^ j ≤ 2 * y := hj_hi.le
      _ ≤ 2 * ((2 : ℝ) ^ (k - 1) * ‖gramSchmidt ℝ b idx‖) := by gcongr
      _ = (2 : ℝ) ^ k * ‖gramSchmidt ℝ b idx‖ := by
          rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]
  · calc smoothingParameter intLatticeReal ε * (2 : ℝ) ^ j
        ≤ smoothingParameter intLatticeReal ε * (2 * y) := by gcongr
      _ = 2 * smoothingMinimum ε X r := by
          rw [mul_left_comm, mul_div_cancel₀ _ hη.ne']
      _ ≤ 2 * s := by linarith

end FiltrationProps

section Witnesses

private example {ε : ℝ} (hε : 0 < ε) :
    IsSmooth ε (smoothingParameter intLatticeReal ε) (Submodule.span ℤ {(1 : ℝ)}) ∧
      ¬ IsSmooth ε (smoothingParameter intLatticeReal ε / 2) (Submodule.span ℤ {(1 : ℝ)}) ∧
      smoothingMinimum ε intLatticeReal 1 = smoothingParameter intLatticeReal ε := by
  have hη : 0 < smoothingParameter intLatticeReal ε := smoothingParameter_pos intLatticeReal hε
  refine ⟨(isSmooth_span_singleton_iff hε hη one_ne_zero).2 (by simp), fun hhalf ↦ ?_, ?_⟩
  · have hle := (isSmooth_span_singleton_iff hε (by positivity) one_ne_zero).1 hhalf
    simp only [norm_one, mul_one] at hle
    linarith
  · have hsp : Submodule.span ℤ (Set.range fun _ : Fin 1 ↦ (1 : ℝ)) = intLatticeReal := by
      ext x
      rw [mem_intLatticeReal_iff, Submodule.mem_span_range_iff_exists_fun ℤ]
      exact ⟨fun ⟨c, hc⟩ ↦ ⟨c 0, by simpa using hc⟩,
        fun ⟨k, hk⟩ ↦ ⟨fun _ ↦ k, by simpa using hk⟩⟩
    obtain ⟨⟨j₁, -, hlo⟩, ⟨j₂, -, hhi⟩⟩ := smoothingMinimum_bounds_gramSchmidt hε
      (Fintype.linearIndependent_iff.2 fun g hg i ↦ by
        fin_cases i
        simpa using hg) hsp 0
    obtain rfl := Subsingleton.elim j₁ 0
    obtain rfl := Subsingleton.elim j₂ 0
    simp only [Fin.isValue, Fin.val_zero, zero_add] at hlo hhi
    have hgs0 : gramSchmidt ℝ (fun _ : Fin 1 ↦ (1 : ℝ)) 0 = 1 := by
      rw [gramSchmidt_def, show Finset.Iio (0 : Fin 1) = ∅ from rfl, Finset.sum_empty, sub_zero]
    rw [hgs0, norm_one, mul_one] at hlo hhi
    exact le_antisymm hhi hlo

end Witnesses

end ZLattice
