/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Lattice.Minimum
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice

import CslibFrontier.Foundations.Probability.Gaussian.OffCenterTail
import CslibFrontier.Foundations.Probability.Gaussian.Poisson
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# First-and-last successive-minimum transference bounds

This module proves the `i = 1` first-and-last successive-minimum transference bounds
`1 ≤ λ₁(L) · λ_n(L*) ≤ n` for full-rank discrete Euclidean lattices as a foundational intermediate
step toward `#1213` (after [Banaszczyk1993], Theorem 2.1).

The general-index transference theorem `[Banaszczyk1993]`, Theorem 2.1 states
`1 ≤ λ_i(L) · λ_{n - i + 1}(L*) ≤ n` for all `1 ≤ i ≤ n`, which is **not** proved or claimed here;
these results formalize only the `i = 1` first-and-last case and are not registered as a cited
headline in `CslibFrontierResults/`.

## Main results

* `ZLattice.one_le_minimum_mul_successiveMinimum_dual`: `i = 1` lower bound
  `1 ≤ λ₁(L) * λ_n(L*)` for full-rank discrete lattices in positive dimension (`[Nontrivial E]`).
* `ZLattice.minimum_mul_successiveMinimum_dual_le`: `i = 1` upper bound
  `λ₁(L) * λ_n(L*) ≤ n` for full-rank discrete lattices in every finite dimension `n ≥ 0`.

## References

* [Banaszczyk1993]: W. Banaszczyk, *New Bounds in Some Transference Theorems in the Geometry of
  Numbers*, Math. Ann. 296 (1993). `manual/sources.md` currently records local primary-source
  verification only for Lemma 1.5(ii) (printed p. 630), used in the proof via
  `ZLattice.tsum_gaussianWeight_norm_sub_gt_lt`; Theorem 2.1 has not been verified locally in
  `manual/sources.md` and is not claimed as a registered headline here.
-/

public section

noncomputable section

open Module MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace ZLattice

/-- Foundation step toward `#1213` (the `i = 1` first-and-last successive-minimum lower bound
`1 ≤ λ₁(L) · λ_n(L*)`, after [Banaszczyk1993], Theorem 2.1; not the full general-index bound
`1 ≤ λ_i(L) · λ_{n - i + 1}(L*) ≤ n` for all `1 ≤ i ≤ n`, which is not claimed here): for every
full-rank discrete lattice `L` in a nontrivial finite-dimensional real inner product space `E` of
dimension `n = finrank ℝ E ≥ 1`, `1 ≤ λ₁(L) * λ_n(L*)`.

Note: `manual/sources.md` currently records local verification only for [Banaszczyk1993],
Lemma 1.5(ii); this `i = 1` transference step is not registered in `CslibFrontierResults/`. -/
theorem one_le_minimum_mul_successiveMinimum_dual
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    1 ≤ minimum L *
      successiveMinimum (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (finrank ℝ E) := by
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  have : DiscreteTopology D := discreteTopology_dualSubmodule L
  have : IsZLattice ℝ D := isZLattice_dualSubmodule L
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨v, hvL, hv0, hvnorm⟩ := exists_norm_eq_minimum (ne_bot L)
  obtain ⟨w, hw_li, hwD, hwnorm⟩ :=
    exists_linearIndependent_norm_le_successiveMinimum D (le_refl (finrank ℝ E))
  have : Nonempty (Fin (finrank ℝ E)) := ⟨⟨0, Module.finrank_pos⟩⟩
  let b := basisOfLinearIndependentOfCardEqFinrank hw_li (Fintype.card_fin _)
  obtain ⟨i, hi⟩ : ∃ i, ⟪w i, v⟫ ≠ 0 := by
    by_contra! hall
    refine hv0 ((inner_self_eq_zero (𝕜 := ℝ)).mp ?_)
    nth_rw 1 [← b.sum_repr v]
    simp only [sum_inner, real_inner_smul_left, b, coe_basisOfLinearIndependentOfCardEqFinrank,
      hall, mul_zero, Finset.sum_const_zero]
  obtain ⟨k, hk⟩ := Submodule.mem_one.mp (hwD i v hvL)
  have hinner : ⟪w i, v⟫ = (k : ℝ) := by
    simpa only [innerₗ_apply_apply, algebraMap_int_eq, eq_intCast] using hk.symm
  have hk0 : k ≠ 0 := fun h0 ↦ hi (by rw [hinner, h0, Int.cast_zero])
  have h1le : (1 : ℝ) ≤ |⟪w i, v⟫| := by
    rw [hinner, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hk0
  calc
    (1 : ℝ) ≤ |⟪w i, v⟫| := h1le
    _ ≤ ‖w i‖ * ‖v‖ := abs_real_inner_le_norm (w i) v
    _ = ‖v‖ * ‖w i‖ := mul_comm _ _
    _ ≤ minimum L * successiveMinimum D (finrank ℝ E) := by
      rw [hvnorm]
      exact mul_le_mul_of_nonneg_left (hwnorm i) (minimum_nonneg L)

/-- Vectors of `L` of norm at most `R < λ_n(L)` cannot span the ambient space `E`. -/
private theorem span_short_ne_top_of_lt_successiveMinimum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) {R : ℝ} (hR0 : 0 ≤ R) (hR : R < successiveMinimum L (finrank ℝ E)) :
    Submodule.span ℝ {w : E | w ∈ L ∧ ‖w‖ ≤ R} ≠ ⊤ := by
  intro htop
  obtain ⟨B, hBA, hspB, hliB⟩ := exists_linearIndependent ℝ {w : E | w ∈ L ∧ ‖w‖ ≤ R}
  have := hliB.finite
  have : Fintype B := Fintype.ofFinite B
  have hcard : Fintype.card B = finrank ℝ E := by
    rw [← finrank_span_eq_card hliB, Subtype.range_coe, hspB, htop, finrank_top]
  let eB : Fin (finrank ℝ E) ≃ B := (Fintype.equivFinOfCardEq hcard).symm
  have hle := successiveMinimum_le_of_linearIndependent (hliB.comp eB eB.injective)
    (fun i ↦ (hBA (eB i).property).1) hR0 (fun i ↦ (hBA (eB i).property).2)
  exact hR.not_ge hle

private theorem one_div_sqrt_two_pi_lt_three_fifths :
    1 / Real.sqrt (2 * Real.pi) < (3 / 5 : ℝ) := by
  rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by positivity))]
  have hsq : (1 : ℝ) ^ 2 < ((3 / 5 : ℝ) * Real.sqrt (2 * Real.pi)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith [Real.pi_gt_three]
  nlinarith [Real.sqrt_nonneg (2 * Real.pi)]

private theorem banaszczyk_pair_sq_lt_one :
    ((3 / 5 : ℝ) * Real.sqrt (2 * Real.pi * Real.exp 1) *
        Real.exp (-Real.pi * (3 / 5 : ℝ) ^ 2)) ^ 2 +
      2 * ((5 / 6 : ℝ) * Real.sqrt (2 * Real.pi * Real.exp 1) *
        Real.exp (-Real.pi * (5 / 6 : ℝ) ^ 2)) ^ 2 < 1 := by
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have he_gt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h1 : ((3 / 5 : ℝ) * Real.sqrt (2 * Real.pi * Real.exp 1) *
      Real.exp (-Real.pi * (3 / 5 : ℝ) ^ 2)) ^ 2 < 2 / 3 := by
    have hnum : ((27 / 25 : ℝ) * 3.15) ^ 4 < (2.7 : ℝ) ^ 5 := by norm_num
    real_log [hpi_gt, hpi_lt, he_gt, hnum]
  have h2 : 2 * ((5 / 6 : ℝ) * Real.sqrt (2 * Real.pi * Real.exp 1) *
      Real.exp (-Real.pi * (5 / 6 : ℝ) ^ 2)) ^ 2 < 1 / 3 := by
    have hnum : ((25 / 3 : ℝ) * 3.15) ^ 3 < (2.7 : ℝ) ^ 10 := by norm_num
    real_log [hpi_gt, hpi_lt, he_gt, hnum]
  linarith

/-- In dimension one, the product of the first minima of a full-rank discrete lattice and its dual
is at most `1` (hence equals `1`). -/
private theorem minimum_mul_successiveMinimum_dual_le_of_finrank_eq_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hn : finrank ℝ E = 1) :
    minimum L *
      successiveMinimum (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (finrank ℝ E) ≤
      (finrank ℝ E : ℝ) := by
  classical
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  let b := (Free.chooseBasis ℤ L).ofZLatticeBasis ℝ
  have hcard : Fintype.card (Free.ChooseBasisIndex ℤ L) = 1 := by
    rw [← finrank_eq_card_basis b, hn]
  have : Unique (Free.ChooseBasisIndex ℤ L) :=
    (Fintype.card_eq_one_iff_nonempty_unique.mp hcard).some
  let i₀ : Free.ChooseBasisIndex ℤ L := default
  let bD := LinearMap.BilinForm.dualBasis (innerₗ E) innerₗ_nondegenerate b
  have hvL : b i₀ ∈ L := by
    simp only [b, Basis.ofZLatticeBasis_apply]
    exact ((Free.chooseBasis ℤ L) i₀).property
  have hwD : bD i₀ ∈ D := by
    have hspan : Submodule.span ℤ (Set.range b) = L := (Free.chooseBasis ℤ L).ofZLatticeBasis_span ℝ
    have hdual : D = Submodule.span ℤ (Set.range bD) :=
      (congrArg (LinearMap.BilinForm.dualSubmodule (innerₗ E)) hspan.symm).trans
        (LinearMap.BilinForm.dualSubmodule_span_of_basis (innerₗ E) innerₗ_nondegenerate b)
    rw [hdual]
    exact Submodule.subset_span ⟨i₀, rfl⟩
  have hinner : ⟪bD i₀, b i₀⟫ = 1 := by
    simpa only [innerₗ_apply_apply, ↓reduceIte] using
      LinearMap.BilinForm.apply_dualBasis_left innerₗ_nondegenerate b i₀ i₀
  have hcol : bD i₀ = b.repr (bD i₀) i₀ • b i₀ := by
    have hsum := (b.sum_repr (bD i₀)).symm
    rwa [Finset.sum_eq_single i₀ (fun j _ hj ↦ absurd (Subsingleton.elim j i₀) hj)
      (fun h ↦ absurd (Finset.mem_univ i₀) h)] at hsum
  have hnorm_prod : ‖b i₀‖ * ‖bD i₀‖ = 1 := by
    have h1 : b.repr (bD i₀) i₀ * ‖b i₀‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_smul_left, ← hcol, hinner]
    have hpos : 0 < ‖b i₀‖ := norm_pos_iff.mpr (b.ne_zero i₀)
    have hr_pos : 0 < b.repr (bD i₀) i₀ := by nlinarith [sq_pos_of_pos hpos]
    rw [hcol, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
    nlinarith
  have hli : LinearIndependent ℝ (fun _ : Fin 1 ↦ bD i₀) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_one] at hg
    fin_cases i
    exact (smul_eq_zero.mp hg).resolve_right (bD.ne_zero i₀)
  have hmin : minimum L ≤ ‖b i₀‖ := minimum_le_norm hvL (b.ne_zero i₀)
  have hsucc : successiveMinimum D 1 ≤ ‖bD i₀‖ :=
    successiveMinimum_le_of_linearIndependent hli (fun _ ↦ hwD) (norm_nonneg _) (fun _ ↦ le_rfl)
  rw [hn, Nat.cast_one]
  calc
    minimum L * successiveMinimum D 1 ≤ ‖b i₀‖ * ‖bD i₀‖ :=
      mul_le_mul hmin hsucc (successiveMinimum_nonneg D 1) (norm_nonneg _)
    _ = 1 := hnorm_prod

/-- Poisson lower bound on `gaussianMass L s c` for vectors `c` orthogonal to all short dual
lattice vectors: if `W` is a real subspace containing `{w ∈ L* | ‖w‖ ≤ c₂ * (1 / s) * √n}` with
`c₂ > 1 / √(2π)`, then every `c ∈ Wᗮ` satisfies
`(1 - 2 * C(c₂)^n) * gaussianMass L s 0 < gaussianMass L s c`. -/
private theorem gaussianMass_gt_of_mem_orthogonal_dual
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {s c₂ : ℝ} (hs : 0 < s) (hc₂ : 1 / Real.sqrt (2 * Real.pi) < c₂)
    {W : Submodule ℝ E}
    (hW : ∀ w ∈ LinearMap.BilinForm.dualSubmodule (innerₗ E) L,
      ‖w‖ ≤ c₂ * (1 / s) * Real.sqrt (finrank ℝ E) → w ∈ W)
    {c : E} (hc : c ∈ Wᗮ) :
    (1 - 2 * (c₂ * Real.sqrt (2 * Real.pi * Real.exp 1) *
        Real.exp (-Real.pi * c₂ ^ 2)) ^ finrank ℝ E) * gaussianMass L s 0 <
      gaussianMass L s c := by
  classical
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  have : DiscreteTopology D := discreteTopology_dualSubmodule L
  have : IsZLattice ℝ D := isZLattice_dualSubmodule L
  let T : Set D := {w : D | (w : E) ∉ W}
  let Tail : Set D := {w : D | c₂ * (1 / s) * Real.sqrt (finrank ℝ E) < ‖(w : E) - 0‖}
  have hs' : 0 < 1 / s := one_div_pos.mpr hs
  have hsumD : Summable (fun w : D ↦ gaussianWeight (1 / s) (w : E)) := by
    simpa only [sub_zero] using summable_gaussianWeight D (1 / s) hs' 0
  let f : D → ℂ := fun w ↦
    (gaussianWeight (1 / s) (w : E) : ℂ) * (Real.fourierChar (-⟪c, (w : E)⟫) : ℂ)
  have hsum_f : Summable f := summable_norm_iff.mp <| by
    simpa only [f, norm_mul, Complex.norm_real, Real.norm_of_nonneg (gaussianWeight_pos _ _).le,
      Circle.norm_coe, mul_one] using hsumD
  have hre_eq : gaussianMass L s c =
      s ^ finrank ℝ E / covolume L volume * ∑' w : D, (f w).re := by
    have hp := congrArg Complex.re (gaussianMass_eq_tsum_dual L s hs c)
    rw [Complex.ofReal_re, ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.re_ofReal_mul] at hp
    rw [hp]
    congr 1
    exact Complex.reCLM.map_tsum hsum_f
  have hpt (w : D) :
      gaussianWeight (1 / s) (w : E) -
        2 * T.indicator (fun z : D ↦ gaussianWeight (1 / s) (z : E)) w ≤ (f w).re := by
    simp only [f, Complex.re_ofReal_mul]
    by_cases hw : (w : E) ∈ W
    · have hcw : ⟪c, (w : E)⟫ = 0 :=
        real_inner_comm (w : E) c ▸ (Submodule.mem_orthogonal W c).mp hc (w : E) hw
      simp [Set.indicator_of_notMem (show w ∉ T from fun h ↦ h hw), hcw]
    · rw [Set.indicator_of_mem (show w ∈ T from hw)]
      have h1 := Circle.norm_coe (Real.fourierChar (-⟪c, (w : E)⟫)) ▸
        Complex.abs_re_le_norm (Real.fourierChar (-⟪c, (w : E)⟫) : ℂ)
      nlinarith [(abs_le.mp h1).1, gaussianWeight_pos (1 / s) (w : E)]
  have hT_sub : T ⊆ Tail := fun w hw ↦ by
    simpa only [Tail, Set.mem_ofPred_eq, sub_zero] using
      lt_of_not_ge fun hle ↦ hw (hW (w : E) w.property hle)
  have hT_lt : (∑' w : T, gaussianWeight (1 / s) (w : E)) <
      (c₂ * Real.sqrt (2 * Real.pi * Real.exp 1) * Real.exp (-Real.pi * c₂ ^ 2)) ^ finrank ℝ E *
        gaussianMass D (1 / s) 0 := by
    have hsumTail : Summable (fun w : Tail ↦ gaussianWeight (1 / s) ((w.val : E) - 0)) := by
      simpa only [Function.comp_def, sub_zero] using hsumD.subtype (· ∈ Tail)
    exact ((hsumD.subtype (· ∈ T)).tsum_le_tsum_of_inj (Set.inclusion hT_sub)
      (Set.inclusion_injective hT_sub) (fun _ _ ↦ (gaussianWeight_pos _ _).le)
      (fun w ↦ by simp only [sub_zero]; rfl) hsumTail).trans_lt
      (tsum_gaussianWeight_norm_sub_gt_lt D (1 / s) hs' 0 c₂ hc₂)
  have hsum_lhs : gaussianMass D (1 / s) 0 - 2 * ∑' w : T, gaussianWeight (1 / s) (w : E) ≤
      ∑' w : D, (f w).re := by
    have hts := Summable.tsum_le_tsum hpt (hsumD.sub ((hsumD.indicator T).mul_left 2))
      (Complex.reCLM.summable hsum_f)
    rw [Summable.tsum_sub hsumD ((hsumD.indicator T).mul_left 2), tsum_mul_left,
      ← tsum_subtype T (fun z : D ↦ gaussianWeight (1 / s) (z : E))] at hts
    simpa only [gaussianMass, sub_zero] using hts
  rw [hre_eq, gaussianMass_zero_poisson_eq L s hs]
  have hfactor : 0 < s ^ finrank ℝ E / covolume L volume :=
    div_pos (pow_pos hs _) (covolume_pos L volume)
  nlinarith

/-- Foundation step toward `#1213` (the `i = 1` first-and-last successive-minimum upper bound
`λ₁(L) · λ_n(L*) ≤ n`, after [Banaszczyk1993], Theorem 2.1; not the full general-index bound
`1 ≤ λ_i(L) · λ_{n - i + 1}(L*) ≤ n` for all `1 ≤ i ≤ n`, which is not claimed here): for every
full-rank discrete lattice `L` in a finite-dimensional real inner product space `E` of dimension
`n = finrank ℝ E` (all `n ≥ 0`, including `n = 0` and `n = 1`), `λ₁(L) * λ_n(L*) ≤ n`.

The proof applies the locally verified shifted tail bound [Banaszczyk1993], Lemma 1.5(ii)
(`tsum_gaussianWeight_norm_sub_gt_lt`). Note: `manual/sources.md` currently records local
verification only for Lemma 1.5(ii); this `i = 1` transference step is not registered in
`CslibFrontierResults/`. -/
theorem minimum_mul_successiveMinimum_dual_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    minimum L *
      successiveMinimum (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (finrank ℝ E) ≤
      (finrank ℝ E : ℝ) := by
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  have : DiscreteTopology D := discreteTopology_dualSubmodule L
  have : IsZLattice ℝ D := isZLattice_dualSubmodule L
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  rcases Nat.lt_trichotomy (finrank ℝ E) 1 with hn0 | hn1 | hn2
  · rw [Nat.lt_one_iff.mp hn0, successiveMinimum_zero, mul_zero, Nat.cast_zero]
  · exact minimum_mul_successiveMinimum_dual_le_of_finrank_eq_one L hn1
  · have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
    have hDne : D ≠ ⊥ := ne_bot D
    have hmin_pos : 0 < minimum L := minimum_pos (ne_bot L)
    have hsucc_pos : 0 < successiveMinimum D (finrank ℝ E) :=
      (minimum_pos hDne).trans_le (minimum_le_successiveMinimum D hDne (by omega) le_rfl)
    by_contra hlt
    push Not at hlt
    have hc₁ : 1 / Real.sqrt (2 * Real.pi) < (3 / 5 : ℝ) := one_div_sqrt_two_pi_lt_three_fifths
    have hc₂ : 1 / Real.sqrt (2 * Real.pi) < (5 / 6 : ℝ) := hc₁.trans (by norm_num)
    have hsqrt_pos : 0 < Real.sqrt (finrank ℝ E) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hgap : (5 / 6 : ℝ) * Real.sqrt (finrank ℝ E) / successiveMinimum D (finrank ℝ E) <
        minimum L / (2 * (3 / 5 : ℝ) * Real.sqrt (finrank ℝ E)) := by
      rw [div_lt_div_iff₀ hsucc_pos (by positivity)]
      nlinarith [Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) (finrank ℝ E))]
    obtain ⟨s, hs_gt, hs_lt⟩ := exists_between hgap
    have hs : 0 < s := (div_pos (by positivity) hsucc_pos).trans hs_gt
    have h2R₁ : 2 * ((3 / 5 : ℝ) * s * Real.sqrt (finrank ℝ E)) < minimum L := by
      have h1 := (lt_div_iff₀ (by positivity : 0 < 2 * (3 / 5 : ℝ) * Real.sqrt (finrank ℝ E))).mp
        hs_lt
      linarith
    have hR₂ : (5 / 6 : ℝ) * (1 / s) * Real.sqrt (finrank ℝ E) <
        successiveMinimum D (finrank ℝ E) := by
      have h1 := (div_lt_iff₀ hsucc_pos).mp hs_gt
      have h2 : (5 / 6 : ℝ) * (1 / s) * Real.sqrt (finrank ℝ E) * s =
          (5 / 6 : ℝ) * Real.sqrt (finrank ℝ E) := by
        field_simp [hs.ne']
      nlinarith
    let W := Submodule.span ℝ
      {w : E | w ∈ D ∧ ‖w‖ ≤ (5 / 6 : ℝ) * (1 / s) * Real.sqrt (finrank ℝ E)}
    have hW_ne_top : W ≠ ⊤ := span_short_ne_top_of_lt_successiveMinimum D (by positivity) hR₂
    obtain ⟨u₀, hu₀, hu₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (fun hbot ↦ hW_ne_top (W.orthogonal_eq_bot_iff.mp hbot))
    let c : E := (minimum L / 2) • (‖u₀‖⁻¹ • u₀)
    have hc_norm : ‖c‖ = minimum L / 2 := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (half_pos hmin_pos), abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hu₀0)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀0), mul_one]
    have htail_lt : gaussianMass L s c <
        ((3 / 5 : ℝ) * Real.sqrt (2 * Real.pi * Real.exp 1) *
          Real.exp (-Real.pi * (3 / 5 : ℝ) ^ 2)) ^ finrank ℝ E * gaussianMass L s 0 := by
      have huniv : {z : L | (3 / 5 : ℝ) * s * Real.sqrt (finrank ℝ E) < ‖(z : E) - c‖} =
          Set.univ := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        by_cases hz : (z : E) = 0
        · rw [hz, zero_sub, norm_neg, hc_norm]; linarith
        · have hmin_z := minimum_le_norm z.property hz
          have htri : ‖(z : E)‖ ≤ ‖(z : E) - c‖ + ‖c‖ := by
            simpa only [sub_add_cancel] using norm_add_le ((z : E) - c) c
          linarith
      have htail := tsum_gaussianWeight_norm_sub_gt_lt L s hs c (3 / 5 : ℝ) hc₁
      rwa [huniv, tsum_univ (fun z : L ↦ gaussianWeight s ((z : E) - c))] at htail
    have hlow_gt := gaussianMass_gt_of_mem_orthogonal_dual L hs hc₂ (W := W)
      (fun w hw hwn ↦ Submodule.subset_span ⟨hw, hwn⟩)
      (c := c) (Wᗮ.smul_mem _ (Wᗮ.smul_mem _ hu₀))
    have hA₁_pow := pow_le_pow_of_le_one
      (by positivity : 0 ≤ (3 / 5 : ℝ) * Real.sqrt (2 * Real.pi * Real.exp 1) *
        Real.exp (-Real.pi * (3 / 5 : ℝ) ^ 2))
      (banaszczykConstant_lt_one hc₁).le hn2
    have hA₂_pow := pow_le_pow_of_le_one
      (by positivity : 0 ≤ (5 / 6 : ℝ) * Real.sqrt (2 * Real.pi * Real.exp 1) *
        Real.exp (-Real.pi * (5 / 6 : ℝ) ^ 2))
      (banaszczykConstant_lt_one hc₂).le hn2
    have h1lt := lt_of_mul_lt_mul_right (hlow_gt.trans htail_lt) (gaussianMass_pos L s hs 0).le
    linarith [banaszczyk_pair_sq_lt_one]

end ZLattice
