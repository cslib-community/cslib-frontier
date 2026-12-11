/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.SignWord
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Probability.Gaussian.ExpSq
import CslibFrontier.Probability.BitString.Rademacher
import CslibFrontier.Tactic.RealLog
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential Subspace-Projection Concentration on the Boolean Cube

This module proves self-contained exponential upper and lower tail bounds for the squared Euclidean
norm of orthogonal projections of uniform `{-1, +1}ⁿ` vectors (`Cslib.BitString.signWord`) onto
linear subspaces `V ⊆ EuclideanSpace ℝ (Fin n)`.

Using Gaussian linearization over `Measure.pi (fun _ : Fin d => gaussianReal 0 1)`
(`ProbabilityTheory.mgf_id_gaussianReal`, `Cslib.BitString.expect_exp_mul_sum_mul_signVal_le`, and
`ProbabilityTheory.integral_exp_mul_sq_gaussianReal`), we obtain:
`2⁻ⁿ ∑_{x ∈ {0, 1}ⁿ} exp (λ ‖proj_V (signWord x)‖²) ≤ (√(1 - 2 λ))⁻ᵈ` (`0 ≤ λ < 1 / 2`).
Applying Markov's inequality directly to `V` gives the upper tail (`card_subspace_proj_ge_le`),
while applying it to `Vᗮ` using `‖signWord y‖² = n` yields the matching exponential lower tail
`#{y | ∑_i ⟪w_i, signWord y⟫² ≤ s / 2} ≤ 2^n * exp (-s² / (32 n))`
(`card_orthonormal_sq_le_half_le`) without invoking Talagrand's inequality or Borell isoperimetry.

## Main results

* `Cslib.Communication.sum_exp_subspace_proj_le`: exponential moment bound for subspace
  projections of uniform `{-1, +1}ⁿ` vectors.
* `Cslib.Communication.card_subspace_proj_ge_le`: exponential upper tail for squared subspace
  projections of uniform `{-1, +1}ⁿ` vectors.
* `Cslib.Communication.card_orthonormal_sq_le_half_le`: exponential lower tail for projections onto
  the span of an orthonormal family via the orthogonal complement.

## References

* [A. A. Sherstov, *The Communication Complexity of Gap Hamming Distance*][Sherstov2012]
-/

public section

namespace Cslib.Communication

open BitString Finset InnerProductSpace MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

/-- Gaussian moment generating function of `gaussianReal 0 1` as an explicit integral. -/
private theorem integral_exp_mul_stdGaussian (t : ℝ) :
    ∫ z : ℝ, Real.exp (t * z) ∂(gaussianReal 0 1) = Real.exp (t ^ 2 / 2) := by
  have h := congrFun (mgf_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))) t
  simpa [mgf] using h

/-- Pointwise Boolean-cube sum bound inside the Gaussian linearization of an orthonormal
projection's exponential moment. -/
private theorem sum_exp_orthonormal_pointwise_le {n d : ℕ}
    (u : Fin d → EuclideanSpace ℝ (Fin n)) (hu : Orthonormal ℝ u)
    {lam c : ℝ} (hc2 : c ^ 2 = 2 * lam) (g : Fin d → ℝ) :
    (∑ x : BitString n, ∏ j : Fin d, Real.exp ((c * ⟪u j, signWord x⟫) * g j)) ≤
      (2 : ℝ) ^ n * ∏ j : Fin d, Real.exp (lam * g j ^ 2) := by
  let w : Fin n → ℝ := fun i => ∑ j : Fin d, g j * (u j).ofLp i
  have hrew (x : BitString n) :
      (∏ j : Fin d, Real.exp ((c * ⟪u j, signWord x⟫) * g j)) =
        Real.exp (c * ∑ i : Fin n, w i * signVal (x i)) := by
    rw [← Real.exp_sum]
    congr 1
    sum_ring [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, signWord, WithLp.ofLp_toLp,
      star_trivial, w]
  have hortho_norm : ∑ i : Fin n, (w i) ^ 2 = ∑ j : Fin d, (g j) ^ 2 := by
    have hvec : ∑ i : Fin n, (w i) ^ 2 = ‖∑ j : Fin d, g j • u j‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact sum_congr rfl fun i _ => by simp [w]
    rw [hvec, ← real_inner_self_eq_norm_sq, sum_inner]
    refine sum_congr rfl fun j _ => ?_
    rw [inner_sum, Finset.sum_eq_single j]
    · rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, hu.1 j]
      simp [sq]
    · intro j' _ hne
      rw [inner_smul_left, inner_smul_right, hu.2 hne.symm]
      simp
    · intro hnot
      exact absurd (mem_univ j) hnot
  have hexp := expect_exp_mul_sum_mul_signVal_le w c
  rw [Fintype.expect_eq_sum_div_card, BitString.card, div_le_iff₀ (by positivity)] at hexp
  simp_rw [hrew]
  refine hexp.trans_eq ?_
  rw [mul_comm, ← Real.exp_sum, hc2, hortho_norm, mul_assoc,
    mul_div_cancel_left₀ _ (by norm_num), mul_sum, Nat.cast_pow, Nat.cast_ofNat]

/-- **Exponential moment bound for orthonormal projections of uniform `{-1, +1}ⁿ` vectors**:
for any orthonormal family `u : Fin d → EuclideanSpace ℝ (Fin n)` and `0 ≤ λ < 1 / 2`,
`∑_{x : BitString n} exp (λ * ∑ j, ⟪u j, signWord x⟫²) ≤ 2^n * (√(1 - 2λ))⁻ᵈ`. -/
private theorem sum_exp_orthonormal_sq_le {n d : ℕ}
    (u : Fin d → EuclideanSpace ℝ (Fin n)) (hu : Orthonormal ℝ u)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam : lam < 1 / 2) :
    (∑ x : BitString n, Real.exp (lam * ∑ j : Fin d, ⟪u j, signWord x⟫ ^ 2)) ≤
      (2 : ℝ) ^ n * ((Real.sqrt (1 - 2 * lam))⁻¹) ^ d := by
  let γ : Measure (Fin d → ℝ) := Measure.pi (fun _ : Fin d => gaussianReal 0 1)
  let c : ℝ := Real.sqrt (2 * lam)
  have hc2 : c ^ 2 = 2 * lam := Real.sq_sqrt (by linarith)
  have hlin (x : BitString n) :
      Real.exp (lam * ∑ j : Fin d, ⟪u j, signWord x⟫ ^ 2) =
        ∫ g : Fin d → ℝ,
          (∏ j : Fin d, Real.exp ((c * ⟪u j, signWord x⟫) * g j)) ∂γ := by
    rw [integral_fintype_prod_eq_prod (μ := fun _ : Fin d => gaussianReal 0 1)
      (f := fun j z => Real.exp ((c * ⟪u j, signWord x⟫) * z))]
    simp_rw [integral_exp_mul_stdGaussian, ← Real.exp_sum, mul_sum]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [mul_pow, hc2]
    ring
  have hint_x (x : BitString n) :
      Integrable (fun g : Fin d → ℝ =>
        ∏ j : Fin d, Real.exp ((c * ⟪u j, signWord x⟫) * g j)) γ :=
    Integrable.fintype_prod (μ := fun _ : Fin d => gaussianReal 0 1) fun j =>
      integrable_exp_mul_gaussianReal (c * ⟪u j, signWord x⟫)
  have hswap :
      (∑ x : BitString n, Real.exp (lam * ∑ j : Fin d, ⟪u j, signWord x⟫ ^ 2)) =
        ∫ g : Fin d → ℝ,
          (∑ x : BitString n,
            ∏ j : Fin d, Real.exp ((c * ⟪u j, signWord x⟫) * g j)) ∂γ := by
    simp_rw [hlin]
    exact (integral_finsetSum univ fun x _ => hint_x x).symm
  have hint_rhs : Integrable (fun g : Fin d → ℝ =>
      (2 : ℝ) ^ n * ∏ j : Fin d, Real.exp (lam * g j ^ 2)) γ :=
    Integrable.const_mul (Integrable.fintype_prod (μ := fun _ : Fin d => gaussianReal 0 1) fun _ =>
      integrable_exp_mul_sq_gaussianReal (v := (1 : ℝ≥0)) (c := lam) (by simpa using hlam)) _
  rw [hswap]
  refine (integral_mono (integrable_finsetSum univ fun x _ => hint_x x) hint_rhs
    (sum_exp_orthonormal_pointwise_le u hu hc2)).trans_eq ?_
  rw [integral_const_mul, integral_fintype_prod_eq_pow (μ := gaussianReal 0 1)
    (f := fun z => Real.exp (lam * z ^ 2)),
    integral_exp_mul_sq_gaussianReal (v := (1 : ℝ≥0)) (c := lam) (by simpa using hlam)]
  simp

/-- Squared norm of `V.starProjection z` expressed via any orthonormal basis `b` of `V`. -/
private theorem norm_sq_starProjection_eq_sum_inner {n : ℕ} {ι : Type*} [Fintype ι]
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (b : OrthonormalBasis ι ℝ V)
    (z : EuclideanSpace ℝ (Fin n)) :
    ‖V.starProjection z‖ ^ 2 = ∑ j : ι, ⟪(b j : EuclideanSpace ℝ (Fin n)), z⟫ ^ 2 := by
  have hparseval := b.sum_sq_inner_right (V.orthogonalProjectionOnto z)
  have heq : ‖V.starProjection z‖ = ‖V.orthogonalProjectionOnto z‖ := rfl
  rw [heq, ← hparseval]
  refine sum_congr rfl fun j _ => ?_
  have h1 : ⟪(b j : EuclideanSpace ℝ (Fin n)), V.starProjection z⟫ =
      ⟪V.starProjection (b j : EuclideanSpace ℝ (Fin n)), z⟫ :=
    (V.inner_starProjection_left_eq_right _ _).symm
  rw [V.starProjection_eq_self_iff.mpr (b j).property] at h1
  exact congrArg (· ^ 2) h1

/-- **Subspace projection exponential moment bound**: for any linear subspace
`V : Submodule ℝ (EuclideanSpace ℝ (Fin n))` and `0 ≤ λ < 1 / 2`,
`∑_{x : BitString n} exp (λ * ‖V.starProjection (signWord x)‖²) ≤
  2^n * (√(1 - 2λ)) ^ (-finrank V)`. -/
theorem sum_exp_subspace_proj_le {n : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam : lam < 1 / 2) :
    (∑ x : BitString n, Real.exp (lam * ‖V.starProjection (signWord x)‖ ^ 2)) ≤
      (2 : ℝ) ^ n * ((Real.sqrt (1 - 2 * lam))⁻¹) ^ Module.finrank ℝ V := by
  let b := stdOrthonormalBasis ℝ V
  let u : Fin (Module.finrank ℝ V) → EuclideanSpace ℝ (Fin n) := fun j => (b j : _)
  have hu : Orthonormal ℝ u :=
    ⟨fun j => b.orthonormal.1 j, fun {j₁ j₂} hne => b.orthonormal.2 hne⟩
  simp_rw [norm_sq_starProjection_eq_sum_inner V b]
  exact sum_exp_orthonormal_sq_le u hu hlam0 hlam

/-- Upper tail for the squared norm of a subspace projection of a uniform `{-1, +1}ⁿ` vector. -/
theorem card_subspace_proj_ge_le {n : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) {lam t : ℝ}
    (hlam0 : 0 ≤ lam) (hlam : lam < 1 / 2) :
    (#{x : BitString n | t ≤ ‖V.starProjection (signWord x)‖ ^ 2} : ℝ) ≤
      (2 : ℝ) ^ n * ((Real.sqrt (1 - 2 * lam))⁻¹) ^ Module.finrank ℝ V * Real.exp (-lam * t) := by
  have hmarkov :
      (#{x : BitString n | t ≤ ‖V.starProjection (signWord x)‖ ^ 2} : ℝ) *
        Real.exp (lam * t) ≤
      ∑ x : BitString n, Real.exp (lam * ‖V.starProjection (signWord x)‖ ^ 2) := by
    calc (#{x : BitString n | t ≤ ‖V.starProjection (signWord x)‖ ^ 2} : ℝ) *
            Real.exp (lam * t)
        = ∑ _x ∈ univ.filter (fun x : BitString n => t ≤ ‖V.starProjection (signWord x)‖ ^ 2),
            Real.exp (lam * t) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ univ.filter (fun x : BitString n => t ≤ ‖V.starProjection (signWord x)‖ ^ 2),
            Real.exp (lam * ‖V.starProjection (signWord x)‖ ^ 2) :=
          sum_le_sum fun x hx =>
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mem_filter.mp hx).2 hlam0)
      _ ≤ ∑ x : BitString n, Real.exp (lam * ‖V.starProjection (signWord x)‖ ^ 2) :=
          sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le
  have hbound := hmarkov.trans (sum_exp_subspace_proj_le V hlam0 hlam)
  calc (#{x : BitString n | t ≤ ‖V.starProjection (signWord x)‖ ^ 2} : ℝ)
      = (#{x : BitString n | t ≤ ‖V.starProjection (signWord x)‖ ^ 2} : ℝ) *
          Real.exp (lam * t) * Real.exp (-lam * t) := by
            rw [mul_assoc, ← Real.exp_add]
            simp
    _ ≤ (2 : ℝ) ^ n * ((Real.sqrt (1 - 2 * lam))⁻¹) ^ Module.finrank ℝ V * Real.exp (-lam * t) :=
          mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le

/-- Elementary bound `(√(1 - 2 λ))⁻¹ ≤ exp (λ + 2 λ²)` for `0 ≤ λ ≤ 1 / 6`. -/
private theorem inv_sqrt_one_sub_two_mul_le_exp {lam : ℝ} (h0 : 0 ≤ lam) (h6 : lam ≤ 1 / 6) :
    (Real.sqrt (1 - 2 * lam))⁻¹ ≤ Real.exp (lam + 2 * lam ^ 2) := by
  have h12 : 0 < 1 - 2 * lam := by linarith
  have hpoly : 1 ≤
      (1 - 2 * lam) * (1 + (2 * lam + 4 * lam ^ 2) + (2 * lam + 4 * lam ^ 2) ^ 2 / 2) := by
    nlinarith [sq_nonneg lam]
  have hexp_ge := Real.quadratic_le_exp_of_nonneg (x := 2 * lam + 4 * lam ^ 2) (by positivity)
  have hmul : 1 ≤ (1 - 2 * lam) * Real.exp (2 * lam + 4 * lam ^ 2) :=
    hpoly.trans (mul_le_mul_of_nonneg_left hexp_ge h12.le)
  real_log [hmul]

/-- Squared norm of projection onto the span of an orthonormal family `w`. -/
private theorem norm_sq_starProjection_span_orthonormal {n s : ℕ}
    (w : Fin s → EuclideanSpace ℝ (Fin n)) (hw : Orthonormal ℝ w)
    (z : EuclideanSpace ℝ (Fin n)) :
    ‖(Submodule.span ℝ (Set.range w)).starProjection z‖ ^ 2 = ∑ i : Fin s, ⟪w i, z⟫ ^ 2 := by
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (Set.range w)
  let bV : OrthonormalBasis (Fin s) ℝ V :=
    OrthonormalBasis.mkOfOrthogonalEqBot
      (v := fun i => (⟨w i, Submodule.subset_span (Set.mem_range_self i)⟩ : V))
      ⟨fun i => hw.1 i, fun {i j} hne => hw.2 hne⟩
      (by
        rw [Submodule.orthogonal_eq_bot_iff]
        ext ⟨u, hu⟩
        simp only [Submodule.mem_top, iff_true]
        refine Submodule.span_induction ?_ (Submodule.zero_mem _)
          (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb)
          (fun r _ _ ha => Submodule.smul_mem _ r ha) hu
        rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span (Set.mem_range_self i))
  rw [norm_sq_starProjection_eq_sum_inner V bV]
  refine sum_congr rfl fun i _ => ?_
  have hcoe : (bV i : EuclideanSpace ℝ (Fin n)) = w i :=
    congrArg Subtype.val (congrFun (OrthonormalBasis.coe_of_orthogonal_eq_bot_mk _ _) i)
  rw [hcoe]

/-- **Lower tail for orthonormal projections on `{-1, +1}ⁿ` via the orthogonal complement**:
for any orthonormal family `w : Fin s → EuclideanSpace ℝ (Fin n)` (`0 < s ≤ n`),
`#{y : BitString n | ∑ i, ⟪w i, signWord y⟫² ≤ s / 2} ≤ 2^n * exp (-s² / (32 n))`. -/
theorem card_orthonormal_sq_le_half_le {n s : ℕ} (hn : 0 < n) (hs : 0 < s)
    (w : Fin s → EuclideanSpace ℝ (Fin n)) (hw : Orthonormal ℝ w) :
    (#{y : BitString n | ∑ i : Fin s, ⟪w i, signWord y⟫ ^ 2 ≤ (s : ℝ) / 2} : ℝ) ≤
      (2 : ℝ) ^ n * Real.exp (-((s : ℝ) ^ 2 / (32 * n))) := by
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (Set.range w)
  have hdimV : Module.finrank ℝ V = s := by
    rw [finrank_span_eq_card hw.linearIndependent, Fintype.card_fin]
  have hdim_sum : Module.finrank ℝ V + Module.finrank ℝ Vᗮ = n := by
    simpa [finrank_euclideanSpace_fin] using Submodule.finrank_add_finrank_orthogonal V
  have hsn : s ≤ n := by omega
  have hdim_orth : Module.finrank ℝ Vᗮ = n - s := by omega
  have hsub :
      (univ.filter fun y : BitString n => ∑ i : Fin s, ⟪w i, signWord y⟫ ^ 2 ≤ (s : ℝ) / 2) ⊆
      (univ.filter fun y : BitString n =>
        (n : ℝ) - (s : ℝ) / 2 ≤ ‖Vᗮ.starProjection (signWord y)‖ ^ 2) := by
    intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    have hpyth := Submodule.norm_sq_eq_add_norm_sq_starProjection (signWord y) V
    rw [norm_signWord_sq, Fintype.card_fin, norm_sq_starProjection_span_orthonormal w hw] at hpyth
    linarith
  have hcard_le :
      (#{y : BitString n | ∑ i : Fin s, ⟪w i, signWord y⟫ ^ 2 ≤ (s : ℝ) / 2} : ℝ) ≤
      (#{y : BitString n | (n : ℝ) - (s : ℝ) / 2 ≤ ‖Vᗮ.starProjection (signWord y)‖ ^ 2} : ℝ) :=
    Nat.cast_le.mpr (card_le_card hsub)
  set lam : ℝ := (s : ℝ) / (8 * n)
  have hNR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsnR : (s : ℝ) ≤ n := Nat.cast_le.mpr hsn
  have hlam0 : 0 ≤ lam := by positivity
  have hlam6 : lam ≤ 1 / 6 := by
    dsimp only [lam]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hupper := card_subspace_proj_ge_le Vᗮ (t := (n : ℝ) - (s : ℝ) / 2) hlam0 (by linarith)
  rw [hdim_orth] at hupper
  refine hcard_le.trans (hupper.trans ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h12 : 0 < 1 - 2 * lam := by linarith
  have hns : ((n - s : ℕ) : ℝ) = (n : ℝ) - s := Nat.cast_sub hsn
  have hcalc : ((n : ℝ) - s) * (lam + 2 * lam ^ 2) + (-lam * ((n : ℝ) - s / 2)) ≤
      -((s : ℝ) ^ 2 / (32 * n)) := by
    have h : ((n : ℝ) - s) * (lam + 2 * lam ^ 2) + (-lam * ((n : ℝ) - s / 2)) =
        -((s : ℝ) ^ 2 / (32 * n)) - (s : ℝ) ^ 3 / (32 * n ^ 2) := by
      dsimp only [lam]
      field_simp
      ring
    linarith [h, show (0 : ℝ) ≤ (s : ℝ) ^ 3 / (32 * (n : ℝ) ^ 2) by positivity]
  real_log [inv_sqrt_one_sub_two_mul_le_exp hlam0 hlam6, hns, hcalc]

end Cslib.Communication
