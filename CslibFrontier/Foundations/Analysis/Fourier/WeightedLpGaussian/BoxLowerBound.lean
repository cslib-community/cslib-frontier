/-
Copyright (c) 2027 Nick Sullivan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nick Sullivan
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Fourier.WeightedLpGaussian.Basic
public import CslibFrontier.Foundations.Analysis.Fourier.WeightedLpGaussian.SharpDirichletCore

import CslibFrontier.Foundations.Analysis.Fourier.WeightedLpGaussian.ExactGaussianLargeY
import CslibFrontier.Foundations.Analysis.Fourier.WeightedLpGaussian.ExactGaussianSmallY
import CslibFrontier.Foundations.Analysis.Fourier.WeightedLpGaussian.ExactGaussianSmallYCore
import CslibFrontier.Foundations.Analysis.Fourier.WeightedLpGaussian.SharpDirichletWeightedLp
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted-`L^p` Singular Fourier Lower Bound for `D`-Dimensional Gaussian Box Approximations

Combines the uniform-in-scale 1D periodized Gaussian weighted-`L^p` upper bound
(`periodicGaussian1D_weighted_lp_le`) with the sharp 1D Dirichlet kernel lower bound
(`dirichlet_weighted_lp_sharp_ge`) under the singular tensor weight `∏ r, |θ r| ^ (p - 1)`
(`0 < p < 1`) to obtain an unconditional lower bound on the number of complex-modulated diagonal
Gaussian atoms needed to approximate the `D`-dimensional discrete box indicator `[0, B)^D ∩ ℤ^D`
in `ℓ¹(ℤ^D)` under bounded total weight `∑ k, ‖w k‖ ≤ W_max`.

Because `0 < p < 1`, the `L^p` quasi-norm subadditivity `(a + b) ^ p ≤ a ^ p + b ^ p` together
with Hölder's inequality (`∑ ‖w k‖ ^ p ≤ N ^ (1 - p) * (∑ ‖w k‖) ^ p`) defeats arbitrary complex
phase cancellation across atoms.

## Main definitions

* `Cslib.Analysis.Fourier.WeightedLpGaussian.complexDiagAtom`: `D`-dimensional complex-modulated
  diagonal Gaussian atom on `ℝ^D`.
* `Cslib.Analysis.Fourier.WeightedLpGaussian.complexDiagSuperposition`: finite complex linear
  combination of diagonal Gaussian atoms on `ℤ^D`.
* `Cslib.Analysis.Fourier.WeightedLpGaussian.boxIndicatorC`: complex indicator of `[0, B)^D ∩ ℤ^D`.

## Main results

* `Cslib.Analysis.Fourier.WeightedLpGaussian.periodicGaussian1D_weighted_lp_le`: uniform-in-scale
  1D periodic Gaussian weighted-`L^p` upper bound `≤ lpGaussianConst p` for all `y > 0`,
  `0 < p < 1`, and arbitrary shift `ξ ∈ ℝ`.
* `Cslib.Analysis.Fourier.WeightedLpGaussian.complexDiag_weighted_lp_bound`: weighted-`L^p`
  inequality linking the Dirichlet product lower bound, `ℓ¹` approximation error `ε`, total weight
  `W_max`, and atom count `N`.
* `Cslib.Analysis.Fourier.WeightedLpGaussian.bounded_total_weight_complex_term_lower_bound`:
  explicit lower bound on `N` in terms of `lpDirichletLowerSharp B p / lpGaussianConst p`.

## References

Original weighted-`L^p` quasi-norm Fourier cancellation lower bound built on Mathlib's Poisson
summation, Bochner product integral, and power-mean inequality libraries.
-/

public section

noncomputable section

open Real MeasureTheory Set Filter BigOperators Complex
open scoped Real Nat Topology

namespace Cslib.Analysis.Fourier.WeightedLpGaussian

/-! ### Core `D`-dimensional definitions -/

/-- `D`-dimensional complex-modulated diagonal Gaussian atom on `ℝ^D`. -/
@[expose] def complexDiagAtom {D : ℕ} (y c ξ : Fin D → ℝ) (z : Fin D → ℝ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) * ((∑ r : Fin D, y r * (z r - c r) ^ 2 : ℝ) : ℂ) +
    2 * (Real.pi : ℂ) * Complex.I * ((∑ r : Fin D, (z r - c r) * ξ r : ℝ) : ℂ))

/-- Finite complex superposition of `N` diagonal Gaussian atoms evaluated on `ℤ^D`. -/
@[expose] def complexDiagSuperposition {N D : ℕ} (w : Fin N → ℂ) (y c ξ : Fin N → Fin D → ℝ)
    (z : Fin D → ℤ) : ℂ :=
  ∑ k : Fin N, w k * complexDiagAtom (y k) (c k) (ξ k) (fun r => (z r : ℝ))

/-- Complex indicator function of the discrete box `{0, ..., B - 1}^D ⊆ ℤ^D`. -/
@[expose] def boxIndicatorC {D : ℕ} (B : ℕ) (z : Fin D → ℤ) : ℂ :=
  if ∀ r : Fin D, (0 : ℤ) ≤ z r ∧ z r < (B : ℤ) then 1 else 0

/-! ### Uniform-in-scale 1D periodic Gaussian weighted-`L^p` upper bound -/

/-- **Uniform-in-scale 1D periodic Gaussian weighted-`L^p` upper bound**: for every variance
`y > 0`, exponent `0 < p < 1`, and arbitrary shift `ξ ∈ ℝ`,
`∫ θ in [-1 / 2, 1 / 2], periodicGaussian1D y ξ θ ^ p * |θ| ^ (p - 1) ≤ lpGaussianConst p`. -/
theorem periodicGaussian1D_weighted_lp_le {y p : ℝ} (hy : 0 < y) (hp0 : 0 < p) (hp1 : p < 1)
    (ξ : ℝ) :
    ∫ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), (periodicGaussian1D y ξ θ) ^ p * |θ| ^ (p - 1) ≤
      lpGaussianConst p := by
  by_cases hyl : (5 / 4 : ℝ) ≤ y
  · exact periodicGaussian1D_weighted_lp_le_large_y hyl hp0 hp1 ξ
  · exact (periodicGaussian1D_weighted_lp_le_center hy hp0 hp1 ξ).trans
      (periodicGaussian1D_weighted_lp_le_small_y_zero hy (le_of_not_ge hyl) hp0 hp1)

/-! ### One-dimensional Fourier modulus bound via Poisson summation -/

private def diagTerm1D (y c ξ θ : ℝ) (z : ℤ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) * ((y * ((z : ℝ) - c) ^ 2 : ℝ) : ℂ) +
    2 * (Real.pi : ℂ) * Complex.I * ((((z : ℝ) - c) * ξ : ℝ) : ℂ)) *
  Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (((z : ℝ) * θ : ℝ) : ℂ))

private lemma complexDiagAtom_1d_fourier_norm_le {y : ℝ} (hy : 0 < y) (c ξ θ : ℝ) :
    ‖∑' z : ℤ, Complex.exp (-(Real.pi : ℂ) * ((y * ((z : ℝ) - c) ^ 2 : ℝ) : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * ((((z : ℝ) - c) * ξ : ℝ) : ℂ)) *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((z : ℝ) * θ : ℂ))‖ ≤
      periodicGaussian1D y ξ θ := by
  let b : ℂ := (y : ℂ) * (c : ℂ) + Complex.I * ((ξ - θ : ℝ) : ℂ)
  let D : ℂ := -(Real.pi : ℂ) * ((y * c ^ 2 : ℝ) : ℂ) -
    2 * (Real.pi : ℂ) * Complex.I * ((c * ξ : ℝ) : ℂ)
  have hterm1 : ∀ z : ℤ,
      Complex.exp (-(Real.pi : ℂ) * ((y * ((z : ℝ) - c) ^ 2 : ℝ) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * ((((z : ℝ) - c) * ξ : ℝ) : ℂ)) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((z : ℝ) * θ : ℂ)) =
      Complex.exp D * Complex.exp (-(Real.pi : ℂ) * (y : ℂ) * (z : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * b * (z : ℂ)) := fun z => by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    dsimp [D, b]
    push_cast
    ring
  have hsqrt : (1 : ℂ) / (y : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt y : ℂ)⁻¹) := by
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hhalf, ← Complex.ofReal_cpow hy.le, ← Real.sqrt_eq_rpow, one_div]
  let g : ℤ → ℂ := fun m => Complex.exp D * ((Real.sqrt y : ℂ)⁻¹ *
    Complex.exp (-(Real.pi : ℂ) / (y : ℂ) * ((m : ℂ) + Complex.I * b) ^ 2))
  have htsum : (∑' z : ℤ, Complex.exp (-(Real.pi : ℂ) * ((y * ((z : ℝ) - c) ^ 2 : ℝ) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * ((((z : ℝ) - c) * ξ : ℝ) : ℂ)) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((z : ℝ) * θ : ℂ))) = ∑' m : ℤ, g m := by
    rw [tsum_congr hterm1, tsum_mul_left,
      Complex.tsum_exp_neg_quadratic (a := (y : ℂ)) (by simpa using hy) b, hsqrt,
      ← tsum_mul_left, ← tsum_mul_left]
  have hg_norm : ∀ m : ℤ, ‖g m‖ =
      (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * (θ - ξ + (m : ℝ)) ^ 2 / y) := fun m => by
    have hW : (m : ℂ) + Complex.I * b =
        (((θ - ξ + (m : ℝ)) : ℝ) : ℂ) + Complex.I * ((y * c : ℝ) : ℂ) := by
      dsimp [b]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    have hDW : (D + -(Real.pi : ℂ) / (y : ℂ) * ((m : ℂ) + Complex.I * b) ^ 2).re =
        -Real.pi * (θ - ξ + (m : ℝ)) ^ 2 / y := by
      have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
      have hexp_eq : D + -(Real.pi : ℂ) / (y : ℂ) * ((m : ℂ) + Complex.I * b) ^ 2 =
          (((-Real.pi * (θ - ξ + (m : ℝ)) ^ 2 / y : ℝ)) : ℂ) +
            Complex.I *
              (((-2 * Real.pi * (c * ξ) - 2 * Real.pi * (θ - ξ + (m : ℝ)) * c : ℝ)) : ℂ) := by
        rw [hW]
        dsimp [D]
        push_cast
        field_simp [hyC]
        ring_nf
        rw [Complex.I_sq]
        ring
      rw [hexp_eq]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have hrew : g m = (Real.sqrt y : ℂ)⁻¹ *
        Complex.exp (D + -(Real.pi : ℂ) / (y : ℂ) * ((m : ℂ) + Complex.I * b) ^ 2) := by
      dsimp [g]
      rw [← mul_left_comm, ← Complex.exp_add]
    rw [hrew, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.sqrt_pos.mpr hy), Complex.norm_exp, hDW]
  have hsumm_norm : Summable (fun m : ℤ => ‖g m‖) := by
    refine ((summable_shifted_gaussian (div_pos Real.pi_pos hy) (ξ - θ)).mul_left
      (Real.sqrt y)⁻¹).congr fun m => ?_
    rw [hg_norm m]
    congr 2
    field_simp [hy.ne']
    ring
  rw [htsum]
  exact (norm_tsum_le_tsum_norm hsumm_norm).trans_eq (tsum_congr hg_norm)

/-! ### Product summability, Fourier identities, and Hölder inequalities -/

private lemma complexDiagAtom_eq_prod {D : ℕ} (y c ξ : Fin D → ℝ) (z : Fin D → ℝ) :
    complexDiagAtom y c ξ z = ∏ r : Fin D,
      Complex.exp (-(Real.pi : ℂ) * ((y r * (z r - c r) ^ 2 : ℝ) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (((z r - c r) * ξ r : ℝ) : ℂ)) := by
  unfold complexDiagAtom
  rw [← Complex.exp_sum, Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]

private lemma norm_exp_neg_two_pi_I_mul (x : ℝ) :
    ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]; simp

private lemma norm_diagTerm1D (y c ξ θ : ℝ) (z : ℤ) :
    ‖diagTerm1D y c ξ θ z‖ = Real.exp (-(Real.pi * y) * ((z : ℝ) - c) ^ 2) := by
  unfold diagTerm1D
  rw [norm_mul, norm_exp_neg_two_pi_I_mul, mul_one,
    show -(Real.pi : ℂ) * ((y * ((z : ℝ) - c) ^ 2 : ℝ) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * ((((z : ℝ) - c) * ξ : ℝ) : ℂ) =
      (((-(Real.pi * y) * ((z : ℝ) - c) ^ 2 : ℝ)) : ℂ) +
        Complex.I * ((2 * Real.pi * (((z : ℝ) - c) * ξ) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]

private lemma summable_norm_diagTerm1D {y : ℝ} (hy : 0 < y) (c ξ θ : ℝ) :
    Summable (fun z : ℤ => ‖diagTerm1D y c ξ θ z‖) :=
  (summable_shifted_gaussian (mul_pos Real.pi_pos hy) c).congr fun z =>
    (norm_diagTerm1D y c ξ θ z).symm

private lemma summable_fin_prod_of_summable {D : ℕ} {f : Fin D → ℤ → ℝ}
    (hf : ∀ i, Summable (f i)) (hnonneg : ∀ i n, 0 ≤ f i n) :
    Summable (fun z : Fin D → ℤ => ∏ i : Fin D, f i (z i)) := by
  induction D with
  | zero => exact Summable.of_finite
  | succ D ih =>
      let e : ℤ × (Fin D → ℤ) ≃ (Fin (D + 1) → ℤ) := Fin.consEquiv (fun _ => ℤ)
      let g : (Fin D → ℤ) → ℝ := fun z => ∏ i : Fin D, f i.succ (z i)
      have hrest : Summable g := ih (fun i => hf i.succ) (fun i n => hnonneg i.succ n)
      have hpair : Summable (fun p : ℤ × (Fin D → ℤ) => f 0 p.1 * g p.2) :=
        Summable.mul_of_nonneg (hf 0) hrest (hnonneg 0)
          (fun z => Finset.prod_nonneg fun i _ => hnonneg i.succ (z i))
      exact (hpair.comp_injective e.symm.injective).congr fun z => by
        simp [e, g, Fin.consEquiv_symm_apply, Fin.tail, Fin.prod_univ_succ]

private lemma tsum_fin_prod_norm {D : ℕ} {f : Fin D → ℤ → ℂ}
    (hf : ∀ r : Fin D, Summable (fun n : ℤ => ‖f r n‖)) :
    (∑' z : Fin D → ℤ, ∏ r : Fin D, f r (z r)) = ∏ r : Fin D, ∑' n : ℤ, f r n := by
  induction D with
  | zero => simp
  | succ D ih =>
      let e : ℤ × (Fin D → ℤ) ≃ (Fin (D + 1) → ℤ) := Fin.consEquiv (fun _ => ℤ)
      let g : (Fin D → ℤ) → ℂ := fun z' => ∏ r : Fin D, f r.succ (z' r)
      have hgnorm : Summable (fun z' : Fin D → ℤ => ‖g z'‖) :=
        (summable_fin_prod_of_summable (fun r => hf r.succ) (fun _ _ => norm_nonneg _)).congr
          fun z' => by simp [g, norm_prod]
      have hpair : Summable (fun p : ℤ × (Fin D → ℤ) => f 0 p.1 * g p.2) :=
        Summable.of_norm ((Summable.mul_of_nonneg (hf 0) hgnorm (fun _ => norm_nonneg _)
          (fun _ => norm_nonneg _)).congr fun p => (norm_mul _ _).symm)
      calc (∑' z : Fin (D + 1) → ℤ, ∏ r : Fin (D + 1), f r (z r))
          = ∑' p : ℤ × (Fin D → ℤ), f 0 p.1 * g p.2 := by
              rw [← Equiv.tsum_eq e]
              exact tsum_congr fun ⟨n, z'⟩ => by simp [e, g, Fin.prod_univ_succ]
        _ = ∑' n : ℤ, ∑' z' : Fin D → ℤ, f 0 n * g z' := hpair.tsum_prod
        _ = (∑' n : ℤ, f 0 n) * ∑' z' : Fin D → ℤ, g z' := by
              simp_rw [tsum_mul_left]; rw [tsum_mul_right]
        _ = ∏ r : Fin (D + 1), ∑' n : ℤ, f r n := by
              rw [ih (fun r => hf r.succ), Fin.prod_univ_succ]

private lemma diagAtomFourierTerm_eq_prod {D : ℕ} (y c ξ θ : Fin D → ℝ) (z : Fin D → ℤ) :
    complexDiagAtom y c ξ (fun r => (z r : ℝ)) *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        (((∑ r : Fin D, (z r : ℝ) * θ r : ℝ) : ℂ))) =
      ∏ r : Fin D, diagTerm1D (y r) (c r) (ξ r) (θ r) (z r) := by
  rw [complexDiagAtom_eq_prod, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun r _ => by simp [diagTerm1D]

private lemma summable_diagAtomFourier {D : ℕ} {y c ξ θ : Fin D → ℝ} (hy : ∀ r, 0 < y r) :
    Summable (fun z : Fin D → ℤ => complexDiagAtom y c ξ (fun r => (z r : ℝ)) *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        (((∑ r : Fin D, (z r : ℝ) * θ r : ℝ) : ℂ)))) := by
  refine Summable.of_norm ((summable_fin_prod_of_summable
    (fun r => summable_norm_diagTerm1D (hy r) (c r) (ξ r) (θ r))
    (fun _ _ => norm_nonneg _)).congr fun z => ?_)
  rw [diagAtomFourierTerm_eq_prod, norm_prod]

private lemma complexDiagSuperposition_fourier_eq {N D : ℕ} {w : Fin N → ℂ}
    {y c ξ : Fin N → Fin D → ℝ} (hy : ∀ k r, 0 < y k r) (θ : Fin D → ℝ) :
    (∑' z : Fin D → ℤ, complexDiagSuperposition w y c ξ z *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        (((∑ r : Fin D, (z r : ℝ) * θ r : ℝ) : ℂ)))) =
    ∑ k : Fin N, w k * ∏ r : Fin D, ∑' z : ℤ, diagTerm1D (y k r) (c k r) (ξ k r) (θ r) z := by
  let E : (Fin D → ℤ) → ℂ := fun z =>
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (((∑ r : Fin D, (z r : ℝ) * θ r : ℝ) : ℂ)))
  have hsuper : (fun z : Fin D → ℤ => complexDiagSuperposition w y c ξ z * E z) =
      fun z => ∑ k : Fin N, w k *
        (complexDiagAtom (y k) (c k) (ξ k) (fun r => (z r : ℝ)) * E z) := funext fun z => by
    simp [complexDiagSuperposition, Finset.sum_mul, mul_assoc]
  rw [show (∑' z : Fin D → ℤ, complexDiagSuperposition w y c ξ z * E z) = _ from rfl, hsuper,
    Summable.tsum_finsetSum (fun k _ => (summable_diagAtomFourier (hy k)).mul_left (w k))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tsum_mul_left]
  congr 1
  rw [tsum_congr (fun z => diagAtomFourierTerm_eq_prod (y k) (c k) (ξ k) θ z)]
  exact tsum_fin_prod_norm (fun r => summable_norm_diagTerm1D (hy k r) (c k r) (ξ k r) (θ r))

private lemma boxIndicatorC_support {D : ℕ} (B : ℕ) :
    ∃ s : Finset (Fin D → ℤ),
      (∀ z : Fin D → ℤ, z ∈ s ↔ ∀ r, (0 : ℤ) ≤ z r ∧ z r < (B : ℤ)) ∧
      s = Fintype.piFinset (fun _ : Fin D => (Finset.range B).image (fun n : ℕ => (n : ℤ))) := by
  classical
  let sℤ : Finset ℤ := (Finset.range B).image (fun n : ℕ => (n : ℤ))
  refine ⟨Fintype.piFinset (fun _ : Fin D => sℤ), fun z => ?_, rfl⟩
  rw [Fintype.mem_piFinset]
  refine forall_congr' fun r => ⟨fun hr => ?_, fun hr => ?_⟩
  · rcases Finset.mem_image.mp hr with ⟨n, hn, hnr⟩
    have := Finset.mem_range.mp hn; omega
  · refine Finset.mem_image.mpr ⟨(z r).toNat, Finset.mem_range.mpr ?_, Int.toNat_of_nonneg hr.1⟩
    have := Int.toNat_of_nonneg hr.1; omega

private lemma boxIndicatorC_fourier_eq_prod_dirichletKernelC {D : ℕ} (B : ℕ) (θ : Fin D → ℝ) :
    (∑' z : Fin D → ℤ, boxIndicatorC B z *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        (((∑ r : Fin D, (z r : ℝ) * θ r : ℝ) : ℂ)))) =
    ∏ r : Fin D, dirichletKernelC B (θ r) := by
  classical
  obtain ⟨s, hmem, hs_eq⟩ := boxIndicatorC_support (D := D) B
  rw [tsum_eq_sum (s := s) fun z hz => by
    simp [boxIndicatorC, show ¬ (∀ r, (0 : ℤ) ≤ z r ∧ z r < (B : ℤ)) from fun h =>
      hz ((hmem z).mpr h)]]
  calc ∑ z ∈ s, boxIndicatorC B z *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
          (((∑ r : Fin D, (z r : ℝ) * θ r : ℝ) : ℂ)))
      = ∑ z ∈ s, ∏ r : Fin D, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
          ((z r : ℝ) : ℂ) * (θ r : ℂ)) := Finset.sum_congr rfl fun z hz => by
        have hbox : boxIndicatorC B z = 1 := by simp [boxIndicatorC, (hmem z).mp hz]
        rw [hbox, one_mul, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
        exact Finset.prod_congr rfl fun r _ => by congr 1; push_cast; ring
    _ = ∏ r : Fin D, ∑ w ∈ (Finset.range B).image (fun n : ℕ => (n : ℤ)),
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((w : ℝ) : ℂ) * (θ r : ℂ)) := by
        rw [hs_eq]
        exact Finset.sum_prod_piFinset ((Finset.range B).image (fun n : ℕ => (n : ℤ)))
          (fun r w => Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((w : ℝ) : ℂ) * (θ r : ℂ)))
    _ = ∏ r : Fin D, dirichletKernelC B (θ r) := Finset.prod_congr rfl fun r _ => by
        rw [Finset.sum_image (fun _ _ _ _ h => Nat.cast_injective h)]
        unfold dirichletKernelC
        exact Finset.sum_congr rfl fun n _ => by
          simp only [Int.cast_natCast, Complex.ofReal_natCast]

private lemma norm_fourier_sub_prod_le {D N B : ℕ}
    (w : Fin N → ℂ) (y c ξ : Fin N → Fin D → ℝ) (hy : ∀ k r, 0 < y k r) (θ : Fin D → ℝ) :
    ‖(∑' z : Fin D → ℤ, complexDiagSuperposition w y c ξ z *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        (((∑ r : Fin D, (z r : ℝ) * θ r : ℝ) : ℂ)))) -
      ∏ r : Fin D, dirichletKernelC B (θ r)‖ ≤
    ∑' z : Fin D → ℤ, ‖complexDiagSuperposition w y c ξ z - boxIndicatorC B z‖ := by
  let E : (Fin D → ℤ) → ℂ := fun z =>
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (((∑ r : Fin D, (z r : ℝ) * θ r : ℝ) : ℂ)))
  have hE : ∀ z, ‖E z‖ = 1 := fun z => norm_exp_neg_two_pi_I_mul _
  have hsumG : Summable (fun z : Fin D → ℤ => complexDiagSuperposition w y c ξ z * E z) := by
    have hfun : (fun z : Fin D → ℤ => complexDiagSuperposition w y c ξ z * E z) =
        fun z => ∑ k : Fin N, w k *
          (complexDiagAtom (y k) (c k) (ξ k) (fun r => (z r : ℝ)) * E z) := funext fun z => by
      simp [complexDiagSuperposition, Finset.sum_mul, mul_assoc]
    rw [hfun]
    exact summable_sum fun k _ => (summable_diagAtomFourier (hy k)).mul_left (w k)
  obtain ⟨s, hmem, _⟩ := boxIndicatorC_support (D := D) B
  have hsumBox : Summable (fun z : Fin D → ℤ => boxIndicatorC B z * E z) :=
    summable_of_ne_finset_zero (s := s) fun z hz => by
      simp [boxIndicatorC, show ¬ (∀ r, (0 : ℤ) ≤ z r ∧ z r < (B : ℤ)) from fun h =>
        hz ((hmem z).mpr h)]
  have hsumDiffNorm : Summable (fun z : Fin D → ℤ =>
      ‖(complexDiagSuperposition w y c ξ z - boxIndicatorC B z) * E z‖) := by
    have hGnorm : Summable (fun z : Fin D → ℤ => ‖complexDiagSuperposition w y c ξ z‖) := by
      have hdom : Summable (fun z : Fin D → ℤ =>
          ∑ k : Fin N, ‖w k‖ *
            ∏ r : Fin D, Real.exp (-(Real.pi * y k r) * ((z r : ℝ) - c k r) ^ 2)) :=
        summable_sum (s := (Finset.univ : Finset (Fin N))) fun k _ =>
          (summable_fin_prod_of_summable
            (fun r => summable_shifted_gaussian (mul_pos Real.pi_pos (hy k r)) (c k r))
            (fun _ _ => (Real.exp_pos _).le)).mul_left ‖w k‖
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => ?_) hdom
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [norm_mul, complexDiagAtom_eq_prod, norm_prod]
      gcongr with r
      rw [show -(Real.pi : ℂ) * ((y k r * ((z r : ℝ) - c k r) ^ 2 : ℝ) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * ((((z r : ℝ) - c k r) * ξ k r : ℝ) : ℂ) =
        (((-(Real.pi * y k r) * ((z r : ℝ) - c k r) ^ 2 : ℝ)) : ℂ) +
          Complex.I * ((2 * Real.pi * (((z r : ℝ) - c k r) * ξ k r) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, le_rfl]
    have hBnorm : Summable (fun z : Fin D → ℤ => ‖boxIndicatorC B z‖) :=
      summable_of_ne_finset_zero (s := s) fun z hz => by
        simp [boxIndicatorC, show ¬ (∀ r, (0 : ℤ) ≤ z r ∧ z r < (B : ℤ)) from fun h =>
          hz ((hmem z).mpr h)]
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => ?_) (hGnorm.add hBnorm)
    rw [norm_mul, hE z, mul_one]; exact norm_sub_le _ _
  have hdiff : (∑' z : Fin D → ℤ, complexDiagSuperposition w y c ξ z * E z) -
      ∏ r : Fin D, dirichletKernelC B (θ r) =
      ∑' z : Fin D → ℤ, (complexDiagSuperposition w y c ξ z - boxIndicatorC B z) * E z := by
    rw [← boxIndicatorC_fourier_eq_prod_dirichletKernelC B θ, ← Summable.tsum_sub hsumG hsumBox]
    exact tsum_congr fun z => by ring
  change ‖(∑' z : Fin D → ℤ, complexDiagSuperposition w y c ξ z * E z) -
      ∏ r : Fin D, dirichletKernelC B (θ r)‖ ≤ _
  rw [hdiff]
  exact (norm_tsum_le_tsum_norm hsumDiffNorm).trans_eq
    (tsum_congr fun z => by rw [norm_mul, hE z, mul_one])

private lemma finset_sum_rpow_le_card_mul_sum_rpow {N : ℕ} (a : Fin N → ℝ)
    (ha : ∀ k, 0 ≤ a k) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∑ k : Fin N, (a k) ^ p ≤ (N : ℝ) ^ (1 - p) * (∑ k : Fin N, a k) ^ p := by
  have hH := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := (Finset.univ : Finset (Fin N)))
    (f := fun k : Fin N => (a k) ^ p) ((le_div_iff₀ hp0).mpr (by linarith) : 1 ≤ 1 / p)
    fun k _ => Real.rpow_nonneg (ha k) p
  have hsum2 : (∑ k : Fin N, ((a k) ^ p) ^ (1 / p)) = ∑ k : Fin N, a k :=
    Finset.sum_congr rfl fun k _ => by
      rw [← Real.rpow_mul (ha k), mul_one_div_cancel hp0.ne', Real.rpow_one]
  rw [hsum2, Finset.card_univ, Fintype.card_fin] at hH
  have hS0 : 0 ≤ ∑ k : Fin N, (a k) ^ p := Finset.sum_nonneg fun k _ => Real.rpow_nonneg (ha k) p
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hS0 _) hH hp0.le
  rw [← Real.rpow_mul hS0, one_div_mul_cancel hp0.ne', Real.rpow_one,
    Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg N) _) (Finset.sum_nonneg fun k _ => ha k),
    ← Real.rpow_mul (Nat.cast_nonneg N),
    show (1 / p - 1) * p = 1 - p by field_simp [hp0.ne']] at hpow
  exact hpow

private lemma integral_cube_prod {D : ℕ} (g : Fin D → ℝ → ℝ) :
    ∫ x in Set.univ.pi (fun _ : Fin D => Set.Icc (-(1 / 2 : ℝ)) (1 / 2)),
      ∏ r : Fin D, g r (x r) =
    ∏ r : Fin D, ∫ t in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), g r t := by
  change ∫ x : Fin D → ℝ, (∏ r : Fin D, g r (x r)) ∂
    (volume.restrict (Set.univ.pi fun _ : Fin D => Set.Icc (-(1 / 2 : ℝ)) (1 / 2))) = _
  rw [volume_pi, MeasureTheory.Measure.restrict_pi_pi]
  exact MeasureTheory.integral_fintype_prod_eq_prod g

private lemma integrable_cube_prod {D : ℕ} (f : Fin D → ℝ → ℝ)
    (hf : ∀ r, IntegrableOn (f r) (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) volume) :
    Integrable (fun θ : Fin D → ℝ => ∏ r : Fin D, f r (θ r))
      (volume.restrict (Set.univ.pi fun _ : Fin D => Set.Icc (-(1 / 2 : ℝ)) (1 / 2))) := by
  rw [volume_pi, MeasureTheory.Measure.restrict_pi_pi]
  exact MeasureTheory.Integrable.fintype_prod hf

/-- Product weighted-`L^p` lower bound for the `D`-dimensional Dirichlet kernel on
`[-1/2, 1/2]^D`. -/
private lemma dirichlet_cube_weighted_lp_ge {D B : ℕ} (hB : 2 ≤ B) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    (lpDirichletLowerSharp B p) ^ D ≤
      ∫ θ in Set.univ.pi (fun _ : Fin D => Set.Icc (-(1 / 2 : ℝ)) (1 / 2)),
        ‖∏ r : Fin D, dirichletKernelC B (θ r)‖ ^ p * ∏ r : Fin D, |θ r| ^ (p - 1) := by
  have hfun : (fun θ : Fin D → ℝ =>
        ‖∏ r : Fin D, dirichletKernelC B (θ r)‖ ^ p * ∏ r : Fin D, |θ r| ^ (p - 1)) =
      fun θ => ∏ r : Fin D, (‖dirichletKernelC B (θ r)‖ ^ p * |θ r| ^ (p - 1)) :=
    funext fun θ => by
      rw [norm_prod, ← Real.finsetProd_rpow _ _ (fun _ _ => norm_nonneg _) p,
        Finset.prod_mul_distrib]
  rw [hfun, show ∫ θ in Set.univ.pi (fun _ : Fin D => Set.Icc (-(1 / 2 : ℝ)) (1 / 2)),
      ∏ r : Fin D, (‖dirichletKernelC B (θ r)‖ ^ p * |θ r| ^ (p - 1)) =
      (∫ t in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ‖dirichletKernelC B t‖ ^ p * |t| ^ (p - 1)) ^ D by
    simpa using integral_cube_prod (D := D)
      (fun _ t => ‖dirichletKernelC B t‖ ^ p * |t| ^ (p - 1))]
  exact pow_le_pow_left₀ (lpDirichletLowerSharp_pos hp0 hp1).le
    (dirichlet_weighted_lp_sharp_ge hB hp0 hp1) D

/-- Weighted-`L^p` integrability and upper bound for the Fourier transform of an `N`-term complex
diagonal Gaussian superposition on `[-1/2, 1/2]^D`. -/
private lemma complexDiagSuperposition_fourier_weighted_lp_le {D N : ℕ}
    {w : Fin N → ℂ} {y c ξ : Fin N → Fin D → ℝ} {p W_max : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hy : ∀ k r, 0 < y k r)
    (hW : ∑ k : Fin N, ‖w k‖ ≤ W_max) :
    let Q : Set (Fin D → ℝ) := Set.univ.pi (fun _ : Fin D => Set.Icc (-(1 / 2 : ℝ)) (1 / 2))
    let F : (Fin D → ℝ) → ℂ := fun θ =>
      ∑' z : Fin D → ℤ, complexDiagSuperposition w y c ξ z *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
          (((∑ r : Fin D, (z r : ℝ) * θ r : ℝ) : ℂ)))
    IntegrableOn (fun θ => ‖F θ‖ ^ p * ∏ r : Fin D, |θ r| ^ (p - 1)) Q volume ∧
      ∫ θ in Q, ‖F θ‖ ^ p * ∏ r : Fin D, |θ r| ^ (p - 1) ≤
        (N : ℝ) ^ (1 - p) * W_max ^ p * (lpGaussianConst p) ^ D := by
  classical
  intro Q F
  let Icc1 : Set ℝ := Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
  let Wt : (Fin D → ℝ) → ℝ := fun θ => ∏ r : Fin D, |θ r| ^ (p - 1)
  let g1 : Fin N → Fin D → ℝ → ℂ := fun k r θ => ∑' z : ℤ, diagTerm1D (y k r) (c k r) (ξ k r) θ z
  let h1d : Fin N → Fin D → ℝ → ℝ := fun k r t =>
    (periodicGaussian1D (y k r) (ξ k r) t) ^ p * |t| ^ (p - 1)
  have hF_eq : ∀ θ, F θ = ∑ k : Fin N, w k * ∏ r : Fin D, g1 k r (θ r) :=
    complexDiagSuperposition_fourier_eq hy
  have hF_meas : Measurable F := by
    rw [show F = fun θ => ∑ k : Fin N, w k * ∏ r : Fin D, g1 k r (θ r) from funext hF_eq]
    have hg1_meas : ∀ k r, Measurable (g1 k r) := fun k r => Measurable.tsum fun z => by
      unfold diagTerm1D
      fun_prop
    exact Finset.measurable_sum _ fun k _ =>
      (Finset.measurable_prod _ fun r _ => (hg1_meas k r).comp (measurable_pi_apply r)).const_mul _
  have hWt_nn : ∀ θ, 0 ≤ Wt θ := fun θ =>
    Finset.prod_nonneg fun r _ => Real.rpow_nonneg (abs_nonneg _) _
  have hprod_int : ∀ k : Fin N, IntegrableOn (fun θ => ∏ r : Fin D, h1d k r (θ r)) Q volume :=
    fun k => integrable_cube_prod _ fun r =>
      integrableOn_periodicGaussian1D_weighted (hy k r) hp0 (ξ k r)
  have hG_int :
      IntegrableOn (fun θ => ∑ k : Fin N, ‖w k‖ ^ p * ∏ r : Fin D, h1d k r (θ r)) Q volume :=
    integrable_finsetSum _ fun k _ => (hprod_int k).const_mul _
  have hF_bound : ∀ θ, ‖F θ‖ ^ p * Wt θ ≤
      ∑ k : Fin N, ‖w k‖ ^ p * ∏ r : Fin D, h1d k r (θ r) := fun θ => by
    have hnorm : ‖F θ‖ ≤ ∑ k : Fin N, ‖w k‖ * ∏ r : Fin D, ‖g1 k r (θ r)‖ := by
      rw [hF_eq θ]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by rw [norm_mul, norm_prod])
    have hpow := (Real.rpow_le_rpow (norm_nonneg _) hnorm hp0.le).trans
      (Real.rpow_sum_le_sum_rpow (s := Finset.univ) (fun k _ => mul_nonneg (norm_nonneg _)
        (Finset.prod_nonneg fun _ _ => norm_nonneg _)) hp0 hp1.le)
    refine (mul_le_mul_of_nonneg_right hpow (hWt_nn θ)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Real.mul_rpow (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _),
      ← Real.finsetProd_rpow _ _ (fun _ _ => norm_nonneg _) p, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (norm_nonneg _) p)
    dsimp [Wt, h1d]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀
      (fun r _ =>
        mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (Real.rpow_nonneg (abs_nonneg _) _))
      (fun r _ => mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _)
        (by simpa [g1, diagTerm1D] using
          complexDiagAtom_1d_fourier_norm_le (hy k r) (c k r) (ξ k r) (θ r)) hp0.le)
        (Real.rpow_nonneg (abs_nonneg _) _))
  have hF_int : IntegrableOn (fun θ => ‖F θ‖ ^ p * Wt θ) Q volume :=
    hG_int.mono' ((hF_meas.norm.pow_const p).mul (Finset.measurable_prod _ fun r _ =>
      (continuous_abs.measurable.comp
        (measurable_pi_apply (X := fun _ : Fin D => ℝ) r)).pow_const (p - 1))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
          (hWt_nn θ))]
        exact hF_bound θ)
  refine ⟨hF_int, ?_⟩
  have hG_eq : ∫ θ in Q, (∑ k : Fin N, ‖w k‖ ^ p * ∏ r : Fin D, h1d k r (θ r)) =
      ∑ k : Fin N, ‖w k‖ ^ p * ∏ r : Fin D, ∫ t in Icc1, h1d k r t := by
    rw [integral_finsetSum _ fun k _ => (hprod_int k).const_mul _]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, integral_cube_prod (D := D) (fun r => h1d k r)]
  have hfac : ∀ k : Fin N, ∏ r : Fin D, ∫ t in Icc1, h1d k r t ≤ (lpGaussianConst p) ^ D :=
    fun k => by
    simpa [Icc1, h1d] using Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin D)))
      (fun r _ => integral_nonneg fun t => mul_nonneg
        (Real.rpow_nonneg (periodicGaussian1D_nonneg _ _ t) p) (Real.rpow_nonneg (abs_nonneg t) _))
      (fun r _ => periodicGaussian1D_weighted_lp_le (hy k r) hp0 hp1 (ξ k r))
  have hsum_le : ∑ k : Fin N, ‖w k‖ ^ p * ∏ r : Fin D, ∫ t in Icc1, h1d k r t ≤
      (lpGaussianConst p) ^ D * ∑ k : Fin N, ‖w k‖ ^ p := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => by
      rw [mul_comm (lpGaussianConst p ^ D)]
      exact mul_le_mul_of_nonneg_left (hfac k) (Real.rpow_nonneg (norm_nonneg _) p)
  have hHolder := finset_sum_rpow_le_card_mul_sum_rpow (fun k : Fin N => ‖w k‖)
    (fun _ => norm_nonneg _) hp0 hp1
  have hWpow := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => norm_nonneg _) hW hp0.le
  calc ∫ θ in Q, ‖F θ‖ ^ p * Wt θ
      ≤ (lpGaussianConst p) ^ D * ∑ k : Fin N, ‖w k‖ ^ p :=
        ((integral_mono_ae hF_int hG_int (Filter.Eventually.of_forall hF_bound)).trans_eq
          hG_eq).trans hsum_le
    _ ≤ (lpGaussianConst p) ^ D * ((N : ℝ) ^ (1 - p) * W_max ^ p) :=
        mul_le_mul_of_nonneg_left (hHolder.trans (mul_le_mul_of_nonneg_left hWpow
          (Real.rpow_nonneg (Nat.cast_nonneg N) _))) (pow_nonneg (lpGaussianConst_pos hp0).le D)
    _ = (N : ℝ) ^ (1 - p) * W_max ^ p * (lpGaussianConst p) ^ D := by ring

/-! ### Main `D`-dimensional weighted-`L^p` complex Gaussian box lower bounds -/

/-- **Weighted-`L^p` singular Fourier inequality for `D`-dimensional complex Gaussian box
approximations**: for every `B ≥ 2`, `0 < p < 1`, positive scales `y k r > 0`, total weight
`∑ k, ‖w k‖ ≤ W_max`, and `ℓ¹(ℤ^D)` approximation error `ε` to `boxIndicatorC B`,
`(lpDirichletLowerSharp B p) ^ D - ε ^ p * (2 ^ (1 - p) / p) ^ D ≤
  N ^ (1 - p) * W_max ^ p * (lpGaussianConst p) ^ D`. -/
theorem complexDiag_weighted_lp_bound {D N B : ℕ} (hB : 2 ≤ B)
    {w : Fin N → ℂ} {y c ξ : Fin N → Fin D → ℝ} {p ε W_max : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hy : ∀ k r, 0 < y k r)
    (hW : ∑ k : Fin N, ‖w k‖ ≤ W_max)
    (hErr : ∑' z : Fin D → ℤ,
      ‖complexDiagSuperposition w y c ξ z - boxIndicatorC B z‖ ≤ ε) :
    (lpDirichletLowerSharp B p) ^ D - ε ^ p * ((2 : ℝ) ^ (1 - p) / p) ^ D ≤
      (N : ℝ) ^ (1 - p) * W_max ^ p * (lpGaussianConst p) ^ D := by
  let Icc1 : Set ℝ := Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
  let Q : Set (Fin D → ℝ) := Set.univ.pi (fun _ : Fin D => Icc1)
  let F : (Fin D → ℝ) → ℂ := fun θ =>
    ∑' z : Fin D → ℤ, complexDiagSuperposition w y c ξ z *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (((∑ r : Fin D, (z r : ℝ) * θ r : ℝ) : ℂ)))
  let Wt : (Fin D → ℝ) → ℝ := fun θ => ∏ r : Fin D, |θ r| ^ (p - 1)
  obtain ⟨hF_int, hUpper⟩ := complexDiagSuperposition_fourier_weighted_lp_le hp0 hp1 hy hW
  have hWt_nn : ∀ θ, 0 ≤ Wt θ := fun θ =>
    Finset.prod_nonneg fun r _ => Real.rpow_nonneg (abs_nonneg _) _
  have hWt_int : IntegrableOn Wt Q volume :=
    integrable_cube_prod _ (fun _ => integrableOn_abs_rpow_Icc hp0)
  have hε0 : 0 ≤ ε := le_trans (tsum_nonneg fun _ => norm_nonneg _) hErr
  have hWt_eval : ∫ θ in Q, Wt θ = ((2 : ℝ) ^ (1 - p) / p) ^ D := by
    rw [integral_cube_prod (D := D) (fun (_ : Fin D) (t : ℝ) => |t| ^ (p - 1)),
      integral_rpow_abs_sub_one_Icc p hp0, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpt : ∀ θ, ‖∏ r : Fin D, dirichletKernelC B (θ r)‖ ^ p * Wt θ ≤
      ‖F θ‖ ^ p * Wt θ + ε ^ p * Wt θ := fun θ => by
    have htri : ‖∏ r : Fin D, dirichletKernelC B (θ r)‖ ≤ ‖F θ‖ + ε := by
      have h1 := (norm_fourier_sub_prod_le (B := B) w y c ξ hy θ).trans hErr
      have h2 := norm_add_le (F θ) (∏ r : Fin D, dirichletKernelC B (θ r) - F θ)
      rw [add_sub_cancel, norm_sub_rev] at h2
      exact h2.trans (add_le_add le_rfl h1)
    have hpow := (Real.rpow_le_rpow (norm_nonneg _) htri hp0.le).trans
      (Real.rpow_add_le_add_rpow (norm_nonneg _) hε0 hp0.le hp1.le)
    simpa [add_mul] using mul_le_mul_of_nonneg_right hpow (hWt_nn θ)
  have hmono := integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun θ =>
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (hWt_nn θ))
    (hF_int.add (hWt_int.const_mul (ε ^ p))) (Filter.Eventually.of_forall hpt)
  simp only [Pi.add_apply] at hmono
  rw [integral_add hF_int (hWt_int.const_mul (ε ^ p)), integral_const_mul] at hmono
  have hDir := dirichlet_cube_weighted_lp_ge (D := D) hB hp0 hp1
  change ∫ θ in Q, ‖∏ r : Fin D, dirichletKernelC B (θ r)‖ ^ p * Wt θ ≤
    (∫ θ in Q, ‖F θ‖ ^ p * Wt θ) + ε ^ p * ∫ θ in Q, Wt θ at hmono
  rw [hWt_eval] at hmono
  exact sub_le_iff_le_add.mpr (hDir.trans (hmono.trans (add_le_add hUpper le_rfl)))

/-- **Complex-modulated Gaussian box term-count lower bound under bounded total weight**: for any
`B ≥ 2`, `0 < p < 1`, `W_max > 0`, and `N`-term complex diagonal Gaussian superposition with
`∑ k, ‖w k‖ ≤ W_max` and `ℓ¹(ℤ^D)` error `≤ ε` against `boxIndicatorC B`,
`(((lpDirichletLowerSharp B p / lpGaussianConst p) ^ D -
    ε ^ p * (2 ^ (1 - p) / (p * lpGaussianConst p)) ^ D) / W_max ^ p) ^ (1 / (1 - p)) ≤ N`. -/
theorem bounded_total_weight_complex_term_lower_bound {D N B : ℕ} (hB : 2 ≤ B)
    {w : Fin N → ℂ} {y c ξ : Fin N → Fin D → ℝ} {p ε W_max : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hWmax : 0 < W_max) (hy : ∀ k r, 0 < y k r)
    (hW : ∑ k : Fin N, ‖w k‖ ≤ W_max)
    (hErr : ∑' z : Fin D → ℤ,
      ‖complexDiagSuperposition w y c ξ z - boxIndicatorC B z‖ ≤ ε)
    (hpos : 0 ≤ (lpDirichletLowerSharp B p / lpGaussianConst p) ^ D -
      ε ^ p * ((2 : ℝ) ^ (1 - p) / (p * lpGaussianConst p)) ^ D) :
    (((lpDirichletLowerSharp B p / lpGaussianConst p) ^ D -
      ε ^ p * ((2 : ℝ) ^ (1 - p) / (p * lpGaussianConst p)) ^ D) / W_max ^ p) ^
      (1 / (1 - p)) ≤ (N : ℝ) := by
  have hMain := complexDiag_weighted_lp_bound hB hp0 hp1 hy hW hErr
  have hC : 0 < lpGaussianConst p := lpGaussianConst_pos hp0
  have hWpow : 0 < W_max ^ p := Real.rpow_pos_of_pos hWmax p
  have hExpr : (lpDirichletLowerSharp B p / lpGaussianConst p) ^ D -
        ε ^ p * ((2 : ℝ) ^ (1 - p) / (p * lpGaussianConst p)) ^ D =
      ((lpDirichletLowerSharp B p) ^ D - ε ^ p * ((2 : ℝ) ^ (1 - p) / p) ^ D) /
        (lpGaussianConst p) ^ D := by
    rw [show (2 : ℝ) ^ (1 - p) / (p * lpGaussianConst p) =
        ((2 : ℝ) ^ (1 - p) / p) / lpGaussianConst p by field_simp [hp0.ne', hC.ne'],
      div_pow, div_pow]
    ring
  have hXle : ((lpDirichletLowerSharp B p / lpGaussianConst p) ^ D -
        ε ^ p * ((2 : ℝ) ^ (1 - p) / (p * lpGaussianConst p)) ^ D) / W_max ^ p ≤
      (N : ℝ) ^ (1 - p) := by
    rw [div_le_iff₀ hWpow, hExpr, div_le_iff₀ (pow_pos hC D)]
    exact hMain
  have hraise := Real.rpow_le_rpow (div_nonneg hpos hWpow.le) hXle
    (by positivity : (0 : ℝ) ≤ 1 / (1 - p))
  rwa [← Real.rpow_mul (Nat.cast_nonneg N),
    show (1 - p) * (1 / (1 - p)) = 1 by field_simp [sub_ne_zero.mpr hp1.ne'],
    Real.rpow_one] at hraise

/-! ### Non-vacuity and boundary witnesses -/

section NonVacuity

/-- Uniform-in-scale 1D periodic Gaussian witnesses across both regimes (`y = 1 < 5 / 4` with
shift `ξ = 1 / 3`, and `y = 2 ≥ 5 / 4` with `ξ = 0`). -/
private example :
    (∫ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
      (periodicGaussian1D 1 (1 / 3) θ) ^ (1 / 2 : ℝ) * |θ| ^ ((1 / 2 : ℝ) - 1) ≤
      lpGaussianConst (1 / 2)) ∧
    (∫ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
      (periodicGaussian1D 2 0 θ) ^ (1 / 2 : ℝ) * |θ| ^ ((1 / 2 : ℝ) - 1) ≤
      lpGaussianConst (1 / 2)) :=
  ⟨periodicGaussian1D_weighted_lp_le (by norm_num) (by norm_num) (by norm_num) (1 / 3),
   periodicGaussian1D_weighted_lp_le (by norm_num) (by norm_num) (by norm_num) 0⟩

/-- Existence of a narrow 1D Gaussian atom (`y₀ > 0`) whose off-origin `ℓ¹(ℤ)` tail is at most
`ε / 2`. -/
private lemma exists_gaussian_l1_tail_le {ε : ℝ} (hε : 0 < ε) :
    ∃ y₀ : ℝ, 0 < y₀ ∧
      let g : ℤ → ℂ := fun m =>
        Complex.exp (-(Real.pi : ℂ) * ((y₀ * (m : ℝ) ^ 2 : ℝ) : ℂ)) - if m = 0 then 1 else 0
      Summable (fun m : ℤ => ‖g m‖) ∧ ∑' m : ℤ, ‖g m‖ ≤ ε / 2 := by
  have hbase : Summable (fun m : ℤ => Real.exp (-(m : ℝ) ^ 2)) := by
    simpa using summable_shifted_gaussian zero_lt_one 0
  let S₀ := ∑' m : ℤ, Real.exp (-(m : ℝ) ^ 2)
  have hS₀ : 0 ≤ S₀ := tsum_nonneg fun _ => (Real.exp_pos _).le
  let c₀ := ε / (2 * (S₀ + 1))
  have hc₀ : 0 < c₀ := by positivity
  let y₀ := (1 + c₀⁻¹) / Real.pi
  refine ⟨y₀, by positivity, ?_⟩
  intro g
  have hpi : Real.pi * y₀ = 1 + c₀⁻¹ := mul_div_cancel₀ _ Real.pi_ne_zero
  have hdec : Real.exp (-c₀⁻¹) ≤ c₀ := (Real.exp_neg c₀⁻¹).trans_le <|
    (inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp c₀⁻¹])).trans_eq (inv_inv c₀)
  have hg_le : ∀ m : ℤ, ‖g m‖ ≤ c₀ * Real.exp (-(m : ℝ) ^ 2) := fun m => by
    rcases eq_or_ne m 0 with rfl | hm
    · exact (by simp [g] : ‖g 0‖ = 0).trans_le (by positivity)
    · have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
        exact_mod_cast (show (1 : ℤ) ≤ m ^ 2 by nlinarith [Int.one_le_abs hm, sq_abs m])
      rw [show ‖g m‖ = Real.exp (-Real.pi * (y₀ * (m : ℝ) ^ 2)) by
        simp only [g, hm, ↓reduceIte, sub_zero, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
          Complex.norm_exp_ofReal]]
      exact ((Real.exp_le_exp (y := -c₀⁻¹ + -(m : ℝ) ^ 2)).mpr
        (by rw [neg_mul, ← mul_assoc, hpi]; nlinarith [inv_pos.mpr hc₀])).trans
        ((Real.exp_add _ _).le.trans (mul_le_mul_of_nonneg_right hdec (Real.exp_pos _).le))
  have hs0 := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hg_le (hbase.mul_left c₀)
  refine ⟨hs0, (hs0.tsum_le_tsum hg_le (hbase.mul_left c₀)).trans ?_⟩
  rw [tsum_mul_left, show c₀ * S₀ = (ε * S₀) / (2 * (S₀ + 1)) by dsimp [c₀]; ring]
  exact (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by nlinarith)

/-- Concrete non-trivial witness for `bounded_total_weight_complex_term_lower_bound`: there exist
scale `y₀ > 0` and error `ε > 0` for a 2-atom approximation (`N = 2`, `D = 1`, `B = 2`,
`p = 1 / 2`, `W_max = 2`) that simultaneously satisfy `hW`, `hErr`, and `hpos` with a strictly
positive lower bound on `N`. -/
private example :
    ∃ (y₀ ε : ℝ), 0 < y₀ ∧ 0 < ε ∧
      let w : Fin 2 → ℂ := ![1, 1]
      let y : Fin 2 → Fin 1 → ℝ := ![![y₀], ![y₀]]
      let c : Fin 2 → Fin 1 → ℝ := ![![0], ![1]]
      let ξ : Fin 2 → Fin 1 → ℝ := 0
      (0 : ℝ) <
        (((lpDirichletLowerSharp 2 (1 / 2) / lpGaussianConst (1 / 2)) ^ 1 -
          ε ^ (1 / 2 : ℝ) *
            ((2 : ℝ) ^ (1 - (1 / 2 : ℝ)) / ((1 / 2 : ℝ) * lpGaussianConst (1 / 2))) ^ 1) /
          (2 : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / (1 - (1 / 2 : ℝ))) ∧
      (((lpDirichletLowerSharp 2 (1 / 2) / lpGaussianConst (1 / 2)) ^ 1 -
        ε ^ (1 / 2 : ℝ) *
          ((2 : ℝ) ^ (1 - (1 / 2 : ℝ)) / ((1 / 2 : ℝ) * lpGaussianConst (1 / 2))) ^ 1) /
        (2 : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / (1 - (1 / 2 : ℝ))) ≤ (2 : ℝ) ∧
      (∑' z : Fin 1 → ℤ, ‖complexDiagSuperposition w y c ξ z - boxIndicatorC 2 z‖ ≤ ε) := by
  let L := lpDirichletLowerSharp 2 (1 / 2)
  have hL : 0 < L := lpDirichletLowerSharp_pos (by norm_num) (by norm_num)
  let ε := (L / 4) ^ 2 / 2
  have hε : 0 < ε := by positivity
  rcases exists_gaussian_l1_tail_le hε with ⟨y₀, hy0, hs0, hsum_g⟩
  refine ⟨y₀, ε, hy0, hε, ?_⟩
  intro w y c ξ
  let e : ℤ ≃ (Fin 1 → ℤ) := (Equiv.funUnique (Fin 1) ℤ).symm
  let g : ℤ → ℂ := fun m =>
    Complex.exp (-(Real.pi : ℂ) * ((y₀ * (m : ℝ) ^ 2 : ℝ) : ℂ)) - if m = 0 then 1 else 0
  have hErr : ∑' z : Fin 1 → ℤ,
      ‖complexDiagSuperposition w y c ξ z - boxIndicatorC 2 z‖ ≤ ε := by
    have hs1 : Summable (fun m : ℤ => ‖g (m - 1)‖) :=
      hs0.comp_injective (Equiv.subRight (1 : ℤ)).injective
    have hpt : ∀ m : ℤ, ‖complexDiagSuperposition w y c ξ (e m) - boxIndicatorC 2 (e m)‖ ≤
        ‖g m‖ + ‖g (m - 1)‖ := fun m => by
      have hbox : boxIndicatorC 2 (e m) =
          (if m = 0 then (1 : ℂ) else 0) + (if m - 1 = 0 then (1 : ℂ) else 0) := by
        simp only [boxIndicatorC, e, Equiv.funUnique_symm_apply, Fin.forall_fin_one,
          uniqueElim_const, Nat.cast_ofNat]
        split_ifs <;> first | omega | norm_num
      rw [show complexDiagSuperposition w y c ξ (e m) - boxIndicatorC 2 (e m) = g m + g (m - 1) by
        rw [hbox]
        simp [g, complexDiagSuperposition, complexDiagAtom, w, y, c, ξ, e, Fin.sum_univ_two]
        ring]
      exact norm_add_le _ _
    have hsh : (∑' m : ℤ, ‖g (m - 1)‖) = ∑' m : ℤ, ‖g m‖ :=
      (Equiv.subRight (1 : ℤ)).tsum_eq (fun m => ‖g m‖)
    rw [← Equiv.tsum_eq e]
    exact ((Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt (hs0.add hs1)).tsum_le_tsum
      hpt (hs0.add hs1)).trans (by linarith [Summable.tsum_add hs0 hs1])
  have hnum_pos : 0 < (L / lpGaussianConst (1 / 2)) ^ 1 - ε ^ (1 / 2 : ℝ) *
      ((2 : ℝ) ^ (1 - (1 / 2 : ℝ)) / ((1 / 2 : ℝ) * lpGaussianConst (1 / 2))) ^ 1 := by
    have hCpos := lpGaussianConst_pos (by norm_num : (0 : ℝ) < 1 / 2)
    have hsq : ε ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) = L / 4 := by
      rw [← Real.mul_rpow hε.le (by norm_num), ← Real.sqrt_eq_rpow,
        show ε * 2 = (L / 4) ^ 2 by dsimp [ε]; ring, Real.sqrt_sq (by positivity)]
    rw [pow_one, pow_one, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, mul_div_assoc', hsq]
    exact sub_pos.mpr (by rw [div_lt_div_iff₀ (by positivity) hCpos]; nlinarith)
  refine ⟨Real.rpow_pos_of_pos (div_pos hnum_pos (Real.rpow_pos_of_pos (by norm_num) _)) _,
    bounded_total_weight_complex_term_lower_bound (B := 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (fun k r => by fin_cases k <;> fin_cases r <;> simpa [y] using hy0)
      (by norm_num [w, Fin.sum_univ_two]) hErr hnum_pos.le, hErr⟩

/-- Zero-dimensional boundary witness (`D = 0`, `B = 2`, `N = 1`). -/
private example :
    (lpDirichletLowerSharp 2 (1 / 2)) ^ 0 - (0 : ℝ) ^ (1 / 2 : ℝ) *
        ((2 : ℝ) ^ (1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ)) ^ 0 ≤
      ((1 : ℕ) : ℝ) ^ (1 - (1 / 2 : ℝ)) * (1 : ℝ) ^ (1 / 2 : ℝ) *
        (lpGaussianConst (1 / 2)) ^ 0 :=
  complexDiag_weighted_lp_bound (D := 0) (N := 1) (B := 2) (p := (1 / 2 : ℝ))
    (ε := 0) (W_max := 1) (w := ![1]) (y := fun _ r => Fin.elim0 r) (c := fun _ r => Fin.elim0 r)
    (ξ := fun _ r => Fin.elim0 r) (by norm_num) (by norm_num) (by norm_num)
    (fun _ r => Fin.elim0 r) (by simp)
    (by simp [complexDiagSuperposition, complexDiagAtom, boxIndicatorC])

end NonVacuity

end Cslib.Analysis.Fourier.WeightedLpGaussian
