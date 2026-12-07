/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.CauchyInterlacing
public import CslibFrontier.Probability.BoundedDifferences
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Moments.Variance
import CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate
import CslibFrontier.Foundations.Probability.AzumaPi
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cauchy-interlacing spectral stability and Stieltjes concentration for Hermitian random matrices

This module develops non-asymptotic spectral perturbation bounds and distribution-free
Stieltjes-transform, empirical-CDF, and interval eigenvalue-count concentration for
finite-dimensional Hermitian random matrices over `[RCLike 𝕜]` (real symmetric and complex
Hermitian):

1. **Empirical spectral observables and Cauchy-interlacing row/column stability**:
   Using `Matrix.IsHermitian.cauchyInterlacing_submatrix`, modifying a single row and column of an
   `m × m` Hermitian matrix shifts `empiricalCDF` by at most `m⁻¹`, every closed-interval
   eigenvalue count `eigCount · (Icc u v)` by at most `2`, and both the real and imaginary parts of
   `empiricalStieltjes · z` (`0 < z.im`) by at most `2 / (m * z.im)` [Tao, Section 2.4][Tao2012],
   [Anderson, Guionnet, and Zeitouni, Sections 2.3–2.4][AndersonGuionnetZeitouni2010]. We also
   record the `ℓ²` Lipschitz bound `norm_empiricalStieltjes_sub_le_l2` and the Stieltjes exterior
   spectral-exclusion criterion `no_eigenvalue_in_interval_of_im_empiricalStieltjes_lt`.
2. **Product-measure McDiarmid sub-Gaussian MGF and variance bounds**:
   Extending the finite-PMF theorem `Cslib.Probability.HasBoundedDifferences.hasSubgaussianMGF_pi`
   to arbitrary product probability spaces `Measure.pi μ` (including continuous Gaussian ensembles)
   via `ProbabilityTheory.hasSubgaussianMGF_sum_pi`, we prove
   `hasSubgaussianMGF_sub_integral_of_boundedDifferences_pi` [McDiarmid, Lemma 1.2][McDiarmid1989]
   together with `variance_le_of_hasSubgaussianMGF`.
3. **Distribution-free concentration for independent-row Hermitian matrices**:
   Parameterizing `m × m` Hermitian matrices over `[RCLike 𝕜]` by independent lower-triangular rows
   `HermitianRow 𝕜 r = (Fin r → 𝕜) × ℝ` (`hermitianOfRows`, `wignerMatrix`) yields sub-Gaussian
   MGF, `2 / (m * z.im ^ 2)` variance, and exponential tail bounds for `empiricalCDF`,
   `eigCount · (Icc a b)`, and `empiricalStieltjes` with no moment or boundedness hypotheses on the
   entry distributions.

## Main definitions

* `Cslib.Probability.RandomMatrix.eigCount`, `Cslib.Probability.RandomMatrix.empiricalCDF`,
  `Cslib.Probability.RandomMatrix.empiricalStieltjes`,
  `Cslib.Probability.RandomMatrix.orderedEigenvalues`: empirical spectral observables.
* `Cslib.Probability.RandomMatrix.HermitianRow`, `Cslib.Probability.RandomMatrix.hermitianOfRows`,
  `Cslib.Probability.RandomMatrix.wignerMatrix`: row-coordinate Hermitian and `m^{-1/2}`-normalized
  Wigner matrices over `[RCLike 𝕜]`.

## Main results

* `Cslib.Probability.RandomMatrix.abs_empiricalCDF_sub_le_of_offRowCol_eq`,
  `Cslib.Probability.RandomMatrix.abs_eigCount_Icc_sub_le_two_of_offRowCol_eq`,
  `Cslib.Probability.RandomMatrix.abs_re_empiricalStieltjes_sub_le_of_offRowCol_eq`,
  `Cslib.Probability.RandomMatrix.abs_im_empiricalStieltjes_sub_le_of_offRowCol_eq`: single
  row/column Cauchy-interlacing stability.
* `Cslib.Probability.RandomMatrix.hasSubgaussianMGF_sub_integral_of_boundedDifferences_pi`,
  `Cslib.Probability.RandomMatrix.variance_le_of_hasSubgaussianMGF`: general product-measure
  McDiarmid MGF bound and sub-Gaussian variance bound.
* `Cslib.Probability.RandomMatrix.measure_abs_empiricalCDF_sub_mean_ge_le`,
  `Cslib.Probability.RandomMatrix.measure_abs_eigCount_Icc_sub_mean_ge_le`,
  `Cslib.Probability.RandomMatrix.measure_norm_empiricalStieltjes_sub_mean_ge_le`,
  `Cslib.Probability.RandomMatrix.variance_empiricalStieltjes_le`: distribution-free concentration
  and variance bounds for independent-row Hermitian random matrices.

## References

* [G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random
  Matrices*][AndersonGuionnetZeitouni2010], Sections 2.3–2.4
* [C. McDiarmid, *On the method of bounded differences*][McDiarmid1989], Lemma 1.2
* [T. Tao, *Topics in Random Matrix Theory*][Tao2012], Section 2.4
-/

public section

namespace Cslib.Probability.RandomMatrix

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix NNReal

/-! ### Part 1: Empirical spectral observables and Cauchy-interlacing stability -/

/-- Number of points of an `m`-point real spectrum `lam : Fin m → ℝ` lying in `I ⊆ ℝ`. -/
@[expose] noncomputable def eigCount {m : ℕ} (lam : Fin m → ℝ) (I : Set ℝ) : ℕ :=
  open Classical in (Finset.univ.filter fun i : Fin m => lam i ∈ I).card

/-- Empirical cumulative distribution function `F_m(x) = m⁻¹ |{i | lam i ≤ x}|`. -/
@[expose] noncomputable def empiricalCDF {m : ℕ} (lam : Fin m → ℝ) (x : ℝ) : ℝ :=
  (eigCount lam (Iic x) : ℝ) / (m : ℝ)

/-- Empirical Stieltjes transform `s_m(z) = m⁻¹ ∑ i, (lam i - z)⁻¹` at `z ∈ ℂ`. -/
@[expose] noncomputable def empiricalStieltjes {m : ℕ} (lam : Fin m → ℝ) (z : ℂ) : ℂ :=
  ((m : ℂ)⁻¹) * ∑ i : Fin m, ((lam i : ℂ) - z)⁻¹

/-- Eigenvalues of a Hermitian `m × m` matrix indexed by `Fin m` in nonincreasing order. -/
private noncomputable def descEigenvalues {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {A : Matrix (Fin m) (Fin m) 𝕜} (hA : A.IsHermitian) (k : Fin m) : ℝ :=
  hA.eigenvalues₀ (finCongr (Fintype.card_fin m).symm k)

/-- Eigenvalues of a Hermitian `m × m` matrix arranged in nondecreasing order
`λ_0 ≤ λ_1 ≤ ⋯ ≤ λ_{m-1}` (reversing Mathlib's nonincreasing `eigenvalues₀`). -/
@[expose] noncomputable def orderedEigenvalues {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {A : Matrix (Fin m) (Fin m) 𝕜} (hA : A.IsHermitian) (k : Fin m) : ℝ :=
  hA.eigenvalues₀ (finCongr (Fintype.card_fin m).symm k.rev)

theorem monotone_orderedEigenvalues {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {A : Matrix (Fin m) (Fin m) 𝕜} (hA : A.IsHermitian) :
    Monotone (orderedEigenvalues hA) :=
  fun _ _ hjk => hA.eigenvalues₀_antitone (by simpa using Fin.rev_le_rev.mpr hjk)

/-- Reordering `hA.eigenvalues` into `orderedEigenvalues hA` preserves `empiricalCDF`. -/
theorem empiricalCDF_orderedEigenvalues {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {A : Matrix (Fin m) (Fin m) 𝕜} (hA : A.IsHermitian) (x : ℝ) :
    empiricalCDF (orderedEigenvalues hA) x = empiricalCDF hA.eigenvalues x := by
  classical
  simp only [empiricalCDF, eigCount]
  congr 2
  let e : Fin m ≃ Fin m := Fin.revPerm.trans
    ((finCongr (Fintype.card_fin m).symm).trans (Fintype.equivOfCardEq (Fintype.card_fin _)))
  have he (i : Fin m) : hA.eigenvalues (e i) = orderedEigenvalues hA i := by
    simp [e, orderedEigenvalues, Matrix.IsHermitian.eigenvalues]
  refine Finset.card_bij (fun i _ => e i)
    (fun i hi => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa only [he i] using (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h => e.injective h)
    (fun j hj => ⟨e.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      e.apply_symm_apply j⟩)
  have h1 : hA.eigenvalues j = orderedEigenvalues hA (e.symm j) := by
    simpa only [e.apply_symm_apply] using he (e.symm j)
  simpa only [← h1] using (Finset.mem_filter.mp hj).2

private theorem sum_eigenvalues_eq_sum_descEigenvalues {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {M : Type*} [AddCommMonoid M] {A : Matrix (Fin m) (Fin m) 𝕜} (hA : A.IsHermitian)
    (φ : ℝ → M) :
    ∑ i : Fin m, φ (hA.eigenvalues i) = ∑ i : Fin m, φ (descEigenvalues hA i) := by
  let e : Fin m ≃ Fin m :=
    (Fintype.equivOfCardEq (Fintype.card_fin _)).symm.trans (finCongr (Fintype.card_fin m))
  exact Fintype.sum_equiv e _ _ fun i => by
    simp [e, descEigenvalues, Matrix.IsHermitian.eigenvalues]

private theorem norm_inv_real_sub_le {x : ℝ} {z : ℂ} (hz : 0 < z.im) :
    ‖((x : ℂ) - z)⁻¹‖ ≤ z.im⁻¹ := by
  rw [norm_inv]
  refine inv_anti₀ hz ?_
  have him : |((x : ℂ) - z).im| = z.im := by simp [abs_of_pos hz]
  exact him ▸ Complex.abs_im_le_norm ((x : ℂ) - z)

private theorem empiricalCDF_mem_Icc {m : ℕ} (lam : Fin m → ℝ) (x : ℝ) :
    empiricalCDF lam x ∈ Icc 0 1 := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [empiricalCDF]
  · refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      (div_le_one (by positivity)).mpr ?_⟩
    have hcard : eigCount lam (Iic x) ≤ m := by
      simpa [eigCount] using Finset.card_filter_le (Finset.univ : Finset (Fin m))
        (fun i => lam i ∈ Iic x)
    exact_mod_cast hcard

theorem norm_empiricalStieltjes_le {m : ℕ} (lam : Fin m → ℝ) {z : ℂ} (hz : 0 < z.im) :
    ‖empiricalStieltjes lam z‖ ≤ z.im⁻¹ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa [empiricalStieltjes] using inv_nonneg.mpr hz.le
  · have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    rw [empiricalStieltjes, norm_mul, norm_inv, Complex.norm_natCast]
    calc (m : ℝ)⁻¹ * ‖∑ i : Fin m, ((lam i : ℂ) - z)⁻¹‖
        ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, ‖((lam i : ℂ) - z)⁻¹‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (m : ℝ)⁻¹ * ∑ _ : Fin m, z.im⁻¹ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => norm_inv_real_sub_le hz)
            (by positivity)
      _ = z.im⁻¹ := by simp [hm'.ne']

private theorem im_empiricalStieltjes_eq {m : ℕ} (lam : Fin m → ℝ) (z : ℂ) :
    (empiricalStieltjes lam z).im =
      (m : ℝ)⁻¹ * ∑ i : Fin m, z.im / ((lam i - z.re) ^ 2 + z.im ^ 2) := by
  have him (x : ℝ) : (((x : ℂ) - z)⁻¹).im = z.im / ((x - z.re) ^ 2 + z.im ^ 2) := by
    rw [Complex.inv_def, Complex.normSq_apply]
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_sub, neg_neg, div_eq_mul_inv]
    ring
  rw [empiricalStieltjes, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.im_ofReal_mul,
    Complex.im_sum]
  simp only [him]

private theorem re_empiricalStieltjes_eq {m : ℕ} (lam : Fin m → ℝ) (z : ℂ) :
    (empiricalStieltjes lam z).re =
      (m : ℝ)⁻¹ * ∑ i : Fin m, (lam i - z.re) / ((lam i - z.re) ^ 2 + z.im ^ 2) := by
  have hre (x : ℝ) : (((x : ℂ) - z)⁻¹).re = (x - z.re) / ((x - z.re) ^ 2 + z.im ^ 2) := by
    rw [Complex.inv_def, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_sub, neg_neg, mul_zero, sub_zero, div_eq_mul_inv]
    ring
  rw [empiricalStieltjes, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
    Complex.re_sum]
  simp only [hre]

/-- `ℓ²` Lipschitz stability of `empiricalStieltjes` in the spectrum. -/
theorem norm_empiricalStieltjes_sub_le_l2 {m : ℕ} (lam mu : Fin m → ℝ) {z : ℂ} (hz : 0 < z.im) :
    ‖empiricalStieltjes lam z - empiricalStieltjes mu z‖ ≤
      (z.im ^ 2)⁻¹ * √((m : ℝ)⁻¹ * ∑ i : Fin m, (lam i - mu i) ^ 2) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [empiricalStieltjes]
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hdiff : ‖empiricalStieltjes lam z - empiricalStieltjes mu z‖ ≤
      (z.im ^ 2)⁻¹ * ((m : ℝ)⁻¹ * ∑ i : Fin m, |lam i - mu i|) := by
    rw [empiricalStieltjes, empiricalStieltjes, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul,
      norm_inv, Complex.norm_natCast]
    calc (m : ℝ)⁻¹ * ‖∑ i : Fin m, (((lam i : ℂ) - z)⁻¹ - ((mu i : ℂ) - z)⁻¹)‖
        ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, (z.im ^ 2)⁻¹ * |lam i - mu i| := by
          refine mul_le_mul_of_nonneg_left
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)) (by positivity)
          have h1 : (lam i : ℂ) - z ≠ 0 := fun h => by
            have := congrArg Complex.im h; simp at this; linarith
          have h2 : (mu i : ℂ) - z ≠ 0 := fun h => by
            have := congrArg Complex.im h; simp at this; linarith
          rw [inv_sub_inv' h1 h2, norm_mul, norm_mul,
            show (mu i : ℂ) - z - ((lam i : ℂ) - z) = ((mu i - lam i : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, sq, mul_inv]
          have hb := mul_le_mul (norm_inv_real_sub_le (x := lam i) hz)
            (norm_inv_real_sub_le (x := mu i) hz) (by positivity) (by positivity)
          calc ‖((lam i : ℂ) - z)⁻¹‖ * |lam i - mu i| * ‖((mu i : ℂ) - z)⁻¹‖
              = (‖((lam i : ℂ) - z)⁻¹‖ * ‖((mu i : ℂ) - z)⁻¹‖) * |lam i - mu i| := by ring
            _ ≤ (z.im⁻¹ * z.im⁻¹) * |lam i - mu i| := mul_le_mul_of_nonneg_right hb (abs_nonneg _)
            _ = z.im⁻¹ * z.im⁻¹ * |lam i - mu i| := by ring
      _ = (z.im ^ 2)⁻¹ * ((m : ℝ)⁻¹ * ∑ i : Fin m, |lam i - mu i|) := by
          rw [← Finset.mul_sum]; ring
  refine hdiff.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hcs : (∑ i : Fin m, |lam i - mu i| * 1) ^ 2 ≤
      (∑ i : Fin m, (lam i - mu i) ^ 2) * (m : ℝ) := by
    simpa [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      (fun i => |lam i - mu i|) (fun _ => (1 : ℝ))
  rw [← sqrt_sq (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _))]
  refine sqrt_le_sqrt ?_
  simp only [mul_one] at hcs
  rw [mul_pow, sq (m : ℝ)⁻¹]
  have h := mul_le_mul_of_nonneg_left hcs (show (0 : ℝ) ≤ (m : ℝ)⁻¹ * (m : ℝ)⁻¹ by positivity)
  field_simp [hm'.ne'] at h ⊢; linarith

/-- **Deterministic Stieltjes spectral-exclusion criterion**: if
`Im (empiricalStieltjes lam (E + i η)) < (2 * m * η)⁻¹` (`0 < η`), then no point of `lam` lies in
`[E - η, E + η]`. -/
theorem no_eigenvalue_in_interval_of_im_empiricalStieltjes_lt {m : ℕ} {lam : Fin m → ℝ}
    {E η : ℝ} (hη : 0 < η)
    (him : (empiricalStieltjes lam ((E : ℂ) + (η : ℂ) * Complex.I)).im < (2 * (m : ℝ) * η)⁻¹) :
    ∀ i : Fin m, lam i ∉ Icc (E - η) (E + η) := by
  intro i hi
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h => by subst h; exact i.elim0)
  rw [im_empiricalStieltjes_eq] at him
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    zero_add] at him
  have hterm : (2 * η)⁻¹ ≤ η / ((lam i - E) ^ 2 + η ^ 2) := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hi.1, hi.2]
  have hsum : (2 * η)⁻¹ ≤ ∑ j : Fin m, η / ((lam j - E) ^ 2 + η ^ 2) :=
    hterm.trans (Finset.single_le_sum (f := fun j : Fin m => η / ((lam j - E) ^ 2 + η ^ 2))
      (fun _ _ => by positivity) (Finset.mem_univ i))
  have hge : (2 * (m : ℝ) * η)⁻¹ ≤
      (m : ℝ)⁻¹ * ∑ j : Fin m, η / ((lam j - E) ^ 2 + η ^ 2) := by
    calc (2 * (m : ℝ) * η)⁻¹ = (m : ℝ)⁻¹ * (2 * η)⁻¹ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)
  linarith

/-- Telescoping bound for a monotone bounded function evaluated on interlacing spectra
`a (k + 1) ≤ b k ≤ a k`. -/
private theorem sum_sub_mem_Icc_of_interlace_monotone {n : ℕ} {a : Fin (n + 1) → ℝ}
    {b : Fin n → ℝ} (hint : ∀ k : Fin n, a k.succ ≤ b k ∧ b k ≤ a k.castSucc)
    {φ : ℝ → ℝ} {L U : ℝ} (hmono : Monotone φ) (hbdd : ∀ x, φ x ∈ Icc L U) :
    (∑ i : Fin (n + 1), φ (a i)) - (∑ k : Fin n, φ (b k)) ∈ Icc L U := by
  refine ⟨?_, ?_⟩
  · rw [Fin.sum_univ_castSucc, add_sub_right_comm, ← Finset.sum_sub_distrib]
    have h0 : 0 ≤ ∑ k : Fin n, (φ (a k.castSucc) - φ (b k)) :=
      Finset.sum_nonneg fun k _ => sub_nonneg.mpr (hmono (hint k).2)
    linarith [(hbdd (a (Fin.last n))).1]
  · rw [Fin.sum_univ_succ, add_sub_assoc, ← Finset.sum_sub_distrib]
    have h0 : ∑ k : Fin n, (φ (a k.succ) - φ (b k)) ≤ 0 :=
      Finset.sum_nonpos fun k _ => sub_nonpos.mpr (hmono (hint k).1)
    linarith [(hbdd (a 0)).2]

private theorem sum_sub_mem_Icc_of_interlace_antitone {n : ℕ} {a : Fin (n + 1) → ℝ}
    {b : Fin n → ℝ} (hint : ∀ k : Fin n, a k.succ ≤ b k ∧ b k ≤ a k.castSucc)
    {φ : ℝ → ℝ} {L U : ℝ} (hanti : Antitone φ) (hbdd : ∀ x, φ x ∈ Icc L U) :
    (∑ i : Fin (n + 1), φ (a i)) - (∑ k : Fin n, φ (b k)) ∈ Icc L U := by
  have h := sum_sub_mem_Icc_of_interlace_monotone hint hanti.neg
    (L := -U) (U := -L) fun x => ⟨neg_le_neg (hbdd x).2, neg_le_neg (hbdd x).1⟩
  simp only [Finset.sum_neg_distrib] at h
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

private theorem interlace_descEigenvalues_submatrix {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜} (hA : A.IsHermitian) (r : Fin (n + 1))
    (k : Fin n) :
    descEigenvalues hA k.succ ≤ descEigenvalues (hA.submatrix r.succAboveEmb) k ∧
      descEigenvalues (hA.submatrix r.succAboveEmb) k ≤ descEigenvalues hA k.castSucc := by
  have hc := hA.cauchyInterlacing_submatrix r.succAboveEmb
    (finCongr (Fintype.card_fin n).symm k)
  refine ⟨le_trans ?_ hc.1, hc.2.trans ?_⟩ <;> exact le_of_eq (congrArg hA.eigenvalues₀
    (Fin.ext (by simp [Fintype.card_fin])))

/-- Two Hermitian matrices agreeing outside row `r` and column `r` interlace the same
`(m - 1) × (m - 1)` principal submatrix, controlling linear spectral statistics. -/
private theorem abs_sum_eigenvalues_sub_le_of_offRowCol_eq {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) (r : Fin m)
    (hoff : ∀ i j, i ≠ r → j ≠ r → A i j = B i j) {φ : ℝ → ℝ} {L U : ℝ}
    (hstep : ∀ {n : ℕ} {a : Fin (n + 1) → ℝ} {b : Fin n → ℝ},
      (∀ k : Fin n, a k.succ ≤ b k ∧ b k ≤ a k.castSucc) →
      (∑ i : Fin (n + 1), φ (a i)) - (∑ k : Fin n, φ (b k)) ∈ Icc L U) :
    |(∑ i : Fin m, φ (hA.eigenvalues i)) - ∑ i : Fin m, φ (hB.eigenvalues i)| ≤ U - L := by
  rcases m with _ | n
  · exact r.elim0
  rw [sum_eigenvalues_eq_sum_descEigenvalues hA, sum_eigenvalues_eq_sum_descEigenvalues hB]
  let f : Fin n ↪ Fin (n + 1) := r.succAboveEmb
  have hsub : A.submatrix f f = B.submatrix f f :=
    Matrix.ext fun i j => hoff (r.succAbove i) (r.succAbove j)
      (Fin.succAbove_ne r i) (Fin.succAbove_ne r j)
  have heig : descEigenvalues (hB.submatrix f) = descEigenvalues (hA.submatrix f) := by
    have : ∀ (M₁ M₂ : Matrix (Fin n) (Fin n) 𝕜) (h₁ : M₁.IsHermitian) (h₂ : M₂.IsHermitian),
        M₁ = M₂ → descEigenvalues h₁ = descEigenvalues h₂ := by
      rintro M _ _ _ rfl; rfl
    exact this (B.submatrix f f) (A.submatrix f f) (hB.submatrix f) (hA.submatrix f) hsub.symm
  have h1 := hstep (interlace_descEigenvalues_submatrix hA r)
  have h2 := hstep (b := descEigenvalues (hA.submatrix f)) fun k => by
    simpa only [← heig] using interlace_descEigenvalues_submatrix hB r k
  exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

private theorem abs_eigCount_Iic_sub_le_one_of_offRowCol_eq {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) (r : Fin m)
    (hoff : ∀ i j, i ≠ r → j ≠ r → A i j = B i j) (x : ℝ) :
    |(eigCount hA.eigenvalues (Iic x) : ℝ) - (eigCount hB.eigenvalues (Iic x) : ℝ)| ≤ 1 := by
  classical
  let φ : ℝ → ℝ := fun t => if t ≤ x then 1 else 0
  have hanti : Antitone φ := fun _ _ _ => by dsimp only [φ]; split_ifs <;> linarith
  have hbdd : ∀ t, φ t ∈ Icc (0 : ℝ) 1 := fun _ => by
    dsimp only [φ]; split_ifs <;> constructor <;> norm_num
  have heq (lam : Fin m → ℝ) : (eigCount lam (Iic x) : ℝ) = ∑ i : Fin m, φ (lam i) := by
    simp [eigCount, φ]
  rw [heq, heq]
  simpa using abs_sum_eigenvalues_sub_le_of_offRowCol_eq hA hB r hoff
    (φ := φ) (L := 0) (U := 1) fun hint => sum_sub_mem_Icc_of_interlace_antitone hint hanti hbdd

/-- Modifying row `r` and column `r` of a Hermitian matrix shifts `empiricalCDF` by at most `m⁻¹`
uniformly over `x ∈ ℝ`. -/
theorem abs_empiricalCDF_sub_le_of_offRowCol_eq {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) (r : Fin m)
    (hoff : ∀ i j, i ≠ r → j ≠ r → A i j = B i j) (x : ℝ) :
    |empiricalCDF hA.eigenvalues x - empiricalCDF hB.eigenvalues x| ≤ (m : ℝ)⁻¹ := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h => by subst h; exact r.elim0)
  rw [empiricalCDF, empiricalCDF, ← sub_div, abs_div, abs_of_pos hm, div_eq_mul_inv]
  simpa using mul_le_mul_of_nonneg_right
    (abs_eigCount_Iic_sub_le_one_of_offRowCol_eq hA hB r hoff x) (inv_nonneg.mpr hm.le)

/-- Modifying row `r` and column `r` shifts any closed-interval eigenvalue count by at most `2`. -/
theorem abs_eigCount_Icc_sub_le_two_of_offRowCol_eq {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) (r : Fin m)
    (hoff : ∀ i j, i ≠ r → j ≠ r → A i j = B i j) (u v : ℝ) :
    |(eigCount hA.eigenvalues (Icc u v) : ℝ) - (eigCount hB.eigenvalues (Icc u v) : ℝ)| ≤ 2 := by
  classical
  by_cases huv : u ≤ v
  · let φ₁ : ℝ → ℝ := fun t => if t ≤ v then 1 else 0
    let φ₂ : ℝ → ℝ := fun t => if t < u then 1 else 0
    have ha₁ : Antitone φ₁ := fun _ _ _ => by dsimp only [φ₁]; split_ifs <;> linarith
    have ha₂ : Antitone φ₂ := fun _ _ _ => by dsimp only [φ₂]; split_ifs <;> linarith
    have hb₁ : ∀ t, φ₁ t ∈ Icc (0 : ℝ) 1 := fun _ => by
      dsimp only [φ₁]; split_ifs <;> constructor <;> norm_num
    have hb₂ : ∀ t, φ₂ t ∈ Icc (0 : ℝ) 1 := fun _ => by
      dsimp only [φ₂]; split_ifs <;> constructor <;> norm_num
    have heq (lam : Fin m → ℝ) :
        (eigCount lam (Icc u v) : ℝ) = ∑ i : Fin m, (φ₁ (lam i) - φ₂ (lam i)) := by
      have hpt (t : ℝ) : φ₁ t - φ₂ t = if u ≤ t ∧ t ≤ v then 1 else 0 := by
        dsimp only [φ₁, φ₂]
        by_cases h1 : t ≤ v <;> by_cases h2 : t < u
        · have hnu : ¬ u ≤ t := not_le.mpr h2
          simp [h1, h2, hnu]
        · have hu : u ≤ t := le_of_not_gt h2
          simp [h1, h2, hu]
        · exact absurd (h2.le.trans huv) h1
        · simp [h1, h2]
      simp [eigCount, Set.mem_Icc, hpt]
    rw [heq, heq]
    have h := abs_sum_eigenvalues_sub_le_of_offRowCol_eq hA hB r hoff
      (φ := fun t => φ₁ t - φ₂ t) (L := -1) (U := 1) fun hint => by
        have h1 := sum_sub_mem_Icc_of_interlace_antitone hint ha₁ hb₁
        have h2 := sum_sub_mem_Icc_of_interlace_antitone hint ha₂ hb₂
        simp only [Finset.sum_sub_distrib]
        exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    linarith
  · simp [Icc_eq_empty huv, eigCount]

/-- Modifying row `r` and column `r` of a Hermitian matrix shifts `Im (empiricalStieltjes · z)` by
at most `2 / (m * z.im)` [Tao, Section 2.4][Tao2012]. -/
theorem abs_im_empiricalStieltjes_sub_le_of_offRowCol_eq {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) (r : Fin m)
    (hoff : ∀ i j, i ≠ r → j ≠ r → A i j = B i j) {z : ℂ} (hz : 0 < z.im) :
    |(empiricalStieltjes hA.eigenvalues z).im - (empiricalStieltjes hB.eigenvalues z).im| ≤
      2 / ((m : ℝ) * z.im) := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h => by subst h; exact r.elim0)
  let ψ : ℝ → ℝ := fun t => z.im / ((t - z.re) ^ 2 + z.im ^ 2)
  let φ₁ : ℝ → ℝ := fun t => if t ≤ z.re then ψ t else z.im⁻¹
  let φ₂ : ℝ → ℝ := fun t => if t ≤ z.re then z.im⁻¹ else ψ t
  have hψ_bdd (t : ℝ) : ψ t ∈ Icc 0 z.im⁻¹ := by
    refine ⟨by dsimp only [ψ]; positivity, ?_⟩
    dsimp only [ψ]
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hz]
    nlinarith [sq_nonneg (t - z.re)]
  have hm₁ : Monotone φ₁ := fun a b hab => by
    dsimp only [φ₁]
    split_ifs with ha hb hb
    · exact div_le_div_of_nonneg_left hz.le (by positivity) (by nlinarith)
    · exact (hψ_bdd a).2
    · linarith
    · exact le_rfl
  have ha₂ : Antitone φ₂ := fun a b hab => by
    dsimp only [φ₂]
    split_ifs with hb ha ha
    · exact le_rfl
    · linarith
    · exact (hψ_bdd b).2
    · exact div_le_div_of_nonneg_left hz.le (by positivity) (by nlinarith)
  have hpt (t : ℝ) : ψ t = φ₁ t + φ₂ t - z.im⁻¹ := by
    dsimp only [φ₁, φ₂]
    split_ifs <;> ring
  have hsum := abs_sum_eigenvalues_sub_le_of_offRowCol_eq hA hB r hoff
    (φ := ψ) (L := -z.im⁻¹) (U := z.im⁻¹) fun {n a b} hint => by
      have h1 := sum_sub_mem_Icc_of_interlace_monotone hint hm₁
        (L := 0) (U := z.im⁻¹) fun t => by
          dsimp only [φ₁]
          split_ifs
          · exact hψ_bdd t
          · exact ⟨by positivity, le_rfl⟩
      have h2 := sum_sub_mem_Icc_of_interlace_antitone hint ha₂
        (L := 0) (U := z.im⁻¹) fun t => by
          dsimp only [φ₂]
          split_ifs
          · exact ⟨by positivity, le_rfl⟩
          · exact hψ_bdd t
      have hdec : (∑ i : Fin (n + 1), ψ (a i)) - (∑ k : Fin n, ψ (b k)) =
          ((∑ i, φ₁ (a i)) - ∑ k, φ₁ (b k)) + ((∑ i, φ₂ (a i)) - ∑ k, φ₂ (b k)) - z.im⁻¹ := by
        simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul]
        push_cast
        ring
      rw [hdec]
      exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  rw [im_empiricalStieltjes_eq, im_empiricalStieltjes_eq, ← mul_sub, abs_mul,
    abs_of_pos (inv_pos.mpr hm)]
  calc (m : ℝ)⁻¹ * |(∑ i, ψ (hA.eigenvalues i)) - ∑ i, ψ (hB.eigenvalues i)|
      ≤ (m : ℝ)⁻¹ * (z.im⁻¹ - -z.im⁻¹) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 / ((m : ℝ) * z.im) := by
        field_simp [hm.ne', hz.ne']
        ring

/-- Monotonicity and boundedness of `u ↦ u / (u ^ 2 + 1)` on `(-∞, -1]`, `[-1, 1]`, `[1, ∞)`. -/
private theorem real_cauchy_piecewise_props :
    let q : ℝ → ℝ := fun u => u / (u ^ 2 + 1)
    (∀ u, q u ∈ Icc (-(1 / 2)) (1 / 2)) ∧
      Antitone (fun u => if u ≤ -1 then q u else -(1 / 2)) ∧
      Monotone (fun u => if u ≤ -1 then 0 else if u ≤ 1 then q u + 1 / 2 else 1) ∧
      Antitone (fun u => if u ≤ 1 then 0 else q u - 1 / 2) := by
  intro q
  have hdiff (u v : ℝ) : q v - q u = (v - u) * (1 - u * v) / ((u ^ 2 + 1) * (v ^ 2 + 1)) := by
    dsimp only [q]; field_simp; ring
  have hbdd (u : ℝ) : q u ∈ Icc (-(1 / 2)) (1 / 2) := by
    have hpos : 0 < u ^ 2 + 1 := by positivity
    exact ⟨(le_div_iff₀ hpos).mpr (by nlinarith [sq_nonneg (u + 1)]),
      (div_le_iff₀ hpos).mpr (by nlinarith [sq_nonneg (u - 1)])⟩
  have hneg {u v : ℝ} (huv : u ≤ v) (hv : v ≤ -1) : q v ≤ q u := by
    linarith [show q v - q u ≤ 0 from (hdiff u v).trans_le
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith)
        (by nlinarith)) (by positivity))]
  have hmid {u v : ℝ} (hu : -1 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) : q u ≤ q v := by
    have h0 : 0 ≤ q v - q u := by
      rw [hdiff u v]
      exact div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by positivity)
    linarith
  have hpos {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) : q v ≤ q u := by
    linarith [show q v - q u ≤ 0 from (hdiff u v).trans_le
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith)
        (by nlinarith)) (by positivity))]
  refine ⟨hbdd, fun u v huv => ?_, fun u v huv => ?_, fun u v huv => ?_⟩
  · dsimp only; split_ifs <;> first | exact hneg huv (by assumption) | exact (hbdd u).1 | linarith
  · have hbu := hbdd u; have hbv := hbdd v
    dsimp only; split_ifs
    all_goals first | linarith [hbu.1, hbu.2, hbv.1, hbv.2] |
      linarith [hmid (by linarith) huv (by linarith)]
  · have hbv := (hbdd v).2
    dsimp only; split_ifs <;> first | linarith [hbv] | linarith [hpos (by linarith) huv]

/-- Three-piece monotone/antitone decomposition of the real Cauchy kernel
`ρ(t) = (t - E) / ((t - E) ^ 2 + η ^ 2)` (`0 < η`) with total interlacing range `[-η⁻¹, η⁻¹]`. -/
private theorem real_cauchy_interlace_mem_Icc {n : ℕ} {a : Fin (n + 1) → ℝ} {b : Fin n → ℝ}
    (hint : ∀ k : Fin n, a k.succ ≤ b k ∧ b k ≤ a k.castSucc) {E η : ℝ} (hη : 0 < η) :
    (∑ i : Fin (n + 1), (a i - E) / ((a i - E) ^ 2 + η ^ 2)) -
      (∑ k : Fin n, (b k - E) / ((b k - E) ^ 2 + η ^ 2)) ∈ Icc (-η⁻¹) η⁻¹ := by
  obtain ⟨hq_bdd, ha₁, hm₂, ha₃⟩ := real_cauchy_piecewise_props
  let s : ℝ → ℝ := fun t => (t - E) / η
  let q : ℝ → ℝ := fun u => u / (u ^ 2 + 1)
  let g₁ : ℝ → ℝ := fun u => if u ≤ -1 then q u else -(1 / 2)
  let g₂ : ℝ → ℝ := fun u => if u ≤ -1 then 0 else if u ≤ 1 then q u + 1 / 2 else 1
  let g₃ : ℝ → ℝ := fun u => if u ≤ 1 then 0 else q u - 1 / 2
  have hs_mono : Monotone s := fun _ _ huv => div_le_div_of_nonneg_right (by linarith) hη.le
  have h1 := sum_sub_mem_Icc_of_interlace_antitone hint (ha₁.comp_monotone hs_mono)
    (L := -(1 / 2)) (U := 0) fun t => by
      dsimp only [Function.comp_apply]; split_ifs
      · exact ⟨(hq_bdd _).1, div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)⟩
      · constructor <;> norm_num
  have h2 := sum_sub_mem_Icc_of_interlace_monotone hint (hm₂.comp hs_mono) (L := 0) (U := 1)
    fun t => by
      have hb := hq_bdd (s t)
      dsimp only [Function.comp_apply]; split_ifs <;> constructor <;> linarith [hb.1, hb.2]
  have h3 := sum_sub_mem_Icc_of_interlace_antitone hint (ha₃.comp_monotone hs_mono)
    (L := -(1 / 2)) (U := 0) fun t => by
      dsimp only [Function.comp_apply]; split_ifs
      · constructor <;> norm_num
      · have hq0 : 0 ≤ q (s t) := div_nonneg (by linarith) (by positivity)
        exact ⟨by linarith, by linarith [(hq_bdd (s t)).2]⟩
  have hρ (t : ℝ) : (t - E) / ((t - E) ^ 2 + η ^ 2) = η⁻¹ * (g₁ (s t) + g₂ (s t) + g₃ (s t)) := by
    have hpt : q (s t) = g₁ (s t) + g₂ (s t) + g₃ (s t) := by
      dsimp only [g₁, g₂, g₃]; split_ifs <;> linarith
    rw [← hpt]; dsimp only [q, s]; field_simp [hη.ne']
  simp_rw [hρ, ← Finset.mul_sum, ← mul_sub]
  set D := ((∑ i, g₁ (s (a i))) - ∑ k, g₁ (s (b k))) +
    ((∑ i, g₂ (s (a i))) - ∑ k, g₂ (s (b k))) + ((∑ i, g₃ (s (a i))) - ∑ k, g₃ (s (b k)))
  have hD : (∑ i, (g₁ (s (a i)) + g₂ (s (a i)) + g₃ (s (a i)))) -
      ∑ k, (g₁ (s (b k)) + g₂ (s (b k)) + g₃ (s (b k))) = D := by
    simp only [D, Finset.sum_add_distrib]; ring
  rw [hD]
  have hDlo : (-1 : ℝ) ≤ D := by
    dsimp only [Function.comp_apply] at h1 h2 h3; linarith [h1.1, h2.1, h3.1]
  have hDhi : D ≤ 1 := by
    dsimp only [Function.comp_apply] at h1 h2 h3; linarith [h1.2, h2.2, h3.2]
  exact ⟨by simpa using mul_le_mul_of_nonneg_left hDlo (inv_nonneg.mpr hη.le),
    by simpa using mul_le_mul_of_nonneg_left hDhi (inv_nonneg.mpr hη.le)⟩

/-- Modifying row `r` and column `r` of a Hermitian matrix shifts `Re (empiricalStieltjes · z)` by
at most `2 / (m * z.im)` [Tao, Section 2.4][Tao2012]. -/
theorem abs_re_empiricalStieltjes_sub_le_of_offRowCol_eq {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) (r : Fin m)
    (hoff : ∀ i j, i ≠ r → j ≠ r → A i j = B i j) {z : ℂ} (hz : 0 < z.im) :
    |(empiricalStieltjes hA.eigenvalues z).re - (empiricalStieltjes hB.eigenvalues z).re| ≤
      2 / ((m : ℝ) * z.im) := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h => by subst h; exact r.elim0)
  have hsum := abs_sum_eigenvalues_sub_le_of_offRowCol_eq hA hB r hoff
    (φ := fun t => (t - z.re) / ((t - z.re) ^ 2 + z.im ^ 2))
    (L := -z.im⁻¹) (U := z.im⁻¹) fun hint => real_cauchy_interlace_mem_Icc hint hz
  rw [re_empiricalStieltjes_eq, re_empiricalStieltjes_eq, ← mul_sub, abs_mul,
    abs_of_pos (inv_pos.mpr hm)]
  calc (m : ℝ)⁻¹ * _ ≤ (m : ℝ)⁻¹ * (z.im⁻¹ - -z.im⁻¹) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 / ((m : ℝ) * z.im) := by field_simp [hm.ne', hz.ne']; ring

/-! ### Part 2: Product-measure McDiarmid inequality and sub-Gaussian variance -/

/-- Prefix-spliced Doob average of a bounded measurable function on a product probability space. -/
private noncomputable def prefixAvg {m : ℕ} {α : Fin m → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) (f : (∀ i, α i) → ℝ) (k : ℕ) (v : ∀ i, α i) : ℝ :=
  ∫ w, f (fun j => if j.val < k then v j else w j) ∂Measure.pi μ

private theorem prefixAvg_update_of_le {m : ℕ} {α : Fin m → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) (f : (∀ i, α i) → ℝ) {k : ℕ} {j : Fin m} (hk : k ≤ j.val)
    (v : ∀ i, α i) (z : α j) :
    prefixAvg μ f k (Function.update v j z) = prefixAvg μ f k v :=
  integral_congr_ae (Filter.Eventually.of_forall fun w => congrArg f (funext fun r => by
    by_cases hr : r.val < k
    · have hne : r ≠ j := fun h => by subst h; omega
      simp only [hr, ↓reduceIte, Function.update_of_ne hne]
    · simp only [hr, ↓reduceIte]))

private theorem integral_prefixAvg_succ_update {m : ℕ} {α : Fin m → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (i : Fin m) (v : ∀ j, α j)
    (hint : Integrable (fun w => f (fun j => if j.val < i.val then v j else w j)) (Measure.pi μ)) :
    (∫ z, prefixAvg μ f (i.val + 1) (Function.update v i z) ∂μ i) = prefixAvg μ f i.val v := by
  have hupd (z : α i) (w : ∀ j, α j) :
      (fun j : Fin m => if j.val < i.val + 1 then Function.update v i z j else w j) =
        fun j : Fin m => if j.val < i.val then v j else Function.update w i z j := by
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · have hiff : j.val < i.val + 1 ↔ j.val < i.val := by
        have : j.val ≠ i.val := fun e => hji (Fin.ext e); omega
      by_cases hj : j.val < i.val
      · simp only [hiff.mpr hj, hj, ↓reduceIte, Function.update_of_ne hji]
      · simp only [mt hiff.mp hj, hj, ↓reduceIte, Function.update_of_ne hji]
  simp_rw [prefixAvg, hupd]
  exact integral_integral_update_swap μ hint i

/-- **McDiarmid's bounded-differences sub-Gaussian inequality on general product probability
spaces** [McDiarmid, Lemma 1.2][McDiarmid1989], extending
`Cslib.Probability.HasBoundedDifferences.hasSubgaussianMGF_pi` from finite PMFs to arbitrary
product probability measures `Measure.pi μ` via `ProbabilityTheory.hasSubgaussianMGF_sum_pi`. -/
theorem hasSubgaussianMGF_sub_integral_of_boundedDifferences_pi {m : ℕ} {α : Fin m → Type*}
    [∀ i, MeasurableSpace (α i)] {μ : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} {c : Fin m → ℝ≥0} (hf : Measurable f)
    {B : ℝ} (hB : ∀ v, |f v| ≤ B)
    (hdiff : HasBoundedDifferences f fun i => (c i : ℝ)) :
    HasSubgaussianMGF (fun v => f v - ∫ w, f w ∂Measure.pi μ)
      (∑ i : Fin m, (c i / 2) ^ 2) (Measure.pi μ) := by
  have hsplice_meas (k : ℕ) :
      Measurable (fun p : (∀ i, α i) × (∀ i, α i) =>
        f (fun j => if j.val < k then p.1 j else p.2 j)) :=
    hf.comp (Measurable.of_eval fun j => by
      by_cases hj : j.val < k
      · have h : (fun p : (∀ i, α i) × (∀ i, α i) => if j.val < k then p.1 j else p.2 j) =
            fun p => p.1 j := funext fun _ => by simp only [hj, ↓reduceIte]
        exact h ▸ (measurable_pi_apply j).comp measurable_fst
      · have h : (fun p : (∀ i, α i) × (∀ i, α i) => if j.val < k then p.1 j else p.2 j) =
            fun p => p.2 j := funext fun _ => by simp only [hj, ↓reduceIte]
        exact h ▸ (measurable_pi_apply j).comp measurable_snd)
  have havg_meas (k : ℕ) : Measurable (prefixAvg μ f k) :=
    (hsplice_meas k).stronglyMeasurable.integral_prod_right'.measurable
  have hsplice_int (k : ℕ) (v : ∀ i, α i) :
      Integrable (fun w => f (fun j => if j.val < k then v j else w j)) (Measure.pi μ) :=
    Integrable.of_bound
      ((hsplice_meas k).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun _ => by simpa [Real.norm_eq_abs] using hB _)
  let Y (i : Fin m) (v : ∀ j, α j) : ℝ := prefixAvg μ f (i.val + 1) v - prefixAvg μ f i.val v
  have hadapted : ∀ i j : Fin m, i < j → ∀ v z, Y i (Function.update v j z) = Y i v :=
    fun i j hij v z => by
      simp only [Y, prefixAvg_update_of_le μ f hij v z,
        prefixAvg_update_of_le μ f (Nat.le_of_lt hij) v z]
  have hmean : ∀ i v, ∫ z, Y i (Function.update v i z) ∂μ i = 0 := fun i v => by
    have hint1 : Integrable (fun z => prefixAvg μ f (i.val + 1) (Function.update v i z)) (μ i) :=
      Integrable.of_bound (((havg_meas _).comp
        (measurable_update'.comp (measurable_const.prodMk measurable_id)))).aestronglyMeasurable B
        (Filter.Eventually.of_forall fun _ => (norm_integral_le_integral_norm _).trans
          ((integral_mono (hsplice_int _ _).norm (integrable_const B)
            fun _ => by simpa [Real.norm_eq_abs] using hB _).trans_eq (by simp)))
    simp_rw [Y, prefixAvg_update_of_le μ f le_rfl v]
    rw [integral_sub hint1 (integrable_const _),
      integral_prefixAvg_succ_update μ i v (hsplice_int i.val v), integral_const]
    simp
  have hrange : ∀ i v, ∃ a : ℝ, ∀ z, Y i (Function.update v i z) ∈ Icc a (a + c i) := fun i v => by
    have : Nonempty (α i) := nonempty_of_isProbabilityMeasure (μ i)
    have hstep (z₁ z₂ : α i) :
        |Y i (Function.update v i z₁) - Y i (Function.update v i z₂)| ≤ c i := by
      dsimp only [Y]
      rw [prefixAvg_update_of_le μ f le_rfl v, prefixAvg_update_of_le μ f le_rfl v,
        sub_sub_sub_cancel_right]
      dsimp only [prefixAvg]
      rw [← integral_sub (hsplice_int _ _) (hsplice_int _ _), ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans
        ((integral_mono ((hsplice_int _ _).sub (hsplice_int _ _)).norm
          (integrable_const (c i : ℝ)) fun w => ?_).trans_eq (by simp))
      have heq : (fun j : Fin m => if j.val < i.val + 1 then Function.update v i z₁ j else w j) =
          Function.update
            (fun j : Fin m =>
              if j.val < i.val + 1 then Function.update v i z₂ j else w j) i z₁ := by
        ext j
        by_cases hji : j = i
        · subst hji; simp
        · simp only [Function.update_of_ne hji]
      rw [Real.norm_eq_abs, Pi.sub_apply, heq]; exact hdiff _ i z₁
    let z₀ : α i := Classical.arbitrary (α i)
    have hbdd : BddBelow (range fun z => Y i (Function.update v i z)) :=
      ⟨Y i (Function.update v i z₀) - c i, by
        rintro _ ⟨z, rfl⟩; linarith [(abs_le.mp (hstep z z₀)).1]⟩
    refine ⟨⨅ z, Y i (Function.update v i z), fun z => ⟨ciInf_le hbdd z, ?_⟩⟩
    linarith [show Y i (Function.update v i z) - c i ≤ ⨅ z', Y i (Function.update v i z') from
      le_ciInf fun z' => by linarith [(abs_le.mp (hstep z z')).2]]
  have htel : (fun v => f v - ∫ w, f w ∂Measure.pi μ) = fun v => ∑ i : Fin m, Y i v := by
    ext v
    rw [Fin.sum_univ_eq_sum_range (fun k => prefixAvg μ f (k + 1) v - prefixAvg μ f k v) m,
      Finset.sum_range_sub (fun k => prefixAvg μ f k v) m]
    simp [prefixAvg]
  exact htel ▸ ProbabilityTheory.hasSubgaussianMGF_sum_pi (μ := μ) (c := c)
    (fun _ => (havg_meas _).sub (havg_meas _)) hadapted hmean hrange

private theorem two_add_sq_le_exp_add_exp_neg (u : ℝ) : 2 + u ^ 2 ≤ exp u + exp (-u) := by
  suffices hpos : ∀ r : ℝ, 0 ≤ r → 2 + r ^ 2 ≤ exp r + exp (-r) by
    have hc := hpos |u| (abs_nonneg u)
    rw [sq_abs] at hc
    rcases le_total 0 u with h0 | h0
    · simpa only [abs_of_nonneg h0] using hc
    · simpa only [abs_of_nonpos h0, neg_neg, add_comm (exp (-u))] using hc
  intro r hr
  let g : ℝ → ℝ := fun s => exp s + exp (-s) - 2 - s ^ 2
  let g' : ℝ → ℝ := fun s => exp s - exp (-s) - 2 * s
  have hdg' (s : ℝ) : HasDerivAt g' (exp s + exp (-s) - 2) s := by
    have h1 := ((hasDerivAt_exp s).sub (((hasDerivAt_id s).neg).exp)).sub
      ((hasDerivAt_id s).const_mul 2)
    have heq : exp s - exp (-s) * -1 - 2 * 1 = exp s + exp (-s) - 2 := by ring
    exact heq ▸ h1
  have hdg'0 (s : ℝ) : 0 ≤ exp s + exp (-s) - 2 := by
    have h1 : exp (s / 2) * exp (-(s / 2)) = 1 := by rw [← exp_add]; simp
    have h2 : exp s = exp (s / 2) ^ 2 := by rw [sq, ← exp_add]; ring_nf
    have h3 : exp (-s) = exp (-(s / 2)) ^ 2 := by rw [sq, ← exp_add]; ring_nf
    nlinarith [sq_nonneg (exp (s / 2) - exp (-(s / 2)))]
  have hg'_mono : Monotone g' := monotone_of_deriv_nonneg (fun s => (hdg' s).differentiableAt)
    fun s => (hdg' s).deriv.symm ▸ hdg'0 s
  have hdg (s : ℝ) : HasDerivAt g (g' s) s := by
    have h1 := (((hasDerivAt_exp s).add (((hasDerivAt_id s).neg).exp)).sub_const 2).sub
      (hasDerivAt_pow 2 s)
    have heq : exp s + exp (-s) * -1 - (2 : ℕ) * s ^ (2 - 1) = g' s := by dsimp [g']; ring
    exact heq ▸ h1
  have hg_mono : MonotoneOn g (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ => (hdg s).continuousAt.continuousWithinAt)
      (fun s _ => (hdg s).differentiableAt.differentiableWithinAt)
      fun s hs => by
        rw [(hdg s).deriv]
        rw [interior_Ici] at hs
        simpa [g'] using hg'_mono hs.le
  have h0 := hg_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr) hr
  dsimp only [g] at h0; norm_num at h0; linarith

/-- A `c`-sub-Gaussian random variable on a probability space has variance at most `c`. -/
theorem variance_le_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {c : ℝ≥0} (h : HasSubgaussianMGF X c P) :
    variance X P ≤ (c : ℝ) := by
  have hmem : MemLp X 2 P := by simpa using h.memLp (2 : ℝ≥0)
  have hbound (t : ℝ) (ht : 0 < t) :
      ∫ ω, X ω ^ 2 ∂P ≤ 2 * (exp ((c : ℝ) * t ^ 2 / 2) - 1) / t ^ 2 := by
    have hint1 : Integrable (fun ω => 1 + t ^ 2 * X ω ^ 2 / 2) P :=
      (integrable_const 1).add ((hmem.integrable_sq.const_mul (t ^ 2)).div_const 2)
    have hneg_int : Integrable (fun ω => exp (-t * X ω)) P := h.integrable_exp_mul (-t)
    have hint2 : Integrable (fun ω => (exp (t * X ω) + exp (-t * X ω)) / 2) P :=
      ((h.integrable_exp_mul t).add hneg_int).div_const 2
    have hle := integral_mono hint1 hint2 fun ω => by
      have hc := two_add_sq_le_exp_add_exp_neg (t * X ω)
      rw [mul_pow, ← neg_mul] at hc; linarith
    rw [integral_add (integrable_const 1) ((hmem.integrable_sq.const_mul _).div_const 2),
      integral_const, integral_div, integral_const_mul, integral_div,
      integral_add (h.integrable_exp_mul t) hneg_int] at hle
    have hm1 : ∫ ω, exp (t * X ω) ∂P ≤ exp ((c : ℝ) * t ^ 2 / 2) := h.mgf_le t
    have hm2 : ∫ ω, exp (-t * X ω) ∂P ≤ exp ((c : ℝ) * t ^ 2 / 2) := by
      have h2 := h.mgf_le (-t)
      rw [mgf, neg_sq] at h2; exact h2
    simp only [probReal_univ, smul_eq_mul, mul_one] at hle
    rw [le_div_iff₀ (sq_pos_of_pos ht)]; linarith
  have hd : HasDerivAt (fun s : ℝ => exp ((c : ℝ) * s / 2)) ((c : ℝ) / 2) 0 := by
    have h0 := (((hasDerivAt_id (0 : ℝ)).const_mul (c : ℝ)).div_const 2).exp
    have heq : exp ((c : ℝ) * 0 / 2) * ((c : ℝ) * 1 / 2) = (c : ℝ) / 2 := by simp
    exact heq ▸ h0
  have htend : Filter.Tendsto (fun s : ℝ => 2 * (exp ((c : ℝ) * s / 2) - 1) / s)
      (nhdsWithin 0 (Ioi 0)) (nhds (c : ℝ)) := by
    have h2 := hd.tendsto_slope_zero_right.const_mul 2
    have hfn : (fun x : ℝ => 2 * (x⁻¹ • (exp ((c : ℝ) * (0 + x) / 2) - exp ((c : ℝ) * 0 / 2)))) =
        fun s : ℝ => 2 * (exp ((c : ℝ) * s / 2) - 1) / s := by
      ext s; simp only [zero_add, mul_zero, zero_div, exp_zero, smul_eq_mul]; ring
    rw [hfn, show 2 * ((c : ℝ) / 2) = (c : ℝ) by ring] at h2
    exact h2
  have hsq_tend : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ ^ 2) Filter.atTop
      (nhdsWithin 0 (Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Filter.Eventually.of_forall fun _ => Set.mem_Ioi.mpr (by positivity))
    simpa using (tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right Filter.atTop
      (1 : ℝ) tendsto_natCast_atTop_atTop)).pow 2
  exact (variance_le_expectation_sq h.aestronglyMeasurable).trans
    (ge_of_tendsto (htend.comp hsq_tend)
      (Filter.Eventually.of_forall fun n => hbound (((n : ℝ) + 1)⁻¹) (by positivity)))

/-! ### Part 3: Independent-row Hermitian matrices and distribution-free concentration -/

/-- Coordinate space for the `r`-th lower-triangular row of a Hermitian matrix over `𝕜`:
strictly lower-triangular off-diagonal entries `Fin r → 𝕜` and a real diagonal entry `ℝ`. -/
abbrev HermitianRow (𝕜 : Type*) (r : ℕ) : Type _ := (Fin r → 𝕜) × ℝ

/-- Assemble an `m × m` Hermitian matrix over `[RCLike 𝕜]` from its lower-triangular rows. -/
@[expose] def hermitianOfRows {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (v : ∀ r : Fin m, HermitianRow 𝕜 r) : Matrix (Fin m) (Fin m) 𝕜 :=
  Matrix.of fun i j =>
    if h : j.val < i.val then (v i).1 ⟨j.val, h⟩
    else if h' : i.val < j.val then star ((v j).1 ⟨i.val, h'⟩)
    else ((v i).2 : 𝕜)

/-- The `m^{-1/2}`-normalized Hermitian Wigner matrix `W = √(m⁻¹) • hermitianOfRows v`. -/
@[expose] noncomputable def wignerMatrix {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (v : ∀ r : Fin m, HermitianRow 𝕜 r) : Matrix (Fin m) (Fin m) 𝕜 :=
  (√((m : ℝ)⁻¹) : 𝕜) • hermitianOfRows v

theorem isHermitian_hermitianOfRows {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (v : ∀ r : Fin m, HermitianRow 𝕜 r) : (hermitianOfRows v).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, hermitianOfRows, Matrix.of_apply]
  by_cases h1 : i.val < j.val
  · simp [h1, Nat.not_lt.mpr h1.le]
  · by_cases h2 : j.val < i.val
    · simp [h1, h2]
    · obtain rfl : i = j := Fin.ext (by omega); simp

theorem isHermitian_smul_hermitianOfRows {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} (s : ℝ)
    (v : ∀ r : Fin m, HermitianRow 𝕜 r) :
    ((s : 𝕜) • hermitianOfRows v).IsHermitian := by
  ext i j
  have h := congrFun (congrFun (isHermitian_hermitianOfRows v).eq i) j
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul',
    RCLike.star_def, RCLike.conj_ofReal] at h ⊢
  rw [h]

theorem isHermitian_wignerMatrix {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (v : ∀ r : Fin m, HermitianRow 𝕜 r) : (wignerMatrix v).IsHermitian :=
  isHermitian_smul_hermitianOfRows _ v

private theorem hermitianOfRows_update_offRowCol {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (v : ∀ r : Fin m, HermitianRow 𝕜 r) (r : Fin m) (z : HermitianRow 𝕜 r)
    {i j : Fin m} (hi : i ≠ r) (hj : j ≠ r) :
    hermitianOfRows (Function.update v r z) i j = hermitianOfRows v i j := by
  simp only [hermitianOfRows, Matrix.of_apply]
  split_ifs <;> simp [Function.update_of_ne hi, Function.update_of_ne hj]

private theorem continuous_hermitianOfRows {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} :
    Continuous (hermitianOfRows (𝕜 := 𝕜) (m := m)) := by
  refine continuous_matrix fun i j => ?_
  simp only [hermitianOfRows, Matrix.of_apply]
  split_ifs with h h'
  · exact (continuous_apply (⟨j.val, h⟩ : Fin i.val)).comp
      (continuous_fst.comp (continuous_apply i))
  · exact continuous_star.comp ((continuous_apply (⟨i.val, h'⟩ : Fin j.val)).comp
      (continuous_fst.comp (continuous_apply j)))
  · exact RCLike.continuous_ofReal.comp (continuous_snd.comp (continuous_apply i))

/-- Each eigenvalue `v ↦ ((s : 𝕜) • hermitianOfRows v).eigenvalues k` is continuous, by Weyl's
perturbation inequality `Matrix.IsHermitian.weyl_abs_sub_le_of_eigenvalues₀`. -/
private theorem continuous_eigenvalues_smul_hermitianOfRows {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (s : ℝ) (k : Fin m) :
    Continuous (fun v : ∀ r : Fin m, HermitianRow 𝕜 r =>
      (isHermitian_smul_hermitianOfRows s v).eigenvalues k) := by
  let _ : NormedAddCommGroup (Matrix (Fin m) (Fin m) 𝕜) := Matrix.linftyOpNormedAddCommGroup
  let _ : NormedSpace 𝕜 (Matrix (Fin m) (Fin m) 𝕜) := Matrix.linftyOpNormedSpace
  have hM : Continuous (fun v : ∀ r : Fin m, HermitianRow 𝕜 r =>
      (s : 𝕜) • hermitianOfRows v) := Continuous.const_smul continuous_hermitianOfRows (s : 𝕜)
  let g : (∀ r : Fin m, HermitianRow 𝕜 r) → EuclideanSpace 𝕜 (Fin m) →L[𝕜]
      EuclideanSpace 𝕜 (Fin m) :=
    fun v => Matrix.toEuclideanCLM (𝕜 := 𝕜) ((s : 𝕜) • hermitianOfRows v)
  let toCLM : Matrix (Fin m) (Fin m) 𝕜 →ₗ[𝕜]
      (EuclideanSpace 𝕜 (Fin m) →L[𝕜] EuclideanSpace 𝕜 (Fin m)) :=
    { toFun := fun A => Matrix.toEuclideanCLM (𝕜 := 𝕜) A
      map_add' := fun _ _ => by
        ext x i
        simp
      map_smul' := fun _ _ => by
        ext x i
        simp }
  have hg : Continuous g := toCLM.continuous_of_finiteDimensional.comp hM
  rw [continuous_iff_continuousAt]
  intro v₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := v₀)) ε hε
  refine ⟨δ, hδ, fun v hv => ?_⟩
  rw [Real.dist_eq]
  have hsub : ((s : 𝕜) • hermitianOfRows v - (s : 𝕜) • hermitianOfRows v₀).IsHermitian :=
    (isHermitian_smul_hermitianOfRows s v).sub (isHermitian_smul_hermitianOfRows s v₀)
  have hop (j : Fin (Fintype.card (Fin m))) : |hsub.eigenvalues₀ j| ≤ ‖g v - g v₀‖ := by
    set j' : Fin m := Fintype.equivOfCardEq (Fintype.card_fin _) j
    have heig : (g v - g v₀) (hsub.eigenvectorBasis j') =
        (hsub.eigenvalues₀ j : 𝕜) • hsub.eigenvectorBasis j' := by
      have hj_eq : hsub.eigenvalues j' = hsub.eigenvalues₀ j := by
        simp [j', Matrix.IsHermitian.eigenvalues]
      have hmul := hsub.mulVec_eigenvectorBasis j'
      have hclm : (g v - g v₀) (hsub.eigenvectorBasis j') =
          (WithLp.equiv 2 (Fin m → 𝕜)).symm
            (((s : 𝕜) • hermitianOfRows v - (s : 𝕜) • hermitianOfRows v₀) *ᵥ
              (hsub.eigenvectorBasis j').ofLp) := by
        ext i
        simp [g, Matrix.sub_mulVec]
      rw [hclm, hmul, hj_eq]
      ext i
      simp
    have hnorm := ContinuousLinearMap.le_opNorm (g v - g v₀) (hsub.eigenvectorBasis j')
    rwa [heig, norm_smul, hsub.eigenvectorBasis.orthonormal.1 j', mul_one, mul_one,
      RCLike.norm_ofReal] at hnorm
  set k₀ := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm k
  have hweyl := Matrix.IsHermitian.weyl_abs_sub_le_of_eigenvalues₀
    (isHermitian_smul_hermitianOfRows s v₀) hsub hop k₀
  have hadd : ((isHermitian_smul_hermitianOfRows s v₀).add hsub).eigenvalues₀ k₀ =
      (isHermitian_smul_hermitianOfRows s v).eigenvalues₀ k₀ := by
    have heq : (s : 𝕜) • hermitianOfRows v₀ + ((s : 𝕜) • hermitianOfRows v -
        (s : 𝕜) • hermitianOfRows v₀) = (s : 𝕜) • hermitianOfRows v := add_sub_cancel _ _
    have hcongr : ∀ (M₁ M₂ : Matrix (Fin m) (Fin m) 𝕜) (h₁ : M₁.IsHermitian) (h₂ : M₂.IsHermitian),
        M₁ = M₂ → h₁.eigenvalues₀ k₀ = h₂.eigenvalues₀ k₀ := by
      rintro M _ _ _ rfl
      rfl
    exact hcongr _ _ _ _ heq
  rw [hadd] at hweyl
  simp only [Matrix.IsHermitian.eigenvalues]
  exact hweyl.trans_lt (by simpa [dist_eq_norm] using hδ_spec hv)

private theorem measurable_eigCount_smul_hermitianOfRows {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (s : ℝ) {I : Set ℝ} (hI : MeasurableSet I) :
    Measurable (fun v : ∀ r : Fin m, HermitianRow 𝕜 r =>
      (eigCount (isHermitian_smul_hermitianOfRows s v).eigenvalues I : ℝ)) := by
  classical
  have heq : (fun v : ∀ r : Fin m, HermitianRow 𝕜 r =>
      (eigCount (isHermitian_smul_hermitianOfRows s v).eigenvalues I : ℝ)) =
      fun v => ∑ k : Fin m, Set.indicator I (fun _ => (1 : ℝ))
        ((isHermitian_smul_hermitianOfRows s v).eigenvalues k) := by
    ext v; simp [eigCount, Set.indicator_apply]
  rw [heq]
  exact Finset.measurable_sum _ fun k _ => (measurable_const.indicator hI).comp
    (continuous_eigenvalues_smul_hermitianOfRows s k).measurable

/-- **Distribution-free sub-Gaussian concentration of `empiricalCDF`** for any `m × m` Hermitian
random matrix with independent lower-triangular rows (under arbitrary real scaling `s`, including
`wignerMatrix` at `s = √(m⁻¹)`). -/
theorem hasSubgaussianMGF_empiricalCDF_sub_mean {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} (hm : 0 < m)
    {μ : ∀ r : Fin m, Measure (HermitianRow 𝕜 r)} [∀ r, IsProbabilityMeasure (μ r)]
    (s x : ℝ) :
    let F := fun v => empiricalCDF (isHermitian_smul_hermitianOfRows s v).eigenvalues x
    HasSubgaussianMGF (fun v => F v - ∫ w, F w ∂Measure.pi μ)
      ((4 * (m : ℝ≥0))⁻¹) (Measure.pi μ) := by
  intro F
  have hmeas : Measurable F :=
    (measurable_eigCount_smul_hermitianOfRows s measurableSet_Iic).div_const _
  have hsub := hasSubgaussianMGF_sub_integral_of_boundedDifferences_pi (μ := μ) hmeas (B := 1)
    (fun v => by
      have h := empiricalCDF_mem_Icc (isHermitian_smul_hermitianOfRows s v).eigenvalues x
      exact abs_le.mpr ⟨by linarith [h.1], h.2⟩)
    (c := fun _ => (m : ℝ≥0)⁻¹) (fun v r z => by
      simpa only [NNReal.coe_inv, NNReal.coe_natCast] using
        abs_empiricalCDF_sub_le_of_offRowCol_eq
          (isHermitian_smul_hermitianOfRows s (Function.update v r z))
          (isHermitian_smul_hermitianOfRows s v) r
          (fun i j hi hj => by simp [hermitianOfRows_update_offRowCol v r z hi hj]) x)
  have hpar : (∑ _ : Fin m, ((m : ℝ≥0)⁻¹ / 2) ^ 2) = (4 * (m : ℝ≥0))⁻¹ := by
    apply NNReal.eq
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    push_cast; simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hm']; ring
  exact hpar ▸ hsub

/-- Two-sided tail bound `P(|X| ≥ t) ≤ 2 exp(-t² / (2 c))` from `HasSubgaussianMGF X c P`. -/
private theorem measureReal_abs_ge_le_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {c : ℝ≥0}
    (hsg : HasSubgaussianMGF X c P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {v | t ≤ |X v|} ≤ 2 * exp (-t ^ 2 / (2 * (c : ℝ))) := by
  have hsub : {v | t ≤ |X v|} ⊆ {v | t ≤ X v} ∪ {v | t ≤ -X v} := fun v hv => by
    change t ≤ |X v| at hv
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    exact le_abs.mp hv
  calc P.real {v | t ≤ |X v|}
      ≤ P.real {v | t ≤ X v} + P.real {v | t ≤ -X v} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ exp (-t ^ 2 / (2 * (c : ℝ))) + exp (-t ^ 2 / (2 * (c : ℝ))) :=
        add_le_add (hsg.measure_ge_le ht) (hsg.neg.measure_ge_le ht)
    _ = 2 * exp (-t ^ 2 / (2 * (c : ℝ))) := by ring

/-- Two-sided exponential tail bound `P(|F_H(x) - 𝔼 F_H(x)| ≥ t) ≤ 2 exp(-2 m t²)` for the
empirical CDF of any independent-row Hermitian random matrix. -/
theorem measure_abs_empiricalCDF_sub_mean_ge_le {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} (hm : 0 < m)
    {μ : ∀ r : Fin m, Measure (HermitianRow 𝕜 r)} [∀ r, IsProbabilityMeasure (μ r)]
    (s x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let F := fun v => empiricalCDF (isHermitian_smul_hermitianOfRows s v).eigenvalues x
    (Measure.pi μ).real {v | t ≤ |F v - ∫ w, F w ∂Measure.pi μ|} ≤
      2 * exp (-2 * (m : ℝ) * t ^ 2) := by
  intro F
  have hexp : -t ^ 2 / (2 * ((4 * (m : ℝ≥0))⁻¹ : ℝ)) = -2 * (m : ℝ) * t ^ 2 := by
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    push_cast
    field_simp [hm']
    ring
  rw [← hexp]
  exact measureReal_abs_ge_le_of_hasSubgaussianMGF
    (hasSubgaussianMGF_empiricalCDF_sub_mean (μ := μ) hm s x) ht

/-- **Distribution-free sub-Gaussian concentration of closed-interval eigenvalue counts**
`eigCount · (Icc a b)` with variance proxy `m`. -/
theorem hasSubgaussianMGF_eigCount_Icc_sub_mean {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {μ : ∀ r : Fin m, Measure (HermitianRow 𝕜 r)} [∀ r, IsProbabilityMeasure (μ r)]
    (s a b : ℝ) :
    let N := fun v => (eigCount (isHermitian_smul_hermitianOfRows s v).eigenvalues (Icc a b) : ℝ)
    HasSubgaussianMGF (fun v => N v - ∫ w, N w ∂Measure.pi μ) (m : ℝ≥0) (Measure.pi μ) := by
  intro N
  have hsub := hasSubgaussianMGF_sub_integral_of_boundedDifferences_pi (μ := μ)
    (measurable_eigCount_smul_hermitianOfRows s measurableSet_Icc) (B := m)
    (fun v => by
      classical
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      have hcard : eigCount (isHermitian_smul_hermitianOfRows s v).eigenvalues (Icc a b) ≤ m := by
        simpa [eigCount] using Finset.card_filter_le (Finset.univ : Finset (Fin m))
          (fun i => (isHermitian_smul_hermitianOfRows s v).eigenvalues i ∈ Icc a b)
      exact_mod_cast hcard)
    (c := fun _ => 2) (fun v r z =>
      abs_eigCount_Icc_sub_le_two_of_offRowCol_eq
        (isHermitian_smul_hermitianOfRows s (Function.update v r z))
        (isHermitian_smul_hermitianOfRows s v) r
        (fun i j hi hj => by simp [hermitianOfRows_update_offRowCol v r z hi hj]) a b)
  have hc_eq : (∑ _ : Fin m, ((2 : ℝ≥0) / 2) ^ 2) = (m : ℝ≥0) := by apply NNReal.eq; simp
  exact hc_eq ▸ hsub

/-- Two-sided exponential concentration `P(|N_H([a, b]) - 𝔼 N_H([a, b])| ≥ u) ≤ 2 exp(-u² / (2 m))`
for closed-interval eigenvalue counts of any independent-row Hermitian random matrix. -/
theorem measure_abs_eigCount_Icc_sub_mean_ge_le {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {μ : ∀ r : Fin m, Measure (HermitianRow 𝕜 r)} [∀ r, IsProbabilityMeasure (μ r)]
    (s a b : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    let N := fun v => (eigCount (isHermitian_smul_hermitianOfRows s v).eigenvalues (Icc a b) : ℝ)
    (Measure.pi μ).real {v | u ≤ |N v - ∫ w, N w ∂Measure.pi μ|} ≤
      2 * exp (-u ^ 2 / (2 * (m : ℝ))) :=
  measureReal_abs_ge_le_of_hasSubgaussianMGF
    (hasSubgaussianMGF_eigCount_Icc_sub_mean (μ := μ) s a b) hu

private theorem continuous_empiricalStieltjes_smul {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (s : ℝ) {z : ℂ} (hz : 0 < z.im) :
    Continuous (fun v : ∀ r : Fin m, HermitianRow 𝕜 r =>
      empiricalStieltjes (isHermitian_smul_hermitianOfRows s v).eigenvalues z) := by
  unfold empiricalStieltjes
  have hterm (k : Fin m) : Continuous (fun v : ∀ r : Fin m, HermitianRow 𝕜 r =>
      (((isHermitian_smul_hermitianOfRows s v).eigenvalues k : ℂ) - z)⁻¹) :=
    Continuous.inv₀ ((Complex.continuous_ofReal.comp
      (continuous_eigenvalues_smul_hermitianOfRows s k)).sub continuous_const)
      fun _ h => by have := congrArg Complex.im h; simp at this; linarith
  exact continuous_const.mul (by fun_prop)

private theorem stieltjes_proxy_eq {m : ℕ} (hm : 0 < m) {z : ℂ} (hz : 0 < z.im) :
    (∑ _ : Fin m, (2 / ((m : ℝ≥0) * ⟨z.im, hz.le⟩) / 2) ^ 2) =
      ((m : ℝ≥0) * ⟨z.im, hz.le⟩ ^ 2)⁻¹ := by
  apply NNReal.eq
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have h1 : (((∑ _ : Fin m, (2 / ((m : ℝ≥0) * ⟨z.im, hz.le⟩) / 2) ^ 2) : ℝ≥0) : ℝ) =
      (m : ℝ) * (2 / ((m : ℝ) * z.im) / 2) ^ 2 := by
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast,
      NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat]; rfl
  have h2 : ((((m : ℝ≥0) * ⟨z.im, hz.le⟩ ^ 2)⁻¹ : ℝ≥0) : ℝ) = ((m : ℝ) * z.im ^ 2)⁻¹ := by
    simp only [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast]; rfl
  rw [h1, h2]; field_simp [hm', hz.ne']

private theorem hasSubgaussianMGF_proj_empiricalStieltjes_sub_mean {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (hm : 0 < m) {μ : ∀ r : Fin m, Measure (HermitianRow 𝕜 r)} [∀ r, IsProbabilityMeasure (μ r)]
    (s : ℝ) {z : ℂ} (hz : 0 < z.im) (proj : ℂ → ℝ)
    (hcont : Continuous proj) (habs : ∀ w : ℂ, |proj w| ≤ ‖w‖)
    (hdiff : ∀ (A B : Matrix (Fin m) (Fin m) 𝕜) (hA : A.IsHermitian) (hB : B.IsHermitian)
      (r : Fin m), (∀ i j, i ≠ r → j ≠ r → A i j = B i j) →
      |proj (empiricalStieltjes hA.eigenvalues z) - proj (empiricalStieltjes hB.eigenvalues z)| ≤
        2 / ((m : ℝ) * z.im)) :
    let g := fun v => proj (empiricalStieltjes (isHermitian_smul_hermitianOfRows s v).eigenvalues z)
    HasSubgaussianMGF (fun v => g v - ∫ w, g w ∂Measure.pi μ)
      (((m : ℝ≥0) * ⟨z.im, hz.le⟩ ^ 2)⁻¹) (Measure.pi μ) := by
  intro g
  have hsub := hasSubgaussianMGF_sub_integral_of_boundedDifferences_pi (μ := μ)
    (hcont.comp (continuous_empiricalStieltjes_smul s hz)).measurable
    (B := z.im⁻¹) (fun _ => (habs _).trans (norm_empiricalStieltjes_le _ hz))
    (c := fun _ => 2 / ((m : ℝ≥0) * ⟨z.im, hz.le⟩)) fun v r w =>
      (hdiff _ _ (isHermitian_smul_hermitianOfRows s (Function.update v r w))
        (isHermitian_smul_hermitianOfRows s v) r
        (fun i j hi hj => by simp [hermitianOfRows_update_offRowCol v r w hi hj])).trans_eq
        (by push_cast; rfl)
  exact stieltjes_proxy_eq hm hz ▸ hsub

/-- Sub-Gaussian concentration of `Re (empiricalStieltjes · z)` with variance proxy
`(m * z.im ^ 2)⁻¹`. -/
theorem hasSubgaussianMGF_re_empiricalStieltjes_sub_mean {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (hm : 0 < m) {μ : ∀ r : Fin m, Measure (HermitianRow 𝕜 r)} [∀ r, IsProbabilityMeasure (μ r)]
    (s : ℝ) {z : ℂ} (hz : 0 < z.im) :
    let g := fun v => (empiricalStieltjes (isHermitian_smul_hermitianOfRows s v).eigenvalues z).re
    HasSubgaussianMGF (fun v => g v - ∫ w, g w ∂Measure.pi μ)
      (((m : ℝ≥0) * ⟨z.im, hz.le⟩ ^ 2)⁻¹) (Measure.pi μ) :=
  hasSubgaussianMGF_proj_empiricalStieltjes_sub_mean hm s hz Complex.re Complex.continuous_re
    Complex.abs_re_le_norm fun _ _ hA hB r hoff =>
      abs_re_empiricalStieltjes_sub_le_of_offRowCol_eq hA hB r hoff hz

/-- Sub-Gaussian concentration of `Im (empiricalStieltjes · z)` with variance proxy
`(m * z.im ^ 2)⁻¹`. -/
theorem hasSubgaussianMGF_im_empiricalStieltjes_sub_mean {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (hm : 0 < m) {μ : ∀ r : Fin m, Measure (HermitianRow 𝕜 r)} [∀ r, IsProbabilityMeasure (μ r)]
    (s : ℝ) {z : ℂ} (hz : 0 < z.im) :
    let g := fun v => (empiricalStieltjes (isHermitian_smul_hermitianOfRows s v).eigenvalues z).im
    HasSubgaussianMGF (fun v => g v - ∫ w, g w ∂Measure.pi μ)
      (((m : ℝ≥0) * ⟨z.im, hz.le⟩ ^ 2)⁻¹) (Measure.pi μ) :=
  hasSubgaussianMGF_proj_empiricalStieltjes_sub_mean hm s hz Complex.im Complex.continuous_im
    Complex.abs_im_le_norm fun _ _ hA hB r hoff =>
      abs_im_empiricalStieltjes_sub_le_of_offRowCol_eq hA hB r hoff hz

/-- **Distribution-free Stieltjes-transform variance bound**
`Var(Re s_m(z)) + Var(Im s_m(z)) ≤ 2 / (m * z.im ^ 2)` for every independent-row Hermitian random
matrix and every `z : ℂ` with `0 < z.im`. -/
theorem variance_empiricalStieltjes_le {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} (hm : 0 < m)
    {μ : ∀ r : Fin m, Measure (HermitianRow 𝕜 r)} [∀ r, IsProbabilityMeasure (μ r)]
    (s : ℝ) {z : ℂ} (hz : 0 < z.im) :
    let S := fun v => empiricalStieltjes (isHermitian_smul_hermitianOfRows s v).eigenvalues z
    variance (fun v => (S v).re) (Measure.pi μ) + variance (fun v => (S v).im) (Measure.pi μ) ≤
      2 / ((m : ℝ) * z.im ^ 2) := by
  intro S
  have hre := variance_le_of_hasSubgaussianMGF
    (hasSubgaussianMGF_re_empiricalStieltjes_sub_mean (μ := μ) hm s hz)
  have him := variance_le_of_hasSubgaussianMGF
    (hasSubgaussianMGF_im_empiricalStieltjes_sub_mean (μ := μ) hm s hz)
  have hmr : AEStronglyMeasurable (fun v => (S v).re) (Measure.pi μ) :=
    (Complex.continuous_re.comp (continuous_empiricalStieltjes_smul s hz)).aestronglyMeasurable
  have hmi : AEStronglyMeasurable (fun v => (S v).im) (Measure.pi μ) :=
    (Complex.continuous_im.comp (continuous_empiricalStieltjes_smul s hz)).aestronglyMeasurable
  have hval : ((((m : ℝ≥0) * ⟨z.im, hz.le⟩ ^ 2)⁻¹ : ℝ≥0) : ℝ) = ((m : ℝ) * z.im ^ 2)⁻¹ := by
    simp only [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast]; rfl
  rw [variance_sub_const hmr, hval] at hre
  rw [variance_sub_const hmi, hval] at him
  linarith [show ((m : ℝ) * z.im ^ 2)⁻¹ + ((m : ℝ) * z.im ^ 2)⁻¹ = 2 / ((m : ℝ) * z.im ^ 2) by
    ring]

/-- **Distribution-free exponential concentration of `empiricalStieltjes`**
[Tao, Section 2.4][Tao2012],
[Anderson, Guionnet, and Zeitouni, Sections 2.3–2.4][AndersonGuionnetZeitouni2010]:
`P(‖s_m(z) - 𝔼 s_m(z)‖ ≥ t) ≤ 4 exp(-m * z.im ^ 2 * t ^ 2 / 4)`. -/
theorem measure_norm_empiricalStieltjes_sub_mean_ge_le {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} (hm : 0 < m)
    {μ : ∀ r : Fin m, Measure (HermitianRow 𝕜 r)} [∀ r, IsProbabilityMeasure (μ r)]
    (s : ℝ) {z : ℂ} (hz : 0 < z.im) {t : ℝ} (ht : 0 ≤ t) :
    let S := fun v => empiricalStieltjes (isHermitian_smul_hermitianOfRows s v).eigenvalues z
    (Measure.pi μ).real {v | t ≤ ‖S v - ∫ w, S w ∂Measure.pi μ‖} ≤
      4 * exp (-(m : ℝ) * z.im ^ 2 * t ^ 2 / 4) := by
  intro S
  have hS_int : Integrable S (Measure.pi μ) :=
    Integrable.of_bound (continuous_empiricalStieltjes_smul s hz).aestronglyMeasurable z.im⁻¹
      (Filter.Eventually.of_forall fun _ => norm_empiricalStieltjes_le _ hz)
  have hre_int : (∫ w, S w ∂Measure.pi μ).re = ∫ w, (S w).re ∂Measure.pi μ := by
    simpa [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm hS_int).symm
  have him_int : (∫ w, S w ∂Measure.pi μ).im = ∫ w, (S w).im ∂Measure.pi μ := by
    simpa [Complex.imCLM_apply] using (Complex.imCLM.integral_comp_comm hS_int).symm
  set u := t / √2
  have hu : 0 ≤ u := div_nonneg ht (sqrt_nonneg 2)
  let X (v) := (S v).re - ∫ w, (S w).re ∂Measure.pi μ
  let Y (v) := (S v).im - ∫ w, (S w).im ∂Measure.pi μ
  have hcover : {v | t ≤ ‖S v - ∫ w, S w ∂Measure.pi μ‖} ⊆
      ({v | u ≤ X v} ∪ {v | u ≤ -X v}) ∪ ({v | u ≤ Y v} ∪ {v | u ≤ -Y v}) := fun v hv => by
    by_contra hnot
    simp only [mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have hnsq : ‖S v - ∫ w, S w ∂Measure.pi μ‖ ^ 2 = X v ^ 2 + Y v ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, hre_int, him_int, X, Y]; ring
    have hu2 : 2 * u ^ 2 = t ^ 2 := by dsimp only [u]; rw [div_pow, sq_sqrt (by norm_num)]; ring
    have hx2 : X v ^ 2 < u ^ 2 := sq_lt_sq.mpr
      ((abs_lt.mpr ⟨by linarith [hnot.1.2], hnot.1.1⟩).trans_le (le_abs_self u))
    have hy2 : Y v ^ 2 < u ^ 2 := sq_lt_sq.mpr
      ((abs_lt.mpr ⟨by linarith [hnot.2.2], hnot.2.1⟩).trans_le (le_abs_self u))
    nlinarith [show t ≤ ‖S v - ∫ w, S w ∂Measure.pi μ‖ from hv,
      norm_nonneg (S v - ∫ w, S w ∂Measure.pi μ)]
  have hsgX := hasSubgaussianMGF_re_empiricalStieltjes_sub_mean (μ := μ) hm s hz
  have hsgY := hasSubgaussianMGF_im_empiricalStieltjes_sub_mean (μ := μ) hm s hz
  have hexp : -u ^ 2 / (2 * ((((m : ℝ≥0) * ⟨z.im, hz.le⟩ ^ 2)⁻¹ : ℝ≥0) : ℝ)) =
      -(m : ℝ) * z.im ^ 2 * t ^ 2 / 4 := by
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hval : ((((m : ℝ≥0) * ⟨z.im, hz.le⟩ ^ 2)⁻¹ : ℝ≥0) : ℝ) = ((m : ℝ) * z.im ^ 2)⁻¹ := by
      simp only [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast]; rfl
    rw [hval]; dsimp only [u]
    rw [div_pow, sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    field_simp [hm', hz.ne']; ring
  calc (Measure.pi μ).real {v | t ≤ ‖S v - ∫ w, S w ∂Measure.pi μ‖}
      ≤ ((Measure.pi μ).real {v | u ≤ X v} + (Measure.pi μ).real {v | u ≤ -X v}) +
          ((Measure.pi μ).real {v | u ≤ Y v} + (Measure.pi μ).real {v | u ≤ -Y v}) :=
        (measureReal_mono hcover).trans ((measureReal_union_le _ _).trans
          (add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)))
    _ ≤ (exp (-(m : ℝ) * z.im ^ 2 * t ^ 2 / 4) + exp (-(m : ℝ) * z.im ^ 2 * t ^ 2 / 4)) +
          (exp (-(m : ℝ) * z.im ^ 2 * t ^ 2 / 4) + exp (-(m : ℝ) * z.im ^ 2 * t ^ 2 / 4)) := by
        rw [← hexp]
        exact add_le_add (add_le_add (hsgX.measure_ge_le hu) (hsgX.neg.measure_ge_le hu))
          (add_le_add (hsgY.measure_ge_le hu) (hsgY.neg.measure_ge_le hu))
    _ = 4 * exp (-(m : ℝ) * z.im ^ 2 * t ^ 2 / 4) := by ring

end Cslib.Probability.RandomMatrix
