/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.SpeechCoding.LinearPrediction.SpectralDensity
import CslibFrontier.Foundations.Analysis.Complex.FejerRiesz
import CslibFrontier.Foundations.Analysis.Complex.ZeroFreePolynomial

/-!
# Linear prediction for rational spectral densities

A positive rational spectral density has the form `c * ‖B / A‖ ^ 2` on the unit circle for two
polynomials `A` and `B` with constant coefficient one and without zeros in the closed unit disc of
the delay. For such a density the least error of a prediction from the infinite past is `c`, and
the optimal prediction error filter is the rational filter `A / B`.

## Main results

* `Cslib.LinearPrediction.exists_spectral_factorization`: the factorization of a quotient of two
  positive cosine polynomials.
* `Cslib.LinearPrediction.HasSpectralDensity.norm_innovation_sq_eq_of_rational`: the least error.
* `Cslib.LinearPrediction.HasSpectralDensity.filter_innovation_eq`: the prediction errors `e` of
  `x` satisfy the difference equation `B e = A x`.
* `Cslib.LinearPrediction.innovation_of_density_cos_two_mul`: the density `17 - 15 cos 2ω`.

## Proof outline

The least error follows from the error formula, since the mean of `log ‖A‖` on the circle is zero.
For the optimal filter, let `Q` be a finite approximate inverse of `B`. The output of `A * Q` has a
mean square close to `c`, so it is close to the prediction error, and `B` maps it to a sequence
close to the output of `A`.

## References

* [A. Gersho and R. M. Gray, *Vector Quantization and Signal Compression*][GershoGray1992], §4.9
  and Problems 4.9 and 4.15
* [M. A. Dritschel and J. Rovnyak, *The Operator Fejér-Riesz Theorem*][DritschelRovnyak2010], §1
-/

public section

open AddCircle (haarAddCircle)
open Filter MeasureTheory Polynomial
open scoped ComplexConjugate InnerProductSpace Topology

namespace Cslib.LinearPrediction

variable {T : ℝ} [hT : Fact (0 < T)] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {x : ℤ → E} {r : ℤ → ℝ} {S : AddCircle T → ℝ} {c : ℝ} {A B : ℝ[X]}

/-- A filter with constant coefficient one has no zeros almost everywhere on the circle. -/
private theorem ae_aeval_ne_zero {P : ℝ[X]} (h0 : P.coeff 0 = 1) :
    ∀ᵐ f : AddCircle T ∂haarAddCircle, aeval (f.toCircle : ℂ) P ≠ 0 := by
  have hP : P.map (algebraMap ℝ ℂ) ≠ 0 := fun h => by
    simpa [h0] using congrArg (fun R : ℂ[X] => R.coeff 0) h
  simpa only [eval_map_algebraMap] using ForMathlib.Szego.ae_eval_ne_zero (T := T) hP

/-- The constant factor of a rational density is positive, or it is zero and so is the sequence. -/
private theorem HasSpectralDensity.pos_or_eq_zero (hS : HasSpectralDensity r S)
    (h : HasAutocorrelation x r) (hA0 : A.coeff 0 = 1) (hB0 : B.coeff 0 = 1)
    (hSAB : ∀ᵐ f : AddCircle T ∂haarAddCircle,
      S f = c * (‖aeval (f.toCircle : ℂ) B‖ / ‖aeval (f.toCircle : ℂ) A‖) ^ 2) :
    0 < c ∨ c = 0 ∧ x = 0 := by
  obtain ⟨f, hf, h1, h2, h3⟩ := (hSAB.and (hS.nonneg.and
    ((ae_aeval_ne_zero hA0).and (ae_aeval_ne_zero hB0)))).exists
  rw [hf] at h1
  have hA := norm_pos_iff.2 h2
  have hB := norm_pos_iff.2 h3
  rcases (nonneg_of_mul_nonneg_left h1 (by positivity)).eq_or_lt with rfl | hc
  · refine Or.inr ⟨rfl, funext fun n => ?_⟩
    have h4 := hS.norm_sq_eq h n
    rw [integral_congr_ae (hSAB.mono fun f hf => hf.trans (zero_mul _)), integral_zero] at h4
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4)
  · exact Or.inl hc

/-- **The least error for a rational spectral density** `c * ‖B / A‖ ^ 2` is `c`. The filters may
have zeros on the unit circle. -/
theorem HasSpectralDensity.norm_innovation_sq_eq_of_rational (hS : HasSpectralDensity r S)
    (h : HasAutocorrelation x r) (hA0 : A.coeff 0 = 1) (hB0 : B.coeff 0 = 1)
    (hA : ∀ z : ℂ, ‖z‖ < 1 → aeval z A ≠ 0) (hB : ∀ z : ℂ, ‖z‖ < 1 → aeval z B ≠ 0)
    (hSAB : ∀ᵐ f : AddCircle T ∂haarAddCircle,
      S f = c * (‖aeval (f.toCircle : ℂ) B‖ / ‖aeval (f.toCircle : ℂ) A‖) ^ 2) (n : ℤ)
    [(past ℝ x n).HasOrthogonalProjection] :
    ‖innovation ℝ x n‖ ^ 2 = c := by
  rcases hS.pos_or_eq_zero h hA0 hB0 hSAB with hc | ⟨rfl, rfl⟩
  swap
  · have := norm_innovation_le (𝕜 := ℝ) (zero_mem (past ℝ (0 : ℤ → E) n))
    rw [Pi.zero_apply, sub_zero, norm_zero] at this
    rw [le_antisymm this (norm_nonneg _)]
    exact zero_pow two_ne_zero
  have hlog : (fun f => Real.log (S f)) =ᵐ[haarAddCircle] fun f => Real.log c +
      2 * (Real.log ‖aeval (f.toCircle : ℂ) B‖ - Real.log ‖aeval (f.toCircle : ℂ) A‖) := by
    filter_upwards [hSAB, ae_aeval_ne_zero hA0, ae_aeval_ne_zero hB0] with f hf hAf hBf
    have h1 := norm_ne_zero_iff.2 hAf
    have h2 := norm_ne_zero_iff.2 hBf
    rw [hf, Real.log_mul hc.ne' (pow_ne_zero 2 (div_ne_zero h2 h1)), Real.log_pow,
      Real.log_div h2 h1]
    norm_num
  have hi (P : ℝ[X]) : Integrable (fun f : AddCircle T =>
      Real.log ‖aeval (f.toCircle : ℂ) P‖) haarAddCircle := by
    simpa only [eval_map_algebraMap] using
      ForMathlib.Szego.integrable_log_norm_eval (T := T) (P.map (algebraMap ℝ ℂ))
  have hm (P : ℝ[X]) (h0 : P.coeff 0 = 1) (hP : ∀ z : ℂ, ‖z‖ < 1 → aeval z P ≠ 0) :
      ∫ f : AddCircle T, Real.log ‖aeval (f.toCircle : ℂ) P‖ ∂haarAddCircle = 0 := by
    have := ForMathlib.Szego.integral_log_norm_eval (T := T) (A := P.map (algebraMap ℝ ℂ))
      fun z hz => by simpa only [eval_map_algebraMap] using hP z hz
    simpa [eval_map_algebraMap, h0] using this
  have hBA : Integrable (fun f : AddCircle T => Real.log ‖aeval (f.toCircle : ℂ) B‖ -
      Real.log ‖aeval (f.toCircle : ℂ) A‖) haarAddCircle := (hi B).sub (hi A)
  have hI := (integrable_const (Real.log c)).add (hBA.const_mul 2)
  rw [hS.norm_innovation_sq_eq h ?_ (hI.congr hlog.symm), integral_congr_ae hlog]
  · have : ∫ f : AddCircle T, (Real.log c + 2 * (Real.log ‖aeval (f.toCircle : ℂ) B‖ -
        Real.log ‖aeval (f.toCircle : ℂ) A‖)) ∂haarAddCircle = Real.log c := by
      rw [integral_add (integrable_const _) (hBA.const_mul 2), integral_const_mul,
        integral_sub (hi B) (hi A), hm A hA0 hA, hm B hB0 hB]
      simp
    rw [this, Real.exp_log hc]
  · filter_upwards [hSAB, ae_aeval_ne_zero hA0, ae_aeval_ne_zero hB0] with f hf hAf hBf
    have h1 := norm_pos_iff.2 hAf
    have h2 := norm_pos_iff.2 hBf
    rw [hf]; positivity

/-- The distance from the output of a filter with constant coefficient one to the innovation. -/
private theorem norm_filter_sub_innovation_sq {P : ℝ[X]} (h0 : P.coeff 0 = 1) (n : ℤ)
    [(past ℝ x n).HasOrthogonalProjection] :
    ‖filter x n P - innovation ℝ x n‖ ^ 2 = ‖filter x n P‖ ^ 2 - ‖innovation ℝ x n‖ ^ 2 := by
  have h1 : filter x n P - innovation ℝ x n ∈ past ℝ x n := by
    have h2 : x n - filter x n P ∈ past ℝ x n := by
      rw [filter_eq_sum_range x n P.natDegree.lt_succ_self, Finset.sum_range_succ', h0, one_smul,
        Nat.cast_zero, sub_zero, sub_add_cancel_right]
      exact neg_mem (sum_mem fun k _ => Submodule.smul_mem _ _ (mem_past ℝ (by lia)))
    simpa using sub_mem (sub_innovation_mem_past ℝ x n) h2
  have h2 : ⟪filter x n P - innovation ℝ x n, innovation ℝ x n⟫_ℝ = 0 :=
    inner_innovation_right h1
  have h3 := norm_add_sq_real (filter x n P - innovation ℝ x n) (innovation ℝ x n)
  rw [sub_add_cancel, h2] at h3
  linarith

/-- After the filter `A`, the mean square of an output is a mean with a bounded weight. -/
private theorem HasSpectralDensity.norm_filter_mul_sq_le (hS : HasSpectralDensity r S)
    (h : HasAutocorrelation x r) (hc : 0 < c) (hA : ∀ z : ℂ, ‖z‖ ≤ 1 → aeval z A ≠ 0)
    (hSAB : ∀ᵐ f : AddCircle T ∂haarAddCircle,
      S f = c * (‖aeval (f.toCircle : ℂ) B‖ / ‖aeval (f.toCircle : ℂ) A‖) ^ 2) (n : ℤ)
    {P : ℝ[X]} {K : ℝ} (hK : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖aeval z P * aeval z B‖ ≤ K) :
    ‖filter x n (A * P)‖ ^ 2 ≤ c * K ^ 2 := by
  have hz (f : AddCircle T) : ‖(f.toCircle : ℂ)‖ ≤ 1 := (Circle.norm_coe _).le
  rw [hS.norm_filter_sq h]
  have : c * K ^ 2 = ∫ _ : AddCircle T, c * K ^ 2 ∂haarAddCircle := by simp
  rw [this]
  refine integral_mono_of_nonneg (hS.nonneg.mono fun f hf => mul_nonneg (sq_nonneg _) hf)
    (integrable_const _) (hSAB.mono fun f hf => ?_)
  have h1 := norm_ne_zero_iff.2 (hA _ (hz f))
  have h2 : ‖aeval (f.toCircle : ℂ) (A * P)‖ ^ 2 * S f =
      c * ‖aeval (f.toCircle : ℂ) P * aeval (f.toCircle : ℂ) B‖ ^ 2 := by
    rw [hf, map_mul, norm_mul, norm_mul]
    field_simp
  dsimp only
  rw [h2]
  gcongr
  exact hK _ (hz f)

/-- **The optimal filter for a rational spectral density** `c * ‖B / A‖ ^ 2`: the prediction errors
`e` satisfy the difference equation `B e = A x`. -/
theorem HasSpectralDensity.filter_innovation_eq (hS : HasSpectralDensity r S)
    (h : HasAutocorrelation x r) (hA0 : A.coeff 0 = 1) (hB0 : B.coeff 0 = 1)
    (hA : ∀ z : ℂ, ‖z‖ ≤ 1 → aeval z A ≠ 0) (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → aeval z B ≠ 0)
    (hSAB : ∀ᵐ f : AddCircle T ∂haarAddCircle,
      S f = c * (‖aeval (f.toCircle : ℂ) B‖ / ‖aeval (f.toCircle : ℂ) A‖) ^ 2)
    [∀ n, (past ℝ x n).HasOrthogonalProjection] (n : ℤ) :
    filter (fun m => innovation ℝ x m) n B = filter x n A := by
  rcases hS.pos_or_eq_zero h hA0 hB0 hSAB with hc | ⟨-, rfl⟩
  swap
  · have h0 (m : ℤ) : innovation ℝ (0 : ℤ → E) m = 0 :=
      (innovation_eq_zero_iff ℝ (0 : ℤ → E) m).2 (zero_mem _)
    simp only [h0, filter_eq_sum_range _ n (Nat.lt_succ_self _), Pi.zero_apply, smul_zero,
      Finset.sum_const_zero]
  have bound (P : ℝ[X]) (m : ℤ) {K : ℝ} := hS.norm_filter_mul_sq_le h hc hA hSAB m (P := P) (K := K)
  choose Q hQ0 hQ using fun N : ℕ =>
    ForMathlib.Polynomial.exists_sum_abs_mul_sub_one_lt hB (ε := ((N : ℝ) + 1)⁻¹) (by positivity)
  simp only [hB0, mul_one] at hQ0
  replace hQ (N : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
      ‖aeval z (Q N) * aeval z B - 1‖ < ((N : ℝ) + 1)⁻¹ := by
    simpa using (ForMathlib.Polynomial.norm_aeval_le_sum_abs (Q N * B - 1) hz).trans_lt (hQ N)
  have hε : Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h1 (m : ℤ) : Tendsto (fun N => filter x m (A * Q N)) atTop (𝓝 (innovation ℝ x m)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h2 : Tendsto (fun N : ℕ => c * (1 + ((N : ℝ) + 1)⁻¹) ^ 2 - c) atTop (𝓝 0) := by
      have := (((hε.const_add 1).pow 2).const_mul c).sub_const c
      simpa using this
    have h3 : Tendsto (fun N => ‖filter x m (A * Q N) - innovation ℝ x m‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => sq_nonneg _) (fun N => ?_) h2
      rw [norm_filter_sub_innovation_sq (by rw [mul_coeff_zero, hA0, hQ0, one_mul]),
        hS.norm_innovation_sq_eq_of_rational h hA0 hB0 (fun z hz => hA z hz.le)
          (fun z hz => hB z hz.le) hSAB]
      refine sub_le_sub_right (bound _ m fun z hz => ?_) _
      have := norm_add_le (aeval z (Q N) * aeval z B - 1) 1
      rw [sub_add_cancel, norm_one] at this
      linarith [hQ N z hz]
    simpa using h3.sqrt
  have h2 : Tendsto (fun N => filter (fun m => filter x m (A * Q N)) n B) atTop
      (𝓝 (filter (fun m => innovation ℝ x m) n B)) := by
    simp only [filter_eq_sum_range _ n B.natDegree.lt_succ_self]
    exact tendsto_finsetSum _ fun k _ => (h1 _).const_smul _
  have h3 : Tendsto (fun N => filter (fun m => filter x m (A * Q N)) n B) atTop
      (𝓝 (filter x n A)) := by
    obtain ⟨K, hK⟩ : ∃ K, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖aeval z B‖ ≤ K := by
      obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
        B.continuous_aeval.continuousOn
      exact ⟨K, fun z hz => hK z (by simpa using hz)⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h4 : Tendsto (fun N : ℕ => c * (((N : ℝ) + 1)⁻¹ * K) ^ 2) atTop (𝓝 0) := by
      have := ((hε.mul_const K).pow 2).const_mul c
      simpa using this
    have h5 : Tendsto (fun N => ‖filter (fun m => filter x m (A * Q N)) n B - filter x n A‖ ^ 2)
        atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => sq_nonneg _) (fun N => ?_) h4
      have : filter (fun m => filter x m (A * Q N)) n B - filter x n A =
          filter x n (A * (Q N * B - 1)) := by
        rw [filter_filter, ← map_sub]; congr 1; ring
      rw [this]
      refine bound _ n fun z hz => ?_
      rw [norm_mul, map_sub, map_mul, map_one]
      exact mul_le_mul (hQ N z hz).le (hK z hz) (norm_nonneg _) (by positivity)
    simpa using h5.sqrt
  exact tendsto_nhds_unique h2 h3

/-- **Spectral factorization of a rational density**: a quotient of two positive cosine polynomials,
the real parts of `P` and `Q` on the unit circle, is `c * ‖B / A‖ ^ 2` for two real polynomials with
constant coefficient one and no zeros in the closed unit disc. -/
theorem exists_spectral_factorization {P Q : ℝ[X]} (hP : ∀ z : ℂ, ‖z‖ = 1 → 0 < (aeval z P).re)
    (hQ : ∀ z : ℂ, ‖z‖ = 1 → 0 < (aeval z Q).re) :
    ∃ A B : ℝ[X], A.natDegree ≤ Q.natDegree ∧ B.natDegree ≤ P.natDegree ∧
      A.coeff 0 = 1 ∧ B.coeff 0 = 1 ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → aeval z A ≠ 0) ∧ (∀ z : ℂ, ‖z‖ ≤ 1 → aeval z B ≠ 0) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ z : ℂ, ‖z‖ = 1 →
        (aeval z P).re / (aeval z Q).re = c * (‖aeval z B‖ / ‖aeval z A‖) ^ 2 := by
  obtain ⟨B, hBn, hB0, hB, b, hb, hPB⟩ := ForMathlib.FejerRiesz.exists_re_aeval_eq hP
  obtain ⟨A, hAn, hA0, hA, a, ha, hQA⟩ := ForMathlib.FejerRiesz.exists_re_aeval_eq hQ
  refine ⟨A, B, hAn, hBn, hA0, hB0, hA, hB, b / a, by positivity, fun z hz => ?_⟩
  rw [hPB z hz, hQA z hz, div_pow, div_mul_div_comm]

/-- The example of Problems 4.9 and 4.15: for the density `17 - 15 cos 2ω` the least error is
`25 / 2`, and the prediction errors satisfy `e n - 3 / 5 * e (n - 2) = x n`. -/
theorem innovation_of_density_cos_two_mul (hS : HasSpectralDensity r fun f : AddCircle T =>
      17 - 15 * ((f.toCircle : ℂ) ^ 2).re) (h : HasAutocorrelation x r)
    [∀ n, (past ℝ x n).HasOrthogonalProjection] (n : ℤ) :
    ‖innovation ℝ x n‖ ^ 2 = 25 / 2 ∧
      innovation ℝ x n - (3 / 5 : ℝ) • innovation ℝ x (n - 2) = x n := by
  let B : ℝ[X] := 1 - monomial 2 (3 / 5)
  have hBz (z : ℂ) : aeval z B = 1 - 3 / 5 * z ^ 2 := by simp [B, aeval_monomial]
  have hB : ∀ z : ℂ, ‖z‖ ≤ 1 → aeval z B ≠ 0 := fun z hz h0 => by
    rw [hBz, sub_eq_zero] at h0
    have h1 := congrArg norm h0
    rw [norm_one, norm_mul, norm_pow] at h1
    have h2 : ‖(3 / 5 : ℂ)‖ = 3 / 5 := by norm_num
    rw [h2] at h1
    nlinarith [pow_le_one₀ (n := 2) (norm_nonneg z) hz]
  have hB0 : B.coeff 0 = 1 := by simp [B, coeff_monomial]
  have hSB (f : AddCircle T) : 17 - 15 * ((f.toCircle : ℂ) ^ 2).re = 25 / 2 *
      (‖aeval (f.toCircle : ℂ) B‖ / ‖aeval (f.toCircle : ℂ) (1 : ℝ[X])‖) ^ 2 := by
    have hz : Complex.normSq ((f.toCircle : ℂ) ^ 2) = 1 := by
      rw [Complex.normSq_eq_norm_sq, norm_pow, Circle.norm_coe]; norm_num
    rw [map_one, norm_one, div_one, hBz, ← Complex.normSq_eq_norm_sq]
    generalize (f.toCircle : ℂ) ^ 2 = w at hz ⊢
    rw [Complex.normSq_apply] at hz ⊢
    simp
    nlinarith
  refine ⟨hS.norm_innovation_sq_eq_of_rational h (by simp) hB0 (by simp)
    (fun z hz => hB z hz.le) (ae_of_all _ hSB) n, ?_⟩
  have h1 := hS.filter_innovation_eq h (by simp) hB0 (by simp) hB
    (ae_of_all _ hSB) n
  have h2 (y : ℤ → E) : filter y n (1 : ℝ[X]) = y n := by
    rw [← monomial_zero_one, filter_monomial]; simp
  rw [map_sub, h2, h2, filter_monomial] at h1
  exact_mod_cast h1

end Cslib.LinearPrediction
