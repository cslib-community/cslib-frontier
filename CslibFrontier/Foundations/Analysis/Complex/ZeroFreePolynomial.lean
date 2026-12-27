/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Analysis.Complex.Basic
import CslibFrontier.Foundations.Data.Polynomial.CoeffSumBounds
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Polynomials without zeros in the unit disc

The transfer functions of the filters with minimum delay are the polynomials in the unit delay
without zeros in the closed unit disc. Some results also hold with zeros on the unit circle.

## Main results

* `Cslib.ForMathlib.Polynomial.norm_eval_le_of_forall_norm_eq_one`: a bound on the unit circle by a
  polynomial without zeros in the open unit disc holds in the closed disc.
* `Cslib.ForMathlib.Polynomial.exists_norm_aeval_mul_sub_one_mul_le`: approximate inverses on the
  unit circle for a polynomial without zeros in the open unit disc.

It also has the values of the reversed polynomial
(`Cslib.ForMathlib.Polynomial.aeval_reflect_of_norm_eq_one`).

## Proof outline

The bound is the maximum principle for the quotient. A polynomial without zeros in the closed unit
disc has approximate inverses, by induction on the degree. A factor `X - a` with `1 < ‖a‖` has the
partial sums of the geometric series as approximate inverses. If `B` can have zeros on the circle,
then `B (r z)` with `r < 1` has none, and `r ^ n * ‖B z‖ ^ 2 ≤ ‖B (r z)‖ ^ 2` for the degree `n` of
`B`. The results follow in the limit `r → 1`.

## References

* [A. Gersho and R. M. Gray, *Vector Quantization and Signal Compression*][GershoGray1992], §4.7
-/

public section

open Filter Polynomial Set
open scoped ComplexConjugate Topology

namespace Cslib.ForMathlib.Polynomial

/-! ### The reversed polynomial -/

/-- The value of the conjugate reciprocal of a polynomial. -/
theorem eval_reflect_conj {P : ℂ[X]} {N : ℕ} (hP : P.natDegree ≤ N) {z : ℂ} (hz : z ≠ 0) :
    ((P.map (starRingEnd ℂ)).reflect N).eval z = z ^ N * conj (P.eval (conj z)⁻¹) := by
  let := invertibleOfNonzero (inv_ne_zero hz)
  have h := eval₂_reflect_mul_pow (RingHom.id ℂ) z⁻¹ N (P.map (starRingEnd ℂ))
    (natDegree_map_le.trans hP)
  rw [invOf_eq_inv, inv_inv, eval₂_id, eval₂_id, inv_pow] at h
  have hc : (P.map (starRingEnd ℂ)).eval z⁻¹ = conj (P.eval (conj z)⁻¹) := by
    conv_lhs => rw [← Complex.conj_conj z⁻¹, eval_map_apply]
    rw [map_inv₀]
  rw [← hc, ← h, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero N hz), mul_one]

/-- On the unit circle, the reversed polynomial has the conjugate values up to a power. -/
theorem aeval_reflect_of_norm_eq_one {P : ℝ[X]} {N : ℕ} (hP : P.natDegree ≤ N) {z : ℂ}
    (hz : ‖z‖ = 1) : aeval z (P.reflect N) = z ^ N * conj (aeval z P) := by
  have h := eval_reflect_conj (P := P.map (algebraMap ℝ ℂ)) (natDegree_map_le.trans hP)
    (norm_ne_zero_iff.1 (hz ▸ one_ne_zero))
  have hc : (P.map (algebraMap ℝ ℂ)).map (starRingEnd ℂ) = P.map (algebraMap ℝ ℂ) := by
    ext k
    simp
  rwa [hc, reflect_map, eval_map_algebraMap, eval_map_algebraMap, ← Complex.inv_eq_conj hz,
    inv_inv] at h

/-! ### Bounds in the unit disc -/

/-- In the unit disc, a polynomial is bounded by the sum of the absolute values of its
coefficients. -/
private theorem norm_aeval_le_sum_abs (P : ℝ[X]) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖aeval z P‖ ≤ P.sum fun _ a => |a| := by
  rw [aeval_def, eval₂_eq_sum, sum_def, sum_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, norm_pow, Complex.coe_algebraMap, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)

/-- If the zeros of `B` are outside of the open unit disc, then a move towards the center makes `B`
smaller by at most a power of the factor. -/
private theorem pow_mul_norm_eval_sq_le {B : ℂ[X]} (hB : ∀ z : ℂ, ‖z‖ < 1 → B.eval z ≠ 0) {r : ℝ}
    (h0 : 0 ≤ r) (h1 : r ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    r ^ B.natDegree * ‖B.eval z‖ ^ 2 ≤ ‖B.eval (r * z)‖ ^ 2 := by
  induction hn : B.natDegree generalizing B with
  | zero =>
    obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 hn
    simp
  | succ n ih =>
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root B fun h => by
      rw [natDegree_eq_zero_iff_degree_le_zero.2 h.le] at hn; omega
    obtain ⟨R, rfl⟩ := dvd_iff_isRoot.2 ha
    have hR : R ≠ 0 := by rintro rfl; simp at hn
    rw [natDegree_mul (X_sub_C_ne_zero a) hR, natDegree_X_sub_C, add_comm] at hn
    have ha1 : 1 ≤ ‖a‖ := not_lt.1 fun h => hB a h ha
    have hi := ih (fun w hw h => hB w hw (by rw [eval_mul, h, mul_zero])) (Nat.succ_injective hn)
    have hq : r * ‖z - a‖ ^ 2 ≤ ‖r * z - a‖ ^ 2 := by
      have h2 : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
      have h3 : 1 ≤ ‖a‖ ^ 2 := one_le_pow₀ ha1
      have h4 : r * ‖z‖ ^ 2 ≤ 1 := (mul_le_of_le_one_left (sq_nonneg _) h1).trans h2
      have h5 := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 (h4.trans h3))
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.normSq_apply] at h5 ⊢
      simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      linarith
    simp only [eval_mul, eval_sub, eval_X, eval_C, norm_mul, mul_pow]
    calc r ^ (n + 1) * (‖z - a‖ ^ 2 * ‖R.eval z‖ ^ 2)
        = r * ‖z - a‖ ^ 2 * (r ^ n * ‖R.eval z‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul hq hi (by positivity) (sq_nonneg _)

private theorem norm_eval_le_of_forall_norm_eq_one_aux {A B : ℂ[X]}
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → B.eval z ≠ 0)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖A.eval z‖ ≤ ‖B.eval z‖) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖A.eval z‖ ≤ ‖B.eval z‖ := by
  have hcl {w : ℂ} (hw : w ∈ closure (Metric.ball (0 : ℂ) 1)) : ‖w‖ ≤ 1 := by
    rwa [closure_ball _ one_ne_zero, mem_closedBall_zero_iff] at hw
  have hf : DiffContOnCl ℂ (fun w => A.eval w / B.eval w) (Metric.ball 0 1) :=
    DifferentiableOn.diffContOnCl fun w hw =>
      (A.differentiable.differentiableAt.div B.differentiable.differentiableAt
        (hB w (hcl hw))).differentiableWithinAt
  have := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hf (C := 1)
    (fun w hw => by
      rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hw
      rw [norm_div]
      exact div_le_one_of_le₀ (h w hw) (norm_nonneg _))
    (by rwa [closure_ball _ one_ne_zero, mem_closedBall_zero_iff] : z ∈ _)
  rwa [norm_div, div_le_one (norm_pos_iff.2 (hB z hz))] at this

/-- **Maximum principle for a quotient**: a bound on the unit circle by a polynomial without zeros
in the open unit disc holds in the closed disc. -/
theorem norm_eval_le_of_forall_norm_eq_one {A B : ℂ[X]} (hB : ∀ z : ℂ, ‖z‖ < 1 → B.eval z ≠ 0)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖A.eval z‖ ≤ ‖B.eval z‖) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖A.eval z‖ ≤ ‖B.eval z‖ := by
  -- shrink the argument of `B`, so that it has no zeros on the circle
  have key {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
      √(r ^ B.natDegree) * ‖A.eval z‖ ≤ ‖B.eval (r * z)‖ := by
    have := norm_eval_le_of_forall_norm_eq_one_aux
      (A := C (√(r ^ B.natDegree) : ℂ) * A) (B := B.comp (C (r : ℂ) * X)) (fun w hw => ?_)
      (fun w hw => ?_) hz
    · simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using this
    · rw [eval_comp]
      refine hB _ ?_
      simp only [eval_mul, eval_C, eval_X, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos h0]
      exact (mul_le_of_le_one_right h0.le hw).trans_lt h1
    · have h2 := Real.sqrt_le_sqrt (pow_mul_norm_eval_sq_le hB h0.le h1.le hw.le)
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _),
        Real.sqrt_sq (norm_nonneg _)] at h2
      have h3 := (mul_le_mul_of_nonneg_left (h w hw) (Real.sqrt_nonneg (r ^ B.natDegree))).trans h2
      simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using h3
  have hl : Tendsto (fun r : ℝ => √(r ^ B.natDegree) * ‖A.eval z‖) (𝓝[<] 1) (𝓝 ‖A.eval z‖) := by
    have : Continuous fun r : ℝ => √(r ^ B.natDegree) * ‖A.eval z‖ := by fun_prop
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  have hr : Tendsto (fun r : ℝ => ‖B.eval (r * z)‖) (𝓝[<] 1) (𝓝 ‖B.eval z‖) := by
    have : Continuous fun r : ℝ => ‖B.eval (r * z)‖ := by fun_prop
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto hl hr ?_
  filter_upwards [Ioo_mem_nhdsLT one_pos] with r hr using key hr.1 hr.2

/-! ### Approximate inverses -/

/-- The reciprocal of a polynomial without zeros in the closed unit disc is approximated by
polynomials in the sum of the absolute values of the coefficients. -/
private theorem exists_approx_inv (B : ℂ[X]) : (∀ z : ℂ, ‖z‖ ≤ 1 → B.eval z ≠ 0) → ∀ ε > 0,
    ∃ Q : ℂ[X], Q.coeff 0 * B.coeff 0 = 1 ∧ ((Q * B - 1).sum fun _ a => ‖a‖) < ε := by
  induction hn : B.natDegree generalizing B with
  | zero =>
    intro hB ε hε
    obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 hn
    have hc : c ≠ 0 := by simpa using hB 0 (by simp)
    refine ⟨C c⁻¹, by simp [hc], ?_⟩
    rw [← C_mul, inv_mul_cancel₀ hc, C_1, sub_self, sum_zero_index]
    exact hε
  | succ n ih =>
    intro hB ε hε
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root B fun h => by
      rw [natDegree_eq_zero_iff_degree_le_zero.2 h.le] at hn
      omega
    obtain ⟨R, rfl⟩ := dvd_iff_isRoot.2 ha
    have ha1 : 1 < ‖a‖ := not_le.1 fun h => hB a h ha
    have ha0 : a ≠ 0 := norm_pos_iff.1 (one_pos.trans ha1)
    have hR0 : R ≠ 0 := fun h => by simp [h] at hn
    have hRn : R.natDegree = n := by
      rw [natDegree_mul (X_sub_C_ne_zero a) hR0, natDegree_X_sub_C] at hn
      omega
    obtain ⟨δ, hδ, hδε⟩ : ∃ δ > 0, δ * δ + δ + δ < ε :=
      ⟨min 1 (ε / 4), by positivity, by
        have h1 := min_le_left 1 (ε / 4)
        have h2 := min_le_right 1 (ε / 4)
        have h3 : 0 < min 1 (ε / 4) := by positivity
        nlinarith⟩
    obtain ⟨Q, hQ0, hQ⟩ := ih R hRn (fun z hz h => hB z hz (by simp [h])) δ hδ
    have hinv : ‖a‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha1
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ hinv
    let G : ℂ[X] := C (-a⁻¹) * ∑ k ∈ Finset.range (N + 1), (C a⁻¹ * X) ^ k
    have hG : G * (X - C a) = 1 - C (a⁻¹ ^ (N + 1)) * X ^ (N + 1) := by
      have h := geom_sum_mul (C a⁻¹ * X) (N + 1)
      have hz : C (-a⁻¹) * (X - C a) = -(C a⁻¹ * X - 1) := by
        rw [mul_sub, ← C_mul, neg_mul, inv_mul_cancel₀ ha0, C_neg, C_neg, C_1]
        ring
      rw [mul_right_comm, hz, neg_mul, mul_comm, h, neg_sub, mul_pow, C_pow]
    let V : ℂ[X] := C (-a⁻¹ ^ (N + 1)) * X ^ (N + 1)
    have hV : (V.sum fun _ a => ‖a‖) < δ := by
      rw [show V = monomial (N + 1) (-a⁻¹ ^ (N + 1)) from C_mul_X_pow_eq_monomial,
        sum_monomial_index _ _ norm_zero, norm_neg, norm_pow, norm_inv]
      exact lt_of_le_of_lt (pow_le_pow_of_le_one (by positivity) hinv.le N.le_succ) hN
    have he : G * Q * ((X - C a) * R) - 1 = V * (Q * R - 1) + (Q * R - 1) + V := by
      have : G * Q * ((X - C a) * R) = G * (X - C a) * (Q * R) := by ring
      rw [this, hG]
      simp only [V, C_neg]
      ring
    refine ⟨G * Q, ?_, ?_⟩
    · have h0 : (G * Q * ((X - C a) * R) - 1).coeff 0 = 0 := by
        rw [he]
        simp only [V, coeff_add, coeff_sub, mul_coeff_zero, hQ0]
        simp
      rwa [coeff_sub, mul_coeff_zero (G * Q), coeff_one, ite_eq_left rfl, sub_eq_zero] at h0
    · rw [he]
      have hadd := sum_add_le_of_subadditive (R := ℂ) (ν := fun a => ‖a‖) norm_zero norm_add_le
      have hmul := sum_mul_le_of_submultiplicative (R := ℂ) (ν := fun a => ‖a‖) norm_zero
        norm_add_le norm_mul_le
      refine lt_of_le_of_lt ((hadd _ _).trans (add_le_add ((hadd _ _).trans
        (add_le_add (hmul _ _) le_rfl)) le_rfl)) (lt_of_le_of_lt ?_ hδε)
      have h0 (P : ℂ[X]) : 0 ≤ P.sum fun _ a => ‖a‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      gcongr
      exact h0 _

/-- **Approximate inverse filter.** A real polynomial without zeros in the closed unit disc has
polynomial approximate inverses, in the sum of the absolute values of the coefficients, with the
exact inverse of the constant coefficient. -/
private theorem exists_sum_abs_mul_sub_one_lt {A : ℝ[X]}
    (hA : ∀ z : ℂ, ‖z‖ ≤ 1 → aeval z A ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℝ[X], Q.coeff 0 * A.coeff 0 = 1 ∧ ((Q * A - 1).sum fun _ a => |a|) < ε := by
  obtain ⟨Q, hQ0, hQ⟩ := exists_approx_inv (A.map (algebraMap ℝ ℂ))
    (by simpa only [eval_map_algebraMap] using hA) ε hε
  let P : ℝ[X] := ∑ k ∈ Finset.range (Q.natDegree + 1), monomial k (Q.coeff k).re
  have hP (k : ℕ) : P.coeff k = (Q.coeff k).re := by
    simp only [P, finsetSum_coeff, coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · rw [Finset.mem_range, not_lt] at h
      rw [coeff_eq_zero_of_natDegree_lt h, Complex.zero_re]
  have hPA (k : ℕ) : (P * A - 1).coeff k = ((Q * A.map (algebraMap ℝ ℂ) - 1).coeff k).re := by
    rw [coeff_sub, coeff_sub, Complex.sub_re, coeff_mul, coeff_mul, Complex.re_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by simp [hP]
    · rw [coeff_one, coeff_one]; split_ifs <;> simp
  refine ⟨P, ?_, lt_of_le_of_lt ?_ hQ⟩
  · have := congrArg Complex.re hQ0
    rwa [coeff_map, Complex.coe_algebraMap, Complex.re_mul_ofReal, Complex.one_re, ← hP] at this
  · set R := Q * A.map (algebraMap ℝ ℂ) - 1
    have hs : (P * A - 1).support ⊆ R.support := fun k hk => by
      rw [mem_support_iff] at hk ⊢
      intro h; exact hk (by rw [hPA, h, Complex.zero_re])
    rw [sum_def, sum_def]
    refine (Finset.sum_le_sum fun k _ => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => norm_nonneg _)
    rw [hPA]; exact Complex.abs_re_le_norm _

/-- Approximate inverses on the unit circle of a polynomial that can have zeros there: the values of
`Q * B` are bounded by almost one, and `(Q * B - 1) * B` is small. -/
theorem exists_norm_aeval_mul_sub_one_mul_le {B : ℝ[X]} (hB : ∀ z : ℂ, ‖z‖ < 1 → aeval z B ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℝ[X], Q.coeff 0 * B.coeff 0 = 1 ∧ ∀ z : ℂ, ‖z‖ = 1 →
      ‖aeval z Q * aeval z B‖ ≤ 1 + ε ∧ ‖(aeval z Q * aeval z B - 1) * aeval z B‖ ≤ ε := by
  let K := B.sum fun _ b => |b|
  let η : ℝ → ℝ := fun r => (B - B.comp (C r * X)).sum fun _ b => |b|
  let g : ℝ → ℝ := fun r => (1 + (1 - r)) / √(r ^ B.natDegree)
  have hη : Tendsto η (𝓝 1) (𝓝 0) := by
    have h1 (r : ℝ) : η r = ∑ k ∈ Finset.range (B.natDegree + 1), |B.coeff k * (1 - r ^ k)| := by
      have hd : (B - B.comp (C r * X)).natDegree < B.natDegree + 1 := by
        refine Nat.lt_succ_of_le ((natDegree_sub_le _ _).trans (max_le le_rfl ?_))
        refine natDegree_comp_le.trans (mul_le_of_le_one_right (Nat.zero_le _) ?_)
        exact (natDegree_C_mul_le _ _).trans natDegree_X_le
      rw [show η r = _ from sum_over_range' _ (fun _ => abs_zero) _ hd]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [coeff_sub, comp_C_mul_X_coeff]; ring_nf
    have h2 : Continuous η := by rw [funext h1]; fun_prop
    simpa [h1] using h2.tendsto 1
  have hg : Tendsto g (𝓝 1) (𝓝 1) := by
    have : ContinuousAt g 1 := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
    simpa [g] using this.tendsto
  have hlim : Tendsto (fun r => g r * η r + (1 - r) * K) (𝓝 1) (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => (1 - r) * K) (𝓝 1) (𝓝 0) := by
      have : Continuous fun r : ℝ => (1 - r) * K := by fun_prop
      simpa using this.tendsto 1
    simpa using (hg.mul hη).add h1
  have hI : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Ioo 0 1 := Ioo_mem_nhdsLT one_pos
  obtain ⟨r, ⟨hr0, hr1⟩, hrg, hrl⟩ := (hI.and
    (((hg.eventually_lt_const (lt_add_of_pos_right 1 hε)).and
      (hlim.eventually_lt_const hε)).filter_mono nhdsWithin_le_nhds)).exists
  have hBr (z : ℂ) : aeval z (B.comp (C r * X)) = aeval (r * z) B := by
    simp [aeval_comp]
  obtain ⟨Q, hQ0, hQ⟩ := exists_sum_abs_mul_sub_one_lt (A := B.comp (C r * X)) (fun z hz => by
    rw [hBr]
    refine hB _ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    exact (mul_le_of_le_one_right hr0.le hz).trans_lt hr1) (sub_pos.2 hr1)
  refine ⟨Q, by simpa [comp_C_mul_X_coeff] using hQ0, fun z hz => ?_⟩
  have h1 : ‖aeval z Q * aeval (r * z) B - 1‖ ≤ 1 - r := by
    simpa [hBr] using (norm_aeval_le_sum_abs (Q * B.comp (C r * X) - 1) hz.le).trans hQ.le
  have h2 : ‖aeval z B - aeval (r * z) B‖ ≤ η r := by
    have := norm_aeval_le_sum_abs (B - B.comp (C r * X)) hz.le
    rwa [map_sub, hBr] at this
  have hs : 0 < √(r ^ B.natDegree) := Real.sqrt_pos.2 (pow_pos hr0 _)
  have h3 : √(r ^ B.natDegree) * ‖aeval z B‖ ≤ ‖aeval (r * z) B‖ := by
    have := Real.sqrt_le_sqrt (pow_mul_norm_eval_sq_le (B := B.map (algebraMap ℝ ℂ))
      (by simpa only [eval_map_algebraMap] using hB) hr0.le hr1.le hz.le)
    rwa [natDegree_map, eval_map_algebraMap, eval_map_algebraMap, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this
  have h4 : ‖aeval z Q * aeval z B‖ ≤ g r := by
    rcases eq_or_ne (aeval z B) 0 with h0 | h0
    · rw [h0, mul_zero, norm_zero]
      exact div_nonneg (by linarith) hs.le
    rw [le_div_iff₀ hs]
    refine le_of_mul_le_mul_right ?_ (norm_pos_iff.2 h0)
    have h5 := norm_add_le (aeval z Q * aeval (r * z) B - 1) 1
    rw [sub_add_cancel, norm_one] at h5
    calc ‖aeval z Q * aeval z B‖ * √(r ^ B.natDegree) * ‖aeval z B‖
        = ‖aeval z Q * aeval z B‖ * (√(r ^ B.natDegree) * ‖aeval z B‖) := by ring
      _ ≤ ‖aeval z Q * aeval z B‖ * ‖aeval (r * z) B‖ := by gcongr
      _ = ‖aeval z Q * aeval (r * z) B‖ * ‖aeval z B‖ := by simp only [norm_mul]; ring
      _ ≤ (1 + (1 - r)) * ‖aeval z B‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  refine ⟨h4.trans hrg.le, ?_⟩
  have h5 : (aeval z Q * aeval z B - 1) * aeval z B = aeval z Q * aeval z B *
      (aeval z B - aeval (r * z) B) + (aeval z Q * aeval (r * z) B - 1) * aeval z B := by ring
  rw [h5]
  refine (norm_add_le _ _).trans (le_trans ?_ hrl.le)
  rw [norm_mul _ (aeval z B - _), norm_mul (_ - 1)]
  have hg0 : 0 ≤ g r := div_nonneg (by linarith) hs.le
  exact add_le_add (mul_le_mul h4 h2 (norm_nonneg _) hg0)
    (mul_le_mul h1 (norm_aeval_le_sum_abs B hz.le) (norm_nonneg _) (sub_nonneg.2 hr1.le))

end Cslib.ForMathlib.Polynomial
