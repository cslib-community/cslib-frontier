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
# Polynomials without zeros in the closed unit disc

These polynomials are the transfer functions of the filters with minimum delay, as polynomials in
the unit delay.

## Main results

* `Cslib.ForMathlib.Polynomial.norm_eval_le_of_forall_norm_eq_one`: a bound by such a polynomial on
  the unit circle holds in the unit disc.
* `Cslib.ForMathlib.Polynomial.exists_sum_abs_mul_sub_one_lt`: such a polynomial has polynomial
  approximate inverses `Q`: the coefficients of `Q * A - 1` have an arbitrarily small sum of
  absolute values.

It also has the values of the reversed polynomial
(`Cslib.ForMathlib.Polynomial.aeval_reflect_of_norm_eq_one`) and the bound of a polynomial on the
unit disc by the sum of the absolute values of its coefficients
(`Cslib.ForMathlib.Polynomial.norm_aeval_le_sum_abs`).

## Proof outline

The bound is the maximum principle for the quotient. The approximate inverses are found by
induction on the degree. A factor `X - a` with `1 < ‖a‖` has the partial sums of the geometric
series as approximate inverses.

## References

* [A. Gersho and R. M. Gray, *Vector Quantization and Signal Compression*][GershoGray1992], §4.7
-/

public section

open Polynomial
open scoped ComplexConjugate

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
theorem norm_aeval_le_sum_abs (P : ℝ[X]) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖aeval z P‖ ≤ P.sum fun _ a => |a| := by
  rw [aeval_def, eval₂_eq_sum, sum_def, sum_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, norm_pow, Complex.coe_algebraMap, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)

/-- **Maximum principle for a quotient**: a bound on the unit circle by a polynomial without zeros
in the closed unit disc holds in this disc. -/
theorem norm_eval_le_of_forall_norm_eq_one {A B : ℂ[X]} (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → B.eval z ≠ 0)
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
theorem exists_sum_abs_mul_sub_one_lt {A : ℝ[X]} (hA : ∀ z : ℂ, ‖z‖ ≤ 1 → aeval z A ≠ 0) {ε : ℝ}
    (hε : 0 < ε) :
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

end Cslib.ForMathlib.Polynomial
