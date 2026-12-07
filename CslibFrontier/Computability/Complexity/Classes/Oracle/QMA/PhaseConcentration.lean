/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.Reflection
import CslibFrontier.Probability.SubGaussian
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Phase-State Sub-Gaussian Concentration and the Aaronson–Kuperberg Query–Witness Tradeoff

Rather than integrating against Haar measure over the complex unit sphere, this module averages
over the finite set of `2 ^ (2 ^ n)` uniform Boolean phase states
`|ψ_f⟩ = 2^{-n/2} ∑_x (-1)^{f(x)} |x⟩` (`f : (Fin n → Bool) → Bool`), proving the exponential
query–witness tradeoff of [Aaronson and Kuperberg][AaronsonKuperberg2007], Theorem 3.3, with
explicit constants.

1. **Rademacher sub-Gaussianity (`exp_moment_norm_inner_phaseState_le`):** For any fixed unit
   vector `u : Qubits n`, the real and imaginary parts of `⟨ψ_f, u⟩` are i.i.d. Rademacher linear
   forms with sub-Gaussian variance proxies summing to `2^{-n}` (via `Real.cosh_le_exp_half_sq`).
   Applying `ProbabilityTheory.HasSubgaussianMGF.lintegral_exp_mul_sq_le` and AM–GM gives
   `2^{-2^n} ∑_f exp ((2^n / 8) |⟨ψ_f, u⟩|²) ≤ √2`.
2. **Convexity over entangled workspace slices and query steps (`exp_moment_sum_queryWeight_le`):**
   Applying Jensen's inequality (`Real.convexOn_exp.map_sum_le`) first across orthogonal workspace
   slices `registerSlice A φ r` and then across the `T` query steps gives
   `2^{-2^n} ∑_f exp ((2^n / (8 T)) ∑_t queryWeight (A t) (phaseState f) (φ t)) ≤ √2`.
3. **Markov + union bound (`exists_phaseState_forall_witness_acceptProb_close`,
   `aaronson_kuperberg_query_witness_tradeoff`):** Combining with the unitary BBBV hybrid bound
   (`Cslib.Quantum.exists_querySteps_sq_acceptProb_plantReflection_sub_le`) and union-bounding over
   all `2 ^ m` classical witnesses `y : Fin m → Bool` shows that whenever
   `32 * T ^ 2 * (m + 1) < ε ^ 2 * 2 ^ n` (for `ε > 0`), some phase-state reflection oracle
   `plantReflection V n (phaseState f) _` is within `< ε` in acceptance probability of the base
   oracle `V` (`V n = 1`) on **every** classical witness `y`. Contrapositively, any `T`-query
   `m`-bit-witness `QCMA` verifier distinguishing all phase-state reflections from `I` by margin
   `ε > 0` requires `ε ^ 2 * 2 ^ n ≤ 32 * T ^ 2 * (m + 1)` (`T = Ω(ε √(2^n / (m + 1)))`).

## Main results

* `Cslib.Quantum.exists_phaseState_forall_witness_acceptProb_close`: existence of an
  indistinguishable phase-state reflection oracle whenever `32 T² (m + 1) < ε² 2^n`.
* `Cslib.Quantum.aaronson_kuperberg_query_witness_tradeoff`: unconditional exponential
  query-×-witness lower bound `ε² 2^n ≤ 32 T² (m + 1)` [Aaronson and
  Kuperberg][AaronsonKuperberg2007], Theorem 3.3.

## References

* [S. Aaronson, G. Kuperberg, *Quantum Versus Classical Proofs and Advice*][AaronsonKuperberg2007],
  Theorem 3.3
* [C. H. Bennett, E. Bernstein, G. Brassard, U. Vazirani, *Strengths and Weaknesses of Quantum
  Computing*][BBBV1997], Theorem 3.3
-/

public section

namespace Cslib.Quantum

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

/-! ### Rademacher sub-Gaussian MGF over Boolean phase states -/

/-- Normalized Rademacher linear form `2^{-n/2} ∑_x (-1)^{f(x)} a(x)`. -/
private noncomputable def rademacherSum {n : ℕ} (a : (Fin n → Bool) → ℝ)
    (f : (Fin n → Bool) → Bool) : ℝ :=
  (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * ∑ x : Fin n → Bool, (if f x then (-1 : ℝ) else 1) * a x

/-- Uniform probability measure on all `2 ^ (2 ^ n)` Boolean functions `(Fin n → Bool) → Bool`. -/
private noncomputable def uniformPhaseMeasure (n : ℕ) : Measure ((Fin n → Bool) → Bool) :=
  (Fintype.card ((Fin n → Bool) → Bool) : ENNReal)⁻¹ • Measure.count

private instance (n : ℕ) : IsProbabilityMeasure (uniformPhaseMeasure n) := by
  constructor
  rw [uniformPhaseMeasure, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]

private theorem integral_uniform_phase {n : ℕ} (g : ((Fin n → Bool) → Bool) → ℝ) :
    ∫ f, g f ∂(uniformPhaseMeasure n) =
      ((2 : ℝ) ^ (2 ^ n))⁻¹ * ∑ f : (Fin n → Bool) → Bool, g f := by
  have hcard : (Fintype.card ((Fin n → Bool) → Bool) : ℝ) = (2 : ℝ) ^ (2 ^ n) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    rfl
  rw [MeasureTheory.integral_fintype Integrable.of_finite]
  simp only [uniformPhaseMeasure, Measure.real, smul_apply, smul_eq_mul,
    Measure.count_singleton, mul_one, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard]
  rw [← Finset.mul_sum]

private theorem lintegral_ofReal_uniform_phase {n : ℕ} {g : ((Fin n → Bool) → Bool) → ℝ}
    (hg : ∀ f, 0 ≤ g f) :
    ∫⁻ f, ENNReal.ofReal (g f) ∂(uniformPhaseMeasure n) =
      ENNReal.ofReal (((2 : ℝ) ^ (2 ^ n))⁻¹ * ∑ f : (Fin n → Bool) → Bool, g f) := by
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
      (ae_of_all _ hg), integral_uniform_phase]

private theorem sum_exp_rademacherSum {n : ℕ} (a : (Fin n → Bool) → ℝ) (t : ℝ) :
    ∑ f : (Fin n → Bool) → Bool, Real.exp (t * rademacherSum a f) =
      (2 : ℝ) ^ (2 ^ n) *
        ∏ x : Fin n → Bool, Real.cosh (t * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * a x) := by
  have hrew (f : (Fin n → Bool) → Bool) :
      Real.exp (t * rademacherSum a f) =
        ∏ x : Fin n → Bool,
          Real.exp ((t * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * a x) * (if f x then (-1 : ℝ) else 1)) := by
    rw [← Real.exp_sum, rademacherSum, ← mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  simp_rw [hrew]
  have hps := (Fintype.prod_sum (fun (x : Fin n → Bool) (b : Bool) =>
    Real.exp ((t * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * a x) * (if b then (-1 : ℝ) else 1)))).symm
  rw [hps]
  have hfactor (x : Fin n → Bool) :
      ∑ b : Bool,
          Real.exp ((t * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * a x) * (if b then (-1 : ℝ) else 1)) =
        2 * Real.cosh (t * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * a x) := by
    rw [Fintype.sum_bool, Real.cosh_eq]
    simp only [↓reduceIte, Bool.false_eq_true, mul_neg_one, mul_one]
    ring
  simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

private theorem hasSubgaussianMGF_rademacherSum {n : ℕ} (a : (Fin n → Bool) → ℝ) :
    HasSubgaussianMGF (rademacherSum a)
      (⟨((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, a x ^ 2, by positivity⟩ : ℝ≥0)
      (uniformPhaseMeasure n) := by
  refine ⟨fun _ => Integrable.of_finite, fun t => ?_⟩
  rw [mgf, integral_uniform_phase, sum_exp_rademacherSum, ← mul_assoc,
    inv_mul_cancel₀ (by positivity), one_mul]
  have hprod :
      ∏ x : Fin n → Bool, Real.cosh (t * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * a x) ≤
        ∏ x : Fin n → Bool, Real.exp ((t * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * a x) ^ 2 / 2) := by
    gcongr
    exact Real.cosh_le_exp_half_sq _
  refine hprod.trans_eq ?_
  rw [← Real.exp_sum]
  congr 1
  have hsq (x : Fin n → Bool) :
      (t * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * a x) ^ 2 / 2 =
        (((2 : ℝ) ^ n)⁻¹ * t ^ 2 / 2) * a x ^ 2 := by
    rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
    ring
  simp_rw [hsq, ← Finset.mul_sum]
  change ((2 : ℝ) ^ n)⁻¹ * t ^ 2 / 2 * ∑ x : Fin n → Bool, a x ^ 2 =
    (((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, a x ^ 2) * t ^ 2 / 2
  ring

private theorem exp_moment_rademacherSum_sq_le {n : ℕ} {a : (Fin n → Bool) → ℝ}
    (ha : ∑ x : Fin n → Bool, a x ^ 2 ≤ 1) :
    ((2 : ℝ) ^ (2 ^ n))⁻¹ *
        ∑ f : (Fin n → Bool) → Bool, Real.exp (((2 : ℝ) ^ n / 4) * rademacherSum a f ^ 2) ≤
      Real.sqrt 2 := by
  set c : ℝ≥0 := ⟨((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, a x ^ 2, by positivity⟩
  set s : ℝ := (2 : ℝ) ^ n / 4
  have hsc_le : 2 * s * (c : ℝ) ≤ 1 / 2 := by
    have hcalc : 2 * s * (c : ℝ) = (1 / 2) * ∑ x : Fin n → Bool, a x ^ 2 := by
      have hpos : ((2 : ℝ) ^ n) ≠ 0 := by positivity
      change 2 * ((2 : ℝ) ^ n / 4) * (((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, a x ^ 2) = _
      field_simp
      ring
    rw [hcalc]
    linarith
  have hbound := (hasSubgaussianMGF_rademacherSum a).lintegral_exp_mul_sq_le
    (s := s) (by positivity) (by linarith)
  rw [lintegral_ofReal_uniform_phase (fun _ => (Real.exp_pos _).le)] at hbound
  have hr : ((2 : ℝ) ^ (2 ^ n))⁻¹ *
      ∑ f : (Fin n → Bool) → Bool, Real.exp (s * rademacherSum a f ^ 2) ≤
      (Real.sqrt (1 - 2 * s * c))⁻¹ :=
    (ENNReal.ofReal_le_ofReal_iff (inv_nonneg.mpr (Real.sqrt_nonneg _))).mp hbound
  refine hr.trans ?_
  have hhalf : (1 / 2 : ℝ) ≤ 1 - 2 * s * c := by linarith
  have hsqrt : Real.sqrt (1 / 2 : ℝ) ≤ Real.sqrt (1 - 2 * s * c) := Real.sqrt_le_sqrt hhalf
  have hsqrt_pos : 0 < Real.sqrt (1 / 2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hinv : (Real.sqrt (1 - 2 * s * c))⁻¹ ≤ (Real.sqrt (1 / 2 : ℝ))⁻¹ :=
    inv_anti₀ hsqrt_pos hsqrt
  refine hinv.trans_eq ?_
  rw [one_div, Real.sqrt_inv, inv_inv]

/-- **Exponential moment bound for a single unit vector**: for any unit `u : Qubits n`,
`2^{-2^n} ∑_f exp ((2^n / 8) |⟨ψ_f, u⟩|²) ≤ √2`. -/
private theorem exp_moment_norm_inner_phaseState_le {n : ℕ} {u : Qubits n} (hu : ‖u‖ = 1) :
    ((2 : ℝ) ^ (2 ^ n))⁻¹ *
        ∑ f : (Fin n → Bool) → Bool,
          Real.exp (((2 : ℝ) ^ n / 8) * ‖inner ℂ (phaseState f) u‖ ^ 2) ≤
      Real.sqrt 2 := by
  let a : (Fin n → Bool) → ℝ := fun x => (u.ofLp x).re
  let b : (Fin n → Bool) → ℝ := fun x => (u.ofLp x).im
  have ha_sum : ∑ x : Fin n → Bool, a x ^ 2 ≤ 1 := by
    have hnorm : ∑ x : Fin n → Bool, ‖u.ofLp x‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hu, one_pow]
    refine (Finset.sum_le_sum fun x _ => ?_).trans_eq hnorm
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg (u.ofLp x).im]
  have hb_sum : ∑ x : Fin n → Bool, b x ^ 2 ≤ 1 := by
    have hnorm : ∑ x : Fin n → Bool, ‖u.ofLp x‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hu, one_pow]
    refine (Finset.sum_le_sum fun x _ => ?_).trans_eq hnorm
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg (u.ofLp x).re]
  have hinner_sq (f : (Fin n → Bool) → Bool) :
      ‖inner ℂ (phaseState f) u‖ ^ 2 = rademacherSum a f ^ 2 + rademacherSum b f ^ 2 := by
    have hre : (inner ℂ (phaseState f) u).re = rademacherSum a f := by
      rw [PiLp.inner_apply, Complex.re_sum, rademacherSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [RCLike.inner_apply', phaseState_apply, map_mul, Complex.conj_ofReal, a]
      cases f x <;>
        simp only [↓reduceIte, Bool.false_eq_true, map_neg, map_one, mul_neg, mul_one, neg_mul,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.neg_re, one_mul]
    have him : (inner ℂ (phaseState f) u).im = rademacherSum b f := by
      rw [PiLp.inner_apply, Complex.im_sum, rademacherSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [RCLike.inner_apply', phaseState_apply, map_mul, Complex.conj_ofReal, b]
      cases f x <;>
        simp only [↓reduceIte, Bool.false_eq_true, map_neg, map_one, mul_neg, mul_one, neg_mul,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.neg_im, one_mul]
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, hre, him]
  have hamgm (f : (Fin n → Bool) → Bool) :
      Real.exp (((2 : ℝ) ^ n / 8) * ‖inner ℂ (phaseState f) u‖ ^ 2) ≤
        (Real.exp (((2 : ℝ) ^ n / 4) * rademacherSum a f ^ 2) +
          Real.exp (((2 : ℝ) ^ n / 4) * rademacherSum b f ^ 2)) / 2 := by
    rw [hinner_sq, mul_add, Real.exp_add]
    have hx : Real.exp (((2 : ℝ) ^ n / 4) * rademacherSum a f ^ 2) =
        Real.exp (((2 : ℝ) ^ n / 8) * rademacherSum a f ^ 2) ^ 2 := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have hy : Real.exp (((2 : ℝ) ^ n / 4) * rademacherSum b f ^ 2) =
        Real.exp (((2 : ℝ) ^ n / 8) * rademacherSum b f ^ 2) ^ 2 := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [hx, hy]
    nlinarith [sq_nonneg (Real.exp (((2 : ℝ) ^ n / 8) * rademacherSum a f ^ 2) -
      Real.exp (((2 : ℝ) ^ n / 8) * rademacherSum b f ^ 2))]
  have h1 := exp_moment_rademacherSum_sq_le ha_sum
  have h2 := exp_moment_rademacherSum_sq_le hb_sum
  calc
    ((2 : ℝ) ^ (2 ^ n))⁻¹ *
        ∑ f : (Fin n → Bool) → Bool,
          Real.exp (((2 : ℝ) ^ n / 8) * ‖inner ℂ (phaseState f) u‖ ^ 2)
      ≤ ((2 : ℝ) ^ (2 ^ n))⁻¹ *
          ∑ f : (Fin n → Bool) → Bool,
            ((Real.exp (((2 : ℝ) ^ n / 4) * rademacherSum a f ^ 2) +
              Real.exp (((2 : ℝ) ^ n / 4) * rademacherSum b f ^ 2)) / 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ => hamgm f) (by positivity)
    _ = (((2 : ℝ) ^ (2 ^ n))⁻¹ *
            ∑ f : (Fin n → Bool) → Bool,
              Real.exp (((2 : ℝ) ^ n / 4) * rademacherSum a f ^ 2) +
          ((2 : ℝ) ^ (2 ^ n))⁻¹ *
            ∑ f : (Fin n → Bool) → Bool,
              Real.exp (((2 : ℝ) ^ n / 4) * rademacherSum b f ^ 2)) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
        ring
    _ ≤ (Real.sqrt 2 + Real.sqrt 2) / 2 := by linarith
    _ = Real.sqrt 2 := by ring

/-! ### Jensen's inequality over workspace slices and query steps -/

private theorem exp_moment_queryWeight_le {n m : ℕ} (A : Fin n ↪ Fin m) {φ : Qubits m}
    (hφ : ‖φ‖ = 1) :
    ((2 : ℝ) ^ (2 ^ n))⁻¹ *
        ∑ f : (Fin n → Bool) → Bool,
          Real.exp (((2 : ℝ) ^ n / 8) * queryWeight A (phaseState f) φ) ≤
      Real.sqrt 2 := by
  classical
  let w : ({j // ¬∃ i, A i = j} → Bool) → ℝ := fun r => ‖registerSlice A φ r‖ ^ 2
  let u : ({j // ¬∃ i, A i = j} → Bool) → Qubits n := fun r =>
    if registerSlice A φ r = 0 then ket default
    else ((‖registerSlice A φ r‖⁻¹ : ℝ) : ℂ) • registerSlice A φ r
  have hw_nonneg : ∀ r ∈ (univ : Finset ({j // ¬∃ i, A i = j} → Bool)), 0 ≤ w r :=
    fun _ _ => sq_nonneg _
  have hw_sum : ∑ r ∈ (univ : Finset ({j // ¬∃ i, A i = j} → Bool)), w r = 1 := by
    simpa only [w, hφ, one_pow] using sum_norm_sq_registerSlice A φ
  have hu_norm (r : {j // ¬∃ i, A i = j} → Bool) : ‖u r‖ = 1 := by
    simp only [u]
    split_ifs with h0
    · exact norm_ket default
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
  have hqw (f : (Fin n → Bool) → Bool) :
      ((2 : ℝ) ^ n / 8) * queryWeight A (phaseState f) φ =
        ∑ r : {j // ¬∃ i, A i = j} → Bool,
          w r * (((2 : ℝ) ^ n / 8) * ‖inner ℂ (phaseState f) (u r)‖ ^ 2) := by
    rw [queryWeight, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [w, u]
    split_ifs with h0
    · simp only [h0, inner_zero_right, norm_zero, zero_pow two_ne_zero, mul_zero, zero_mul]
    · rw [inner_smul_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), mul_pow, inv_pow]
      have hne : ‖registerSlice A φ r‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr h0)
      field_simp
  have hjensen (f : (Fin n → Bool) → Bool) :
      Real.exp (((2 : ℝ) ^ n / 8) * queryWeight A (phaseState f) φ) ≤
        ∑ r : {j // ¬∃ i, A i = j} → Bool,
          w r * Real.exp (((2 : ℝ) ^ n / 8) * ‖inner ℂ (phaseState f) (u r)‖ ^ 2) := by
    rw [hqw f]
    simpa only [smul_eq_mul] using ConvexOn.map_sum_le convexOn_exp hw_nonneg hw_sum
      (fun r _ => Set.mem_univ _)
  calc
    ((2 : ℝ) ^ (2 ^ n))⁻¹ *
        ∑ f : (Fin n → Bool) → Bool,
          Real.exp (((2 : ℝ) ^ n / 8) * queryWeight A (phaseState f) φ)
      ≤ ((2 : ℝ) ^ (2 ^ n))⁻¹ *
          ∑ f : (Fin n → Bool) → Bool,
            ∑ r : {j // ¬∃ i, A i = j} → Bool,
              w r * Real.exp (((2 : ℝ) ^ n / 8) * ‖inner ℂ (phaseState f) (u r)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ => hjensen f) (by positivity)
    _ = ∑ r : {j // ¬∃ i, A i = j} → Bool,
          w r * (((2 : ℝ) ^ (2 ^ n))⁻¹ *
            ∑ f : (Fin n → Bool) → Bool,
              Real.exp (((2 : ℝ) ^ n / 8) * ‖inner ℂ (phaseState f) (u r)‖ ^ 2)) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Finset.mul_sum]
        ring
    _ ≤ ∑ r : {j // ¬∃ i, A i = j} → Bool, w r * Real.sqrt 2 :=
        Finset.sum_le_sum fun r _ =>
          mul_le_mul_of_nonneg_left (exp_moment_norm_inner_phaseState_le (hu_norm r)) (sq_nonneg _)
    _ = Real.sqrt 2 := by
        rw [← Finset.sum_mul, hw_sum, one_mul]

/-- **Accumulated `T`-query exponential moment bound**: for any `T ≥ 1`, any `T` wire placements
`A`, and any `T` unit states `φ` (possibly arbitrarily entangled across query and workspace
registers), `2^{-2^n} ∑_f exp ((2^n / (8 T)) ∑_t queryWeight (A t) (phaseState f) (φ t)) ≤ √2`. -/
private theorem exp_moment_sum_queryWeight_le {n m T : ℕ} (hT : 0 < T)
    (A : Fin T → (Fin n ↪ Fin m)) (φ : Fin T → Qubits m) (hφ : ∀ t, ‖φ t‖ = 1) :
    ((2 : ℝ) ^ (2 ^ n))⁻¹ *
        ∑ f : (Fin n → Bool) → Bool,
          Real.exp (((2 : ℝ) ^ n / (8 * (T : ℝ))) *
            ∑ t : Fin T, queryWeight (A t) (phaseState f) (φ t)) ≤
      Real.sqrt 2 := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hw_nonneg : ∀ t ∈ (univ : Finset (Fin T)), (0 : ℝ) ≤ (T : ℝ)⁻¹ :=
    fun _ _ => inv_nonneg.mpr hTpos.le
  have hw_sum : ∑ _t ∈ (univ : Finset (Fin T)), ((T : ℝ)⁻¹) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hTpos.ne']
  have hjensen (f : (Fin n → Bool) → Bool) :
      Real.exp (((2 : ℝ) ^ n / (8 * (T : ℝ))) *
          ∑ t : Fin T, queryWeight (A t) (phaseState f) (φ t)) ≤
        ∑ t : Fin T,
          (T : ℝ)⁻¹ * Real.exp (((2 : ℝ) ^ n / 8) * queryWeight (A t) (phaseState f) (φ t)) := by
    have hrew : ((2 : ℝ) ^ n / (8 * (T : ℝ))) *
          ∑ t : Fin T, queryWeight (A t) (phaseState f) (φ t) =
        ∑ t : Fin T, (T : ℝ)⁻¹ * (((2 : ℝ) ^ n / 8) * queryWeight (A t) (phaseState f) (φ t)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
    rw [hrew]
    simpa only [smul_eq_mul] using ConvexOn.map_sum_le convexOn_exp hw_nonneg hw_sum
      (fun _ _ => Set.mem_univ _)
  calc
    ((2 : ℝ) ^ (2 ^ n))⁻¹ *
        ∑ f : (Fin n → Bool) → Bool,
          Real.exp (((2 : ℝ) ^ n / (8 * (T : ℝ))) *
            ∑ t : Fin T, queryWeight (A t) (phaseState f) (φ t))
      ≤ ((2 : ℝ) ^ (2 ^ n))⁻¹ *
          ∑ f : (Fin n → Bool) → Bool,
            ∑ t : Fin T,
              (T : ℝ)⁻¹ * Real.exp (((2 : ℝ) ^ n / 8) * queryWeight (A t) (phaseState f) (φ t)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ => hjensen f) (by positivity)
    _ = ∑ t : Fin T,
          (T : ℝ)⁻¹ * (((2 : ℝ) ^ (2 ^ n))⁻¹ *
            ∑ f : (Fin n → Bool) → Bool,
              Real.exp (((2 : ℝ) ^ n / 8) * queryWeight (A t) (phaseState f) (φ t))) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Finset.mul_sum]
        ring
    _ ≤ ∑ _t : Fin T, (T : ℝ)⁻¹ * Real.sqrt 2 :=
        Finset.sum_le_sum fun t _ =>
          mul_le_mul_of_nonneg_left (exp_moment_queryWeight_le (A t) (hφ t)) (by positivity)
    _ = Real.sqrt 2 := by
        rw [← Finset.sum_mul, hw_sum, one_mul]

/-! ### Aaronson–Kuperberg Markov + union bound over all `2^m` classical witnesses -/

/-- **Generic single-state bad-set bound**: given `T ≥ 1` wire placements `A` and unit states `φ`
such that `(diff f) ^ 2 ≤ 4 * T * ∑ t, queryWeight (A t) (phaseState f) (φ t)` for all Boolean
phase functions `f`, the number of `f` with `ε ≤ diff f` (`ε > 0`) is at most
`2 * 2^{2^n} * exp (-ε² 2^n / (32 T²))`. -/
private theorem card_badPhaseStates_mul_exp_le {W n T : ℕ} (hT : 0 < T)
    (A : Fin T → (Fin n ↪ Fin W)) (φ : Fin T → Qubits W) (hφ : ∀ t, ‖φ t‖ = 1)
    (diff : ((Fin n → Bool) → Bool) → ℝ)
    (hbound : ∀ f : (Fin n → Bool) → Bool,
      (diff f) ^ 2 ≤ 4 * (T : ℝ) * ∑ t : Fin T, queryWeight (A t) (phaseState f) (φ t))
    {ε : ℝ} (hε : 0 < ε) :
    let bad : Finset ((Fin n → Bool) → Bool) := univ.filter fun f => ε ≤ diff f
    (bad.card : ℝ) * Real.exp (ε ^ 2 * (2 : ℝ) ^ n / (32 * (T : ℝ) ^ 2)) ≤
      2 * (2 : ℝ) ^ (2 ^ n) := by
  intro bad
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hmarkov :
      (bad.card : ℝ) * Real.exp (ε ^ 2 * (2 : ℝ) ^ n / (32 * (T : ℝ) ^ 2)) ≤
        ∑ f : (Fin n → Bool) → Bool,
          Real.exp (((2 : ℝ) ^ n / (8 * (T : ℝ))) *
            ∑ t : Fin T, queryWeight (A t) (phaseState f) (φ t)) := by
    have hsum_bad :
        (bad.card : ℝ) * Real.exp (ε ^ 2 * (2 : ℝ) ^ n / (32 * (T : ℝ) ^ 2)) =
          ∑ _f ∈ bad, Real.exp (ε ^ 2 * (2 : ℝ) ^ n / (32 * (T : ℝ) ^ 2)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsum_bad]
    refine (Finset.sum_le_sum fun f hf => ?_).trans
      (Finset.sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le)
    simp only [bad, mem_filter, mem_univ, true_and] at hf
    have hsq : ε ^ 2 ≤ 4 * (T : ℝ) * ∑ t : Fin T, queryWeight (A t) (phaseState f) (φ t) :=
      (pow_le_pow_left₀ hε.le hf 2).trans (hbound f)
    refine Real.exp_le_exp.mpr ?_
    have hdiv : ε ^ 2 * (2 : ℝ) ^ n / (32 * (T : ℝ) ^ 2) =
        ((2 : ℝ) ^ n / (8 * (T : ℝ))) * (ε ^ 2 / (4 * (T : ℝ))) := by
      field_simp
      ring
    rw [hdiv]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hmom := exp_moment_sum_queryWeight_le hT A φ hφ
  have hmom' :
      ∑ f : (Fin n → Bool) → Bool,
        Real.exp (((2 : ℝ) ^ n / (8 * (T : ℝ))) *
          ∑ t : Fin T, queryWeight (A t) (phaseState f) (φ t)) ≤
        Real.sqrt 2 * (2 : ℝ) ^ (2 ^ n) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ n) := by positivity
    have := mul_le_mul_of_nonneg_right hmom hpos.le
    rwa [mul_comm (((2 : ℝ) ^ (2 ^ n))⁻¹), mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one] at this
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by
    have : (Real.sqrt 2) ^ 2 ≤ (2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  exact hmarkov.trans (hmom'.trans (mul_le_mul_of_nonneg_right hsqrt2 (by positivity)))

/-- **Generic Markov + union-bound phase concentration**: given a finite index set `ι` of
cardinality `≤ 2 ^ M`, `T ≥ 1`, `ε > 0` with `32 * T ^ 2 * (M + 1) < ε ^ 2 * 2 ^ n`, and a family
of deviations `diff : ι → ((Fin n → Bool) → Bool) → ℝ` each bounded in square by a `T`-step
query-weight sum, there exists `f : (Fin n → Bool) → Bool` with `diff i f < ε` for every `i : ι`. -/
theorem exists_phaseState_forall_lt_of_sq_le_queryWeight {W n M T : ℕ} {ι : Type*} [Fintype ι]
    (hT : 0 < T) (hcard : Fintype.card ι ≤ 2 ^ M)
    (diff : ι → ((Fin n → Bool) → Bool) → ℝ)
    (hdiff : ∀ i : ι, ∃ (A : Fin T → (Fin n ↪ Fin W)) (φ : Fin T → Qubits W),
      (∀ t, ‖φ t‖ = 1) ∧
      ∀ f : (Fin n → Bool) → Bool,
        (diff i f) ^ 2 ≤ 4 * (T : ℝ) * ∑ t : Fin T, queryWeight (A t) (phaseState f) (φ t))
    {ε : ℝ} (hε : 0 < ε)
    (hparam : 32 * (T : ℝ) ^ 2 * (M + 1 : ℝ) < ε ^ 2 * (2 : ℝ) ^ n) :
    ∃ f : (Fin n → Bool) → Bool, ∀ i : ι, diff i f < ε := by
  classical
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  let bad : ι → Finset ((Fin n → Bool) → Bool) := fun i => univ.filter fun f => ε ≤ diff i f
  set badUnion := (univ : Finset ι).biUnion bad
  set E : ℝ := Real.exp (ε ^ 2 * (2 : ℝ) ^ n / (32 * (T : ℝ) ^ 2))
  have hEpos : 0 < E := Real.exp_pos _
  have hcard_real : (Fintype.card ι : ℝ) ≤ (2 : ℝ) ^ M := by exact_mod_cast hcard
  have hcard_union : (badUnion.card : ℝ) * E ≤ (2 : ℝ) ^ (M + 1) * (2 : ℝ) ^ (2 ^ n) := by
    have h1 : (badUnion.card : ℝ) ≤ ∑ i : ι, ((bad i).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    calc
      (badUnion.card : ℝ) * E
        ≤ (∑ i : ι, ((bad i).card : ℝ)) * E := mul_le_mul_of_nonneg_right h1 hEpos.le
      _ = ∑ i : ι, ((bad i).card : ℝ) * E := Finset.sum_mul ..
      _ ≤ ∑ _i : ι, (2 * (2 : ℝ) ^ (2 ^ n)) :=
          Finset.sum_le_sum fun i _ => by
            obtain ⟨A, φ, hφ, hbound⟩ := hdiff i
            exact card_badPhaseStates_mul_exp_le hT A φ hφ (diff i) hbound hε
      _ = (Fintype.card ι : ℝ) * (2 * (2 : ℝ) ^ (2 ^ n)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ M * (2 * (2 : ℝ) ^ (2 ^ n)) :=
          mul_le_mul_of_nonneg_right hcard_real (by positivity)
      _ = (2 : ℝ) ^ (M + 1) * (2 : ℝ) ^ (2 ^ n) := by ring
  have h2exp : (2 : ℝ) ^ (M + 1) < E := by
    have h2le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow : (2 : ℝ) ^ (M + 1) ≤ Real.exp ((M + 1 : ℕ) : ℝ) := by
      have h1 : (Real.exp 1) ^ (M + 1) = Real.exp ((M + 1 : ℕ) : ℝ) := by
        rw [← Real.exp_natCast_mul, mul_one]
      rw [← h1]
      exact pow_le_pow_left₀ (by norm_num) h2le (M + 1)
    refine hpow.trans_lt (Real.exp_lt_exp.mpr ?_)
    push_cast
    exact (lt_div_iff₀ (by positivity)).mpr (by linarith)
  have hlt_real : (badUnion.card : ℝ) < (2 : ℝ) ^ (2 ^ n) := by
    have hlt_mul : (badUnion.card : ℝ) * E < (2 : ℝ) ^ (2 ^ n) * E :=
      hcard_union.trans_lt (by
        rw [mul_comm ((2 : ℝ) ^ (2 ^ n))]
        exact mul_lt_mul_of_pos_right h2exp (by positivity))
    exact lt_of_mul_lt_mul_right hlt_mul hEpos.le
  have hlt_card : badUnion.card < (univ : Finset ((Fin n → Bool) → Bool)).card := by
    have huniv : ((univ : Finset ((Fin n → Bool) → Bool)).card : ℝ) = (2 : ℝ) ^ (2 ^ n) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
      push_cast
      rfl
    exact_mod_cast (huniv ▸ hlt_real)
  obtain ⟨f, _, hf⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
  refine ⟨f, fun i => ?_⟩
  by_contra hge
  push Not at hge
  apply hf
  exact Finset.mem_biUnion.mpr ⟨i, mem_univ i, mem_filter.mpr ⟨mem_univ f, hge⟩⟩

/-- **Existence of an indistinguishable phase-state reflection oracle against every classical
witness**: given a base oracle `V` with `V n = 1`, a well-formed unitary-oracle circuit `codes`
on `W` qubits making `T = codes.queryCountAt n` queries at arity `n`, and an arbitrary family of
`2 ^ m` unit initial states `init : (Fin m → Bool) → Qubits W`, whenever `ε > 0` and
`32 * T ^ 2 * (m + 1) < ε ^ 2 * 2 ^ n`, there exists `f : (Fin n → Bool) → Bool` such that
planting `reflectGate (phaseState f)` shifts the acceptance probability by strictly less than `ε`
for **every** `y : Fin m → Bool`. -/
theorem exists_phaseState_forall_witness_acceptProb_close {W n m : ℕ} {V : UnitaryOracle}
    (hVn : V n = 1) (codes : UnitaryOracleCircuit) (hcodes : ∀ g ∈ codes, g.WellFormed W)
    (init : (Fin m → Bool) → Qubits W) (hinit : ∀ y, ‖init y‖ = 1)
    {ε : ℝ} (hε : 0 < ε)
    (hparam : 32 * (codes.queryCountAt n : ℝ) ^ 2 * (m + 1 : ℝ) < ε ^ 2 * (2 : ℝ) ^ n) :
    ∃ f : (Fin n → Bool) → Bool,
      ∀ y : Fin m → Bool,
        |measureProb ((UnitaryOracleCircuit.toCircuit W
              (plantReflection V n (phaseState f) (norm_phaseState f)) codes).eval (init y))
            (accepting W) -
          measureProb ((UnitaryOracleCircuit.toCircuit W V codes).eval (init y)) (accepting W)| <
          ε := by
  by_cases hT0 : codes.queryCountAt n = 0
  · refine ⟨fun _ => false, fun y => ?_⟩
    have hnoq : ∀ q, UnitaryOracleGateCode.query q ∈ codes → q.wires.length ≠ n := by
      intro q hq hlen
      have hpos : 0 < codes.queryCountAt n := by
        rw [UnitaryOracleCircuit.queryCountAt, List.countP_pos_iff]
        exact ⟨.query q, hq, by simp [UnitaryOracleGateCode.isQueryAt, hlen]⟩
      omega
    have hcirc :
        UnitaryOracleCircuit.toCircuit W
            (plantReflection V n (phaseState fun _ => false) (norm_phaseState _)) codes =
          UnitaryOracleCircuit.toCircuit W V codes :=
      UnitaryOracleCircuit.toCircuit_congr fun q hq =>
        plantReflection_ne V _ _ (hnoq q hq)
    rw [hcirc, sub_self, abs_zero]
    exact hε
  · refine exists_phaseState_forall_lt_of_sq_le_queryWeight (W := W) (Nat.pos_of_ne_zero hT0)
      (by simp) _ (fun y => ?_) hε hparam
    obtain ⟨A, φ, hnorm, hbound⟩ :=
      exists_querySteps_sq_acceptProb_plantReflection_sub_le hVn codes hcodes (init y) (hinit y)
    exact ⟨A, φ, hnorm, fun f => by rw [sq_abs]; exact hbound (phaseState f) (norm_phaseState f)⟩

/-- **Aaronson–Kuperberg Unconditional Query–Witness Lower Bound** [Aaronson and
Kuperberg][AaronsonKuperberg2007], Theorem 3.3: if a well-formed unitary-oracle circuit `codes`
making `T = codes.queryCountAt n` queries at arity `n` with an `m`-bit classical witness
distinguishes every `n`-qubit Boolean phase-state reflection `R_{ψ_f}` from `V` (`V n = 1`) by
margin at least `ε > 0`, then `ε ^ 2 * 2 ^ n ≤ 32 * T ^ 2 * (m + 1)`
(equivalently `T = Ω(ε √(2 ^ n / (m + 1)))`). -/
theorem aaronson_kuperberg_query_witness_tradeoff {W n m : ℕ} {V : UnitaryOracle}
    (hVn : V n = 1) (codes : UnitaryOracleCircuit) (hcodes : ∀ g ∈ codes, g.WellFormed W)
    (init : (Fin m → Bool) → Qubits W) (hinit : ∀ y, ‖init y‖ = 1)
    {ε : ℝ} (hε : 0 < ε)
    (hdist : ∀ f : (Fin n → Bool) → Bool, ∃ y : Fin m → Bool,
      ε ≤ |measureProb ((UnitaryOracleCircuit.toCircuit W
              (plantReflection V n (phaseState f) (norm_phaseState f)) codes).eval (init y))
            (accepting W) -
          measureProb ((UnitaryOracleCircuit.toCircuit W V codes).eval (init y)) (accepting W)|) :
    ε ^ 2 * (2 : ℝ) ^ n ≤ 32 * (codes.queryCountAt n : ℝ) ^ 2 * (m + 1 : ℝ) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨f, hf⟩ :=
    exists_phaseState_forall_witness_acceptProb_close hVn codes hcodes init hinit hε hlt
  obtain ⟨y, hy⟩ := hdist f
  exact (not_le_of_gt (hf y)) hy

end Cslib.Quantum
