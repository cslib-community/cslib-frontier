/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.MeasureTheory.Function.L2Space
import CslibFrontier.Foundations.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp

/-!
# Linear prediction and the Levinson-Durbin recursion

A sample of a stationary process is predicted by a linear combination of the `m` samples before it.
The prediction error is the output of a filter, here a polynomial `A` in the unit delay with
`A.coeff 0 = 1`. The recursion finds the best filter for `m + 1` from the best one for `m` and its
reversal, which is the filter of the backward prediction.

Processes are sequences in a real inner product space, such as random variables with the inner
product `E[X Y]`, or the shifts of a signal.

## Main definitions

* `Cslib.LinearPrediction.levinson`: the recursion, which gives the filter and its squared error.
* `Cslib.LinearPrediction.reflection`: the reflection coefficients.
* `Cslib.LinearPrediction.stepUp`, `Cslib.LinearPrediction.stepDown`: from reflection coefficients
  to the filter, and one step back.
* `Cslib.LinearPrediction.HasAutocorrelation`: stationary sequences.

## Main results

* `Cslib.LinearPrediction.HasAutocorrelation.levinson_spec`: the filter solves the normal equations
  and has the given squared error, also if a prediction is perfect.
* `Cslib.LinearPrediction.HasAutocorrelation.norm_filter_levinson_le`: it is the best predictor.
* `Cslib.LinearPrediction.HasAutocorrelation.levinson_reflect_spec`: the reversed filter is the one
  of the backward prediction.
* `Cslib.LinearPrediction.HasAutocorrelation.abs_reflection_le_one`: the bound on the reflection
  coefficients.
* `Cslib.LinearPrediction.hasAutocorrelation_toLp`: random variables with finite second moments.
* `Cslib.LinearPrediction.stepDown_stepUp`: the step-down procedure inverts the step-up procedure.

## References

* [A. Gersho and R. M. Gray, *Vector Quantization and Signal Compression*][GershoGray1992], §§4.3
  to 4.5
-/

public section

open MeasureTheory Polynomial
open scoped InnerProductSpace

namespace Cslib.LinearPrediction

section Field
variable {K : Type*} [Field K]

/-! ### Predictor coefficients and reflection coefficients -/

/-- The step-up procedure: the filter with the given reflection coefficients. -/
@[expose] noncomputable def stepUp (κ : ℕ → K) : ℕ → K[X]
  | 0 => 1
  | m + 1 => stepUp κ m + C (κ m) * (stepUp κ m).reflect (m + 1)

/-- One step of the step-down procedure, from memory `m + 1` to `m`. -/
@[expose] noncomputable def stepDown (m : ℕ) (A : K[X]) : K[X] :=
  C (1 - A.coeff (m + 1) ^ 2)⁻¹ * (A - C (A.coeff (m + 1)) * A.reflect (m + 1))

theorem natDegree_stepUp_le (κ : ℕ → K) (m : ℕ) : (stepUp κ m).natDegree ≤ m := by
  induction m with
  | zero => simp [stepUp]
  | succ m ih =>
    refine natDegree_add_le_of_degree_le (ih.trans m.le_succ) ((natDegree_C_mul_le _ _).trans ?_)
    exact natDegree_reflect_le.trans (max_le le_rfl (ih.trans m.le_succ))

theorem coeff_zero_stepUp (κ : ℕ → K) (m : ℕ) : (stepUp κ m).coeff 0 = 1 := by
  induction m with
  | zero => simp [stepUp]
  | succ m ih =>
    rw [stepUp, coeff_add, ih, coeff_C_mul, coeff_reflect, revAt_le (Nat.zero_le _),
      Nat.sub_zero, coeff_eq_zero_of_natDegree_lt
        (Nat.lt_succ_of_le (natDegree_stepUp_le κ m)), mul_zero, add_zero]

theorem coeff_stepUp_succ (κ : ℕ → K) (m : ℕ) : (stepUp κ (m + 1)).coeff (m + 1) = κ m := by
  rw [stepUp, coeff_add, coeff_eq_zero_of_natDegree_lt
    (Nat.lt_succ_of_le (natDegree_stepUp_le κ m)), coeff_C_mul, coeff_reflect, revAt_le le_rfl,
    Nat.sub_self, coeff_zero_stepUp, mul_one, zero_add]

theorem reflect_stepUp_succ (κ : ℕ → K) (m : ℕ) : (stepUp κ (m + 1)).reflect (m + 1) =
    (stepUp κ m).reflect (m + 1) + C (κ m) * stepUp κ m := by
  rw [stepUp, reflect_add, reflect_C_mul, reflect_reflect]

/-- **The step-down procedure inverts the step-up procedure.** -/
theorem stepDown_stepUp {κ : ℕ → K} {m : ℕ} (h : κ m ^ 2 ≠ 1) :
    stepDown m (stepUp κ (m + 1)) = stepUp κ m := by
  rw [stepDown, coeff_stepUp_succ, reflect_stepUp_succ, stepUp]
  have h' : (1 - κ m ^ 2)⁻¹ * (1 - κ m ^ 2) = 1 :=
    inv_mul_cancel₀ (sub_ne_zero.2 (Ne.symm h))
  calc _ = C ((1 - κ m ^ 2)⁻¹ * (1 - κ m ^ 2)) * stepUp κ m := by
        simp only [map_mul, map_sub, map_one, map_pow]; ring
    _ = _ := by rw [h', map_one, one_mul]

/-! ### The Levinson-Durbin recursion -/

/-- The correlation of the filter `A` with the autocorrelation `r` at lag `j`. -/
@[expose] def corr (r : ℤ → K) (j : ℤ) : K[X] →ₗ[K] K :=
  Polynomial.lsum fun k => LinearMap.mulRight K (r (j - k))

theorem corr_apply (r : ℤ → K) (j : ℤ) (A : K[X]) :
    corr r j A = A.sum fun k a => a * r (j - k) := rfl

theorem corr_eq_sum_range (r : ℤ → K) (j : ℤ) {A : K[X]} {n : ℕ} (hA : A.natDegree < n) :
    corr r j A = ∑ k ∈ Finset.range n, A.coeff k * r (j - k) :=
  A.sum_over_range' (f := fun k a => a * r (j - k)) (fun _ => zero_mul _) n hA

theorem corr_reflect {r : ℤ → K} (hr : r.Even) (j : ℤ) {A : K[X]} {N : ℕ}
    (hA : A.natDegree ≤ N) : corr r j (A.reflect N) = corr r (N - j) A := by
  have h : (A.reflect N).natDegree < N + 1 :=
    Nat.lt_succ_of_le ((natDegree_reflect_le).trans (max_le le_rfl hA))
  rw [corr_eq_sum_range r j h, corr_eq_sum_range r _ (Nat.lt_succ_of_le hA),
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [coeff_reflect, Nat.add_sub_cancel, revAt_le (Nat.sub_le N k), Nat.sub_sub_self hk', ← hr]
  congr 2
  push_cast [hk']
  ring

/-- The prediction error filter and the mean squared error after `m` steps. -/
@[expose] noncomputable def levinson (r : ℤ → K) : ℕ → K[X] × K
  | 0 => (1, r 0)
  | m + 1 =>
    let (A, D) := levinson r m
    let κ := -corr r (m + 1) A / D
    (A + C κ * A.reflect (m + 1), D * (1 - κ ^ 2))

/-- The reflection coefficient of the step from memory `m` to `m + 1`. -/
@[expose] noncomputable def reflection (r : ℤ → K) (m : ℕ) : K :=
  -corr r (m + 1) (levinson r m).1 / (levinson r m).2

theorem levinson_succ_fst (r : ℤ → K) (m : ℕ) : (levinson r (m + 1)).1 =
    (levinson r m).1 + C (reflection r m) * (levinson r m).1.reflect (m + 1) := rfl

theorem levinson_succ_snd (r : ℤ → K) (m : ℕ) : (levinson r (m + 1)).2 =
    (levinson r m).2 * (1 - reflection r m ^ 2) := rfl

theorem levinson_fst_eq_stepUp (r : ℤ → K) (m : ℕ) :
    (levinson r m).1 = stepUp (reflection r) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [levinson_succ_fst, ih, stepUp]

theorem natDegree_levinson_le (r : ℤ → K) (m : ℕ) : (levinson r m).1.natDegree ≤ m := by
  rw [levinson_fst_eq_stepUp]; exact natDegree_stepUp_le _ m

theorem coeff_zero_levinson (r : ℤ → K) (m : ℕ) : (levinson r m).1.coeff 0 = 1 := by
  rw [levinson_fst_eq_stepUp, coeff_zero_stepUp]

/-- The top coefficient is the reflection coefficient. -/
theorem coeff_levinson_succ (r : ℤ → K) (m : ℕ) :
    (levinson r (m + 1)).1.coeff (m + 1) = reflection r m := by
  rw [levinson_fst_eq_stepUp, coeff_stepUp_succ]

/-- One step of the recursion keeps the normal equations, if the error is zero only together with
the next correlation. -/
theorem corr_levinson {r : ℤ → K} (hr : r.Even) {m : ℕ}
    (hD : ∀ i < m, (levinson r i).2 = 0 → corr r (i + 1) (levinson r i).1 = 0) :
    corr r 0 (levinson r m).1 = (levinson r m).2 ∧
      ∀ j ∈ Finset.Icc 1 m, corr r j (levinson r m).1 = 0 := by
  induction m with
  | zero => simp [levinson, corr_eq_sum_range r 0 (A := 1) (n := 1) (by simp)]
  | succ m ih =>
    obtain ⟨h0, hj⟩ := ih fun i hi => hD i (hi.trans m.lt_succ_self)
    have hstep (j : ℤ) : corr r j (levinson r (m + 1)).1 = corr r j (levinson r m).1 +
        reflection r m * corr r (m + 1 - j) (levinson r m).1 := by
      rw [levinson_succ_fst, map_add, ← smul_eq_C_mul, map_smul, smul_eq_mul,
        corr_reflect hr j ((natDegree_levinson_le r m).trans m.le_succ)]
      push_cast; rfl
    have hκ : corr r (m + 1) (levinson r m).1 = -(reflection r m * (levinson r m).2) := by
      by_cases h : (levinson r m).2 = 0
      · rw [h, mul_zero, neg_zero, hD m m.lt_succ_self h]
      · rw [reflection, div_mul_cancel₀ _ h, neg_neg]
    refine ⟨?_, fun j hjm => ?_⟩
    · rw [hstep, h0, sub_zero, hκ, levinson_succ_snd]; ring
    · rw [Finset.mem_Icc] at hjm
      rcases hjm.2.eq_or_lt with rfl | h
      · rw [hstep]; push_cast; rw [sub_self, h0, hκ]; ring
      · rw [hstep, hj j (Finset.mem_Icc.2 ⟨hjm.1, by omega⟩),
          show (m : ℤ) + 1 - j = ((m + 1 - j : ℕ) : ℤ) by push_cast [hjm.2]; ring,
          hj (m + 1 - j) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)]
        ring

end Field

section Stationary
variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {x : ℤ → E} {r : ℤ → ℝ}

/-- `x` is stationary with autocorrelation `r`. -/
@[expose] def HasAutocorrelation (x : ℤ → E) (r : ℤ → ℝ) : Prop :=
  ∀ i j, ⟪x i, x j⟫_ℝ = r (i - j)

/-- The output of the filter `A`, a polynomial in the unit delay, for the input `x`. -/
@[expose] def filter (x : ℤ → E) (n : ℤ) : ℝ[X] →ₗ[ℝ] E :=
  Polynomial.lsum fun k => LinearMap.toSpanSingleton ℝ E (x (n - k))

theorem filter_eq_sum_range (x : ℤ → E) (n : ℤ) {A : ℝ[X]} {m : ℕ} (hA : A.natDegree < m) :
    filter x n A = ∑ k ∈ Finset.range m, A.coeff k • x (n - k) :=
  A.sum_over_range' (f := fun k a => a • x (n - k)) (fun _ => zero_smul _ _) m hA

theorem filter_monomial (x : ℤ → E) (n : ℤ) (k : ℕ) (a : ℝ) :
    filter x n (monomial k a) = a • x (n - k) := by
  simp [filter]

theorem filter_X_pow_mul (x : ℤ → E) (n : ℤ) (k : ℕ) (A : ℝ[X]) :
    filter x n (X ^ k * A) = filter x (n - k) A := by
  induction A using Polynomial.induction_on' with
  | add A B hA hB => rw [mul_add, map_add, map_add, hA, hB]
  | monomial j a =>
    rw [X_pow_mul, monomial_mul_X_pow, filter_monomial, filter_monomial]
    congr 2; push_cast; ring

namespace HasAutocorrelation

theorem even (h : HasAutocorrelation x r) : r.Even := fun j => by
  have h₁ := h j 0
  have h₂ := h 0 j
  rw [real_inner_comm, h₁] at h₂
  simpa using h₂.symm

theorem inner_filter (h : HasAutocorrelation x r) (n j : ℤ) (A : ℝ[X]) :
    ⟪filter x n A, x (n - j)⟫_ℝ = corr r j A := by
  rw [filter_eq_sum_range x n A.natDegree.lt_succ_self, corr_eq_sum_range r j
    A.natDegree.lt_succ_self, sum_inner]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [real_inner_smul_left, h]
  congr 2; ring

theorem inner_filter_filter (h : HasAutocorrelation x r) (n : ℤ) (A B : ℝ[X]) {m : ℕ}
    (hB : B.natDegree < m) :
    ⟪filter x n A, filter x n B⟫_ℝ = ∑ k ∈ Finset.range m, B.coeff k * corr r k A := by
  simp only [filter_eq_sum_range x n hB, inner_sum, real_inner_smul_right, h.inner_filter]

/-- A filter `B` of memory `m` sees only the term at lag zero of an error orthogonal to the past. -/
theorem inner_filter_eq (h : HasAutocorrelation x r) (n : ℤ) {A B : ℝ[X]} {m : ℕ}
    (hA : ∀ j ∈ Finset.Icc 1 m, corr r j A = 0) (hB : B.natDegree ≤ m) :
    ⟪filter x n A, filter x n B⟫_ℝ = B.coeff 0 * corr r 0 A := by
  rw [h.inner_filter_filter n A B (Nat.lt_succ_of_le hB), Finset.sum_range_succ',
    Finset.sum_eq_zero fun k hk => ?_, zero_add, Nat.cast_zero]
  rw [hA (k + 1) (Finset.mem_Icc.2 ⟨by omega, Finset.mem_range.1 hk⟩), mul_zero]

/-- **The Levinson-Durbin recursion** solves the normal equations of every stationary sequence, also
if it is deterministic, and `(levinson r m).2` is the squared error. -/
theorem levinson_spec (h : HasAutocorrelation x r) (m : ℕ) :
    (∀ n, ‖filter x n (levinson r m).1‖ ^ 2 = (levinson r m).2) ∧
      ∀ j ∈ Finset.Icc 1 m, corr r j (levinson r m).1 = 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hc := corr_levinson h.even (m := m) fun i hi h0 => by
      have hn := (ih i hi).1 0
      rw [h0, sq_eq_zero_iff] at hn
      have := h.inner_filter 0 (i + 1) (levinson r i).1
      rw [← this]
      exact abs_nonpos_iff.1 ((abs_real_inner_le_norm _ _).trans_eq (by rw [hn, zero_mul]))
    refine ⟨fun n => ?_, hc.2⟩
    rw [← real_inner_self_eq_norm_sq, h.inner_filter_eq n hc.2 (natDegree_levinson_le r m),
      coeff_zero_levinson, one_mul, hc.1]

/-- The squared error of any monic filter `B` with memory `m`. -/
theorem norm_filter_sq_eq (h : HasAutocorrelation x r) (n : ℤ) {B : ℝ[X]} {m : ℕ}
    (hB : B.natDegree ≤ m) (h0 : B.coeff 0 = 1) :
    ‖filter x n B‖ ^ 2 = (levinson r m).2 + ‖filter x n (B - (levinson r m).1)‖ ^ 2 := by
  obtain ⟨h₁, h₂⟩ := h.levinson_spec m
  have hd : (B - (levinson r m).1).natDegree ≤ m :=
    (natDegree_sub_le _ _).trans (max_le hB (natDegree_levinson_le r m))
  have ho := h.inner_filter_eq n h₂ hd
  rw [coeff_sub, h0, coeff_zero_levinson, sub_self, zero_mul] at ho
  have e : filter x n B = filter x n (levinson r m).1 + filter x n (B - (levinson r m).1) := by
    rw [← map_add, add_sub_cancel]
  rw [e, norm_add_sq_real, ho, h₁]
  ring

/-- **The filter of the recursion is the best one-step predictor** with memory `m`. -/
theorem norm_filter_levinson_le (h : HasAutocorrelation x r) (n : ℤ) {B : ℝ[X]} {m : ℕ}
    (hB : B.natDegree ≤ m) (h0 : B.coeff 0 = 1) :
    ‖filter x n (levinson r m).1‖ ≤ ‖filter x n B‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), h.norm_filter_sq_eq n hB h0,
    (h.levinson_spec m).1]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem levinson_snd_nonneg (h : HasAutocorrelation x r) (m : ℕ) : 0 ≤ (levinson r m).2 := by
  rw [← (h.levinson_spec m).1 0]; positivity

/-- Reflection coefficients have magnitude at most one. -/
theorem abs_reflection_le_one (h : HasAutocorrelation x r) (m : ℕ) : |reflection r m| ≤ 1 := by
  rcases (h.levinson_snd_nonneg m).eq_or_lt with h0 | h0
  · simp [reflection, ← h0]
  · have h₁ := h.levinson_snd_nonneg (m + 1)
    rw [levinson_succ_snd] at h₁
    exact (sq_le_one_iff_abs_le_one _).1 (sub_nonneg.1 (nonneg_of_mul_nonneg_right h₁ h0))

/-- The magnitude is less than one as long as the next error is not zero. -/
theorem abs_reflection_lt_one (h : HasAutocorrelation x r) {m : ℕ}
    (hD : (levinson r (m + 1)).2 ≠ 0) : |reflection r m| < 1 := by
  refine (h.abs_reflection_le_one m).lt_of_ne fun h' => hD ?_
  rw [levinson_succ_snd, ← sq_abs, h', one_pow, sub_self, mul_zero]

/-- **Backward prediction**: the reversed filter gives the error of the best prediction of
`x (n - m - 1)` from the `m` samples after it. The error is orthogonal to these samples and has the
same mean square as the forward error. -/
theorem levinson_reflect_spec (h : HasAutocorrelation x r) (m : ℕ) (n : ℤ) :
    ‖filter x n ((levinson r m).1.reflect (m + 1))‖ ^ 2 = (levinson r m).2 ∧
      ∀ j ∈ Finset.Icc 1 m, ⟪filter x n ((levinson r m).1.reflect (m + 1)), x (n - j)⟫_ℝ = 0 := by
  have hd := (natDegree_levinson_le r m).trans m.le_succ
  have hj : ∀ j ∈ Finset.Icc 1 m, corr r j ((levinson r m).1.reflect (m + 1)) = 0 := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [corr_reflect h.even _ hd,
      show ((m + 1 : ℕ) : ℤ) - j = ((m + 1 - j : ℕ) : ℤ) by push_cast [hj.2.trans m.le_succ]; ring]
    exact (h.levinson_spec m).2 _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  refine ⟨?_, fun j hm => by rw [h.inner_filter]; exact hj j hm⟩
  have hr : ((levinson r m).1.reflect (m + 1)).natDegree < m + 1 + 1 :=
    Nat.lt_succ_of_le (natDegree_reflect_le.trans (max_le le_rfl hd))
  rw [← real_inner_self_eq_norm_sq, h.inner_filter_filter n _ _ hr, Finset.sum_range_succ,
    Finset.sum_eq_zero fun k hk => ?_, zero_add, coeff_reflect, revAt_le le_rfl, Nat.sub_self,
    coeff_zero_levinson, one_mul, corr_reflect h.even _ hd, sub_self,
    ← (h.levinson_spec m).1 n, ← real_inner_self_eq_norm_sq,
    h.inner_filter_eq n (h.levinson_spec m).2 (natDegree_levinson_le r m), coeff_zero_levinson,
    one_mul]
  rcases k.eq_zero_or_pos with rfl | hk0
  · rw [coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero, coeff_eq_zero_of_natDegree_lt
      (Nat.lt_succ_of_le (natDegree_levinson_le r m)), zero_mul]
  · rw [hj k (Finset.mem_Icc.2 ⟨hk0, Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)⟩), mul_zero]

end HasAutocorrelation

/-- Random variables with finite second moments whose moments `E[X i * X j]` only depend on `i - j`
are a stationary sequence in `L²`. -/
theorem hasAutocorrelation_toLp {Ω : Type*} {_ : MeasurableSpace Ω} {μ : Measure Ω} {X : ℤ → Ω → ℝ}
    (hX : ∀ n, MemLp (X n) 2 μ) (h : ∀ i j, ∫ ω, X i ω * X j ω ∂μ = r (i - j)) :
    HasAutocorrelation (fun n => (hX n).toLp (X n)) r := fun i j => by
  rw [ForMathlib.MeasureTheory.L2.inner_toLp_toLp, ← h]
  simp only [conj_trivial]

end Stationary

end Cslib.LinearPrediction
