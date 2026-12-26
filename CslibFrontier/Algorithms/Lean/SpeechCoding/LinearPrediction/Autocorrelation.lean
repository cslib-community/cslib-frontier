/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.SpeechCoding.LinearPrediction.MinimumDelay
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Algebra.Order.Star.Real

/-!
# Deterministic processes and the autocorrelation method

A stationary process is deterministic if one of its autocorrelation matrices is singular. This is so
exactly if a finite memory gives a perfect prediction. The autocorrelation method computes a
predictor from the time average autocorrelation of a finite signal, which is never deterministic
unless the signal is zero.

## Main results

* `Cslib.LinearPrediction.HasAutocorrelation.isNondeterministic_iff_filter`,
  `Cslib.LinearPrediction.HasAutocorrelation.isNondeterministic_iff_posDef`,
  `Cslib.LinearPrediction.HasAutocorrelation.isNondeterministic_iff_levinson`: processes for which
  no prediction is perfect.
* `Cslib.LinearPrediction.tsum_filter_levinson_sq_le`: the autocorrelation method minimizes the
  sum of the squared prediction errors.
* `Cslib.LinearPrediction.aeval_levinson_timeAutocorrelation_ne_zero`: the autocorrelation method
  gives a minimum delay filter for every nonzero signal.

## References

* [A. Gersho and R. M. Gray, *Vector Quantization and Signal Compression*][GershoGray1992], §§4.6
  and 4.8
-/

public section

open Polynomial
open scoped InnerProductSpace Matrix

namespace Cslib.LinearPrediction

section Stationary

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {x : ℤ → E} {r : ℤ → ℝ}

/-! ### Determinism -/

omit [InnerProductSpace ℝ E] in
private theorem filter_monomial [Module ℝ E] (x : ℤ → E) (n : ℤ) (k : ℕ) (a : ℝ) :
    filter x n (monomial k a) = a • x (n - k) := by
  simp [filter, lsum_apply]

omit [InnerProductSpace ℝ E] in
private theorem filter_X_pow_mul [Module ℝ E] (x : ℤ → E) (n : ℤ) (k : ℕ) (A : ℝ[X]) :
    filter x n (X ^ k * A) = filter x (n - k) A := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, map_add, hp, hq]
  | monomial j a =>
    rw [X_pow_mul_monomial, filter_monomial, filter_monomial]; push_cast; congr 2; ring

/-- The autocorrelation matrix of `m` consecutive samples. -/
@[expose] def autocorrelationMatrix (r : ℤ → ℝ) (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => r (i - j)

/-- A process is nondeterministic if all its autocorrelation matrices are nonsingular. -/
@[expose] def IsNondeterministic (r : ℤ → ℝ) : Prop :=
  ∀ m, (autocorrelationMatrix r m).det ≠ 0

namespace HasAutocorrelation

theorem autocorrelationMatrix_eq_gram (h : HasAutocorrelation x r) (m : ℕ) :
    autocorrelationMatrix r m = Matrix.gram ℝ fun i : Fin m => x (-i) := by
  ext i j
  rw [Matrix.gram_apply, h, ← h.even]
  simp [autocorrelationMatrix, sub_eq_add_neg, add_comm]

/-- Theorem 4.8.2, first part: autocorrelation matrices are positive semidefinite. -/
theorem posSemidef_autocorrelationMatrix (h : HasAutocorrelation x r) (m : ℕ) :
    (autocorrelationMatrix r m).PosSemidef := by
  rw [h.autocorrelationMatrix_eq_gram]
  exact Matrix.posSemidef_gram ℝ _

/-- Theorem 4.8.2, second part. -/
theorem isNondeterministic_iff_posDef (h : HasAutocorrelation x r) :
    IsNondeterministic r ↔ ∀ m, (autocorrelationMatrix r m).PosDef := by
  refine forall_congr' fun m => ?_
  rw [(h.posSemidef_autocorrelationMatrix m).posDef_iff_det_ne_zero]

/-- The quadratic form of the autocorrelation matrix is the mean square of the filter output. -/
theorem dotProduct_autocorrelationMatrix_mulVec (h : HasAutocorrelation x r) {m : ℕ}
    (u : Fin m → ℝ) : u ⬝ᵥ (autocorrelationMatrix r m *ᵥ u) =
      ‖filter x 0 (∑ i : Fin m, monomial i (u i))‖ ^ 2 := by
  have := Matrix.star_dotProduct_gram_mulVec (𝕜 := ℝ) (fun i : Fin m => x (-i)) u u
  rw [star_trivial, ← h.autocorrelationMatrix_eq_gram] at this
  rw [this, ← real_inner_self_eq_norm_sq, map_sum]
  simp [filter_monomial]

/-- **Theorem 4.8.1**: a process is nondeterministic exactly if no nonzero filter with finite memory
has the output zero. -/
theorem isNondeterministic_iff_filter (h : HasAutocorrelation x r) :
    IsNondeterministic r ↔ ∀ A : ℝ[X], A ≠ 0 → ‖filter x 0 A‖ ≠ 0 := by
  rw [h.isNondeterministic_iff_posDef]
  constructor
  · intro hR A hA h0
    have hu : (fun i : Fin (A.natDegree + 1) => A.coeff i) ≠ 0 := fun hu =>
      hA (leadingCoeff_eq_zero.1 (congrFun hu (Fin.last _)))
    have hs : ∑ i : Fin (A.natDegree + 1), monomial i (A.coeff i) = A := by
      rw [Fin.sum_univ_eq_sum_range fun k => monomial k (A.coeff k)]
      exact A.as_sum_range.symm
    have := (hR (A.natDegree + 1)).dotProduct_mulVec_pos hu
    rw [star_trivial, h.dotProduct_autocorrelationMatrix_mulVec, hs, h0] at this
    simp at this
  · intro hA m
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (h.posSemidef_autocorrelationMatrix m).1
      fun u hu => ?_
    rw [star_trivial, h.dotProduct_autocorrelationMatrix_mulVec]
    refine pow_pos ((norm_nonneg _).lt_of_ne' (hA _ fun h0 => hu (funext fun i => ?_))) 2
    have := congrArg (fun P : ℝ[X] => P.coeff i) h0
    simpa [Finsupp.single_apply, Fin.val_inj] using this

/-- **A process is nondeterministic exactly if no finite memory gives a perfect prediction.** -/
theorem isNondeterministic_iff_levinson (h : HasAutocorrelation x r) :
    IsNondeterministic r ↔ ∀ m, (levinson r m).error ≠ 0 := by
  rw [h.isNondeterministic_iff_filter]
  constructor
  · intro hA m
    rw [← (h.levinson_spec m).1 0]
    refine pow_ne_zero 2 (hA _ fun h0 => ?_)
    simpa [h0] using coeff_zero_levinson r m
  · intro hD A hA h0
    obtain ⟨B, hB, hB0⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd A hA 0
    rw [map_zero, sub_zero] at hB hB0
    rw [X_dvd_iff] at hB0
    rw [hB, filter_X_pow_mul] at h0
    have h₁ := h.norm_filter_sq_eq (0 - rootMultiplicity 0 A) (B := C (B.coeff 0)⁻¹ * B)
      (natDegree_C_mul_le _ _) (by rw [coeff_C_mul, inv_mul_cancel₀ hB0])
    rw [← smul_eq_C_mul, map_smul, norm_smul, h0, mul_zero, zero_pow two_ne_zero] at h₁
    have h₂ := (h.error_levinson_nonneg B.natDegree).lt_of_ne' (hD _)
    nlinarith [sq_nonneg ‖filter x (0 - rootMultiplicity 0 A)
      ((B.coeff 0)⁻¹ • B - (levinson r B.natDegree).poly)‖]

end HasAutocorrelation

/-! ### The autocorrelation method -/

/-- The time average autocorrelation of a finite signal `s`. -/
@[expose] noncomputable def timeAutocorrelation (s : ℤ →₀ ℝ) (j : ℤ) : ℝ :=
  ∑' t, s t * s (t + j)

theorem memlp_shift (s : ℤ →₀ ℝ) (n : ℤ) :
    Memℓp (fun t => s (t + n)) (2 : ENNReal) := by
  refine (memℓp_zero ?_).of_exponent_ge zero_le
  exact (s.hasFiniteSupport.preimage (add_left_injective n).injOn).subset fun t ht => ht

/-- The shifts of the signal `s`, in the space of the square summable sequences. -/
@[expose] noncomputable def shifts (s : ℤ →₀ ℝ) (n : ℤ) : lp (fun _ : ℤ => ℝ) 2 :=
  ⟨fun t => s (t + n), memlp_shift s n⟩

theorem shifts_apply (s : ℤ →₀ ℝ) (n t : ℤ) : shifts s n t = s (t + n) := rfl

theorem hasAutocorrelation_shifts (s : ℤ →₀ ℝ) :
    HasAutocorrelation (shifts s) (timeAutocorrelation s) := by
  intro i j
  rw [lp.inner_eq_tsum, timeAutocorrelation]
  refine (tsum_congr fun t => ?_).trans
    ((Equiv.addRight j).tsum_eq fun t => s t * s (t + (i - j)))
  rw [shifts_apply, shifts_apply, Equiv.coe_addRight, RCLike.inner_apply, conj_trivial,
    show t + j + (i - j) = t + i by ring, mul_comm]

/-- The squared error of the filter `A` is the sum of its squared outputs at all times. -/
theorem norm_filter_shifts_sq (s : ℤ →₀ ℝ) (A : ℝ[X]) :
    ‖filter (shifts s) 0 A‖ ^ 2 = ∑' t : ℤ, filter s t A ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
  refine tsum_congr fun t => ?_
  have h : (filter (shifts s) 0 A : ℤ → ℝ) t = filter s t A := by
    rw [filter_eq_sum_range _ _ A.natDegree.lt_succ_self, filter_eq_sum_range _ _
      A.natDegree.lt_succ_self, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [shifts_apply, sub_eq_add_neg]
  rw [h, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- **The autocorrelation method** minimizes the sum of the squared prediction errors at all times:
any filter `B` with memory `m` and the coefficient one at lag zero has at least this sum. -/
theorem tsum_filter_levinson_sq_le (s : ℤ →₀ ℝ) {B : ℝ[X]} {m : ℕ} (hB : B.natDegree ≤ m)
    (h0 : B.coeff 0 = 1) :
    ∑' t : ℤ, filter s t (levinson (timeAutocorrelation s) m).poly ^ 2 ≤
      ∑' t : ℤ, filter s t B ^ 2 := by
  rw [← norm_filter_shifts_sq, ← norm_filter_shifts_sq]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((hasAutocorrelation_shifts s).norm_filter_levinson_le 0 hB h0) 2

/-- A nonzero finite signal is never predicted perfectly. -/
theorem levinson_timeAutocorrelation_ne_zero {s : ℤ →₀ ℝ} (hs : s ≠ 0) (m : ℕ) :
    (levinson (timeAutocorrelation s) m).error ≠ 0 := by
  intro h0
  have h := ((hasAutocorrelation_shifts s).levinson_spec m).1 0
  rw [h0, sq_eq_zero_iff, norm_eq_zero] at h
  have hne : s.support.Nonempty := Finsupp.support_nonempty_iff.2 hs
  set a := s.support.min' hne with ha
  have hlt (t : ℤ) (ht : t < a) : s t = 0 := by
    by_contra h'
    exact absurd (s.support.min'_le t (Finsupp.mem_support_iff.2 h')) (not_le.2 ht)
  have h1 := congrArg (fun f : lp (fun _ : ℤ => ℝ) 2 => f a) h
  rw [filter_eq_sum_range _ _ (Nat.lt_succ_of_le (natDegree_levinson_le _ m))] at h1
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, shifts_apply,
    smul_eq_mul] at h1
  rw [Finset.sum_range_succ', Finset.sum_eq_zero fun k _ => by
    rw [hlt _ (by push_cast; omega), mul_zero], coeff_zero_levinson] at h1
  exact Finsupp.mem_support_iff.1 (s.support.min'_mem hne) (by simpa using h1)

/-- **The autocorrelation method always gives a minimum delay filter**, for every signal and every
window, unless the windowed signal is zero. -/
theorem aeval_levinson_timeAutocorrelation_ne_zero {s : ℤ →₀ ℝ} (hs : s ≠ 0) (m : ℕ) {w : ℂ}
    (hw : ‖w‖ ≤ 1) : aeval w (levinson (timeAutocorrelation s) m).poly ≠ 0 :=
  (hasAutocorrelation_shifts s).aeval_levinson_ne_zero
    (levinson_timeAutocorrelation_ne_zero hs m) hw

end Stationary

end Cslib.LinearPrediction
