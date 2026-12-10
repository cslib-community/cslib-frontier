/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/
module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/SpecialFunctions/Exponential.lean`)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Rat.Rounding
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Tactic.LinarithCast

/-!
# Rational enclosures of the exponential and the logarithm

Kernel-decidable rational bounds for `exp` and `log`.

* `Real.expUpper D r y` bounds `exp y` from above when `0 < D` and `y < 2 ^ r`. It takes
  `1 / (1 - y / 2 ^ r)` as an upper bound on `exp (y / 2 ^ r)`, squares it `r` times, and
  rounds up to the grid `1 / D` after each squaring (`Real.exp_le_expUpper`).
* `Real.logLowerOk D r x ℓ` checks `0 < D`, `0 ≤ ℓ < 2 ^ r` and `expUpper D r ℓ ≤ x`, hence
  `ℓ ≤ log x` (`Real.le_log_of_logLowerOk`).
* `Real.expLower N x = ∑_{k < N} x ^ k / k!` bounds `exp x` from below for `x ≥ 0`
  (`Real.expLower_le_exp`), and `Real.expTaylorUpper N m y` bounds `exp (m y)` from above for
  `0 ≤ y ≤ 1` and `N > 0` (`Real.exp_le_expTaylorUpper`, from Mathlib's `Real.exp_bound'`).

## Implementation notes

After each squaring in `expUpper`, rounding gives a reduced denominator dividing `D`. This keeps
successive denominators bounded. The Taylor estimator `Real.expTaylorUpper` uses
exact powering, which raises the reduced denominator of its base to the full exponent.
Later squarings can amplify the error from earlier roundings, so the grid scale affects
whether `logLowerOk` accepts a candidate lower bound.
-/

public section

namespace Real

/-- An upper bound on `exp y` for a positive grid scale `D` and `y < 2 ^ r`: square
`1 / (1 - y / 2 ^ r)` a total of `r` times, rounding up to the grid `1 / D` after each
squaring. -/
@[expose] def expUpper (D : ℕ) : ℕ → ℚ → ℚ
  | 0, y => 1 / (1 - y)
  | r + 1, y => Rat.roundUp D (expUpper D r (y / 2) ^ 2)

/-- The estimate bounds `exp y` from above for a positive grid scale and `y < 2 ^ r`. At the
base, `exp y * (1 - y) ≤ exp y * exp (-y) = 1` for `y < 1`. -/
theorem exp_le_expUpper {D : ℕ} (hD : 0 < D) (r : ℕ) {y : ℚ} (hy : y < 2 ^ r) :
    exp y ≤ expUpper D r y := by
  induction r generalizing y with
  | zero =>
    rw [pow_zero] at hy
    simp only [expUpper]
    push_cast
    rw [le_div_iff₀ (by cast_linarith)]
    calc exp y * (1 - y) ≤ exp y * exp (-y) := by
          gcongr; linarith [add_one_le_exp (-(y : ℝ))]
      _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  | succ r ih =>
    have h2 := ih (y := y / 2) (by rw [pow_succ] at hy; linarith)
    simp only [expUpper]
    calc exp y = exp ((y / 2 : ℚ) : ℝ) ^ 2 := by
          rw [← exp_natCast_mul]; push_cast; ring_nf
      _ ≤ ((expUpper D r (y / 2) : ℚ) : ℝ) ^ 2 := by gcongr
      _ ≤ _ := by exact_mod_cast Rat.le_roundUp (Nat.cast_pos.mpr hD) _

/-- Checks `ℓ ≤ log x` using `expUpper D r ℓ ≤ x` with grid scale `0 < D` and
`0 ≤ ℓ < 2 ^ r`. The strict bound excludes `ℓ = 2 ^ r`, where the initial denominator in
`expUpper` is zero. The sign condition `0 ≤ ℓ` is not needed for soundness; callers that
multiply lower bounds use it. -/
@[expose] def logLowerOk (D r : ℕ) (x ℓ : ℚ) : Bool :=
  decide (0 < D) && decide (0 ≤ ℓ) && decide (ℓ < 2 ^ r) && decide (expUpper D r ℓ ≤ x)

/-- **Soundness of `logLowerOk`.** -/
theorem le_log_of_logLowerOk {D r : ℕ} {x ℓ : ℚ} (h : logLowerOk D r x ℓ = true) :
    (ℓ : ℝ) ≤ log x := by
  simp only [logLowerOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hD, -⟩, hr⟩, hx⟩ := h
  have he := (exp_le_expUpper hD r hr).trans (by exact_mod_cast hx : (expUpper D r ℓ : ℝ) ≤ x)
  rw [← exp_le_exp, exp_log ((exp_pos _).trans_le he)]
  exact he

/-- The sign condition of `logLowerOk`. -/
theorem nonneg_of_logLowerOk {D r : ℕ} {x ℓ : ℚ} (h : logLowerOk D r x ℓ = true) :
    (0 : ℝ) ≤ ℓ := by
  simp only [logLowerOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact_mod_cast h.1.1.2

/-! ### Taylor bounds -/

/-- The Taylor partial sum `∑_{k < N} x ^ k / k!`, which the kernel evaluates exactly. For `x ≥ 0`
it is a lower bound for `exp x` (`Real.expLower_le_exp`), so a check `a ≤ b * expLower N x`
certifies `a exp (-x) ≤ b` without trusting floating-point arithmetic. -/
@[expose] def expLower (N : ℕ) (x : ℚ) : ℚ := ∑ k ∈ Finset.range N, x ^ k / k.factorial

/-- The Taylor partial sum bounds `exp x` from below for `x ≥ 0`. -/
theorem expLower_le_exp (N : ℕ) {x : ℚ} (hx : 0 ≤ x) : (expLower N x : ℝ) ≤ exp x := by
  simpa [expLower] using sum_le_exp_of_nonneg (x := (x : ℝ)) (by exact_mod_cast hx) N

/-- Powers of the Taylor lower bound: `expLower N y ^ m ≤ exp (m y)` for `y ≥ 0`, so a large
exponent `x ≥ m y` is bounded below through a small argument `y`. -/
theorem expLower_pow_le_exp (N m : ℕ) {y : ℚ} (hy : 0 ≤ y) :
    ((expLower N y ^ m : ℚ) : ℝ) ≤ exp (m * y) := by
  rw [exp_natCast_mul, Rat.cast_pow]
  have h0 : (0 : ℝ) ≤ (expLower N y : ℝ) := by
    exact_mod_cast Finset.sum_nonneg fun k _ => by positivity
  exact pow_le_pow_left₀ h0 (expLower_le_exp N hy) m

/-- **A Taylor upper bound for the exponential**: `(expLower N y + y ^ N (N + 1) / (N! N)) ^ m`
bounds `exp (m y)` from above for `0 ≤ y ≤ 1` and `N > 0` (`Real.exp_le_expTaylorUpper`, from
Mathlib's `Real.exp_bound'`), and the kernel evaluates it exactly. Unlike `Real.expUpper` it does
not round, so its denominators grow with `m`. -/
@[expose] def expTaylorUpper (N m : ℕ) (y : ℚ) : ℚ :=
  (expLower N y + y ^ N * (N + 1) / (N.factorial * N)) ^ m

/-- The Taylor upper bound bounds `exp (m y)` from above for `0 ≤ y ≤ 1` and `N > 0`. -/
theorem exp_le_expTaylorUpper {N : ℕ} (hN : 0 < N) (m : ℕ) {y : ℚ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    exp (m * y) ≤ expTaylorUpper N m y := by
  rw [exp_natCast_mul]
  have hb := exp_bound' (x := (y : ℝ)) (by exact_mod_cast h0) (by exact_mod_cast h1) hN
  have hc : (((expLower N y + y ^ N * (N + 1) / (N.factorial * N) : ℚ)) : ℝ) =
      (∑ k ∈ Finset.range N, (y : ℝ) ^ k / k.factorial) +
        (y : ℝ) ^ N * (N + 1) / (N.factorial * N) := by
    simp [expLower]
  rw [expTaylorUpper, Rat.cast_pow, hc]
  exact pow_le_pow_left₀ (exp_pos _).le hb m

end Real
