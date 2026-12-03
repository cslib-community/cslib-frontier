/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Probability.PMF.Expect
public import CslibFrontier.Probability.MarkovChain.Spectral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-PMF $L^p$ Moment Inequalities and Paley–Zygmund Anticoncentration

Provides finite-domain $L^p$ norms (`expectPMF`, `innerPMF`, `l1NormPMF`, `l2NormPMF`,
`l4NormPMF`, `l8NormPMF`), $L^p$ log-convexity inequalities between $(L^1, L^2, L^4)$ and
$(L^2, L^4, L^8)$ norms, Markov's inequality, and Paley–Zygmund anticoncentration bounds
for real-valued functions on finite probability spaces (`PMF Ω`).

## Main definitions

* `expectPMF`, `innerPMF`, `l1NormPMF`, `l2NormPMF`, `l4NormPMF`, `l8NormPMF`: finite-space
  expectation, $L^2$ inner product, and $L^p$ norms under a probability mass function.
* `IsAnticoncentrated`: $(a, b)$-anticoncentration predicate
  $\Pr_\mu[|f(x)| \ge b \|f\|_{2,\mu}] \ge a$.

## Main results

* `log_convexity_L1_L2_L4`, `log_convexity_L2_L4_L8`: log-convexity of finite $L^p$ norms.
* `markov_pmf`: Markov's inequality on finite probability mass functions.
* `paley_zygmund_nonneg`, `paley_zygmund_anticoncentrated_sharp`,
  `paley_zygmund_anticoncentrated`: Paley–Zygmund anticoncentration bounds.
-/

public section

namespace Cslib.Probability.PMF

open Finset
open scoped BigOperators ENNReal

variable {Ω : Type*} [Fintype Ω]

/-- Expectation of a real-valued function under a probability mass function on a finite type. -/
@[expose] noncomputable def expectPMF (μ : PMF Ω) (f : Ω → ℝ) : ℝ :=
  ∑ x, (μ x).toReal * f x

/-- Inner product $\langle f, g \rangle_\mu = \mathbb{E}_\mu[f \cdot g]$ on $L^2(\mu)$. -/
@[expose] noncomputable def innerPMF (μ : PMF Ω) (f g : Ω → ℝ) : ℝ :=
  expectPMF μ (fun x ↦ f x * g x)

/-- $L^1(\mu)$ norm $\|f\|_{1,\mu} = \mathbb{E}_\mu[|f|]$. -/
@[expose] noncomputable def l1NormPMF (μ : PMF Ω) (f : Ω → ℝ) : ℝ :=
  expectPMF μ (fun x ↦ |f x|)

/-- $L^2(\mu)$ norm $\|f\|_{2,\mu} = \sqrt{\mathbb{E}_\mu[f^2]}$. -/
@[expose] noncomputable def l2NormPMF (μ : PMF Ω) (f : Ω → ℝ) : ℝ :=
  Real.sqrt (expectPMF μ (fun x ↦ f x ^ 2))

/-- $L^4(\mu)$ norm $\|f\|_{4,\mu} = \mathbb{E}_\mu[f^4]^{1/4}$. -/
@[expose] noncomputable def l4NormPMF (μ : PMF Ω) (f : Ω → ℝ) : ℝ :=
  (expectPMF μ (fun x ↦ f x ^ 4)) ^ ((1 : ℝ) / 4)

/-- $L^8(\mu)$ norm $\|f\|_{8,\mu} = \mathbb{E}_\mu[f^8]^{1/8}$. -/
@[expose] noncomputable def l8NormPMF (μ : PMF Ω) (f : Ω → ℝ) : ℝ :=
  (expectPMF μ (fun x ↦ f x ^ 8)) ^ ((1 : ℝ) / 8)

/-- $(a, b)$-anticoncentration of a real-valued random variable `f` under `μ`:
$\Pr_{x \sim \mu}[|f(x)| \ge b \cdot \|f\|_{2,\mu}] \ge a$. -/
@[expose] def IsAnticoncentrated (μ : PMF Ω) (f : Ω → ℝ) (a b : ℝ) : Prop :=
  a ≤ (μ.toOuterMeasure {x | b * l2NormPMF μ f ≤ |f x|}).toReal

/-- Expectation of a constant function is that constant. -/
@[simp]
theorem expectPMF_const (μ : PMF Ω) (c : ℝ) : expectPMF μ (fun _ ↦ c) = c := by
  rw [expectPMF, ← sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]

/-- Expectation is additive. -/
theorem expectPMF_add (μ : PMF Ω) (f g : Ω → ℝ) :
    expectPMF μ (fun x ↦ f x + g x) = expectPMF μ f + expectPMF μ g := by
  simp only [expectPMF, mul_add, sum_add_distrib]

/-- Expectation of a nonnegative function is nonnegative. -/
theorem expectPMF_nonneg (μ : PMF Ω) {f : Ω → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ expectPMF μ f :=
  sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (hf x)

/-- Expectation is monotone. -/
theorem expectPMF_mono (μ : PMF Ω) {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) :
    expectPMF μ f ≤ expectPMF μ g :=
  sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (h x) ENNReal.toReal_nonneg

/-- Expectation of an indicator equals the real probability of the event. -/
theorem expectPMF_indicator_one (μ : PMF Ω) (s : Set Ω) [DecidablePred (· ∈ s)] :
    expectPMF μ (fun x ↦ if x ∈ s then (1 : ℝ) else 0) = (μ.toOuterMeasure s).toReal := by
  rw [PMF.toOuterMeasure_apply, tsum_fintype,
    ENNReal.toReal_sum (fun x _ ↦ by
      by_cases hx : x ∈ s
      · simp [hx, μ.apply_ne_top x]
      · simp [hx])]
  rw [expectPMF]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ s <;> simp [hx]

/-- Cauchy–Schwarz inequality for `innerPMF`. -/
theorem sq_innerPMF_le (μ : PMF Ω) (f g : Ω → ℝ) :
    innerPMF μ f g ^ 2 ≤ expectPMF μ (fun x ↦ f x ^ 2) * expectPMF μ (fun x ↦ g x ^ 2) := by
  simpa only [innerPMF, expectPMF, mul_assoc] using
    Cslib.Probability.MarkovChain.sq_sum_mul_le μ f g

/-- Nonnegativity of `l1NormPMF`. -/
theorem l1NormPMF_nonneg (μ : PMF Ω) (f : Ω → ℝ) : 0 ≤ l1NormPMF μ f :=
  expectPMF_nonneg μ fun _ ↦ abs_nonneg _

/-- Nonnegativity of `l2NormPMF`. -/
theorem l2NormPMF_nonneg (μ : PMF Ω) (f : Ω → ℝ) : 0 ≤ l2NormPMF μ f :=
  Real.sqrt_nonneg _

/-- Square of the $L^2(\mu)$ norm is the second moment. -/
theorem l2NormPMF_sq (μ : PMF Ω) (f : Ω → ℝ) :
    l2NormPMF μ f ^ 2 = expectPMF μ (fun x ↦ f x ^ 2) :=
  Real.sq_sqrt (expectPMF_nonneg μ fun _ ↦ sq_nonneg _)

/-- Nonnegativity of `l4NormPMF`. -/
theorem l4NormPMF_nonneg (μ : PMF Ω) (f : Ω → ℝ) : 0 ≤ l4NormPMF μ f :=
  Real.rpow_nonneg (expectPMF_nonneg μ fun _ ↦ by positivity) _

/-- Fourth power of `l4NormPMF` is the fourth moment. -/
theorem l4NormPMF_pow_four (μ : PMF Ω) (f : Ω → ℝ) :
    l4NormPMF μ f ^ 4 = expectPMF μ (fun x ↦ f x ^ 4) := by
  rw [l4NormPMF, ← Real.rpow_natCast, ← Real.rpow_mul (expectPMF_nonneg μ fun _ ↦ by positivity)]
  norm_num

/-- Nonnegativity of `l8NormPMF`. -/
theorem l8NormPMF_nonneg (μ : PMF Ω) (f : Ω → ℝ) : 0 ≤ l8NormPMF μ f :=
  Real.rpow_nonneg (expectPMF_nonneg μ fun _ ↦ by positivity) _

/-- Eighth power of `l8NormPMF` is the eighth moment. -/
theorem l8NormPMF_pow_eight (μ : PMF Ω) (f : Ω → ℝ) :
    l8NormPMF μ f ^ 8 = expectPMF μ (fun x ↦ f x ^ 8) := by
  rw [l8NormPMF, ← Real.rpow_natCast, ← Real.rpow_mul (expectPMF_nonneg μ fun _ ↦ by positivity)]
  norm_num

/-- Jensen's inequality: $\mathbb{E}_\mu[f]^2 \le \mathbb{E}_\mu[f^2]$. -/
theorem sq_expectPMF_le_expectPMF_sq (μ : PMF Ω) (f : Ω → ℝ) :
    expectPMF μ f ^ 2 ≤ expectPMF μ (fun x ↦ f x ^ 2) := by
  have h := sq_innerPMF_le μ f (fun _ ↦ 1)
  simpa [innerPMF] using h

/-- Monotonicity of $L^p$ norms: $\|f\|_{2,\mu} \le \|f\|_{4,\mu}$. -/
theorem l2NormPMF_le_l4NormPMF (μ : PMF Ω) (f : Ω → ℝ) :
    l2NormPMF μ f ≤ l4NormPMF μ f := by
  have hsq : expectPMF μ (fun x ↦ f x ^ 2) ^ 2 ≤ expectPMF μ (fun x ↦ f x ^ 4) := by
    have := sq_expectPMF_le_expectPMF_sq μ (fun x ↦ f x ^ 2)
    simpa only [show ∀ x : Ω, (f x ^ 2) ^ 2 = f x ^ 4 from fun x ↦ by ring] using this
  have h4 : l2NormPMF μ f ^ 4 ≤ l4NormPMF μ f ^ 4 := by
    rw [show l2NormPMF μ f ^ 4 = (l2NormPMF μ f ^ 2) ^ 2 by ring, l2NormPMF_sq,
      l4NormPMF_pow_four]
    exact hsq
  exact le_of_pow_le_pow_left₀ (by decide) (l4NormPMF_nonneg μ f) h4

/-- Markov's inequality for nonnegative real functions on a finite `PMF`:
$t \cdot \Pr_\mu[f(x) \ge t] \le \mathbb{E}_\mu[f]$. -/
theorem markov_pmf (μ : PMF Ω) {f : Ω → ℝ} (hf : ∀ x, 0 ≤ f x) (t : ℝ) :
    t * (μ.toOuterMeasure {x | t ≤ f x}).toReal ≤ expectPMF μ f := by
  classical
  rw [← expectPMF_indicator_one μ {x | t ≤ f x}]
  have hmul : t * expectPMF μ (fun x ↦ if x ∈ {x | t ≤ f x} then (1 : ℝ) else 0) =
      expectPMF μ (fun x ↦ t * if x ∈ {x | t ≤ f x} then (1 : ℝ) else 0) := by
    simp only [expectPMF, mul_sum, mul_left_comm]
  rw [hmul]
  refine expectPMF_mono μ fun x ↦ ?_
  by_cases hx : t ≤ f x
  · simp [hx]
  · simp [hx, hf x]

/-- Core Cauchy–Schwarz moment inequality: for nonnegative `u`,
$(\mathbb{E}_\mu[u^2])^3 \le (\mathbb{E}_\mu[u])^2 \cdot \mathbb{E}_\mu[u^4]$. -/
theorem expectPMF_sq_cube_le (μ : PMF Ω) {u : Ω → ℝ} (hu : ∀ x, 0 ≤ u x) :
    expectPMF μ (fun x ↦ u x ^ 2) ^ 3 ≤
      expectPMF μ u ^ 2 * expectPMF μ (fun x ↦ u x ^ 4) := by
  have h1 : expectPMF μ (fun x ↦ u x ^ 2) ^ 2 ≤
      expectPMF μ u * expectPMF μ (fun x ↦ u x ^ 3) := by
    have hcs := sq_innerPMF_le μ (fun x ↦ Real.sqrt (u x)) (fun x ↦ Real.sqrt (u x) * u x)
    have hL : innerPMF μ (fun x ↦ Real.sqrt (u x)) (fun x ↦ Real.sqrt (u x) * u x) =
        expectPMF μ (fun x ↦ u x ^ 2) := by
      rw [innerPMF]
      refine sum_congr rfl fun x _ ↦ ?_
      congr 1
      calc Real.sqrt (u x) * (Real.sqrt (u x) * u x)
          = (Real.sqrt (u x) * Real.sqrt (u x)) * u x := by ring
        _ = u x * u x := by rw [Real.mul_self_sqrt (hu x)]
        _ = u x ^ 2 := by ring
    have hR1 : expectPMF μ (fun x ↦ Real.sqrt (u x) ^ 2) = expectPMF μ u := by
      refine sum_congr rfl fun x _ ↦ ?_
      dsimp only
      rw [Real.sq_sqrt (hu x)]
    have hR2 : expectPMF μ (fun x ↦ (Real.sqrt (u x) * u x) ^ 2) =
        expectPMF μ (fun x ↦ u x ^ 3) := by
      refine sum_congr rfl fun x _ ↦ ?_
      dsimp only
      rw [mul_pow, Real.sq_sqrt (hu x)]
      ring
    rwa [hL, hR1, hR2] at hcs
  have h2 : expectPMF μ (fun x ↦ u x ^ 3) ^ 2 ≤
      expectPMF μ (fun x ↦ u x ^ 2) * expectPMF μ (fun x ↦ u x ^ 4) := by
    have hcs := sq_innerPMF_le μ u (fun x ↦ u x ^ 2)
    have hL : innerPMF μ u (fun x ↦ u x ^ 2) = expectPMF μ (fun x ↦ u x ^ 3) := by
      rw [innerPMF]
      refine sum_congr rfl fun x _ ↦ ?_
      congr 1; ring
    have hR2 : expectPMF μ (fun x ↦ (u x ^ 2) ^ 2) = expectPMF μ (fun x ↦ u x ^ 4) := by
      refine sum_congr rfl fun x _ ↦ ?_
      congr 1; ring
    rwa [hL, hR2] at hcs
  have hE2 : 0 ≤ expectPMF μ (fun x ↦ u x ^ 2) := expectPMF_nonneg μ fun _ ↦ sq_nonneg _
  have h4 : expectPMF μ (fun x ↦ u x ^ 2) ^ 4 ≤
      expectPMF μ (fun x ↦ u x ^ 2) * (expectPMF μ u ^ 2 * expectPMF μ (fun x ↦ u x ^ 4)) := by
    calc expectPMF μ (fun x ↦ u x ^ 2) ^ 4
        = (expectPMF μ (fun x ↦ u x ^ 2) ^ 2) ^ 2 := by ring
      _ ≤ (expectPMF μ u * expectPMF μ (fun x ↦ u x ^ 3)) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) h1 2
      _ = expectPMF μ u ^ 2 * expectPMF μ (fun x ↦ u x ^ 3) ^ 2 := by ring
      _ ≤ expectPMF μ u ^ 2 *
            (expectPMF μ (fun x ↦ u x ^ 2) * expectPMF μ (fun x ↦ u x ^ 4)) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = _ := by ring
  rcases hE2.eq_or_lt with h0 | hpos
  · rw [← h0, zero_pow (by decide)]
    exact mul_nonneg (sq_nonneg _) (expectPMF_nonneg μ fun _ ↦ by positivity)
  · refine le_of_mul_le_mul_left ?_ hpos
    simpa [pow_succ'] using h4

/-- Cleared-denominator $L^1$-$L^2$-$L^4$ log-convexity inequality:
$\|f\|_{2,\mu}^3 \le \|f\|_{1,\mu} \cdot \|f\|_{4,\mu}^2$. -/
theorem l2NormPMF_cube_le_l1_mul_l4_sq (μ : PMF Ω) (f : Ω → ℝ) :
    l2NormPMF μ f ^ 3 ≤ l1NormPMF μ f * l4NormPMF μ f ^ 2 := by
  have hcore := expectPMF_sq_cube_le μ (u := fun x ↦ |f x|) (fun _ ↦ abs_nonneg _)
  have h2 : expectPMF μ (fun x ↦ |f x| ^ 2) = l2NormPMF μ f ^ 2 := by
    rw [l2NormPMF_sq]
    exact sum_congr rfl fun x _ ↦ by dsimp only; rw [sq_abs]
  have h4 : expectPMF μ (fun x ↦ |f x| ^ 4) = l4NormPMF μ f ^ 4 := by
    rw [l4NormPMF_pow_four]
    exact sum_congr rfl fun x _ ↦ by
      dsimp only
      rw [show |f x| ^ 4 = (|f x| ^ 2) ^ 2 by ring, sq_abs]
      ring
  rw [h2, h4] at hcore
  have hsq : (l2NormPMF μ f ^ 3) ^ 2 ≤ (l1NormPMF μ f * l4NormPMF μ f ^ 2) ^ 2 := by
    calc (l2NormPMF μ f ^ 3) ^ 2 = (l2NormPMF μ f ^ 2) ^ 3 := by ring
      _ ≤ l1NormPMF μ f ^ 2 * l4NormPMF μ f ^ 4 := hcore
      _ = (l1NormPMF μ f * l4NormPMF μ f ^ 2) ^ 2 := by ring
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (l1NormPMF_nonneg μ f) (sq_nonneg _)) hsq

/-- Log-convexity of finite $L^p$ norms ($p = 1, 2, 4$):
$\|f\|_{2,\mu}^3 / \|f\|_{4,\mu}^2 \le \|f\|_{1,\mu}$. -/
theorem log_convexity_L1_L2_L4 (μ : PMF Ω) (f : Ω → ℝ) :
    l2NormPMF μ f ^ 3 / l4NormPMF μ f ^ 2 ≤ l1NormPMF μ f := by
  by_cases h4 : l4NormPMF μ f = 0
  · rw [h4, zero_pow two_ne_zero, div_zero]
    exact l1NormPMF_nonneg μ f
  · have hpos : 0 < l4NormPMF μ f ^ 2 :=
      sq_pos_of_pos (lt_of_le_of_ne (l4NormPMF_nonneg μ f) (Ne.symm h4))
    exact (div_le_iff₀ hpos).mpr (l2NormPMF_cube_le_l1_mul_l4_sq μ f)

/-- Cleared-denominator $L^2$-$L^4$-$L^8$ log-convexity inequality:
$\|f\|_{4,\mu}^3 \le \|f\|_{2,\mu} \cdot \|f\|_{8,\mu}^2$. -/
theorem l4NormPMF_cube_le_l2_mul_l8_sq (μ : PMF Ω) (f : Ω → ℝ) :
    l4NormPMF μ f ^ 3 ≤ l2NormPMF μ f * l8NormPMF μ f ^ 2 := by
  have hcore := expectPMF_sq_cube_le μ (u := fun x ↦ f x ^ 2) (fun _ ↦ sq_nonneg _)
  have h2 : expectPMF μ (fun x ↦ f x ^ 2) = l2NormPMF μ f ^ 2 := (l2NormPMF_sq μ f).symm
  have h4 : expectPMF μ (fun x ↦ (f x ^ 2) ^ 2) = l4NormPMF μ f ^ 4 := by
    rw [l4NormPMF_pow_four]
    exact sum_congr rfl fun x _ ↦ by ring
  have h8 : expectPMF μ (fun x ↦ (f x ^ 2) ^ 4) = l8NormPMF μ f ^ 8 := by
    rw [l8NormPMF_pow_eight]
    exact sum_congr rfl fun x _ ↦ by ring
  rw [h4, h2, h8] at hcore
  have hpow4 : (l4NormPMF μ f ^ 3) ^ 4 ≤ (l2NormPMF μ f * l8NormPMF μ f ^ 2) ^ 4 := by
    calc (l4NormPMF μ f ^ 3) ^ 4 = (l4NormPMF μ f ^ 4) ^ 3 := by ring
      _ ≤ (l2NormPMF μ f ^ 2) ^ 2 * l8NormPMF μ f ^ 8 := hcore
      _ = (l2NormPMF μ f * l8NormPMF μ f ^ 2) ^ 4 := by ring
  exact le_of_pow_le_pow_left₀ (by decide)
    (mul_nonneg (l2NormPMF_nonneg μ f) (sq_nonneg _)) hpow4

/-- Log-convexity of finite $L^p$ norms ($p = 2, 4, 8$):
$\|f\|_{4,\mu} / \|f\|_{2,\mu} \le \|f\|_{8,\mu}^2 / \|f\|_{4,\mu}^2$. -/
theorem log_convexity_L2_L4_L8 (μ : PMF Ω) (f : Ω → ℝ) :
    l4NormPMF μ f / l2NormPMF μ f ≤ l8NormPMF μ f ^ 2 / l4NormPMF μ f ^ 2 := by
  by_cases h2 : l2NormPMF μ f = 0
  · rw [h2, div_zero]
    exact div_nonneg (sq_nonneg _) (sq_nonneg _)
  · have h2pos : 0 < l2NormPMF μ f := lt_of_le_of_ne (l2NormPMF_nonneg μ f) (Ne.symm h2)
    have h4pos : 0 < l4NormPMF μ f := lt_of_lt_of_le h2pos (l2NormPMF_le_l4NormPMF μ f)
    rw [div_le_div_iff₀ h2pos (sq_pos_of_pos h4pos)]
    calc l4NormPMF μ f * l4NormPMF μ f ^ 2 = l4NormPMF μ f ^ 3 := by ring
      _ ≤ l2NormPMF μ f * l8NormPMF μ f ^ 2 := l4NormPMF_cube_le_l2_mul_l8_sq μ f
      _ = l8NormPMF μ f ^ 2 * l2NormPMF μ f := by ring

/-- Weighted Paley–Zygmund inequality for a nonnegative random variable `Z` under `μ`:
$((1 - \tau) \mathbb{E}_\mu[Z])^2 \le \Pr_\mu[Z \ge \tau \mathbb{E}_\mu[Z]] \cdot
\mathbb{E}_\mu[Z^2]$. -/
theorem paley_zygmund_nonneg (μ : PMF Ω) {Z : Ω → ℝ} (hZ : ∀ x, 0 ≤ Z x)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    ((1 - τ) * expectPMF μ Z) ^ 2 ≤
      (μ.toOuterMeasure {x | τ * expectPMF μ Z ≤ Z x}).toReal *
        expectPMF μ (fun x ↦ Z x ^ 2) := by
  classical
  set m := expectPMF μ Z with hm
  have hm0 : 0 ≤ m := expectPMF_nonneg μ hZ
  let E : Ω → ℝ := fun x ↦ if τ * m ≤ Z x then 1 else 0
  have hpt (x : Ω) : Z x ≤ τ * m + E x * Z x := by
    dsimp only [E]
    split_ifs with hx
    · linarith [mul_nonneg hτ0 hm0]
    · push Not at hx
      linarith
  have hsplit : m ≤ τ * m + innerPMF μ E Z := by
    calc m = expectPMF μ Z := rfl
      _ ≤ expectPMF μ (fun x ↦ τ * m + E x * Z x) := expectPMF_mono μ hpt
      _ = τ * m + innerPMF μ E Z := by rw [expectPMF_add, expectPMF_const, innerPMF]
  have h1m : (1 - τ) * m ≤ innerPMF μ E Z := by linarith
  have hEsq : expectPMF μ (fun x ↦ E x ^ 2) =
      (μ.toOuterMeasure {x | τ * m ≤ Z x}).toReal := by
    rw [← expectPMF_indicator_one μ {x | τ * m ≤ Z x}]
    refine sum_congr rfl fun x _ ↦ ?_
    by_cases hx : τ * m ≤ Z x <;> simp [E, hx]
  calc ((1 - τ) * m) ^ 2 ≤ innerPMF μ E Z ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (by linarith) hm0) h1m 2
    _ ≤ expectPMF μ (fun x ↦ E x ^ 2) * expectPMF μ (fun x ↦ Z x ^ 2) :=
        sq_innerPMF_le μ E Z
    _ = _ := by rw [hEsq]

/-- Sharp Paley–Zygmund anticoncentration: any real-valued random variable `f` is
$((1 - \theta^2)^2 \mathbb{E}[f^2]^2 / \mathbb{E}[f^4], \theta)$-anticoncentrated for
$\theta \in [0, 1]$. -/
theorem paley_zygmund_anticoncentrated_sharp (μ : PMF Ω) (f : Ω → ℝ)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    IsAnticoncentrated μ f
      ((1 - θ ^ 2) ^ 2 * expectPMF μ (fun x ↦ f x ^ 2) ^ 2 / expectPMF μ (fun x ↦ f x ^ 4)) θ := by
  unfold IsAnticoncentrated
  have hE4_nn : 0 ≤ expectPMF μ (fun x ↦ f x ^ 4) := expectPMF_nonneg μ fun _ ↦ by positivity
  by_cases hE4 : expectPMF μ (fun x ↦ f x ^ 4) = 0
  · rw [hE4, div_zero]
    exact ENNReal.toReal_nonneg
  · have hE4_pos : 0 < expectPMF μ (fun x ↦ f x ^ 4) := lt_of_le_of_ne hE4_nn (Ne.symm hE4)
    rw [div_le_iff₀ hE4_pos]
    have hset : {x : Ω | θ ^ 2 * expectPMF μ (fun y ↦ f y ^ 2) ≤ f x ^ 2} =
        {x : Ω | θ * l2NormPMF μ f ≤ |f x|} := by
      ext x
      simp only [Set.mem_ofPred_eq]
      rw [← sq_le_sq₀ (mul_nonneg hθ0 (l2NormPMF_nonneg μ f)) (abs_nonneg _), mul_pow,
        l2NormPMF_sq, sq_abs]
    have hpz := paley_zygmund_nonneg μ (Z := fun x ↦ f x ^ 2) (fun _ ↦ sq_nonneg _)
      (sq_nonneg θ) (by nlinarith)
    have h4eq : expectPMF μ (fun x ↦ (f x ^ 2) ^ 2) = expectPMF μ (fun x ↦ f x ^ 4) :=
      sum_congr rfl fun _ _ ↦ by ring
    rw [hset, h4eq] at hpz
    simpa only [mul_pow] using hpz

/-- Paley–Zygmund anticoncentration with $(1 - \sqrt{\theta})^2$ factor for $\theta \in [0, 1]$. -/
theorem paley_zygmund_anticoncentrated (μ : PMF Ω) (f : Ω → ℝ)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    IsAnticoncentrated μ f
      ((1 - Real.sqrt θ) ^ 2 * expectPMF μ (fun x ↦ f x ^ 2) ^ 2 /
        expectPMF μ (fun x ↦ f x ^ 4)) θ := by
  have hsharp := paley_zygmund_anticoncentrated_sharp μ f hθ0 hθ1
  have hsq_le_sqrt : θ ^ 2 ≤ Real.sqrt θ := by
    have h1 : θ ^ 2 ≤ θ := by nlinarith
    have h2 : θ ≤ Real.sqrt θ := by
      conv_lhs => rw [← Real.sqrt_sq hθ0]
      exact Real.sqrt_le_sqrt h1
    exact h1.trans h2
  have hsqrt1 : Real.sqrt θ ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hθ1
  have hcoef : (1 - Real.sqrt θ) ^ 2 ≤ (1 - θ ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hfrac : (1 - Real.sqrt θ) ^ 2 * expectPMF μ (fun x ↦ f x ^ 2) ^ 2 /
      expectPMF μ (fun x ↦ f x ^ 4) ≤
      (1 - θ ^ 2) ^ 2 * expectPMF μ (fun x ↦ f x ^ 2) ^ 2 /
      expectPMF μ (fun x ↦ f x ^ 4) := by
    apply div_le_div_of_nonneg_right
    · exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    · exact expectPMF_nonneg μ fun _ ↦ by positivity
  exact hfrac.trans hsharp

end Cslib.Probability.PMF
