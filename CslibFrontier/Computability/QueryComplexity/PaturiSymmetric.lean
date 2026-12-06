/-
Copyright (c) 2026 Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davide Paglieri
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.ApproximateDegree
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.Interval.Set.Defs
import CslibFrontier.Foundations.Analysis.MarkovBrothersInequality
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Paturi's tight characterization of approximate degree for symmetric Boolean functions

This module formalizes Paturi's tight characterization of the bounded-error approximate degree of
every symmetric Boolean function `f : BitString n → Bool` [Paturi1992], showing
`approxDegree ε f = Θ_ε(√(n · Γ(n, a)))`, where `Γ(n, a)` (`transitionParam`) measures the closest
Hamming-weight transition of `f`'s profile `a` to the boundary `{0, n}`.

## Main definitions

* `Cslib.QueryComplexity.PaturiSymmetric.transitionParam`: Paturi's transition parameter `Γ(n, a)`,
  the maximum of `min (j + 1) (n - j)` over adjacent weight transitions `a j ≠ a (j + 1)`.

## Main results

* **Symmetrization bridges** (`exists_univariate_approx_of_isSymmetric`,
  `approxDegree_le_of_univariate_approx`): Minsky–Papert reduction between `approxDegree ε f` and
  univariate polynomial approximation of the profile `a` on `{0, …, n}`.
* **Coppersmith–Rivlin global bound** (`abs_eval_le_exp_coppersmith_rivlin`)
  [CoppersmithRivlin1992]: explicit quadratic integer Lagrange nodes yield
  `|p(x)| ≤ exp (120 * q) * B` on `[0, n]` whenever `15 * q ≤ d ≤ n` and `d ^ 2 ≤ q * n`.
* **Generalized interior Ehlich–Zeller bound** (`abs_eval_le_eight_thirds_of_interior`)
  [EhlichZeller1964], [CoppersmithRivlin1992]: Fejér-power damping bounds `|p(x₀)| ≤ (8 / 3) * B`
  on `[k / 2, n - k / 2]` when `1_000_000 * d ^ 2 ≤ n * k`.
* **Paturi lower, upper, and tight bounds** (`mul_mul_sq_le_of_deriv_at_interior`,
  `paturi_approxDegree_lower_bound`, `paturi_approxDegree_upper_bound`,
  `paturi_approxDegree_tight`, `paturi_approxDegree_third_tight`) [Paturi1992]: two-sided
  `Θ_ε(√(n · Γ(n, a)))` characterization for every `0 < ε < 1 / 2`.
* **Threshold and majority corollaries** (`approxDegree_threshold_tight`,
  `approxDegree_majority_tight`): tight `1 / 3`-error bounds for `Cslib.threshold` and
  `Cslib.majority`.

## References

* [R. Paturi, *On the degree of polynomials that approximate symmetric Boolean
  functions*][Paturi1992]
* [D. Coppersmith, T. J. Rivlin, *The growth of polynomials bounded at equally spaced
  points*][CoppersmithRivlin1992]
* [H. Ehlich, K. Zeller, *Schwankung von Polynomen zwischen Gitterpunkten*][EhlichZeller1964]
-/

namespace Cslib.QueryComplexity.PaturiSymmetric

open scoped BigOperators NNReal
open Finset Polynomial Real
open Cslib.BitString

/-! ### Section 1: General-Interval Bernstein, Interior Max, and Symmetrization -/

private theorem sum_Ico_telescope {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℝ) :
    ∑ k ∈ Ico a b, (f k - f (k + 1)) = f a - f b := by
  induction b, hab using Nat.le_induction with
  | base => rw [Ico_self, sum_empty, sub_self]
  | succ m hm ih => rw [sum_Ico_succ_top hm, ih]; ring

private theorem sum_Ico_inv_sq_le {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ k ∈ Ico a b, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / ((a : ℝ) - 1) := by
  have hterm : ∀ k ∈ Ico a b, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
    intro k hk
    have hk_ge : 2 ≤ k := le_trans ha (mem_Ico.mp hk).left
    rw [div_sub_div _ _ (by cast_linarith) (by cast_linarith),
      div_le_div_iff₀ (by positivity) (by cast_nlinarith)]
    cast_nlinarith
  have heq : ∀ k ∈ Ico a b,
      (1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ) =
      1 / ((k : ℝ) - 1) - 1 / (((k + 1 : ℕ) : ℝ) - 1) := by
    intro k _; push_cast; ring
  have htel : ∑ k ∈ Ico a b, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) =
      1 / ((a : ℝ) - 1) - 1 / ((b : ℝ) - 1) := by
    rw [sum_congr rfl heq, sum_Ico_telescope hab (fun k => 1 / ((k : ℝ) - 1))]
  have hnonneg : (0 : ℝ) ≤ 1 / ((b : ℝ) - 1) := div_nonneg zero_le_one (by cast_linarith)
  linarith [sum_le_sum hterm]

/-- General-interval Bernstein inequality on `[a, b]`: for any polynomial `p` of degree at most `d`
bounded in absolute value by `M` on `[a, b]`,
`√((x - a) * (b - x)) * |p'(x)| ≤ d * M`. -/
private theorem sqrt_mul_abs_eval_derivative_le_Icc {d : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d)
    {a b M : ℝ} (hab : a < b) (hM : ∀ y ∈ Set.Icc a b, |p.eval y| ≤ M)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    Real.sqrt ((x - a) * (b - x)) * |p.derivative.eval x| ≤ (d : ℝ) * M := by
  set h : ℝ := (b - a) / 2
  set m : ℝ := (a + b) / 2
  have hh : 0 < h := by
    dsimp only [h]
    linarith
  set aff : ℝ[X] := C h * X + C m
  set q : ℝ[X] := p.comp aff
  have haff_deg : aff.natDegree ≤ 1 := le_trans (natDegree_add_le _ _)
    (max_le (le_trans (natDegree_C_mul_le _ _) (by rw [natDegree_X]))
      (by rw [natDegree_C]; exact Nat.zero_le 1))
  have hq_deg : q.natDegree ≤ d := by
    simpa only [mul_one] using le_trans natDegree_comp_le (Nat.mul_le_mul hp haff_deg)
  have hq_bound : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |q.eval t| ≤ M := fun t ht => by
    rw [eval_comp]
    refine hM _ ?_
    have hev : aff.eval t = h * t + m := by simp only [aff, eval_add, eval_mul, eval_C, eval_X]
    rw [hev]
    exact ⟨by dsimp only [h, m]; nlinarith [ht.left], by dsimp only [h, m]; nlinarith [ht.right]⟩
  set t : ℝ := (x - m) / h
  have ht : t ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by
      dsimp only [t]
      rw [le_div_iff₀ hh]
      dsimp only [h, m]
      linarith [hx.left],
     by
      dsimp only [t]
      rw [div_le_iff₀ hh]
      dsimp only [h, m]
      linarith [hx.right]⟩
  have haff_t : aff.eval t = x := by
    simp only [aff, eval_add, eval_mul, eval_C, eval_X, t]
    field_simp [ne_of_gt hh]
    ring
  have hderiv_q : q.derivative.eval t = p.derivative.eval x * h := by
    rw [derivative_comp, eval_mul, eval_comp, haff_t,
      show aff.derivative = C h by
        simp only [aff, derivative_add, derivative_C_mul_X, derivative_C, add_zero],
      eval_C]
    ring
  have h1mt2 : 1 - t ^ 2 = (x - a) * (b - x) / h ^ 2 := by
    dsimp only [t, h, m]
    field_simp [show b - a ≠ 0 by linarith]
    ring
  have hsqrt : Real.sqrt (1 - t ^ 2) = Real.sqrt ((x - a) * (b - x)) / h := by
    rw [h1mt2, Real.sqrt_div (mul_nonneg (by linarith [hx.left]) (by linarith [hx.right])),
      Real.sqrt_sq (le_of_lt hh)]
  have hbern := Polynomial.sqrt_mul_abs_eval_derivative_le hq_deg hq_bound ht
  rw [hsqrt, hderiv_q, abs_mul, abs_of_pos hh] at hbern
  have hcancel : Real.sqrt ((x - a) * (b - x)) / h * (|p.derivative.eval x| * h) =
      Real.sqrt ((x - a) * (b - x)) * |p.derivative.eval x| := by field_simp [ne_of_gt hh]
  linarith

/-- Any real polynomial attains a maximum of `|p.eval x|` on a nonempty compact interval `[a, b]`.
-/
private theorem exists_max_abs_eval_Icc (p : ℝ[X]) {a b : ℝ} (hab : a ≤ b) :
    ∃ x₀ ∈ Set.Icc a b, ∀ x ∈ Set.Icc a b, |p.eval x| ≤ |p.eval x₀| := by
  have hpcont : Continuous (fun y => p.eval y) :=
    continuous_iff_continuousAt.mpr fun y => (Polynomial.hasDerivAt p y).continuousAt
  obtain ⟨x₀, hx₀, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) hpcont.abs.continuousOn
  exact ⟨x₀, hx₀, fun x hx => hmax hx⟩

private theorem abs_eval_deriv_le_half_max {d N : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d)
    {a M ξ : ℝ} (ha : 0 ≤ a) (hda : 4 * (d : ℝ) ^ 2 ≤ a * ((N : ℝ) - a))
    (hN : 1 ≤ N) (hM : ∀ x ∈ Set.Icc (0 : ℝ) (N : ℝ), |p.eval x| ≤ M)
    (hξ : ξ ∈ Set.Icc a ((N : ℝ) - a)) :
    |p.derivative.eval ξ| ≤ M / 2 := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 ⟨le_refl 0, by positivity⟩)
  by_cases hd0 : d = 0
  · subst hd0
    rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hp), derivative_C, eval_zero, abs_zero]
    linarith
  · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
    have hbern := sqrt_mul_abs_eval_derivative_le_Icc hp hNpos hM
      ⟨le_trans ha hξ.left, le_trans hξ.right (by linarith)⟩
    rw [sub_zero] at hbern
    have hprod : 4 * (d : ℝ) ^ 2 ≤ ξ * ((N : ℝ) - ξ) := by
      have : 0 ≤ (ξ - a) * (((N : ℝ) - a) - ξ) :=
        mul_nonneg (by linarith [hξ.left]) (by linarith [hξ.right])
      nlinarith
    have hsqrt_ge : 2 * (d : ℝ) ≤ Real.sqrt (ξ * ((N : ℝ) - ξ)) := by
      rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 * (d : ℝ) by positivity)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hmul : 2 * (d : ℝ) * |p.derivative.eval ξ| ≤ (d : ℝ) * M :=
      le_trans (mul_le_mul_of_nonneg_right hsqrt_ge (abs_nonneg _)) hbern
    have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
    cast_nlinarith

private theorem abs_eval_le_four_thirds_mul_of_interior_max_step {p : ℝ[X]} {x₀ j u v : ℝ}
    (huv : u < v) (huv_eq : (u = x₀ ∧ v = j) ∨ (u = j ∧ v = x₀))
    (hdiff : |x₀ - j| ≤ 1 / 2) {ξ : ℝ}
    (hslope : p.derivative.eval ξ = (p.eval v - p.eval u) / (v - u))
    (hderiv : |p.derivative.eval ξ| ≤ |p.eval x₀| / 2) :
    |p.eval x₀ - p.eval j| ≤ |p.eval x₀| / 4 := by
  have hmul : p.eval v - p.eval u = p.derivative.eval ξ * (v - u) := by
    rw [eq_div_iff (ne_of_gt (sub_pos.mpr huv))] at hslope; linarith
  have heq : |p.eval x₀ - p.eval j| = |p.eval v - p.eval u| ∧ v - u = |x₀ - j| := by
    rcases huv_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨abs_sub_comm _ _, by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr huv)]⟩
    · exact ⟨rfl, (abs_of_pos (sub_pos.mpr huv)).symm⟩
  rw [heq.left, hmul, abs_mul, abs_of_pos (sub_pos.mpr huv), heq.right]
  nlinarith [mul_le_mul hderiv hdiff (abs_nonneg _) (by positivity)]

/-- If the maximum of `|p|` on `[0, N]` is attained at an interior point
`x₀ ∈ [a + 1/2, N - a - 1/2]` with `4 * d^2 ≤ a * (N - a)`, then Bernstein's inequality forces
`|p(x₀)| ≤ (4 / 3) * B`. -/
private theorem abs_eval_le_four_thirds_mul_of_interior_max {d N : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ d) (hN : 1 ≤ N) {B : ℝ} (hB : ∀ j ≤ N, |p.eval (j : ℝ)| ≤ B)
    {a x₀ : ℝ} (ha : 0 ≤ a) (hda : 4 * (d : ℝ) ^ 2 ≤ a * ((N : ℝ) - a))
    (hx₀ : x₀ ∈ Set.Icc (a + 1 / 2) ((N : ℝ) - (a + 1 / 2)))
    (hmax : ∀ x ∈ Set.Icc (0 : ℝ) (N : ℝ), |p.eval x| ≤ |p.eval x₀|) :
    |p.eval x₀| ≤ (4 / 3 : ℝ) * B := by
  have hpcont : Continuous (fun y => p.eval y) :=
    continuous_iff_continuousAt.mpr fun y => (Polynomial.hasDerivAt p y).continuousAt
  set j : ℕ := Nat.floor (x₀ + 1 / 2)
  have hj_le_x : (j : ℝ) ≤ x₀ + 1 / 2 := Nat.floor_le (by linarith [hx₀.left])
  have hx_lt_j : x₀ + 1 / 2 < (j : ℝ) + 1 := Nat.lt_floor_add_one (x₀ + 1 / 2)
  have hjN : j ≤ N := by exact_mod_cast (le_trans hj_le_x (by linarith [hx₀.right]) : (j : ℝ) ≤ N)
  by_cases heq : x₀ = (j : ℝ)
  · rw [heq]; linarith [hB j hjN, abs_nonneg (p.eval (j : ℝ))]
  · set u : ℝ := min x₀ (j : ℝ); set v : ℝ := max x₀ (j : ℝ)
    have huv_cases : u < v ∧ ((u = x₀ ∧ v = (j : ℝ)) ∨ (u = (j : ℝ) ∧ v = x₀)) := by
      rcases lt_or_gt_of_ne heq with h | h
      · exact ⟨by simpa only [u, v, min_eq_left_of_lt h, max_eq_right_of_lt h] using h,
          Or.inl ⟨min_eq_left_of_lt h, max_eq_right_of_lt h⟩⟩
      · exact ⟨by simpa only [u, v, min_eq_right_of_lt h, max_eq_left_of_lt h] using h,
          Or.inr ⟨min_eq_right_of_lt h, max_eq_left_of_lt h⟩⟩
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun y => p.eval y)
      (fun y => p.derivative.eval y) huv_cases.left hpcont.continuousOn
      (fun y _ => Polynomial.hasDerivAt p y)
    have hξIcc : ξ ∈ Set.Icc a ((N : ℝ) - a) :=
      ⟨le_trans (le_min (by linarith [hx₀.left]) (by linarith [hx_lt_j, hx₀.left]))
        (le_of_lt hξ.left), le_trans (le_of_lt hξ.right)
        (max_le (by linarith [hx₀.right]) (by linarith [hj_le_x, hx₀.right]))⟩
    have hstep := abs_eval_le_four_thirds_mul_of_interior_max_step huv_cases.left huv_cases.right
      (abs_le.mpr ⟨by linarith, by linarith⟩) hslope
      (abs_eval_deriv_le_half_max hp ha hda hN hmax hξIcc)
    have htri : |p.eval x₀| ≤ |p.eval (j : ℝ)| + |p.eval x₀ - p.eval (j : ℝ)| := by
      simpa only [add_sub_cancel] using abs_add_le (p.eval (j : ℝ)) (p.eval x₀ - p.eval (j : ℝ))
    linarith [hB j hjN]

private theorem abs_layerAverage_sub_le {n k : ℕ} (hk : k ≤ n) {p : BitString n → ℝ} {c ε : ℝ}
    (h : ∀ x : BitString n, weight x = k → |p x - c| ≤ ε) :
    |layerAverage p k - c| ≤ ε := by
  set s : Finset (BitString n) := univ.filter (fun x : BitString n => weight x = k)
  have hsne : s.Nonempty := by simpa only [s, weightLayer] using weightLayer_nonempty hk
  have hscard : (0 : ℝ) < (#s : ℝ) := by exact_mod_cast hsne.card_pos
  have hdiff : layerAverage p k - c = (∑ x ∈ s, (p x - c)) / (#s : ℝ) := by
    simp only [layerAverage, Finset.expect_eq_sum_div_card, s]
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ (ne_of_gt hscard)]
  rw [hdiff, abs_div, abs_of_pos hscard, div_le_iff₀ hscard]
  calc |∑ x ∈ s, (p x - c)| ≤ ∑ x ∈ s, |p x - c| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ s, ε := sum_le_sum (fun x hx => h x (mem_filter.mp hx).right)
    _ = ε * (#s : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- Minsky–Papert symmetrization for approximate degree: any symmetric Boolean function `f` with
profile `a : ℕ → Bool` admits a univariate polynomial of degree at most `approxDegree ε f`
approximating `bitVal ℝ (a k)` within `ε` on `{0, …, n}`. -/
public theorem exists_univariate_approx_of_isSymmetric {n : ℕ} {f : BooleanFunction n}
    {a : ℕ → Bool} (ha : ∀ x : BitString n, a (weight x) = f x) (ε : ℝ≥0) :
    ∃ q : ℝ[X], q.natDegree ≤ approxDegree ε f ∧
      ∀ k ≤ n, |q.eval (k : ℝ) - bitVal ℝ (a k)| ≤ (ε : ℝ) := by
  obtain ⟨p, hp_mem, hp_approx⟩ := exists_mem_lowDegree_approxDegree (ε := ε) (f := f)
  obtain ⟨q, hq_deg, hq_eval⟩ := exists_natDegree_le_eval_eq_layerAverage hp_mem
  refine ⟨q, hq_deg, fun k hk => ?_⟩
  have hk' : k ≤ Fintype.card (Fin n) := by rwa [Fintype.card_fin]
  rw [hq_eval k hk']
  refine abs_layerAverage_sub_le hk (fun x hx => ?_)
  have hfx : a k = f x := by rw [← hx, ha x]
  rw [hfx]
  exact hp_approx x

/-- Converse Minsky–Papert symmetrization: a univariate polynomial `q` of degree at most `D`
approximating the symmetric profile `a` within `ε` on `{0, …, n}` certifies
`approxDegree ε f ≤ D`. -/
public theorem approxDegree_le_of_univariate_approx {n D : ℕ} {f : BooleanFunction n}
    {a : ℕ → Bool} (ha : ∀ x : BitString n, a (weight x) = f x) {ε : ℝ≥0}
    {q : ℝ[X]} (hq_deg : q.natDegree ≤ D)
    (hq_approx : ∀ k ≤ n, |q.eval (k : ℝ) - bitVal ℝ (a k)| ≤ (ε : ℝ)) :
    approxDegree ε f ≤ D := by
  have hmem : (fun x : BitString n => q.eval (weight x : ℝ)) ∈ lowDegree ℝ (Fin n) D :=
    lowDegree_mono hq_deg (eval_weight_mem_lowDegree q)
  refine approxDegree_le_of_mem_lowDegree hmem (fun x => ?_)
  rw [← ha x]
  have hwx : weight x ≤ n := by simpa only [Fintype.card_fin] using weight_le x
  exact hq_approx (weight x) hwx

/-! ### Section 2: Coppersmith–Rivlin Global Bound via Quadratic Integer Nodes -/

/-- The explicit Coppersmith–Rivlin quadratic integer node sequence:
`crNode q j = j` for `j < q` and `⌊j^2 / q⌋` for `j ≥ q`. -/
private def crNode (q j : ℕ) : ℕ :=
  if j < q then j else j * j / q

private theorem crNode_strictMono {q : ℕ} (hq : 1 ≤ q) : StrictMono (crNode q) := by
  intro i j hij
  unfold crNode
  split_ifs with hi hj hj
  · exact hij
  · exact Nat.lt_of_lt_of_le hi <|
      (Nat.le_div_iff_mul_le (by omega)).mpr (Nat.mul_le_mul (by omega) (by omega))
  · omega
  · have hdiv : i * i / q + 1 ≤ j * j / q := by
      rw [← Nat.add_div_right _ (by omega : 0 < q)]
      exact Nat.div_le_div_right (by nlinarith)
    omega

private theorem crNode_le_n {q d n j : ℕ} (hq : 1 ≤ q) (hdn : d ≤ n) (hd2 : d ^ 2 ≤ q * n)
    (hj : j ≤ d) : crNode q j ≤ n := by
  unfold crNode; split_ifs with hlt
  · exact le_trans hj hdn
  · rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; nlinarith

private theorem sub_le_crNode_sub {q i j : ℕ} (hq : 1 ≤ q) (hij : i ≤ j) :
    j - i ≤ crNode q j - crNode q i := by
  induction j, hij using Nat.le_induction with
  | base => simp only [Nat.sub_self, le_refl]
  | succ m hm ih =>
    have hlt : crNode q m < crNode q (m + 1) := crNode_strictMono hq (Nat.lt_succ_self m)
    have hle := (crNode_strictMono hq).monotone hm
    omega

private theorem abs_sub_le_abs_crNode_sub {q i j : ℕ} (hq : 1 ≤ q) :
    |(i : ℝ) - (j : ℝ)| ≤ |(crNode q i : ℝ) - (crNode q j : ℝ)| := by
  wlog hij : i ≤ j generalizing i j
  · rw [abs_sub_comm (i : ℝ), abs_sub_comm (crNode q i : ℝ)]; exact this (le_of_not_ge hij)
  have hmono : crNode q i ≤ crNode q j := (crNode_strictMono hq).monotone hij
  rw [abs_sub_comm (i : ℝ), abs_sub_comm (crNode q i : ℝ),
    abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hij)),
    abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hmono)),
    ← Nat.cast_sub hij, ← Nat.cast_sub hmono]
  exact_mod_cast sub_le_crNode_sub hq hij

private theorem crNode_le_sq_div {q j : ℕ} (hq : 1 ≤ q) (hj : q ≤ j) :
    (crNode q j : ℝ) ≤ (j : ℝ) ^ 2 / (q : ℝ) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  rw [show crNode q j = j * j / q by unfold crNode; split_ifs; all_goals first | rfl | omega,
    le_div_iff₀ hqpos, sq]
  exact_mod_cast Nat.div_mul_le_self (j * j) q

private theorem sq_div_sub_one_lt_crNode {q j : ℕ} (hq : 1 ≤ q) (hj : q ≤ j) :
    (j : ℝ) ^ 2 / (q : ℝ) - 1 < (crNode q j : ℝ) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  rw [show crNode q j = j * j / q by unfold crNode; split_ifs; all_goals first | rfl | omega,
    sub_lt_iff_lt_add, div_lt_iff₀ hqpos, sq]
  have hnat : j * j < (j * j / q + 1) * q := by
    have := Nat.lt_mul_div_succ (j * j) (by omega : 0 < q); linarith
  exact_mod_cast hnat

private theorem crNode_le_mul_sq {q c j : ℕ} (hq : 1 ≤ q) (hc : 1 ≤ c) (hj : j ≤ c * q) :
    (crNode q j : ℝ) ≤ (c : ℝ) ^ 2 * (q : ℝ) := by
  by_cases hlt : j < q
  · rw [show crNode q j = j by unfold crNode; split_ifs; rfl]
    cast_nlinarith
  · refine le_trans (crNode_le_sq_div hq (Nat.le_of_not_lt hlt)) ?_
    rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < q))]
    cast_nlinarith

private theorem prod_Ico_one_eq_factorial (m : ℕ) :
    ∏ j ∈ Ico 1 (m + 1), j = m.factorial := by
  induction m with
  | zero => simp only [Nat.reduceAdd, Ico_self, prod_empty, Nat.factorial_zero]
  | succ k ih => rw [prod_Ico_succ_top (by omega : 1 ≤ k + 1), ih, Nat.factorial_succ, mul_comm]

private theorem prod_Ico_sub_eq_factorial (r m : ℕ) :
    ∏ j ∈ Ico (r + 1) m, (j - r) = (m - 1 - r).factorial := by
  induction m with
  | zero => rw [Ico_eq_empty (by omega), prod_empty]; simp only [Nat.zero_sub, Nat.factorial_zero]
  | succ k ih =>
    by_cases hk : r + 1 ≤ k
    · rw [prod_Ico_succ_top hk, ih, show k + 1 - 1 - r = (k - 1 - r) + 1 by omega,
        show k - r = (k - 1 - r) + 1 by omega, Nat.factorial_succ, mul_comm]
    · rw [Ico_eq_empty (by omega), prod_empty, show k + 1 - 1 - r = 0 by omega, Nat.factorial_zero]

private theorem prod_range_sub_eq_factorial (r : ℕ) :
    ∏ j ∈ range r, (r - j) = r.factorial := by
  induction r with
  | zero => simp only [range_zero, prod_empty, Nat.factorial_zero]
  | succ k ih =>
    rw [prod_range_succ']
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, ih, Nat.factorial_succ, mul_comm]

private theorem prod_abs_sub_range_eq_factorial {m r : ℕ} (hr : r < m) :
    ∏ j ∈ (range m).erase r, |(r : ℝ) - (j : ℝ)| =
      (r.factorial : ℝ) * ((m - 1 - r).factorial : ℝ) := by
  have hsplit : (range m).erase r = range r ∪ Ico (r + 1) m := by
    ext j; simp only [mem_erase, mem_range, mem_union, mem_Ico]; omega
  have hdisj : Disjoint (range r) (Ico (r + 1) m) :=
    disjoint_left.mpr fun j h1 h2 => by rw [mem_range] at h1; rw [mem_Ico] at h2; omega
  rw [hsplit, prod_union hdisj]
  have h1 : ∏ j ∈ range r, |(r : ℝ) - (j : ℝ)| = (r.factorial : ℝ) := by
    rw [prod_congr rfl (fun j hj => by
        have hle : j ≤ r := le_of_lt (mem_range.mp hj)
        rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hle)), ← Nat.cast_sub hle] :
        ∀ j ∈ range r, |(r : ℝ) - (j : ℝ)| = ((r - j : ℕ) : ℝ)),
      ← Nat.cast_prod, prod_range_sub_eq_factorial]
  have h2 : ∏ j ∈ Ico (r + 1) m, |(r : ℝ) - (j : ℝ)| = ((m - 1 - r).factorial : ℝ) := by
    rw [prod_congr rfl (fun j hj => by
        have hle : r ≤ j := by have := (mem_Ico.mp hj).left; omega
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hle)),
          ← Nat.cast_sub hle] :
        ∀ j ∈ Ico (r + 1) m, |(r : ℝ) - (j : ℝ)| = ((j - r : ℕ) : ℝ)),
      ← Nat.cast_prod, prod_Ico_sub_eq_factorial]
  rw [h1, h2]

private theorem factorial_div_mul_le {m r : ℕ} (hr : r < m) :
    (m.factorial : ℝ) ≤ (m : ℝ) * (2 : ℝ) ^ m * ((r.factorial : ℝ) * ((m - 1 - r).factorial : ℝ)) :=
  by
  have hnat : m.factorial ≤ m * 2 ^ m * (r.factorial * (m - 1 - r).factorial) := by
    have hchoose : Nat.choose (m - 1) r * (r.factorial * (m - 1 - r).factorial) =
        (m - 1).factorial := by
      linarith [Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ m - 1)]
    have hpow : Nat.choose (m - 1) r ≤ 2 ^ m :=
      le_trans (Nat.choose_le_two_pow _ _) (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le m 1))
    have hfac : m.factorial = m * (m - 1).factorial := by
      cases m with | zero => omega | succ k => simp only [Nat.factorial_succ, Nat.add_sub_cancel]
    calc m.factorial = m * (Nat.choose (m - 1) r * (r.factorial * (m - 1 - r).factorial)) := by
          rw [hfac, hchoose]
      _ = (m * Nat.choose (m - 1) r) * (r.factorial * (m - 1 - r).factorial) := by ring
      _ ≤ (m * 2 ^ m) * (r.factorial * (m - 1 - r).factorial) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left m hpow)
  exact_mod_cast hnat

private theorem two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]

private theorem two_pow_le_exp (k : ℕ) : (2 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
  simpa only [← Real.exp_natCast_mul, mul_one] using
    pow_le_pow_left₀ (by norm_num) two_le_exp_one k

private theorem pow_le_exp_nat_mul {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    x ^ k ≤ Real.exp ((k : ℝ) * x) := by
  simpa only [← Real.exp_natCast_mul] using
    pow_le_pow_left₀ hx (by linarith [Real.add_one_le_exp x] : x ≤ Real.exp x) k

private theorem cr_case1_head_num {q r : ℕ} {x : ℝ} (hq : 1 ≤ q) (hr : r < 15 * q)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 16 * (q : ℝ)) :
    ∏ j ∈ (range (15 * q)).erase r, |x - (crNode q j : ℝ)| ≤ (15 * ((15 * q : ℕ) : ℝ)) ^ (15 * q) :=
  by
  set m : ℕ := 15 * q
  have hle : ∀ j ∈ (range m).erase r, |x - (crNode q j : ℝ)| ≤ 15 * (m : ℝ) := fun j hj => by
    have hsj := crNode_le_mul_sq hq (by norm_num : 1 ≤ 15)
      (le_of_lt (mem_range.mp (mem_of_mem_erase hj)))
    norm_num at hsj
    have hsq : (225 : ℝ) * (q : ℝ) = 15 * (m : ℝ) := by dsimp only [m]; push_cast; ring
    have h16 : (16 : ℝ) * (q : ℝ) ≤ 15 * (m : ℝ) := by dsimp only [m]; cast_linarith
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) (crNode q j)], by linarith⟩
  refine le_trans (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hle) ?_
  rw [prod_const, card_erase_of_mem (mem_range.mpr hr), card_range]
  exact pow_le_pow_right₀ (by cast_linarith) (Nat.sub_le m 1)

private theorem cr_case1_head_comb {m r : ℕ} (hrm : r < m) :
    (15 * (m : ℝ)) ^ m / ((r.factorial : ℝ) * ((m - 1 - r).factorial : ℝ)) ≤
      (m : ℝ) * Real.exp (6 * (m : ℝ)) := by
  have hstep : (15 * (m : ℝ)) ^ m / ((r.factorial : ℝ) * ((m - 1 - r).factorial : ℝ)) ≤
      (m : ℝ) * (30 : ℝ) ^ m * ((m : ℝ) ^ m / (m.factorial : ℝ)) := by
    rw [div_le_iff₀ (by positivity),
      show (m : ℝ) * (30 : ℝ) ^ m * ((m : ℝ) ^ m / (m.factorial : ℝ)) *
        ((r.factorial : ℝ) * ((m - 1 - r).factorial : ℝ)) =
        ((m : ℝ) * (30 : ℝ) ^ m * (m : ℝ) ^ m) *
          ((r.factorial : ℝ) * ((m - 1 - r).factorial : ℝ)) / (m.factorial : ℝ) by ring,
      le_div_iff₀ (by positivity)]
    have h30 : (15 * (m : ℝ)) ^ m * ((m : ℝ) * (2 : ℝ) ^ m) =
        (m : ℝ) * (30 : ℝ) ^ m * (m : ℝ) ^ m := by
      rw [mul_pow, show (30 : ℝ) = 15 * 2 by norm_num, mul_pow]; ring
    rw [← h30, mul_assoc]
    exact mul_le_mul_of_nonneg_left (factorial_div_mul_le hrm) (by positivity)
  have h30_exp : (30 : ℝ) ≤ Real.exp 5 := by have h := two_pow_le_exp 5; norm_num at h; linarith
  have h30_pow : (30 : ℝ) ^ m ≤ Real.exp (5 * (m : ℝ)) := by
    rw [show Real.exp (5 * (m : ℝ)) = (Real.exp 5) ^ m by rw [← Real.exp_natCast_mul]; ring_nf]
    exact pow_le_pow_left₀ (by norm_num) h30_exp m
  have hmul := mul_le_mul (mul_le_mul_of_nonneg_left h30_pow (Nat.cast_nonneg m))
    (Real.pow_div_factorial_le_exp (m : ℝ) (Nat.cast_nonneg m) m) (by positivity) (by positivity)
  rw [show (m : ℝ) * Real.exp (5 * (m : ℝ)) * Real.exp (m : ℝ) =
      (m : ℝ) * Real.exp (6 * (m : ℝ)) by rw [mul_assoc, ← Real.exp_add]; ring_nf] at hmul
  exact le_trans hstep hmul

private theorem cr_case1_head {q r : ℕ} {x : ℝ} (hq : 1 ≤ q) (hr : r < 10 * q)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 16 * (q : ℝ)) :
    ∏ j ∈ (range (15 * q)).erase r, |x - (crNode q j : ℝ)| / |(crNode q r : ℝ) - (crNode q j : ℝ)|
      ≤ (15 * (q : ℝ)) * Real.exp (90 * (q : ℝ)) := by
  set m : ℕ := 15 * q
  have hrm : r < m := by omega
  have hden : (r.factorial : ℝ) * ((m - 1 - r).factorial : ℝ) ≤
      ∏ j ∈ (range m).erase r, |(crNode q r : ℝ) - (crNode q j : ℝ)| := by
    rw [← prod_abs_sub_range_eq_factorial hrm]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => abs_sub_le_abs_crNode_sub hq)
  rw [prod_div_distrib]
  have hdiv := div_le_div₀ (by positivity) (cr_case1_head_num hq hrm hx0 hx1)
    (by positivity : (0 : ℝ) < (r.factorial : ℝ) * ((m - 1 - r).factorial : ℝ)) hden
  have hrew : (m : ℝ) * Real.exp (6 * (m : ℝ)) = (15 * (q : ℝ)) * Real.exp (90 * (q : ℝ)) := by
    dsimp only [m]; push_cast; ring_nf
  linarith [cr_case1_head_comb hrm]

private theorem cr_case1_tail_factor {q r j : ℕ} {x : ℝ} (hq : 1 ≤ q) (hr : r < 10 * q)
    (hj : 15 * q ≤ j) (hx0 : 0 ≤ x) (hx1 : x ≤ 16 * (q : ℝ)) :
    |x - (crNode q j : ℝ)| / |(crNode q r : ℝ) - (crNode q j : ℝ)| ≤
      Real.exp (200 * (q : ℝ) ^ 2 / (j : ℝ) ^ 2) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hsr : (crNode q r : ℝ) ≤ 100 * (q : ℝ) := by
    have := crNode_le_mul_sq hq (by norm_num : 1 ≤ 10) (le_of_lt hr); norm_num at this; exact this
  have hjpos : (0 : ℝ) < (j : ℝ) := by cast_linarith
  have hsj_lo := sq_div_sub_one_lt_crNode hq (by omega : q ≤ j)
  have hdiv_ge : 225 * (q : ℝ) ≤ (j : ℝ) ^ 2 / (q : ℝ) := by rw [le_div_iff₀ hqpos]; cast_nlinarith
  have hgap_ge : (j : ℝ) ^ 2 / (2 * (q : ℝ)) ≤ (crNode q j : ℝ) - (crNode q r : ℝ) := by
    linarith [show (j : ℝ) ^ 2 / (2 * (q : ℝ)) = (j : ℝ) ^ 2 / (q : ℝ) / 2 by ring]
  have hgap_pos : 0 < (crNode q j : ℝ) - (crNode q r : ℝ) :=
    lt_of_lt_of_le (by positivity) hgap_ge
  have hnum_le : |x - (crNode q j : ℝ)| ≤ (crNode q j : ℝ) := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  rw [abs_sub_comm (crNode q r : ℝ), abs_of_pos hgap_pos]
  have hrat : (crNode q j : ℝ) / ((crNode q j : ℝ) - (crNode q r : ℝ)) =
      1 + (crNode q r : ℝ) / ((crNode q j : ℝ) - (crNode q r : ℝ)) := by
    field_simp [ne_of_gt hgap_pos]; ring
  have hfrac : (crNode q r : ℝ) / ((crNode q j : ℝ) - (crNode q r : ℝ)) ≤
      200 * (q : ℝ) ^ 2 / (j : ℝ) ^ 2 := by
    rw [show 200 * (q : ℝ) ^ 2 / (j : ℝ) ^ 2 = (100 * (q : ℝ)) / ((j : ℝ) ^ 2 / (2 * (q : ℝ))) by
      field_simp [ne_of_gt hqpos]; ring]
    exact div_le_div₀ (by positivity) hsr (by positivity) hgap_ge
  linarith [div_le_div_of_nonneg_right hnum_le (le_of_lt hgap_pos),
    Real.add_one_le_exp (200 * (q : ℝ) ^ 2 / (j : ℝ) ^ 2)]

private theorem cr_case1_tail {q d r : ℕ} {x : ℝ} (hq : 1 ≤ q) (hdq : 15 * q ≤ d)
    (hr : r < 10 * q) (hx0 : 0 ≤ x) (hx1 : x ≤ 16 * (q : ℝ)) :
    ∏ j ∈ Ico (15 * q) (d + 1),
        |x - (crNode q j : ℝ)| / |(crNode q r : ℝ) - (crNode q j : ℝ)| ≤
      Real.exp (15 * (q : ℝ)) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  refine le_trans (Finset.prod_le_prod₀ (fun _ _ => by positivity)
    (fun j hj => cr_case1_tail_factor hq hr (mem_Ico.mp hj).left hx0 hx1)) ?_
  rw [← Real.exp_sum]; refine Real.exp_le_exp.mpr ?_
  rw [show ∑ j ∈ Ico (15 * q) (d + 1), 200 * (q : ℝ) ^ 2 / (j : ℝ) ^ 2 =
      200 * (q : ℝ) ^ 2 * ∑ j ∈ Ico (15 * q) (d + 1), (1 : ℝ) / (j : ℝ) ^ 2 by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring]
  have hinv := le_trans (sum_Ico_inv_sq_le (a := 15 * q) (b := d + 1) (by omega) (by omega))
    (one_div_le_one_div_of_le (by positivity) (by cast_linarith :
      14 * (q : ℝ) ≤ ((15 * q : ℕ) : ℝ) - 1))
  have htot : 200 * (q : ℝ) ^ 2 * (1 / (14 * (q : ℝ))) ≤ 15 * (q : ℝ) := by
    rw [show 200 * (q : ℝ) ^ 2 * (1 / (14 * (q : ℝ))) = (100 / 7 : ℝ) * (q : ℝ) by
      field_simp [ne_of_gt hqpos]; ring]; linarith
  exact le_trans (mul_le_mul_of_nonneg_left hinv (by positivity)) htot

private theorem cr_case1_term {q d r : ℕ} {x : ℝ} (hq : 1 ≤ q) (hdq : 15 * q ≤ d)
    (hr : r < 10 * q) (hx0 : 0 ≤ x) (hx1 : x ≤ 16 * (q : ℝ)) :
    |(Lagrange.basis (range (d + 1)) (fun j => (crNode q j : ℝ)) r).eval x| ≤
      (15 * (q : ℝ)) * Real.exp (105 * (q : ℝ)) := by
  rw [Lagrange.eval_basis, abs_prod]
  have hsplit : (range (d + 1)).erase r = (range (15 * q)).erase r ∪ Ico (15 * q) (d + 1) := by
    ext j; simp only [mem_erase, mem_range, mem_union, mem_Ico]; omega
  have hdisj : Disjoint ((range (15 * q)).erase r) (Ico (15 * q) (d + 1)) :=
    disjoint_left.mpr fun j h1 h2 => by
      have := mem_range.mp (mem_of_mem_erase h1); have := (mem_Ico.mp h2).left; omega
  rw [hsplit, prod_union hdisj,
    prod_congr rfl (fun _ _ => abs_div _ _), prod_congr rfl (fun _ _ => abs_div _ _)]
  have hmul := mul_le_mul (cr_case1_head hq hr hx0 hx1) (cr_case1_tail hq hdq hr hx0 hx1)
    (prod_nonneg fun _ _ => by positivity) (by positivity)
  rwa [mul_assoc, ← Real.exp_add, show 90 * (q : ℝ) + 15 * (q : ℝ) = 105 * (q : ℝ) by ring] at hmul

private theorem mul_pow_le_exp_of_le_256 {q k : ℕ} {c : ℝ} (hq : 1 ≤ q)
    (hc : c ≤ 256) : c * (q : ℝ) ^ k ≤ Real.exp (((8 + k : ℕ) : ℝ) * (q : ℝ)) := by
  have h8 : c ≤ Real.exp (8 * (q : ℝ)) :=
    hc.trans ((by norm_num : (256 : ℝ) ≤ (2 : ℝ) ^ 8).trans
      ((two_pow_le_exp 8).trans (Real.exp_le_exp.mpr (by cast_linarith))))
  have hqk : (q : ℝ) ^ k ≤ Real.exp ((k : ℝ) * (q : ℝ)) :=
    pow_le_exp_nat_mul (Nat.cast_nonneg q) k
  have hm := mul_le_mul h8 hqk (by positivity) (Real.exp_pos _).le
  rwa [← Real.exp_add, show 8 * (q : ℝ) + (k : ℝ) * (q : ℝ) = ((8 + k : ℕ) : ℝ) * (q : ℝ) by
    push_cast; ring] at hm

private theorem cr_case1_sum {q d : ℕ} {x : ℝ} (hq : 1 ≤ q) (hdq : 15 * q ≤ d)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 16 * (q : ℝ)) :
    ∑ r ∈ range (10 * q),
        |(Lagrange.basis (range (d + 1)) (fun j => (crNode q j : ℝ)) r).eval x| ≤
      Real.exp (115 * (q : ℝ)) := by
  have hsum := sum_le_sum fun r hr => cr_case1_term hq hdq (mem_range.mp hr) hx0 hx1
  rw [sum_const, card_range, nsmul_eq_mul, show ((10 * q : ℕ) : ℝ) *
      ((15 * (q : ℝ)) * Real.exp (105 * (q : ℝ))) =
      (150 * (q : ℝ) ^ 2) * Real.exp (105 * (q : ℝ)) by push_cast; ring] at hsum
  have hm : (150 : ℝ) * (q : ℝ) ^ 2 ≤ Real.exp (10 * (q : ℝ)) := by
    simpa only [Nat.reduceAdd, Nat.cast_ofNat] using
      mul_pow_le_exp_of_le_256 (k := 2) (c := 150) hq (by norm_num)
  have htot := mul_le_mul_of_nonneg_right hm (le_of_lt (Real.exp_pos (105 * (q : ℝ))))
  rw [← Real.exp_add, show 10 * (q : ℝ) + 105 * (q : ℝ) = 115 * (q : ℝ) by ring] at htot
  exact le_trans hsum htot

private theorem factorial_sq_le_sub_mul_add {d r : ℕ} (hrd : r ≤ d) :
    d.factorial * d.factorial ≤ (d - r).factorial * (d + r).factorial := by
  induction r with
  | zero => simp only [Nat.sub_zero, Nat.add_zero, le_refl]
  | succ k ih =>
    have hsub : (d - k).factorial = (d - k) * (d - (k + 1)).factorial := by
      rw [show d - k = (d - (k + 1)) + 1 by omega, Nat.factorial_succ]
    have hadd : (d + (k + 1)).factorial = (d + k + 1) * (d + k).factorial := by
      rw [show d + (k + 1) = (d + k) + 1 by omega, Nat.factorial_succ]
    refine le_trans (ih (by omega)) ?_
    rw [hsub, hadd]
    calc (d - k) * (d - (k + 1)).factorial * (d + k).factorial
        = (d - k) * ((d - (k + 1)).factorial * (d + k).factorial) := by ring
      _ ≤ (d + k + 1) * ((d - (k + 1)).factorial * (d + k).factorial) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (d - (k + 1)).factorial * ((d + k + 1) * (d + k).factorial) := by ring

private theorem prod_Ico_add_shift (a b r : ℕ) :
    ∏ j ∈ Ico a b, ((j : ℝ) + (r : ℝ)) = ∏ k ∈ Ico (a + r) (b + r), (k : ℝ) :=
  prod_bij (fun j _ => j + r) (fun j hj => by rw [mem_Ico] at hj ⊢; omega)
    (fun _ _ _ _ h => by omega)
    (fun k hk => ⟨k - r, mem_Ico.mpr ⟨by rw [mem_Ico] at hk; omega, by rw [mem_Ico] at hk; omega⟩,
      by rw [mem_Ico] at hk; omega⟩)
    (fun _ _ => by push_cast; ring)

private theorem prod_Ico_add_eq_factorial {d r : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ d) :
    (r.factorial : ℝ) * (2 * (r : ℝ)) *
      (∏ j ∈ Ico 1 r, ((r : ℝ) + (j : ℝ))) *
      (∏ j ∈ Ico (r + 1) (d + 1), ((j : ℝ) + (r : ℝ))) = ((d + r).factorial : ℝ) := by
  have h1 : ∏ j ∈ Ico 1 r, ((r : ℝ) + (j : ℝ)) = ∏ k ∈ Ico (r + 1) (2 * r), (k : ℝ) := by
    rw [prod_congr rfl fun _ _ => add_comm _ _, prod_Ico_add_shift, add_comm 1 r, two_mul]
  have h2 : ∏ j ∈ Ico (r + 1) (d + 1), ((j : ℝ) + (r : ℝ)) =
      ∏ k ∈ Ico (2 * r + 1) (d + r + 1), (k : ℝ) := by
    rw [prod_Ico_add_shift, show r + 1 + r = 2 * r + 1 by omega,
      show d + 1 + r = d + r + 1 by omega]
  rw [h1, h2, show (r.factorial : ℝ) = ∏ k ∈ Ico 1 (r + 1), (k : ℝ) by
      rw [← Nat.cast_prod, prod_Ico_one_eq_factorial],
    show (∏ k ∈ Ico 1 (r + 1), (k : ℝ)) * (2 * (r : ℝ)) *
        (∏ k ∈ Ico (r + 1) (2 * r), (k : ℝ)) =
        (∏ k ∈ Ico 1 (r + 1), (k : ℝ)) * (∏ k ∈ Ico (r + 1) (2 * r), (k : ℝ)) *
          (2 * (r : ℝ)) by ring,
    prod_Ico_consecutive (fun k => (k : ℝ)) (by omega) (by omega),
    show (∏ k ∈ Ico 1 (2 * r), (k : ℝ)) * (2 * (r : ℝ)) = ∏ k ∈ Ico 1 (2 * r + 1), (k : ℝ) by
      rw [prod_Ico_succ_top (by omega)]; push_cast; ring,
    prod_Ico_consecutive (fun k => (k : ℝ)) (by omega) (by omega),
    ← Nat.cast_prod, prod_Ico_one_eq_factorial]

private theorem prod_abs_sq_sub_eq_factorial {d r : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ d) :
    2 * (r : ℝ) ^ 2 * ∏ j ∈ (Ico 1 (d + 1)).erase r, |(r : ℝ) ^ 2 - (j : ℝ) ^ 2| =
      ((d - r).factorial : ℝ) * ((d + r).factorial : ℝ) := by
  have hsplit : (Ico 1 (d + 1)).erase r = Ico 1 r ∪ Ico (r + 1) (d + 1) := by
    ext j; simp only [mem_erase, mem_Ico, mem_union]; omega
  have hdisj : Disjoint (Ico 1 r) (Ico (r + 1) (d + 1)) :=
    disjoint_left.mpr fun j h1 h2 => by rw [mem_Ico] at h1 h2; omega
  have hA : ∏ j ∈ Ico 1 r, |(r : ℝ) ^ 2 - (j : ℝ) ^ 2| =
      (∏ j ∈ Ico 1 r, ((r : ℝ) - (j : ℝ))) * ∏ j ∈ Ico 1 r, ((r : ℝ) + (j : ℝ)) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun j hj => by
      have hjr : j < r := (mem_Ico.mp hj).right
      rw [show (r : ℝ) ^ 2 - (j : ℝ) ^ 2 = ((r : ℝ) - (j : ℝ)) * ((r : ℝ) + (j : ℝ)) by ring,
        abs_of_nonneg (mul_nonneg (by cast_linarith) (by positivity))]
  have hB : ∏ j ∈ Ico (r + 1) (d + 1), |(r : ℝ) ^ 2 - (j : ℝ) ^ 2| =
      (∏ j ∈ Ico (r + 1) (d + 1), ((j : ℝ) - (r : ℝ))) *
        ∏ j ∈ Ico (r + 1) (d + 1), ((j : ℝ) + (r : ℝ)) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun j hj => by
      have hrj : r + 1 ≤ j := (mem_Ico.mp hj).left
      rw [abs_sub_comm, show (j : ℝ) ^ 2 - (r : ℝ) ^ 2 = ((j : ℝ) - (r : ℝ)) * ((j : ℝ) + (r : ℝ))
        by ring, abs_of_nonneg (mul_nonneg (by cast_linarith) (by positivity))]
  have hp1 : (r : ℝ) * ∏ j ∈ Ico 1 r, ((r : ℝ) - (j : ℝ)) = (r.factorial : ℝ) := by
    have hins : insert 0 (Ico 1 r) = range r := by
      ext j; simp only [mem_insert, mem_Ico, mem_range]; omega
    have h0 : (0 : ℕ) ∉ Ico 1 r := by simp only [mem_Ico]; omega
    rw [show (r : ℝ) * ∏ j ∈ Ico 1 r, ((r : ℝ) - (j : ℝ)) =
        ∏ j ∈ insert 0 (Ico 1 r), ((r : ℝ) - (j : ℝ)) by
          rw [prod_insert h0, Nat.cast_zero, sub_zero],
      hins, prod_congr rfl fun j hj => (Nat.cast_sub (le_of_lt (mem_range.mp hj))).symm,
      ← Nat.cast_prod, prod_range_sub_eq_factorial]
  have hp2 : ∏ j ∈ Ico (r + 1) (d + 1), ((j : ℝ) - (r : ℝ)) = ((d - r).factorial : ℝ) := by
    rw [prod_congr rfl fun j hj => (Nat.cast_sub (by have := (mem_Ico.mp hj).left; omega)).symm,
      ← Nat.cast_prod, prod_Ico_sub_eq_factorial, Nat.add_sub_cancel]
  rw [hsplit, prod_union hdisj, hA, hB, ← prod_Ico_add_eq_factorial hr1 hrd, ← hp1, ← hp2]; ring

private theorem prod_sq_div_abs_sq_sub_le_two {d r : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ d) :
    ∏ j ∈ (Ico 1 (d + 1)).erase r, (j : ℝ) ^ 2 / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2| ≤ 2 := by
  have hnum : (r : ℝ) ^ 2 * ∏ j ∈ (Ico 1 (d + 1)).erase r, (j : ℝ) ^ 2 = (d.factorial : ℝ) ^ 2 := by
    rw [mul_prod_erase (Ico 1 (d + 1)) (fun j => (j : ℝ) ^ 2) (mem_Ico.mpr ⟨hr1, by omega⟩),
      prod_pow, ← Nat.cast_prod, prod_Ico_one_eq_factorial]
  have hden := prod_abs_sq_sub_eq_factorial hr1 hrd
  have hfac_le : (d.factorial : ℝ) ^ 2 ≤ ((d - r).factorial : ℝ) * ((d + r).factorial : ℝ) := by
    rw [sq]; exact_mod_cast factorial_sq_le_sub_mul_add hrd
  have hr2pos : (0 : ℝ) < (r : ℝ) ^ 2 := by
    have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    positivity
  have hden_pos : (0 : ℝ) < ∏ j ∈ (Ico 1 (d + 1)).erase r, |(r : ℝ) ^ 2 - (j : ℝ) ^ 2| :=
    prod_pos fun j hj => abs_pos.mpr fun heq => by
      have hne := ne_of_mem_erase hj
      have hnat : r * r = j * j := by
        exact_mod_cast (by linarith [sub_eq_zero.mp heq, sq (r : ℝ), sq (j : ℝ)] :
          (r : ℝ) * (r : ℝ) = (j : ℝ) * (j : ℝ))
      rcases lt_or_gt_of_ne hne with _ | _ <;> nlinarith
  rw [prod_div_distrib, div_le_iff₀ hden_pos]; nlinarith

private theorem sum_inv_abs_sq_sub_hi {d r : ℕ} (hr : 2 ≤ r) :
    ∑ j ∈ Ico (2 * r + 1) (max (2 * r + 1) (d + 1)),
        (1 : ℝ) / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2| ≤ 1 / 2 := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hterm : ∀ j ∈ Ico (2 * r + 1) (max (2 * r + 1) (d + 1)),
      (1 : ℝ) / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2| ≤ 2 * ((1 : ℝ) / (j : ℝ) ^ 2) := by
    intro j hj
    have hj2r : 2 * r + 1 ≤ j := (mem_Ico.mp hj).left
    rw [show 2 * ((1 : ℝ) / (j : ℝ) ^ 2) = 1 / ((j : ℝ) ^ 2 / 2) by ring]
    refine one_div_le_one_div_of_le (by cast_nlinarith) ?_
    rw [abs_sub_comm, abs_of_nonneg (by cast_nlinarith)]
    cast_nlinarith
  calc ∑ j ∈ Ico (2 * r + 1) (max (2 * r + 1) (d + 1)), (1 : ℝ) / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2|
      ≤ 2 * ∑ j ∈ Ico (2 * r + 1) (max (2 * r + 1) (d + 1)), (1 : ℝ) / (j : ℝ) ^ 2 := by
        rw [mul_sum]; exact sum_le_sum hterm
    _ ≤ 2 * (1 / (((2 * r + 1 : ℕ) : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left (sum_Ico_inv_sq_le (by omega) (le_max_left _ _)) (by norm_num)
    _ = 1 / (r : ℝ) := by push_cast; field_simp [ne_of_gt hrpos]; ring
    _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr)

private theorem sum_inv_abs_sq_sub_le_two {d r : ℕ} (hr : 2 ≤ r) :
    ∑ j ∈ (Ico 1 (d + 1)).erase r, (1 : ℝ) / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2| ≤ 2 := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hsub : (Ico 1 (d + 1)).erase r ⊆
      Ico 1 r ∪ (Ico (r + 1) (2 * r + 1) ∪ Ico (2 * r + 1) (max (2 * r + 1) (d + 1))) :=
    fun j hj => by simp only [mem_erase, mem_Ico, mem_union] at hj ⊢; omega
  have hle_sup := sum_le_sum_of_subset_of_nonneg
    (f := fun j : ℕ => (1 : ℝ) / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2|) hsub (fun _ _ _ => by positivity)
  have hd1 : Disjoint (Ico 1 r)
      (Ico (r + 1) (2 * r + 1) ∪ Ico (2 * r + 1) (max (2 * r + 1) (d + 1))) :=
    disjoint_left.mpr fun j h1 h2 => by simp only [mem_Ico, mem_union] at h1 h2; omega
  have hd2 : Disjoint (Ico (r + 1) (2 * r + 1)) (Ico (2 * r + 1) (max (2 * r + 1) (d + 1))) :=
    disjoint_left.mpr fun j h1 h2 => by simp only [mem_Ico] at h1 h2; omega
  rw [sum_union hd1, sum_union hd2] at hle_sup
  have hs1 : ∑ j ∈ Ico 1 r, (1 : ℝ) / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2| ≤ 1 := by
    calc ∑ j ∈ Ico 1 r, (1 : ℝ) / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2|
        ≤ ∑ _j ∈ Ico 1 r, (1 / (r : ℝ)) := sum_le_sum fun j hj => by
          have hj1 : 1 ≤ j := (mem_Ico.mp hj).left
          have hjr : j < r := (mem_Ico.mp hj).right
          refine one_div_le_one_div_of_le hrpos ?_
          rw [abs_of_nonneg (by cast_nlinarith)]
          cast_nlinarith
      _ = ((r - 1 : ℕ) : ℝ) / (r : ℝ) := by rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one_div]
      _ ≤ 1 := (div_le_one hrpos).mpr (by exact_mod_cast Nat.sub_le r 1)
  have hs2 : ∑ j ∈ Ico (r + 1) (2 * r + 1), (1 : ℝ) / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2| ≤ 1 / 2 := by
    calc ∑ j ∈ Ico (r + 1) (2 * r + 1), (1 : ℝ) / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2|
        ≤ ∑ _j ∈ Ico (r + 1) (2 * r + 1), (1 / (2 * (r : ℝ))) := sum_le_sum fun j hj => by
          have hrj : r + 1 ≤ j := (mem_Ico.mp hj).left
          refine one_div_le_one_div_of_le (by positivity) ?_
          rw [abs_sub_comm, abs_of_nonneg (by cast_nlinarith)]
          cast_nlinarith
      _ = (r : ℝ) * (1 / (2 * (r : ℝ))) := by
          rw [sum_const, Nat.card_Ico, show 2 * r + 1 - (r + 1) = r by omega, nsmul_eq_mul]
      _ = 1 / 2 := by field_simp [ne_of_gt hrpos]
  linarith [sum_inv_abs_sq_sub_hi (d := d) hr]

private theorem cr_case2_round_factor {q r j : ℕ} (hq : 1 ≤ q) (hr : 10 * q ≤ r)
    (hj5 : 5 * q ≤ j) (hne : j ≠ r) :
    (|(r : ℝ) ^ 2 - (j : ℝ) ^ 2| / (q : ℝ)) / |(crNode q r : ℝ) - (crNode q j : ℝ)| ≤
      Real.exp (2 * (q : ℝ) / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2|) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hsq_ge : 15 * (q : ℝ) ≤ |(r : ℝ) ^ 2 - (j : ℝ) ^ 2| := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [abs_of_nonneg (by cast_nlinarith)]
      cast_nlinarith
    · rw [abs_sub_comm, abs_of_nonneg (by cast_nlinarith)]
      cast_nlinarith
  have hdiff_ge : |(r : ℝ) ^ 2 - (j : ℝ) ^ 2| / (q : ℝ) - 1 <
      |(crNode q r : ℝ) - (crNode q j : ℝ)| := by
    have hsr_lo := sq_div_sub_one_lt_crNode hq (by omega : q ≤ r)
    have hsr_hi := crNode_le_sq_div hq (by omega : q ≤ r)
    have hsj_lo := sq_div_sub_one_lt_crNode hq (by omega : q ≤ j)
    have hsj_hi := crNode_le_sq_div hq (by omega : q ≤ j)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmono : crNode q j ≤ crNode q r := (crNode_strictMono hq).monotone (le_of_lt hlt)
      rw [abs_of_nonneg (by cast_nlinarith), abs_of_nonneg (by cast_linarith), sub_div]
      linarith
    · have hmono : crNode q r ≤ crNode q j := (crNode_strictMono hq).monotone (le_of_lt hgt)
      rw [abs_sub_comm ((r : ℝ) ^ 2), abs_sub_comm (crNode q r : ℝ),
        abs_of_nonneg (by cast_nlinarith), abs_of_nonneg (by cast_linarith), sub_div]
      linarith
  set D : ℝ := |(r : ℝ) ^ 2 - (j : ℝ) ^ 2| / (q : ℝ)
  have hD15 : 15 ≤ D := by dsimp only [D]; rw [le_div_iff₀ hqpos]; linarith
  have h1 : D / |(crNode q r : ℝ) - (crNode q j : ℝ)| ≤ D / (D - 1) :=
    div_le_div_of_nonneg_left (by linarith) (by linarith) (le_of_lt hdiff_ge)
  have h2 : D / (D - 1) = 1 + 1 / (D - 1) := by field_simp [show D - 1 ≠ 0 by linarith]; ring
  have h3 : 1 / (D - 1) ≤ 2 / D := by
    rw [show (2 : ℝ) / D = 1 / (D / 2) by ring]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have hD2 : 2 / D = 2 * (q : ℝ) / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2| := by
    dsimp only [D]; field_simp [ne_of_gt hqpos]
  linarith [Real.add_one_le_exp (2 * (q : ℝ) / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2|)]

private theorem cr_case2_round_prod {q d r : ℕ} (hq : 1 ≤ q) (hr : 10 * q ≤ r) :
    ∏ j ∈ (Ico (5 * q) (d + 1)).erase r,
        (|(r : ℝ) ^ 2 - (j : ℝ) ^ 2| / (q : ℝ)) / |(crNode q r : ℝ) - (crNode q j : ℝ)| ≤
      Real.exp (4 * (q : ℝ)) := by
  calc ∏ j ∈ (Ico (5 * q) (d + 1)).erase r,
          (|(r : ℝ) ^ 2 - (j : ℝ) ^ 2| / (q : ℝ)) / |(crNode q r : ℝ) - (crNode q j : ℝ)|
      ≤ ∏ j ∈ (Ico (5 * q) (d + 1)).erase r,
          Real.exp (2 * (q : ℝ) / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2|) :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j hj =>
          cr_case2_round_factor hq hr (mem_Ico.mp (mem_of_mem_erase hj)).left (ne_of_mem_erase hj)
    _ = Real.exp (∑ j ∈ (Ico (5 * q) (d + 1)).erase r,
          2 * (q : ℝ) / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2|) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (4 * (q : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hsub : (Ico (5 * q) (d + 1)).erase r ⊆ (Ico 1 (d + 1)).erase r :=
        fun j hj => by simp only [mem_erase, mem_Ico] at hj ⊢; omega
      have hsum : ∑ j ∈ (Ico (5 * q) (d + 1)).erase r,
          2 * (q : ℝ) / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2| ≤
          2 * (q : ℝ) * ∑ j ∈ (Ico 1 (d + 1)).erase r, (1 : ℝ) / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2| := by
        rw [mul_sum, sum_congr rfl (fun _ _ => by ring :
          ∀ j ∈ (Ico (5 * q) (d + 1)).erase r,
            2 * (q : ℝ) / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2| =
              2 * (q : ℝ) * ((1 : ℝ) / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2|))]
        exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      nlinarith [sum_inv_abs_sq_sub_le_two (d := d) (r := r) (by omega)]

private theorem cr_case2_head_prod {q : ℕ} (hq : 1 ≤ q) :
    ∏ j ∈ Ico 1 (5 * q), (50 * (q : ℝ) ^ 2 / (j : ℝ) ^ 2) ≤
      25 * (q : ℝ) ^ 2 * Real.exp (15 * (q : ℝ)) := by
  set m : ℕ := 5 * q
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hprod_j : ∏ j ∈ Ico 1 m, (j : ℝ) = ((m - 1).factorial : ℝ) := by
    rw [← Nat.cast_prod, show Ico 1 m = Ico 1 ((m - 1) + 1) by congr 1; omega,
      prod_Ico_one_eq_factorial]
  have hfac : (m : ℝ) * ((m - 1).factorial : ℝ) = (m.factorial : ℝ) := by
    rw [← Nat.cast_mul]; congr 1
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [hk, Nat.succ_eq_add_one, Nat.factorial_succ, Nat.add_sub_cancel]
  rw [prod_div_distrib, prod_const, Nat.card_Ico, prod_pow, hprod_j]
  have hrew : (50 * (q : ℝ) ^ 2) ^ m / ((m - 1).factorial : ℝ) ^ 2 =
      (m : ℝ) ^ 2 * (2 : ℝ) ^ m * ((m : ℝ) ^ m / (m.factorial : ℝ)) ^ 2 := by
    have h50 : 50 * (q : ℝ) ^ 2 = 2 * (m : ℝ) ^ 2 := by dsimp only [m]; push_cast; ring
    have hpow2 : ((m : ℝ) ^ 2) ^ m = ((m : ℝ) ^ m) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
    rw [h50, mul_pow, hpow2, ← hfac]
    field_simp [show ((m - 1).factorial : ℝ) ≠ 0 by positivity, show (m : ℝ) ≠ 0 by positivity]
  have hexp_sq : ((m : ℝ) ^ m / (m.factorial : ℝ)) ^ 2 ≤ Real.exp (2 * (m : ℝ)) := by
    simpa only [← Real.exp_natCast_mul, Nat.cast_ofNat] using
      pow_le_pow_left₀ (by positivity) (Real.pow_div_factorial_le_exp (m : ℝ) (by positivity) m) 2
  calc (50 * (q : ℝ) ^ 2) ^ (m - 1) / ((m - 1).factorial : ℝ) ^ 2
      ≤ (50 * (q : ℝ) ^ 2) ^ m / ((m - 1).factorial : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right
          (pow_le_pow_right₀ (by nlinarith) (Nat.sub_le m 1)) (by positivity)
    _ = (m : ℝ) ^ 2 * (2 : ℝ) ^ m * ((m : ℝ) ^ m / (m.factorial : ℝ)) ^ 2 := hrew
    _ ≤ (m : ℝ) ^ 2 * Real.exp (m : ℝ) * Real.exp (2 * (m : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (two_pow_le_exp m) (by positivity)) hexp_sq
        (by positivity) (by positivity)
    _ = 25 * (q : ℝ) ^ 2 * Real.exp (15 * (q : ℝ)) := by
      rw [mul_assoc, ← Real.exp_add]; dsimp only [m]; push_cast; ring_nf

private theorem half_sq_div_le_crNode_sub {q r : ℕ} {b : ℝ} (hq : 1 ≤ q) (hr : 10 * q ≤ r)
    (hb : b ≤ 25 * (q : ℝ)) : (r : ℝ) ^ 2 / (2 * (q : ℝ)) ≤ (crNode q r : ℝ) - b := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hsr_lo := sq_div_sub_one_lt_crNode hq (by omega : q ≤ r)
  have h1 : 50 * (q : ℝ) ≤ (r : ℝ) ^ 2 / (2 * (q : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    cast_nlinarith
  have h2 : (r : ℝ) ^ 2 / (q : ℝ) = 2 * ((r : ℝ) ^ 2 / (2 * (q : ℝ))) := by ring
  cast_linarith

private theorem cr_case2_factor_zero {q r : ℕ} {x : ℝ} (hq : 1 ≤ q) (hr : 10 * q ≤ r)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 16 * (q : ℝ)) :
    |(x - (crNode q 0 : ℝ)) / ((crNode q r : ℝ) - (crNode q 0 : ℝ))| ≤
      32 * (q : ℝ) ^ 2 / (r : ℝ) ^ 2 := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hrpos : (0 : ℝ) < (r : ℝ) := by cast_linarith
  rw [show crNode q 0 = 0 by unfold crNode; split_ifs; all_goals first | rfl | omega,
    Nat.cast_zero, sub_zero, sub_zero, abs_div, abs_of_nonneg hx0]
  have hsr_ge : (r : ℝ) ^ 2 / (2 * (q : ℝ)) ≤ (crNode q r : ℝ) := by
    simpa only [sub_zero] using half_sq_div_le_crNode_sub hq hr (b := 0) (by positivity)
  rw [abs_of_pos (lt_of_lt_of_le (by positivity) hsr_ge)]
  calc x / (crNode q r : ℝ) ≤ (16 * (q : ℝ)) / ((r : ℝ) ^ 2 / (2 * (q : ℝ))) :=
        div_le_div₀ (by positivity) hx1 (by positivity) hsr_ge
    _ = 32 * (q : ℝ) ^ 2 / (r : ℝ) ^ 2 := by field_simp [ne_of_gt hqpos]; ring

private theorem cr_case2_prod_mid {q r : ℕ} {x : ℝ} (hq : 1 ≤ q) (hr : 10 * q ≤ r)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 16 * (q : ℝ)) :
    ∏ j ∈ Ico 1 (5 * q),
        |(x - (crNode q j : ℝ)) / ((crNode q r : ℝ) - (crNode q j : ℝ))| ≤
      ∏ j ∈ Ico 1 (5 * q),
        ((50 * (q : ℝ) ^ 2 / (j : ℝ) ^ 2) * ((j : ℝ) ^ 2 / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2|)) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hrpos : (0 : ℝ) < (r : ℝ) := by cast_linarith
  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j hj => ?_
  have hj1 : 1 ≤ j := (mem_Ico.mp hj).left
  have hj5 : j ≤ 5 * q := le_of_lt (mem_Ico.mp hj).right
  have hsj : (crNode q j : ℝ) ≤ 25 * (q : ℝ) := by
    have := crNode_le_mul_sq hq (by norm_num : 1 ≤ 5) hj5; norm_num at this; exact this
  have hnum : |x - (crNode q j : ℝ)| ≤ 25 * (q : ℝ) :=
    abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) (crNode q j)], by linarith⟩
  have hgap : (r : ℝ) ^ 2 / (2 * (q : ℝ)) ≤ (crNode q r : ℝ) - (crNode q j : ℝ) :=
    half_sq_div_le_crNode_sub hq hr hsj
  have hpos_sub : 0 < (r : ℝ) ^ 2 - (j : ℝ) ^ 2 := by cast_nlinarith
  rw [abs_div, abs_of_pos (lt_of_lt_of_le (by positivity) hgap), abs_of_pos hpos_sub,
    show (50 * (q : ℝ) ^ 2 / (j : ℝ) ^ 2) * ((j : ℝ) ^ 2 / ((r : ℝ) ^ 2 - (j : ℝ) ^ 2)) =
      50 * (q : ℝ) ^ 2 / ((r : ℝ) ^ 2 - (j : ℝ) ^ 2) by
      field_simp [show (j : ℝ) ≠ 0 by cast_linarith]]
  calc |x - (crNode q j : ℝ)| / ((crNode q r : ℝ) - (crNode q j : ℝ))
      ≤ (25 * (q : ℝ)) / ((r : ℝ) ^ 2 / (2 * (q : ℝ))) :=
        div_le_div₀ (by positivity) hnum (by positivity) hgap
    _ = 50 * (q : ℝ) ^ 2 / (r : ℝ) ^ 2 := by field_simp [ne_of_gt hqpos]; ring
    _ ≤ 50 * (q : ℝ) ^ 2 / ((r : ℝ) ^ 2 - (j : ℝ) ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) hpos_sub (by nlinarith)

private theorem cr_case2_prod_tail {q d r : ℕ} {x : ℝ} (hq : 1 ≤ q)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 16 * (q : ℝ)) :
    ∏ j ∈ (Ico (5 * q) (d + 1)).erase r,
        |(x - (crNode q j : ℝ)) / ((crNode q r : ℝ) - (crNode q j : ℝ))| ≤
      (∏ j ∈ (Ico (5 * q) (d + 1)).erase r, (j : ℝ) ^ 2 / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2|) *
        (∏ j ∈ (Ico (5 * q) (d + 1)).erase r,
          (|(r : ℝ) ^ 2 - (j : ℝ) ^ 2| / (q : ℝ)) / |(crNode q r : ℝ) - (crNode q j : ℝ)|) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  rw [← prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j hj => ?_
  have hj5 : 5 * q ≤ j := (mem_Ico.mp (mem_of_mem_erase hj)).left
  have hsj_lo := sq_div_sub_one_lt_crNode hq (by omega : q ≤ j)
  have hsj_hi := crNode_le_sq_div hq (by omega : q ≤ j)
  have hdiv25 : 25 * (q : ℝ) ≤ (j : ℝ) ^ 2 / (q : ℝ) := by
    rw [le_div_iff₀ hqpos]
    cast_nlinarith
  have hnum : |x - (crNode q j : ℝ)| ≤ (j : ℝ) ^ 2 / (q : ℝ) := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  have hne_sq : |(r : ℝ) ^ 2 - (j : ℝ) ^ 2| ≠ 0 := fun h0 => by
    have hne := ne_of_mem_erase hj
    have hnat : r * r = j * j := by
      exact_mod_cast (by linarith [sub_eq_zero.mp (abs_eq_zero.mp h0), sq (r : ℝ), sq (j : ℝ)] :
        (r : ℝ) * (r : ℝ) = (j : ℝ) * (j : ℝ))
    rcases lt_or_gt_of_ne hne with _ | _ <;> nlinarith
  rw [abs_div, show (j : ℝ) ^ 2 / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2| *
      (|(r : ℝ) ^ 2 - (j : ℝ) ^ 2| / (q : ℝ) / |(crNode q r : ℝ) - (crNode q j : ℝ)|) =
      ((j : ℝ) ^ 2 / (q : ℝ)) / |(crNode q r : ℝ) - (crNode q j : ℝ)| by
    field_simp [hne_sq, ne_of_gt hqpos]]
  exact div_le_div_of_nonneg_right hnum (abs_nonneg _)

private theorem cr_case2_mid_tail_prod {q d r : ℕ} {x : ℝ} (hq : 1 ≤ q) (hr : 10 * q ≤ r)
    (hrd : r ≤ d) (hx0 : 0 ≤ x) (hx1 : x ≤ 16 * (q : ℝ)) :
    (∏ j ∈ Ico 1 (5 * q),
        |(x - (crNode q j : ℝ)) / ((crNode q r : ℝ) - (crNode q j : ℝ))|) *
      (∏ j ∈ (Ico (5 * q) (d + 1)).erase r,
        |(x - (crNode q j : ℝ)) / ((crNode q r : ℝ) - (crNode q j : ℝ))|) ≤
      50 * (q : ℝ) ^ 2 * Real.exp (19 * (q : ℝ)) := by
  have hd2 : Disjoint (Ico 1 (5 * q)) ((Ico (5 * q) (d + 1)).erase r) :=
    disjoint_left.mpr fun j h1 h2 => by simp only [mem_Ico, mem_erase] at h1 h2; omega
  have hmerge : (∏ j ∈ Ico 1 (5 * q), ((j : ℝ) ^ 2 / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2|)) *
      (∏ j ∈ (Ico (5 * q) (d + 1)).erase r, (j : ℝ) ^ 2 / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2|) =
      ∏ j ∈ (Ico 1 (d + 1)).erase r, (j : ℝ) ^ 2 / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2| := by
    rw [← prod_union hd2]; congr 1; ext j; simp only [mem_union, mem_Ico, mem_erase]; omega
  have hpb := cr_case2_prod_mid hq hr hx0 hx1
  rw [prod_mul_distrib] at hpb
  have h1 := mul_le_mul hpb (cr_case2_prod_tail (d := d) (r := r) hq hx0 hx1)
    (prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
  have h2 := mul_le_mul (mul_le_mul (cr_case2_head_prod hq)
      (prod_sq_div_abs_sq_sub_le_two (by omega) hrd)
      (prod_nonneg fun _ _ => by positivity) (by positivity))
    (cr_case2_round_prod (d := d) hq hr) (prod_nonneg fun _ _ => by positivity) (by positivity)
  have h3 : (25 * (q : ℝ) ^ 2 * Real.exp (15 * (q : ℝ))) * 2 * Real.exp (4 * (q : ℝ)) =
      50 * (q : ℝ) ^ 2 * Real.exp (19 * (q : ℝ)) := by
    rw [show (25 * (q : ℝ) ^ 2 * Real.exp (15 * (q : ℝ))) * 2 * Real.exp (4 * (q : ℝ)) =
        50 * (q : ℝ) ^ 2 * (Real.exp (15 * (q : ℝ)) * Real.exp (4 * (q : ℝ))) by ring,
      ← Real.exp_add]; ring_nf
  have hrearr :
      ((∏ j ∈ Ico 1 (5 * q), 50 * (q : ℝ) ^ 2 / (j : ℝ) ^ 2) *
        ∏ j ∈ Ico 1 (5 * q), (j : ℝ) ^ 2 / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2|) *
      ((∏ j ∈ (Ico (5 * q) (d + 1)).erase r, (j : ℝ) ^ 2 / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2|) *
        ∏ j ∈ (Ico (5 * q) (d + 1)).erase r,
          (|(r : ℝ) ^ 2 - (j : ℝ) ^ 2| / (q : ℝ)) / |(crNode q r : ℝ) - (crNode q j : ℝ)|) =
      (∏ j ∈ Ico 1 (5 * q), 50 * (q : ℝ) ^ 2 / (j : ℝ) ^ 2) *
        (∏ j ∈ (Ico 1 (d + 1)).erase r, (j : ℝ) ^ 2 / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2|) *
        (∏ j ∈ (Ico (5 * q) (d + 1)).erase r,
          (|(r : ℝ) ^ 2 - (j : ℝ) ^ 2| / (q : ℝ)) / |(crNode q r : ℝ) - (crNode q j : ℝ)|) := by
    rw [← hmerge]; ring
  linarith

private theorem cr_case2_term {q d r : ℕ} {x : ℝ} (hq : 1 ≤ q) (hr : 10 * q ≤ r) (hrd : r ≤ d)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 16 * (q : ℝ)) :
    |(Lagrange.basis (range (d + 1)) (fun j => (crNode q j : ℝ)) r).eval x| ≤
      (1600 * (q : ℝ) ^ 4 / (r : ℝ) ^ 2) * Real.exp (19 * (q : ℝ)) := by
  rw [Lagrange.eval_basis, abs_prod]
  have hsplit : (range (d + 1)).erase r =
      {0} ∪ (Ico 1 (5 * q) ∪ (Ico (5 * q) (d + 1)).erase r) := by
    ext j; simp only [mem_erase, mem_range, mem_union, mem_singleton, mem_Ico]; omega
  have hd1 : Disjoint ({0} : Finset ℕ) (Ico 1 (5 * q) ∪ (Ico (5 * q) (d + 1)).erase r) :=
    disjoint_left.mpr fun j h1 h2 => by
      simp only [mem_singleton, mem_union, mem_Ico, mem_erase] at h1 h2; omega
  have hd2 : Disjoint (Ico 1 (5 * q)) ((Ico (5 * q) (d + 1)).erase r) :=
    disjoint_left.mpr fun j h1 h2 => by simp only [mem_Ico, mem_erase] at h1 h2; omega
  rw [hsplit, prod_union hd1, prod_union hd2, prod_singleton]
  calc _ ≤ (32 * (q : ℝ) ^ 2 / (r : ℝ) ^ 2) * (50 * (q : ℝ) ^ 2 * Real.exp (19 * (q : ℝ))) :=
        mul_le_mul (cr_case2_factor_zero hq hr hx0 hx1) (cr_case2_mid_tail_prod hq hr hrd hx0 hx1)
          (mul_nonneg (prod_nonneg fun _ _ => abs_nonneg _)
            (prod_nonneg fun _ _ => abs_nonneg _)) (by positivity)
    _ = (1600 * (q : ℝ) ^ 4 / (r : ℝ) ^ 2) * Real.exp (19 * (q : ℝ)) := by ring

private theorem cr_case2_sum {q d : ℕ} {x : ℝ} (hq : 1 ≤ q) (hdq : 15 * q ≤ d)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 16 * (q : ℝ)) :
    ∑ r ∈ Ico (10 * q) (d + 1),
        |(Lagrange.basis (range (d + 1)) (fun j => (crNode q j : ℝ)) r).eval x| ≤
      Real.exp (30 * (q : ℝ)) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hle : ∑ r ∈ Ico (10 * q) (d + 1),
      |(Lagrange.basis (range (d + 1)) (fun j => (crNode q j : ℝ)) r).eval x| ≤
      (1600 * (q : ℝ) ^ 4 * Real.exp (19 * (q : ℝ))) *
        ∑ r ∈ Ico (10 * q) (d + 1), (1 : ℝ) / (r : ℝ) ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum fun r hr => by
      have h1 := cr_case2_term hq (mem_Ico.mp hr).left (Nat.lt_succ_iff.mp (mem_Ico.mp hr).right)
        hx0 hx1
      linarith [show (1600 * (q : ℝ) ^ 4 * Real.exp (19 * (q : ℝ))) * ((1 : ℝ) / (r : ℝ) ^ 2) =
        (1600 * (q : ℝ) ^ 4 / (r : ℝ) ^ 2) * Real.exp (19 * (q : ℝ)) by ring]
  have hinv := le_trans (sum_Ico_inv_sq_le (a := 10 * q) (b := d + 1) (by omega) (by omega))
    (one_div_le_one_div_of_le (by positivity)
      (by cast_linarith : 9 * (q : ℝ) ≤ ((10 * q : ℕ) : ℝ) - 1))
  have h200 : (1600 * (q : ℝ) ^ 4) * (1 / (9 * (q : ℝ))) ≤ Real.exp (11 * (q : ℝ)) := by
    have hmul : (200 : ℝ) * (q : ℝ) ^ 3 ≤ Real.exp (11 * (q : ℝ)) := by
      simpa only [Nat.reduceAdd, Nat.cast_ofNat] using
        mul_pow_le_exp_of_le_256 (k := 3) (c := 200) hq (by norm_num)
    rw [show 1600 * (q : ℝ) ^ 4 * (1 / (9 * (q : ℝ))) = (1600 / 9 : ℝ) * (q : ℝ) ^ 3 by
      field_simp [ne_of_gt hqpos]]
    nlinarith [show (0 : ℝ) ≤ (q : ℝ) ^ 3 by positivity]
  calc _ ≤ (1600 * (q : ℝ) ^ 4 * (1 / (9 * (q : ℝ)))) * Real.exp (19 * (q : ℝ)) := by
        linarith [mul_le_mul_of_nonneg_left hinv (by positivity :
          0 ≤ 1600 * (q : ℝ) ^ 4 * Real.exp (19 * (q : ℝ)))]
    _ ≤ Real.exp (11 * (q : ℝ)) * Real.exp (19 * (q : ℝ)) :=
      mul_le_mul_of_nonneg_right h200 (le_of_lt (Real.exp_pos _))
    _ = Real.exp (30 * (q : ℝ)) := by rw [← Real.exp_add]; ring_nf

private theorem cr_lebesgue_sum_le {q d : ℕ} {x : ℝ} (hq : 1 ≤ q) (hdq : 15 * q ≤ d)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 16 * (q : ℝ)) :
    ∑ r ∈ range (d + 1),
        |(Lagrange.basis (range (d + 1)) (fun j => (crNode q j : ℝ)) r).eval x| ≤
      Real.exp (120 * (q : ℝ)) := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hsplit : range (d + 1) = range (10 * q) ∪ Ico (10 * q) (d + 1) := by
    ext r; simp only [mem_range, mem_union, mem_Ico]; omega
  have hdisj : Disjoint (range (10 * q)) (Ico (10 * q) (d + 1)) :=
    disjoint_left.mpr fun r h1 h2 => by rw [mem_range] at h1; rw [mem_Ico] at h2; omega
  rw [Finset.sum_congr hsplit (fun _ _ => rfl), sum_union hdisj]
  have h1 := cr_case1_sum hq hdq hx0 hx1
  have h2 := le_trans (cr_case2_sum hq hdq hx0 hx1) (Real.exp_le_exp.mpr (by linarith :
    30 * (q : ℝ) ≤ 115 * (q : ℝ)))
  have h4 : 2 * Real.exp (115 * (q : ℝ)) ≤ Real.exp (120 * (q : ℝ)) := by
    calc 2 * Real.exp (115 * (q : ℝ))
        ≤ Real.exp (5 * (q : ℝ)) * Real.exp (115 * (q : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (le_trans two_le_exp_one (Real.exp_le_exp.mpr (by linarith)))
            (le_of_lt (Real.exp_pos _))
      _ = Real.exp (120 * (q : ℝ)) := by rw [← Real.exp_add]; ring_nf
  linarith

private theorem coppersmith_rivlin_Icc_small {q d n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d)
    (hq : 1 ≤ q) (hdq : 15 * q ≤ d) (hdn : d ≤ n) (hd2 : d ^ 2 ≤ q * n) {B : ℝ}
    (hB : ∀ j ≤ n, |p.eval (j : ℝ)| ≤ B) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 16 * (q : ℝ)) :
    |p.eval x| ≤ Real.exp (120 * (q : ℝ)) * B := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0 (Nat.zero_le n))
  have hinj : Set.InjOn (fun j : ℕ => (crNode q j : ℝ)) (range (d + 1) : Set ℕ) :=
    fun _ _ _ _ hij => (crNode_strictMono hq).injective (Nat.cast_injective hij)
  have hdeg : p.degree < #(range (d + 1)) := by
    rw [card_range]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hp)
  rw [Lagrange.eval_eq_sum_eval_basis_mul_eval hinj hdeg x]
  calc |∑ r ∈ range (d + 1),
          (Lagrange.basis (range (d + 1)) (fun j => (crNode q j : ℝ)) r).eval x *
            p.eval (crNode q r : ℝ)|
      ≤ ∑ r ∈ range (d + 1),
          |(Lagrange.basis (range (d + 1)) (fun j => (crNode q j : ℝ)) r).eval x| * B :=
        le_trans (abs_sum_le_sum_abs _ _) <| sum_le_sum fun r hr => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (hB (crNode q r) (crNode_le_n hq hdn hd2 (Nat.lt_succ_iff.mp (mem_range.mp hr))))
            (abs_nonneg _)
    _ = (∑ r ∈ range (d + 1),
          |(Lagrange.basis (range (d + 1)) (fun j => (crNode q j : ℝ)) r).eval x|) * B :=
        (sum_mul _ _ _).symm
    _ ≤ Real.exp (120 * (q : ℝ)) * B :=
        mul_le_mul_of_nonneg_right (cr_lebesgue_sum_le hq hdq hx0 hx1) hB0

/-- Coppersmith–Rivlin global bound on `[0, n]`: if `p` has degree at most `d`,
`1 ≤ q`, `15 * q ≤ d ≤ n`, `d ^ 2 ≤ q * n`, and `|p(j)| ≤ B` for all integers `j ≤ n`,
then `|p(x)| ≤ exp (120 * q) * B` for every `x ∈ [0, n]`. -/
public theorem abs_eval_le_exp_coppersmith_rivlin {q d n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d)
    (hq : 1 ≤ q) (hdq : 15 * q ≤ d) (hdn : d ≤ n) (hd2 : d ^ 2 ≤ q * n) {B : ℝ}
    (hB : ∀ j ≤ n, |p.eval (j : ℝ)| ≤ B) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (n : ℝ)) :
    |p.eval x| ≤ Real.exp (120 * (q : ℝ)) * B := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0 (Nat.zero_le n))
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  obtain ⟨x₀, hx₀, hmax⟩ := exists_max_abs_eval_Icc p (Nat.cast_nonneg n)
  refine le_trans (hmax x hx) ?_
  by_cases hlo : x₀ ≤ 16 * (q : ℝ)
  · exact coppersmith_rivlin_Icc_small hp hq hdq hdn hd2 hB hx₀.left hlo
  · by_cases hhi : (n : ℝ) - 16 * (q : ℝ) ≤ x₀
    · set pRev : ℝ[X] := p.comp (C (n : ℝ) - X)
      have hlin : (C (n : ℝ) - X).natDegree ≤ 1 := by
        rw [sub_eq_add_neg]
        exact le_trans (natDegree_add_le _ _)
          (max_le (by rw [natDegree_C]; exact Nat.zero_le 1) (by rw [natDegree_neg, natDegree_X]))
      have hpRev_deg : pRev.natDegree ≤ d := by
        simpa only [mul_one] using le_trans natDegree_comp_le (Nat.mul_le_mul hp hlin)
      have hpRev_B : ∀ j ≤ n, |pRev.eval (j : ℝ)| ≤ B := fun j hj => by
        rw [eval_comp, eval_sub, eval_C, eval_X, ← Nat.cast_sub hj]
        exact hB (n - j) (Nat.sub_le n j)
      have hres := coppersmith_rivlin_Icc_small hpRev_deg hq hdq hdn hd2 hpRev_B
        (x := (n : ℝ) - x₀) (by linarith [hx₀.right]) (by linarith)
      simpa only [pRev, eval_comp, eval_sub, eval_C, eval_X, sub_sub_cancel] using hres
    · have hlo' : 16 * (q : ℝ) < x₀ := lt_of_not_ge hlo
      have hhi' : x₀ < (n : ℝ) - 16 * (q : ℝ) := lt_of_not_ge hhi
      have hda : 4 * (d : ℝ) ^ 2 ≤ (15 * (q : ℝ)) * ((n : ℝ) - 15 * (q : ℝ)) := by cast_nlinarith
      have hmid := abs_eval_le_four_thirds_mul_of_interior_max hp (by omega) hB
        (a := 15 * (q : ℝ)) (by positivity) hda ⟨by linarith, by linarith⟩ hmax
      have hexp : (4 / 3 : ℝ) ≤ Real.exp (120 * (q : ℝ)) :=
        le_trans (by norm_num) (le_trans two_le_exp_one (Real.exp_le_exp.mpr (by linarith)))
      exact le_trans hmid (mul_le_mul_of_nonneg_right hexp hB0)

/-! ### Section 3: Fejér Kernel, Chebyshev Power Recursion, and Paturi Lower Bound -/

/-- Normalized Fejér kernel of order `r` (for `r ≥ 1`):
`fejerKernel r t = (1 / r) * (1 + 2 * ∑ m ∈ Ico 1 r, (1 - m / r) * cos (m * t))`. -/
private noncomputable def fejerKernel (r : ℕ) (t : ℝ) : ℝ :=
  (1 / (r : ℝ)) * (1 + 2 * ∑ m ∈ Ico 1 r, (1 - (m : ℝ) / (r : ℝ)) * Real.cos ((m : ℝ) * t))

private noncomputable def dirichletSum (k : ℕ) (t : ℝ) : ℝ :=
  1 + 2 * ∑ m ∈ Ico 1 (k + 1), Real.cos ((m : ℝ) * t)

private theorem dirichletSum_mul_one_sub_cos (k : ℕ) (t : ℝ) :
    dirichletSum k t * (1 - Real.cos t) =
      Real.cos ((k : ℝ) * t) - Real.cos (((k + 1 : ℕ) : ℝ) * t) := by
  induction k with
  | zero =>
    simp only [dirichletSum, Ico_self, sum_empty, mul_zero, add_zero, one_mul, Nat.cast_zero,
      zero_mul, Real.cos_zero, zero_add, Nat.cast_one]
  | succ m ih =>
    have hstep : dirichletSum (m + 1) t =
        dirichletSum m t + 2 * Real.cos (((m + 1 : ℕ) : ℝ) * t) := by
      simp only [dirichletSum, sum_Ico_succ_top (by omega : 1 ≤ m + 1)]; ring
    have htrig : 2 * Real.cos (((m + 1 : ℕ) : ℝ) * t) * Real.cos t =
        Real.cos (((m + 2 : ℕ) : ℝ) * t) + Real.cos ((m : ℝ) * t) := by
      rw [show ((m + 2 : ℕ) : ℝ) * t = ((m + 1 : ℕ) : ℝ) * t + t by push_cast; ring,
        show (m : ℝ) * t = ((m + 1 : ℕ) : ℝ) * t - t by push_cast; ring,
        Real.cos_add, Real.cos_sub]; ring
    rw [hstep, add_mul, ih]; linarith

private theorem sum_dirichletSum_eq (r : ℕ) (t : ℝ) :
    ∑ k ∈ range r, dirichletSum k t =
      (r : ℝ) + 2 * ∑ m ∈ Ico 1 r, ((r : ℝ) - (m : ℝ)) * Real.cos ((m : ℝ) * t) := by
  induction r with
  | zero =>
    simp only [range_zero, sum_empty, Nat.cast_zero, Ico_eq_empty (by omega : ¬(1 < 0)),
      mul_zero, add_zero]
  | succ k ih =>
    rw [sum_range_succ, ih]
    cases k with
    | zero =>
      simp only [dirichletSum, Nat.cast_zero, Nat.cast_one, Ico_self,
        Ico_eq_empty (by omega : ¬(1 < 0)), sum_empty, mul_zero, add_zero, zero_add]
    | succ s =>
      rw [sum_Ico_succ_top (by omega : 1 ≤ s + 1)]
      have hsplit : ∑ m ∈ Ico 1 (s + 1), (((s + 2 : ℕ) : ℝ) - (m : ℝ)) * Real.cos ((m : ℝ) * t) =
          (∑ m ∈ Ico 1 (s + 1), (((s + 1 : ℕ) : ℝ) - (m : ℝ)) * Real.cos ((m : ℝ) * t)) +
            ∑ m ∈ Ico 1 (s + 1), Real.cos ((m : ℝ) * t) := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun m _ => by push_cast; ring
      have hdir : dirichletSum (s + 1) t =
          1 + 2 * (∑ m ∈ Ico 1 (s + 1), Real.cos ((m : ℝ) * t) +
            Real.cos (((s + 1 : ℕ) : ℝ) * t)) := by
        simp only [dirichletSum, sum_Ico_succ_top (by omega : 1 ≤ s + 1)]
      rw [hsplit, show ((s + 2 : ℕ) : ℝ) - ((s + 1 : ℕ) : ℝ) = 1 by push_cast; ring, one_mul,
        hdir]; push_cast; ring

private theorem sq_mul_fejerKernel_eq {r : ℕ} (hr : 1 ≤ r) (t : ℝ) :
    (r : ℝ) ^ 2 * fejerKernel r t = ∑ k ∈ range r, dirichletSum k t := by
  have hrne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sum_dirichletSum_eq, fejerKernel]
  have hmul : (r : ℝ) * ∑ m ∈ Ico 1 r, (1 - (m : ℝ) / (r : ℝ)) * Real.cos ((m : ℝ) * t) =
      ∑ m ∈ Ico 1 r, ((r : ℝ) - (m : ℝ)) * Real.cos ((m : ℝ) * t) := by
    rw [mul_sum]; exact sum_congr rfl fun m _ => by field_simp [hrne]
  rw [← hmul]; set S := ∑ m ∈ Ico 1 r, (1 - (m : ℝ) / (r : ℝ)) * Real.cos ((m : ℝ) * t)
  field_simp [hrne]

/-- Exact trigonometric identity for the normalized Fejér kernel:
`fejerKernel r t * (1 - cos t) = (1 - cos (r * t)) / r ^ 2`. -/
private theorem fejerKernel_mul_one_sub_cos {r : ℕ} (hr : 1 ≤ r) (t : ℝ) :
    fejerKernel r t * (1 - Real.cos t) = (1 - Real.cos ((r : ℝ) * t)) / (r : ℝ) ^ 2 := by
  have hrne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htele : (∑ k ∈ range r, dirichletSum k t) * (1 - Real.cos t) =
      1 - Real.cos ((r : ℝ) * t) := by
    rw [sum_mul, show ∑ k ∈ range r, dirichletSum k t * (1 - Real.cos t) =
        ∑ k ∈ Ico 0 r, (Real.cos ((k : ℝ) * t) - Real.cos (((k + 1 : ℕ) : ℝ) * t)) by
          rw [Nat.Ico_zero_eq_range]
          exact sum_congr rfl fun k _ => dirichletSum_mul_one_sub_cos k t,
      sum_Ico_telescope (Nat.zero_le r) (fun k => Real.cos ((k : ℝ) * t))]
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero]
  rw [eq_div_iff (pow_ne_zero 2 hrne),
    show fejerKernel r t * (1 - Real.cos t) * (r : ℝ) ^ 2 =
      ((r : ℝ) ^ 2 * fejerKernel r t) * (1 - Real.cos t) by ring,
    sq_mul_fejerKernel_eq hr t, htele]

/-- At `t = 0`, the normalized Fejér kernel equals `1` for every `r ≥ 1`. -/
private theorem fejerKernel_zero {r : ℕ} (hr : 1 ≤ r) : fejerKernel r 0 = 1 := by
  have hrne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_dir : ∀ s : ℕ, ∑ k ∈ range s, dirichletSum k 0 = (s : ℝ) ^ 2 := fun s => by
    induction s with
    | zero => simp only [range_zero, sum_empty, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0)]
    | succ m ih =>
      rw [sum_range_succ, ih, show dirichletSum m 0 = 2 * (m : ℝ) + 1 by
        simp only [dirichletSum, mul_zero, Real.cos_zero, sum_const, Nat.card_Ico,
          Nat.add_sub_cancel, nsmul_eq_mul, mul_one]; ring]
      push_cast; ring
  have hsq : (r : ℝ) ^ 2 * fejerKernel r 0 = (r : ℝ) ^ 2 := by
    rw [sq_mul_fejerKernel_eq hr 0, hsum_dir r]
  exact mul_left_cancel₀ (pow_ne_zero 2 hrne) (by linarith)

/-- Symmetry of the Fejér kernel: `fejerKernel r (-t) = fejerKernel r t`. -/
private theorem fejerKernel_neg (r : ℕ) (t : ℝ) : fejerKernel r (-t) = fejerKernel r t := by
  simp only [fejerKernel, mul_neg, Real.cos_neg]

private theorem cos_natMul_eq_one_of_cos_eq_one {t : ℝ} (ht : Real.cos t = 1) (m : ℕ) :
    Real.cos ((m : ℝ) * t) = 1 := by
  have hsin : Real.sin t = 0 := by
    have hsq := Real.sin_sq_add_cos_sq t; rw [ht] at hsq; nlinarith [sq_nonneg (Real.sin t)]
  induction m with
  | zero => simp only [Nat.cast_zero, zero_mul, Real.cos_zero]
  | succ k ih =>
    rw [show (((k + 1 : ℕ) : ℝ) * t) = (k : ℝ) * t + t by push_cast; ring,
      Real.cos_add, ih, ht, hsin]; ring

/-- Nonnegativity of the Fejér kernel: `0 ≤ fejerKernel r t` for all `r ≥ 1` and `t : ℝ`. -/
private theorem fejerKernel_nonneg {r : ℕ} (hr : 1 ≤ r) (t : ℝ) : 0 ≤ fejerKernel r t := by
  by_cases hcos : Real.cos t = 1
  · have hfeq : fejerKernel r t = fejerKernel r 0 := by
      simp only [fejerKernel, mul_zero, Real.cos_zero]
      exact congrArg (fun S => (1 / (r : ℝ)) * (1 + 2 * S))
        (sum_congr rfl fun m _ => by rw [cos_natMul_eq_one_of_cos_eq_one hcos m])
    rw [hfeq, fejerKernel_zero hr]; norm_num
  · have hpos : 0 < 1 - Real.cos t := by linarith [lt_of_le_of_ne (Real.cos_le_one t) hcos]
    have hrhs : 0 ≤ (1 - Real.cos ((r : ℝ) * t)) / (r : ℝ) ^ 2 :=
      div_nonneg (by linarith [Real.cos_le_one ((r : ℝ) * t)]) (sq_nonneg _)
    nlinarith [fejerKernel_mul_one_sub_cos hr t]

/-- Upper bound `fejerKernel r t ≤ 1` for all `r ≥ 1` and `t : ℝ`. -/
private theorem fejerKernel_le_one {r : ℕ} (hr : 1 ≤ r) (t : ℝ) : fejerKernel r t ≤ 1 := by
  rw [← fejerKernel_zero hr]; simp only [fejerKernel, mul_zero, Real.cos_zero, mul_one]
  refine mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) (mul_le_mul_of_nonneg_left
    (sum_le_sum fun m hm => ?_) (by norm_num))) (by positivity)
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hcoeff : 0 ≤ 1 - (m : ℝ) / (r : ℝ) := by
    rw [sub_nonneg, div_le_one hrpos]; exact_mod_cast le_of_lt (mem_Ico.mp hm).right
  nlinarith [Real.cos_le_one ((m : ℝ) * t)]

/-- Pointwise decay of the Fejér kernel: `fejerKernel r t ≤ 2 / (r ^ 2 * (1 - cos t))`
whenever `1 ≤ r` and `0 < 1 - cos t`. -/
private theorem fejerKernel_le_div {r : ℕ} (hr : 1 ≤ r) {t : ℝ} (ht : 0 < 1 - Real.cos t) :
    fejerKernel r t ≤ 2 / ((r : ℝ) ^ 2 * (1 - Real.cos t)) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  rw [le_div_iff₀ (mul_pos (sq_pos_of_pos hrpos) ht),
    show fejerKernel r t * ((r : ℝ) ^ 2 * (1 - Real.cos t)) =
      (fejerKernel r t * (1 - Real.cos t)) * (r : ℝ) ^ 2 by ring,
    fejerKernel_mul_one_sub_cos hr t, div_mul_cancel₀ _ (pow_ne_zero 2 (ne_of_gt hrpos))]
  linarith [Real.neg_one_le_cos ((r : ℝ) * t)]

/-- Even Fejér-cosine polynomial `A_{r, θ₀}(x)` satisfying
`A_{r, θ₀}(cos θ) = (fejerKernel r (θ - θ₀) + fejerKernel r (θ + θ₀)) / 2`. -/
private noncomputable def fejerCosPoly (r : ℕ) (θ₀ : ℝ) : ℝ[X] :=
  C (1 / (r : ℝ)) * (1 + C 2 * ∑ m ∈ Ico 1 r,
    C ((1 - (m : ℝ) / (r : ℝ)) * Real.cos ((m : ℝ) * θ₀)) * Chebyshev.T ℝ (m : ℤ))

/-- Odd Fejér-sine polynomial `B_{r, θ₀}(x)` satisfying
`B_{r, θ₀}(cos θ) * sin θ = (fejerKernel r (θ - θ₀) - fejerKernel r (θ + θ₀)) / 2`. -/
private noncomputable def fejerSinPoly (r : ℕ) (θ₀ : ℝ) : ℝ[X] :=
  C (2 / (r : ℝ)) * ∑ m ∈ Ico 1 r,
    C ((1 - (m : ℝ) / (r : ℝ)) * Real.sin ((m : ℝ) * θ₀)) * Chebyshev.U ℝ ((m : ℤ) - 1)

/-- Evaluation of `fejerCosPoly r θ₀` at `cos θ`. -/
private theorem eval_fejerCosPoly_cos (r : ℕ) (θ₀ θ : ℝ) :
    (fejerCosPoly r θ₀).eval (Real.cos θ) =
      (fejerKernel r (θ - θ₀) + fejerKernel r (θ + θ₀)) / 2 := by
  simp only [fejerCosPoly, fejerKernel, eval_mul, eval_add, eval_one, eval_C]
  rw [← coe_evalRingHom, map_sum]
  simp only [coe_evalRingHom, eval_mul, eval_C]
  have hsum : ∑ m ∈ Ico 1 r, (1 - (m : ℝ) / (r : ℝ)) * Real.cos ((m : ℝ) * θ₀) *
        (Chebyshev.T ℝ (m : ℤ)).eval (Real.cos θ) =
      (∑ m ∈ Ico 1 r, (1 - (m : ℝ) / (r : ℝ)) * Real.cos ((m : ℝ) * (θ - θ₀)) +
        ∑ m ∈ Ico 1 r, (1 - (m : ℝ) / (r : ℝ)) * Real.cos ((m : ℝ) * (θ + θ₀))) / 2 := by
    rw [← sum_add_distrib, div_eq_mul_inv, sum_mul]
    refine sum_congr rfl fun m _ => ?_
    rw [Chebyshev.T_real_cos, show (m : ℝ) * (θ - θ₀) = (m : ℝ) * θ - (m : ℝ) * θ₀ by ring,
      show (m : ℝ) * (θ + θ₀) = (m : ℝ) * θ + (m : ℝ) * θ₀ by ring,
      Real.cos_sub, Real.cos_add]
    simp only [Int.cast_natCast]; ring
  rw [hsum]; ring

/-- Evaluation of `fejerSinPoly r θ₀` at `cos θ` multiplied by `sin θ`. -/
private theorem eval_fejerSinPoly_cos_mul_sin (r : ℕ) (θ₀ θ : ℝ) :
    (fejerSinPoly r θ₀).eval (Real.cos θ) * Real.sin θ =
      (fejerKernel r (θ - θ₀) - fejerKernel r (θ + θ₀)) / 2 := by
  simp only [fejerSinPoly, fejerKernel, eval_mul, eval_C]
  rw [← coe_evalRingHom, map_sum]
  simp only [coe_evalRingHom, eval_mul, eval_C]
  rw [mul_assoc, sum_mul]
  have hsum : ∑ m ∈ Ico 1 r, (1 - (m : ℝ) / (r : ℝ)) * Real.sin ((m : ℝ) * θ₀) *
        (Chebyshev.U ℝ ((m : ℤ) - 1)).eval (Real.cos θ) * Real.sin θ =
      (∑ m ∈ Ico 1 r, (1 - (m : ℝ) / (r : ℝ)) * Real.cos ((m : ℝ) * (θ - θ₀)) -
        ∑ m ∈ Ico 1 r, (1 - (m : ℝ) / (r : ℝ)) * Real.cos ((m : ℝ) * (θ + θ₀))) / 2 := by
    rw [← sum_sub_distrib, div_eq_mul_inv, sum_mul]
    refine sum_congr rfl fun m _ => ?_
    have hU := Chebyshev.U_real_cos θ ((m : ℤ) - 1)
    rw [show (((m : ℤ) - 1 : ℤ) : ℝ) + 1 = (m : ℝ) by push_cast; ring] at hU
    rw [show (m : ℝ) * (θ - θ₀) = (m : ℝ) * θ - (m : ℝ) * θ₀ by ring,
      show (m : ℝ) * (θ + θ₀) = (m : ℝ) * θ + (m : ℝ) * θ₀ by ring,
      Real.cos_sub, Real.cos_add, mul_assoc _ ((Chebyshev.U ℝ ((m : ℤ) - 1)).eval _), hU]; ring
  rw [hsum]; ring

/-- Degree bound for `fejerCosPoly r θ₀`: `natDegree ≤ r - 1`. -/
private theorem natDegree_fejerCosPoly_le (r : ℕ) (θ₀ : ℝ) :
    (fejerCosPoly r θ₀).natDegree ≤ r - 1 := by
  unfold fejerCosPoly
  refine le_trans (natDegree_C_mul_le _ _)
    (le_trans (natDegree_add_le _ _) (max_le (by rw [natDegree_one]; exact Nat.zero_le _) ?_))
  refine le_trans (natDegree_C_mul_le _ _) (natDegree_sum_le_of_forall_le _ _ fun m hm => ?_)
  refine le_trans (natDegree_C_mul_le _ _) ?_
  rw [Chebyshev.natDegree_T, Int.natAbs_natCast]
  have := (mem_Ico.mp hm).right; omega

private theorem natDegree_fejerSinPoly_le {r : ℕ} (hr : 2 ≤ r) (θ₀ : ℝ) :
    (fejerSinPoly r θ₀).natDegree + 1 ≤ r - 1 := by
  have hle : (fejerSinPoly r θ₀).natDegree ≤ r - 2 := by
    unfold fejerSinPoly
    refine le_trans (natDegree_C_mul_le _ _) (natDegree_sum_le_of_forall_le _ _ fun m hm => ?_)
    refine le_trans (natDegree_C_mul_le _ _) ?_
    rw [Chebyshev.natDegree_U, show ((m : ℤ) - 1 + 1) = (m : ℤ) by ring, Int.natAbs_natCast]
    have h1 := (mem_Ico.mp hm).left; have h2 := (mem_Ico.mp hm).right; omega
  omega

/-- Recursive Chebyshev polynomial pair `(P_p, Q_p)` realizing the `p`-th power of the Fejér
kernel: `P_p(cos θ) = (K_r(θ - θ₀)^p + K_r(θ + θ₀)^p) / 2` and
`Q_p(cos θ) * sin θ = (K_r(θ - θ₀)^p - K_r(θ + θ₀)^p) / 2`. -/
private noncomputable def fejerPowPair (r : ℕ) (θ₀ : ℝ) : ℕ → ℝ[X] × ℝ[X]
  | 0 => (1, 0)
  | p + 1 =>
    let prev := fejerPowPair r θ₀ p
    let A := fejerCosPoly r θ₀
    let B := fejerSinPoly r θ₀
    (prev.fst * A + (1 - X ^ 2) * prev.snd * B, prev.fst * B + prev.snd * A)

/-- The `p`-th power Fejér damping polynomial `P_p(x) = (fejerPowPair r θ₀ p).fst`. -/
private noncomputable def fejerPowPoly (r p : ℕ) (θ₀ : ℝ) : ℝ[X] :=
  (fejerPowPair r θ₀ p).fst

private theorem eval_fejerPowPair_cos (r : ℕ) (θ₀ θ : ℝ) (p : ℕ) :
    (fejerPowPair r θ₀ p).fst.eval (Real.cos θ) =
      (fejerKernel r (θ - θ₀) ^ p + fejerKernel r (θ + θ₀) ^ p) / 2 ∧
    (fejerPowPair r θ₀ p).snd.eval (Real.cos θ) * Real.sin θ =
      (fejerKernel r (θ - θ₀) ^ p - fejerKernel r (θ + θ₀) ^ p) / 2 := by
  induction p with
  | zero =>
    simp only [fejerPowPair, eval_one, eval_zero, zero_mul, pow_zero]
    constructor <;> norm_num
  | succ k ih =>
    rcases ih with ⟨ih1, ih2⟩
    have hA := eval_fejerCosPoly_cos r θ₀ θ
    have hB := eval_fejerSinPoly_cos_mul_sin r θ₀ θ
    have hsin2 : 1 - Real.cos θ ^ 2 = Real.sin θ * Real.sin θ := by
      nlinarith [Real.sin_sq_add_cos_sq θ]
    simp only [fejerPowPair, eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_X]
    constructor
    · rw [hsin2]
      calc (fejerPowPair r θ₀ k).fst.eval (Real.cos θ) * (fejerCosPoly r θ₀).eval (Real.cos θ) +
            Real.sin θ * Real.sin θ * (fejerPowPair r θ₀ k).snd.eval (Real.cos θ) *
              (fejerSinPoly r θ₀).eval (Real.cos θ)
          = (fejerPowPair r θ₀ k).fst.eval (Real.cos θ) * (fejerCosPoly r θ₀).eval (Real.cos θ) +
            ((fejerPowPair r θ₀ k).snd.eval (Real.cos θ) * Real.sin θ) *
              ((fejerSinPoly r θ₀).eval (Real.cos θ) * Real.sin θ) := by ring
        _ = _ := by rw [ih1, ih2, hA, hB]; ring
    · calc ((fejerPowPair r θ₀ k).fst.eval (Real.cos θ) * (fejerSinPoly r θ₀).eval (Real.cos θ) +
            (fejerPowPair r θ₀ k).snd.eval (Real.cos θ) * (fejerCosPoly r θ₀).eval (Real.cos θ)) *
            Real.sin θ
          = (fejerPowPair r θ₀ k).fst.eval (Real.cos θ) *
              ((fejerSinPoly r θ₀).eval (Real.cos θ) * Real.sin θ) +
            ((fejerPowPair r θ₀ k).snd.eval (Real.cos θ) * Real.sin θ) *
              (fejerCosPoly r θ₀).eval (Real.cos θ) := by ring
        _ = _ := by rw [ih1, ih2, hA, hB]; ring

/-- Closed-form trigonometric evaluation of `fejerPowPoly r p θ₀` at `cos θ`. -/
private theorem eval_fejerPowPoly_cos (r p : ℕ) (θ₀ θ : ℝ) :
    (fejerPowPoly r p θ₀).eval (Real.cos θ) =
      (fejerKernel r (θ - θ₀) ^ p + fejerKernel r (θ + θ₀) ^ p) / 2 :=
  (eval_fejerPowPair_cos r θ₀ θ p).left

private theorem natDegree_fejerPowPair_le {r : ℕ} (hr : 1 ≤ r) (θ₀ : ℝ) (p : ℕ) :
    (fejerPowPair r θ₀ p).fst.natDegree ≤ p * (r - 1) ∧
    ((fejerPowPair r θ₀ p).snd = 0 ∨ (fejerPowPair r θ₀ p).snd.natDegree + 1 ≤ p * (r - 1)) := by
  have h1mx2 : ((1 : ℝ[X]) - X ^ 2).natDegree ≤ 2 := by
    rw [sub_eq_add_neg]; exact le_trans (natDegree_add_le _ _)
      (max_le (by rw [natDegree_one]; omega) (by rw [natDegree_neg, natDegree_X_pow]))
  have hA := natDegree_fejerCosPoly_le r θ₀
  induction p with
  | zero => simp only [fejerPowPair, natDegree_one, Nat.zero_mul, le_refl, true_or, and_self]
  | succ k ih =>
    rcases ih with ⟨ih1, ih2⟩
    by_cases hr1 : r = 1
    · subst hr1
      have hB0 : fejerSinPoly 1 θ₀ = 0 := by simp only [fejerSinPoly, Ico_self, sum_empty, mul_zero]
      have hQ0 : (fejerPowPair 1 θ₀ k).snd = 0 :=
        ih2.elim id fun hle => by simp only [Nat.sub_self, Nat.mul_zero] at hle; omega
      simp only [fejerPowPair, hB0, hQ0, mul_zero, add_zero, zero_mul, Nat.sub_self]
      exact ⟨le_trans natDegree_mul_le (by omega), Or.inl trivial⟩
    · have hB := natDegree_fejerSinPoly_le (by omega : 2 ≤ r) θ₀
      have hsm := Nat.succ_mul k (r - 1)
      simp only [fejerPowPair]
      refine ⟨le_trans (natDegree_add_le _ _) (max_le
          (le_trans natDegree_mul_le (by linarith)) ?_), Or.inr ?_⟩
      · rcases ih2 with h0 | hle
        · simp only [h0, mul_zero, zero_mul, natDegree_zero, Nat.zero_le]
        · exact le_trans natDegree_mul_le (le_trans (Nat.add_le_add_right natDegree_mul_le _)
            (by linarith))
      · have hd1 : ((fejerPowPair r θ₀ k).fst * fejerSinPoly r θ₀).natDegree + 1 ≤
            (k + 1) * (r - 1) := by
          have := natDegree_mul_le (p := (fejerPowPair r θ₀ k).fst) (q := fejerSinPoly r θ₀)
          linarith
        have hd2 : ((fejerPowPair r θ₀ k).snd * fejerCosPoly r θ₀).natDegree + 1 ≤
            (k + 1) * (r - 1) := ih2.elim
          (fun h0 => by simp only [h0, zero_mul, natDegree_zero]; nlinarith)
          (fun hle => by
            have := natDegree_mul_le (p := (fejerPowPair r θ₀ k).snd) (q := fejerCosPoly r θ₀)
            linarith)
        have := natDegree_add_le ((fejerPowPair r θ₀ k).fst * fejerSinPoly r θ₀)
          ((fejerPowPair r θ₀ k).snd * fejerCosPoly r θ₀); omega

/-- Degree bound for `fejerPowPoly r p θ₀`: `natDegree ≤ p * (r - 1)` for `r ≥ 1`. -/
private theorem natDegree_fejerPowPoly_le {r : ℕ} (hr : 1 ≤ r) (p : ℕ) (θ₀ : ℝ) :
    (fejerPowPoly r p θ₀).natDegree ≤ p * (r - 1) :=
  (natDegree_fejerPowPair_le hr θ₀ p).left

/-- Nonnegativity of `fejerPowPoly r p θ₀` on `[-1, 1]`. -/
private theorem eval_fejerPowPoly_nonneg {r : ℕ} (hr : 1 ≤ r) (p : ℕ) (θ₀ : ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ (fejerPowPoly r p θ₀).eval t := by
  rw [← Real.cos_arccos ht.left ht.right, eval_fejerPowPoly_cos]
  have h1 := pow_nonneg (fejerKernel_nonneg hr (Real.arccos t - θ₀)) p
  have h2 := pow_nonneg (fejerKernel_nonneg hr (Real.arccos t + θ₀)) p
  linarith

/-- Upper bound `fejerPowPoly r p θ₀ ≤ 1` on `[-1, 1]`. -/
private theorem eval_fejerPowPoly_le_one {r : ℕ} (hr : 1 ≤ r) (p : ℕ) (θ₀ : ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) : (fejerPowPoly r p θ₀).eval t ≤ 1 := by
  rw [← Real.cos_arccos ht.left ht.right, eval_fejerPowPoly_cos]
  have h1 : fejerKernel r (Real.arccos t - θ₀) ^ p ≤ 1 :=
    pow_le_one₀ (fejerKernel_nonneg hr _) (fejerKernel_le_one hr _)
  have h2 : fejerKernel r (Real.arccos t + θ₀) ^ p ≤ 1 :=
    pow_le_one₀ (fejerKernel_nonneg hr _) (fejerKernel_le_one hr _)
  linarith

/-- Lower bound `1 / 2 ≤ (fejerPowPoly r p θ₀).eval (cos θ₀)` at the center point. -/
private theorem half_le_eval_fejerPowPoly_cos {r : ℕ} (hr : 1 ≤ r) (p : ℕ) (θ₀ : ℝ) :
    (1 / 2 : ℝ) ≤ (fejerPowPoly r p θ₀).eval (Real.cos θ₀) := by
  rw [eval_fejerPowPoly_cos, sub_self, fejerKernel_zero hr, one_pow]
  linarith [pow_nonneg (fejerKernel_nonneg hr (θ₀ + θ₀)) p]

private theorem one_sub_cos_ge_half_of_left {θ θ₀ α : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi) (hθ₀ : θ₀ ∈ Set.Icc (0 : ℝ) Real.pi)
    (hα : 0 < α) (hα1 : α ≤ 1)
    (hu : 1 - Real.cos θ ≤ α / 16) (hu₀ : α ≤ 1 - Real.cos θ₀) :
    α / 2 ≤ 1 - Real.cos (θ - θ₀) ∧ α / 2 ≤ 1 - Real.cos (θ + θ₀) := by
  set u : ℝ := 1 - Real.cos θ; set u₀ : ℝ := 1 - Real.cos θ₀
  have hu0 : 0 ≤ u := by dsimp only [u]; linarith [Real.cos_le_one θ]
  have hu2 : u ≤ 2 := by dsimp only [u]; linarith [Real.neg_one_le_cos θ]
  have hu₀2 : u₀ ≤ 2 := by dsimp only [u₀]; linarith [Real.neg_one_le_cos θ₀]
  have hsθ_nn := Real.sin_nonneg_of_nonneg_of_le_pi hθ.left hθ.right
  have hsθ₀_nn := Real.sin_nonneg_of_nonneg_of_le_pi hθ₀.left hθ₀.right
  have hsθ : Real.sin θ = Real.sqrt (u * (2 - u)) := by
    rw [← Real.sqrt_sq hsθ_nn]; congr 1; dsimp only [u]; nlinarith [Real.sin_sq_add_cos_sq θ]
  have hsθ₀ : Real.sin θ₀ = Real.sqrt (u₀ * (2 - u₀)) := by
    rw [← Real.sqrt_sq hsθ₀_nn]; congr 1; dsimp only [u₀]; nlinarith [Real.sin_sq_add_cos_sq θ₀]
  have hsin_le :
      Real.sin θ * Real.sin θ₀ ≤ u₀ / 2 ∨ (1 < u₀ ∧ Real.sin θ * Real.sin θ₀ ≤ 3 / 8) := by
    by_cases hle1 : u₀ ≤ 1
    · left
      have hmul := mul_le_mul (hsθ ▸ Real.sqrt_le_sqrt (by nlinarith : u * (2 - u) ≤ 2 * u))
        (hsθ₀ ▸ Real.sqrt_le_sqrt (by nlinarith : u₀ * (2 - u₀) ≤ 2 * u₀)) hsθ₀_nn
        (Real.sqrt_nonneg _)
      rw [← Real.sqrt_mul (by linarith)] at hmul
      exact le_trans hmul (le_trans (Real.sqrt_le_sqrt (by nlinarith :
        (2 * u) * (2 * u₀) ≤ (u₀ / 2) ^ 2)) (by rw [Real.sqrt_sq (by linarith)]))
    · refine Or.inr ⟨lt_of_not_ge hle1, ?_⟩
      have h1 : Real.sin θ ≤ 3 / 8 := le_trans
        (hsθ ▸ Real.sqrt_le_sqrt (by nlinarith : u * (2 - u) ≤ (3 / 8 : ℝ) ^ 2))
        (by rw [Real.sqrt_sq (by norm_num)])
      nlinarith [Real.sin_le_one θ₀]
  have hmain : α / 2 ≤ 1 - Real.cos θ * Real.cos θ₀ - Real.sin θ * Real.sin θ₀ := by
    rw [show 1 - Real.cos θ * Real.cos θ₀ = u₀ + u * (1 - u₀) by dsimp only [u, u₀]; ring]
    rcases hsin_le with h1 | ⟨hgt, h2⟩ <;> [by_cases hle : u₀ ≤ 1 <;> nlinarith; nlinarith]
  rw [Real.cos_sub, Real.cos_add]; exact ⟨by linarith, by linarith [mul_nonneg hsθ_nn hsθ₀_nn]⟩

private theorem affine_mem_Icc_neg_one_one {n : ℕ} (hn : 0 < n) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) (n : ℝ)) : 1 - 2 * x / (n : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  exact ⟨by linarith [(div_le_iff₀ hnpos).mpr (by linarith [hx.right] : 2 * x ≤ 2 * (n : ℝ))],
    by linarith [div_nonneg (by linarith [hx.left] : (0 : ℝ) ≤ 2 * x) (le_of_lt hnpos)]⟩

private theorem fejer_boundary_cos_floor {n k : ℕ} {x₀ x : ℝ}
    (hk : 1 ≤ k) (hkn : 2 * k ≤ n + 1)
    (hx₀ : x₀ ∈ Set.Icc ((k : ℝ) / 2) ((n : ℝ) - (k : ℝ) / 2))
    (hx : x ∈ Set.Icc (0 : ℝ) (n : ℝ))
    (hbdy : x ≤ (k : ℝ) / 32 ∨ (n : ℝ) - (k : ℝ) / 32 ≤ x) :
    let θ₀ := Real.arccos (1 - 2 * x₀ / (n : ℝ))
    let θ := Real.arccos (1 - 2 * x / (n : ℝ))
    (k : ℝ) / (2 * (n : ℝ)) ≤ 1 - Real.cos (θ - θ₀) ∧
      (k : ℝ) / (2 * (n : ℝ)) ≤ 1 - Real.cos (θ + θ₀) := by
  intro θ₀ θ
  have hn : 0 < n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have ht₀ := affine_mem_Icc_neg_one_one hn (x := x₀)
    ⟨by linarith [hx₀.left], by linarith [hx₀.right]⟩
  have ht := affine_mem_Icc_neg_one_one hn hx
  have hcos_t : Real.cos θ = 1 - 2 * x / (n : ℝ) := Real.cos_arccos ht.left ht.right
  have hcos_t₀ : Real.cos θ₀ = 1 - 2 * x₀ / (n : ℝ) := Real.cos_arccos ht₀.left ht₀.right
  have hα_pos : 0 < (k : ℝ) / (n : ℝ) := div_pos (by exact_mod_cast (by omega : 0 < k)) hnpos
  have hα_le1 : (k : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hnpos).mpr (Nat.cast_le.mpr (by omega))
  have hhalf : ((k : ℝ) / (n : ℝ)) / 2 = (k : ℝ) / (2 * (n : ℝ)) := by ring
  rcases hbdy with hleft | hright
  · have hu : 1 - Real.cos θ ≤ ((k : ℝ) / (n : ℝ)) / 16 := by
      rw [hcos_t, show 1 - (1 - 2 * x / (n : ℝ)) = 2 * x / (n : ℝ) by ring,
        show ((k : ℝ) / (n : ℝ)) / 16 = ((k : ℝ) / 16) / (n : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hnpos)
    have hu₀ : (k : ℝ) / (n : ℝ) ≤ 1 - Real.cos θ₀ := by
      rw [hcos_t₀, show 1 - (1 - 2 * x₀ / (n : ℝ)) = 2 * x₀ / (n : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by linarith [hx₀.left]) (le_of_lt hnpos)
    simpa only [hhalf] using one_sub_cos_ge_half_of_left
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
      hα_pos hα_le1 hu hu₀
  · have hu : 1 - Real.cos (Real.pi - θ) ≤ ((k : ℝ) / (n : ℝ)) / 16 := by
      rw [Real.cos_pi_sub, hcos_t, show 1 - -(1 - 2 * x / (n : ℝ)) = 2 * ((n : ℝ) - x) / (n : ℝ) by
        field_simp [ne_of_gt hnpos]; ring, show ((k : ℝ) / (n : ℝ)) / 16 = ((k : ℝ) / 16) / (n : ℝ)
        by ring]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hnpos)
    have hu₀ : (k : ℝ) / (n : ℝ) ≤ 1 - Real.cos (Real.pi - θ₀) := by
      rw [Real.cos_pi_sub, hcos_t₀, show 1 - -(1 - 2 * x₀ / (n : ℝ)) =
        2 * ((n : ℝ) - x₀) / (n : ℝ) by field_simp [ne_of_gt hnpos]; ring]
      exact div_le_div_of_nonneg_right (by linarith [hx₀.right]) (le_of_lt hnpos)
    have hres := one_sub_cos_ge_half_of_left
      ⟨by linarith [Real.arccos_le_pi (1 - 2 * x / (n : ℝ))],
        by linarith [Real.arccos_nonneg (1 - 2 * x / (n : ℝ))]⟩
      ⟨by linarith [Real.arccos_le_pi (1 - 2 * x₀ / (n : ℝ))],
        by linarith [Real.arccos_nonneg (1 - 2 * x₀ / (n : ℝ))]⟩ hα_pos hα_le1 hu hu₀
    rw [show Real.cos ((Real.pi - θ) - (Real.pi - θ₀)) = Real.cos (θ - θ₀) by
          rw [show (Real.pi - θ) - (Real.pi - θ₀) = -(θ - θ₀) by ring, Real.cos_neg],
      show Real.cos ((Real.pi - θ) + (Real.pi - θ₀)) = Real.cos (θ + θ₀) by
          rw [show (Real.pi - θ) + (Real.pi - θ₀) = -(θ + θ₀) + 2 * Real.pi by ring,
            Real.cos_add_two_pi, Real.cos_neg], hhalf] at hres
    exact hres

private theorem fejerPowPoly_boundary_le {n k r p : ℕ} {x₀ x : ℝ}
    (hk : 1 ≤ k) (hkn : 2 * k ≤ n + 1) (hr : 1 ≤ r)
    (hr_lb : 100 * (n : ℝ) ≤ (r : ℝ) ^ 2 * (k : ℝ))
    (hx₀ : x₀ ∈ Set.Icc ((k : ℝ) / 2) ((n : ℝ) - (k : ℝ) / 2))
    (hx : x ∈ Set.Icc (0 : ℝ) (n : ℝ))
    (hbdy : x ≤ (k : ℝ) / 32 ∨ (n : ℝ) - (k : ℝ) / 32 ≤ x) :
    (fejerPowPoly r p (Real.arccos (1 - 2 * x₀ / (n : ℝ)))).eval (1 - 2 * x / (n : ℝ)) ≤
      (1 / 25 : ℝ) ^ p := by
  have hn : 0 < n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have ht := affine_mem_Icc_neg_one_one hn hx
  have hfloor := fejer_boundary_cos_floor hk hkn hx₀ hx hbdy
  have hK_le : ∀ {s : ℝ}, (k : ℝ) / (2 * (n : ℝ)) ≤ 1 - Real.cos s →
      fejerKernel r s ≤ 1 / 25 := fun {s} hs => by
    have h1m : 0 < 1 - Real.cos s := lt_of_lt_of_le (by positivity) hs
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    refine le_trans (fejerKernel_le_div hr h1m) ?_
    rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos hrpos) h1m) (by norm_num)]
    have hmul := mul_le_mul_of_nonneg_left hs (sq_nonneg (r : ℝ))
    have h50 : (50 : ℝ) ≤ (r : ℝ) ^ 2 * ((k : ℝ) / (2 * (n : ℝ))) := by
      rw [show (r : ℝ) ^ 2 * ((k : ℝ) / (2 * (n : ℝ))) = ((r : ℝ) ^ 2 * (k : ℝ)) / (2 * (n : ℝ))
        by ring, le_div_iff₀ (by positivity)]; linarith
    linarith
  rw [← Real.cos_arccos ht.left ht.right, eval_fejerPowPoly_cos]
  linarith [pow_le_pow_left₀ (fejerKernel_nonneg hr _) (hK_le hfloor.left) p,
    pow_le_pow_left₀ (fejerKernel_nonneg hr _) (hK_le hfloor.right) p]

private theorem exp_mul_inv_25_pow_le_one {q p : ℕ} (h : 40 * q ≤ p) :
    Real.exp (120 * (q : ℝ)) * (1 / 25 : ℝ) ^ p ≤ 1 := by
  have he3 : Real.exp 3 ≤ 25 := by
    have hpow := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) (le_of_lt Real.exp_one_lt_d9) 3
    rw [show Real.exp 3 = (Real.exp 1) ^ 3 by rw [← Real.exp_natCast_mul]; norm_num]
    norm_num at hpow ⊢; linarith
  have hle : Real.exp (120 * (q : ℝ)) ≤ (25 : ℝ) ^ p := by
    refine le_trans (Real.exp_le_exp.mpr (by cast_linarith : 120 * (q : ℝ) ≤ 3 * (p : ℝ))) ?_
    rw [show Real.exp (3 * (p : ℝ)) = (Real.exp 3) ^ p by rw [← Real.exp_natCast_mul, mul_comm]]
    exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos 3)) he3 p
  exact le_trans (mul_le_mul_of_nonneg_right hle (by positivity))
    (by rw [← mul_pow]; norm_num)

private theorem interior_ez_rq_bounds {n k d : ℕ}
    (hk : 2_000_000 ≤ k) (hkn : 2 * k ≤ n + 1) (hd2_lo : n < 2 * d ^ 2)
    (hd2_hi : 1_000_000 * d ^ 2 ≤ n * k) :
    let r : ℕ := Nat.ceil (10 * Real.sqrt ((n : ℝ) / (k : ℝ)))
    let q : ℕ := (d ^ 2 + n - 1) / n
    let pPow : ℕ := d / r
    1 ≤ r ∧ (r : ℝ) ≤ 11 * Real.sqrt ((n : ℝ) / (k : ℝ)) ∧
    100 * (n : ℝ) ≤ (r : ℝ) ^ 2 * (k : ℝ) ∧ pPow * (r - 1) ≤ d ∧
    1 ≤ q ∧ 15 * q ≤ d ∧ d ≤ n ∧ d ^ 2 ≤ q * n ∧ (q : ℝ) ≤ (d : ℝ) ^ 2 / (n : ℝ) + 1 := by
  intro r q pPow
  have hn_ge : 3_999_999 ≤ n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hsqrt_ge1 : 1 ≤ Real.sqrt ((n : ℝ) / (k : ℝ)) := by
    rw [Real.le_sqrt (by norm_num) (by positivity), one_pow, one_le_div hkpos]
    exact_mod_cast (by omega : k ≤ n)
  have hr_ge : 10 * Real.sqrt ((n : ℝ) / (k : ℝ)) ≤ (r : ℝ) := Nat.le_ceil _
  have hr_sq : 100 * (n : ℝ) ≤ (r : ℝ) ^ 2 * (k : ℝ) := by
    have hsq := pow_le_pow_left₀ (by positivity) hr_ge 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    have hmul := mul_le_mul_of_nonneg_right hsq (le_of_lt hkpos)
    rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hkpos)] at hmul; linarith
  have hd_ge : 1400 ≤ d := by nlinarith
  have hd_le_div : 1000 * d ≤ n := by
    have : (1000 * d) ^ 2 ≤ n ^ 2 := by nlinarith
    nlinarith
  have hq_ub : (q : ℝ) ≤ (d : ℝ) ^ 2 / (n : ℝ) + 1 := by
    have hnat : q * n ≤ d ^ 2 + n - 1 := by
      dsimp only [q]; rw [mul_comm]; exact Nat.mul_div_le (d ^ 2 + n - 1) n
    have hcast : (q : ℝ) * (n : ℝ) ≤ (d : ℝ) ^ 2 + (n : ℝ) := by
      exact_mod_cast (by omega : q * n ≤ d ^ 2 + n)
    rw [← le_div_iff₀ hnpos, show ((d : ℝ) ^ 2 + (n : ℝ)) / (n : ℝ) = (d : ℝ) ^ 2 / (n : ℝ) + 1 by
      field_simp [ne_of_gt hnpos]] at hcast; exact hcast
  have h15q : 15 * q ≤ d := by
    have h1 : (d : ℝ) ^ 2 / (n : ℝ) ≤ (d : ℝ) / 1000 := by
      rw [div_le_div_iff₀ hnpos (by norm_num)]
      cast_nlinarith
    exact_mod_cast (by cast_nlinarith : (15 : ℝ) * (q : ℝ) ≤ (d : ℝ))
  refine ⟨by exact_mod_cast le_of_lt (by linarith : (1 : ℝ) < (r : ℝ)),
    by linarith [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 10 * Real.sqrt ((n : ℝ) / (k : ℝ)) by
      positivity)], hr_sq, le_trans (Nat.mul_le_mul_left pPow (Nat.sub_le r 1))
      (Nat.div_mul_le_self d r), ?_, h15q, by omega, ?_, hq_ub⟩
  · dsimp only [q]; rw [Nat.le_div_iff_mul_le (by omega : 0 < n)]
    have : 1 ≤ d ^ 2 := by nlinarith
    omega
  · dsimp only [q]; have := Nat.div_add_mod (d ^ 2 + n - 1) n
    have := Nat.mod_lt (d ^ 2 + n - 1) (by omega : 0 < n)
    have := mul_comm ((d ^ 2 + n - 1) / n) n; omega

private theorem interior_ez_forty_q_le {n k d : ℕ}
    (hk : 2_000_000 ≤ k) (hkn : 2 * k ≤ n + 1) (hd2_lo : n < 2 * d ^ 2)
    (hd2_hi : 1_000_000 * d ^ 2 ≤ n * k) :
    let r : ℕ := Nat.ceil (10 * Real.sqrt ((n : ℝ) / (k : ℝ)))
    let q : ℕ := (d ^ 2 + n - 1) / n
    40 * q ≤ d / r := by
  intro r q
  obtain ⟨hr1, hr_ub, _, _, _, _, _, _, hq_ub⟩ := interior_ez_rq_bounds hk hkn hd2_lo hd2_hi
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hr1
  set S : ℝ := Real.sqrt ((n : ℝ) / (k : ℝ))
  have hS_pos : 0 < S := by dsimp only [S]; positivity
  have hratio : (d : ℝ) / (11 * S) ≤ (d : ℝ) / (r : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hrpos hr_ub
  have h1 : 40 * ((d : ℝ) ^ 2 / (n : ℝ)) ≤ (d : ℝ) / (22 * S) := by
    rw [show 40 * ((d : ℝ) ^ 2 / (n : ℝ)) = (40 * (d : ℝ) ^ 2) / (n : ℝ) by ring,
      div_le_div_iff₀ hnpos (by positivity)]
    have hdk : 1000 * (d : ℝ) ≤ Real.sqrt ((n : ℝ) * (k : ℝ)) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      cast_linarith
    have hsq_eq : S * Real.sqrt ((n : ℝ) * (k : ℝ)) = (n : ℝ) := by
      dsimp only [S]; rw [← Real.sqrt_mul (by positivity), show (n : ℝ) / (k : ℝ) *
        ((n : ℝ) * (k : ℝ)) = (n : ℝ) ^ 2 by field_simp [ne_of_gt hkpos],
        Real.sqrt_sq (le_of_lt hnpos)]
    have hmul : 1000 * (d : ℝ) * S ≤ (n : ℝ) := by
      rw [← hsq_eq, mul_comm S]; exact mul_le_mul_of_nonneg_right hdk (le_of_lt hS_pos)
    nlinarith
  have h2 : (41 : ℝ) ≤ (d : ℝ) / (22 * S) := by
    rw [le_div_iff₀ (by positivity)]
    have hk2m : (2_000_000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hnd : (n : ℝ) < 2 * (d : ℝ) ^ 2 := by exact_mod_cast hd2_lo
    have hdiv := div_le_div_of_nonneg_left (le_of_lt hnpos) (by norm_num : (0 : ℝ) < 2_000_000) hk2m
    have hsq : (41 * (22 * S)) ^ 2 ≤ (d : ℝ) ^ 2 := by
      dsimp only [S]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
    nlinarith
  have h40 : (40 * q : ℝ) * (r : ℝ) ≤ (d : ℝ) := by
    rw [← le_div_iff₀ hrpos]
    linarith [show (d : ℝ) / (11 * S) = (d : ℝ) / (22 * S) + (d : ℝ) / (22 * S) by ring]
  exact (Nat.le_div_iff_mul_le (Nat.lt_of_lt_of_le Nat.zero_lt_one hr1)).mpr (by exact_mod_cast h40)

private theorem fejer_damped_deg_and_bound {n d r pPow : ℕ} {p : ℝ[X]} {B θ₀ : ℝ}
    (hn : 0 < n) (hp : p.natDegree ≤ d) (hr : 1 ≤ r) (hp_deg : pPow * (r - 1) ≤ d)
    (hB : ∀ j ≤ n, |p.eval (j : ℝ)| ≤ B) :
    let P : ℝ[X] := (fejerPowPoly r pPow θ₀).comp (C (1 : ℝ) - C (2 / (n : ℝ)) * X)
    (p * P).natDegree ≤ 2 * d ∧ ∀ j ≤ n, |(p * P).eval (j : ℝ)| ≤ B := by
  intro P
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0 (Nat.zero_le n))
  set aff : ℝ[X] := C (1 : ℝ) - C (2 / (n : ℝ)) * X
  have haff_ev : ∀ y : ℝ, aff.eval y = 1 - 2 * y / (n : ℝ) := fun y => by
    simp only [aff, eval_sub, eval_mul, eval_C, eval_X]; ring
  constructor
  · have haff_deg : aff.natDegree ≤ 1 := by
      rw [show aff = C (1 : ℝ) + -(C (2 / (n : ℝ)) * X) by dsimp only [aff]; ring]
      refine le_trans (natDegree_add_le _ _) (max_le (by rw [natDegree_C]; omega) ?_)
      rw [natDegree_neg]; exact le_trans (natDegree_C_mul_le _ _) (by rw [natDegree_X])
    have hP_deg : P.natDegree ≤ d := le_trans natDegree_comp_le
      (le_trans (Nat.mul_le_mul (natDegree_fejerPowPoly_le hr pPow θ₀) haff_deg)
        (by linarith [Nat.mul_one (pPow * (r - 1))]))
    exact le_trans natDegree_mul_le (by omega)
  · intro j hj
    have ht := affine_mem_Icc_neg_one_one hn ⟨Nat.cast_nonneg j, by exact_mod_cast hj⟩
    rw [eval_mul, eval_comp, haff_ev, abs_mul,
      abs_of_nonneg (eval_fejerPowPoly_nonneg hr pPow θ₀ ht)]
    exact le_trans (mul_le_mul (hB j hj) (eval_fejerPowPoly_le_one hr pPow θ₀ ht)
      (eval_fejerPowPoly_nonneg hr pPow θ₀ ht) hB0) (by linarith)

private theorem abs_eval_fejer_damped_max_le {n k d : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ d) (hk : 2_000_000 ≤ k) (hkn : 2 * k ≤ n + 1)
    (hd2_lo : n < 2 * d ^ 2) (hd2_hi : 1_000_000 * d ^ 2 ≤ n * k) {B : ℝ}
    (hB : ∀ j ≤ n, |p.eval (j : ℝ)| ≤ B)
    {x₀ xStar : ℝ} (hx₀ : x₀ ∈ Set.Icc ((k : ℝ) / 2) ((n : ℝ) - (k : ℝ) / 2))
    (hxStar : xStar ∈ Set.Icc (0 : ℝ) (n : ℝ)) :
    let r : ℕ := Nat.ceil (10 * Real.sqrt ((n : ℝ) / (k : ℝ)))
    let P : ℝ[X] := (fejerPowPoly r (d / r) (Real.arccos (1 - 2 * x₀ / (n : ℝ)))).comp
      (C (1 : ℝ) - C (2 / (n : ℝ)) * X)
    (∀ x ∈ Set.Icc (0 : ℝ) (n : ℝ), |(p * P).eval x| ≤ |(p * P).eval xStar|) →
    |(p * P).eval xStar| ≤ (4 / 3 : ℝ) * B := by
  intro r P hmax
  have hn : 0 < n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0 (Nat.zero_le n))
  obtain ⟨hr1, _, hr_sq, hp_deg, hq1, h15q, hdn, hqd2, _⟩ :=
    interior_ez_rq_bounds hk hkn hd2_lo hd2_hi
  obtain ⟨hQ_deg, hQ_B⟩ := fejer_damped_deg_and_bound hn hp hr1 hp_deg hB
  set a : ℝ := 32 * (d : ℝ) ^ 2 / (n : ℝ)
  have ha_le : a + 1 / 2 ≤ (k : ℝ) / 32 := by
    have ha64 : a ≤ (k : ℝ) / 64 := by
      dsimp only [a]
      rw [div_le_div_iff₀ hnpos (by norm_num)]
      cast_nlinarith only [hd2_hi]
    cast_linarith only [hk, ha64]
  by_cases hint : xStar ∈ Set.Icc (a + 1 / 2) ((n : ℝ) - (a + 1 / 2))
  · have hda : 4 * ((2 * d : ℕ) : ℝ) ^ 2 ≤ a * ((n : ℝ) - a) := by
      have hkn' : k ≤ n := by omega
      have hmul : a * ((n : ℝ) / 2) = 16 * (d : ℝ) ^ 2 := by
        dsimp only [a]; field_simp [ne_of_gt hnpos]; ring
      cast_nlinarith only [ha_le, hkn', hmul, show (0 : ℝ) ≤ a by positivity]
    exact abs_eval_le_four_thirds_mul_of_interior_max hQ_deg (by omega) hQ_B
      (by positivity) hda hint hmax
  · have hbdy : xStar ≤ (k : ℝ) / 32 ∨ (n : ℝ) - (k : ℝ) / 32 ≤ xStar := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hint
      exact hint.elim (fun h1 => Or.inl (by linarith)) (fun h2 => Or.inr (by linarith))
    have ht := affine_mem_Icc_neg_one_one hn hxStar
    have haff : (C (1 : ℝ) - C (2 / (n : ℝ)) * X).eval xStar = 1 - 2 * xStar / (n : ℝ) := by
      simp only [eval_sub, eval_mul, eval_C, eval_X]; ring
    rw [eval_mul, eval_comp, haff, abs_mul,
      abs_of_nonneg (eval_fejerPowPoly_nonneg hr1 (d / r) _ ht)]
    have hprod := mul_le_mul (abs_eval_le_exp_coppersmith_rivlin hp hq1 h15q hdn hqd2 hB hxStar)
      (fejerPowPoly_boundary_le (p := d / r) (by omega) hkn hr1 hr_sq hx₀ hxStar hbdy)
      (eval_fejerPowPoly_nonneg hr1 (d / r) _ ht) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right
      (exp_mul_inv_25_pow_le_one (interior_ez_forty_q_le hk hkn hd2_lo hd2_hi)) hB0]

/-- Generalized interior Ehlich–Zeller boundedness: if `p` has degree at most `d`,
`2_000_000 ≤ k`, `2 * k ≤ n + 1`, `n < 2 * d ^ 2`, `1_000_000 * d ^ 2 ≤ n * k`, and
`|p(j)| ≤ B` on `{0, …, n}`, then `|p(x₀)| ≤ (8 / 3) * B` for every `x₀ ∈ [k / 2, n - k / 2]`. -/
public theorem abs_eval_le_eight_thirds_of_interior {n k d : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ d) (hk : 2_000_000 ≤ k) (hkn : 2 * k ≤ n + 1)
    (hd2_lo : n < 2 * d ^ 2) (hd2_hi : 1_000_000 * d ^ 2 ≤ n * k) {B : ℝ}
    (hB : ∀ j ≤ n, |p.eval (j : ℝ)| ≤ B)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc ((k : ℝ) / 2) ((n : ℝ) - (k : ℝ) / 2)) :
    |p.eval x₀| ≤ (8 / 3 : ℝ) * B := by
  have hn : 0 < n := by omega
  obtain ⟨hr1, _, _, _, _, _, _, _, _⟩ := interior_ez_rq_bounds hk hkn hd2_lo hd2_hi
  set r : ℕ := Nat.ceil (10 * Real.sqrt ((n : ℝ) / (k : ℝ)))
  set θ₀ : ℝ := Real.arccos (1 - 2 * x₀ / (n : ℝ))
  set aff : ℝ[X] := C (1 : ℝ) - C (2 / (n : ℝ)) * X
  set P : ℝ[X] := (fejerPowPoly r (d / r) θ₀).comp aff
  obtain ⟨xStar, hxStar, hmax⟩ := exists_max_abs_eval_Icc (p * P) (Nat.cast_nonneg n)
  have hQ_max := abs_eval_fejer_damped_max_le hp hk hkn hd2_lo hd2_hi hB hx₀ hxStar hmax
  have hx₀Icc : x₀ ∈ Set.Icc (0 : ℝ) (n : ℝ) :=
    ⟨by linarith [hx₀.left, Nat.cast_nonneg (α := ℝ) k],
      by linarith [hx₀.right, Nat.cast_nonneg (α := ℝ) k]⟩
  have ht₀ := affine_mem_Icc_neg_one_one hn hx₀Icc
  have haff_x₀ : aff.eval x₀ = 1 - 2 * x₀ / (n : ℝ) := by
    simp only [aff, eval_sub, eval_mul, eval_C, eval_X]; ring
  have hQ_x₀ : |(p * P).eval x₀| ≤ (4 / 3 : ℝ) * B := le_trans (hmax x₀ hx₀Icc) hQ_max
  have hP_x₀ : (1 / 2 : ℝ) ≤ (fejerPowPoly r (d / r) θ₀).eval (1 - 2 * x₀ / (n : ℝ)) := by
    rw [← Real.cos_arccos ht₀.left ht₀.right]
    exact half_le_eval_fejerPowPoly_cos hr1 (d / r) θ₀
  rw [eval_mul, eval_comp, haff_x₀, abs_mul,
    abs_of_nonneg (eval_fejerPowPoly_nonneg hr1 (d / r) θ₀ ht₀)] at hQ_x₀
  have hhalf := mul_le_mul_of_nonneg_left hP_x₀ (abs_nonneg (p.eval x₀))
  linarith

private theorem mul_mul_sq_le_of_deriv_large_k {n k d : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ d) (hk : 2_000_000 ≤ k) (hkn : 2 * k ≤ n + 1)
    {B δ ξ : ℝ} (hδ0 : 0 < δ) (hδB : δ ≤ B)
    (hB : ∀ j ≤ n, |p.eval (j : ℝ)| ≤ B)
    (hξ : ξ ∈ Set.Icc ((k : ℝ) - 1) ((n : ℝ) - (k : ℝ) + 1))
    (hderiv : δ ≤ |p.derivative.eval ξ|) :
    (n : ℝ) * (k : ℝ) * δ ^ 2 ≤ 6_000_000 * B ^ 2 * (d : ℝ) ^ 2 := by
  have hnpos : 0 < n := by omega
  have hkr : (2_000_000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hnr : 2 * (k : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hkn
  by_cases hdeg_lo : 2 * d ^ 2 ≤ n
  · have hM : ∀ x ∈ Set.Icc (0 : ℝ) (n : ℝ), |p.eval x| ≤ 2 * B := fun x hx => by
      have := Polynomial.sub_mul_abs_eval_le_of_forall_nat hp hnpos hB hx
      cast_nlinarith [abs_nonneg (p.eval x)]
    have hbern := sqrt_mul_abs_eval_derivative_le_Icc hp (by exact_mod_cast hnpos) hM
      (x := ξ) ⟨by linarith [hξ.left], by linarith [hξ.right]⟩
    rw [sub_zero] at hbern
    have hprod : (n : ℝ) * (k : ℝ) / 4 ≤ ξ * ((n : ℝ) - ξ) := by
      rcases le_total ξ ((n : ℝ) / 2) with _ | _ <;> nlinarith [hξ.left, hξ.right]
    have hsq := pow_le_pow_left₀ (by positivity)
      (le_trans (mul_le_mul (Real.sqrt_le_sqrt hprod) hderiv (le_of_lt hδ0) (Real.sqrt_nonneg _))
        hbern) 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq; nlinarith
  · by_cases hdeg_hi : 1_000_000 * d ^ 2 ≤ n * k
    · have hbern := sqrt_mul_abs_eval_derivative_le_Icc hp (by linarith)
        (fun x hx => abs_eval_le_eight_thirds_of_interior hp hk hkn
          (Nat.lt_of_not_le hdeg_lo) hdeg_hi hB hx)
        (x := ξ) ⟨by linarith [hξ.left], by linarith [hξ.right]⟩
      have hprod : (n : ℝ) * (k : ℝ) / 32 ≤
          (ξ - (k : ℝ) / 2) * (((n : ℝ) - (k : ℝ) / 2) - ξ) := by
        rcases le_total (ξ - (k : ℝ) / 2) ((n : ℝ) / 8) with _ | _ <;>
          nlinarith [hξ.left, hξ.right]
      have hsq := pow_le_pow_left₀ (by positivity)
        (le_trans (mul_le_mul (Real.sqrt_le_sqrt hprod) hderiv (le_of_lt hδ0) (Real.sqrt_nonneg _))
          hbern) 2
      rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq; nlinarith
    · have hlt := Nat.lt_of_not_le hdeg_hi
      cast_nlinarith [show δ ^ 2 ≤ B ^ 2 by nlinarith]

/-- Univariate Paturi lower-bound core: if `p` has degree at most `d`, `|p(j)| ≤ B` on `{0, …, n}`,
and `|p'(ξ)| ≥ δ` at some `ξ ∈ [k - 1, n - k + 1]` with `1 ≤ k`, `2 * k ≤ n + 1`, and
`0 < δ ≤ B`, then `n * k * δ ^ 2 ≤ 6_000_000 * B ^ 2 * d ^ 2`. -/
public theorem mul_mul_sq_le_of_deriv_at_interior {n k d : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ d) (hk : 1 ≤ k) (hkn : 2 * k ≤ n + 1)
    {B δ ξ : ℝ} (hδ0 : 0 < δ) (hδB : δ ≤ B)
    (hB : ∀ j ≤ n, |p.eval (j : ℝ)| ≤ B)
    (hξ : ξ ∈ Set.Icc ((k : ℝ) - 1) ((n : ℝ) - (k : ℝ) + 1))
    (hderiv : δ ≤ |p.derivative.eval ξ|) :
    (n : ℝ) * (k : ℝ) * δ ^ 2 ≤ 6_000_000 * B ^ 2 * (d : ℝ) ^ 2 := by
  by_cases hk_small : k < 2_000_000
  · have hnpos : 0 < n := by omega
    have hξ0n : ξ ∈ Set.Icc (0 : ℝ) (n : ℝ) :=
      ⟨by cast_linarith [hξ.left], by cast_linarith [hξ.right]⟩
    have hIcc : ∀ j ≤ n, p.eval (j : ℝ) ∈ Set.Icc (-B) B := fun j hj => abs_le.mp (hB j hj)
    have hmk := Polynomial.mul_le_sq_mul_of_le_abs_eval_derivative hp hnpos hIcc hξ0n
      (le_of_lt hδ0) hderiv
    have h1 : δ * (n : ℝ) ≤ 3 * B * (d : ℝ) ^ 2 := by nlinarith
    have hB0 : 0 ≤ B := le_trans (le_of_lt hδ0) hδB
    have hkr : (k : ℝ) ≤ 2_000_000 := by exact_mod_cast le_of_lt hk_small
    have hstep1 : (n : ℝ) * (k : ℝ) * δ ^ 2 ≤ 3 * (k : ℝ) * δ * B * (d : ℝ) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (k : ℝ) * δ)
      linarith
    have hstep2 : (k : ℝ) * δ ≤ 2_000_000 * B := by nlinarith
    have hstep3 := mul_le_mul_of_nonneg_right hstep2 (by positivity : (0 : ℝ) ≤ 3 * B * (d : ℝ) ^ 2)
    linarith
  · exact mul_mul_sq_le_of_deriv_large_k hp (Nat.le_of_not_lt hk_small) hkn hδ0 hδB hB hξ hderiv

/-! ### Section 4: Paturi Lower Bound, Fejér-Bump Upper Bound, and Tight Characterization -/

/-- Paturi's transition parameter `Γ(n, a)`: the maximum of `min (j + 1) (n - j)` over all
adjacent Hamming weight transitions `a j ≠ a (j + 1)` with `j < n` (and `0` if `a` is constant
on `{0, …, n}`). -/
@[expose]
public def transitionParam (n : ℕ) (a : ℕ → Bool) : ℕ :=
  ((range n).filter (fun j => a j ≠ a (j + 1))).sup (fun j => min (j + 1) (n - j))

/-- The transition parameter satisfies `2 * transitionParam n a ≤ n + 1`. -/
public theorem two_mul_transitionParam_le (n : ℕ) (a : ℕ → Bool) :
    2 * transitionParam n a ≤ n + 1 := by
  have h : transitionParam n a ≤ (n + 1) / 2 := Finset.sup_le fun j _ => by omega
  omega

/-- A positive transition parameter is witnessed by an adjacent weight transition `a j ≠ a (j + 1)`
with `min (j + 1) (n - j) = transitionParam n a`. -/
public theorem exists_transition_of_transitionParam_pos {n : ℕ} {a : ℕ → Bool}
    (hpos : 0 < transitionParam n a) :
    ∃ j < n, a j ≠ a (j + 1) ∧ min (j + 1) (n - j) = transitionParam n a := by
  set s := (range n).filter (fun j => a j ≠ a (j + 1))
  have hsne : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0 : transitionParam n a = 0 := by simp only [transitionParam, s, h, sup_empty]; rfl
    omega
  obtain ⟨j, hj, hsup⟩ := Finset.exists_mem_eq_sup s hsne (fun j => min (j + 1) (n - j))
  rw [mem_filter, mem_range] at hj
  exact ⟨j, hj.left, hj.right, hsup.symm⟩

/-- A symmetric profile `a` is constant on the middle plateau
`[transitionParam n a, n - transitionParam n a]`. -/
public theorem eq_of_transitionParam_le {n : ℕ} {a : ℕ → Bool} {j : ℕ}
    (hlo : transitionParam n a ≤ j) (hhi : j ≤ n - transitionParam n a) :
    a j = a (transitionParam n a) := by
  induction j, hlo using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have heq : a m = a (m + 1) := by
      by_contra hne
      have hmem : m ∈ (range n).filter (fun i => a i ≠ a (i + 1)) :=
        mem_filter.mpr ⟨mem_range.mpr (by omega), hne⟩
      have hle : min (m + 1) (n - m) ≤ transitionParam n a :=
        Finset.le_sup (f := fun i => min (i + 1) (n - i)) hmem
      omega
    rw [← heq, ih (by omega)]

/-- For `1 ≤ t ≤ n`, the transition parameter of the threshold profile `fun j => decide (t ≤ j)`
is `min t (n - t + 1)`. -/
public theorem transitionParam_threshold {n t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n) :
    transitionParam n (fun j => decide (t ≤ j)) = min t (n - t + 1) := by
  have hfilt : (range n).filter (fun j => decide (t ≤ j) ≠ decide (t ≤ j + 1)) = {t - 1} := by
    ext j; simp only [mem_filter, mem_range, mem_singleton]
    constructor
    · rintro ⟨_, hne⟩
      by_cases h1 : t ≤ j <;> by_cases h2 : t ≤ j + 1
      · simp only [h1, h2, decide_true, ne_eq, not_true_eq_false] at hne
      · omega
      · omega
      · simp only [h1, h2, decide_false, ne_eq, not_true_eq_false] at hne
    · rintro rfl; refine ⟨by omega, ?_⟩
      have h1 : ¬(t ≤ t - 1) := by omega
      have h2 : t ≤ t - 1 + 1 := by omega
      simp only [h1, h2, decide_false, decide_true, ne_eq, Bool.false_eq_true, not_false_eq_true]
  unfold transitionParam; rw [hfilt, sup_singleton]
  rw [show t - 1 + 1 = t by omega, show n - (t - 1) = n - t + 1 by omega]

/-- Paturi's lower bound for every symmetric Boolean function: if `a (weight x) = f x` and
`ε < 1 / 2`, then
`(1 - 2 * ε) ^ 2 * n * Γ(n, a) ≤ 6_000_000 * (1 + ε) ^ 2 * (approxDegree ε f) ^ 2`. -/
public theorem paturi_approxDegree_lower_bound {n : ℕ} {f : BooleanFunction n}
    {a : ℕ → Bool} (ha : ∀ x : BitString n, a (weight x) = f x)
    {ε : ℝ≥0} (hε : (ε : ℝ) < 1 / 2) :
    (1 - 2 * (ε : ℝ)) ^ 2 * (n : ℝ) * (transitionParam n a : ℝ) ≤
      6_000_000 * (1 + (ε : ℝ)) ^ 2 * (approxDegree ε f : ℝ) ^ 2 := by
  set Γ := transitionParam n a
  by_cases hΓ : Γ = 0
  · simp only [hΓ, Nat.cast_zero, mul_zero]; positivity
  have hΓpos : 0 < Γ := Nat.pos_of_ne_zero hΓ
  obtain ⟨j, hjn, hne, hmin⟩ := exists_transition_of_transitionParam_pos hΓpos
  obtain ⟨q, hq_deg, hq_approx⟩ := exists_univariate_approx_of_isSymmetric ha ε
  have hB : ∀ m ≤ n, |q.eval (m : ℝ)| ≤ 1 + (ε : ℝ) := fun m hm => by
    have hbm : |bitVal ℝ (a m)| ≤ 1 := by cases a m <;> norm_num [bitVal]
    have h1 := abs_le.mp (hq_approx m hm); have h2 := abs_le.mp hbm
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hjump : 1 - 2 * (ε : ℝ) ≤ |q.eval ((j : ℝ) + 1) - q.eval (j : ℝ)| := by
    have ha1 := abs_le.mp (hq_approx j (le_of_lt hjn))
    have ha2 := abs_le.mp (by simpa only [Nat.cast_add, Nat.cast_one] using hq_approx (j + 1) hjn)
    cases h1 : a j <;> cases h2 : a (j + 1)
    · exfalso; exact hne (by rw [h1, h2])
    · simp only [h1, h2, bitVal, Bool.false_eq_true, ↓reduceIte] at ha1 ha2
      exact le_trans (by linarith) (le_abs_self _)
    · simp only [h1, h2, bitVal, Bool.false_eq_true, ↓reduceIte] at ha1 ha2
      exact le_trans (by linarith) (neg_le_abs _)
    · exfalso; exact hne (by rw [h1, h2])
  have hdiffq : Differentiable ℝ (fun x => q.eval x) := fun x => (q.hasDerivAt x).differentiableAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (fun x => q.eval x)
    (by linarith : (j : ℝ) < (j : ℝ) + 1) hdiffq.continuous.continuousOn hdiffq.differentiableOn
  have hderiv_eq : q.derivative.eval ξ = q.eval ((j : ℝ) + 1) - q.eval (j : ℝ) := by
    have hd : deriv (fun x => q.eval x) ξ = q.derivative.eval ξ := (q.hasDerivAt ξ).deriv
    rw [← hd, hslope]; ring
  have hξ_mem : ξ ∈ Set.Icc ((Γ : ℝ) - 1) ((n : ℝ) - (Γ : ℝ) + 1) := by
    have h1 : Γ ≤ j + 1 := by omega
    have h2 : j + Γ ≤ n := by omega
    exact ⟨by cast_linarith [hξ.left], by cast_linarith [hξ.right]⟩
  have hcore := mul_mul_sq_le_of_deriv_at_interior hq_deg hΓpos (two_mul_transitionParam_le n a)
    (by linarith : 0 < 1 - 2 * (ε : ℝ)) (by linarith [ε.coe_nonneg] : 1 - 2 * (ε : ℝ) ≤ 1 + (ε : ℝ))
    hB hξ_mem (by rw [hderiv_eq]; exact hjump)
  linarith

private noncomputable def gridAngle (n m : ℕ) : ℝ :=
  Real.arccos (1 - 2 * (m : ℝ) / (n : ℝ))

private theorem gridAngle_zero (n : ℕ) : gridAngle n 0 = 0 := by
  simp only [gridAngle, Nat.cast_zero, mul_zero, zero_div, sub_zero, Real.arccos_one]

private theorem gridAngle_nonneg (n m : ℕ) : 0 ≤ gridAngle n m := Real.arccos_nonneg _

private theorem gridAngle_le_pi (n m : ℕ) : gridAngle n m ≤ Real.pi := Real.arccos_le_pi _

private theorem cos_gridAngle {n m : ℕ} (hn : 0 < n) (hm : m ≤ n) :
    Real.cos (gridAngle n m) = 1 - 2 * (m : ℝ) / (n : ℝ) := by
  have hmem := affine_mem_Icc_neg_one_one hn (x := (m : ℝ))
    ⟨Nat.cast_nonneg m, by exact_mod_cast hm⟩
  exact Real.cos_arccos hmem.left hmem.right

private theorem gridAngle_mono {n a b : ℕ} (hab : a ≤ b) : gridAngle n a ≤ gridAngle n b := by
  have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  exact Real.arccos_le_arccos (by gcongr)

private theorem fejerKernel_le_ten_div {r : ℕ} (hr : 1 ≤ r) {t : ℝ}
    (ht0 : 0 < t) (htpi : t ≤ Real.pi) : fejerKernel r t ≤ 10 / ((r : ℝ) ^ 2 * t ^ 2) := by
  have hsin : t / Real.pi ≤ Real.sin (t / 2) := by
    linarith [Real.mul_le_sin (by linarith) (by linarith : t / 2 ≤ Real.pi / 2),
      show 2 / Real.pi * (t / 2) = t / Real.pi by ring]
  have hcos : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
    have h := Real.cos_two_mul (t / 2); rw [show 2 * (t / 2) = t by ring] at h
    nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
  have hpi2 : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
  have hsq : t ^ 2 / 5 ≤ 1 - Real.cos t := by
    have hnn : 0 ≤ t / Real.pi := div_nonneg (le_of_lt ht0) (le_of_lt Real.pi_pos)
    have h2 : t ^ 2 / 5 ≤ 2 * (t / Real.pi) ^ 2 := by
      rw [div_pow, mul_div_assoc', div_le_div_iff₀ (by norm_num) (sq_pos_of_pos Real.pi_pos)]
      nlinarith [sq_nonneg t]
    nlinarith
  have hpos : 0 < 1 - Real.cos t := lt_of_lt_of_le (by positivity) hsq
  refine le_trans (fejerKernel_le_div hr hpos) ?_
  have hrpos : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
  rw [div_le_div_iff₀ (mul_pos hrpos hpos) (mul_pos hrpos (sq_pos_of_pos ht0))]; nlinarith

private theorem gridAngle_le_pi_div_two {n m : ℕ} (hn : 0 < n) (hm : 2 * m ≤ n) :
    gridAngle n m ≤ Real.pi / 2 := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [← Real.arccos_zero]
  exact Real.arccos_le_arccos (sub_nonneg.mpr ((div_le_one hnpos).mpr (by exact_mod_cast hm)))

private theorem arccos_grid_sep {n Γ a b : ℕ} (hΓ : 1 ≤ Γ) (hΓn : 16 * Γ ≤ n)
    (hab : a < b) (hbΓ : b ≤ Γ) :
    ((b : ℝ) - (a : ℝ)) / Real.sqrt ((n : ℝ) * (Γ : ℝ)) ≤ gridAngle n b - gridAngle n a := by
  have hn : 0 < n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hΓpos : (0 : ℝ) < (Γ : ℝ) := by exact_mod_cast hΓ
  have hθab : gridAngle n a ≤ gridAngle n b := gridAngle_mono (le_of_lt hab)
  have hcos_diff : 2 * ((b : ℝ) - (a : ℝ)) / (n : ℝ) =
      2 * Real.sin ((gridAngle n a + gridAngle n b) / 2) *
        Real.sin ((gridAngle n b - gridAngle n a) / 2) := by
    rw [show 2 * ((b : ℝ) - (a : ℝ)) / (n : ℝ) = Real.cos (gridAngle n a) - Real.cos (gridAngle n b)
        by rw [cos_gridAngle hn (by omega), cos_gridAngle hn (by omega)]; ring,
      Real.cos_sub_cos,
      show (gridAngle n a - gridAngle n b) / 2 = -((gridAngle n b - gridAngle n a) / 2) by ring,
      Real.sin_neg]; ring
  have hsin1 := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [gridAngle_nonneg n a, gridAngle_nonneg n b, Real.pi_pos])
    (gridAngle_le_pi_div_two hn (by omega))
    (by linarith : (gridAngle n a + gridAngle n b) / 2 ≤ gridAngle n b)
  have hsinb : Real.sin (gridAngle n b) ≤ 2 * Real.sqrt ((Γ : ℝ) / (n : ℝ)) := by
    rw [gridAngle, Real.sin_arccos]
    have hbr : (b : ℝ) / (n : ℝ) ≤ (Γ : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hbΓ) (le_of_lt hnpos)
    have h1 : 1 - (1 - 2 * (b : ℝ) / (n : ℝ)) ^ 2 ≤ 4 * ((Γ : ℝ) / (n : ℝ)) := by
      have : 2 * (b : ℝ) / (n : ℝ) = 2 * ((b : ℝ) / (n : ℝ)) := by ring
      nlinarith [sq_nonneg ((b : ℝ) / (n : ℝ))]
    refine le_trans (Real.sqrt_le_sqrt h1) ?_
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hbound : 2 * ((b : ℝ) - (a : ℝ)) / (n : ℝ) ≤
      2 * Real.sqrt ((Γ : ℝ) / (n : ℝ)) * (gridAngle n b - gridAngle n a) := by
    linarith [mul_le_mul (le_trans hsin1 hsinb)
      (Real.sin_le (by linarith : 0 ≤ (gridAngle n b - gridAngle n a) / 2))
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
        (by linarith [gridAngle_nonneg n a, gridAngle_le_pi n b])) (by positivity)]
  have hsq_id : Real.sqrt ((Γ : ℝ) / (n : ℝ)) * (n : ℝ) = Real.sqrt ((n : ℝ) * (Γ : ℝ)) := by
    rw [Real.sqrt_div (le_of_lt hΓpos), Real.sqrt_mul (le_of_lt hnpos)]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hnpos)]; rw [Real.sq_sqrt (le_of_lt hnpos)]
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (mul_pos hnpos hΓpos)), ← hsq_id]
  have hmul := mul_le_mul_of_nonneg_right hbound (le_of_lt hnpos)
  rw [div_mul_cancel₀ _ (ne_of_gt hnpos)] at hmul; linarith

private theorem sum_inv_sq_le_two {s : Finset ℕ} (hs : ∀ d ∈ s, 1 ≤ d) :
    ∑ d ∈ s, (1 : ℝ) / ((d : ℝ) ^ 2) ≤ 2 := by
  set M := s.sup id + 1
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun d hd =>
    mem_Ico.mpr ⟨hs d hd, Nat.lt_succ_of_le (Finset.le_sup (f := id) hd)⟩) fun _ _ _ =>
      by positivity) ?_
  by_cases hM : M ≤ 1
  · rw [Ico_eq_empty (by omega), sum_empty]; norm_num
  · rw [sum_eq_sum_Ico_succ_bot (by omega : 1 < M)]
    have htail := sum_Ico_inv_sq_le (a := 2) (b := M) (le_refl 2) (by omega)
    norm_num at htail ⊢; linarith

private theorem fejerKernel_grid_diff_le {n Γ r a b j : ℕ} (hΓ : 1 ≤ Γ) (hΓn : 16 * Γ ≤ n)
    (hr : 1 ≤ r) (hab : a < b) (hbΓ : b ≤ Γ) (hbj : b ≤ j) :
    fejerKernel r (gridAngle n j - gridAngle n a) ≤
      10 * (n : ℝ) * (Γ : ℝ) / (r : ℝ) ^ 2 * (1 / (((b - a : ℕ) : ℝ) ^ 2)) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hΓpos : (0 : ℝ) < (Γ : ℝ) := by exact_mod_cast hΓ
  have hsep := arccos_grid_sep hΓ hΓn hab hbΓ
  have hmono : gridAngle n b ≤ gridAngle n j := gridAngle_mono hbj
  set t := gridAngle n j - gridAngle n a
  have hba_pos : (0 : ℝ) < ((b - a : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < b - a)
  have hlow : ((b - a : ℕ) : ℝ) / Real.sqrt ((n : ℝ) * (Γ : ℝ)) ≤ t := by
    rw [Nat.cast_sub (le_of_lt hab)]; linarith
  refine le_trans (fejerKernel_le_ten_div hr (lt_of_lt_of_le (by positivity) hlow)
    (by linarith [gridAngle_le_pi n j, gridAngle_nonneg n a])) ?_
  have hrpos : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
  have hsq : (((b - a : ℕ) : ℝ) ^ 2) / ((n : ℝ) * (Γ : ℝ)) ≤ t ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hlow 2
    rwa [div_pow, Real.sq_sqrt (by positivity)] at h1
  rw [show 10 * (n : ℝ) * (Γ : ℝ) / (r : ℝ) ^ 2 * (1 / (((b - a : ℕ) : ℝ) ^ 2)) =
      10 / ((r : ℝ) ^ 2 * ((((b - a : ℕ) : ℝ) ^ 2) / ((n : ℝ) * (Γ : ℝ)))) by
    field_simp [ne_of_gt hrpos, ne_of_gt hnpos, ne_of_gt hΓpos, ne_of_gt hba_pos]]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)

private theorem sum_inv_sq_reindexed_le {s : Finset ℕ} {g : ℕ → ℕ}
    (hinj : ∀ a ∈ s, ∀ b ∈ s, g a = g b → a = b) (hpos : ∀ a ∈ s, 1 ≤ g a) {C : ℝ} (hC : 0 ≤ C) :
    ∑ m ∈ s, C * (1 / ((g m : ℝ) ^ 2)) ≤ 2 * C := by
  rw [← mul_sum, ← sum_image (f := fun d : ℕ => (1 : ℝ) / ((d : ℝ) ^ 2)) hinj, mul_comm 2 C]
  exact mul_le_mul_of_nonneg_left (sum_inv_sq_le_two fun d hd => by
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hd; exact hpos m hm) hC

private theorem fejer_leakage_diff_sum_le {n Γ r j : ℕ} (hΓ : 1 ≤ Γ) (hΓn : 16 * Γ ≤ n)
    (hr : 1 ≤ r) :
    ∑ m ∈ (range Γ).erase j, fejerKernel r (gridAngle n j - gridAngle n m) ≤
      40 * (n : ℝ) * (Γ : ℝ) / (r : ℝ) ^ 2 := by
  set C : ℝ := 10 * (n : ℝ) * (Γ : ℝ) / (r : ℝ) ^ 2
  have hCnn : 0 ≤ C := by positivity
  have h4C : 4 * C = 40 * (n : ℝ) * (Γ : ℝ) / (r : ℝ) ^ 2 := by
    dsimp only [C]
    ring
  by_cases hjΓ : j ≤ Γ
  · rw [← sum_filter_add_sum_filter_not ((range Γ).erase j) (· < j)]
    set sLo := ((range Γ).erase j).filter (· < j)
    set sHi := ((range Γ).erase j).filter (fun m => ¬m < j)
    have hLo : ∑ m ∈ sLo, fejerKernel r (gridAngle n j - gridAngle n m) ≤ 2 * C :=
      le_trans (sum_le_sum fun m hm =>
        fejerKernel_grid_diff_le hΓ hΓn hr (mem_filter.mp hm).right hjΓ (le_refl j))
        (sum_inv_sq_reindexed_le (g := fun m => j - m) (fun a ha b hb h => by
          have := (mem_filter.mp ha).right
          have := (mem_filter.mp hb).right
          omega)
          (fun a ha => by
            have := (mem_filter.mp ha).right
            omega) hCnn)
    have hHi : ∑ m ∈ sHi, fejerKernel r (gridAngle n j - gridAngle n m) ≤ 2 * C :=
      le_trans (sum_le_sum fun m hm => by
        have hmem := mem_filter.mp hm
        have her := mem_erase.mp hmem.left
        rw [← fejerKernel_neg, neg_sub]
        exact fejerKernel_grid_diff_le hΓ hΓn hr (by omega)
          (le_of_lt (mem_range.mp her.right)) (le_refl m))
        (sum_inv_sq_reindexed_le (g := fun m => m - j) (fun a ha b hb h => by
          have := (mem_filter.mp ha).right
          have := (mem_filter.mp hb).right
          omega)
          (fun a ha => by
            have hmem := mem_filter.mp ha
            have := (mem_erase.mp hmem.left).left
            omega) hCnn)
    linarith
  · have hsum : ∑ m ∈ (range Γ).erase j, fejerKernel r (gridAngle n j - gridAngle n m) ≤ 2 * C :=
      le_trans (sum_le_sum fun m hm =>
        fejerKernel_grid_diff_le hΓ hΓn hr (mem_range.mp (mem_erase.mp hm).right)
          (le_refl Γ) (by omega))
        (sum_inv_sq_reindexed_le (g := fun m => Γ - m) (fun a ha b hb h => by
          have := mem_range.mp (mem_erase.mp ha).right
          have := mem_range.mp (mem_erase.mp hb).right
          omega)
          (fun a ha => by
            have := mem_range.mp (mem_erase.mp ha).right
            omega) hCnn)
    linarith

private theorem fejer_leakage_add_sum_le {n Γ r j : ℕ} (hΓ : 1 ≤ Γ) (hΓn : 16 * Γ ≤ n)
    (hr : 1 ≤ r) (hjn : j ≤ n) :
    ∑ m ∈ Ico 1 Γ, fejerKernel r (gridAngle n j + gridAngle n m) ≤
      20 * (n : ℝ) * (Γ : ℝ) / (r : ℝ) ^ 2 := by
  have hn : 0 < n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hΓpos : (0 : ℝ) < (Γ : ℝ) := by exact_mod_cast hΓ
  have hrpos : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
  by_cases hj : 2 * j ≤ n
  · have hθj_pi2 := gridAngle_le_pi_div_two hn hj
    set C : ℝ := 10 * (n : ℝ) * (Γ : ℝ) / (r : ℝ) ^ 2
    have hsum := sum_inv_sq_reindexed_le (s := Ico 1 Γ) (g := fun m => m) (fun _ _ _ _ h => h)
      (fun d hd => (mem_Ico.mp hd).left) (C := C) (by positivity)
    have hterm : ∑ m ∈ Ico 1 Γ, fejerKernel r (gridAngle n j + gridAngle n m) ≤
        ∑ m ∈ Ico 1 Γ, C * (1 / ((m : ℝ) ^ 2)) := sum_le_sum fun m hm => by
      have hm1 : 1 ≤ m := (mem_Ico.mp hm).left; have hmΓ : m < Γ := (mem_Ico.mp hm).right
      have hsep := arccos_grid_sep hΓ hΓn (a := 0) (b := m) (by omega) (le_of_lt hmΓ)
      rw [gridAngle_zero, Nat.cast_zero, sub_zero, sub_zero] at hsep
      have hθm_pi2 := gridAngle_le_pi_div_two hn (by omega : 2 * m ≤ n)
      set t := gridAngle n j + gridAngle n m
      have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
      have hlow : (m : ℝ) / Real.sqrt ((n : ℝ) * (Γ : ℝ)) ≤ t := by linarith [gridAngle_nonneg n j]
      refine le_trans (fejerKernel_le_ten_div hr (lt_of_lt_of_le (by positivity) hlow)
        (by linarith)) ?_
      have hsq : (m : ℝ) ^ 2 / ((n : ℝ) * (Γ : ℝ)) ≤ t ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hlow 2
        rwa [div_pow, Real.sq_sqrt (by positivity)] at h1
      rw [show C * (1 / ((m : ℝ) ^ 2)) =
          10 / ((r : ℝ) ^ 2 * ((m : ℝ) ^ 2 / ((n : ℝ) * (Γ : ℝ)))) by
        dsimp only [C]; field_simp [ne_of_gt hrpos, ne_of_gt hnpos, ne_of_gt hΓpos, ne_of_gt hmpos]]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    linarith [show 2 * C = 20 * (n : ℝ) * (Γ : ℝ) / (r : ℝ) ^ 2 by dsimp only [C]; ring]
  · have hcj_le : Real.cos (gridAngle n j) ≤ 0 := by
      rw [cos_gridAngle hn hjn, sub_nonpos, one_le_div hnpos]; exact_mod_cast (by omega : n ≤ 2 * j)
    have hterm : ∀ m ∈ Ico 1 Γ, fejerKernel r (gridAngle n j + gridAngle n m) ≤ 2 / (r : ℝ) ^ 2 :=
      fun m hm => by
        have hmΓ : m < Γ := (mem_Ico.mp hm).right
        have hcm_ge : 0 ≤ Real.cos (gridAngle n m) := by
          rw [cos_gridAngle hn (by omega), sub_nonneg, div_le_one hnpos]
          exact_mod_cast (by omega : 2 * m ≤ n)
        have hsj := Real.sin_nonneg_of_nonneg_of_le_pi (gridAngle_nonneg n j) (gridAngle_le_pi n j)
        have hsm := Real.sin_nonneg_of_nonneg_of_le_pi (gridAngle_nonneg n m) (gridAngle_le_pi n m)
        have hcos_le : Real.cos (gridAngle n j + gridAngle n m) ≤ 0 := by
          rw [Real.cos_add]; nlinarith
        refine le_trans (fejerKernel_le_div hr (by linarith)) ?_
        rw [div_le_div_iff₀ (by nlinarith) hrpos]; nlinarith
    have hcard : (#(Ico 1 Γ) : ℝ) ≤ (Γ : ℝ) := by
      rw [Nat.card_Ico]; exact_mod_cast (by omega : Γ - 1 ≤ Γ)
    refine le_trans (sum_le_sum hterm) ?_
    rw [sum_const, nsmul_eq_mul, mul_div_assoc']
    exact div_le_div_of_nonneg_right (by cast_nlinarith) (le_of_lt hrpos)

private noncomputable def bumpAt (r n m : ℕ) : ℝ[X] :=
  if m = 0 then fejerCosPoly r 0 else C (2 : ℝ) * fejerCosPoly r (gridAngle n m)

private noncomputable def leftBumpPoly (r n Γ : ℕ) (w : ℕ → ℝ) : ℝ[X] :=
  ∑ m ∈ range Γ, C (w m) * bumpAt r n m

private theorem natDegree_leftBumpPoly_le (r n Γ : ℕ) (w : ℕ → ℝ) :
    (leftBumpPoly r n Γ w).natDegree ≤ r - 1 := by
  refine natDegree_sum_le_of_forall_le _ _ fun m _ => le_trans (natDegree_C_mul_le _ _) ?_
  dsimp only [bumpAt]; split_ifs
  · exact natDegree_fejerCosPoly_le r 0
  · exact le_trans (natDegree_C_mul_le _ _) (natDegree_fejerCosPoly_le r _)

private theorem eval_bumpAt_sub_ite {r n j : ℕ} (hr : 1 ≤ r) (m : ℕ) :
    (bumpAt r n m).eval (Real.cos (gridAngle n j)) - (if m = j then 1 else 0) =
      (if m = j then 0 else fejerKernel r (gridAngle n j - gridAngle n m)) +
        (if m = 0 then 0 else fejerKernel r (gridAngle n j + gridAngle n m)) := by
  dsimp only [bumpAt]
  by_cases hm0 : m = 0 <;> by_cases hmj : m = j
  · subst hm0 hmj
    simp only [↓reduceIte, gridAngle_zero, eval_fejerCosPoly_cos, sub_zero, add_zero,
      fejerKernel_zero hr]
    ring
  · subst hm0
    simp only [↓reduceIte, hmj, gridAngle_zero, eval_fejerCosPoly_cos, sub_zero, add_zero]
    ring
  · subst hmj
    simp only [hm0, ↓reduceIte, eval_mul, eval_C, eval_fejerCosPoly_cos, sub_self,
      fejerKernel_zero hr]
    ring
  · simp only [hm0, hmj, ↓reduceIte, eval_mul, eval_C, eval_fejerCosPoly_cos]
    ring

private theorem leftBumpPoly_error_le {n Γ r j : ℕ} {w : ℕ → ℝ} (hΓ : 1 ≤ Γ) (hΓn : 16 * Γ ≤ n)
    (hr : 1 ≤ r) (hw : ∀ m < Γ, |w m| ≤ 1) (hjn : j ≤ n) :
    |(leftBumpPoly r n Γ w).eval (1 - 2 * (j : ℝ) / (n : ℝ)) - (if j < Γ then w j else 0)| ≤
      60 * (n : ℝ) * (Γ : ℝ) / (r : ℝ) ^ 2 := by
  have hdiff : (leftBumpPoly r n Γ w).eval (1 - 2 * (j : ℝ) / (n : ℝ)) -
      (if j < Γ then w j else 0) =
      ∑ m ∈ range Γ, w m * ((if m = j then 0 else fejerKernel r (gridAngle n j - gridAngle n m)) +
        (if m = 0 then 0 else fejerKernel r (gridAngle n j + gridAngle n m))) := by
    have hite : (if j < Γ then w j else 0) = ∑ m ∈ range Γ, w m * (if m = j then 1 else 0) := by
      simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_range]
    have heval : (leftBumpPoly r n Γ w).eval (Real.cos (gridAngle n j)) =
        ∑ m ∈ range Γ, (C (w m) * bumpAt r n m).eval (Real.cos (gridAngle n j)) := by
      simpa only [leftBumpPoly, coe_evalRingHom] using
        map_sum (evalRingHom (Real.cos (gridAngle n j))) (fun m => C (w m) * bumpAt r n m) (range Γ)
    rw [(cos_gridAngle (by omega) hjn).symm, hite, heval, ← sum_sub_distrib]
    exact sum_congr rfl fun m _ => by rw [eval_mul, eval_C, ← mul_sub, eval_bumpAt_sub_ite hr]
  have hle : ∑ m ∈ range Γ,
        |w m * ((if m = j then 0 else fejerKernel r (gridAngle n j - gridAngle n m)) +
          (if m = 0 then 0 else fejerKernel r (gridAngle n j + gridAngle n m)))| ≤
      (∑ m ∈ (range Γ).erase j, fejerKernel r (gridAngle n j - gridAngle n m)) +
        (∑ m ∈ Ico 1 Γ, fejerKernel r (gridAngle n j + gridAngle n m)) := by
    refine le_trans (sum_le_sum (g := fun m =>
        (if m = j then 0 else fejerKernel r (gridAngle n j - gridAngle n m)) +
          (if m = 0 then 0 else fejerKernel r (gridAngle n j + gridAngle n m))) fun m hm => ?_) ?_
    · have hnn : 0 ≤ (if m = j then 0 else fejerKernel r (gridAngle n j - gridAngle n m)) +
          (if m = 0 then 0 else fejerKernel r (gridAngle n j + gridAngle n m)) := add_nonneg
        (by split_ifs <;> [exact le_refl 0; exact fejerKernel_nonneg hr _])
        (by split_ifs <;> [exact le_refl 0; exact fejerKernel_nonneg hr _])
      rw [abs_mul, abs_of_nonneg hnn]
      nlinarith [hw m (mem_range.mp hm)]
    · rw [sum_add_distrib]
      apply le_of_eq
      congr 1
      · by_cases hj : j ∈ range Γ
        · rw [← add_sum_erase _ _ hj]
          simp only [↓reduceIte, zero_add]
          exact sum_congr rfl fun m hm => by simp only [(mem_erase.mp hm).left, ↓reduceIte]
        · rw [erase_eq_of_notMem hj]
          exact sum_congr rfl fun m hm => by
            simp only [show m ≠ j from fun h => hj (h ▸ hm), ↓reduceIte]
      · have her : (range Γ).erase 0 = Ico 1 Γ := by
          ext m
          simp only [mem_erase, mem_range, mem_Ico]
          omega
        rw [← add_sum_erase _ _ (mem_range.mpr (by omega : 0 < Γ)), her]
        simp only [↓reduceIte, zero_add]
        exact sum_congr rfl fun m hm => by
          have := (mem_Ico.mp hm).left
          simp only [show m ≠ 0 by omega, ↓reduceIte]
  rw [hdiff]
  exact le_trans (abs_sum_le_sum_abs _ _) (le_trans hle (by
    linarith [fejer_leakage_diff_sum_le hΓ hΓn hr (j := j), fejer_leakage_add_sum_le hΓ hΓn hr hjn,
      show 40 * (n : ℝ) * (Γ : ℝ) / (r : ℝ) ^ 2 + 20 * (n : ℝ) * (Γ : ℝ) / (r : ℝ) ^ 2 =
        60 * (n : ℝ) * (Γ : ℝ) / (r : ℝ) ^ 2 by ring]))

private theorem fejerBump_approx {n r : ℕ} {a : ℕ → Bool}
    (hΓ : 1 ≤ transitionParam n a) (hΓn : 16 * transitionParam n a ≤ n) (hr : 1 ≤ r) :
    ∃ Q : ℝ[X], Q.natDegree ≤ r - 1 ∧
      ∀ j ≤ n, |Q.eval (j : ℝ) - bitVal ℝ (a j)| ≤
        120 * (n : ℝ) * (transitionParam n a : ℝ) / (r : ℝ) ^ 2 := by
  set Γ := transitionParam n a; set c := bitVal ℝ (a Γ)
  set wL : ℕ → ℝ := fun m => bitVal ℝ (a m) - c; set wR : ℕ → ℝ := fun m => bitVal ℝ (a (n - m)) - c
  set aff : ℝ[X] := C (1 : ℝ) - C (2 / (n : ℝ)) * X
  set Q : ℝ[X] := C c + (leftBumpPoly r n Γ wL).comp aff + (leftBumpPoly r n Γ wR).comp (-aff)
  have haff_deg : aff.natDegree ≤ 1 := le_trans (natDegree_sub_le _ _)
    (max_le (by simp only [natDegree_C, zero_le])
      (le_trans (natDegree_C_mul_le _ _) natDegree_X_le))
  have hQ_deg : Q.natDegree ≤ r - 1 := by
    refine le_trans (natDegree_add_le _ _) (max_le
      (le_trans (natDegree_add_le _ _) (max_le (by simp only [natDegree_C, zero_le])
        (le_trans natDegree_comp_le (by nlinarith [natDegree_leftBumpPoly_le r n Γ wL]))))
      (le_trans natDegree_comp_le (by
        have : (-aff).natDegree ≤ 1 := by rwa [natDegree_neg]
        nlinarith [natDegree_leftBumpPoly_le r n Γ wR])))
  have hwL : ∀ m < Γ, |wL m| ≤ 1 := fun m _ => by
    dsimp only [wL, c]; cases a m <;> cases a Γ <;> norm_num [bitVal]
  have hwR : ∀ m < Γ, |wR m| ≤ 1 := fun m _ => by
    dsimp only [wR, c]; cases a (n - m) <;> cases a Γ <;> norm_num [bitVal]
  refine ⟨Q, hQ_deg, fun j hjn => ?_⟩
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have haff_j : aff.eval (j : ℝ) = 1 - 2 * (j : ℝ) / (n : ℝ) := by
    simp only [aff, eval_sub, eval_mul, eval_C, eval_X]; ring
  have hnaff_j : (-aff).eval (j : ℝ) = 1 - 2 * ((n - j : ℕ) : ℝ) / (n : ℝ) := by
    rw [eval_neg, haff_j, Nat.cast_sub hjn]; field_simp [ne_of_gt hnpos]; ring
  have htarget : c + (if j < Γ then wL j else 0) + (if n - j < Γ then wR (n - j) else 0) =
      bitVal ℝ (a j) := by
    by_cases h1 : j < Γ
    · simp only [h1, show ¬(n - j < Γ) by omega, ↓reduceIte, wL]; ring
    · by_cases h2 : n - j < Γ
      · simp only [h1, h2, ↓reduceIte, wR, show n - (n - j) = j by omega]; ring
      · simp only [h1, h2, ↓reduceIte, c, add_zero]
        exact congrArg (bitVal ℝ)
          (eq_of_transitionParam_le (n := n) (a := a) (j := j) (by omega) (by omega)).symm
  have hdecomp : Q.eval (j : ℝ) - bitVal ℝ (a j) =
      ((leftBumpPoly r n Γ wL).eval (1 - 2 * (j : ℝ) / (n : ℝ)) - (if j < Γ then wL j else 0)) +
      ((leftBumpPoly r n Γ wR).eval (1 - 2 * ((n - j : ℕ) : ℝ) / (n : ℝ)) -
        (if n - j < Γ then wR (n - j) else 0)) := by
    simp only [Q, eval_add, eval_C, eval_comp, haff_j, hnaff_j]; linarith
  rw [hdecomp]
  linarith [abs_add_le
    ((leftBumpPoly r n Γ wL).eval (1 - 2 * (j : ℝ) / (n : ℝ)) - (if j < Γ then wL j else 0))
    ((leftBumpPoly r n Γ wR).eval (1 - 2 * ((n - j : ℕ) : ℝ) / (n : ℝ)) -
      (if n - j < Γ then wR (n - j) else 0)),
    leftBumpPoly_error_le hΓ hΓn hr hwL hjn,
    leftBumpPoly_error_le hΓ hΓn hr hwR (by omega : n - j ≤ n),
    show 60 * (n : ℝ) * (Γ : ℝ) / (r : ℝ) ^ 2 + 60 * (n : ℝ) * (Γ : ℝ) / (r : ℝ) ^ 2 =
      120 * (n : ℝ) * (Γ : ℝ) / (r : ℝ) ^ 2 by ring]

/-- Paturi's upper bound for every symmetric Boolean function: for every `ε > 0`,
`approxDegree ε f ≤ √(120 * n * Γ(n, a) / ε)`. -/
public theorem paturi_approxDegree_upper_bound {n : ℕ} {f : BooleanFunction n}
    {a : ℕ → Bool} (ha : ∀ x : BitString n, a (weight x) = f x)
    {ε : ℝ≥0} (hε : 0 < (ε : ℝ)) :
    (approxDegree ε f : ℝ) ≤
      Real.sqrt (120 * (n : ℝ) * (transitionParam n a : ℝ) / (ε : ℝ)) := by
  set Γ := transitionParam n a
  by_cases hΓ : Γ = 0
  · have hdeg0 := approxDegree_le_of_univariate_approx ha (D := 0) (ε := ε)
      (q := C (bitVal ℝ (a 0))) (by simp only [natDegree_C]; exact le_refl 0) fun k hk => by
        have h := eq_of_transitionParam_le (n := n) (a := a) (j := k) (by omega) (by omega)
        have hΓ' : transitionParam n a = 0 := hΓ; rw [hΓ'] at h
        simp only [eval_C, h, sub_self, abs_zero]; exact le_of_lt hε
    simp only [Nat.eq_zero_of_le_zero hdeg0, Nat.cast_zero]; exact Real.sqrt_nonneg _
  by_cases hεhalf : (1 / 2 : ℝ) ≤ (ε : ℝ)
  · rw [approxDegree_eq_zero_of_le hεhalf, Nat.cast_zero]
    exact Real.sqrt_nonneg _
  have hΓ1 : 1 ≤ Γ := Nat.pos_of_ne_zero hΓ
  by_cases hΓn : 16 * Γ ≤ n
  · set S := Real.sqrt (120 * (n : ℝ) * (Γ : ℝ) / (ε : ℝ))
    have hSpos : 0 < S := Real.sqrt_pos.mpr (by
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have : (0 : ℝ) < (Γ : ℝ) := by exact_mod_cast hΓ1
      positivity)
    set r := Nat.ceil S
    have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr hSpos))
    obtain ⟨Q, hQ_deg, hQ_err⟩ := fejerBump_approx (a := a) hΓ1 hΓn hr1
    have hbound : 120 * (n : ℝ) * (Γ : ℝ) / (r : ℝ) ^ 2 ≤ (ε : ℝ) := by
      have hsq : 120 * (n : ℝ) * (Γ : ℝ) / (ε : ℝ) ≤ (r : ℝ) ^ 2 := by
        have h1 := pow_le_pow_left₀ (le_of_lt hSpos) (Nat.le_ceil S) 2
        rwa [Real.sq_sqrt (by positivity)] at h1
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (r : ℝ) ^ 2)]
      rw [div_le_iff₀ hε] at hsq; linarith
    have hdeg := approxDegree_le_of_univariate_approx ha hQ_deg fun j hj =>
      le_trans (hQ_err j hj) hbound
    have hrc : ((r - 1 : ℕ) : ℝ) ≤ S := by
      rw [Nat.cast_sub hr1, Nat.cast_one]; linarith [Nat.ceil_lt_add_one (le_of_lt hSpos)]
    exact le_trans (by exact_mod_cast hdeg) hrc
  · refine le_trans (Nat.cast_le.mpr (approxDegree_le_card (ε := ε) (f := f))) ?_
    have : (n : ℝ) ≤ 16 * (Γ : ℝ) := by exact_mod_cast (by omega : n ≤ 16 * Γ)
    have hsq : (n : ℝ) ^ 2 ≤ 120 * (n : ℝ) * (Γ : ℝ) / (ε : ℝ) := by
      rw [le_div_iff₀ hε]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact le_trans (le_of_eq (Real.sqrt_sq (Nat.cast_nonneg n)).symm) (Real.sqrt_le_sqrt hsq)

/-- Paturi's two-sided characterization for every symmetric Boolean function at any error
`0 < ε < 1 / 2`: `approxDegree ε f = Θ_ε(√(n * Γ(n, a)))`. -/
public theorem paturi_approxDegree_tight {n : ℕ} {f : BooleanFunction n}
    {a : ℕ → Bool} (ha : ∀ x : BitString n, a (weight x) = f x)
    {ε : ℝ≥0} (hε0 : 0 < (ε : ℝ)) (hεhalf : (ε : ℝ) < 1 / 2) :
    ((1 - 2 * (ε : ℝ)) / (2500 * (1 + (ε : ℝ)))) *
        Real.sqrt ((n : ℝ) * (transitionParam n a : ℝ)) ≤ (approxDegree ε f : ℝ) ∧
      (approxDegree ε f : ℝ) ≤
        Real.sqrt (120 * (n : ℝ) * (transitionParam n a : ℝ) / (ε : ℝ)) := by
  refine ⟨?_, paturi_approxDegree_upper_bound ha hε0⟩
  have hlb := paturi_approxDegree_lower_bound ha hεhalf
  have hsq : ((1 - 2 * (ε : ℝ)) * Real.sqrt ((n : ℝ) * (transitionParam n a : ℝ))) ^ 2 ≤
      (2500 * (1 + (ε : ℝ)) * (approxDegree ε f : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
  have hle : (1 - 2 * (ε : ℝ)) * Real.sqrt ((n : ℝ) * (transitionParam n a : ℝ)) ≤
      2500 * (1 + (ε : ℝ)) * (approxDegree ε f : ℝ) := by
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (mul_nonneg (by linarith) (Real.sqrt_nonneg _)),
      Real.sqrt_sq (by positivity)] at h1
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2500 * (1 + (ε : ℝ)))]
  linarith

/-- Standard `1 / 3`-error Paturi characterization [Paturi1992]:
`√(n * Γ(n, a)) / 10000 ≤ approxDegree (1 / 3) f ≤ 20 * √(n * Γ(n, a))`. -/
public theorem paturi_approxDegree_third_tight {n : ℕ} {f : BooleanFunction n}
    {a : ℕ → Bool} (ha : ∀ x : BitString n, a (weight x) = f x) :
    Real.sqrt ((n : ℝ) * (transitionParam n a : ℝ)) / 10000 ≤ (approxDegree (1 / 3) f : ℝ) ∧
      (approxDegree (1 / 3) f : ℝ) ≤ 20 * Real.sqrt ((n : ℝ) * (transitionParam n a : ℝ)) := by
  have hε : (((1 / 3 : ℝ≥0) : ℝ)) = 1 / 3 := by norm_num
  obtain ⟨hlb, hub⟩ := paturi_approxDegree_tight ha (ε := (1 / 3 : ℝ≥0))
    (by linarith) (by linarith)
  rw [hε] at hlb hub
  refine ⟨by linarith, le_trans hub ?_⟩
  have h1 : 120 * (n : ℝ) * (transitionParam n a : ℝ) / (1 / 3 : ℝ) ≤
      400 * ((n : ℝ) * (transitionParam n a : ℝ)) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  calc Real.sqrt (120 * (n : ℝ) * (transitionParam n a : ℝ) / (1 / 3 : ℝ))
      ≤ Real.sqrt (400 * ((n : ℝ) * (transitionParam n a : ℝ))) := Real.sqrt_le_sqrt h1
    _ = 20 * Real.sqrt ((n : ℝ) * (transitionParam n a : ℝ)) := by
      rw [Real.sqrt_mul (by norm_num), show (400 : ℝ) = 20 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]

/-- Tight Paturi characterization for `Cslib.threshold n t` (`1 ≤ t ≤ n`) [Paturi1992]:
`approxDegree (1 / 3) (Cslib.threshold n t) = Θ(√(n * min t (n - t + 1)))`. -/
public theorem approxDegree_threshold_tight {n t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n) :
    Real.sqrt ((n : ℝ) * ((min t (n - t + 1) : ℕ) : ℝ)) / 10000 ≤
        (approxDegree (1 / 3) (Cslib.threshold n t) : ℝ) ∧
      (approxDegree (1 / 3) (Cslib.threshold n t) : ℝ) ≤
        20 * Real.sqrt ((n : ℝ) * ((min t (n - t + 1) : ℕ) : ℝ)) := by
  have h := paturi_approxDegree_third_tight (f := Cslib.threshold n t)
    (a := fun j => decide (t ≤ j)) (fun _ => rfl)
  rwa [transitionParam_threshold ht1 htn] at h

/-- Tight linear Paturi characterization for `Cslib.majority n` (`1 ≤ n`) [Paturi1992]:
`n / 20000 ≤ approxDegree (1 / 3) (Cslib.majority n) ≤ 20 * n`. -/
public theorem approxDegree_majority_tight {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / 20000 ≤ (approxDegree (1 / 3) (Cslib.majority n) : ℝ) ∧
      (approxDegree (1 / 3) (Cslib.majority n) : ℝ) ≤ 20 * (n : ℝ) := by
  obtain ⟨hlb, hub⟩ := approxDegree_threshold_tight (n := n) (t := (n + 1) / 2)
    (by omega) (by omega)
  have hmin : min ((n + 1) / 2) (n - (n + 1) / 2 + 1) = (n + 1) / 2 := by omega
  rw [hmin] at hlb hub
  have hlo : (n : ℝ) / 2 ≤ Real.sqrt ((n : ℝ) * (((n + 1) / 2 : ℕ) : ℝ)) := by
    have h1 : (n : ℝ) ^ 2 / 4 ≤ (n : ℝ) * (((n + 1) / 2 : ℕ) : ℝ) := by
      have h2 : (n : ℝ) ≤ 2 * (((n + 1) / 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n ≤ 2 * ((n + 1) / 2))
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    calc (n : ℝ) / 2 = Real.sqrt (((n : ℝ) / 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt ((n : ℝ) * (((n + 1) / 2 : ℕ) : ℝ)) := Real.sqrt_le_sqrt (by linarith)
  have hhi : Real.sqrt ((n : ℝ) * (((n + 1) / 2 : ℕ) : ℝ)) ≤ (n : ℝ) := by
    have h1 : (((n + 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : (n + 1) / 2 ≤ n)
    calc Real.sqrt ((n : ℝ) * (((n + 1) / 2 : ℕ) : ℝ))
        ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
      _ = (n : ℝ) := Real.sqrt_sq (Nat.cast_nonneg n)
  change (n : ℝ) / 20000 ≤ (approxDegree (1 / 3) (Cslib.threshold n ((n + 1) / 2)) : ℝ) ∧
    (approxDegree (1 / 3) (Cslib.threshold n ((n + 1) / 2)) : ℝ) ≤ 20 * (n : ℝ)
  exact ⟨by linarith, by linarith⟩

end Cslib.QueryComplexity.PaturiSymmetric
