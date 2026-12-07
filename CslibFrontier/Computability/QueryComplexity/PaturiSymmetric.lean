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
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import CslibFrontier.Foundations.Algebra.BigOperators.Intervals
import CslibFrontier.Foundations.Analysis.CoppersmithRivlin
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Paturi's tight characterization of approximate degree for symmetric Boolean functions

This module formalizes Paturi's tight characterization of the bounded-error approximate degree of
every symmetric Boolean function `f : BitString n → Bool` [Paturi1992], showing
`approxDegree ε f = Θ_ε(√(n · Γ(n, a)))`, where `Γ(n, a)` (`transitionParam`) measures the closest
Hamming-weight transition of `f`'s profile `a` to the boundary `{0, n}`.

The underlying pure `ℝ[X]` analysis—Coppersmith–Rivlin global bounds, generalized interior
Ehlich–Zeller boundedness, the interior derivative-degree inequality
`Polynomial.mul_mul_sq_le_of_deriv_at_interior`, and the Fejér cosine kernel
`Polynomial.fejerKernel` / `Polynomial.fejerCosPoly`—lives in
`CslibFrontier.Foundations.Analysis.CoppersmithRivlin`.

## Main definitions

* `Cslib.QueryComplexity.PaturiSymmetric.transitionParam`: Paturi's transition parameter `Γ(n, a)`,
  the maximum of `min (j + 1) (n - j)` over adjacent weight transitions `a j ≠ a (j + 1)`.

## Main results

* **Symmetrization bridges** (`exists_univariate_approx_of_isSymmetric`,
  `approxDegree_le_of_univariate_approx`): Minsky–Papert reduction between `approxDegree ε f` and
  univariate polynomial approximation of the profile `a` on `{0, …, n}`.
* **Paturi lower, upper, and tight bounds** (`paturi_approxDegree_lower_bound`,
  `paturi_approxDegree_upper_bound`, `paturi_approxDegree_tight`,
  `paturi_approxDegree_third_tight`) [Paturi1992]: two-sided `Θ_ε(√(n · Γ(n, a)))`
  characterization for every `0 < ε < 1 / 2`.
* **Threshold and majority corollaries** (`approxDegree_threshold_tight`,
  `approxDegree_majority_tight`): tight `1 / 3`-error bounds for `Cslib.threshold` and
  `Cslib.majority`.

## References

* [R. Paturi, *On the degree of polynomials that approximate symmetric Boolean
  functions*][Paturi1992]
-/

namespace Cslib.QueryComplexity.PaturiSymmetric

open scoped BigOperators NNReal
open Finset Polynomial Real
open Cslib.BitString

/-! ### Section 1: Minsky–Papert Symmetrization Bridges -/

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

/-! ### Section 2: Transition Parameter and Paturi Lower Bound -/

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
    ext j
    simp only [mem_filter, mem_range, mem_singleton]
    constructor
    · rintro ⟨_, hne⟩
      by_cases h1 : t ≤ j <;> by_cases h2 : t ≤ j + 1
      · simp only [h1, h2, decide_true, ne_eq, not_true_eq_false] at hne
      · omega
      · omega
      · simp only [h1, h2, decide_false, ne_eq, not_true_eq_false] at hne
    · rintro rfl
      refine ⟨by omega, ?_⟩
      have h1 : ¬(t ≤ t - 1) := by omega
      have h2 : t ≤ t - 1 + 1 := by omega
      simp only [h1, h2, decide_false, decide_true, ne_eq, Bool.false_eq_true, not_false_eq_true]
  unfold transitionParam
  rw [hfilt, sup_singleton, show t - 1 + 1 = t by omega, show n - (t - 1) = n - t + 1 by omega]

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
    have h1 := abs_le.mp (hq_approx m hm)
    have h2 := abs_le.mp hbm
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
    rw [← hd, hslope]
    ring
  have hξ_mem : ξ ∈ Set.Icc ((Γ : ℝ) - 1) ((n : ℝ) - (Γ : ℝ) + 1) := by
    have h1 : Γ ≤ j + 1 := by omega
    have h2 : j + Γ ≤ n := by omega
    exact ⟨by cast_linarith only [h1, hξ.left], by cast_linarith only [h2, hξ.right]⟩
  have hcore := Polynomial.mul_mul_sq_le_of_deriv_at_interior hq_deg
    (two_mul_transitionParam_le n a) (by linarith : 0 ≤ 1 - 2 * (ε : ℝ))
    (by linarith [ε.coe_nonneg] : 1 - 2 * (ε : ℝ) ≤ 1 + (ε : ℝ)) hB hξ_mem
    (by rw [hderiv_eq]; exact hjump)
  linarith only [hcore]

/-! ### Section 3: Fejér-Bump Upper Bound and Tight Characterization -/

private noncomputable def gridAngle (n m : ℕ) : ℝ :=
  Real.arccos (1 - 2 * (m : ℝ) / (n : ℝ))

private theorem gridAngle_zero (n : ℕ) : gridAngle n 0 = 0 := by
  simp only [gridAngle, Nat.cast_zero, mul_zero, zero_div, sub_zero, Real.arccos_one]

private theorem gridAngle_nonneg (n m : ℕ) : 0 ≤ gridAngle n m := Real.arccos_nonneg _

private theorem gridAngle_le_pi (n m : ℕ) : gridAngle n m ≤ Real.pi := Real.arccos_le_pi _

private theorem cos_gridAngle {n m : ℕ} (hn : 0 < n) (hm : m ≤ n) :
    Real.cos (gridAngle n m) = 1 - 2 * (m : ℝ) / (n : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  exact Real.cos_arccos
    (by linarith [(div_le_iff₀ hnpos).mpr (by cast_linarith only [hm] : 2 * (m : ℝ) ≤ 2 * (n : ℝ))])
    (by linarith [div_nonneg (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ)) hnpos.le])

private theorem gridAngle_mono {n a b : ℕ} (hab : a ≤ b) : gridAngle n a ≤ gridAngle n b := by
  have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  exact Real.arccos_le_arccos (by gcongr)

private theorem fejerKernel_le_ten_div {r : ℕ} (hr : 1 ≤ r) {t : ℝ}
    (ht0 : 0 < t) (htpi : t ≤ Real.pi) : fejerKernel r t ≤ 10 / ((r : ℝ) ^ 2 * t ^ 2) := by
  have hsin : t / Real.pi ≤ Real.sin (t / 2) := by
    linarith [Real.mul_le_sin (by linarith only [ht0])
      (by linarith only [htpi] : t / 2 ≤ Real.pi / 2),
      show 2 / Real.pi * (t / 2) = t / Real.pi by ring]
  have hcos : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
    have h := Real.cos_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at h
    nlinarith only [h, Real.sin_sq_add_cos_sq (t / 2)]
  have hpi2 : Real.pi ^ 2 ≤ 10 := by nlinarith only [Real.pi_pos, Real.pi_lt_d2]
  have hsq : t ^ 2 / 5 ≤ 1 - Real.cos t := by
    have hnn : 0 ≤ t / Real.pi := div_nonneg (le_of_lt ht0) (le_of_lt Real.pi_pos)
    have h2 : t ^ 2 / 5 ≤ 2 * (t / Real.pi) ^ 2 := by
      rw [div_pow, mul_div_assoc', div_le_div_iff₀ (by norm_num) (sq_pos_of_pos Real.pi_pos)]
      nlinarith only [hpi2, sq_nonneg t]
    nlinarith only [hsin, hcos, hnn, h2]
  have hpos : 0 < 1 - Real.cos t := lt_of_lt_of_le (by positivity) hsq
  refine le_trans (fejerKernel_le_div hr hpos) ?_
  have hrpos : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
  rw [div_le_div_iff₀ (mul_pos hrpos hpos) (mul_pos hrpos (sq_pos_of_pos ht0))]
  nlinarith only [hsq, hrpos]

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
      Real.sin_neg]
    ring
  have hsin1 := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [gridAngle_nonneg n a, gridAngle_nonneg n b, Real.pi_pos])
    (gridAngle_le_pi_div_two hn (by omega))
    (by linarith only [hθab] : (gridAngle n a + gridAngle n b) / 2 ≤ gridAngle n b)
  have hsinb : Real.sin (gridAngle n b) ≤ 2 * Real.sqrt ((Γ : ℝ) / (n : ℝ)) := by
    rw [gridAngle, Real.sin_arccos]
    have hbr : (b : ℝ) / (n : ℝ) ≤ (Γ : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hbΓ) (le_of_lt hnpos)
    have h1 : 1 - (1 - 2 * (b : ℝ) / (n : ℝ)) ^ 2 ≤ 4 * ((Γ : ℝ) / (n : ℝ)) := by
      have hrew : 2 * (b : ℝ) / (n : ℝ) = 2 * ((b : ℝ) / (n : ℝ)) := by ring
      nlinarith only [hbr, hrew, sq_nonneg ((b : ℝ) / (n : ℝ))]
    refine le_trans (Real.sqrt_le_sqrt h1) ?_
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hbound : 2 * ((b : ℝ) - (a : ℝ)) / (n : ℝ) ≤
      2 * Real.sqrt ((Γ : ℝ) / (n : ℝ)) * (gridAngle n b - gridAngle n a) := by
    have hmul := mul_le_mul (le_trans hsin1 hsinb)
      (Real.sin_le (by linarith only [hθab] : 0 ≤ (gridAngle n b - gridAngle n a) / 2))
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [hθab])
        (by linarith only [gridAngle_nonneg n a, gridAngle_le_pi n b, Real.pi_pos]))
      (by positivity)
    have h2 : 2 * Real.sqrt ((Γ : ℝ) / (n : ℝ)) * ((gridAngle n b - gridAngle n a) / 2) =
        Real.sqrt ((Γ : ℝ) / (n : ℝ)) * (gridAngle n b - gridAngle n a) := by ring
    rw [hcos_diff, mul_assoc (2 : ℝ), mul_assoc (2 : ℝ)]
    linarith only [hmul, h2]
  have hsq_id : Real.sqrt ((Γ : ℝ) / (n : ℝ)) * (n : ℝ) = Real.sqrt ((n : ℝ) * (Γ : ℝ)) := by
    rw [Real.sqrt_div (le_of_lt hΓpos), Real.sqrt_mul (le_of_lt hnpos)]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hnpos)]
    rw [Real.sq_sqrt (le_of_lt hnpos)]
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (mul_pos hnpos hΓpos)), ← hsq_id]
  have hmul := mul_le_mul_of_nonneg_right hbound (le_of_lt hnpos)
  rw [div_mul_cancel₀ _ (ne_of_gt hnpos)] at hmul
  linarith only [hmul]

private theorem sum_inv_sq_le_two {s : Finset ℕ} (hs : ∀ d ∈ s, 1 ≤ d) :
    ∑ d ∈ s, (1 : ℝ) / ((d : ℝ) ^ 2) ≤ 2 := by
  set M := s.sup id + 1
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun d hd =>
    mem_Ico.mpr ⟨hs d hd, Nat.lt_succ_of_le (Finset.le_sup (f := id) hd)⟩) fun _ _ _ =>
      by positivity) ?_
  by_cases hM : M ≤ 1
  · rw [Ico_eq_empty (by omega), sum_empty]; norm_num
  · rw [sum_eq_sum_Ico_succ_bot (by omega : 1 < M)]
    have htail := Finset.sum_Ico_inv_sq_le (a := 2) (b := M) (le_refl 2)
    norm_num at htail ⊢
    linarith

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
    rw [Nat.cast_sub (le_of_lt hab)]
    linarith only [hsep, hmono]
  refine le_trans (fejerKernel_le_ten_div hr (lt_of_lt_of_le (by positivity) hlow)
    (by linarith only [gridAngle_le_pi n j, gridAngle_nonneg n a])) ?_
  have hrpos : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
  have hsq : (((b - a : ℕ) : ℝ) ^ 2) / ((n : ℝ) * (Γ : ℝ)) ≤ t ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hlow 2
    rwa [div_pow, Real.sq_sqrt (by positivity)] at h1
  rw [show 10 * (n : ℝ) * (Γ : ℝ) / (r : ℝ) ^ 2 * (1 / (((b - a : ℕ) : ℝ) ^ 2)) =
      10 / ((r : ℝ) ^ 2 * ((((b - a : ℕ) : ℝ) ^ 2) / ((n : ℝ) * (Γ : ℝ)))) by
    field_simp [ne_of_gt hrpos, ne_of_gt hnpos, ne_of_gt hΓpos, ne_of_gt hba_pos]]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith only [hsq, hrpos])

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
    linarith only [hLo, hHi, h4C]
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
    linarith only [hsum, hCnn, h4C]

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
      have hm1 : 1 ≤ m := (mem_Ico.mp hm).left
      have hmΓ : m < Γ := (mem_Ico.mp hm).right
      have hsep := arccos_grid_sep hΓ hΓn (a := 0) (b := m) (by omega) (le_of_lt hmΓ)
      rw [gridAngle_zero, Nat.cast_zero, sub_zero, sub_zero] at hsep
      have hθm_pi2 := gridAngle_le_pi_div_two hn (by omega : 2 * m ≤ n)
      set t := gridAngle n j + gridAngle n m
      have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
      have hlow : (m : ℝ) / Real.sqrt ((n : ℝ) * (Γ : ℝ)) ≤ t := by
        linarith only [hsep, gridAngle_nonneg n j]
      refine le_trans (fejerKernel_le_ten_div hr (lt_of_lt_of_le (by positivity) hlow)
        (by linarith only [hθj_pi2, hθm_pi2])) ?_
      have hsq : (m : ℝ) ^ 2 / ((n : ℝ) * (Γ : ℝ)) ≤ t ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hlow 2
        rwa [div_pow, Real.sq_sqrt (by positivity)] at h1
      rw [show C * (1 / ((m : ℝ) ^ 2)) =
          10 / ((r : ℝ) ^ 2 * ((m : ℝ) ^ 2 / ((n : ℝ) * (Γ : ℝ)))) by
        dsimp only [C]; field_simp [ne_of_gt hrpos, ne_of_gt hnpos, ne_of_gt hΓpos, ne_of_gt hmpos]]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith only [hsq, hrpos])
    linarith only [hterm, hsum,
      show 2 * C = 20 * (n : ℝ) * (Γ : ℝ) / (r : ℝ) ^ 2 by dsimp only [C]; ring]
  · have hcj_le : Real.cos (gridAngle n j) ≤ 0 := by
      rw [cos_gridAngle hn hjn, sub_nonpos, one_le_div hnpos]
      exact_mod_cast (by omega : n ≤ 2 * j)
    have hterm : ∀ m ∈ Ico 1 Γ, fejerKernel r (gridAngle n j + gridAngle n m) ≤ 2 / (r : ℝ) ^ 2 :=
      fun m hm => by
        have hmΓ : m < Γ := (mem_Ico.mp hm).right
        have hcm_ge : 0 ≤ Real.cos (gridAngle n m) := by
          rw [cos_gridAngle hn (by omega), sub_nonneg, div_le_one hnpos]
          exact_mod_cast (by omega : 2 * m ≤ n)
        have hsj := Real.sin_nonneg_of_nonneg_of_le_pi (gridAngle_nonneg n j) (gridAngle_le_pi n j)
        have hsm := Real.sin_nonneg_of_nonneg_of_le_pi (gridAngle_nonneg n m) (gridAngle_le_pi n m)
        have hcos_le : Real.cos (gridAngle n j + gridAngle n m) ≤ 0 := by
          rw [Real.cos_add]
          nlinarith only [hcj_le, hcm_ge, hsj, hsm]
        refine le_trans (fejerKernel_le_div hr (by linarith only [hcos_le])) ?_
        rw [div_le_div_iff₀ (by nlinarith only [hrpos, hcos_le]) hrpos]
        nlinarith only [hrpos, hcos_le]
    have hcard : (#(Ico 1 Γ) : ℝ) ≤ (Γ : ℝ) := by
      rw [Nat.card_Ico]
      exact_mod_cast (by omega : Γ - 1 ≤ Γ)
    refine le_trans (sum_le_sum hterm) ?_
    rw [sum_const, nsmul_eq_mul, mul_div_assoc']
    exact div_le_div_of_nonneg_right (by cast_nlinarith only [hΓ, hΓn, hcard]) (le_of_lt hrpos)

private noncomputable def bumpAt (r n m : ℕ) : ℝ[X] :=
  if m = 0 then fejerCosPoly r 0 else C (2 : ℝ) * fejerCosPoly r (gridAngle n m)

private noncomputable def leftBumpPoly (r n Γ : ℕ) (w : ℕ → ℝ) : ℝ[X] :=
  ∑ m ∈ range Γ, C (w m) * bumpAt r n m

private theorem natDegree_leftBumpPoly_le (r n Γ : ℕ) (w : ℕ → ℝ) :
    (leftBumpPoly r n Γ w).natDegree ≤ r - 1 := by
  refine natDegree_sum_le_of_forall_le _ _ fun m _ => le_trans (natDegree_C_mul_le _ _) ?_
  dsimp only [bumpAt]
  split_ifs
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
      nlinarith only [hw m (mem_range.mp hm), hnn]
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
      · rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < Γ)]
        simp only [↓reduceIte, zero_add]
        exact sum_congr rfl fun m hm => by
          have := (mem_Ico.mp hm).left
          simp only [show m ≠ 0 by omega, ↓reduceIte]
  rw [hdiff]
  exact le_trans (abs_sum_le_sum_abs _ _) (le_trans hle (by
    linarith only [fejer_leakage_diff_sum_le hΓ hΓn hr (j := j),
      fejer_leakage_add_sum_le hΓ hΓn hr hjn,
      show 40 * (n : ℝ) * (Γ : ℝ) / (r : ℝ) ^ 2 + 20 * (n : ℝ) * (Γ : ℝ) / (r : ℝ) ^ 2 =
        60 * (n : ℝ) * (Γ : ℝ) / (r : ℝ) ^ 2 by ring]))

private theorem fejerBump_approx {n r : ℕ} {a : ℕ → Bool}
    (hΓ : 1 ≤ transitionParam n a) (hΓn : 16 * transitionParam n a ≤ n) (hr : 1 ≤ r) :
    ∃ Q : ℝ[X], Q.natDegree ≤ r - 1 ∧
      ∀ j ≤ n, |Q.eval (j : ℝ) - bitVal ℝ (a j)| ≤
        120 * (n : ℝ) * (transitionParam n a : ℝ) / (r : ℝ) ^ 2 := by
  set Γ := transitionParam n a
  set c := bitVal ℝ (a Γ)
  set wL : ℕ → ℝ := fun m => bitVal ℝ (a m) - c
  set wR : ℕ → ℝ := fun m => bitVal ℝ (a (n - m)) - c
  set aff : ℝ[X] := C (1 : ℝ) - C (2 / (n : ℝ)) * X
  set Q : ℝ[X] := C c + (leftBumpPoly r n Γ wL).comp aff + (leftBumpPoly r n Γ wR).comp (-aff)
  have haff_deg : aff.natDegree ≤ 1 := le_trans (natDegree_sub_le _ _)
    (max_le (by simp only [natDegree_C, zero_le])
      (le_trans (natDegree_C_mul_le _ _) natDegree_X_le))
  have hQ_deg : Q.natDegree ≤ r - 1 := by
    refine le_trans (natDegree_add_le _ _) (max_le
      (le_trans (natDegree_add_le _ _) (max_le (by simp only [natDegree_C, zero_le])
        (le_trans natDegree_comp_le
          (by nlinarith only [haff_deg, natDegree_leftBumpPoly_le r n Γ wL]))))
      (le_trans natDegree_comp_le (by
        have hnaff : (-aff).natDegree ≤ 1 := by rwa [natDegree_neg]
        nlinarith only [hnaff, natDegree_leftBumpPoly_le r n Γ wR])))
  have hwL : ∀ m < Γ, |wL m| ≤ 1 := fun m _ => by
    dsimp only [wL, c]; cases a m <;> cases a Γ <;> norm_num [bitVal]
  have hwR : ∀ m < Γ, |wR m| ≤ 1 := fun m _ => by
    dsimp only [wR, c]; cases a (n - m) <;> cases a Γ <;> norm_num [bitVal]
  refine ⟨Q, hQ_deg, fun j hjn => ?_⟩
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have haff_j : aff.eval (j : ℝ) = 1 - 2 * (j : ℝ) / (n : ℝ) := by
    simp only [aff, eval_sub, eval_mul, eval_C, eval_X]
    ring
  have hnaff_j : (-aff).eval (j : ℝ) = 1 - 2 * ((n - j : ℕ) : ℝ) / (n : ℝ) := by
    rw [eval_neg, haff_j, Nat.cast_sub hjn]
    field_simp [ne_of_gt hnpos]
    ring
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
    simp only [Q, eval_add, eval_C, eval_comp, haff_j, hnaff_j]
    linarith only [htarget]
  rw [hdecomp]
  linarith only [abs_add_le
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
        have hΓ' : transitionParam n a = 0 := hΓ
        rw [hΓ'] at h
        simp only [eval_C, h, sub_self, abs_zero]
        exact le_of_lt hε
    simp only [Nat.eq_zero_of_le_zero hdeg0, Nat.cast_zero]
    exact Real.sqrt_nonneg _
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
      rw [div_le_iff₀ hε] at hsq
      linarith only [hsq]
    have hdeg := approxDegree_le_of_univariate_approx ha hQ_deg fun j hj =>
      le_trans (hQ_err j hj) hbound
    have hrc : ((r - 1 : ℕ) : ℝ) ≤ S := by
      rw [Nat.cast_sub hr1, Nat.cast_one]
      linarith [Nat.ceil_lt_add_one (le_of_lt hSpos)]
    exact le_trans (by exact_mod_cast hdeg) hrc
  · refine le_trans (Nat.cast_le.mpr (approxDegree_le_card (ε := ε) (f := f))) ?_
    have hnΓ : (n : ℝ) ≤ 16 * (Γ : ℝ) := by exact_mod_cast (by omega : n ≤ 16 * Γ)
    have hsq : (n : ℝ) ^ 2 ≤ 120 * (n : ℝ) * (Γ : ℝ) / (ε : ℝ) := by
      rw [le_div_iff₀ hε]
      nlinarith only [hnΓ, hεhalf, hε, Nat.cast_nonneg (α := ℝ) n]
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
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith only [hlb, sq_nonneg ((1 + (ε : ℝ)) * (approxDegree ε f : ℝ))]
  have hle : (1 - 2 * (ε : ℝ)) * Real.sqrt ((n : ℝ) * (transitionParam n a : ℝ)) ≤
      2500 * (1 + (ε : ℝ)) * (approxDegree ε f : ℝ) := by
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (mul_nonneg (by linarith only [hεhalf]) (Real.sqrt_nonneg _)),
      Real.sqrt_sq (by positivity)] at h1
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2500 * (1 + (ε : ℝ)))]
  linarith only [hle]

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
  refine ⟨by linarith only [hlb], le_trans hub ?_⟩
  have h1 : 120 * (n : ℝ) * (transitionParam n a : ℝ) / (1 / 3 : ℝ) ≤
      400 * ((n : ℝ) * (transitionParam n a : ℝ)) := by
    nlinarith only [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) (transitionParam n a)]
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
      nlinarith only [h2, Nat.cast_nonneg (α := ℝ) n]
    calc (n : ℝ) / 2 = Real.sqrt (((n : ℝ) / 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt ((n : ℝ) * (((n + 1) / 2 : ℕ) : ℝ)) := Real.sqrt_le_sqrt (by linarith only [h1])
  have hhi : Real.sqrt ((n : ℝ) * (((n + 1) / 2 : ℕ) : ℝ)) ≤ (n : ℝ) := by
    have h1 : (((n + 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : (n + 1) / 2 ≤ n)
    calc Real.sqrt ((n : ℝ) * (((n + 1) / 2 : ℕ) : ℝ))
        ≤ Real.sqrt ((n : ℝ) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith only [h1, Nat.cast_nonneg (α := ℝ) n])
      _ = (n : ℝ) := Real.sqrt_sq (Nat.cast_nonneg n)
  change (n : ℝ) / 20000 ≤ (approxDegree (1 / 3) (Cslib.threshold n ((n + 1) / 2)) : ℝ) ∧
    (approxDegree (1 / 3) (Cslib.threshold n ((n + 1) / 2)) : ℝ) ≤ 20 * (n : ℝ)
  exact ⟨by linarith only [hlb, hlo], by linarith only [hub, hhi]⟩

end Cslib.QueryComplexity.PaturiSymmetric
