/-
Copyright (c) 2026 Davide Paglieri, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davide Paglieri, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Interval.Set.Defs
import CslibFrontier.Foundations.Analysis.MarkovBrothersInequality
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Coppersmith–Rivlin and generalized interior Ehlich–Zeller bounds

This module develops classical `ℝ[X]` approximation bounds for univariate real polynomials bounded
at the integer grid `{0, …, n}`:

1. **Coppersmith–Rivlin global bound** (`Polynomial.abs_eval_le_exp_coppersmith_rivlin`)
   [CoppersmithRivlin1992]: interpolating at the explicit quadratic integer nodes
   `j` (`j < q`) and `⌊j² / q⌋` (`j ≥ q`) yields `|p(x)| ≤ exp (120 * q) * B` on `[0, n]`
   whenever `1 ≤ q`, `15 * q ≤ d`, and `d ^ 2 ≤ q * n`.
2. **Normalized Fejér kernel and cosine polynomial** (`Polynomial.fejerKernel`,
   `Polynomial.fejerCosPoly`): the nonnegative degree-`(r - 1)` Chebyshev cosine kernel with
   `fejerKernel r 0 = 1`, `0 ≤ fejerKernel r t ≤ 1`, and `O(1 / (r² (1 - cos t)))` tail decay,
   together with its Chebyshev power recursion used for boundary damping.
3. **Generalized interior Ehlich–Zeller bound** (`Polynomial.abs_eval_le_eight_thirds_of_interior`)
   [EhlichZeller1964], [CoppersmithRivlin1992]: Fejér-power damping combined with the
   Coppersmith–Rivlin global bound yields `|p(x₀)| ≤ (8 / 3) * B` on `[k / 2, n - k / 2]` whenever
   `2_000_000 ≤ k`, `2 * k ≤ n + 1`, and `1_000_000 * d ^ 2 ≤ n * k`.
4. **Interior derivative-degree bound** (`Polynomial.mul_mul_sq_le_of_deriv_at_interior`)
   [Paturi1992]: combining `Polynomial.abs_eval_le_eight_thirds_of_interior` with Bernstein's
   inequality on `[k / 2, n - k / 2]` (`Polynomial.sqrt_mul_abs_eval_derivative_le_Icc`) and the
   Nisan–Szegedy lemma (`Polynomial.mul_le_sq_mul_of_le_abs_eval_derivative`) yields
   `n * k * δ ^ 2 ≤ 6_000_000 * B ^ 2 * d ^ 2` whenever `|p'(ξ)| ≥ δ` at an interior point
   `ξ ∈ [k - 1, n - k + 1]`.

We also expose three small `Finset` product/sum identities shared with
`CslibFrontier.Foundations.Analysis.InteriorEhlichZeller` and
`CslibFrontier.Computability.QueryComplexity.PaturiSymmetric`:
`Finset.sum_Ico_inv_sq_le`, `Finset.prod_Ico_sub_eq_factorial`, and
`Finset.prod_abs_sub_range_eq_factorial`.

## Main definitions

* `Polynomial.fejerKernel`: normalized Fejér kernel of order `r`.
* `Polynomial.fejerCosPoly`: Chebyshev polynomial realizing
  `(fejerKernel r (θ - θ₀) + fejerKernel r (θ + θ₀)) / 2` at `cos θ`.

## Main results

* `Finset.sum_Ico_inv_sq_le`: telescoping Basel-tail bound `∑ k ∈ Ico a b, 1 / k² ≤ 1 / (a - 1)`.
* `Finset.prod_Ico_sub_eq_factorial`, `Finset.prod_abs_sub_range_eq_factorial`: integer-grid
  Lagrange denominator identities.
* `Polynomial.abs_eval_le_exp_coppersmith_rivlin`: Coppersmith–Rivlin global bound on `[0, n]`.
* `Polynomial.abs_eval_le_eight_thirds_of_interior`: generalized interior Ehlich–Zeller bound on
  `[k / 2, n - k / 2]`.
* `Polynomial.mul_mul_sq_le_of_deriv_at_interior`: interior derivative-degree inequality.

## References

* [D. Coppersmith, T. J. Rivlin, *The growth of polynomials bounded at equally spaced
  points*][CoppersmithRivlin1992]
* [H. Ehlich, K. Zeller, *Schwankung von Polynomen zwischen Gitterpunkten*][EhlichZeller1964]
* [R. Paturi, *On the degree of polynomials that approximate symmetric Boolean
  functions*][Paturi1992]
-/

public section

namespace Finset

open scoped BigOperators

/-- Telescoping tail bound for the inverse-square sum: for `2 ≤ a`,
`∑ k ∈ Ico a b, 1 / (k : ℝ) ^ 2 ≤ 1 / (a - 1)`. -/
theorem sum_Ico_inv_sq_le {a b : ℕ} (ha : 2 ≤ a) :
    ∑ k ∈ Ico a b, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / ((a : ℝ) - 1) := by
  rcases le_or_gt a b with hab | hba
  · have hterm : ∀ k ∈ Ico a b,
        (1 : ℝ) / ((k : ℝ) ^ 2) ≤ -(1 / (((k + 1 : ℕ) : ℝ) - 1) - 1 / ((k : ℝ) - 1)) := by
      intro k hk
      have hk_ge : 2 ≤ k := le_trans ha (mem_Ico.mp hk).left
      push_cast
      rw [add_sub_cancel_right, neg_sub, div_sub_div _ _ (by cast_linarith) (by cast_linarith),
        div_le_div_iff₀ (by positivity) (by cast_nlinarith only [hk_ge])]
      cast_nlinarith only [hk_ge]
    have htel : ∑ k ∈ Ico a b, -(1 / (((k + 1 : ℕ) : ℝ) - 1) - 1 / ((k : ℝ) - 1)) =
        1 / ((a : ℝ) - 1) - 1 / ((b : ℝ) - 1) := by
      rw [sum_neg_distrib, sum_Ico_sub (fun k : ℕ => 1 / ((k : ℝ) - 1)) hab, neg_sub]
    have hnonneg : (0 : ℝ) ≤ 1 / ((b : ℝ) - 1) :=
      div_nonneg zero_le_one (by cast_linarith only [ha, hab])
    linarith [sum_le_sum hterm]
  · rw [Ico_eq_empty_of_le hba.le, sum_empty]
    exact div_nonneg zero_le_one (by cast_linarith only [ha])

/-- Product of integer distances above `r` in `Ico (r + 1) m`:
`∏ j ∈ Ico (r + 1) m, (j - r) = (m - 1 - r)!`. -/
theorem prod_Ico_sub_eq_factorial (r m : ℕ) :
    ∏ j ∈ Ico (r + 1) m, (j - r) = (m - 1 - r).factorial := by
  rw [prod_Ico_eq_prod_range, Nat.sub_sub, add_comm 1 r, ← prod_range_add_one_eq_factorial]
  exact prod_congr rfl fun k _ => by omega

private theorem prod_range_sub_eq_factorial (r : ℕ) :
    ∏ j ∈ range r, (r - j) = r.factorial := by
  rw [← prod_range_add_one_eq_factorial, ← prod_range_reflect]
  exact prod_congr rfl fun j hj => by
    have := mem_range.mp hj
    omega

/-- Product of distances from `r` to all other integers in `{0, …, m - 1}`:
`∏ j ∈ (range m).erase r, |r - j| = r! * (m - 1 - r)!` for `r < m`. -/
theorem prod_abs_sub_range_eq_factorial {m r : ℕ} (hr : r < m) :
    ∏ j ∈ (range m).erase r, |(r : ℝ) - (j : ℝ)| =
      (r.factorial : ℝ) * ((m - 1 - r).factorial : ℝ) := by
  have hsplit : (range m).erase r = range r ∪ Ico (r + 1) m := by
    ext j
    simp only [mem_erase, mem_range, mem_union, mem_Ico]
    omega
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

end Finset

namespace Polynomial

open scoped BigOperators
open Finset Real

/-! ### Section 1: Interior Maximum Bound via Interval Bernstein -/

private theorem abs_eval_deriv_le_half_max {d N : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d)
    {a M ξ : ℝ} (ha : 0 ≤ a) (hda : 4 * (d : ℝ) ^ 2 ≤ a * ((N : ℝ) - a))
    (hN : 1 ≤ N) (hM : ∀ x ∈ Set.Icc (0 : ℝ) (N : ℝ), |p.eval x| ≤ M)
    (hξ : ξ ∈ Set.Icc a ((N : ℝ) - a)) :
    |p.derivative.eval ξ| ≤ M / 2 := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 ⟨le_refl 0, by positivity⟩)
  by_cases hd0 : d = 0
  · subst hd0
    rw [eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hp), derivative_C, eval_zero, abs_zero]
    linarith
  · have hbern := sqrt_mul_abs_eval_derivative_le_Icc hp hM
      ⟨le_trans ha hξ.left, le_trans hξ.right (by linarith)⟩
    rw [sub_zero] at hbern
    have hprod : 4 * (d : ℝ) ^ 2 ≤ ξ * ((N : ℝ) - ξ) := by
      have : 0 ≤ (ξ - a) * (((N : ℝ) - a) - ξ) :=
        mul_nonneg (by linarith [hξ.left]) (by linarith [hξ.right])
      nlinarith only [hda, this]
    have hsqrt_ge : 2 * (d : ℝ) ≤ Real.sqrt (ξ * ((N : ℝ) - ξ)) := by
      rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 * (d : ℝ) by positivity)]
      exact Real.sqrt_le_sqrt (by linarith only [hprod])
    have hmul : 2 * (d : ℝ) * |p.derivative.eval ξ| ≤ (d : ℝ) * M :=
      le_trans (mul_le_mul_of_nonneg_right hsqrt_ge (abs_nonneg _)) hbern
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd0
    nlinarith only [hmul, hdpos]

/-- If the maximum of `|p|` on `[0, N]` is attained at an interior point
`x₀ ∈ [a + 1/2, N - a - 1/2]` with `4 * d^2 ≤ a * (N - a)`, then Bernstein's inequality forces
`|p(x₀)| ≤ (4 / 3) * B`. -/
private theorem abs_eval_le_four_thirds_mul_of_interior_max {d N : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ d) (hN : 1 ≤ N) {B : ℝ} (hB : ∀ j ≤ N, |p.eval (j : ℝ)| ≤ B)
    {a x₀ : ℝ} (ha : 0 ≤ a) (hda : 4 * (d : ℝ) ^ 2 ≤ a * ((N : ℝ) - a))
    (hx₀ : x₀ ∈ Set.Icc (a + 1 / 2) ((N : ℝ) - (a + 1 / 2)))
    (hmax : ∀ x ∈ Set.Icc (0 : ℝ) (N : ℝ), |p.eval x| ≤ |p.eval x₀|) :
    |p.eval x₀| ≤ (4 / 3 : ℝ) * B := by
  set j : ℕ := ⌊x₀ + 1 / 2⌋₊
  have hj_le_x : (j : ℝ) ≤ x₀ + 1 / 2 := Nat.floor_le (by linarith [hx₀.1])
  have hx_lt_j : x₀ + 1 / 2 < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hjN : j ≤ N := by exact_mod_cast (le_trans hj_le_x (by linarith [hx₀.2]) : (j : ℝ) ≤ N)
  have hmvt := (convex_Icc a ((N : ℝ) - a)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun y => p.eval y) (x := (j : ℝ)) (y := x₀)
    (fun y _ => (p.hasDerivAt y).hasDerivWithinAt)
    (fun y hy => by
      rw [Real.norm_eq_abs]
      exact abs_eval_deriv_le_half_max hp ha hda hN hmax hy)
    ⟨by linarith [hx_lt_j, hx₀.1], by linarith [hj_le_x, hx₀.2]⟩
    ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩
  simp only [Real.norm_eq_abs] at hmvt
  have hdiff : |x₀ - (j : ℝ)| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have hbound : |p.eval x₀| / 2 * |x₀ - (j : ℝ)| ≤ |p.eval x₀| / 4 := by
    have := mul_le_mul_of_nonneg_left hdiff (by positivity : (0 : ℝ) ≤ |p.eval x₀| / 2)
    linarith only [this]
  have htri : |p.eval x₀| ≤ |p.eval (j : ℝ)| + |p.eval x₀ - p.eval (j : ℝ)| := by
    simpa only [add_sub_cancel] using abs_add_le (p.eval (j : ℝ)) (p.eval x₀ - p.eval (j : ℝ))
  linarith only [hmvt, hbound, htri, hB j hjN]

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
  unfold crNode
  split_ifs with hlt
  · exact le_trans hj hdn
  · rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
    nlinarith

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
  · rw [abs_sub_comm (i : ℝ), abs_sub_comm (crNode q i : ℝ)]
    exact this (le_of_not_ge hij)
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
    have := Nat.lt_mul_div_succ (j * j) (by omega : 0 < q)
    linarith
  exact_mod_cast hnat

private theorem crNode_le_mul_sq {q c j : ℕ} (hq : 1 ≤ q) (hc : 1 ≤ c) (hj : j ≤ c * q) :
    (crNode q j : ℝ) ≤ (c : ℝ) ^ 2 * (q : ℝ) := by
  by_cases hlt : j < q
  · rw [show crNode q j = j by unfold crNode; split_ifs; rfl]
    have hc2 : 1 ≤ c ^ 2 := one_le_pow₀ hc
    exact_mod_cast (by nlinarith only [hlt, hc2] : j ≤ c ^ 2 * q)
  · refine le_trans (crNode_le_sq_div hq (Nat.le_of_not_lt hlt)) ?_
    rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < q))]
    cast_nlinarith only [hj]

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
  exact pow_le_pow_right₀ (by dsimp only [m]; cast_linarith only [hq]) (Nat.sub_le m 1)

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
      rw [mul_pow, show (30 : ℝ) = 15 * 2 by norm_num, mul_pow]
      ring
    rw [← h30, mul_assoc]
    exact mul_le_mul_of_nonneg_left (factorial_div_mul_le hrm) (by positivity)
  have h30_exp : (30 : ℝ) ≤ Real.exp 5 := by
    have h := Real.two_pow_le_exp 5
    norm_num at h
    linarith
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
    dsimp only [m]
    push_cast
    ring_nf
  linarith [cr_case1_head_comb hrm]

private theorem cr_case1_tail_factor {q r j : ℕ} {x : ℝ} (hq : 1 ≤ q) (hr : r < 10 * q)
    (hj : 15 * q ≤ j) (hx0 : 0 ≤ x) (hx1 : x ≤ 16 * (q : ℝ)) :
    |x - (crNode q j : ℝ)| / |(crNode q r : ℝ) - (crNode q j : ℝ)| ≤
      Real.exp (200 * (q : ℝ) ^ 2 / (j : ℝ) ^ 2) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hsr : (crNode q r : ℝ) ≤ 100 * (q : ℝ) := by
    have := crNode_le_mul_sq hq (by norm_num : 1 ≤ 10) (le_of_lt hr)
    norm_num at this
    exact this
  have hjpos : (0 : ℝ) < (j : ℝ) := by cast_linarith only [hq, hj]
  have hsj_lo := sq_div_sub_one_lt_crNode hq (by omega : q ≤ j)
  have hdiv_ge : 225 * (q : ℝ) ≤ (j : ℝ) ^ 2 / (q : ℝ) := by
    rw [le_div_iff₀ hqpos]
    cast_nlinarith only [hj]
  have hgap_ge : (j : ℝ) ^ 2 / (2 * (q : ℝ)) ≤ (crNode q j : ℝ) - (crNode q r : ℝ) := by
    linarith only [hsj_lo, hsr, hdiv_ge, hq1,
      show (j : ℝ) ^ 2 / (2 * (q : ℝ)) = (j : ℝ) ^ 2 / (q : ℝ) / 2 by ring]
  have hgap_pos : 0 < (crNode q j : ℝ) - (crNode q r : ℝ) :=
    lt_of_lt_of_le (by positivity) hgap_ge
  have hnum_le : |x - (crNode q j : ℝ)| ≤ (crNode q j : ℝ) := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith only [hx1, hsj_lo, hdiv_ge, hq1])]
    linarith only [hx0]
  rw [abs_sub_comm (crNode q r : ℝ), abs_of_pos hgap_pos]
  have hrat : (crNode q j : ℝ) / ((crNode q j : ℝ) - (crNode q r : ℝ)) =
      1 + (crNode q r : ℝ) / ((crNode q j : ℝ) - (crNode q r : ℝ)) := by
    field_simp [ne_of_gt hgap_pos]
    ring
  have hfrac : (crNode q r : ℝ) / ((crNode q j : ℝ) - (crNode q r : ℝ)) ≤
      200 * (q : ℝ) ^ 2 / (j : ℝ) ^ 2 := by
    rw [show 200 * (q : ℝ) ^ 2 / (j : ℝ) ^ 2 = (100 * (q : ℝ)) / ((j : ℝ) ^ 2 / (2 * (q : ℝ))) by
      field_simp [ne_of_gt hqpos]; ring]
    exact div_le_div₀ (by positivity) hsr (by positivity) hgap_ge
  linarith [div_le_div_of_nonneg_right hnum_le (le_of_lt hgap_pos),
    Real.add_one_le_exp (200 * (q : ℝ) ^ 2 / (j : ℝ) ^ 2)]

private theorem cr_case1_tail {q d r : ℕ} {x : ℝ} (hq : 1 ≤ q)
    (hr : r < 10 * q) (hx0 : 0 ≤ x) (hx1 : x ≤ 16 * (q : ℝ)) :
    ∏ j ∈ Ico (15 * q) (d + 1),
        |x - (crNode q j : ℝ)| / |(crNode q r : ℝ) - (crNode q j : ℝ)| ≤
      Real.exp (15 * (q : ℝ)) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  refine le_trans (Finset.prod_le_prod₀ (fun _ _ => by positivity)
    (fun j hj => cr_case1_tail_factor hq hr (mem_Ico.mp hj).left hx0 hx1)) ?_
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  rw [show ∑ j ∈ Ico (15 * q) (d + 1), 200 * (q : ℝ) ^ 2 / (j : ℝ) ^ 2 =
      200 * (q : ℝ) ^ 2 * ∑ j ∈ Ico (15 * q) (d + 1), (1 : ℝ) / (j : ℝ) ^ 2 by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring]
  have hinv := le_trans (sum_Ico_inv_sq_le (a := 15 * q) (b := d + 1) (by omega))
    (one_div_le_one_div_of_le (by positivity) (by cast_linarith only [hq] :
      14 * (q : ℝ) ≤ ((15 * q : ℕ) : ℝ) - 1))
  have htot : 200 * (q : ℝ) ^ 2 * (1 / (14 * (q : ℝ))) ≤ 15 * (q : ℝ) := by
    rw [show 200 * (q : ℝ) ^ 2 * (1 / (14 * (q : ℝ))) = (100 / 7 : ℝ) * (q : ℝ) by
      field_simp [ne_of_gt hqpos]; ring]
    linarith
  exact le_trans (mul_le_mul_of_nonneg_left hinv (by positivity)) htot

private theorem cr_case1_term {q d r : ℕ} {x : ℝ} (hq : 1 ≤ q) (hdq : 15 * q ≤ d)
    (hr : r < 10 * q) (hx0 : 0 ≤ x) (hx1 : x ≤ 16 * (q : ℝ)) :
    |(Lagrange.basis (range (d + 1)) (fun j => (crNode q j : ℝ)) r).eval x| ≤
      (15 * (q : ℝ)) * Real.exp (105 * (q : ℝ)) := by
  rw [Lagrange.eval_basis, abs_prod]
  have hsplit : (range (d + 1)).erase r = (range (15 * q)).erase r ∪ Ico (15 * q) (d + 1) := by
    ext j
    simp only [mem_erase, mem_range, mem_union, mem_Ico]
    omega
  have hdisj : Disjoint ((range (15 * q)).erase r) (Ico (15 * q) (d + 1)) :=
    disjoint_left.mpr fun j h1 h2 => by
      have := mem_range.mp (mem_of_mem_erase h1)
      have := (mem_Ico.mp h2).left
      omega
  rw [hsplit, prod_union hdisj,
    prod_congr rfl (fun _ _ => abs_div _ _), prod_congr rfl (fun _ _ => abs_div _ _)]
  have hmul := mul_le_mul (cr_case1_head hq hr hx0 hx1) (cr_case1_tail (d := d) hq hr hx0 hx1)
    (prod_nonneg fun _ _ => by positivity) (by positivity)
  rwa [mul_assoc, ← Real.exp_add, show 90 * (q : ℝ) + 15 * (q : ℝ) = 105 * (q : ℝ) by ring] at hmul

private theorem mul_pow_le_exp_of_le_256 {q k : ℕ} {c : ℝ} (hq : 1 ≤ q)
    (hc : c ≤ 256) : c * (q : ℝ) ^ k ≤ Real.exp (((8 + k : ℕ) : ℝ) * (q : ℝ)) := by
  have h8 : c ≤ Real.exp (8 * (q : ℝ)) :=
    hc.trans ((by norm_num : (256 : ℝ) ≤ (2 : ℝ) ^ 8).trans
      ((Real.two_pow_le_exp 8).trans (Real.exp_le_exp.mpr (by cast_linarith only [hq]))))
  have hqk : (q : ℝ) ^ k ≤ Real.exp ((k : ℝ) * (q : ℝ)) := by
    simpa only [← Real.exp_natCast_mul] using
      pow_le_pow_left₀ (Nat.cast_nonneg q)
        (show (q : ℝ) ≤ Real.exp (q : ℝ) by linarith [Real.add_one_le_exp (q : ℝ)]) k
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

private theorem prod_abs_sq_sub_eq_factorial {d r : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ d) :
    2 * (r : ℝ) ^ 2 * ∏ j ∈ (Ico 1 (d + 1)).erase r, |(r : ℝ) ^ 2 - (j : ℝ) ^ 2| =
      ((d - r).factorial : ℝ) * ((d + r).factorial : ℝ) := by
  have hfac : ∏ j ∈ (Ico 1 (d + 1)).erase r, |(r : ℝ) ^ 2 - (j : ℝ) ^ 2| =
      (∏ j ∈ (Ico 1 (d + 1)).erase r, |(r : ℝ) - (j : ℝ)|) *
        ∏ j ∈ (Ico 1 (d + 1)).erase r, ((j : ℝ) + (r : ℝ)) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun j _ => by
      rw [show (r : ℝ) ^ 2 - (j : ℝ) ^ 2 = ((r : ℝ) - (j : ℝ)) * ((j : ℝ) + (r : ℝ)) by ring,
        abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (j : ℝ) + (r : ℝ))]
  have hsub : (r : ℝ) * ∏ j ∈ (Ico 1 (d + 1)).erase r, |(r : ℝ) - (j : ℝ)| =
      (r.factorial : ℝ) * ((d - r).factorial : ℝ) := by
    have hins : insert 0 ((Ico 1 (d + 1)).erase r) = (range (d + 1)).erase r := by
      ext j; simp only [mem_insert, mem_erase, mem_Ico, mem_range]; omega
    have h0 : (0 : ℕ) ∉ (Ico 1 (d + 1)).erase r := by simp only [mem_erase, mem_Ico]; omega
    have h1 := prod_abs_sub_range_eq_factorial (show r < d + 1 by omega)
    rw [Nat.add_sub_cancel] at h1
    rw [← h1, ← hins, prod_insert h0, Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg r)]
  have hadd : (r.factorial : ℝ) * ((2 * (r : ℝ)) *
        ∏ j ∈ (Ico 1 (d + 1)).erase r, ((j : ℝ) + (r : ℝ))) = ((d + r).factorial : ℝ) := by
    have hmul : (2 * (r : ℝ)) * ∏ j ∈ (Ico 1 (d + 1)).erase r, ((j : ℝ) + (r : ℝ)) =
        ∏ j ∈ Ico 1 (d + 1), ((j : ℝ) + (r : ℝ)) := by
      rw [show (2 * (r : ℝ)) = (r : ℝ) + (r : ℝ) by ring]
      exact mul_prod_erase (Ico 1 (d + 1)) (fun j => (j : ℝ) + (r : ℝ))
        (mem_Ico.mpr ⟨hr1, by omega⟩)
    rw [hmul, prod_congr rfl fun j _ => (Nat.cast_add j r).symm,
      prod_Ico_add' (fun k : ℕ => (k : ℝ)) 1 (d + 1) r, add_comm 1 r,
      show d + 1 + r = d + r + 1 by omega,
      show (r.factorial : ℝ) = ∏ k ∈ Ico 1 (r + 1), (k : ℝ) by
        rw [← Nat.cast_prod, Finset.prod_Ico_id_eq_factorial],
      prod_Ico_consecutive (fun k => (k : ℝ)) (by omega) (by omega),
      ← Nat.cast_prod, Finset.prod_Ico_id_eq_factorial]
  have hmul_r : (r.factorial : ℝ) * (2 * (r : ℝ) ^ 2 *
      ∏ j ∈ (Ico 1 (d + 1)).erase r, |(r : ℝ) ^ 2 - (j : ℝ) ^ 2|) =
      (r.factorial : ℝ) * (((d - r).factorial : ℝ) * ((d + r).factorial : ℝ)) := by
    rw [hfac, show (r.factorial : ℝ) * (2 * (r : ℝ) ^ 2 * ((∏ j ∈ (Ico 1 (d + 1)).erase r,
        |(r : ℝ) - (j : ℝ)|) * ∏ j ∈ (Ico 1 (d + 1)).erase r, ((j : ℝ) + (r : ℝ)))) =
        ((r : ℝ) * ∏ j ∈ (Ico 1 (d + 1)).erase r, |(r : ℝ) - (j : ℝ)|) *
        ((r.factorial : ℝ) * (2 * (r : ℝ) * ∏ j ∈ (Ico 1 (d + 1)).erase r, ((j : ℝ) + (r : ℝ))))
      by ring, hsub, hadd]
    ring
  exact mul_left_cancel₀ (by positivity : (r.factorial : ℝ) ≠ 0) hmul_r

private theorem prod_sq_div_abs_sq_sub_le_two {d r : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ d) :
    ∏ j ∈ (Ico 1 (d + 1)).erase r, (j : ℝ) ^ 2 / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2| ≤ 2 := by
  have hnum : (r : ℝ) ^ 2 * ∏ j ∈ (Ico 1 (d + 1)).erase r, (j : ℝ) ^ 2 = (d.factorial : ℝ) ^ 2 := by
    rw [mul_prod_erase (Ico 1 (d + 1)) (fun j => (j : ℝ) ^ 2) (mem_Ico.mpr ⟨hr1, by omega⟩),
      prod_pow, ← Nat.cast_prod, Finset.prod_Ico_id_eq_factorial]
  have hden := prod_abs_sq_sub_eq_factorial hr1 hrd
  have hfac_le : (d.factorial : ℝ) ^ 2 ≤ ((d - r).factorial : ℝ) * ((d + r).factorial : ℝ) := by
    rw [sq]
    exact_mod_cast factorial_sq_le_sub_mul_add hrd
  have hr2pos : (0 : ℝ) < (r : ℝ) ^ 2 := by
    have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    positivity
  have hden_pos : (0 : ℝ) < ∏ j ∈ (Ico 1 (d + 1)).erase r, |(r : ℝ) ^ 2 - (j : ℝ) ^ 2| :=
    prod_pos fun j hj => abs_pos.mpr fun heq => by
      have hne := ne_of_mem_erase hj
      have hnat : r * r = j * j := by
        exact_mod_cast (by linarith [sub_eq_zero.mp heq, sq (r : ℝ), sq (j : ℝ)] :
          (r : ℝ) * (r : ℝ) = (j : ℝ) * (j : ℝ))
      rcases lt_or_gt_of_ne hne with h | h <;> nlinarith only [h, hnat]
  rw [prod_div_distrib, div_le_iff₀ hden_pos]
  nlinarith only [hnum, hden, hfac_le, hr2pos]

private theorem sum_inv_abs_sq_sub_hi {d r : ℕ} (hr : 2 ≤ r) :
    ∑ j ∈ Ico (2 * r + 1) (d + 1), (1 : ℝ) / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2| ≤ 1 / 2 := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hterm : ∀ j ∈ Ico (2 * r + 1) (d + 1),
      (1 : ℝ) / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2| ≤ 2 * ((1 : ℝ) / (j : ℝ) ^ 2) := by
    intro j hj
    have hj2r : 2 * r + 1 ≤ j := (mem_Ico.mp hj).left
    rw [show 2 * ((1 : ℝ) / (j : ℝ) ^ 2) = 1 / ((j : ℝ) ^ 2 / 2) by ring]
    refine one_div_le_one_div_of_le (by cast_nlinarith only [hr, hj2r]) ?_
    rw [abs_sub_comm, abs_of_nonneg (by cast_nlinarith only [hj2r])]
    cast_nlinarith only [hj2r]
  calc ∑ j ∈ Ico (2 * r + 1) (d + 1), (1 : ℝ) / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2|
      ≤ 2 * ∑ j ∈ Ico (2 * r + 1) (d + 1), (1 : ℝ) / (j : ℝ) ^ 2 := by
        rw [mul_sum]; exact sum_le_sum hterm
    _ ≤ 2 * (1 / (((2 * r + 1 : ℕ) : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left (sum_Ico_inv_sq_le (by omega)) (by norm_num)
    _ = 1 / (r : ℝ) := by push_cast; field_simp [ne_of_gt hrpos]; ring
    _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr)

private theorem sum_inv_abs_sq_sub_le_two {d r : ℕ} (hr : 2 ≤ r) :
    ∑ j ∈ (Ico 1 (d + 1)).erase r, (1 : ℝ) / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2| ≤ 2 := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hsub : (Ico 1 (d + 1)).erase r ⊆
      Ico 1 r ∪ (Ico (r + 1) (2 * r + 1) ∪ Ico (2 * r + 1) (d + 1)) :=
    fun j hj => by simp only [mem_erase, mem_Ico, mem_union] at hj ⊢; omega
  have hle_sup := sum_le_sum_of_subset_of_nonneg
    (f := fun j : ℕ => (1 : ℝ) / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2|) hsub (fun _ _ _ => by positivity)
  have hd1 : Disjoint (Ico 1 r) (Ico (r + 1) (2 * r + 1) ∪ Ico (2 * r + 1) (d + 1)) :=
    disjoint_left.mpr fun j h1 h2 => by simp only [mem_Ico, mem_union] at h1 h2; omega
  have hd2 : Disjoint (Ico (r + 1) (2 * r + 1)) (Ico (2 * r + 1) (d + 1)) :=
    disjoint_left.mpr fun j h1 h2 => by simp only [mem_Ico] at h1 h2; omega
  rw [sum_union hd1, sum_union hd2] at hle_sup
  have hs1 : ∑ j ∈ Ico 1 r, (1 : ℝ) / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2| ≤ 1 := by
    calc ∑ j ∈ Ico 1 r, (1 : ℝ) / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2|
        ≤ ∑ _j ∈ Ico 1 r, (1 / (r : ℝ)) := sum_le_sum fun j hj => by
          have hj1 : 1 ≤ j := (mem_Ico.mp hj).left
          have hjr : j < r := (mem_Ico.mp hj).right
          refine one_div_le_one_div_of_le hrpos ?_
          rw [abs_of_nonneg (by cast_nlinarith only [hjr])]
          cast_nlinarith only [hj1, hjr]
      _ = ((r - 1 : ℕ) : ℝ) / (r : ℝ) := by rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one_div]
      _ ≤ 1 := (div_le_one hrpos).mpr (by exact_mod_cast Nat.sub_le r 1)
  have hs2 : ∑ j ∈ Ico (r + 1) (2 * r + 1), (1 : ℝ) / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2| ≤ 1 / 2 := by
    calc ∑ j ∈ Ico (r + 1) (2 * r + 1), (1 : ℝ) / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2|
        ≤ ∑ _j ∈ Ico (r + 1) (2 * r + 1), (1 / (2 * (r : ℝ))) := sum_le_sum fun j hj => by
          have hrj : r + 1 ≤ j := (mem_Ico.mp hj).left
          refine one_div_le_one_div_of_le (by positivity) ?_
          rw [abs_sub_comm, abs_of_nonneg (by cast_nlinarith only [hrj])]
          cast_nlinarith only [hrj]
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
    · rw [abs_of_nonneg (by cast_nlinarith only [hlt])]
      cast_nlinarith only [hr, hj5, hlt]
    · rw [abs_sub_comm, abs_of_nonneg (by cast_nlinarith only [hgt])]
      cast_nlinarith only [hr, hgt]
  have hdiff_ge : |(r : ℝ) ^ 2 - (j : ℝ) ^ 2| / (q : ℝ) - 1 <
      |(crNode q r : ℝ) - (crNode q j : ℝ)| := by
    have hsr_lo := sq_div_sub_one_lt_crNode hq (by omega : q ≤ r)
    have hsr_hi := crNode_le_sq_div hq (by omega : q ≤ r)
    have hsj_lo := sq_div_sub_one_lt_crNode hq (by omega : q ≤ j)
    have hsj_hi := crNode_le_sq_div hq (by omega : q ≤ j)
    have herr : |((r : ℝ) ^ 2 - (j : ℝ) ^ 2) / (q : ℝ) -
        ((crNode q r : ℝ) - (crNode q j : ℝ))| < 1 := by
      rw [sub_div, abs_lt]
      constructor <;> linarith only [hsr_lo, hsr_hi, hsj_lo, hsj_hi]
    have htri := abs_sub_abs_le_abs_sub (((r : ℝ) ^ 2 - (j : ℝ) ^ 2) / (q : ℝ))
      ((crNode q r : ℝ) - (crNode q j : ℝ))
    rw [abs_div, abs_of_pos hqpos] at htri
    linarith only [herr, htri]
  set D : ℝ := |(r : ℝ) ^ 2 - (j : ℝ) ^ 2| / (q : ℝ)
  have hD15 : 15 ≤ D := by dsimp only [D]; rw [le_div_iff₀ hqpos]; linarith only [hsq_ge]
  have h1 : D / |(crNode q r : ℝ) - (crNode q j : ℝ)| ≤ D / (D - 1) :=
    div_le_div_of_nonneg_left (by linarith only [hD15]) (by linarith only [hD15])
      (le_of_lt hdiff_ge)
  have h2 : D / (D - 1) = 1 + 1 / (D - 1) := by
    field_simp [show D - 1 ≠ 0 by linarith only [hD15]]
    ring
  have h3 : 1 / (D - 1) ≤ 2 / D := by
    rw [show (2 : ℝ) / D = 1 / (D / 2) by ring]
    exact one_div_le_one_div_of_le (by linarith only [hD15]) (by linarith only [hD15])
  have hD2 : 2 / D = 2 * (q : ℝ) / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2| := by
    dsimp only [D]
    field_simp [ne_of_gt hqpos]
  linarith only [h1, h2, h3, hD2, Real.add_one_le_exp (2 * (q : ℝ) / |(r : ℝ) ^ 2 - (j : ℝ) ^ 2|)]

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
      have htwo := sum_inv_abs_sq_sub_le_two (d := d) (r := r) (by omega)
      nlinarith only [hsum, htwo, Nat.cast_nonneg (α := ℝ) q]

private theorem cr_case2_head_prod {q : ℕ} (hq : 1 ≤ q) :
    ∏ j ∈ Ico 1 (5 * q), (50 * (q : ℝ) ^ 2 / (j : ℝ) ^ 2) ≤
      25 * (q : ℝ) ^ 2 * Real.exp (15 * (q : ℝ)) := by
  set m : ℕ := 5 * q
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hprod_j : ∏ j ∈ Ico 1 m, (j : ℝ) = ((m - 1).factorial : ℝ) := by
    rw [← Nat.cast_prod, show Ico 1 m = Ico 1 ((m - 1) + 1) by congr 1; omega,
      Finset.prod_Ico_id_eq_factorial]
  have hfac : (m : ℝ) * ((m - 1).factorial : ℝ) = (m.factorial : ℝ) := by
    rw [← Nat.cast_mul]
    congr 1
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
          (pow_le_pow_right₀ (by nlinarith only [hq1]) (Nat.sub_le m 1)) (by positivity)
    _ = (m : ℝ) ^ 2 * (2 : ℝ) ^ m * ((m : ℝ) ^ m / (m.factorial : ℝ)) ^ 2 := hrew
    _ ≤ (m : ℝ) ^ 2 * Real.exp (m : ℝ) * Real.exp (2 * (m : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (Real.two_pow_le_exp m) (by positivity)) hexp_sq
        (by positivity) (by positivity)
    _ = 25 * (q : ℝ) ^ 2 * Real.exp (15 * (q : ℝ)) := by
      rw [mul_assoc, ← Real.exp_add]
      dsimp only [m]
      push_cast
      ring_nf

private theorem half_sq_div_le_crNode_sub {q r : ℕ} {b : ℝ} (hq : 1 ≤ q) (hr : 10 * q ≤ r)
    (hb : b ≤ 25 * (q : ℝ)) : (r : ℝ) ^ 2 / (2 * (q : ℝ)) ≤ (crNode q r : ℝ) - b := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hsr_lo := sq_div_sub_one_lt_crNode hq (by omega : q ≤ r)
  have h1 : 50 * (q : ℝ) ≤ (r : ℝ) ^ 2 / (2 * (q : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    cast_nlinarith only [hr]
  have h2 : (r : ℝ) ^ 2 / (q : ℝ) = 2 * ((r : ℝ) ^ 2 / (2 * (q : ℝ))) := by ring
  cast_linarith only [hq, hb, hsr_lo, h1, h2]

private theorem cr_case2_factor_zero {q r : ℕ} {x : ℝ} (hq : 1 ≤ q) (hr : 10 * q ≤ r)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 16 * (q : ℝ)) :
    |(x - (crNode q 0 : ℝ)) / ((crNode q r : ℝ) - (crNode q 0 : ℝ))| ≤
      32 * (q : ℝ) ^ 2 / (r : ℝ) ^ 2 := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hrpos : (0 : ℝ) < (r : ℝ) := by cast_linarith only [hq, hr]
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
  have hrpos : (0 : ℝ) < (r : ℝ) := by cast_linarith only [hq, hr]
  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j hj => ?_
  have hj1 : 1 ≤ j := (mem_Ico.mp hj).left
  have hj5 : j ≤ 5 * q := le_of_lt (mem_Ico.mp hj).right
  have hsj : (crNode q j : ℝ) ≤ 25 * (q : ℝ) := by
    have := crNode_le_mul_sq hq (by norm_num : 1 ≤ 5) hj5
    norm_num at this
    exact this
  have hnum : |x - (crNode q j : ℝ)| ≤ 25 * (q : ℝ) :=
    abs_le.mpr ⟨by linarith only [hx0, hsj],
      by linarith only [hx1, hqpos, Nat.cast_nonneg (α := ℝ) (crNode q j)]⟩
  have hgap : (r : ℝ) ^ 2 / (2 * (q : ℝ)) ≤ (crNode q r : ℝ) - (crNode q j : ℝ) :=
    half_sq_div_le_crNode_sub hq hr hsj
  have hpos_sub : 0 < (r : ℝ) ^ 2 - (j : ℝ) ^ 2 := by cast_nlinarith only [hq, hr, hj5]
  rw [abs_div, abs_of_pos (lt_of_lt_of_le (by positivity) hgap), abs_of_pos hpos_sub,
    show (50 * (q : ℝ) ^ 2 / (j : ℝ) ^ 2) * ((j : ℝ) ^ 2 / ((r : ℝ) ^ 2 - (j : ℝ) ^ 2)) =
      50 * (q : ℝ) ^ 2 / ((r : ℝ) ^ 2 - (j : ℝ) ^ 2) by
      field_simp [show (j : ℝ) ≠ 0 by cast_linarith only [hj1]]]
  calc |x - (crNode q j : ℝ)| / ((crNode q r : ℝ) - (crNode q j : ℝ))
      ≤ (25 * (q : ℝ)) / ((r : ℝ) ^ 2 / (2 * (q : ℝ))) :=
        div_le_div₀ (by positivity) hnum (by positivity) hgap
    _ = 50 * (q : ℝ) ^ 2 / (r : ℝ) ^ 2 := by field_simp [ne_of_gt hqpos]; ring
    _ ≤ 50 * (q : ℝ) ^ 2 / ((r : ℝ) ^ 2 - (j : ℝ) ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) hpos_sub (by nlinarith only [sq_nonneg (j : ℝ)])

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
    cast_nlinarith only [hj5]
  have hnum : |x - (crNode q j : ℝ)| ≤ (j : ℝ) ^ 2 / (q : ℝ) := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith only [hx1, hsj_lo, hdiv25, hq1])]
    linarith only [hx0, hsj_hi]
  have hne_sq : |(r : ℝ) ^ 2 - (j : ℝ) ^ 2| ≠ 0 := fun h0 => by
    have hne := ne_of_mem_erase hj
    have hnat : r * r = j * j := by
      exact_mod_cast (by linarith [sub_eq_zero.mp (abs_eq_zero.mp h0), sq (r : ℝ), sq (j : ℝ)] :
        (r : ℝ) * (r : ℝ) = (j : ℝ) * (j : ℝ))
    rcases lt_or_gt_of_ne hne with h | h <;> nlinarith only [h, hnat]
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
    rw [← prod_union hd2]
    congr 1
    ext j
    simp only [mem_union, mem_Ico, mem_erase]
    omega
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
      ← Real.exp_add]
    ring_nf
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
    rw [← hmerge]
    ring
  linarith only [h1, h2, h3, hrearr]

private theorem cr_case2_term {q d r : ℕ} {x : ℝ} (hq : 1 ≤ q) (hr : 10 * q ≤ r) (hrd : r ≤ d)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 16 * (q : ℝ)) :
    |(Lagrange.basis (range (d + 1)) (fun j => (crNode q j : ℝ)) r).eval x| ≤
      (1600 * (q : ℝ) ^ 4 / (r : ℝ) ^ 2) * Real.exp (19 * (q : ℝ)) := by
  rw [Lagrange.eval_basis, abs_prod]
  have hsplit : (range (d + 1)).erase r =
      {0} ∪ (Ico 1 (5 * q) ∪ (Ico (5 * q) (d + 1)).erase r) := by
    ext j
    simp only [mem_erase, mem_range, mem_union, mem_singleton, mem_Ico]
    omega
  have hd1 : Disjoint ({0} : Finset ℕ) (Ico 1 (5 * q) ∪ (Ico (5 * q) (d + 1)).erase r) :=
    disjoint_left.mpr fun j h1 h2 => by
      simp only [mem_singleton, mem_union, mem_Ico, mem_erase] at h1 h2
      omega
  have hd2 : Disjoint (Ico 1 (5 * q)) ((Ico (5 * q) (d + 1)).erase r) :=
    disjoint_left.mpr fun j h1 h2 => by simp only [mem_Ico, mem_erase] at h1 h2; omega
  rw [hsplit, prod_union hd1, prod_union hd2, prod_singleton]
  calc _ ≤ (32 * (q : ℝ) ^ 2 / (r : ℝ) ^ 2) * (50 * (q : ℝ) ^ 2 * Real.exp (19 * (q : ℝ))) :=
        mul_le_mul (cr_case2_factor_zero hq hr hx0 hx1) (cr_case2_mid_tail_prod hq hr hrd hx0 hx1)
          (mul_nonneg (prod_nonneg fun _ _ => abs_nonneg _)
            (prod_nonneg fun _ _ => abs_nonneg _)) (by positivity)
    _ = (1600 * (q : ℝ) ^ 4 / (r : ℝ) ^ 2) * Real.exp (19 * (q : ℝ)) := by ring

private theorem cr_case2_sum {q d : ℕ} {x : ℝ} (hq : 1 ≤ q)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 16 * (q : ℝ)) :
    ∑ r ∈ Ico (10 * q) (d + 1),
        |(Lagrange.basis (range (d + 1)) (fun j => (crNode q j : ℝ)) r).eval x| ≤
      Real.exp (30 * (q : ℝ)) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hle : ∑ r ∈ Ico (10 * q) (d + 1),
      |(Lagrange.basis (range (d + 1)) (fun j => (crNode q j : ℝ)) r).eval x| ≤
      (1600 * (q : ℝ) ^ 4 * Real.exp (19 * (q : ℝ))) *
        ∑ r ∈ Ico (10 * q) (d + 1), (1 : ℝ) / (r : ℝ) ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum fun r hr => by
      have h1 := cr_case2_term hq (mem_Ico.mp hr).left (Nat.lt_succ_iff.mp (mem_Ico.mp hr).right)
        hx0 hx1
      linarith only [h1,
        show (1600 * (q : ℝ) ^ 4 * Real.exp (19 * (q : ℝ))) * ((1 : ℝ) / (r : ℝ) ^ 2) =
          (1600 * (q : ℝ) ^ 4 / (r : ℝ) ^ 2) * Real.exp (19 * (q : ℝ)) by ring]
  have hinv := le_trans (sum_Ico_inv_sq_le (a := 10 * q) (b := d + 1) (by omega))
    (one_div_le_one_div_of_le (by positivity)
      (by cast_linarith only [hq] : 9 * (q : ℝ) ≤ ((10 * q : ℕ) : ℝ) - 1))
  have h200 : (1600 * (q : ℝ) ^ 4) * (1 / (9 * (q : ℝ))) ≤ Real.exp (11 * (q : ℝ)) := by
    have hmul : (200 : ℝ) * (q : ℝ) ^ 3 ≤ Real.exp (11 * (q : ℝ)) := by
      simpa only [Nat.reduceAdd, Nat.cast_ofNat] using
        mul_pow_le_exp_of_le_256 (k := 3) (c := 200) hq (by norm_num)
    rw [show 1600 * (q : ℝ) ^ 4 * (1 / (9 * (q : ℝ))) = (1600 / 9 : ℝ) * (q : ℝ) ^ 3 by
      field_simp [ne_of_gt hqpos]]
    nlinarith only [hmul, show (0 : ℝ) ≤ (q : ℝ) ^ 3 by positivity]
  calc _ ≤ (1600 * (q : ℝ) ^ 4 * (1 / (9 * (q : ℝ)))) * Real.exp (19 * (q : ℝ)) := by
        linarith only [hle, mul_le_mul_of_nonneg_left hinv (by positivity :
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
  rw [← sum_range_add_sum_Ico _ (by omega : 10 * q ≤ d + 1)]
  have h1 := cr_case1_sum hq hdq hx0 hx1
  have h2 := le_trans (cr_case2_sum (d := d) hq hx0 hx1)
    (Real.exp_le_exp.mpr (by linarith only [hq1] : 30 * (q : ℝ) ≤ 115 * (q : ℝ)))
  have h4 : 2 * Real.exp (115 * (q : ℝ)) ≤ Real.exp (120 * (q : ℝ)) := by
    calc 2 * Real.exp (115 * (q : ℝ))
        ≤ Real.exp (5 * (q : ℝ)) * Real.exp (115 * (q : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (le_trans (show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp (1 : ℝ)])
              (Real.exp_le_exp.mpr (by linarith only [hq1])))
            (le_of_lt (Real.exp_pos _))
      _ = Real.exp (120 * (q : ℝ)) := by rw [← Real.exp_add]; ring_nf
  linarith only [h1, h2, h4]

private theorem coppersmith_rivlin_Icc_small {q d n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d)
    (hq : 1 ≤ q) (hdq : 15 * q ≤ d) (hdn : d ≤ n) (hd2 : d ^ 2 ≤ q * n) {B : ℝ}
    (hB : ∀ j ≤ n, |p.eval (j : ℝ)| ≤ B) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 16 * (q : ℝ)) :
    |p.eval x| ≤ Real.exp (120 * (q : ℝ)) * B := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0 (Nat.zero_le n))
  have hinj : Set.InjOn (fun j : ℕ => (crNode q j : ℝ)) (range (d + 1) : Set ℕ) :=
    fun _ _ _ _ hij => (crNode_strictMono hq).injective (Nat.cast_injective hij)
  have hdeg : p.degree < #(range (d + 1)) := by
    rw [card_range]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hp)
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

/-- **Coppersmith–Rivlin global bound on `[0, n]`** [CoppersmithRivlin1992]: if `p` has degree at
most `d`, `1 ≤ q`, `15 * q ≤ d`, `d ^ 2 ≤ q * n`, and `|p(j)| ≤ B` for all integers `j ≤ n`, then
`|p(x)| ≤ exp (120 * q) * B` for every `x ∈ [0, n]`. -/
theorem abs_eval_le_exp_coppersmith_rivlin {q d n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d)
    (hq : 1 ≤ q) (hdq : 15 * q ≤ d) (hd2 : d ^ 2 ≤ q * n) {B : ℝ}
    (hB : ∀ j ≤ n, |p.eval (j : ℝ)| ≤ B) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (n : ℝ)) :
    |p.eval x| ≤ Real.exp (120 * (q : ℝ)) * B := by
  have hdn : d ≤ n := by nlinarith only [hq, hdq, hd2]
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0 (Nat.zero_le n))
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  obtain ⟨x₀, hx₀, hmax⟩ := exists_max_abs_eval_Icc p (Nat.cast_nonneg n)
  refine le_trans (hmax x hx) ?_
  by_cases hlo : x₀ ≤ 16 * (q : ℝ)
  · exact coppersmith_rivlin_Icc_small hp hq hdq hdn hd2 hB hx₀.left hlo
  · by_cases hhi : (n : ℝ) - 16 * (q : ℝ) ≤ x₀
    · set pRev : ℝ[X] := p.comp (C (n : ℝ) - X)
      have hlin : (C (n : ℝ) - X).natDegree ≤ 1 :=
        (natDegree_sub_le _ _).trans (max_le (by simp) natDegree_X_le)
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
      have hda : 4 * (d : ℝ) ^ 2 ≤ (15 * (q : ℝ)) * ((n : ℝ) - 15 * (q : ℝ)) := by
        cast_nlinarith only [hq, hdq, hd2]
      have hmid := abs_eval_le_four_thirds_mul_of_interior_max hp (by omega) hB
        (a := 15 * (q : ℝ)) (by positivity) hda ⟨by linarith, by linarith⟩ hmax
      have hexp : (4 / 3 : ℝ) ≤ Real.exp (120 * (q : ℝ)) :=
        le_trans (show (4 / 3 : ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp (1 : ℝ)])
          (Real.exp_le_exp.mpr (by linarith only [hq1]))
      exact le_trans hmid (mul_le_mul_of_nonneg_right hexp hB0)

/-! ### Section 3: Normalized Fejér Kernel and Chebyshev Cosine Realization -/

/-- Normalized Fejér kernel of order `r` (for `r ≥ 1`):
`fejerKernel r t = (1 / r) * (1 + 2 * ∑ m ∈ Ico 1 r, (1 - m / r) * cos (m * t))`. -/
noncomputable def fejerKernel (r : ℕ) (t : ℝ) : ℝ :=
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
      simp only [dirichletSum, sum_Ico_succ_top (by omega : 1 ≤ m + 1)]
      ring
    have htrig : 2 * Real.cos (((m + 1 : ℕ) : ℝ) * t) * Real.cos t =
        Real.cos (((m + 2 : ℕ) : ℝ) * t) + Real.cos ((m : ℝ) * t) := by
      rw [show ((m + 2 : ℕ) : ℝ) * t = ((m + 1 : ℕ) : ℝ) * t + t by push_cast; ring,
        show (m : ℝ) * t = ((m + 1 : ℕ) : ℝ) * t - t by push_cast; ring,
        Real.cos_add, Real.cos_sub]
      ring
    rw [hstep, add_mul, ih]
    linarith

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
        rw [← sum_add_distrib]
        exact sum_congr rfl fun m _ => by push_cast; ring
      have hdir : dirichletSum (s + 1) t =
          1 + 2 * (∑ m ∈ Ico 1 (s + 1), Real.cos ((m : ℝ) * t) +
            Real.cos (((s + 1 : ℕ) : ℝ) * t)) := by
        simp only [dirichletSum, sum_Ico_succ_top (by omega : 1 ≤ s + 1)]
      rw [hsplit, show ((s + 2 : ℕ) : ℝ) - ((s + 1 : ℕ) : ℝ) = 1 by push_cast; ring, one_mul,
        hdir]
      push_cast
      ring

private theorem sq_mul_fejerKernel_eq {r : ℕ} (hr : 1 ≤ r) (t : ℝ) :
    (r : ℝ) ^ 2 * fejerKernel r t = ∑ k ∈ range r, dirichletSum k t := by
  have hrne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sum_dirichletSum_eq, fejerKernel]
  have hmul : (r : ℝ) * ∑ m ∈ Ico 1 r, (1 - (m : ℝ) / (r : ℝ)) * Real.cos ((m : ℝ) * t) =
      ∑ m ∈ Ico 1 r, ((r : ℝ) - (m : ℝ)) * Real.cos ((m : ℝ) * t) := by
    rw [mul_sum]
    exact sum_congr rfl fun m _ => by field_simp [hrne]
  rw [← hmul]
  set S := ∑ m ∈ Ico 1 r, (1 - (m : ℝ) / (r : ℝ)) * Real.cos ((m : ℝ) * t)
  field_simp [hrne]

/-- Exact trigonometric identity for the normalized Fejér kernel:
`fejerKernel r t * (1 - cos t) = (1 - cos (r * t)) / r ^ 2`. -/
private theorem fejerKernel_mul_one_sub_cos {r : ℕ} (hr : 1 ≤ r) (t : ℝ) :
    fejerKernel r t * (1 - Real.cos t) = (1 - Real.cos ((r : ℝ) * t)) / (r : ℝ) ^ 2 := by
  have hrne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htele : (∑ k ∈ range r, dirichletSum k t) * (1 - Real.cos t) =
      1 - Real.cos ((r : ℝ) * t) := by
    rw [sum_mul, show ∑ k ∈ range r, dirichletSum k t * (1 - Real.cos t) =
        ∑ k ∈ Ico 0 r, -(Real.cos (((k + 1 : ℕ) : ℝ) * t) - Real.cos ((k : ℝ) * t)) by
          rw [Nat.Ico_zero_eq_range]
          exact sum_congr rfl fun k _ => by rw [dirichletSum_mul_one_sub_cos, neg_sub],
      sum_neg_distrib, sum_Ico_sub (fun k => Real.cos ((k : ℝ) * t)) (Nat.zero_le r), neg_sub]
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero]
  rw [eq_div_iff (pow_ne_zero 2 hrne),
    show fejerKernel r t * (1 - Real.cos t) * (r : ℝ) ^ 2 =
      ((r : ℝ) ^ 2 * fejerKernel r t) * (1 - Real.cos t) by ring,
    sq_mul_fejerKernel_eq hr t, htele]

/-- At `t = 0`, the normalized Fejér kernel equals `1` for every `r ≥ 1`. -/
theorem fejerKernel_zero {r : ℕ} (hr : 1 ≤ r) : fejerKernel r 0 = 1 := by
  have hrne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : ∑ k ∈ range r, dirichletSum k 0 = (r : ℝ) ^ 2 := by
    have hdir (k : ℕ) : dirichletSum k 0 = 2 * (k : ℝ) + 1 := by
      simp only [dirichletSum, mul_zero, Real.cos_zero, sum_const, Nat.card_Ico,
        Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
      ring
    have hgauss : (∑ k ∈ range r, (k : ℝ)) * 2 = (r : ℝ) * ((r : ℝ) - 1) := by
      simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_sub hr, Nat.cast_one, Nat.cast_ofNat] using
        congrArg (Nat.cast (R := ℝ)) (Finset.sum_range_id_mul_two r)
    rw [sum_congr rfl fun k _ => hdir k, sum_add_distrib, ← mul_sum, sum_const, card_range,
      nsmul_eq_mul, mul_one]
    linarith
  exact mul_left_cancel₀ (pow_ne_zero 2 hrne) (by rw [sq_mul_fejerKernel_eq hr 0, hsum, mul_one])

/-- Symmetry of the Fejér kernel: `fejerKernel r (-t) = fejerKernel r t`. -/
theorem fejerKernel_neg (r : ℕ) (t : ℝ) : fejerKernel r (-t) = fejerKernel r t := by
  simp only [fejerKernel, mul_neg, Real.cos_neg]

private theorem cos_natMul_eq_one_of_cos_eq_one {t : ℝ} (ht : Real.cos t = 1) (m : ℕ) :
    Real.cos ((m : ℝ) * t) = 1 := by
  have hsin : Real.sin t = 0 := by
    have hsq := Real.sin_sq_add_cos_sq t
    rw [ht] at hsq
    nlinarith only [hsq, sq_nonneg (Real.sin t)]
  induction m with
  | zero => simp only [Nat.cast_zero, zero_mul, Real.cos_zero]
  | succ k ih =>
    rw [show (((k + 1 : ℕ) : ℝ) * t) = (k : ℝ) * t + t by push_cast; ring,
      Real.cos_add, ih, ht, hsin]
    ring

/-- Nonnegativity of the Fejér kernel: `0 ≤ fejerKernel r t` for all `r ≥ 1` and `t : ℝ`. -/
theorem fejerKernel_nonneg {r : ℕ} (hr : 1 ≤ r) (t : ℝ) : 0 ≤ fejerKernel r t := by
  by_cases hcos : Real.cos t = 1
  · have hfeq : fejerKernel r t = fejerKernel r 0 := by
      simp only [fejerKernel, mul_zero, Real.cos_zero]
      exact congrArg (fun S => (1 / (r : ℝ)) * (1 + 2 * S))
        (sum_congr rfl fun m _ => by rw [cos_natMul_eq_one_of_cos_eq_one hcos m])
    rw [hfeq, fejerKernel_zero hr]
    norm_num
  · have hpos : 0 < 1 - Real.cos t := by linarith [lt_of_le_of_ne (Real.cos_le_one t) hcos]
    have hrhs : 0 ≤ (1 - Real.cos ((r : ℝ) * t)) / (r : ℝ) ^ 2 :=
      div_nonneg (by linarith [Real.cos_le_one ((r : ℝ) * t)]) (sq_nonneg _)
    nlinarith only [fejerKernel_mul_one_sub_cos hr t, hpos, hrhs]

/-- Upper bound `fejerKernel r t ≤ 1` for all `r ≥ 1` and `t : ℝ`. -/
theorem fejerKernel_le_one {r : ℕ} (hr : 1 ≤ r) (t : ℝ) : fejerKernel r t ≤ 1 := by
  rw [← fejerKernel_zero hr]
  simp only [fejerKernel, mul_zero, Real.cos_zero, mul_one]
  refine mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) (mul_le_mul_of_nonneg_left
    (sum_le_sum fun m hm => ?_) (by norm_num))) (by positivity)
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hcoeff : 0 ≤ 1 - (m : ℝ) / (r : ℝ) := by
    rw [sub_nonneg, div_le_one hrpos]
    exact_mod_cast le_of_lt (mem_Ico.mp hm).right
  nlinarith only [hcoeff, Real.cos_le_one ((m : ℝ) * t)]

/-- Pointwise decay of the Fejér kernel: `fejerKernel r t ≤ 2 / (r ^ 2 * (1 - cos t))`
whenever `1 ≤ r` and `0 < 1 - cos t`. -/
theorem fejerKernel_le_div {r : ℕ} (hr : 1 ≤ r) {t : ℝ} (ht : 0 < 1 - Real.cos t) :
    fejerKernel r t ≤ 2 / ((r : ℝ) ^ 2 * (1 - Real.cos t)) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  rw [le_div_iff₀ (mul_pos (sq_pos_of_pos hrpos) ht),
    show fejerKernel r t * ((r : ℝ) ^ 2 * (1 - Real.cos t)) =
      (fejerKernel r t * (1 - Real.cos t)) * (r : ℝ) ^ 2 by ring,
    fejerKernel_mul_one_sub_cos hr t, div_mul_cancel₀ _ (pow_ne_zero 2 (ne_of_gt hrpos))]
  linarith [Real.neg_one_le_cos ((r : ℝ) * t)]

/-- Even Fejér-cosine polynomial `A_{r, θ₀}(x)` satisfying
`A_{r, θ₀}(cos θ) = (fejerKernel r (θ - θ₀) + fejerKernel r (θ + θ₀)) / 2`. -/
noncomputable def fejerCosPoly (r : ℕ) (θ₀ : ℝ) : ℝ[X] :=
  C (1 / (r : ℝ)) * (1 + C 2 * ∑ m ∈ Ico 1 r,
    C ((1 - (m : ℝ) / (r : ℝ)) * Real.cos ((m : ℝ) * θ₀)) * Chebyshev.T ℝ (m : ℤ))

/-- Odd Fejér-sine polynomial `B_{r, θ₀}(x)` satisfying
`B_{r, θ₀}(cos θ) * sin θ = (fejerKernel r (θ - θ₀) - fejerKernel r (θ + θ₀)) / 2`. -/
private noncomputable def fejerSinPoly (r : ℕ) (θ₀ : ℝ) : ℝ[X] :=
  C (2 / (r : ℝ)) * ∑ m ∈ Ico 1 r,
    C ((1 - (m : ℝ) / (r : ℝ)) * Real.sin ((m : ℝ) * θ₀)) * Chebyshev.U ℝ ((m : ℤ) - 1)

/-- Evaluation of `fejerCosPoly r θ₀` at `cos θ`. -/
theorem eval_fejerCosPoly_cos (r : ℕ) (θ₀ θ : ℝ) :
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
    simp only [Int.cast_natCast]
    ring
  rw [hsum]
  ring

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
      Real.cos_sub, Real.cos_add, mul_assoc _ ((Chebyshev.U ℝ ((m : ℤ) - 1)).eval _), hU]
    ring
  rw [hsum]
  ring

/-- Degree bound for `fejerCosPoly r θ₀`: `natDegree ≤ r - 1`. -/
theorem natDegree_fejerCosPoly_le (r : ℕ) (θ₀ : ℝ) :
    (fejerCosPoly r θ₀).natDegree ≤ r - 1 := by
  unfold fejerCosPoly
  refine le_trans (natDegree_C_mul_le _ _)
    (le_trans (natDegree_add_le _ _) (max_le (by rw [natDegree_one]; exact Nat.zero_le _) ?_))
  refine le_trans (natDegree_C_mul_le _ _) (natDegree_sum_le_of_forall_le _ _ fun m hm => ?_)
  refine le_trans (natDegree_C_mul_le _ _) ?_
  rw [Chebyshev.natDegree_T, Int.natAbs_natCast]
  have := (mem_Ico.mp hm).right
  omega

private theorem natDegree_fejerSinPoly_le {r : ℕ} (hr : 2 ≤ r) (θ₀ : ℝ) :
    (fejerSinPoly r θ₀).natDegree + 1 ≤ r - 1 := by
  have hle : (fejerSinPoly r θ₀).natDegree ≤ r - 2 := by
    unfold fejerSinPoly
    refine le_trans (natDegree_C_mul_le _ _) (natDegree_sum_le_of_forall_le _ _ fun m hm => ?_)
    refine le_trans (natDegree_C_mul_le _ _) ?_
    rw [Chebyshev.natDegree_U, show ((m : ℤ) - 1 + 1) = (m : ℤ) by ring, Int.natAbs_natCast]
    have h1 := (mem_Ico.mp hm).left
    have h2 := (mem_Ico.mp hm).right
    omega
  omega

/-! ### Section 4: Generalized Interior Ehlich–Zeller and Derivative-Degree Bounds -/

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
      nlinarith only [Real.sin_sq_add_cos_sq θ]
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

private theorem eval_fejerPowPoly_cos (r p : ℕ) (θ₀ θ : ℝ) :
    (fejerPowPoly r p θ₀).eval (Real.cos θ) =
      (fejerKernel r (θ - θ₀) ^ p + fejerKernel r (θ + θ₀) ^ p) / 2 :=
  (eval_fejerPowPair_cos r θ₀ θ p).left

private theorem natDegree_fejerPowPair_le {r : ℕ} (hr : 1 ≤ r) (θ₀ : ℝ) (p : ℕ) :
    (fejerPowPair r θ₀ p).fst.natDegree ≤ p * (r - 1) ∧
    ((fejerPowPair r θ₀ p).snd = 0 ∨ (fejerPowPair r θ₀ p).snd.natDegree + 1 ≤ p * (r - 1)) := by
  have h1mx2 : ((1 : ℝ[X]) - X ^ 2).natDegree ≤ 2 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_X_pow_le 2))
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
      have hsm : (k + 1) * (r - 1) = k * (r - 1) + (r - 1) := Nat.add_one_mul k (r - 1)
      simp only [fejerPowPair]
      refine ⟨le_trans (natDegree_add_le _ _) (max_le
          (le_trans natDegree_mul_le (by omega)) ?_), Or.inr ?_⟩
      · rcases ih2 with h0 | hle
        · simp only [h0, mul_zero, zero_mul, natDegree_zero, Nat.zero_le]
        · exact le_trans natDegree_mul_le (le_trans (Nat.add_le_add_right natDegree_mul_le _)
            (by omega))
      · have hd1 : ((fejerPowPair r θ₀ k).fst * fejerSinPoly r θ₀).natDegree + 1 ≤
            (k + 1) * (r - 1) := by
          have := natDegree_mul_le (p := (fejerPowPair r θ₀ k).fst) (q := fejerSinPoly r θ₀)
          omega
        have hd2 : ((fejerPowPair r θ₀ k).snd * fejerCosPoly r θ₀).natDegree + 1 ≤
            (k + 1) * (r - 1) := ih2.elim
          (fun h0 => by
            simp only [h0, zero_mul, natDegree_zero]
            exact Nat.mul_pos (Nat.succ_pos k) (by omega))
          (fun hle => by
            have := natDegree_mul_le (p := (fejerPowPair r θ₀ k).snd) (q := fejerCosPoly r θ₀)
            omega)
        have := natDegree_add_le ((fejerPowPair r θ₀ k).fst * fejerSinPoly r θ₀)
          ((fejerPowPair r θ₀ k).snd * fejerCosPoly r θ₀)
        omega

private theorem natDegree_fejerPowPoly_le {r : ℕ} (hr : 1 ≤ r) (p : ℕ) (θ₀ : ℝ) :
    (fejerPowPoly r p θ₀).natDegree ≤ p * (r - 1) :=
  (natDegree_fejerPowPair_le hr θ₀ p).left

private theorem eval_fejerPowPoly_nonneg {r : ℕ} (hr : 1 ≤ r) (p : ℕ) (θ₀ : ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ (fejerPowPoly r p θ₀).eval t := by
  rw [← Real.cos_arccos ht.left ht.right, eval_fejerPowPoly_cos]
  have h1 := pow_nonneg (fejerKernel_nonneg hr (Real.arccos t - θ₀)) p
  have h2 := pow_nonneg (fejerKernel_nonneg hr (Real.arccos t + θ₀)) p
  linarith

private theorem eval_fejerPowPoly_le_one {r : ℕ} (hr : 1 ≤ r) (p : ℕ) (θ₀ : ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) : (fejerPowPoly r p θ₀).eval t ≤ 1 := by
  rw [← Real.cos_arccos ht.left ht.right, eval_fejerPowPoly_cos]
  have h1 : fejerKernel r (Real.arccos t - θ₀) ^ p ≤ 1 :=
    pow_le_one₀ (fejerKernel_nonneg hr _) (fejerKernel_le_one hr _)
  have h2 : fejerKernel r (Real.arccos t + θ₀) ^ p ≤ 1 :=
    pow_le_one₀ (fejerKernel_nonneg hr _) (fejerKernel_le_one hr _)
  linarith

private theorem half_le_eval_fejerPowPoly_cos {r : ℕ} (hr : 1 ≤ r) (p : ℕ) (θ₀ : ℝ) :
    (1 / 2 : ℝ) ≤ (fejerPowPoly r p θ₀).eval (Real.cos θ₀) := by
  rw [eval_fejerPowPoly_cos, sub_self, fejerKernel_zero hr, one_pow]
  linarith [pow_nonneg (fejerKernel_nonneg hr (θ₀ + θ₀)) p]

private theorem one_sub_cos_ge_half_of_left {θ θ₀ α : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi) (hθ₀ : θ₀ ∈ Set.Icc (0 : ℝ) Real.pi)
    (hα : 0 < α) (hα1 : α ≤ 1)
    (hu : 1 - Real.cos θ ≤ α / 16) (hu₀ : α ≤ 1 - Real.cos θ₀) :
    α / 2 ≤ 1 - Real.cos (θ - θ₀) ∧ α / 2 ≤ 1 - Real.cos (θ + θ₀) := by
  set u : ℝ := 1 - Real.cos θ
  set u₀ : ℝ := 1 - Real.cos θ₀
  have hu0 : 0 ≤ u := by dsimp only [u]; linarith [Real.cos_le_one θ]
  have hu2 : u ≤ 2 := by dsimp only [u]; linarith [Real.neg_one_le_cos θ]
  have hu₀2 : u₀ ≤ 2 := by dsimp only [u₀]; linarith [Real.neg_one_le_cos θ₀]
  have hsθ_nn := Real.sin_nonneg_of_nonneg_of_le_pi hθ.left hθ.right
  have hsθ₀_nn := Real.sin_nonneg_of_nonneg_of_le_pi hθ₀.left hθ₀.right
  have hsθ : Real.sin θ = Real.sqrt (u * (2 - u)) := by
    rw [← Real.sqrt_sq hsθ_nn]
    congr 1
    dsimp only [u]
    nlinarith only [Real.sin_sq_add_cos_sq θ]
  have hsθ₀ : Real.sin θ₀ = Real.sqrt (u₀ * (2 - u₀)) := by
    rw [← Real.sqrt_sq hsθ₀_nn]
    congr 1
    dsimp only [u₀]
    nlinarith only [Real.sin_sq_add_cos_sq θ₀]
  have hsin_le :
      Real.sin θ * Real.sin θ₀ ≤ u₀ / 2 ∨ (1 < u₀ ∧ Real.sin θ * Real.sin θ₀ ≤ 3 / 8) := by
    by_cases hle1 : u₀ ≤ 1
    · left
      have hmul := mul_le_mul
        (hsθ ▸ Real.sqrt_le_sqrt (by nlinarith only [hu0] : u * (2 - u) ≤ 2 * u))
        (hsθ₀ ▸ Real.sqrt_le_sqrt (by nlinarith only [hα, hu₀] : u₀ * (2 - u₀) ≤ 2 * u₀))
        hsθ₀_nn (Real.sqrt_nonneg _)
      rw [← Real.sqrt_mul (by linarith only [hu0])] at hmul
      exact le_trans hmul (le_trans (Real.sqrt_le_sqrt (by nlinarith only [hu, hu₀, hα] :
        (2 * u) * (2 * u₀) ≤ (u₀ / 2) ^ 2)) (by rw [Real.sqrt_sq (by linarith only [hα, hu₀])]))
    · refine Or.inr ⟨lt_of_not_ge hle1, ?_⟩
      have h1 : Real.sin θ ≤ 3 / 8 := le_trans
        (hsθ ▸ Real.sqrt_le_sqrt (by nlinarith only [hu0, hu, hα1] : u * (2 - u) ≤ (3 / 8 : ℝ) ^ 2))
        (by rw [Real.sqrt_sq (by norm_num)])
      nlinarith only [h1, hsθ_nn, hsθ₀_nn, Real.sin_le_one θ₀]
  have hmain : α / 2 ≤ 1 - Real.cos θ * Real.cos θ₀ - Real.sin θ * Real.sin θ₀ := by
    rw [show 1 - Real.cos θ * Real.cos θ₀ = u₀ + u * (1 - u₀) by dsimp only [u, u₀]; ring]
    rcases hsin_le with h1 | ⟨hgt, h2⟩
    · by_cases hle : u₀ ≤ 1
      · nlinarith only [h1, hle, hu0, hu₀, hα]
      · nlinarith only [h1, hle, hu, hu₀, hu₀2, hα, hα1]
    · nlinarith only [hgt, h2, hu, hu0, hu₀, hu₀2, hα, hα1]
  rw [Real.cos_sub, Real.cos_add]
  exact ⟨by linarith only [hmain], by linarith only [hmain, mul_nonneg hsθ_nn hsθ₀_nn]⟩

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
  have hn : 0 < n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  wlog hleft : x ≤ (k : ℝ) / 32 generalizing x x₀
  · have hright : (n : ℝ) - (k : ℝ) / 32 ≤ x := hbdy.resolve_left hleft
    have hrev (y : ℝ) : 1 - 2 * ((n : ℝ) - y) / (n : ℝ) = -(1 - 2 * y / (n : ℝ)) := by
      field_simp [hnpos.ne']
      ring
    have h := this (x₀ := (n : ℝ) - x₀) (x := (n : ℝ) - x)
      ⟨by linarith [hx₀.2], by linarith [hx₀.1]⟩ ⟨by linarith [hx.2], by linarith [hx.1]⟩
      (Or.inl (by linarith)) (by linarith)
    dsimp only at h ⊢
    rw [hrev, hrev, Real.arccos_neg, Real.arccos_neg] at h
    simpa only [show ∀ a b : ℝ, Real.pi - a - (Real.pi - b) = -(a - b) by intros; ring,
      show ∀ a b : ℝ, Real.pi - a + (Real.pi - b) = -(a + b) + 2 * Real.pi by intros; ring,
      Real.cos_add_two_pi, Real.cos_neg] using h
  intro θ₀ θ
  have ht₀ := affine_mem_Icc_neg_one_one hn (x := x₀)
    ⟨by linarith [hx₀.left, Nat.cast_nonneg (α := ℝ) k],
     by linarith [hx₀.right, Nat.cast_nonneg (α := ℝ) k]⟩
  have ht := affine_mem_Icc_neg_one_one hn hx
  have hcos_t : Real.cos θ = 1 - 2 * x / (n : ℝ) := Real.cos_arccos ht.left ht.right
  have hcos_t₀ : Real.cos θ₀ = 1 - 2 * x₀ / (n : ℝ) := Real.cos_arccos ht₀.left ht₀.right
  have hu : 1 - Real.cos θ ≤ ((k : ℝ) / (n : ℝ)) / 16 := by
    rw [hcos_t, show 1 - (1 - 2 * x / (n : ℝ)) = 2 * x / (n : ℝ) by ring,
      show ((k : ℝ) / (n : ℝ)) / 16 = ((k : ℝ) / 16) / (n : ℝ) by ring]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hnpos)
  have hu₀ : (k : ℝ) / (n : ℝ) ≤ 1 - Real.cos θ₀ := by
    rw [hcos_t₀, show 1 - (1 - 2 * x₀ / (n : ℝ)) = 2 * x₀ / (n : ℝ) by ring]
    exact div_le_div_of_nonneg_right (by linarith [hx₀.left]) (le_of_lt hnpos)
  simpa only [show ((k : ℝ) / (n : ℝ)) / 2 = (k : ℝ) / (2 * (n : ℝ)) by ring] using
    one_sub_cos_ge_half_of_left ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
      (div_pos (by exact_mod_cast (by omega : 0 < k)) hnpos)
      ((div_le_one hnpos).mpr (Nat.cast_le.mpr (by omega))) hu hu₀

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
        by ring, le_div_iff₀ (by positivity)]
      linarith only [hr_lb]
    linarith only [hmul, h50]
  rw [← Real.cos_arccos ht.left ht.right, eval_fejerPowPoly_cos]
  linarith [pow_le_pow_left₀ (fejerKernel_nonneg hr _) (hK_le hfloor.left) p,
    pow_le_pow_left₀ (fejerKernel_nonneg hr _) (hK_le hfloor.right) p]

private theorem exp_mul_inv_25_pow_le_one {q p : ℕ} (h : 40 * q ≤ p) :
    Real.exp (120 * (q : ℝ)) * (1 / 25 : ℝ) ^ p ≤ 1 := by
  have he3 : Real.exp 3 ≤ 25 := by
    have hpow := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) (le_of_lt Real.exp_one_lt_d9) 3
    rw [show Real.exp 3 = (Real.exp 1) ^ 3 by rw [← Real.exp_natCast_mul]; norm_num]
    norm_num at hpow ⊢
    linarith
  have hle : Real.exp (120 * (q : ℝ)) ≤ (25 : ℝ) ^ p := by
    refine le_trans (Real.exp_le_exp.mpr
      (by cast_linarith only [h] : 120 * (q : ℝ) ≤ 3 * (p : ℝ))) ?_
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
    1 ≤ q ∧ 15 * q ≤ d ∧ d ^ 2 ≤ q * n ∧ (q : ℝ) ≤ (d : ℝ) ^ 2 / (n : ℝ) + 1 := by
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
    rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hkpos)] at hmul
    linarith only [hmul]
  have hd_ge : 1400 ≤ d := by nlinarith only [hn_ge, hd2_lo]
  have hd_le_div : 1000 * d ≤ n := by
    have : (1000 * d) ^ 2 ≤ n ^ 2 := by nlinarith only [hkn, hd2_hi]
    nlinarith only [this]
  have hq_ub : (q : ℝ) ≤ (d : ℝ) ^ 2 / (n : ℝ) + 1 := by
    have hnat : q * n ≤ d ^ 2 + n - 1 := by
      dsimp only [q]
      rw [mul_comm]
      exact Nat.mul_div_le (d ^ 2 + n - 1) n
    have hcast : (q : ℝ) * (n : ℝ) ≤ (d : ℝ) ^ 2 + (n : ℝ) := by
      exact_mod_cast (by omega : q * n ≤ d ^ 2 + n)
    rw [← le_div_iff₀ hnpos, show ((d : ℝ) ^ 2 + (n : ℝ)) / (n : ℝ) = (d : ℝ) ^ 2 / (n : ℝ) + 1 by
      field_simp [ne_of_gt hnpos]] at hcast
    exact hcast
  have h15q : 15 * q ≤ d := by
    have h1 : (d : ℝ) ^ 2 / (n : ℝ) ≤ (d : ℝ) / 1000 := by
      rw [div_le_div_iff₀ hnpos (by norm_num)]
      cast_nlinarith only [hd_le_div]
    exact_mod_cast (by cast_linarith only [hq_ub, h1, hd_ge] : (15 : ℝ) * (q : ℝ) ≤ (d : ℝ))
  refine ⟨by exact_mod_cast le_of_lt (by linarith only [hsqrt_ge1, hr_ge] : (1 : ℝ) < (r : ℝ)),
    by linarith only [hsqrt_ge1,
      Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 10 * Real.sqrt ((n : ℝ) / (k : ℝ)) by positivity)],
    hr_sq, le_trans (Nat.mul_le_mul_left pPow (Nat.sub_le r 1)) (Nat.div_mul_le_self d r),
    ?_, h15q, ?_, hq_ub⟩
  · dsimp only [q]
    rw [Nat.le_div_iff_mul_le (by omega : 0 < n)]
    have : 1 ≤ d ^ 2 := by nlinarith only [hd_ge]
    omega
  · dsimp only [q]
    have := Nat.div_add_mod (d ^ 2 + n - 1) n
    have := Nat.mod_lt (d ^ 2 + n - 1) (by omega : 0 < n)
    have := mul_comm ((d ^ 2 + n - 1) / n) n
    omega

private theorem interior_ez_forty_q_le {n k d : ℕ}
    (hk : 2_000_000 ≤ k) (hkn : 2 * k ≤ n + 1) (hd2_lo : n < 2 * d ^ 2)
    (hd2_hi : 1_000_000 * d ^ 2 ≤ n * k) :
    let r : ℕ := Nat.ceil (10 * Real.sqrt ((n : ℝ) / (k : ℝ)))
    let q : ℕ := (d ^ 2 + n - 1) / n
    40 * q ≤ d / r := by
  intro r q
  obtain ⟨hr1, hr_ub, _, _, _, _, _, hq_ub⟩ := interior_ez_rq_bounds hk hkn hd2_lo hd2_hi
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
      cast_linarith only [hd2_hi]
    have hsq_eq : S * Real.sqrt ((n : ℝ) * (k : ℝ)) = (n : ℝ) := by
      dsimp only [S]
      rw [← Real.sqrt_mul (by positivity), show (n : ℝ) / (k : ℝ) *
        ((n : ℝ) * (k : ℝ)) = (n : ℝ) ^ 2 by field_simp [ne_of_gt hkpos],
        Real.sqrt_sq (le_of_lt hnpos)]
    have hmul : 1000 * (d : ℝ) * S ≤ (n : ℝ) := by
      rw [← hsq_eq, mul_comm S]
      exact mul_le_mul_of_nonneg_right hdk (le_of_lt hS_pos)
    nlinarith only [hmul, Nat.cast_nonneg (α := ℝ) d, hS_pos]
  have h2 : (41 : ℝ) ≤ (d : ℝ) / (22 * S) := by
    rw [le_div_iff₀ (by positivity)]
    have hk2m : (2_000_000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hnd : (n : ℝ) < 2 * (d : ℝ) ^ 2 := by exact_mod_cast hd2_lo
    have hdiv := div_le_div_of_nonneg_left (le_of_lt hnpos) (by norm_num : (0 : ℝ) < 2_000_000) hk2m
    have hSsq : S ^ 2 = (n : ℝ) / (k : ℝ) := Real.sq_sqrt (by positivity)
    have hsq : (41 * (22 * S)) ^ 2 ≤ (d : ℝ) ^ 2 := by
      nlinarith only [hSsq, hdiv, hnd]
    nlinarith only [hsq, hS_pos, Nat.cast_nonneg (α := ℝ) d]
  have h40 : (40 * q : ℝ) * (r : ℝ) ≤ (d : ℝ) := by
    rw [← le_div_iff₀ hrpos]
    linarith only [hq_ub, h1, h2, hratio,
      show (d : ℝ) / (11 * S) = (d : ℝ) / (22 * S) + (d : ℝ) / (22 * S) by ring]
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
    simp only [aff, eval_sub, eval_mul, eval_C, eval_X]
    ring
  constructor
  · have haff_deg : aff.natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans
        (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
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
  obtain ⟨hr1, _, hr_sq, hp_deg, hq1, h15q, hqd2, _⟩ :=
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
        dsimp only [a]
        field_simp [ne_of_gt hnpos]
        ring
      cast_nlinarith only [ha_le, hkn', hmul, show (0 : ℝ) ≤ a by positivity]
    exact abs_eval_le_four_thirds_mul_of_interior_max hQ_deg (by omega) hQ_B
      (by positivity) hda hint hmax
  · have hbdy : xStar ≤ (k : ℝ) / 32 ∨ (n : ℝ) - (k : ℝ) / 32 ≤ xStar := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hint
      exact hint.elim (fun h1 => Or.inl (by linarith only [h1, ha_le]))
        (fun h2 => Or.inr (by linarith only [h2, ha_le]))
    have ht := affine_mem_Icc_neg_one_one hn hxStar
    have haff : (C (1 : ℝ) - C (2 / (n : ℝ)) * X).eval xStar = 1 - 2 * xStar / (n : ℝ) := by
      simp only [eval_sub, eval_mul, eval_C, eval_X]
      ring
    rw [eval_mul, eval_comp, haff, abs_mul,
      abs_of_nonneg (eval_fejerPowPoly_nonneg hr1 (d / r) _ ht)]
    have hprod := mul_le_mul (abs_eval_le_exp_coppersmith_rivlin hp hq1 h15q hqd2 hB hxStar)
      (fejerPowPoly_boundary_le (p := d / r) (by omega) hkn hr1 hr_sq hx₀ hxStar hbdy)
      (eval_fejerPowPoly_nonneg hr1 (d / r) _ ht) (by positivity)
    have hcancel := mul_le_mul_of_nonneg_right
      (exp_mul_inv_25_pow_le_one (interior_ez_forty_q_le hk hkn hd2_lo hd2_hi)) hB0
    nlinarith only [hprod, hcancel, hB0]

/-- **Generalized interior Ehlich–Zeller boundedness** [EhlichZeller1964], [CoppersmithRivlin1992]:
if `p` has degree at most `d`, `2_000_000 ≤ k`, `2 * k ≤ n + 1`, `1_000_000 * d ^ 2 ≤ n * k`, and
`|p(j)| ≤ B` on `{0, …, n}`, then `|p(x₀)| ≤ (8 / 3) * B` for every `x₀ ∈ [k / 2, n - k / 2]`. -/
theorem abs_eval_le_eight_thirds_of_interior {n k d : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ d) (hk : 2_000_000 ≤ k) (hkn : 2 * k ≤ n + 1)
    (hd2_hi : 1_000_000 * d ^ 2 ≤ n * k) {B : ℝ}
    (hB : ∀ j ≤ n, |p.eval (j : ℝ)| ≤ B)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc ((k : ℝ) / 2) ((n : ℝ) - (k : ℝ) / 2)) :
    |p.eval x₀| ≤ (8 / 3 : ℝ) * B := by
  have hn : 0 < n := by omega
  have hx₀Icc : x₀ ∈ Set.Icc (0 : ℝ) (n : ℝ) :=
    ⟨by linarith [hx₀.left, Nat.cast_nonneg (α := ℝ) k],
      by linarith [hx₀.right, Nat.cast_nonneg (α := ℝ) k]⟩
  by_cases hd2_lo : 2 * d ^ 2 ≤ n
  · have hEZ := sub_mul_abs_eval_le_of_forall_nat hp hn hB hx₀Icc
    cast_nlinarith only [hEZ, hd2_lo, hn, abs_nonneg (p.eval x₀)]
  · push Not at hd2_lo
    obtain ⟨hr1, _, _, _, _, _, _, _⟩ := interior_ez_rq_bounds hk hkn hd2_lo hd2_hi
    set r : ℕ := Nat.ceil (10 * Real.sqrt ((n : ℝ) / (k : ℝ)))
    set θ₀ : ℝ := Real.arccos (1 - 2 * x₀ / (n : ℝ))
    set aff : ℝ[X] := C (1 : ℝ) - C (2 / (n : ℝ)) * X
    set P : ℝ[X] := (fejerPowPoly r (d / r) θ₀).comp aff
    obtain ⟨xStar, hxStar, hmax⟩ := exists_max_abs_eval_Icc (p * P) (Nat.cast_nonneg n)
    have hQ_max := abs_eval_fejer_damped_max_le hp hk hkn hd2_lo hd2_hi hB hx₀ hxStar hmax
    have ht₀ := affine_mem_Icc_neg_one_one hn hx₀Icc
    have haff_x₀ : aff.eval x₀ = 1 - 2 * x₀ / (n : ℝ) := by
      simp only [aff, eval_sub, eval_mul, eval_C, eval_X]
      ring
    have hQ_x₀ : |(p * P).eval x₀| ≤ (4 / 3 : ℝ) * B := le_trans (hmax x₀ hx₀Icc) hQ_max
    have hP_x₀ : (1 / 2 : ℝ) ≤ (fejerPowPoly r (d / r) θ₀).eval (1 - 2 * x₀ / (n : ℝ)) := by
      rw [← Real.cos_arccos ht₀.left ht₀.right]
      exact half_le_eval_fejerPowPoly_cos hr1 (d / r) θ₀
    rw [eval_mul, eval_comp, haff_x₀, abs_mul,
      abs_of_nonneg (eval_fejerPowPoly_nonneg hr1 (d / r) θ₀ ht₀)] at hQ_x₀
    have hhalf := mul_le_mul_of_nonneg_left hP_x₀ (abs_nonneg (p.eval x₀))
    linarith only [hQ_x₀, hhalf]

private theorem mul_mul_sq_le_of_deriv_large_k {n k d : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ d) (hk : 2_000_000 ≤ k) (hkn : 2 * k ≤ n + 1)
    {B δ ξ : ℝ} (hδ0 : 0 < δ) (hδB : δ ≤ B)
    (hB : ∀ j ≤ n, |p.eval (j : ℝ)| ≤ B)
    (hξ : ξ ∈ Set.Icc ((k : ℝ) - 1) ((n : ℝ) - (k : ℝ) + 1))
    (hderiv : δ ≤ |p.derivative.eval ξ|) :
    (n : ℝ) * (k : ℝ) * δ ^ 2 ≤ 6_000_000 * B ^ 2 * (d : ℝ) ^ 2 := by
  by_cases hdeg_hi : 1_000_000 * d ^ 2 ≤ n * k
  · have hbern := sqrt_mul_abs_eval_derivative_le_Icc hp
      (fun x hx => abs_eval_le_eight_thirds_of_interior hp hk hkn hdeg_hi hB hx)
      (x := ξ) ⟨by cast_linarith only [hk, hξ.left], by cast_linarith only [hk, hξ.right]⟩
    have hprod : (n : ℝ) * (k : ℝ) / 32 ≤
        (ξ - (k : ℝ) / 2) * (((n : ℝ) - (k : ℝ) / 2) - ξ) := by
      rcases le_total (ξ - (k : ℝ) / 2) ((n : ℝ) / 8) with hle | hge
      · have h1 : (k : ℝ) / 4 ≤ ξ - (k : ℝ) / 2 := by cast_linarith only [hk, hξ.left]
        have h2 : (n : ℝ) / 4 ≤ ((n : ℝ) - (k : ℝ) / 2) - ξ := by cast_linarith only [hk, hkn, hle]
        nlinarith only [h1, h2, Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k]
      · have h1 : (k : ℝ) / 4 ≤ ((n : ℝ) - (k : ℝ) / 2) - ξ := by cast_linarith only [hk, hξ.right]
        nlinarith only [h1, hge, Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k]
    have hsq := pow_le_pow_left₀ (by positivity)
      (le_trans (mul_le_mul (Real.sqrt_le_sqrt hprod) hderiv (le_of_lt hδ0) (Real.sqrt_nonneg _))
        hbern) 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    nlinarith only [hsq, sq_nonneg ((d : ℝ) * B)]
  · have hlt := Nat.lt_of_not_le hdeg_hi
    have hδ2 : δ ^ 2 ≤ B ^ 2 := by nlinarith only [hδ0, hδB]
    have hnk : (n : ℝ) * (k : ℝ) ≤ 1_000_000 * (d : ℝ) ^ 2 := by
      exact_mod_cast hlt.le
    nlinarith only [hnk, hδ2, sq_nonneg δ, sq_nonneg (d : ℝ)]

/-- **Univariate Paturi interior derivative-degree inequality** [Paturi1992]: if `p` has degree at
most `d`, `|p(j)| ≤ B` on `{0, …, n}`, and `|p'(ξ)| ≥ δ` at some `ξ ∈ [k - 1, n - k + 1]` with
`1 ≤ k`, `2 * k ≤ n + 1`, and `0 ≤ δ ≤ B`, then
`n * k * δ ^ 2 ≤ 6_000_000 * B ^ 2 * d ^ 2`. -/
theorem mul_mul_sq_le_of_deriv_at_interior {n k d : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ d) (hk : 1 ≤ k) (hkn : 2 * k ≤ n + 1)
    {B δ ξ : ℝ} (hδ0 : 0 ≤ δ) (hδB : δ ≤ B)
    (hB : ∀ j ≤ n, |p.eval (j : ℝ)| ≤ B)
    (hξ : ξ ∈ Set.Icc ((k : ℝ) - 1) ((n : ℝ) - (k : ℝ) + 1))
    (hderiv : δ ≤ |p.derivative.eval ξ|) :
    (n : ℝ) * (k : ℝ) * δ ^ 2 ≤ 6_000_000 * B ^ 2 * (d : ℝ) ^ 2 := by
  rcases eq_or_lt_of_le hδ0 with rfl | hδpos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity
  by_cases hk_small : k < 2_000_000
  · have hnpos : 0 < n := by omega
    have hξ0n : ξ ∈ Set.Icc (0 : ℝ) (n : ℝ) :=
      ⟨by cast_linarith only [hk, hξ.left], by cast_linarith only [hk, hξ.right]⟩
    have hIcc : ∀ j ≤ n, p.eval (j : ℝ) ∈ Set.Icc (-B) B := fun j hj => abs_le.mp (hB j hj)
    have hmk := mul_le_sq_mul_of_le_abs_eval_derivative hp hnpos hIcc hξ0n hδ0 hderiv
    have h1 : δ * (n : ℝ) ≤ 3 * B * (d : ℝ) ^ 2 := by
      nlinarith only [hmk, hδB, sq_nonneg (d : ℝ)]
    have hB0 : 0 ≤ B := le_trans hδ0 hδB
    have hkr : (k : ℝ) ≤ 2_000_000 := by exact_mod_cast le_of_lt hk_small
    have hstep1 : (n : ℝ) * (k : ℝ) * δ ^ 2 ≤ 3 * (k : ℝ) * δ * B * (d : ℝ) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (k : ℝ) * δ)
      linarith only [hm]
    have hstep2 : (k : ℝ) * δ ≤ 2_000_000 * B := by nlinarith only [hkr, hδ0, hδB]
    have hstep3 := mul_le_mul_of_nonneg_right hstep2 (by positivity : (0 : ℝ) ≤ 3 * B * (d : ℝ) ^ 2)
    linarith only [hstep1, hstep3]
  · exact mul_mul_sq_le_of_deriv_large_k hp (Nat.le_of_not_lt hk_small) hkn hδpos hδB hB hξ hderiv

end Polynomial
