/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import CslibFrontier.Foundations.Analysis.NewmanRational.AbsApprox
import CslibFrontier.Foundations.Analysis.SpecialFunctions.FejerKernel
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bernstein–de la Vallée Poussin Polynomial Lower Bound on `|x|`

This module proves the linear-in-`1 / n` uniform lower bound `1 / (2 * π * (2 * n + 3))` for
approximating `|x|` on `[-1, 1]` by any real polynomial of degree at most `n`, via discrete
midpoint quadrature against the shifted de la Vallée Poussin kernel.

## Main results

* `Cslib.Analysis.Newman.inv_linear_le_sup_abs_sub_poly`: for every `n : ℕ` and every polynomial
  `p : ℝ[X]` with `p.natDegree ≤ n`, there exists `x ∈ [-1, 1]` such that
  `1 / (2 * π * (2 * n + 3)) ≤ |(|x|) - p.eval x|`.

## Implementation notes

* The proof avoids continuous Lebesgue integration by pairing `|cos θ|` and the even part of
  `p (cos θ)` against the shifted de la Vallée Poussin kernel `vpKernel M θ` on the `2 * L`-point
  midpoint grid `midAngle L j = (2 * j + 1) * π / (4 * L)` and passing to `L → ∞`.
* Exact discrete orthogonality on the midpoint grid shows that `vpKernel (n / 2 + 1)` reproduces
  `q.eval 0` for every even polynomial `q` of degree `≤ n`, while its discrete `L¹`-norm is
  bounded by `3` from the nonnegativity and unit average of `Polynomial.fejerKernel`.
* Evaluating the discrete cosine inner products of `|cos θ|` via telescoping Dirichlet sums yields
  the limiting value `vpLimVal M ≥ 4 / (2 * π * (2 * n + 3))`, giving a contradiction if
  `‖|x| - p(x)‖_∞ < 1 / (2 * π * (2 * n + 3))`.

## References

* S. Bernstein, *Sur la meilleure approximation de `|x|` par des polynômes de degrés donnés*,
  *Acta Math.* 37 (1913), 1–57 (locator not verified against primary text)
* Ch. de la Vallée Poussin, *Leçons sur l'approximation des fonctions d'une variable réelle*, 1919
  (locator not verified against primary text)
-/

public section

namespace Cslib.Analysis.Newman

open Finset Polynomial

/-! ### 1. Shifted de la Vallée Poussin kernel and midpoint quadrature -/

section MidpointQuadrature

/-- Shifted de la Vallée Poussin kernel `2 * (2M) * F_{2M}(2θ - π) - M * F_M(2θ - π)`. -/
private noncomputable def vpKernel (M : ℕ) (θ : ℝ) : ℝ :=
  2 * (((2 * M : ℕ) : ℝ) * Polynomial.fejerKernel (2 * M) (2 * θ - Real.pi)) -
    (M : ℝ) * Polynomial.fejerKernel M (2 * θ - Real.pi)

/-- Midpoint quadrature angle `(2 * j + 1) * π / (4 * L)`. -/
private noncomputable def midAngle (L j : ℕ) : ℝ :=
  (2 * (j : ℝ) + 1) * Real.pi / (4 * (L : ℝ))

/-- Limiting Fourier value of `(1 / (2L)) * ∑ |cos (midAngle L j)| * vpKernel M (midAngle L j)`.
-/
private noncomputable def vpLimVal (M : ℕ) : ℝ :=
  (2 / Real.pi) *
    (1 - (∑ m ∈ Ico 1 M, 2 / (4 * (m : ℝ) ^ 2 - 1)) -
      ∑ m ∈ Ico M (2 * M), 2 * (2 - (m : ℝ) / (M : ℝ)) / (4 * (m : ℝ) ^ 2 - 1))

private theorem two_mul_cos_mul_cos (a b : ℝ) :
    2 * Real.cos a * Real.cos b = Real.cos (a + b) + Real.cos (a - b) := by
  linarith [Real.cos_add a b, Real.cos_sub a b]

private theorem cos_natMul_two_mul_sub_pi (m : ℕ) (θ : ℝ) :
    Real.cos ((m : ℝ) * (2 * θ - Real.pi)) = (-1 : ℝ) ^ m * Real.cos (2 * (m : ℝ) * θ) := by
  rw [mul_sub, Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, mul_zero, add_zero]
  ring_nf

private theorem vpKernel_expand {M : ℕ} (hM : 1 ≤ M) (θ : ℝ) :
    vpKernel M θ = 1 +
      2 * (∑ m ∈ Ico 1 M, (-1 : ℝ) ^ m * Real.cos (2 * (m : ℝ) * θ)) +
      2 * (∑ m ∈ Ico M (2 * M),
        (-1 : ℝ) ^ m * (2 - (m : ℝ) / (M : ℝ)) * Real.cos (2 * (m : ℝ) * θ)) := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfrac : ∀ m : ℕ, 1 - (m : ℝ) / ((2 * M : ℕ) : ℝ) = (2 - (m : ℝ) / (M : ℝ)) / 2 := fun m => by
    push_cast
    field_simp [hM_ne]
  dsimp only [vpKernel]
  rw [Polynomial.mul_fejerKernel_eq (by omega : 1 ≤ 2 * M), Polynomial.mul_fejerKernel_eq hM,
    ← Finset.Ico_union_Ico_eq_Ico hM (by omega : M ≤ 2 * M),
    Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 1 M (2 * M))]
  simp_rw [hfrac, cos_natMul_two_mul_sub_pi]
  sum_ring

private theorem mul_vpKernel_expand {M : ℕ} (hM : 1 ≤ M) (c θ : ℝ) :
    c * vpKernel M θ = c +
      (∑ m ∈ Ico 1 M, (2 * (-1 : ℝ) ^ m) * (c * Real.cos (2 * (m : ℝ) * θ))) +
      ∑ m ∈ Ico M (2 * M),
        (2 * (-1 : ℝ) ^ m * (2 - (m : ℝ) / (M : ℝ))) * (c * Real.cos (2 * (m : ℝ) * θ)) := by
  sum_ring [vpKernel_expand hM]

private theorem sum_cos_midpoint_telescope (N : ℕ) (α : ℝ) (hsin : Real.sin (α / 2) ≠ 0) :
    ∑ j ∈ range N, Real.cos ((2 * (j : ℝ) + 1) * (α / 2)) =
      Real.sin ((N : ℝ) * α) / (2 * Real.sin (α / 2)) := by
  rw [eq_div_iff (mul_ne_zero two_ne_zero hsin), Finset.sum_mul]
  have hterm : ∀ j : ℕ, Real.cos ((2 * (j : ℝ) + 1) * (α / 2)) * (2 * Real.sin (α / 2)) =
      Real.sin (((j + 1 : ℕ) : ℝ) * α) - Real.sin ((j : ℝ) * α) := fun j => by
    have h1 := Real.sin_add ((2 * (j : ℝ) + 1) * (α / 2)) (α / 2)
    have h2 := Real.sin_sub ((2 * (j : ℝ) + 1) * (α / 2)) (α / 2)
    have hadd : (2 * (j : ℝ) + 1) * (α / 2) + α / 2 = ((j + 1 : ℕ) : ℝ) * α := by
      push_cast
      ring
    have hsub : (2 * (j : ℝ) + 1) * (α / 2) - α / 2 = (j : ℝ) * α := by ring
    rw [hadd] at h1
    rw [hsub] at h2
    linarith
  simp_rw [hterm]
  rw [Finset.sum_range_sub (fun j : ℕ => Real.sin ((j : ℝ) * α)) N, Nat.cast_zero, zero_mul,
    Real.sin_zero, sub_zero]

variable {L : ℕ}

private theorem sum_midpoint_cos_mul_eq {N : ℕ} {c : ℝ} (hL : 1 ≤ L) (hc0 : 0 < c)
    (hc_lt : c < 4 * (L : ℝ)) :
    ∑ j ∈ range N, Real.cos (c * midAngle L j) =
      Real.sin ((N : ℝ) * (c * Real.pi / (2 * (L : ℝ)))) /
        (2 * Real.sin (c * Real.pi / (4 * (L : ℝ)))) := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  set α := c * Real.pi / (2 * (L : ℝ))
  have hα_half : α / 2 = c * Real.pi / (4 * (L : ℝ)) := by
    dsimp only [α]
    ring
  have hsin_pos : 0 < α / 2 := by
    rw [hα_half]
    positivity
  have hsin_ne : Real.sin (α / 2) ≠ 0 := by
    refine (Real.sin_pos_of_pos_of_lt_pi hsin_pos ?_).ne'
    rw [hα_half, div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have heq : ∀ j ∈ range N,
      Real.cos (c * midAngle L j) = Real.cos ((2 * (j : ℝ) + 1) * (α / 2)) := fun j _ => by
    congr 1
    rw [hα_half]
    dsimp only [midAngle]
    ring
  rw [Finset.sum_congr rfl heq, sum_cos_midpoint_telescope N α hsin_ne, hα_half]

private theorem sum_midpoint_cos_even_zero {r : ℕ} (hr1 : 1 ≤ r) (hrL : r < 2 * L) :
    ∑ j ∈ range (2 * L), Real.cos (2 * (r : ℝ) * midAngle L j) = 0 := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have harg : ((2 * L : ℕ) : ℝ) * (2 * (r : ℝ) * Real.pi / (2 * (L : ℝ))) =
      ((2 * r : ℕ) : ℝ) * Real.pi := by
    push_cast
    field_simp [hL_pos.ne']
  rw [sum_midpoint_cos_mul_eq (by omega) (by positivity) (by cast_linarith [hrL]), harg,
    Real.sin_nat_mul_pi, zero_div]

private theorem sum_midpoint_fejer_eq {K : ℕ} (hK : 1 ≤ K) (hKL : K ≤ 2 * L) :
    (1 / (2 * (L : ℝ))) * ∑ j ∈ range (2 * L),
        (K : ℝ) * Polynomial.fejerKernel K (2 * midAngle L j - Real.pi) = 1 := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  simp_rw [Polynomial.mul_fejerKernel_eq hK, cos_natMul_two_mul_sub_pi]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum, Finset.sum_comm]
  have hzero : ∑ m ∈ Ico 1 K, ∑ j ∈ range (2 * L),
      (1 - (m : ℝ) / (K : ℝ)) * ((-1 : ℝ) ^ m * Real.cos (2 * (m : ℝ) * midAngle L j)) = 0 :=
    Finset.sum_eq_zero fun m hm => by
      have hm_lt : m < 2 * L := by
        have := (mem_Ico.mp hm).2
        omega
      simp_rw [← mul_assoc]
      rw [← Finset.mul_sum, sum_midpoint_cos_even_zero (mem_Ico.mp hm).1 hm_lt, mul_zero]
  rw [hzero, mul_zero, add_zero]
  push_cast
  field_simp [hL_pos.ne']

private theorem sum_midpoint_cos_orth {M k r : ℕ} (hk : k < M) (hr : r < 2 * M)
    (hML : 2 * M ≤ L) :
    (1 / (2 * (L : ℝ))) * ∑ j ∈ range (2 * L),
        Real.cos (2 * (k : ℝ) * midAngle L j) * Real.cos (2 * (r : ℝ) * midAngle L j) =
      if k = r then (if k = 0 then 1 else 1 / 2) else 0 := by
  have hk2 : k < 2 * M := by omega
  clear hk
  wlog hkr : k ≤ r generalizing k r
  · have h := this (k := r) (r := k) hk2 hr (by omega)
    have hcomm : ∀ j,
        Real.cos (2 * (k : ℝ) * midAngle L j) * Real.cos (2 * (r : ℝ) * midAngle L j) =
        Real.cos (2 * (r : ℝ) * midAngle L j) * Real.cos (2 * (k : ℝ) * midAngle L j) :=
      fun _ => mul_comm _ _
    simp_rw [hcomm]
    rw [h]
    simp only [show k ≠ r by omega, show r ≠ k by omega, ↓reduceIte]
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  -- Linearize the product `cos (2kθ) * cos (2rθ)` into sum and difference frequencies.
  have hprod : ∀ j ∈ range (2 * L),
      Real.cos (2 * (k : ℝ) * midAngle L j) * Real.cos (2 * (r : ℝ) * midAngle L j) =
        (Real.cos (2 * ((k + r : ℕ) : ℝ) * midAngle L j) +
          Real.cos (2 * ((r - k : ℕ) : ℝ) * midAngle L j)) / 2 := fun j _ => by
    have h2 := two_mul_cos_mul_cos (2 * (r : ℝ) * midAngle L j) (2 * (k : ℝ) * midAngle L j)
    have hadd : 2 * (r : ℝ) * midAngle L j + 2 * (k : ℝ) * midAngle L j =
        2 * ((k + r : ℕ) : ℝ) * midAngle L j := by
      push_cast
      ring
    have hsub : 2 * (r : ℝ) * midAngle L j - 2 * (k : ℝ) * midAngle L j =
        2 * ((r - k : ℕ) : ℝ) * midAngle L j := by
      rw [Nat.cast_sub hkr]
      ring
    rw [hadd, hsub] at h2
    linarith
  have hsum : ∀ n : ℕ, n < 2 * L →
      ∑ j ∈ range (2 * L), Real.cos (2 * (n : ℝ) * midAngle L j) =
        if n = 0 then 2 * (L : ℝ) else 0 := fun n hn => by
    split_ifs with h0
    · simp [h0]
    · exact sum_midpoint_cos_even_zero (by omega) hn
  rw [Finset.sum_congr rfl hprod, ← Finset.sum_div, Finset.sum_add_distrib,
    hsum (k + r) (by omega), hsum (r - k) (by omega)]
  by_cases heq : k = r
  · subst heq
    by_cases hk0 : k = 0
    · simp only [hk0, add_zero, Nat.sub_self, ↓reduceIte]
      field_simp [hL_pos.ne']
      ring
    · simp only [Nat.sub_self, ↓reduceIte, hk0, show k + k ≠ 0 by omega]
      field_simp [hL_pos.ne']
      ring
  · simp only [heq, show k + r ≠ 0 by omega, show r - k ≠ 0 by omega, ↓reduceIte, add_zero,
      zero_div, mul_zero]

private theorem sum_midpoint_cos_mul_vp {M k : ℕ} (hM : 1 ≤ M) (hk : k < M) (hML : 2 * M ≤ L) :
    (1 / (2 * (L : ℝ))) * ∑ j ∈ range (2 * L),
        Real.cos (2 * (k : ℝ) * midAngle L j) * vpKernel M (midAngle L j) = (-1 : ℝ) ^ k := by
  have horth : ∀ (c : ℝ) {m : ℕ}, m < 2 * M →
      (1 / (2 * (L : ℝ))) * ∑ j ∈ range (2 * L),
          c * (Real.cos (2 * (k : ℝ) * midAngle L j) * Real.cos (2 * (m : ℝ) * midAngle L j)) =
        c * (if k = m then (if k = 0 then 1 else 1 / 2) else 0) := fun c {m} hm => by
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / (2 * (L : ℝ))), mul_assoc,
      sum_midpoint_cos_orth hk hm hML]
  simp_rw [mul_vpKernel_expand hM]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, mul_add, mul_add]
  have hterm0 : (1 / (2 * (L : ℝ))) * ∑ j ∈ range (2 * L), Real.cos (2 * (k : ℝ) * midAngle L j) =
      if k = 0 then 1 else 0 := by
    have h0 := sum_midpoint_cos_orth (L := L) hk (by omega : 0 < 2 * M) hML
    by_cases hk0 : k = 0 <;> simpa [hk0] using h0
  have hterm1 : (1 / (2 * (L : ℝ))) * ∑ j ∈ range (2 * L), ∑ m ∈ Ico 1 M,
        (2 * (-1 : ℝ) ^ m) *
          (Real.cos (2 * (k : ℝ) * midAngle L j) * Real.cos (2 * (m : ℝ) * midAngle L j)) =
      if k = 0 then 0 else (-1 : ℝ) ^ k := by
    rw [Finset.sum_comm, Finset.mul_sum]
    have hinner : ∀ m ∈ Ico 1 M,
        (1 / (2 * (L : ℝ))) * ∑ j ∈ range (2 * L), (2 * (-1 : ℝ) ^ m) *
            (Real.cos (2 * (k : ℝ) * midAngle L j) * Real.cos (2 * (m : ℝ) * midAngle L j)) =
          if k = m then (-1 : ℝ) ^ m else 0 := fun m hm => by
      have hm_lt : m < 2 * M := by
        have := (mem_Ico.mp hm).2
        omega
      rw [horth _ hm_lt]
      split_ifs with hkm hk0
      · have := (mem_Ico.mp hm).1
        omega
      · ring
      · ring
    rw [Finset.sum_congr rfl hinner]
    split_ifs with hk0
    · exact Finset.sum_eq_zero fun m hm => by
        have := (mem_Ico.mp hm).1
        simp only [show k ≠ m by omega, ↓reduceIte]
    · rw [Finset.sum_eq_single k (fun m _ hne => by simp only [hne.symm, ↓reduceIte])
        (fun h => absurd (mem_Ico.mpr ⟨by omega, hk⟩) h)]
      simp only [↓reduceIte]
  have hterm2 : (1 / (2 * (L : ℝ))) * ∑ j ∈ range (2 * L), ∑ m ∈ Ico M (2 * M),
        (2 * (-1 : ℝ) ^ m * (2 - (m : ℝ) / (M : ℝ))) *
          (Real.cos (2 * (k : ℝ) * midAngle L j) * Real.cos (2 * (m : ℝ) * midAngle L j)) = 0 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    have := (mem_Ico.mp hm).1
    rw [horth _ (mem_Ico.mp hm).2]
    simp only [show k ≠ m by omega, ↓reduceIte, mul_zero]
  rw [hterm0, hterm1, hterm2]
  split_ifs with hk0 <;> simp [hk0]

private theorem even_pow_cos_expansion (k : ℕ) :
    ∃ c : ℕ → ℝ, ∀ θ : ℝ,
      (Real.cos θ) ^ (2 * k) = ∑ r ∈ range (k + 1), c r * Real.cos (2 * (r : ℝ) * θ) := by
  induction k with
  | zero => exact ⟨fun _ => 1, fun θ => by simp⟩
  | succ m ih =>
    obtain ⟨c, hc⟩ := ih
    -- Multiply each harmonic `cos (2rθ)` by `cos² θ = (1 + cos 2θ) / 2`.
    have hstep : ∀ (r : ℕ) (θ : ℝ), Real.cos (2 * (r : ℝ) * θ) * Real.cos θ ^ 2 =
        (1 / 2) * Real.cos (2 * (r : ℝ) * θ) + (1 / 4) * Real.cos (2 * ((r + 1 : ℕ) : ℝ) * θ) +
          (1 / 4) * Real.cos (2 * ((Int.natAbs ((r : ℤ) - 1) : ℕ) : ℝ) * θ) := fun r θ => by
      have hsq : Real.cos θ ^ 2 = (1 + Real.cos (2 * θ)) / 2 := by linarith [Real.cos_two_mul θ]
      have hprod := two_mul_cos_mul_cos (2 * (r : ℝ) * θ) (2 * θ)
      have hadd : 2 * (r : ℝ) * θ + 2 * θ = 2 * ((r + 1 : ℕ) : ℝ) * θ := by
        push_cast
        ring
      have hsub : Real.cos (2 * (r : ℝ) * θ - 2 * θ) =
          Real.cos (2 * ((Int.natAbs ((r : ℤ) - 1) : ℕ) : ℝ) * θ) := by
        cases r with
        | zero => simp [Real.cos_neg]
        | succ s =>
          congr 1
          simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Int.natAbs_natCast]
          ring
      rw [hadd, hsub] at hprod
      rw [hsq]
      linarith
    refine ⟨fun j => ∑ r ∈ range (m + 1), c r * ((if j = r then 1 / 2 else 0) +
        (if j = r + 1 then 1 / 4 else 0) +
        (if j = Int.natAbs ((r : ℤ) - 1) then 1 / 4 else 0)), fun θ => ?_⟩
    have hexp : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [hexp, pow_add, hc θ, Finset.sum_mul]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrm : r < m + 1 := mem_range.mp hr
    have hsite : ∀ t < m + 2, ∀ v : ℝ,
        ∑ j ∈ range (m + 2), (if j = t then v else 0) * Real.cos (2 * (j : ℝ) * θ) =
          v * Real.cos (2 * (t : ℝ) * θ) := fun t ht v => by
      simp [ite_mul, mem_range.mpr ht]
    rw [mul_assoc, hstep r θ]
    have hinner : ∑ j ∈ range (m + 2), c r * ((if j = r then 1 / 2 else 0) +
          (if j = r + 1 then 1 / 4 else 0) +
          (if j = Int.natAbs ((r : ℤ) - 1) then 1 / 4 else 0)) * Real.cos (2 * (j : ℝ) * θ) =
        c r * ((∑ j ∈ range (m + 2),
            (if j = r then (1 / 2 : ℝ) else 0) * Real.cos (2 * (j : ℝ) * θ)) +
          (∑ j ∈ range (m + 2),
            (if j = r + 1 then (1 / 4 : ℝ) else 0) * Real.cos (2 * (j : ℝ) * θ)) +
          (∑ j ∈ range (m + 2),
            (if j = Int.natAbs ((r : ℤ) - 1) then (1 / 4 : ℝ) else 0) *
              Real.cos (2 * (j : ℝ) * θ))) := by
      sum_ring
    rw [hinner, hsite r (by omega), hsite (r + 1) (by omega),
      hsite (Int.natAbs ((r : ℤ) - 1)) (by omega)]

private theorem sum_midpoint_even_poly_mul_vp {n : ℕ} {q : ℝ[X]}
    (heven : q.comp (-X) = q) (hdeg : q.natDegree ≤ n) (hL : 2 * (n / 2 + 1) ≤ L) :
    (1 / (2 * (L : ℝ))) * ∑ j ∈ range (2 * L),
        q.eval (Real.cos (midAngle L j)) * vpKernel (n / 2 + 1) (midAngle L j) = q.eval 0 := by
  set M := n / 2 + 1
  have hM : 1 ≤ M := by omega
  have hsum_two : ∀ (N : ℕ) (f : ℕ → ℝ),
      ∑ j ∈ range (2 * N), f j = ∑ k ∈ range N, (f (2 * k) + f (2 * k + 1)) := fun N f => by
    induction N with
    | zero => simp
    | succ s ih =>
      have hidx : 2 * (s + 1) = 2 * s + 1 + 1 := by omega
      rw [hidx, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      ring
  -- Keep only the even-degree monomials of `q`.
  have hq_even_sum : ∀ x : ℝ, q.eval x = ∑ k ∈ range M, q.coeff (2 * k) * x ^ (2 * k) := fun x => by
    have hlt : q.natDegree < 2 * M := by omega
    rw [Polynomial.eval_eq_sum_range' hlt, hsum_two]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hodd : q.coeff (2 * k + 1) = 0 := by
      have h1 := congrArg (fun r => r.coeff (2 * k + 1)) heven
      rw [coeff_comp_neg_X, Odd.neg_one_pow ⟨k, rfl⟩] at h1
      linarith
    rw [hodd, zero_mul, add_zero]
  -- Check exact quadrature reproduction on each basis monomial `(cos θ) ^ (2 * k)`.
  have hbasis : ∀ k < M,
      (1 / (2 * (L : ℝ))) * ∑ j ∈ range (2 * L),
          Real.cos (midAngle L j) ^ (2 * k) * vpKernel M (midAngle L j) =
        (0 : ℝ) ^ (2 * k) := fun k hk => by
    obtain ⟨c, hc⟩ := even_pow_cos_expansion k
    have harg : ∀ r : ℕ, 2 * (r : ℝ) * (Real.pi / 2) = (r : ℝ) * Real.pi := fun r => by ring
    have h0 : (0 : ℝ) ^ (2 * k) = ∑ r ∈ range (k + 1), c r * (-1 : ℝ) ^ r := by
      simpa only [Real.cos_pi_div_two, harg, Real.cos_nat_mul_pi] using hc (Real.pi / 2)
    rw [h0]
    simp_rw [hc]
    have hswap : (1 / (2 * (L : ℝ))) * ∑ j ∈ range (2 * L),
          (∑ r ∈ range (k + 1), c r * Real.cos (2 * (r : ℝ) * midAngle L j)) *
            vpKernel M (midAngle L j) =
        ∑ r ∈ range (k + 1), c r * ((1 / (2 * (L : ℝ))) * ∑ j ∈ range (2 * L),
          Real.cos (2 * (r : ℝ) * midAngle L j) * vpKernel M (midAngle L j)) := by
      sum_ring
    rw [hswap]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrM : r < M := by
      have := mem_range.mp hr
      omega
    rw [sum_midpoint_cos_mul_vp hM hrM hL]
  rw [hq_even_sum 0]
  simp_rw [hq_even_sum]
  have hswap : (1 / (2 * (L : ℝ))) * ∑ j ∈ range (2 * L),
        (∑ k ∈ range M, q.coeff (2 * k) * Real.cos (midAngle L j) ^ (2 * k)) *
          vpKernel M (midAngle L j) =
      ∑ k ∈ range M, q.coeff (2 * k) * ((1 / (2 * (L : ℝ))) * ∑ j ∈ range (2 * L),
        Real.cos (midAngle L j) ^ (2 * k) * vpKernel M (midAngle L j)) := by
    sum_ring
  rw [hswap]
  exact Finset.sum_congr rfl fun k hk => by rw [hbasis k (mem_range.mp hk)]

private theorem sum_midpoint_abs_cos_symm {m : ℕ} (hL : 1 ≤ L) :
    ∑ j ∈ range (2 * L), |Real.cos (midAngle L j)| * Real.cos (2 * (m : ℝ) * midAngle L j) =
      2 * ∑ j ∈ range L, Real.cos (midAngle L j) * Real.cos (2 * (m : ℝ) * midAngle L j) := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hcos_pos : ∀ j ∈ range L, |Real.cos (midAngle L j)| = Real.cos (midAngle L j) :=
    fun j hj => by
      refine abs_of_pos (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
      · have hpos : 0 < midAngle L j := by
          dsimp only [midAngle]
          positivity
        linarith [Real.pi_pos]
      · dsimp only [midAngle]
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        cast_nlinarith [Real.pi_pos, mem_range.mp hj]
  rw [two_mul, Finset.sum_range_add]
  have hright : ∑ j ∈ range L, |Real.cos (midAngle L (L + j))| *
        Real.cos (2 * (m : ℝ) * midAngle L (L + j)) =
      ∑ j ∈ range L, |Real.cos (midAngle L j)| * Real.cos (2 * (m : ℝ) * midAngle L j) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjL : j < L := mem_range.mp hj
    have hreflect : midAngle L (L + (L - 1 - j)) = Real.pi - midAngle L j := by
      dsimp only [midAngle]
      have : L + (L - 1 - j) = 2 * L - 1 - j := by omega
      rw [this, Nat.cast_sub (by omega : j ≤ 2 * L - 1), Nat.cast_sub (by omega : 1 ≤ 2 * L)]
      push_cast
      field_simp [hL_pos.ne']
      ring
    have h2m : 2 * (m : ℝ) * Real.pi = ((2 * m : ℕ) : ℝ) * Real.pi := by
      push_cast
      ring
    rw [hreflect, Real.cos_pi_sub, abs_neg, mul_sub, Real.cos_sub, h2m,
      Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, zero_mul, add_zero, pow_mul, neg_one_sq,
      one_pow, one_mul]
  rw [hright, ← two_mul, Finset.sum_congr rfl fun j hj => by rw [hcos_pos j hj]]

private theorem sum_midpoint_odd_cos_eq {r : ℕ} (hrL : r < L) :
    ∑ j ∈ range L, Real.cos ((2 * (r : ℝ) + 1) * midAngle L j) =
      (-1 : ℝ) ^ r / (2 * Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (4 * (L : ℝ)))) := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have harg : (L : ℝ) * ((2 * (r : ℝ) + 1) * Real.pi / (2 * (L : ℝ))) =
      (r : ℝ) * Real.pi + Real.pi / 2 := by
    field_simp [hL_pos.ne']
  rw [sum_midpoint_cos_mul_eq (by omega) (by positivity) (by cast_linarith [hrL]), harg,
    Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]

private theorem sum_midpoint_abs_cos_mul_cos {m : ℕ} (hL : 1 ≤ L) (hmL : m < L) :
    (1 / (2 * (L : ℝ))) * ∑ j ∈ range (2 * L),
        |Real.cos (midAngle L j)| * Real.cos (2 * (m : ℝ) * midAngle L j) =
      (1 / (4 * (L : ℝ))) *
        ((-1 : ℝ) ^ m / Real.sin ((2 * (m : ℝ) + 1) * Real.pi / (4 * (L : ℝ))) +
          if m = 0 then 1 / Real.sin (Real.pi / (4 * (L : ℝ)))
          else (-1 : ℝ) ^ (m - 1) /
            Real.sin ((2 * ((m - 1 : ℕ) : ℝ) + 1) * Real.pi / (4 * (L : ℝ)))) := by
  rw [sum_midpoint_abs_cos_symm hL]
  cases m with
  | zero =>
    have h0 := sum_midpoint_odd_cos_eq (L := L) (r := 0) (by omega)
    simp only [Nat.cast_zero, mul_zero, zero_mul, Real.cos_zero, mul_one, pow_zero, zero_add,
      one_mul, ↓reduceIte] at h0 ⊢
    rw [h0]
    ring
  | succ s =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hprod : ∀ j ∈ range L,
        Real.cos (midAngle L j) * Real.cos (2 * ((s + 1 : ℕ) : ℝ) * midAngle L j) =
          (Real.cos ((2 * ((s + 1 : ℕ) : ℝ) + 1) * midAngle L j) +
            Real.cos ((2 * (s : ℝ) + 1) * midAngle L j)) / 2 := fun j _ => by
      have h2 := two_mul_cos_mul_cos (2 * ((s + 1 : ℕ) : ℝ) * midAngle L j) (midAngle L j)
      have hadd : 2 * ((s + 1 : ℕ) : ℝ) * midAngle L j + midAngle L j =
          (2 * ((s + 1 : ℕ) : ℝ) + 1) * midAngle L j := by ring
      have hsub : 2 * ((s + 1 : ℕ) : ℝ) * midAngle L j - midAngle L j =
          (2 * (s : ℝ) + 1) * midAngle L j := by
        push_cast
        ring
      rw [hadd, hsub] at h2
      linarith
    rw [Finset.sum_congr rfl hprod, ← Finset.sum_div, Finset.sum_add_distrib,
      sum_midpoint_odd_cos_eq hmL, sum_midpoint_odd_cos_eq (by omega)]
    ring

private theorem vp_midpoint_l1_le_three {M : ℕ} (hM : 1 ≤ M) (hL : 2 * M ≤ L) :
    (1 / (2 * (L : ℝ))) * ∑ j ∈ range (2 * L), |vpKernel M (midAngle L j)| ≤ 3 := by
  have hpt : ∀ j ∈ range (2 * L),
      |vpKernel M (midAngle L j)| ≤
        2 * (((2 * M : ℕ) : ℝ) * Polynomial.fejerKernel (2 * M) (2 * midAngle L j - Real.pi)) +
          (M : ℝ) * Polynomial.fejerKernel M (2 * midAngle L j - Real.pi) := fun j _ => by
    dsimp only [vpKernel]
    have h1 : 0 ≤ ((2 * M : ℕ) : ℝ) *
        Polynomial.fejerKernel (2 * M) (2 * midAngle L j - Real.pi) :=
      mul_nonneg (Nat.cast_nonneg _) (Polynomial.fejerKernel_nonneg (by omega) _)
    have h2 : 0 ≤ (M : ℝ) * Polynomial.fejerKernel M (2 * midAngle L j - Real.pi) :=
      mul_nonneg (Nat.cast_nonneg _) (Polynomial.fejerKernel_nonneg hM _)
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (by linarith), abs_of_nonneg h2])
  have hsum_le := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt)
    (by positivity : (0 : ℝ) ≤ 1 / (2 * (L : ℝ)))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, ← mul_assoc,
    mul_comm (1 / (2 * (L : ℝ))) 2, mul_assoc, sum_midpoint_fejer_eq (by omega) (by omega),
    sum_midpoint_fejer_eq hM (by omega)] at hsum_le
  linarith

end MidpointQuadrature

/-! ### 2. Quadrature limits and Bernstein–de la Vallée Poussin lower bound -/

section PolyLowerBoundMain

private theorem tendsto_odd_dirichlet (r : ℕ) :
    Filter.Tendsto
      (fun L : ℕ =>
        (1 / (4 * (L : ℝ))) *
          ((-1 : ℝ) ^ r / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (4 * (L : ℝ)))))
      Filter.atTop
      (nhds ((-1 : ℝ) ^ r / ((2 * (r : ℝ) + 1) * Real.pi))) := by
  set c := (2 * (r : ℝ) + 1) * Real.pi
  have hc_pos : 0 < c := mul_pos (by positivity) Real.pi_pos
  have hderiv : Filter.Tendsto (fun t : ℝ => Real.sin t / t) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    simpa [slope_def_field, Real.sin_zero, Real.cos_zero, div_eq_inv_mul] using
      (Real.hasDerivAt_sin 0).tendsto_slope_zero
  have ht : Filter.Tendsto (fun L : ℕ => c / (4 * (L : ℝ))) Filter.atTop (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_const_nhds.div_atTop
        (Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop))
      (Filter.eventually_ge_atTop 1 |>.mono fun L hL => by
        have : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
        exact Set.mem_compl_singleton_iff.mpr (by positivity))
  have hinv := ((hderiv.comp ht).inv₀ one_ne_zero).const_mul ((-1 : ℝ) ^ r / c)
  have hmul1 : (-1 : ℝ) ^ r / c * (1 : ℝ)⁻¹ = (-1 : ℝ) ^ r / c := by ring
  rw [hmul1] at hinv
  refine hinv.congr' (Filter.eventually_ge_atTop 1 |>.mono fun L hL => ?_)
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  dsimp only [Function.comp_apply]
  field_simp [hc_pos.ne', hL_pos.ne']

private theorem tendsto_midpoint_abs_cos_mul_cos (m : ℕ) :
    Filter.Tendsto
      (fun L : ℕ => (1 / (2 * (L : ℝ))) * ∑ j ∈ range (2 * L),
        |Real.cos (midAngle L j)| * Real.cos (2 * (m : ℝ) * midAngle L j))
      Filter.atTop
      (nhds (if m = 0 then 2 / Real.pi
        else (2 / Real.pi) * ((-1 : ℝ) ^ (m + 1) / (4 * (m : ℝ) ^ 2 - 1)))) := by
  cases m with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zero_mul, Real.cos_zero, mul_one, ↓reduceIte]
    have h0 := (tendsto_odd_dirichlet 0).add (tendsto_odd_dirichlet 0)
    have hlim0 : (-1 : ℝ) ^ 0 / ((2 * ((0 : ℕ) : ℝ) + 1) * Real.pi) +
        (-1 : ℝ) ^ 0 / ((2 * ((0 : ℕ) : ℝ) + 1) * Real.pi) = 2 / Real.pi := by
      simp only [pow_zero, Nat.cast_zero, mul_zero, zero_add, one_mul]
      ring
    rw [hlim0] at h0
    refine h0.congr' (Filter.eventually_ge_atTop 1 |>.mono fun L hL => ?_)
    have heq := sum_midpoint_abs_cos_mul_cos (L := L) (m := 0) hL (by omega)
    simp only [Nat.cast_zero, mul_zero, zero_mul, Real.cos_zero, mul_one, pow_zero, zero_add,
      one_mul, ↓reduceIte] at heq ⊢
    rw [heq]
    ring
  | succ s =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hsum := (tendsto_odd_dirichlet (s + 1)).add (tendsto_odd_dirichlet s)
    have hlim : (-1 : ℝ) ^ (s + 1) / ((2 * ((s + 1 : ℕ) : ℝ) + 1) * Real.pi) +
        (-1 : ℝ) ^ s / ((2 * (s : ℝ) + 1) * Real.pi) =
        (2 / Real.pi) * ((-1 : ℝ) ^ (s + 1 + 1) / (4 * ((s + 1 : ℕ) : ℝ) ^ 2 - 1)) := by
      have h1 : (2 * ((s : ℝ) + 1) + 1) ≠ 0 := by positivity
      have h2 : (2 * (s : ℝ) + 1) ≠ 0 := by positivity
      have hfac : 4 * ((s : ℝ) + 1) ^ 2 - 1 = (2 * ((s : ℝ) + 1) + 1) * (2 * (s : ℝ) + 1) := by
        ring
      rw [pow_succ (-1 : ℝ) (s + 1), pow_succ (-1 : ℝ) s]
      push_cast
      rw [hfac]
      field_simp [h1, h2, Real.pi_pos.ne']
      ring
    rw [hlim] at hsum
    refine hsum.congr' (Filter.eventually_ge_atTop (s + 2) |>.mono fun L hL => ?_)
    have heq := sum_midpoint_abs_cos_mul_cos (L := L) (m := s + 1) (by omega) (by omega)
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at heq
    dsimp only
    rw [heq]
    ring

private theorem tendsto_midpoint_abs_cos_mul_vp {M : ℕ} (hM : 1 ≤ M) :
    Filter.Tendsto
      (fun L : ℕ => (1 / (2 * (L : ℝ))) * ∑ j ∈ range (2 * L),
        |Real.cos (midAngle L j)| * vpKernel M (midAngle L j))
      Filter.atTop (nhds (vpLimVal M)) := by
  have h0 : Filter.Tendsto
      (fun L : ℕ => (1 / (2 * (L : ℝ))) * ∑ j ∈ range (2 * L), |Real.cos (midAngle L j)|)
      Filter.atTop (nhds (2 / Real.pi)) := by
    simpa using tendsto_midpoint_abs_cos_mul_cos 0
  -- Combine the cosine harmonic limits over each frequency band of `vpKernel`.
  have hsum_t : ∀ (s : Finset ℕ) (w : ℕ → ℝ), (∀ m ∈ s, m ≠ 0) →
      Filter.Tendsto
        (fun L : ℕ => ∑ m ∈ s, (w m * (-1 : ℝ) ^ m) *
          ((1 / (2 * (L : ℝ))) * ∑ j ∈ range (2 * L),
            |Real.cos (midAngle L j)| * Real.cos (2 * (m : ℝ) * midAngle L j)))
        Filter.atTop
        (nhds (-(2 / Real.pi) * ∑ m ∈ s, w m / (4 * (m : ℝ) ^ 2 - 1))) := fun s w hs => by
    have hfin := tendsto_finsetSum s fun m hm => by
      have htm := tendsto_midpoint_abs_cos_mul_cos m
      simp only [hs m hm, ↓reduceIte] at htm
      exact htm.const_mul (w m * (-1 : ℝ) ^ m)
    have hlim : ∑ m ∈ s, (w m * (-1 : ℝ) ^ m) *
          ((2 / Real.pi) * ((-1 : ℝ) ^ (m + 1) / (4 * (m : ℝ) ^ 2 - 1))) =
        -(2 / Real.pi) * ∑ m ∈ s, w m / (4 * (m : ℝ) ^ 2 - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hneg1 : (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m + 1) = -1 := by
        rw [pow_succ, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
      calc
        (w m * (-1 : ℝ) ^ m) * ((2 / Real.pi) * ((-1 : ℝ) ^ (m + 1) / (4 * (m : ℝ) ^ 2 - 1)))
            = (2 / Real.pi) * ((-1 : ℝ) ^ m * (-1 : ℝ) ^ (m + 1)) *
                (w m / (4 * (m : ℝ) ^ 2 - 1)) := by ring
        _ = -(2 / Real.pi) * (w m / (4 * (m : ℝ) ^ 2 - 1)) := by
            rw [hneg1]
            ring
    rwa [hlim] at hfin
  have h1 := hsum_t (Ico 1 M) (fun _ => 2) fun m hm => by
    have := (mem_Ico.mp hm).1
    omega
  have h2 := hsum_t (Ico M (2 * M)) (fun m => 2 * (2 - (m : ℝ) / (M : ℝ))) fun m hm => by
    have := (mem_Ico.mp hm).1
    omega
  have hcomb := (h0.add h1).add h2
  have hlim_eq : 2 / Real.pi + -(2 / Real.pi) * (∑ m ∈ Ico 1 M, 2 / (4 * (m : ℝ) ^ 2 - 1)) +
      -(2 / Real.pi) *
        (∑ m ∈ Ico M (2 * M), 2 * (2 - (m : ℝ) / (M : ℝ)) / (4 * (m : ℝ) ^ 2 - 1)) =
      vpLimVal M := by
    dsimp only [vpLimVal]
    ring
  rw [hlim_eq] at hcomb
  exact hcomb.congr' (Filter.eventually_ge_atTop 1 |>.mono fun L _ => by
    sum_ring [mul_vpKernel_expand hM])

private theorem sum_two_div_four_sq_sub_one {K : ℕ} (hK : 1 ≤ K) :
    ∑ m ∈ Ico 1 K, (2 : ℝ) / (4 * (m : ℝ) ^ 2 - 1) = 1 - 1 / (2 * (K : ℝ) - 1) := by
  induction K, hK using Nat.le_induction with
  | base =>
    simp
    norm_num
  | succ r hr ih =>
    rw [Finset.sum_Ico_succ_top hr, ih]
    have h1 : 2 * (r : ℝ) - 1 ≠ 0 := (show (0 : ℝ) < 2 * (r : ℝ) - 1 by cast_linarith [hr]).ne'
    have h2 : 2 * (r : ℝ) + 1 ≠ 0 := (show (0 : ℝ) < 2 * (r : ℝ) + 1 by cast_linarith [hr]).ne'
    have hfac : 4 * (r : ℝ) ^ 2 - 1 = (2 * (r : ℝ) - 1) * (2 * (r : ℝ) + 1) := by ring
    have hsucc : 2 * ((r : ℝ) + 1) - 1 = 2 * (r : ℝ) + 1 := by ring
    push_cast
    rw [hfac, hsucc]
    field_simp [h1, h2]
    ring

private theorem vp_limVal_ge_four_eps (n : ℕ) :
    4 * (1 / (2 * Real.pi * (2 * (n : ℝ) + 3))) ≤ vpLimVal (n / 2 + 1) := by
  set M := n / 2 + 1
  have hM : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have h2M := sum_two_div_four_sq_sub_one (K := 2 * M) (by omega)
  rw [← Finset.Ico_union_Ico_eq_Ico hM (by omega : M ≤ 2 * M),
    Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 1 M (2 * M))] at h2M
  have hdom : ∑ m ∈ Ico M (2 * M), 2 * (2 - (m : ℝ) / (M : ℝ)) / (4 * (m : ℝ) ^ 2 - 1) ≤
      ∑ m ∈ Ico M (2 * M), 2 / (4 * (m : ℝ) ^ 2 - 1) :=
    Finset.sum_le_sum fun m hm => by
      have hmM := (mem_Ico.mp hm).1
      have hden : 0 < 4 * (m : ℝ) ^ 2 - 1 := by cast_nlinarith [show 1 ≤ m by omega]
      have : 1 ≤ (m : ℝ) / (M : ℝ) := (one_le_div hM_pos).mpr (by exact_mod_cast hmM)
      exact div_le_div_of_nonneg_right (by linarith) hden.le
  have h4M_le : 2 * ((2 * M : ℕ) : ℝ) - 1 ≤ 2 * (n : ℝ) + 3 := by
    have hnat : 4 * M ≤ 2 * n + 4 := by
      dsimp only [M]
      omega
    cast_linarith [hnat]
  have hfrac : 1 / (2 * (n : ℝ) + 3) ≤ 1 / (2 * ((2 * M : ℕ) : ℝ) - 1) :=
    one_div_le_one_div_of_le (by cast_linarith [hM]) h4M_le
  have hlhs : 4 * (1 / (2 * Real.pi * (2 * (n : ℝ) + 3))) =
      (2 / Real.pi) * (1 / (2 * (n : ℝ) + 3)) := by
    have hden : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
    field_simp [Real.pi_pos.ne', hden]
    ring
  rw [hlhs, vpLimVal]
  exact mul_le_mul_of_nonneg_left (hfrac.trans (by linarith)) (by positivity)

/-- Bernstein–de la Vallée Poussin polynomial approximation lower bound `1 / (2π(2n + 3))` on `|x|`.
-/
theorem inv_linear_le_sup_abs_sub_poly (n : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ n) :
    ∃ x ∈ Set.Icc (-1 : ℝ) 1,
      1 / (2 * Real.pi * (2 * (n : ℝ) + 3)) ≤ |(|x|) - p.eval x| := by
  by_contra hall
  push Not at hall
  set ε := 1 / (2 * Real.pi * (2 * (n : ℝ) + 3))
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    positivity
  -- Symmetrize `p` to an even polynomial `q` preserving degree and error bound `ε`.
  let q : ℝ[X] := C (1 / 2 : ℝ) * (p + p.comp (-X))
  have hq_even : q.comp (-X) = q := by
    have hnegX : ((-X : ℝ[X]).comp (-X)) = X := by simp
    dsimp only [q]
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.add_comp, Polynomial.comp_assoc,
      hnegX, Polynomial.comp_X, add_comm]
  have hq_deg : q.natDegree ≤ n := by nat_degree
  have hq_err : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(|x|) - q.eval x| < ε := fun x hx => by
    have h1 := hall x hx
    have h2 := hall (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    rw [abs_neg] at h2
    have hsplit : |x| - q.eval x = ((|x| - p.eval x) + (|x| - p.eval (-x))) / 2 := by
      simp only [q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, eval_comp_neg_X]
      ring
    rw [hsplit, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_add_le (|x| - p.eval x) (|x| - p.eval (-x))]
  have hq0_lt : |q.eval 0| < ε := by simpa using hq_err 0 ⟨by norm_num, by norm_num⟩
  -- Pair `|cos θ| - q(cos θ)` against `vpKernel M` on the midpoint grid and pass to `L → ∞`.
  set M := n / 2 + 1
  have hM : 1 ≤ M := by omega
  have hA_ub : ∀ L : ℕ, 2 * M ≤ L →
      (1 / (2 * (L : ℝ))) * ∑ j ∈ range (2 * L),
        |Real.cos (midAngle L j)| * vpKernel M (midAngle L j) ≤ 3 * ε + |q.eval 0| := fun L hL => by
    have hdiff : (1 / (2 * (L : ℝ))) * ∑ j ∈ range (2 * L),
          |Real.cos (midAngle L j)| * vpKernel M (midAngle L j) - q.eval 0 =
        (1 / (2 * (L : ℝ))) * ∑ j ∈ range (2 * L),
          (|Real.cos (midAngle L j)| - q.eval (Real.cos (midAngle L j))) *
            vpKernel M (midAngle L j) := by
      rw [← sum_midpoint_even_poly_mul_vp hq_even hq_deg hL]
      sum_ring
    have h1 : |∑ j ∈ range (2 * L),
          (|Real.cos (midAngle L j)| - q.eval (Real.cos (midAngle L j))) *
            vpKernel M (midAngle L j)| ≤
        ε * ∑ j ∈ range (2 * L), |vpKernel M (midAngle L j)| := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right
        (hq_err _ ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩).le (abs_nonneg _)
    have hdiff_le : |(1 / (2 * (L : ℝ))) * ∑ j ∈ range (2 * L),
          |Real.cos (midAngle L j)| * vpKernel M (midAngle L j) - q.eval 0| ≤ 3 * ε := by
      have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
      rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * (L : ℝ)))]
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / (2 * (L : ℝ)))
      have hvp := vp_midpoint_l1_le_three hM hL
      nlinarith
    linarith [(abs_le.mp hdiff_le).2, le_abs_self (q.eval 0)]
  have hlim_le := le_of_tendsto (tendsto_midpoint_abs_cos_mul_vp hM)
    (Filter.eventually_atTop.mpr ⟨2 * M, hA_ub⟩)
  linarith [vp_limVal_ge_four_eps n]

end PolyLowerBoundMain

end Cslib.Analysis.Newman
