/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.BorderConstantDepthLowerBound
public import CslibFrontier.Computability.Circuit.Arithmetic.Word
public import CslibFrontier.Computability.Circuit.Arithmetic.SetMultilinearize
public import Mathlib.Data.Nat.Fib.Basic
import CslibFrontier.Computability.Circuit.Arithmetic.BorderDeterminantal
import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.Projection
import CslibFrontier.Computability.Circuit.Arithmetic.RelativeRankUpper
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# All-field Fibonacci multi-scale word border constant-depth lower bounds

This module proves all-field unrestricted-pole border and exact constant-depth arithmetic circuit
lower bounds with Fibonacci exponents over arbitrary fields `K` (of characteristic `0` or any
prime `p > 0`, including `𝔽₂`). Replacing the single-scale irrationality-`2` word `sqrtTwoWord`
with the computable multi-scale continued-fraction convergent word `fibStepWord t m k d` upgrades
the characteristic-free relative-rank pipeline of [LimayeSrinivasanTavenas2021] and [Forbes2024]
from base `2` / `4` to base `φ ≈ 1.618` / `φ² ≈ 2.618`, while weakening the width requirement from
`k ≥ 10 * d` to sublinear `k ≥ fibQ t m ≤ d ^ ((F_{m+1}-1)/(F_{m+2}-1))`:

* **Semantically set-multilinear border formulas (`Δ ≥ 2`):** exponent
  `1 / (Nat.fib (Δ + 2) - 1)`
  (`SPFormula.IsSemSetMultilinear.two_rpow_fib_le_nodeCount_of_approximates_imm`).
* **Unrestricted-pole nonhomogeneous border formulas and multigraph circuits (`Δ ≥ 1`):**
  exponent `1 / (Nat.fib (2 * Δ + 2) - 1)` (`SPFormula.two_rpow_fib_le_of_approximates_imm`,
  `SPCircuit.two_rpow_fib_le_of_approximates_imm`,
  `SPCircuit.two_rpow_fib_le_of_approximates_imm_wireCount`), together with exact non-border
  versions and quantitative `IMM_{w,w}`, `detFamily K`, and `permFamily K` corollaries using
  the tight `smCost d = 2 ^ O(d log d)` bound to obtain an explicit `log (log w)` denominator
  and exponent `1 / (Nat.fib (2 * Δ + 2) - 2)`.

## Honest comparison with existing repository modules and literature

* **Improvement boundary vs. `BorderConstantDepthLowerBound.lean`:** Compared with the sharp
  `√d / 24` bounds already proved in `BorderConstantDepthLowerBound.lean` at low depth, the
  exponent improvement here begins **strictly at `Δ ≥ 3` for set-multilinear formulas** (`1/4,
  1/7, 1/12` vs. `1/7, 1/15, 1/31`; at `Δ = 2`, `BorderConstantDepthLowerBound` already gives
  the sharper `√d / 24`) and **strictly at `Δ ≥ 2` for unrestricted-pole nonhomogeneous border
  circuits** (`1/7, 1/20, 1/54` vs. `1/15, 1/63, 1/255`, and `1/6, 1/19, 1/53` in the
  quantitative `IMM_{w,w}` / `det` / `perm` corollaries; at `Δ = 1`, `BorderConstantDepthLowerBound`
  already gives the sharper `√d / 24`).
* **Method:** This module works directly on top of `BorderConstantDepthLowerBound`, `Word`,
  `RelativeRankUpper`, and `SetMultilinearize` with a 2-letter `greedyWord` + `relRank` proof
  giving unrestricted-pole border nonhomogeneous Fibonacci bounds for `Δ ≥ 2`.
* **Open factor-of-2 depth gap:** Set-multilinearization via `SPFormula.smPart` doubles
  product-depth (`Δ ↦ 2 * Δ`), giving `F_{2Δ+2}` rather than `F_{Δ+2}` for unrestricted
  nonhomogeneous border circuits; closing `F_{2Δ+2}` vs. `F_{Δ+2}` remains open.

## Main definitions

* `Cslib.Circuits.Arithmetic.fibPQ`: computable convergent pair `(p_s, q_s)` for the multi-scale
  continued fraction with partial quotients `b_1 = t` and `b_s = t * q_{s - 1}`.
* `Cslib.Circuits.Arithmetic.fibP`, `Cslib.Circuits.Arithmetic.fibQ`: numerator and denominator
  projections of `fibPQ`.
* `Cslib.Circuits.Arithmetic.fibStepWord`: computable `k`-unbiased Fibonacci multi-scale word over
  `{r * p_m, -(r * q_m)}` with `r = k / fibQ t m`.

## Main results

* `Cslib.Circuits.Arithmetic.fibQ_le_two_mul_pow`,
  `Cslib.Circuits.Arithmetic.mul_fibQ_le_four_mul_abs_sub`: denominator growth bound and universal
  multi-scale convergent imbalance.
* `Cslib.Circuits.Arithmetic.SPFormula.IsSemSetMultilinear`
  (`two_rpow_fib_le_nodeCount_of_approximates_imm`,
  `two_rpow_fib_le_nodeCount_of_approximates_imm_ceil`):
  all-field unrestricted-pole border set-multilinear lower bounds (`Δ ≥ 2`).
* `Cslib.Circuits.Arithmetic.SPCircuit.two_rpow_fib_le_of_approximates_imm_wireCount`,
  `Cslib.Circuits.Arithmetic.SPCircuit.two_rpow_fib_le_of_approximates_imm_wireCount_ceil`,
  `Cslib.Circuits.Arithmetic.SPCircuit.rpow_fib_le_wireCount_of_approximates_imm_square`,
  `Cslib.Circuits.Arithmetic.SPCircuit.rpow_fib_le_wireCount_of_approximates_detFamily`,
  `Cslib.Circuits.Arithmetic.SPCircuit.rpow_fib_le_wireCount_of_approximates_permFamily`:
  all-field unrestricted-pole nonhomogeneous border circuit lower bounds (`Δ ≥ 1`) and quantitative
  `IMM_{w,w}`, `detFamily`, `permFamily` corollaries with `log (log w)` denominator.

## References

* [N. Limaye, S. Srinivasan, S. Tavenas, *Superpolynomial lower bounds against low-depth algebraic
  circuits*][LimayeSrinivasanTavenas2021], ECCC TR21-081 rev. 1
* [M. A. Forbes, *Low-depth algebraic circuit lower bounds over any field*][Forbes2024], Cor. 27
-/

public section

namespace Cslib.Circuits.Arithmetic

universe u

open MvPolynomial
open scoped LaurentSeries

/-! ### Part 1: Fibonacci multi-scale continued-fraction convergents and word -/

section FibWord

/-- Computable convergent pair `(p_s, q_s)` for the multi-scale continued fraction with partial
quotients `b_1 = t` (`(p_2, q_2) = (t, t + 1)`) and `b_s = t * q_{s - 1}` for `s ≥ 2`. -/
@[expose] def fibPQ (t : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | 1 => (1, 1)
  | 2 => (t, t + 1)
  | s + 3 =>
    let prev2 := fibPQ t (s + 1)
    let prev1 := fibPQ t (s + 2)
    let b := t * prev2.2
    (b * prev1.1 + prev2.1, b * prev1.2 + prev2.2)

/-- Numerator `p_s` of `fibPQ t s`. -/
@[expose] def fibP (t s : ℕ) : ℕ := (fibPQ t s).1

/-- Denominator `q_s` of `fibPQ t s` (`fibQ t s ≤ (2 * t) ^ (Nat.fib (s + 1) - 1)` for all
`t, s ≥ 1`). -/
@[expose] def fibQ (t s : ℕ) : ℕ := (fibPQ t s).2

/-- Computable `k`-unbiased Fibonacci multi-scale word over `{r * p_m, -(r * q_m)}` with
`r = k / fibQ t m`. -/
@[expose] def fibStepWord (t m k d : ℕ) : Fin d → ℤ :=
  let r := k / fibQ t m
  greedyWord ((r * fibP t m : ℕ) : ℤ) ((r * fibQ t m : ℕ) : ℤ) d

private theorem fibP_succ_succ_succ (t s : ℕ) :
    fibP t (s + 3) = t * fibQ t (s + 1) * fibP t (s + 2) + fibP t (s + 1) := rfl

private theorem fibQ_succ_succ_succ (t s : ℕ) :
    fibQ t (s + 3) = t * fibQ t (s + 1) * fibQ t (s + 2) + fibQ t (s + 1) := rfl

/-- Every convergent denominator `fibQ t s` is strictly positive. -/
theorem fibQ_pos (t s : ℕ) : 0 < fibQ t s := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    match s with
    | 0 => exact Nat.one_pos
    | 1 => exact Nat.one_pos
    | 2 => exact Nat.succ_pos t
    | k + 3 =>
      rw [fibQ_succ_succ_succ]
      exact Nat.add_pos_right _ (ih (k + 1) (by omega))

/-- Every convergent satisfies `fibP t s ≤ fibQ t s`. -/
theorem fibP_le_fibQ (t s : ℕ) : fibP t s ≤ fibQ t s := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    match s with
    | 0 => exact Nat.zero_le 1
    | 1 => exact le_rfl
    | 2 => exact Nat.le_succ t
    | k + 3 =>
      rw [fibP_succ_succ_succ, fibQ_succ_succ_succ]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih (k + 2) (by omega))) (ih (k + 1) (by omega))

/-- For `1 ≤ t` and `1 ≤ s`, `fibQ t s ≤ 2 * fibP t s`. -/
theorem fibQ_le_two_mul_fibP {t s : ℕ} (ht : 1 ≤ t) (hs : 1 ≤ s) :
    fibQ t s ≤ 2 * fibP t s := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    match s with
    | 0 => omega
    | 1 => simp only [fibQ, fibP, fibPQ]; omega
    | 2 => simp only [fibQ, fibP, fibPQ]; omega
    | k + 3 =>
      rw [fibP_succ_succ_succ, fibQ_succ_succ_succ]
      have h1 := ih (k + 1) (by omega) (by omega)
      have h2 := ih (k + 2) (by omega) (by omega)
      have hmul : t * fibQ t (k + 1) * fibQ t (k + 2) ≤
          2 * (t * fibQ t (k + 1) * fibP t (k + 2)) := by
        calc t * fibQ t (k + 1) * fibQ t (k + 2)
            ≤ t * fibQ t (k + 1) * (2 * fibP t (k + 2)) := Nat.mul_le_mul_left _ h2
          _ = 2 * (t * fibQ t (k + 1) * fibP t (k + 2)) := by ring
      omega

/-- For `1 ≤ t` and `1 ≤ s`, denominators grow strictly: `fibQ t s < fibQ t (s + 1)`. -/
theorem fibQ_lt_succ {t s : ℕ} (ht : 1 ≤ t) (hs : 1 ≤ s) :
    fibQ t s < fibQ t (s + 1) := by
  match s with
  | 0 => omega
  | 1 => simp only [fibQ, fibPQ]; omega
  | k + 2 =>
    rw [fibQ_succ_succ_succ]
    have hq1 : 1 ≤ fibQ t (k + 1) := fibQ_pos t (k + 1)
    have hq2 : 1 ≤ fibQ t (k + 2) := fibQ_pos t (k + 2)
    have hmul : fibQ t (k + 2) ≤ t * fibQ t (k + 1) * fibQ t (k + 2) :=
      Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) hq1)
    omega

/-- Standard determinant identity `p_{s + 1} * q_s - q_{s + 1} * p_s = (-1) ^ s`. -/
theorem fibP_mul_fibQ_sub (t s : ℕ) :
    (fibP t (s + 1) : ℤ) * (fibQ t s : ℤ) - (fibQ t (s + 1) : ℤ) * (fibP t s : ℤ) =
      (-1 : ℤ) ^ s := by
  induction s with
  | zero => simp only [fibP, fibQ, fibPQ]; norm_num
  | succ s ih =>
    match s with
    | 0 => simp only [fibP, fibQ, fibPQ]; push_cast; ring
    | k + 1 =>
      have hp : (fibP t (k + 3) : ℤ) =
          (t : ℤ) * (fibQ t (k + 1) : ℤ) * (fibP t (k + 2) : ℤ) + (fibP t (k + 1) : ℤ) := by
        exact_mod_cast fibP_succ_succ_succ t k
      have hq : (fibQ t (k + 3) : ℤ) =
          (t : ℤ) * (fibQ t (k + 1) : ℤ) * (fibQ t (k + 2) : ℤ) + (fibQ t (k + 1) : ℤ) := by
        exact_mod_cast fibQ_succ_succ_succ t k
      have hstep : (fibP t (k + 3) : ℤ) * (fibQ t (k + 2) : ℤ) -
          (fibQ t (k + 3) : ℤ) * (fibP t (k + 2) : ℤ) =
          -((fibP t (k + 2) : ℤ) * (fibQ t (k + 1) : ℤ) -
            (fibQ t (k + 2) : ℤ) * (fibP t (k + 1) : ℤ)) := by
        rw [hp, hq]; ring
      rw [hstep, ih, pow_succ]
      ring

/-- Consecutive numerator and denominator `fibP t s` and `fibQ t s` are coprime. -/
theorem coprime_fibP_fibQ (t s : ℕ) : Nat.Coprime (fibP t s) (fibQ t s) := by
  refine Nat.coprime_of_dvd fun p hp hp1 hp2 => ?_
  have hdvd : (p : ℤ) ∣ (-1 : ℤ) ^ s := by
    rw [← fibP_mul_fibQ_sub t s]
    exact dvd_sub (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hp2) _)
      (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hp1) _)
  have h1 : (p : ℤ) ∣ 1 := by
    have hmul : (p : ℤ) ∣ (-1 : ℤ) ^ s * (-1 : ℤ) ^ s := dvd_mul_of_dvd_left hdvd _
    rwa [← mul_pow, show (-1 : ℤ) * (-1) = 1 by norm_num, one_pow] at hmul
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp h1)

/-- **Fibonacci denominator cap**: for all `1 ≤ t` and `1 ≤ s`,
`fibQ t s ≤ (2 * t) ^ (Nat.fib (s + 1) - 1)`. -/
theorem fibQ_le_two_mul_pow {t s : ℕ} (ht : 1 ≤ t) (hs : 1 ≤ s) :
    fibQ t s ≤ (2 * t) ^ (Nat.fib (s + 1) - 1) := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    match s with
    | 0 => omega
    | 1 => simp only [fibQ, fibPQ]; norm_num
    | 2 =>
      have hf : Nat.fib 3 - 1 = 1 := rfl
      rw [hf, pow_one]
      simp only [fibQ, fibPQ]
      omega
    | k + 3 =>
      rw [fibQ_succ_succ_succ]
      have h1 := ih (k + 1) (by omega) (by omega)
      have h2 := ih (k + 2) (by omega) (by omega)
      have hq2 : 1 ≤ fibQ t (k + 2) := fibQ_pos t (k + 2)
      have hfactor : t * fibQ t (k + 1) * fibQ t (k + 2) + fibQ t (k + 1) ≤
          2 * t * (fibQ t (k + 1) * fibQ t (k + 2)) := by
        have hstep : 1 ≤ t * fibQ t (k + 2) := Nat.mul_pos (by omega) hq2
        calc t * fibQ t (k + 1) * fibQ t (k + 2) + fibQ t (k + 1)
            = fibQ t (k + 1) * (t * fibQ t (k + 2) + 1) := by ring
          _ ≤ fibQ t (k + 1) * (2 * (t * fibQ t (k + 2))) := Nat.mul_le_mul_left _ (by omega)
          _ = 2 * t * (fibQ t (k + 1) * fibQ t (k + 2)) := by ring
      have hf1 : 1 ≤ Nat.fib (k + 2) := Nat.fib_pos.mpr (by omega)
      have hf2 : 1 ≤ Nat.fib (k + 3) := Nat.fib_pos.mpr (by omega)
      have hexp : 1 + ((Nat.fib (k + 2) - 1) + (Nat.fib (k + 3) - 1)) =
          Nat.fib (k + 4) - 1 := by
        have hrec : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
        omega
      calc t * fibQ t (k + 1) * fibQ t (k + 2) + fibQ t (k + 1)
          ≤ 2 * t * (fibQ t (k + 1) * fibQ t (k + 2)) := hfactor
        _ ≤ 2 * t * ((2 * t) ^ (Nat.fib (k + 2) - 1) * (2 * t) ^ (Nat.fib (k + 3) - 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
        _ = (2 * t) ^ (1 + ((Nat.fib (k + 2) - 1) + (Nat.fib (k + 3) - 1))) := by
            rw [pow_add, pow_add, pow_one]
        _ = (2 * t) ^ (Nat.fib (k + 4) - 1) := by rw [hexp]

/-- Convergent rational value `p_s / q_s` in `ℝ`. -/
private noncomputable def fibFrac (t s : ℕ) : ℝ :=
  (fibP t s : ℝ) / (fibQ t s : ℝ)

private theorem fibFrac_succ_sub (t s : ℕ) :
    fibFrac t (s + 1) - fibFrac t s =
      (-1 : ℝ) ^ s / ((fibQ t s : ℝ) * (fibQ t (s + 1) : ℝ)) := by
  have hqs : (fibQ t s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (fibQ_pos t s).ne'
  have hqs1 : (fibQ t (s + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (fibQ_pos t (s + 1)).ne'
  have hdet : (fibP t (s + 1) : ℝ) * (fibQ t s : ℝ) - (fibQ t (s + 1) : ℝ) * (fibP t s : ℝ) =
      (-1 : ℝ) ^ s := by
    exact_mod_cast fibP_mul_fibQ_sub t s
  simp only [fibFrac]
  field_simp [hqs, hqs1]
  linarith

/-- Alternating convergent bracket: for `1 ≤ s < m`, `fibFrac t m` lies between `fibFrac t (s + 1)`
and `fibFrac t (s + 2)` (or equals `fibFrac t (s + 1)` when `m = s + 1`), yielding
`1 / (2 * q_{s+1}) < (-1)^s * (q_s * (p_m / q_m) - p_s) ≤ 1 / q_{s+1}`. -/
private theorem fib_convergent_bracket {t m s : ℕ} (ht : 1 ≤ t) (hs1 : 1 ≤ s) (hsm : s < m) :
    let γ : ℝ := (-1 : ℝ) ^ s * ((fibQ t s : ℝ) * fibFrac t m - (fibP t s : ℝ))
    1 / (2 * (fibQ t (s + 1) : ℝ)) < γ ∧ γ ≤ 1 / (fibQ t (s + 1) : ℝ) := by
  -- Nested intervals `I j`: `fibFrac t (j + 2)` always lies between `fibFrac t j` and
  -- `fibFrac t (j + 1)` for `j ≥ 1`.
  have hbetween : ∀ j, 1 ≤ j →
      min (fibFrac t j) (fibFrac t (j + 1)) ≤ fibFrac t (j + 2) ∧
      fibFrac t (j + 2) ≤ max (fibFrac t j) (fibFrac t (j + 1)) := by
    intro j hj
    have h1 := fibFrac_succ_sub t j
    have h2 := fibFrac_succ_sub t (j + 1)
    have hqj : (0 : ℝ) < fibQ t j := by exact_mod_cast fibQ_pos t j
    have hqj1 : (0 : ℝ) < fibQ t (j + 1) := by exact_mod_cast fibQ_pos t (j + 1)
    have hqj2 : (0 : ℝ) < fibQ t (j + 2) := by exact_mod_cast fibQ_pos t (j + 2)
    have hqlt : (fibQ t j : ℝ) < fibQ t (j + 2) := by
      exact_mod_cast (fibQ_lt_succ ht hj).trans (fibQ_lt_succ ht (by omega))
    have hstep : 1 / ((fibQ t (j + 1) : ℝ) * (fibQ t (j + 2) : ℝ)) <
        1 / ((fibQ t j : ℝ) * (fibQ t (j + 1) : ℝ)) := by
      apply one_div_lt_one_div_of_lt (mul_pos hqj hqj1)
      rw [mul_comm (fibQ t j : ℝ)]
      exact mul_lt_mul_of_pos_left hqlt hqj1
    have hd0 : 0 < 1 / ((fibQ t j : ℝ) * (fibQ t (j + 1) : ℝ)) :=
      one_div_pos.mpr (mul_pos hqj hqj1)
    have hd1 : 0 < 1 / ((fibQ t (j + 1) : ℝ) * (fibQ t (j + 2) : ℝ)) :=
      one_div_pos.mpr (mul_pos hqj1 hqj2)
    rcases neg_one_pow_eq_or ℝ j with hpj | hpj
    · rw [hpj] at h1; rw [pow_succ, hpj, one_mul, neg_div] at h2
      have hle : fibFrac t j ≤ fibFrac t (j + 1) := by linarith only [h1, hd0]
      rw [min_eq_left hle, max_eq_right hle]
      exact ⟨by linarith only [h1, h2, hstep], by linarith only [h2, hd1]⟩
    · rw [hpj, neg_div] at h1; rw [pow_succ, hpj, neg_mul_neg, one_mul] at h2
      have hle : fibFrac t (j + 1) ≤ fibFrac t j := by linarith only [h1, hd0]
      rw [min_eq_right hle, max_eq_left hle]
      exact ⟨by linarith only [h2, hd1], by linarith only [h1, h2, hstep]⟩
  have hnested' : ∀ j d, 1 ≤ j →
      (min (fibFrac t j) (fibFrac t (j + 1)) ≤ fibFrac t (j + d) ∧
       fibFrac t (j + d) ≤ max (fibFrac t j) (fibFrac t (j + 1))) ∧
      (min (fibFrac t j) (fibFrac t (j + 1)) ≤ fibFrac t (j + d + 1) ∧
       fibFrac t (j + d + 1) ≤ max (fibFrac t j) (fibFrac t (j + 1))) := by
    intro j d hj
    induction d with
    | zero =>
      simp only [add_zero]
      exact ⟨⟨min_le_left _ _, le_max_left _ _⟩, ⟨min_le_right _ _, le_max_right _ _⟩⟩
    | succ d ih =>
      rcases ih with ⟨⟨h1lo, h1hi⟩, ⟨h2lo, h2hi⟩⟩
      refine ⟨⟨h2lo, h2hi⟩, ?_⟩
      have hb := hbetween (j + d) (by omega)
      have heq : j + (d + 1) + 1 = (j + d) + 2 := by omega
      rw [heq]
      exact ⟨le_trans (le_min h1lo h2lo) hb.1, le_trans hb.2 (max_le h1hi h2hi)⟩
  have hqs_pos : (0 : ℝ) < fibQ t s := by exact_mod_cast fibQ_pos t s
  have hqs1_pos : (0 : ℝ) < fibQ t (s + 1) := by exact_mod_cast fibQ_pos t (s + 1)
  have hqs2_pos : (0 : ℝ) < fibQ t (s + 2) := by exact_mod_cast fibQ_pos t (s + 2)
  have heval1 : (-1 : ℝ) ^ s * ((fibQ t s : ℝ) * fibFrac t (s + 1) - (fibP t s : ℝ)) =
      1 / (fibQ t (s + 1) : ℝ) := by
    have hdet : (fibP t (s + 1) : ℝ) * (fibQ t s : ℝ) - (fibQ t (s + 1) : ℝ) * (fibP t s : ℝ) =
        (-1 : ℝ) ^ s := by exact_mod_cast fibP_mul_fibQ_sub t s
    have hsq : (-1 : ℝ) ^ s * (-1 : ℝ) ^ s = 1 := by
      rw [← mul_pow, show (-1 : ℝ) * (-1) = 1 by norm_num, one_pow]
    simp only [fibFrac]
    field_simp [hqs1_pos.ne']
    have h1 : (fibQ t s : ℝ) * (fibP t (s + 1) : ℝ) - (fibQ t (s + 1) : ℝ) * (fibP t s : ℝ) =
        (-1 : ℝ) ^ s := by rw [mul_comm (fibQ t s : ℝ)]; exact hdet
    rw [h1, hsq]
  have heval2 :
      1 / (2 * (fibQ t (s + 1) : ℝ)) <
        (-1 : ℝ) ^ s * ((fibQ t s : ℝ) * fibFrac t (s + 2) - (fibP t s : ℝ)) ∧
      (-1 : ℝ) ^ s * ((fibQ t s : ℝ) * fibFrac t (s + 2) - (fibP t s : ℝ)) ≤
        1 / (fibQ t (s + 1) : ℝ) := by
    obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    have hp : (fibP t (k + 3) : ℝ) =
        (t : ℝ) * (fibQ t (k + 1) : ℝ) * (fibP t (k + 2) : ℝ) + (fibP t (k + 1) : ℝ) := by
      exact_mod_cast fibP_succ_succ_succ t k
    have hq : (fibQ t (k + 3) : ℝ) =
        (t : ℝ) * (fibQ t (k + 1) : ℝ) * (fibQ t (k + 2) : ℝ) + (fibQ t (k + 1) : ℝ) := by
      exact_mod_cast fibQ_succ_succ_succ t k
    have hdet : (fibP t (k + 2) : ℝ) * (fibQ t (k + 1) : ℝ) -
        (fibQ t (k + 2) : ℝ) * (fibP t (k + 1) : ℝ) = (-1 : ℝ) ^ (k + 1) := by
      exact_mod_cast fibP_mul_fibQ_sub t (k + 1)
    have hsq : (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ (k + 1) = 1 := by
      rw [← mul_pow, show (-1 : ℝ) * (-1) = 1 by norm_num, one_pow]
    have hval : (-1 : ℝ) ^ (k + 1) *
        ((fibQ t (k + 1) : ℝ) * fibFrac t (k + 3) - (fibP t (k + 1) : ℝ)) =
        ((t : ℝ) * (fibQ t (k + 1) : ℝ)) / (fibQ t (k + 3) : ℝ) := by
      simp only [fibFrac]
      field_simp [hqs2_pos.ne']
      have h1 : (fibQ t (k + 1) : ℝ) * (fibP t (k + 3) : ℝ) -
          (fibQ t (k + 3) : ℝ) * (fibP t (k + 1) : ℝ) =
          (t : ℝ) * (fibQ t (k + 1) : ℝ) * (-1 : ℝ) ^ (k + 1) := by
        rw [hp, hq]; linear_combination (t : ℝ) * (fibQ t (k + 1) : ℝ) * hdet
      rw [h1]
      linear_combination (t : ℝ) * (fibQ t (k + 1) : ℝ) * hsq
    rw [hval]
    have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have hq1_pos : (0 : ℝ) < fibQ t (k + 1) := by exact_mod_cast fibQ_pos t (k + 1)
    have hq2_pos : (0 : ℝ) < fibQ t (k + 2) := by exact_mod_cast fibQ_pos t (k + 2)
    have hq3_pos : (0 : ℝ) < fibQ t (k + 3) := by exact_mod_cast fibQ_pos t (k + 3)
    have hqlt : (fibQ t (k + 1) : ℝ) < fibQ t (k + 2) := by
      exact_mod_cast fibQ_lt_succ ht (by omega)
    have h12 : (fibQ t (k + 1 + 1) : ℝ) = (fibQ t (k + 2) : ℝ) := rfl
    have hq1_ge1 : (1 : ℝ) ≤ fibQ t (k + 1) := by exact_mod_cast fibQ_pos t (k + 1)
    have hq1_lt_prod : (fibQ t (k + 1) : ℝ) < (fibQ t (k + 1) : ℝ) * (fibQ t (k + 2) : ℝ) :=
      lt_mul_of_one_lt_right hq1_pos (by linarith only [hq1_ge1, hqlt])
    have htq_ge : (fibQ t (k + 1) : ℝ) * (fibQ t (k + 2) : ℝ) ≤
        (t : ℝ) * (fibQ t (k + 1) : ℝ) * (fibQ t (k + 2) : ℝ) :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hq1_pos.le htR) hq2_pos.le
    constructor
    · rw [h12, div_lt_div_iff₀ (mul_pos two_pos hq2_pos) hq3_pos, hq]
      linarith only [hq1_lt_prod, htq_ge]
    · rw [h12, div_le_div_iff₀ hq3_pos hq2_pos, hq]
      linarith only [hq1_pos]
  have hm_mem := (hnested' (s + 1) (m - (s + 1)) (by omega)).1
  rw [Nat.add_sub_cancel' (by omega : s + 1 ≤ m)] at hm_mem
  have haffine : ∀ a b x : ℝ, min a b ≤ x → x ≤ max a b →
      min ((-1 : ℝ) ^ s * ((fibQ t s : ℝ) * a - (fibP t s : ℝ)))
          ((-1 : ℝ) ^ s * ((fibQ t s : ℝ) * b - (fibP t s : ℝ))) ≤
        (-1 : ℝ) ^ s * ((fibQ t s : ℝ) * x - (fibP t s : ℝ)) ∧
      (-1 : ℝ) ^ s * ((fibQ t s : ℝ) * x - (fibP t s : ℝ)) ≤
        max ((-1 : ℝ) ^ s * ((fibQ t s : ℝ) * a - (fibP t s : ℝ)))
            ((-1 : ℝ) ^ s * ((fibQ t s : ℝ) * b - (fibP t s : ℝ))) := by
    intro a b x hlo hhi
    rcases Nat.even_or_odd s with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hp : (-1 : ℝ) ^ s = 1 := by rw [hr, ← two_mul, pow_mul]; norm_num
      simp only [hp, one_mul]
      have hmono : ∀ u v, u ≤ v →
          (fibQ t s : ℝ) * u - (fibP t s : ℝ) ≤ (fibQ t s : ℝ) * v - (fibP t s : ℝ) :=
        fun _ _ huv => sub_le_sub_right (mul_le_mul_of_nonneg_left huv hqs_pos.le) _
      rcases le_total a b with hab | hab
      · rw [min_eq_left hab] at hlo; rw [max_eq_right hab] at hhi
        exact ⟨le_trans (min_le_left _ _) (hmono _ _ hlo),
          le_trans (hmono _ _ hhi) (le_max_right _ _)⟩
      · rw [min_eq_right hab] at hlo; rw [max_eq_left hab] at hhi
        exact ⟨le_trans (min_le_right _ _) (hmono _ _ hlo),
          le_trans (hmono _ _ hhi) (le_max_left _ _)⟩
    · have hp : (-1 : ℝ) ^ s = -1 := by rw [hr, pow_succ, pow_mul]; norm_num
      simp only [hp, neg_one_mul]
      have hanti : ∀ u v, u ≤ v →
          -((fibQ t s : ℝ) * v - (fibP t s : ℝ)) ≤ -((fibQ t s : ℝ) * u - (fibP t s : ℝ)) :=
        fun _ _ huv => neg_le_neg (sub_le_sub_right (mul_le_mul_of_nonneg_left huv hqs_pos.le) _)
      rcases le_total a b with hab | hab
      · rw [min_eq_left hab] at hlo; rw [max_eq_right hab] at hhi
        exact ⟨le_trans (min_le_right _ _) (hanti _ _ hhi),
          le_trans (hanti _ _ hlo) (le_max_left _ _)⟩
      · rw [min_eq_right hab] at hlo; rw [max_eq_left hab] at hhi
        exact ⟨le_trans (min_le_left _ _) (hanti _ _ hhi),
          le_trans (hanti _ _ hlo) (le_max_right _ _)⟩
  have hres := haffine (fibFrac t (s + 1)) (fibFrac t (s + 2)) (fibFrac t m) hm_mem.1 hm_mem.2
  rw [heval1] at hres
  have h1 : 1 / (2 * (fibQ t (s + 1) : ℝ)) < 1 / (fibQ t (s + 1) : ℝ) :=
    one_div_lt_one_div_of_lt hqs1_pos (by linarith only [hqs1_pos])
  exact ⟨lt_of_lt_of_le (lt_min h1 heval2.1) hres.1, le_trans hres.2 (max_le le_rfl heval2.2)⟩

/-- **Universal multi-scale convergent imbalance**: for all `1 ≤ t`, `1 ≤ s < m`, and `a, b : ℕ`
with `2 * (a + b) ≤ fibQ t (s + 1)`,
`((a + b) * fibQ t m : ℝ) ≤ 4 * fibQ t s * fibQ t (s + 1) * |a * fibP t m - b * fibQ t m|`. -/
theorem mul_fibQ_le_four_mul_abs_sub {t m s a b : ℕ} (ht : 1 ≤ t) (hs1 : 1 ≤ s) (hsm : s < m)
    (hab2 : 2 * (a + b) ≤ fibQ t (s + 1)) :
    (((a + b) * fibQ t m : ℕ) : ℝ) ≤
      4 * (fibQ t s : ℝ) * (fibQ t (s + 1) : ℝ) *
        |(a : ℝ) * (fibP t m : ℝ) - (b : ℝ) * (fibQ t m : ℝ)| := by
  have hqs_pos : (0 : ℝ) < fibQ t s := by exact_mod_cast fibQ_pos t s
  have hqs1_pos : (0 : ℝ) < fibQ t (s + 1) := by exact_mod_cast fibQ_pos t (s + 1)
  have hqm_pos : (0 : ℝ) < fibQ t m := by exact_mod_cast fibQ_pos t m
  set β : ℝ := fibFrac t m
  set γ : ℝ := (-1 : ℝ) ^ s * ((fibQ t s : ℝ) * β - (fibP t s : ℝ))
  obtain ⟨hγ_lo, hγ_hi⟩ := fib_convergent_bracket ht hs1 hsm
  have hγ_pos : 0 < γ := lt_trans (one_div_pos.mpr (mul_pos two_pos hqs1_pos)) hγ_lo
  set N : ℤ := (a : ℤ) * (fibP t s : ℤ) - (b : ℤ) * (fibQ t s : ℤ)
  have hsplit : (fibQ t s : ℝ) * ((a : ℝ) * β - (b : ℝ)) =
      (N : ℝ) + (-1 : ℝ) ^ s * (a : ℝ) * γ := by
    have hsq : (-1 : ℝ) ^ s * (-1 : ℝ) ^ s = 1 := by
      rw [← mul_pow, show (-1 : ℝ) * (-1) = 1 by norm_num, one_pow]
    have hN : (N : ℝ) = (a : ℝ) * (fibP t s : ℝ) - (b : ℝ) * (fibQ t s : ℝ) := by
      simp only [N]; push_cast; ring
    rw [hN]
    change (fibQ t s : ℝ) * ((a : ℝ) * β - (b : ℝ)) =
      ((a : ℝ) * (fibP t s : ℝ) - (b : ℝ) * (fibQ t s : ℝ)) +
        (-1 : ℝ) ^ s * (a : ℝ) * ((-1 : ℝ) ^ s * ((fibQ t s : ℝ) * β - (fibP t s : ℝ)))
    calc (fibQ t s : ℝ) * ((a : ℝ) * β - (b : ℝ))
        = ((a : ℝ) * (fibP t s : ℝ) - (b : ℝ) * (fibQ t s : ℝ)) +
          1 * (a : ℝ) * ((fibQ t s : ℝ) * β - (fibP t s : ℝ)) := by ring
      _ = ((a : ℝ) * (fibP t s : ℝ) - (b : ℝ) * (fibQ t s : ℝ)) +
          ((-1 : ℝ) ^ s * (-1 : ℝ) ^ s) * (a : ℝ) * ((fibQ t s : ℝ) * β - (fibP t s : ℝ)) := by
          rw [hsq]
      _ = _ := by ring
  have hab2R : 2 * ((a : ℝ) + (b : ℝ)) ≤ (fibQ t (s + 1) : ℝ) := by exact_mod_cast hab2
  have hcore : ((a : ℝ) + (b : ℝ)) / (4 * (fibQ t (s + 1) : ℝ)) ≤
      (fibQ t s : ℝ) * |(a : ℝ) * β - (b : ℝ)| := by
    have hlhs : (fibQ t s : ℝ) * |(a : ℝ) * β - (b : ℝ)| =
        |(N : ℝ) + (-1 : ℝ) ^ s * (a : ℝ) * γ| := by
      rw [← abs_of_pos hqs_pos, ← abs_mul, hsplit]
    rw [hlhs]
    by_cases hN0 : N = 0
    · rw [hN0, Int.cast_zero, zero_add, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_of_nonneg (Nat.cast_nonneg a), abs_of_pos hγ_pos]
      have heq_nat : a * fibP t s = b * fibQ t s := by
        have h1 : (a : ℤ) * (fibP t s : ℤ) = (b : ℤ) * (fibQ t s : ℤ) := sub_eq_zero.mp hN0
        exact_mod_cast h1
      have hdvd : fibQ t s ∣ a := by
        have h1 : fibQ t s ∣ a * fibP t s := ⟨b, by rw [heq_nat, Nat.mul_comm]⟩
        exact (coprime_fibP_fibQ t s).symm.dvd_of_dvd_mul_right h1
      obtain ⟨c, rfl⟩ := hdvd
      have hb_eq : b = c * fibP t s := by
        have h1 : c * fibP t s * fibQ t s = b * fibQ t s := by
          rw [← heq_nat]
          ring
        exact (Nat.mul_right_cancel (fibQ_pos t s) h1).symm
      have h2aR' : ((fibQ t s * c : ℕ) : ℝ) + (b : ℝ) ≤ 2 * ((fibQ t s * c : ℕ) : ℝ) := by
        have hpq := fibP_le_fibQ t s
        have h1 : fibQ t s * c + b ≤ 2 * (fibQ t s * c) := by
          rw [hb_eq, Nat.mul_comm c]
          have := Nat.mul_le_mul_right c hpq
          omega
        exact_mod_cast h1
      calc (((fibQ t s * c : ℕ) : ℝ) + (b : ℝ)) / (4 * (fibQ t (s + 1) : ℝ))
          ≤ (2 * ((fibQ t s * c : ℕ) : ℝ)) / (4 * (fibQ t (s + 1) : ℝ)) :=
            div_le_div_of_nonneg_right h2aR' (mul_nonneg (by norm_num) hqs1_pos.le)
        _ = ((fibQ t s * c : ℕ) : ℝ) * (1 / (2 * (fibQ t (s + 1) : ℝ))) := by ring
        _ ≤ ((fibQ t s * c : ℕ) : ℝ) * γ :=
            mul_le_mul_of_nonneg_left hγ_lo.le (Nat.cast_nonneg _)
    · have hN1 : (1 : ℝ) ≤ |(N : ℝ)| := by exact_mod_cast Int.one_le_abs hN0
      have hterm : |(-1 : ℝ) ^ s * (a : ℝ) * γ| ≤ 1 / 2 := by
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (Nat.cast_nonneg a), abs_of_pos hγ_pos]
        calc (a : ℝ) * γ ≤ (a : ℝ) * (1 / (fibQ t (s + 1) : ℝ)) :=
              mul_le_mul_of_nonneg_left hγ_hi (Nat.cast_nonneg a)
          _ = (a : ℝ) / (fibQ t (s + 1) : ℝ) := by ring
          _ ≤ ((a : ℝ) + (b : ℝ)) / (fibQ t (s + 1) : ℝ) :=
              div_le_div_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg b)) hqs1_pos.le
          _ ≤ 1 / 2 := by
              rw [div_le_div_iff₀ hqs1_pos two_pos]
              linarith only [hab2R]
      have hrev : |(N : ℝ)| - |(-1 : ℝ) ^ s * (a : ℝ) * γ| ≤
          |(N : ℝ) + (-1 : ℝ) ^ s * (a : ℝ) * γ| := by
        have := abs_sub_abs_le_abs_sub (N : ℝ) (-((-1 : ℝ) ^ s * (a : ℝ) * γ))
        simpa only [sub_neg_eq_add, abs_neg] using this
      have hhalf : ((a : ℝ) + (b : ℝ)) / (4 * (fibQ t (s + 1) : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (mul_pos (by norm_num) hqs1_pos) two_pos]
        linarith only [hab2R, Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
      linarith only [hN1, hterm, hrev, hhalf]
  have hmul_beta : |(a : ℝ) * (fibP t m : ℝ) - (b : ℝ) * (fibQ t m : ℝ)| =
      |(a : ℝ) * β - (b : ℝ)| * (fibQ t m : ℝ) := by
    conv_rhs => rw [← abs_of_pos hqm_pos]
    rw [← abs_mul]
    congr 1
    simp only [β, fibFrac]
    field_simp [hqm_pos.ne']
  rw [hmul_beta]
  have hcore' : ((a : ℝ) + (b : ℝ)) ≤
      4 * (fibQ t s : ℝ) * (fibQ t (s + 1) : ℝ) * |(a : ℝ) * β - (b : ℝ)| := by
    have h4 := (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hqs1_pos)).mp hcore
    linarith only [h4]
  push_cast
  calc ((a : ℝ) + (b : ℝ)) * (fibQ t m : ℝ)
      ≤ (4 * (fibQ t s : ℝ) * (fibQ t (s + 1) : ℝ) * |(a : ℝ) * β - (b : ℝ)|) *
        (fibQ t m : ℝ) := mul_le_mul_of_nonneg_right hcore' hqm_pos.le
    _ = 4 * (fibQ t s : ℝ) * (fibQ t (s + 1) : ℝ) * (|(a : ℝ) * β - (b : ℝ)| * (fibQ t m : ℝ)) :=
        by ring

/-- Every letter of `fibStepWord t m k d` is `r * p_m` or `-(r * q_m)` where `r = k / fibQ t m`. -/
theorem fibStepWord_eq_or (t m k d : ℕ) (i : Fin d) :
    fibStepWord t m k d i = ((k / fibQ t m * fibP t m : ℕ) : ℤ) ∨
      fibStepWord t m k d i = -((k / fibQ t m * fibQ t m : ℕ) : ℤ) :=
  greedyWord_eq_or _ _ i

/-- `fibStepWord t m k d` is `k`-unbiased for every `t, m, k, d`. -/
theorem isUnbiased_fibStepWord (t m k d : ℕ) : IsUnbiased (fibStepWord t m k d) k := by
  have hle : ((k / fibQ t m * fibP t m : ℕ) : ℤ) ≤ ((k / fibQ t m * fibQ t m : ℕ) : ℤ) := by
    exact_mod_cast Nat.mul_le_mul_left (k / fibQ t m) (fibP_le_fibQ t m)
  have hu := isUnbiased_greedyWord (d := d) (Int.natCast_nonneg _) hle
  intro j hj
  exact (hu j hj).trans (Nat.div_mul_le_self k (fibQ t m))

/-- The total sum of `fibStepWord t m k d` has absolute value at most `k`. -/
theorem natAbs_sum_fibStepWord_le (t m k d : ℕ) :
    (∑ i, fibStepWord t m k d i).natAbs ≤ k := by
  simpa using isUnbiased_fibStepWord t m k d d le_rfl

end FibWord

/-! ### Part 2: Relative-rank induction and all-field Fibonacci border/exact lower bounds -/

section FibLowerBound

/-- Product-depth potential `Φ_δ(M)` for the Fibonacci multi-scale induction. -/
private noncomputable def fibPhi (t : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, M => M
  | δ + 2, M =>
    min (fibPhi t (δ + 1) ((fibQ t (δ + 2) : ℝ) / 2))
        (M / ((fibQ t (δ + 1) : ℝ) * (fibQ t (δ + 2) : ℝ)))

private theorem fibPhi_mono {t δ : ℕ} {M₁ M₂ : ℝ} (h : M₁ ≤ M₂) :
    fibPhi t δ M₁ ≤ fibPhi t δ M₂ := by
  match δ with
  | 0 => exact le_rfl
  | 1 => exact h
  | δ' + 2 =>
    simp only [fibPhi]
    exact min_le_min_left _ (div_le_div_of_nonneg_right h (by positivity))

private theorem fibPhi_le_self {t δ : ℕ} {M : ℝ} (hδ : 1 ≤ δ) (hM : 0 ≤ M) :
    fibPhi t δ M ≤ M := by
  match δ with
  | 0 => omega
  | 1 => exact le_rfl
  | δ' + 2 =>
    simp only [fibPhi]
    refine (min_le_right _ _).trans ?_
    have hq1 : (1 : ℝ) ≤ fibQ t (δ' + 1) := by exact_mod_cast fibQ_pos t (δ' + 1)
    have hq2 : (1 : ℝ) ≤ fibQ t (δ' + 2) := by exact_mod_cast fibQ_pos t (δ' + 2)
    exact div_le_self hM (one_le_mul_of_one_le_of_one_le hq1 hq2)

private theorem min_le_fibPhi {t δ : ℕ} (hδ : 2 ≤ δ) (M : ℝ) :
    min ((t : ℝ) / 2) (M / ((fibQ t (δ - 1) : ℝ) * (fibQ t δ : ℝ))) ≤ fibPhi t δ M := by
  induction δ, hδ using Nat.le_induction generalizing M with
  | base =>
    simp only [fibPhi, Nat.reduceSub]
    refine min_le_min_right _ ?_
    have hq2 : (t : ℝ) ≤ fibQ t 2 := by simp only [fibQ, fibPQ]; push_cast; linarith
    linarith
  | succ δ hδ ih =>
    obtain ⟨k, rfl⟩ : ∃ k, δ = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    simp only [fibPhi, Nat.add_sub_cancel] at ih ⊢
    refine min_le_min_right _ ?_
    refine le_trans ?_ (ih ((fibQ t (k + 2) : ℝ) / 2))
    refine le_min le_rfl ?_
    have hrec : (fibQ t (k + 2) : ℝ) =
        (t : ℝ) * (fibQ t k : ℝ) * (fibQ t (k + 1) : ℝ) + (fibQ t k : ℝ) := by
      cases k with
      | zero => omega
      | succ k' => exact_mod_cast fibQ_succ_succ_succ t k'
    have hqk : (0 : ℝ) < fibQ t k := by exact_mod_cast fibQ_pos t k
    have hqk1 : (0 : ℝ) < fibQ t (k + 1) := by exact_mod_cast fibQ_pos t (k + 1)
    rw [div_div, le_div_iff₀ (by positivity)]
    rw [hrec]
    have h1 : (t : ℝ) / 2 * ((fibQ t k : ℝ) * (fibQ t (k + 1) : ℝ)) =
        (t : ℝ) * (fibQ t k : ℝ) * (fibQ t (k + 1) : ℝ) / 2 := by ring
    linarith only [h1, hqk]

private theorem lt_two_mul_div_mul {k q : ℕ} (hq : 0 < q) (hk : q ≤ k) :
    k < 2 * (k / q * q) := by
  have hr1 : 1 ≤ k / q := Nat.div_pos hk hq
  have h1 : k < (k / q + 1) * q := by
    have := Nat.lt_div_mul_add (a := k) hq
    linarith [Nat.add_mul (k / q) 1 q]
  have h2 : (k / q + 1) * q ≤ 2 * (k / q * q) := by
    have : k / q + 1 ≤ 2 * (k / q) := by omega
    calc (k / q + 1) * q ≤ 2 * (k / q) * q := Nat.mul_le_mul_right q this
      _ = 2 * (k / q * q) := by ring
  exact lt_of_lt_of_le h1 h2

/-- Single-block imbalance for `fibStepWord`: for `1 ≤ t`, `1 ≤ m`, `fibQ t m ≤ k`, and
`T.card ≤ 1`, the relative rank on `T` is at most `2 ^ (-(T.card * (k / 16)))`. -/
private theorem relRank_le_two_rpow_fib_small {σ K : Type*} [Fintype σ] [Field K] {d : ℕ}
    {blk : σ → Fin d} {t m k : ℕ} (ht : 1 ≤ t) (hm : 1 ≤ m) (hk : fibQ t m ≤ k)
    (hblk : ∀ i, Fintype.card {x : σ // blk x = i} = 2 ^ (fibStepWord t m k d i).natAbs)
    {T : Finset (Fin d)} (hT : T.card ≤ 1) (f : MvPolynomial σ K) :
    relRank blk (wordPos (fibStepWord t m k d) ∩ T) (wordNeg (fibStepWord t m k d) ∩ T) f ≤
      2 ^ (-((T.card : ℝ) * ((k : ℝ) / 16))) := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simpa using relRank_le_one blk _ _ f
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hT hne.card_pos)
    refine (relRank_le_two_rpow_abs_sum (fibStepWord t m k d) hblk {i} f).trans
      (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    rw [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul]
    have hkrR : (k : ℝ) < 2 * (((k / fibQ t m : ℕ) : ℝ) * (fibQ t m : ℝ)) := by
      exact_mod_cast lt_two_mul_div_mul (fibQ_pos t m) hk
    have hqp : (fibQ t m : ℝ) ≤ 2 * (fibP t m : ℝ) := by
      exact_mod_cast fibQ_le_two_mul_fibP ht hm
    have habs : (k : ℝ) / 4 ≤ |(fibStepWord t m k d i : ℝ)| := by
      rcases fibStepWord_eq_or t m k d i with h | h <;> rw [h]
      · rw [Int.cast_natCast, Nat.cast_mul, abs_of_nonneg (by positivity)]
        have := mul_le_mul_of_nonneg_left hqp (Nat.cast_nonneg (α := ℝ) (k / fibQ t m))
        linarith only [hkrR, this]
      · rw [Int.cast_neg, Int.cast_natCast, Nat.cast_mul, abs_neg, abs_of_nonneg (by positivity)]
        linarith
    linarith

/-- Multi-scale Type-2 relative-rank bound for `fibStepWord`: for `1 ≤ s < m` and
`2 * T.card ≤ fibQ t (s + 1)`, relative rank on `T` is at most
`2 ^ (-(T.card * (k / (16 * fibQ t s * fibQ t (s + 1)))))`. -/
private theorem relRank_le_two_rpow_fib_small_scale {σ K : Type*} [Fintype σ] [Field K] {d : ℕ}
    {blk : σ → Fin d} {t m s k : ℕ} (ht : 1 ≤ t) (hs1 : 1 ≤ s) (hsm : s < m)
    (hk : fibQ t m ≤ k)
    (hblk : ∀ i, Fintype.card {x : σ // blk x = i} = 2 ^ (fibStepWord t m k d i).natAbs)
    {T : Finset (Fin d)} (hT : 2 * T.card ≤ fibQ t (s + 1)) (f : MvPolynomial σ K) :
    relRank blk (wordPos (fibStepWord t m k d) ∩ T) (wordNeg (fibStepWord t m k d) ∩ T) f ≤
      2 ^ (-((T.card : ℝ) * ((k : ℝ) / (16 * (fibQ t s : ℝ) * (fibQ t (s + 1) : ℝ))))) := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simpa using relRank_le_one blk _ _ f
  · refine (relRank_le_two_rpow_abs_sum (fibStepWord t m k d) hblk T f).trans
      (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    set w := fibStepWord t m k d with hw_def
    set r := k / fibQ t m with hr_def
    set negVal : ℤ := -((r * fibQ t m : ℕ) : ℤ)
    have hab : (T.filter fun i => w i = negVal).card +
        (T.filter fun i => ¬ w i = negVal).card = T.card :=
      Finset.card_filter_add_card_filter_not _
    have h1 : ∑ i ∈ T.filter (fun i => w i = negVal), (w i : ℝ) =
        ∑ _i ∈ T.filter (fun i => w i = negVal), (-((r : ℝ) * (fibQ t m : ℝ))) :=
      Finset.sum_congr rfl fun i hi => by
        rw [(Finset.mem_filter.mp hi).2]; simp only [negVal]; push_cast; ring
    have h2 : ∑ i ∈ T.filter (fun i => ¬ w i = negVal), (w i : ℝ) =
        ∑ _i ∈ T.filter (fun i => ¬ w i = negVal), ((r : ℝ) * (fibP t m : ℝ)) :=
      Finset.sum_congr rfl fun i hi => by
        have hor : w i = ((r * fibP t m : ℕ) : ℤ) :=
          (fibStepWord_eq_or t m k d i).resolve_right (Finset.mem_filter.mp hi).2
        rw [hor, Int.cast_natCast, Nat.cast_mul]
    have hsum : ∑ i ∈ T, (w i : ℝ) =
        (r : ℝ) * (((T.filter fun i => ¬ w i = negVal).card : ℝ) * (fibP t m : ℝ) -
          ((T.filter fun i => w i = negVal).card : ℝ) * (fibQ t m : ℝ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not T (fun i => w i = negVal), h1, h2,
        Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      ring
    set b := (T.filter fun i => w i = negVal).card
    set a := (T.filter fun i => ¬ w i = negVal).card
    have hab2 : 2 * (a + b) ≤ fibQ t (s + 1) := by omega
    have hlem := mul_fibQ_le_four_mul_abs_sub (a := a) (b := b) ht hs1 hsm hab2
    have hkr : (k : ℝ) ≤ 2 * ((r : ℝ) * (fibQ t m : ℝ)) := by
      exact_mod_cast (lt_two_mul_div_mul (fibQ_pos t m) hk).le
    have hqs_pos : (0 : ℝ) < fibQ t s := by exact_mod_cast fibQ_pos t s
    have hqs1_pos : (0 : ℝ) < fibQ t (s + 1) := by exact_mod_cast fibQ_pos t (s + 1)
    have hr_nonneg : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hT_eq : (T.card : ℝ) = (a : ℝ) + (b : ℝ) := by exact_mod_cast (by omega : T.card = a + b)
    have hbound : (T.card : ℝ) * (k : ℝ) ≤
        8 * (fibQ t s : ℝ) * (fibQ t (s + 1) : ℝ) * |∑ i ∈ T, (w i : ℝ)| := by
      rw [hsum, abs_mul, abs_of_nonneg hr_nonneg, hT_eq]
      have hlem' : ((a : ℝ) + (b : ℝ)) * (fibQ t m : ℝ) ≤
          4 * (fibQ t s : ℝ) * (fibQ t (s + 1) : ℝ) *
            |(a : ℝ) * (fibP t m : ℝ) - (b : ℝ) * (fibQ t m : ℝ)| := by
        simpa only [Nat.cast_mul, Nat.cast_add] using hlem
      calc ((a : ℝ) + (b : ℝ)) * (k : ℝ)
          ≤ ((a : ℝ) + (b : ℝ)) * (2 * ((r : ℝ) * (fibQ t m : ℝ))) :=
            mul_le_mul_of_nonneg_left hkr (by positivity)
        _ = 2 * (r : ℝ) * (((a : ℝ) + (b : ℝ)) * (fibQ t m : ℝ)) := by ring
        _ ≤ 2 * (r : ℝ) * (4 * (fibQ t s : ℝ) * (fibQ t (s + 1) : ℝ) *
              |(a : ℝ) * (fibP t m : ℝ) - (b : ℝ) * (fibQ t m : ℝ)|) :=
            mul_le_mul_of_nonneg_left hlem' (by positivity)
        _ = 8 * (fibQ t s : ℝ) * (fibQ t (s + 1) : ℝ) *
              ((r : ℝ) * |(a : ℝ) * (fibP t m : ℝ) - (b : ℝ) * (fibQ t m : ℝ)|) := by ring
    have hdiv : (T.card : ℝ) * ((k : ℝ) / (16 * (fibQ t s : ℝ) * (fibQ t (s + 1) : ℝ))) ≤
        |∑ i ∈ T, (w i : ℝ)| / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
      linarith
    linarith

/-- **Relative-rank upper bound for syntactically set-multilinear formulas under `fibStepWord`**. -/
private theorem SPFormula.IsSetMultilinear.relRank_polynomial_le_fib
    {K : Type*} [Field K] {n d t m k δ : ℕ} {blk : Fin n → Fin d}
    (ht : 1 ≤ t) (hδ1 : 1 ≤ δ) (hδm : δ ≤ m) (hk : fibQ t m ≤ k)
    (hblk : ∀ i, Fintype.card {x : Fin n // blk x = i} = 2 ^ (fibStepWord t m k d i).natAbs)
    {F : SPFormula K n} {S : Finset (Fin d)} (hF : F.IsSetMultilinear blk S)
    (hFδ : F.productDepth ≤ δ) :
    relRank blk (wordPos (fibStepWord t m k d) ∩ S) (wordNeg (fibStepWord t m k d) ∩ S)
      F.polynomial ≤ F.nodeCount * 2 ^ (-((k : ℝ) / 16 * fibPhi t δ (S.card : ℝ))) := by
  have hm1 : 1 ≤ m := hδ1.trans hδm
  have hnode (G : SPFormula K n) : (1 : ℝ) ≤ G.nodeCount := by
    exact_mod_cast Formula.nodeCount_pos G
  suffices H : ∀ δ, 1 ≤ δ → δ ≤ m → ∀ {F : SPFormula K n} {S : Finset (Fin d)},
      F.IsSetMultilinear blk S → F.productDepth ≤ δ →
      relRank blk (wordPos (fibStepWord t m k d) ∩ S) (wordNeg (fibStepWord t m k d) ∩ S)
        F.polynomial ≤ F.nodeCount * 2 ^ (-((k : ℝ) / 16 * fibPhi t δ (S.card : ℝ))) from
    H δ hδ1 hδm hF hFδ
  intro δ hδ1
  induction δ, hδ1 using Nat.le_induction with
  | base =>
    intro _ F S hF hF1
    refine SPFormula.relRank_polynomial_le_nodeCount_mul _ _ 1
      (fun U => 2 ^ (-((k : ℝ) / 16 * (U.card : ℝ))))
      (fun _ => by positivity)
      (fun U hU f => (relRank_le_two_rpow_fib_small ht hm1 hk hblk hU f).trans_eq
        (congrArg ((2 : ℝ) ^ ·) (by ring)))
      (fun arity G T hT hG hG1 => ?_) hF hF1
    rw [SPFormula.polynomial_mul]
    refine (relRank_prod_le_two_rpow _ _ Finset.univ T _ (hT.set_pairwise _)
      (fun j _ => (hG j).isSetMultilinear_polynomial) ((k : ℝ) / 16) fun j _ => ?_).trans ?_
    · rcases (hG j).card_le_one_or_polynomial_eq_zero (Nat.lt_one_iff.mp (hG1 j)) with h | h
      · exact relRank_le_two_rpow_fib_small ht hm1 hk hblk h _
      · rw [h, relRank_zero]; positivity
    · exact (congrArg ((2 : ℝ) ^ ·) (by ring)).trans_le
        (le_mul_of_one_le_left (by positivity) (hnode _))
  | succ δ hδ1 ih =>
    intro hδm F S hF hFδ
    refine SPFormula.relRank_polynomial_le_nodeCount_mul _ _ (δ + 1)
      (fun U => 2 ^ (-((k : ℝ) / 16 * fibPhi t (δ + 1) (U.card : ℝ))))
      (fun _ => by positivity) (fun U hU f => ?_) (fun arity G T hT hG hGδ => ?_) hF hFδ
    · refine (relRank_le_two_rpow_fib_small ht hm1 hk hblk hU f).trans
        (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
      have hle := fibPhi_le_self (t := t) (δ := δ + 1) (by omega) (Nat.cast_nonneg U.card)
      have := mul_le_mul_of_nonneg_left hle
        (div_nonneg (Nat.cast_nonneg k) (by norm_num : (0 : ℝ) ≤ 16))
      linarith only [this]
    · have hGp := fun j (_ : j ∈ (Finset.univ : Finset (Fin arity))) =>
        (hG j).isSetMultilinear_polynomial
      have hdisj := hT.set_pairwise (↑(Finset.univ : Finset (Fin arity)))
      rw [SPFormula.polynomial_mul]
      by_cases htype : ∃ j, fibQ t (δ + 1) < 2 * (T j).card
      · obtain ⟨j, hj⟩ := htype
        refine (relRank_prod_le_of_mem _ _ T _ hdisj hGp (Finset.mem_univ j)).trans
          ((ih (by omega) (hG j) (Nat.lt_succ_iff.mp (hGδ j))).trans ?_)
        refine mul_le_mul (by exact_mod_cast SPFormula.nodeCount_le_nodeCount_mul G j)
          (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) (by positivity) (by positivity)
        have hhalf : (fibQ t (δ + 1) : ℝ) / 2 ≤ ((T j).card : ℝ) := by
          have h1 : (fibQ t (δ + 1) : ℝ) < 2 * ((T j).card : ℝ) := by exact_mod_cast hj
          linarith
        have hphi : fibPhi t (δ + 1) ((Finset.univ.biUnion T).card : ℝ) ≤
            fibPhi t δ ((T j).card : ℝ) := by
          obtain ⟨δ', rfl⟩ : ∃ δ', δ = δ' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
          exact (min_le_left _ _).trans (fibPhi_mono hhalf)
        have := mul_le_mul_of_nonneg_left hphi
          (div_nonneg (Nat.cast_nonneg k) (by norm_num : (0 : ℝ) ≤ 16))
        linarith only [this]
      · push Not at htype
        refine (relRank_prod_le_two_rpow _ _ Finset.univ T _ hdisj hGp
          ((k : ℝ) / (16 * (fibQ t δ : ℝ) * (fibQ t (δ + 1) : ℝ)))
          fun j _ => relRank_le_two_rpow_fib_small_scale ht hδ1 (by omega) hk hblk
            (htype j) _).trans ?_
        have hphi : fibPhi t (δ + 1) ((Finset.univ.biUnion T).card : ℝ) ≤
            ((Finset.univ.biUnion T).card : ℝ) / ((fibQ t δ : ℝ) * (fibQ t (δ + 1) : ℝ)) := by
          obtain ⟨δ', rfl⟩ : ∃ δ', δ = δ' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
          exact min_le_right _ _
        refine (Real.rpow_le_rpow_of_exponent_le one_le_two ?_).trans
          (le_mul_of_one_le_left (by positivity) (hnode _))
        have hmul_eq : ((Finset.univ.biUnion T).card : ℝ) *
            ((k : ℝ) / (16 * (fibQ t δ : ℝ) * (fibQ t (δ + 1) : ℝ))) =
            (k : ℝ) / 16 * (((Finset.univ.biUnion T).card : ℝ) /
              ((fibQ t δ : ℝ) * (fibQ t (δ + 1) : ℝ))) := by ring
        rw [hmul_eq]
        have := mul_le_mul_of_nonneg_left hphi
          (div_nonneg (Nat.cast_nonneg k) (by norm_num : (0 : ℝ) ≤ 16))
        linarith only [this]

/-- Lower bound on `fibPhi t m d` when `t = ⌊d ^ (1 / (F_{m+2} - 1)) / 2⌋` and
`2 ^ (F_{m+2} - 1) ≤ d` (`m ≥ 2`). -/
private theorem fibPhi_lower_bound {m d : ℕ} (hm : 2 ≤ m)
    (hd : 2 ^ (Nat.fib (m + 2) - 1) ≤ d) :
    let E := Nat.fib (m + 2) - 1
    let t := Nat.floor ((d : ℝ) ^ (1 / (E : ℝ)) / 2)
    1 ≤ t ∧
      (2 * (t : ℝ)) ≤ (d : ℝ) ^ (1 / (E : ℝ)) ∧
      (d : ℝ) ^ (1 / (E : ℝ)) / 8 ≤ fibPhi t m (d : ℝ) := by
  set E := Nat.fib (m + 2) - 1
  have hf_ge : 3 ≤ Nat.fib (m + 2) := by
    have : Nat.fib 4 ≤ Nat.fib (m + 2) := Nat.fib_mono (by omega)
    exact le_trans (by decide : 3 ≤ Nat.fib 4) this
  have hE_ge : 2 ≤ E := by omega
  have hE_pos : (0 : ℝ) < E := by exact_mod_cast (by omega : 0 < E)
  have hE_ne : E ≠ 0 := by omega
  have h2_le_rpow : (2 : ℝ) ≤ (d : ℝ) ^ (1 / (E : ℝ)) := by
    have hpow : ((2 : ℝ) ^ E) ^ (1 / (E : ℝ)) = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_one_div_cancel hE_pos.ne',
        Real.rpow_one]
    rw [← hpow]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hd) (by positivity)
  set t := Nat.floor ((d : ℝ) ^ (1 / (E : ℝ)) / 2)
  have ht1 : 1 ≤ t := Nat.le_floor (by linarith)
  have h2t_le : 2 * (t : ℝ) ≤ (d : ℝ) ^ (1 / (E : ℝ)) := by
    have hfl : (t : ℝ) ≤ (d : ℝ) ^ (1 / (E : ℝ)) / 2 := Nat.floor_le (by positivity)
    linarith
  have h2t_pow : ((2 * t : ℕ) : ℝ) ^ E ≤ (d : ℝ) := by
    calc ((2 * t : ℕ) : ℝ) ^ E = (2 * (t : ℝ)) ^ (E : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_ofNat, Real.rpow_natCast]
      _ ≤ ((d : ℝ) ^ (1 / (E : ℝ))) ^ (E : ℝ) :=
          Real.rpow_le_rpow (by positivity) h2t_le hE_pos.le
      _ = (d : ℝ) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg d), one_div_mul_cancel hE_pos.ne', Real.rpow_one]
  have hq_prod_nat : 2 * t * (fibQ t (m - 1) * fibQ t m) ≤ (2 * t) ^ E := by
    have h1 := fibQ_le_two_mul_pow ht1 (by omega : 1 ≤ m - 1)
    have h2 := fibQ_le_two_mul_pow ht1 (by omega : 1 ≤ m)
    have hf1 : 1 ≤ Nat.fib m := Nat.fib_pos.mpr (by omega)
    have hf2 : 1 ≤ Nat.fib (m + 1) := Nat.fib_pos.mpr (by omega)
    have hrec : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
    have hexp : 1 + ((Nat.fib (m - 1 + 1) - 1) + (Nat.fib (m + 1) - 1)) = E := by
      have hm1 : m - 1 + 1 = m := by omega
      rw [hm1]; omega
    calc 2 * t * (fibQ t (m - 1) * fibQ t m)
        ≤ 2 * t * ((2 * t) ^ (Nat.fib (m - 1 + 1) - 1) * (2 * t) ^ (Nat.fib (m + 1) - 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
      _ = (2 * t) ^ (1 + ((Nat.fib (m - 1 + 1) - 1) + (Nat.fib (m + 1) - 1))) := by
          rw [pow_add, pow_add, pow_one]
      _ = (2 * t) ^ E := by rw [hexp]
  have hq_prod_le_d : 2 * (t : ℝ) * ((fibQ t (m - 1) : ℝ) * (fibQ t m : ℝ)) ≤ (d : ℝ) := by
    have h1 : (2 * (t : ℝ)) * ((fibQ t (m - 1) : ℝ) * (fibQ t m : ℝ)) ≤ ((2 * t : ℕ) : ℝ) ^ E := by
      exact_mod_cast hq_prod_nat
    exact h1.trans h2t_pow
  have ht_half_le_div : (t : ℝ) / 2 ≤ (d : ℝ) / ((fibQ t (m - 1) : ℝ) * (fibQ t m : ℝ)) := by
    have hqp : (0 : ℝ) < (fibQ t (m - 1) : ℝ) * (fibQ t m : ℝ) := by
      exact mul_pos (by exact_mod_cast fibQ_pos t (m - 1)) (by exact_mod_cast fibQ_pos t m)
    rw [le_div_iff₀ hqp]
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) t) hqp.le
    linarith only [this, hq_prod_le_d]
  have hphi_ge : (t : ℝ) / 2 ≤ fibPhi t m (d : ℝ) :=
    (le_min le_rfl ht_half_le_div).trans (min_le_fibPhi hm (d : ℝ))
  have hrpow_lt : (d : ℝ) ^ (1 / (E : ℝ)) / 2 < (t : ℝ) + 1 := Nat.lt_floor_add_one _
  have ht1R : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  refine ⟨ht1, h2t_le, by linarith⟩

/-- Clean `Nat.ceil` width bridge: `⌈d ^ ((F_{m+1} - 1) / (F_{m+2} - 1))⌉₊ ≤ k` implies
`fibQ t m ≤ k`. -/
theorem fibQ_le_of_ceil_rpow_le {m d k : ℕ} (hm : 2 ≤ m)
    (hd : 2 ^ (Nat.fib (m + 2) - 1) ≤ d)
    (hk : Nat.ceil ((d : ℝ) ^ (((Nat.fib (m + 1) - 1 : ℕ) : ℝ) /
      ((Nat.fib (m + 2) - 1 : ℕ) : ℝ))) ≤ k) :
    fibQ (Nat.floor ((d : ℝ) ^ (1 / ((Nat.fib (m + 2) - 1 : ℕ) : ℝ)) / 2)) m ≤ k := by
  obtain ⟨ht1, h2t_le, _⟩ := fibPhi_lower_bound hm hd
  set E := Nat.fib (m + 2) - 1
  set t := Nat.floor ((d : ℝ) ^ (1 / (E : ℝ)) / 2)
  have hq : (fibQ t m : ℝ) ≤ (d : ℝ) ^ (((Nat.fib (m + 1) - 1 : ℕ) : ℝ) / (E : ℝ)) := by
    have hq1 : (fibQ t m : ℝ) ≤ (2 * (t : ℝ)) ^ ((Nat.fib (m + 1) - 1 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast fibQ_le_two_mul_pow ht1 (by omega : 1 ≤ m)
    refine hq1.trans ?_
    calc (2 * (t : ℝ)) ^ ((Nat.fib (m + 1) - 1 : ℕ) : ℝ)
        ≤ ((d : ℝ) ^ (1 / (E : ℝ))) ^ ((Nat.fib (m + 1) - 1 : ℕ) : ℝ) :=
          Real.rpow_le_rpow (by positivity) h2t_le (Nat.cast_nonneg _)
      _ = (d : ℝ) ^ (1 / (E : ℝ) * ((Nat.fib (m + 1) - 1 : ℕ) : ℝ)) :=
          (Real.rpow_mul (Nat.cast_nonneg d) _ _).symm
      _ = (d : ℝ) ^ (((Nat.fib (m + 1) - 1 : ℕ) : ℝ) / (E : ℝ)) := by ring_nf
  exact (Nat.le_ceil _ |>.trans' hq |> fun h => Nat.cast_le.mp (h.trans (by exact_mod_cast hk)))

private def SPFormula.mapRingHom {K K' : Type*} [CommSemiring K] [CommSemiring K']
    (φ : K →+* K') {N : ℕ} : SPFormula K N → SPFormula K' N
  | .input i => .input i
  | .gate (.add m c) args =>
    .gate (.add m (fun j => φ (c j))) (fun j => SPFormula.mapRingHom φ (args j))
  | .gate (.mul m) args =>
    .gate (.mul m) (fun j => SPFormula.mapRingHom φ (args j))
  | .gate (.const a) _ => .gate (.const (φ a)) Fin.elim0

private theorem SPFormula.polynomial_mapRingHom {K K' : Type*} [CommSemiring K] [CommSemiring K']
    (φ : K →+* K') {N : ℕ} (F : SPFormula K N) :
    (F.mapRingHom φ).polynomial = MvPolynomial.map φ F.polynomial := by
  induction F with
  | input i => simp [SPFormula.mapRingHom]
  | gate op args ih =>
    cases op with
    | add m c =>
      simp only [SPFormula.mapRingHom, SPFormula.polynomial_add, map_sum, map_mul, map_C, ih]
    | mul m =>
      simp only [SPFormula.mapRingHom, SPFormula.polynomial_mul, map_prod, ih]
    | const a =>
      simp only [SPFormula.mapRingHom, SPFormula.polynomial, Formula.eval_gate,
        sigmaPiInterpretationWith_const, map_C]

private theorem SPFormula.nodeCount_mapRingHom {K K' : Type*} [CommSemiring K] [CommSemiring K']
    (φ : K →+* K') {N : ℕ} (F : SPFormula K N) :
    (F.mapRingHom φ).nodeCount = F.nodeCount := by
  induction F with
  | input i => rfl
  | gate op args ih =>
    cases op with
    | add m c => simp only [SPFormula.mapRingHom, Formula.nodeCount_gate, ih]
    | mul m => simp only [SPFormula.mapRingHom, Formula.nodeCount_gate, ih]
    | const a => simp only [SPFormula.mapRingHom, Formula.nodeCount_gate, Finset.univ_eq_empty,
        Finset.sum_empty]

private theorem SPFormula.productDepth_mapRingHom {K K' : Type*} [CommSemiring K]
    [CommSemiring K'] (φ : K →+* K') {N : ℕ} (F : SPFormula K N) :
    (F.mapRingHom φ).productDepth = F.productDepth := by
  induction F with
  | input i => rfl
  | gate op args ih =>
    cases op with
    | add m c => simp only [SPFormula.mapRingHom, SPFormula.productDepth_add, ih]
    | mul m => simp only [SPFormula.mapRingHom, SPFormula.productDepth_mul, ih]
    | const a => simp only [SPFormula.mapRingHom, SPFormula.productDepth, Formula.depthWith_gate,
        SigmaPiOp.mulCost_const, Finset.univ_eq_empty, Finset.sup_empty]

private theorem SPFormula.IsSemSetMultilinear.mapRingHom {K K' : Type*} [CommRing K] [CommRing K']
    (φ : K →+* K') {N d : ℕ} {blk : Fin N → Fin d} {F : SPFormula K N}
    (hF : F.IsSemSetMultilinear blk) :
    (F.mapRingHom φ).IsSemSetMultilinear blk := by
  induction F with
  | input i => trivial
  | gate op args ih =>
    rcases hF with ⟨⟨S, hS⟩, hargs⟩
    have hpoly : MvPolynomial.IsSetMultilinear blk S
        (SPFormula.mapRingHom φ (Formula.gate op args)).polynomial := by
      rw [SPFormula.polynomial_mapRingHom]
      intro m hm
      have hm' : m ∈ (SPFormula.polynomial (Formula.gate op args)).support := by
        rw [mem_support_iff, coeff_map] at hm
        exact mem_support_iff.mpr fun h0 => hm (by rw [h0, map_zero])
      exact hS m hm'
    cases op with
    | add m c => exact ⟨⟨S, hpoly⟩, fun j => ih j (hargs j)⟩
    | mul m => exact ⟨⟨S, hpoly⟩, fun j => ih j (hargs j)⟩
    | const a => exact ⟨⟨S, hpoly⟩, fun j => Fin.elim0 j⟩

/-- **All-field unrestricted-pole border syntactically set-multilinear lower bound with Fibonacci
exponent `1 / (Nat.fib (Δ + 2) - 1)`** (`Δ ≥ 2`, sublinear width `k ≥ fibQ t Δ`). -/
theorem SPFormula.IsSetMultilinear.two_rpow_fib_le_nodeCount_of_approximates_imm
    {K : Type*} [Field K] {n d N k Δ : ℕ} [NeZero n]
    (e : Fin N → Fin d × Fin n × Fin n) (hΔ : 2 ≤ Δ)
    (hd : 2 ^ (Nat.fib (Δ + 2) - 1) ≤ d)
    (hk : fibQ (Nat.floor ((d : ℝ) ^ (1 / ((Nat.fib (Δ + 2) - 1 : ℕ) : ℝ)) / 2)) Δ ≤ k)
    (hn : 2 ^ k ≤ n) {F : SPFormula K⸨X⸩ N}
    (hF : F.IsSetMultilinear (fun v => (e v).1) Finset.univ)
    (hFΔ : F.productDepth ≤ Δ) (hFP : Approximates (rename e F.polynomial) (imm K n d)) :
    (2 : ℝ) ^ ((k : ℝ) *
      ((d : ℝ) ^ (1 / ((Nat.fib (Δ + 2) - 1 : ℕ) : ℝ)) / 128 - 1 / 2)) ≤ F.nodeCount := by
  classical
  set E := Nat.fib (Δ + 2) - 1
  set t := Nat.floor ((d : ℝ) ^ (1 / (E : ℝ)) / 2)
  obtain ⟨ht1, _, hphi⟩ := fibPhi_lower_bound hΔ hd
  set w := fibStepWord t Δ k d
  obtain ⟨G, hG, hGapprox, hGn, hGΔ, hblk⟩ :=
    hF.exists_approximates_wordPoly_of_imm (isUnbiased_fibStepWord t Δ k d) hn e hFP
  have hup := hG.relRank_polynomial_le_fib ht1 (by omega : 1 ≤ Δ) le_rfl hk hblk
    (hGΔ.trans hFΔ)
  simp only [Finset.inter_univ, Finset.card_univ, Fintype.card_fin] at hup
  have hlow := relRank_le_of_approximates (fun j => ((Fintype.equivFin (WordVar w)).symm j).1)
    (wordPos w) (wordNeg w) hGapprox
  rw [relRank_rename (blk := Sigma.fst) _ (fun _ => by rw [Equiv.symm_apply_apply]),
    relRank_wordPoly (Nat.two_pow_pos _)] at hlow
  have hup' : relRank (fun j => ((Fintype.equivFin (WordVar w)).symm j).1)
      (wordPos w) (wordNeg w) G.polynomial ≤
      (F.nodeCount : ℝ) * 2 ^ (-((k : ℝ) * ((d : ℝ) ^ (1 / (E : ℝ)) / 128))) := by
    rw [hGn] at hup
    refine hup.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) (Nat.cast_nonneg _))
    have := mul_le_mul_of_nonneg_left hphi
      (div_nonneg (Nat.cast_nonneg k) (by norm_num : (0 : ℝ) ≤ 16))
    linarith only [this]
  exact two_rpow_le_of_relRank_wordPoly (by exact_mod_cast natAbs_sum_fibStepWord_le t Δ k d)
    (hlow.trans hup')

/-- **All-field unrestricted-pole border semantically set-multilinear lower bound with Fibonacci
exponent `1 / (Nat.fib (Δ + 2) - 1)`** (`Δ ≥ 2`, sublinear width `k ≥ fibQ t Δ`; strictly improves
on `BorderConstantDepthLowerBound.lean` for all `Δ ≥ 3`). -/
theorem SPFormula.IsSemSetMultilinear.two_rpow_fib_le_nodeCount_of_approximates_imm
    {K : Type*} [Field K] {n d N k Δ : ℕ} [NeZero n]
    (e : Fin N → Fin d × Fin n × Fin n) (hΔ : 2 ≤ Δ)
    (hd : 2 ^ (Nat.fib (Δ + 2) - 1) ≤ d)
    (hk : fibQ (Nat.floor ((d : ℝ) ^ (1 / ((Nat.fib (Δ + 2) - 1 : ℕ) : ℝ)) / 2)) Δ ≤ k)
    (hn : 2 ^ k ≤ n) {F : SPFormula K⸨X⸩ N} (hF : F.IsSemSetMultilinear (fun v => (e v).1))
    (hFΔ : F.productDepth ≤ Δ) (hFP : Approximates (rename e F.polynomial) (imm K n d)) :
    (2 : ℝ) ^ ((k : ℝ) *
      ((d : ℝ) ^ (1 / ((Nat.fib (Δ + 2) - 1 : ℕ) : ℝ)) / 128 - 1 / 2)) ≤ F.nodeCount := by
  obtain ⟨G, hGsm, hGp, hGn, hGd⟩ :=
    hF.exists_isSetMultilinear (hF.isSetMultilinear_univ_of_approximates_imm hFP)
  exact (hGsm.two_rpow_fib_le_nodeCount_of_approximates_imm e hΔ hd hk hn (hGd.trans hFΔ)
    (hGp.symm ▸ hFP)).trans (by exact_mod_cast hGn)

/-- Clean `Nat.ceil`-width wrapper for semantically set-multilinear border formulas (`Δ ≥ 2`). -/
theorem SPFormula.IsSemSetMultilinear.two_rpow_fib_le_nodeCount_of_approximates_imm_ceil
    {K : Type*} [Field K] {n d N k Δ : ℕ} [NeZero n]
    (e : Fin N → Fin d × Fin n × Fin n) (hΔ : 2 ≤ Δ)
    (hd : 2 ^ (Nat.fib (Δ + 2) - 1) ≤ d)
    (hk : Nat.ceil ((d : ℝ) ^ (((Nat.fib (Δ + 1) - 1 : ℕ) : ℝ) /
      ((Nat.fib (Δ + 2) - 1 : ℕ) : ℝ))) ≤ k)
    (hn : 2 ^ k ≤ n) {F : SPFormula K⸨X⸩ N} (hF : F.IsSemSetMultilinear (fun v => (e v).1))
    (hFΔ : F.productDepth ≤ Δ) (hFP : Approximates (rename e F.polynomial) (imm K n d)) :
    (2 : ℝ) ^ ((k : ℝ) *
      ((d : ℝ) ^ (1 / ((Nat.fib (Δ + 2) - 1 : ℕ) : ℝ)) / 128 - 1 / 2)) ≤ F.nodeCount :=
  hF.two_rpow_fib_le_nodeCount_of_approximates_imm e hΔ hd (fibQ_le_of_ceil_rpow_le hΔ hd hk)
    hn hFΔ hFP

/-- Exact non-border semantically set-multilinear formula lower bound with Fibonacci exponent
(`Δ ≥ 2`, any field `K`). -/
theorem SPFormula.IsSemSetMultilinear.two_rpow_fib_le_nodeCount_of_imm
    {K : Type*} [Field K] {n d N k Δ : ℕ} [NeZero n]
    (e : Fin N → Fin d × Fin n × Fin n) (hΔ : 2 ≤ Δ)
    (hd : 2 ^ (Nat.fib (Δ + 2) - 1) ≤ d)
    (hk : fibQ (Nat.floor ((d : ℝ) ^ (1 / ((Nat.fib (Δ + 2) - 1 : ℕ) : ℝ)) / 2)) Δ ≤ k)
    (hn : 2 ^ k ≤ n) {F : SPFormula K N} (hF : F.IsSemSetMultilinear (fun v => (e v).1))
    (hFΔ : F.productDepth ≤ Δ) (hFP : rename e F.polynomial = imm K n d) :
    (2 : ℝ) ^ ((k : ℝ) *
      ((d : ℝ) ^ (1 / ((Nat.fib (Δ + 2) - 1 : ℕ) : ℝ)) / 128 - 1 / 2)) ≤ F.nodeCount := by
  have happrox : Approximates
      (rename e (F.mapRingHom (HahnSeries.C : K →+* K⸨X⸩)).polynomial) (imm K n d) := by
    rw [SPFormula.polynomial_mapRingHom, ← map_rename, hFP]
    exact approximates_map_C _
  simpa only [SPFormula.nodeCount_mapRingHom] using
    (hF.mapRingHom (HahnSeries.C : K →+* K⸨X⸩)).two_rpow_fib_le_nodeCount_of_approximates_imm
      e hΔ hd hk hn (by rwa [SPFormula.productDepth_mapRingHom]) happrox

/-- **All-field unrestricted-pole nonhomogeneous border formula lower bound with Fibonacci exponent
`1 / (Nat.fib (2 * Δ + 2) - 1)`** (`Δ ≥ 1`; strictly improves on `BorderConstantDepthLowerBound`
for all `Δ ≥ 2`). -/
theorem SPFormula.two_rpow_fib_le_of_approximates_imm
    {K : Type*} [Field K] {n d N k Δ : ℕ} [NeZero n]
    (e : Fin N → Fin d × Fin n × Fin n) (hΔ : 1 ≤ Δ)
    (hd : 2 ^ (Nat.fib (2 * Δ + 2) - 1) ≤ d)
    (hk : fibQ (Nat.floor ((d : ℝ) ^ (1 / ((Nat.fib (2 * Δ + 2) - 1 : ℕ) : ℝ)) / 2)) (2 * Δ) ≤ k)
    (hn : 2 ^ k ≤ n) {F : SPFormula K⸨X⸩ N} (hFΔ : F.productDepth ≤ Δ)
    (hFP : Approximates (rename e F.polynomial) (imm K n d)) :
    (2 : ℝ) ^ ((k : ℝ) *
      ((d : ℝ) ^ (1 / ((Nat.fib (2 * Δ + 2) - 1 : ℕ) : ℝ)) / 128 - 1 / 2)) ≤
      SPFormula.smCost d ^ Δ * F.nodeCount := by
  classical
  have h := (SPFormula.isSetMultilinear_smPart (blk := fun v => (e v).1) Finset.univ
    F).two_rpow_fib_le_nodeCount_of_approximates_imm e (by omega : 2 ≤ 2 * Δ) hd hk hn
    ((SPFormula.productDepth_smPart_le _ F).trans (Nat.mul_le_mul_left 2 hFΔ))
    (SPFormula.approximates_rename_smPart_imm e hFP)
  refine h.trans ?_
  exact_mod_cast (SPFormula.nodeCount_smPart_le _ F).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (SPFormula.one_le_smCost d) hFΔ))

/-- Exact non-border unrestricted formula lower bound with Fibonacci exponent (`Δ ≥ 1`, any
field). -/
theorem SPFormula.two_rpow_fib_le_of_imm
    {K : Type*} [Field K] {n d N k Δ : ℕ} [NeZero n]
    (e : Fin N → Fin d × Fin n × Fin n) (hΔ : 1 ≤ Δ)
    (hd : 2 ^ (Nat.fib (2 * Δ + 2) - 1) ≤ d)
    (hk : fibQ (Nat.floor ((d : ℝ) ^ (1 / ((Nat.fib (2 * Δ + 2) - 1 : ℕ) : ℝ)) / 2)) (2 * Δ) ≤ k)
    (hn : 2 ^ k ≤ n) {F : SPFormula K N} (hFΔ : F.productDepth ≤ Δ)
    (hFP : rename e F.polynomial = imm K n d) :
    (2 : ℝ) ^ ((k : ℝ) *
      ((d : ℝ) ^ (1 / ((Nat.fib (2 * Δ + 2) - 1 : ℕ) : ℝ)) / 128 - 1 / 2)) ≤
      SPFormula.smCost d ^ Δ * F.nodeCount := by
  have happrox : Approximates
      (rename e (F.mapRingHom (HahnSeries.C : K →+* K⸨X⸩)).polynomial) (imm K n d) := by
    rw [SPFormula.polynomial_mapRingHom, ← map_rename, hFP]
    exact approximates_map_C _
  simpa only [SPFormula.nodeCount_mapRingHom] using
    SPFormula.two_rpow_fib_le_of_approximates_imm e hΔ hd hk hn
      (by rwa [SPFormula.productDepth_mapRingHom]) happrox

/-- **All-field unrestricted-pole nonhomogeneous border simple-circuit lower bound** (`Δ ≥ 1`,
exponent `1 / (Nat.fib (2 * Δ + 2) - 1)`). -/
theorem SPCircuit.two_rpow_fib_le_of_approximates_imm
    {K : Type u} [Field K] {n d N k Δ : ℕ} [NeZero n]
    (e : Fin N → Fin d × Fin n × Fin n) (hΔ : 1 ≤ Δ)
    (hd : 2 ^ (Nat.fib (2 * Δ + 2) - 1) ≤ d)
    (hk : fibQ (Nat.floor ((d : ℝ) ^ (1 / ((Nat.fib (2 * Δ + 2) - 1 : ℕ) : ℝ)) / 2)) (2 * Δ) ≤ k)
    (hn : 2 ^ k ≤ n) {C : SPCircuit K⸨X⸩ N} (hC : C.IsSimple) (hCΔ : C.productDepth ≤ Δ)
    (hCP : Approximates (rename e C.polynomial) (imm K n d)) :
    (2 : ℝ) ^ ((k : ℝ) *
      ((d : ℝ) ^ (1 / ((Nat.fib (2 * Δ + 2) - 1 : ℕ) : ℝ)) / 128 - 1 / 2)) ≤
      SPFormula.smCost d ^ Δ * (C.size + N + 1 : ℕ) ^ (2 * Δ + 1) := by
  refine (SPFormula.two_rpow_fib_le_of_approximates_imm e hΔ hd hk hn
    ((SPCircuit.productDepth_toSPFormula_le C).trans hCΔ)
    (by rwa [SPCircuit.polynomial_toSPFormula])).trans ?_
  exact_mod_cast Nat.mul_le_mul_left (SPFormula.smCost d ^ Δ)
    ((SPCircuit.nodeCount_toSPFormula_le hC).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))

/-- **All-field unrestricted-pole nonhomogeneous border multigraph circuit lower bound with
exponent `1 / (Nat.fib (2 * Δ + 2) - 1)`** (`Δ ≥ 1`, sublinear width `k ≥ fibQ t (2 * Δ)`;
strictly improves on `BorderConstantDepthLowerBound.lean` for all `Δ ≥ 2`). -/
theorem SPCircuit.two_rpow_fib_le_of_approximates_imm_wireCount
    {K : Type u} [Field K] {n d N k Δ : ℕ} [NeZero n]
    (e : Fin N → Fin d × Fin n × Fin n) (hΔ : 1 ≤ Δ)
    (hd : 2 ^ (Nat.fib (2 * Δ + 2) - 1) ≤ d)
    (hk : fibQ (Nat.floor ((d : ℝ) ^ (1 / ((Nat.fib (2 * Δ + 2) - 1 : ℕ) : ℝ)) / 2)) (2 * Δ) ≤ k)
    (hn : 2 ^ k ≤ n) {C : SPCircuit K⸨X⸩ N} (hCΔ : C.productDepth ≤ Δ)
    (hCP : Approximates (rename e C.polynomial) (imm K n d)) :
    (2 : ℝ) ^ ((k : ℝ) *
      ((d : ℝ) ^ (1 / ((Nat.fib (2 * Δ + 2) - 1 : ℕ) : ℝ)) / 128 - 1 / 2)) ≤
      SPFormula.smCost d ^ Δ * (C.wireCount + C.size + N + 1 : ℕ) ^ (2 * Δ + 1) := by
  refine (SPFormula.two_rpow_fib_le_of_approximates_imm e hΔ hd hk hn
    ((SPCircuit.productDepth_toSPFormula_le C).trans hCΔ)
    (by rwa [SPCircuit.polynomial_toSPFormula])).trans ?_
  exact_mod_cast Nat.mul_le_mul_left (SPFormula.smCost d ^ Δ)
    ((SPCircuit.nodeCount_toSPFormula_le_wireCount C).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))

/-- Clean `Nat.ceil`-width wrapper for unrestricted-pole nonhomogeneous border multigraph
circuits (`Δ ≥ 1`). -/
theorem SPCircuit.two_rpow_fib_le_of_approximates_imm_wireCount_ceil
    {K : Type u} [Field K] {n d N k Δ : ℕ} [NeZero n]
    (e : Fin N → Fin d × Fin n × Fin n) (hΔ : 1 ≤ Δ)
    (hd : 2 ^ (Nat.fib (2 * Δ + 2) - 1) ≤ d)
    (hk : Nat.ceil ((d : ℝ) ^ (((Nat.fib (2 * Δ + 1) - 1 : ℕ) : ℝ) /
      ((Nat.fib (2 * Δ + 2) - 1 : ℕ) : ℝ))) ≤ k)
    (hn : 2 ^ k ≤ n) {C : SPCircuit K⸨X⸩ N} (hCΔ : C.productDepth ≤ Δ)
    (hCP : Approximates (rename e C.polynomial) (imm K n d)) :
    (2 : ℝ) ^ ((k : ℝ) *
      ((d : ℝ) ^ (1 / ((Nat.fib (2 * Δ + 2) - 1 : ℕ) : ℝ)) / 128 - 1 / 2)) ≤
      SPFormula.smCost d ^ Δ * (C.wireCount + C.size + N + 1 : ℕ) ^ (2 * Δ + 1) :=
  SPCircuit.two_rpow_fib_le_of_approximates_imm_wireCount e hΔ hd
    (fibQ_le_of_ceil_rpow_le (by omega) hd hk) hn hCΔ hCP

/-- Exact non-border unrestricted multigraph circuit lower bound with Fibonacci exponent
(`Δ ≥ 1`, any field `K`). -/
theorem SPCircuit.two_rpow_fib_le_of_imm_wireCount
    {K : Type u} [Field K] {n d N k Δ : ℕ} [NeZero n]
    (e : Fin N → Fin d × Fin n × Fin n) (hΔ : 1 ≤ Δ)
    (hd : 2 ^ (Nat.fib (2 * Δ + 2) - 1) ≤ d)
    (hk : fibQ (Nat.floor ((d : ℝ) ^ (1 / ((Nat.fib (2 * Δ + 2) - 1 : ℕ) : ℝ)) / 2)) (2 * Δ) ≤ k)
    (hn : 2 ^ k ≤ n) {C : SPCircuit K N} (hCΔ : C.productDepth ≤ Δ)
    (hCP : rename e C.polynomial = imm K n d) :
    (2 : ℝ) ^ ((k : ℝ) *
      ((d : ℝ) ^ (1 / ((Nat.fib (2 * Δ + 2) - 1 : ℕ) : ℝ)) / 128 - 1 / 2)) ≤
      SPFormula.smCost d ^ Δ * (C.wireCount + C.size + N + 1 : ℕ) ^ (2 * Δ + 1) := by
  refine (SPFormula.two_rpow_fib_le_of_imm e hΔ hd hk hn
    ((SPCircuit.productDepth_toSPFormula_le C).trans hCΔ)
    (by rw [SPCircuit.polynomial_toSPFormula, hCP])).trans ?_
  exact_mod_cast Nat.mul_le_mul_left (SPFormula.smCost d ^ Δ)
    ((SPCircuit.nodeCount_toSPFormula_le_wireCount C).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))

end FibLowerBound

/-! ### Part 3: Quantitative `IMM_{w,w}`, `detFamily`, and `permFamily` corollaries -/

section QuantitativeCorollaries

/-- Helper: `64 ≤ Nat.log 2 w` implies `3 ≤ Real.log w` and `1 ≤ Real.log (Real.log w)`. -/
private theorem log_ge_three_of_log2_ge {w : ℕ} (hw : 64 ≤ Nat.log 2 w) :
    (3 : ℝ) ≤ Real.log w ∧ (1 : ℝ) ≤ Real.log (Real.log w) := by
  have hw_ne : w ≠ 0 := fun h0 => by rw [h0, Nat.log_zero_right] at hw; omega
  have hw2 : 2 ^ 64 ≤ w :=
    (Nat.pow_le_pow_right two_pos hw).trans (Nat.pow_log_le_self 2 hw_ne)
  have hw21 : 21 ≤ w := le_trans (by norm_num) hw2
  have hw_ge_21 : (21 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw21
  have hlogw_ge : (3 : ℝ) ≤ Real.log w := by
    have h1 : Real.exp 3 ≤ (21 : ℝ) := by
      have he : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
      calc Real.exp 3 = Real.exp (1 + 1 + 1) := by norm_num
        _ = Real.exp 1 * Real.exp 1 * Real.exp 1 := by rw [Real.exp_add, Real.exp_add]
        _ ≤ 2.72 * 2.72 * 2.72 := by gcongr
        _ ≤ 21 := by norm_num
    rw [← Real.log_exp 3]
    exact Real.log_le_log (Real.exp_pos 3) (h1.trans hw_ge_21)
  have hloglog_ge : (1 : ℝ) ≤ Real.log (Real.log w) := by
    have h1 : Real.exp 1 ≤ (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (h1.trans hlogw_ge)
  exact ⟨hlogw_ge, hloglog_ge⟩

/-- Tight `2^{O(d log d)}` upper bound on `SPFormula.smCost d` for `1 ≤ d`. -/
theorem smCost_le_two_pow_mul_log {d : ℕ} (hd : 1 ≤ d) :
    SPFormula.smCost d ≤ 2 ^ (8 * d * (Nat.log 2 (d + 1) + 1)) := by
  have hL : 1 ≤ Nat.log 2 (d + 1) + 1 := Nat.succ_pos _
  refine (SPFormula.smCost_le_two_pow (Nat.lt_pow_succ_log_self one_lt_two (d + 1)).le).trans ?_
  exact Nat.pow_le_pow_right two_pos (by nlinarith only [hd, hL])

/-- Core quantitative parameter reduction: given `w`, `n ≤ w`, `k = Nat.log 2 n`, and an
unrestricted-pole border formula `F` approximating `imm K n d` for the optimal Fibonacci degree
`d`, extract `n ^ (X ^ (1 / (F_{2Δ+2} - 2)) / 1024) ≤ F.nodeCount`. -/
private theorem fib_quant_formula_core {K : Type*} [Field K] {w n N Δ : ℕ} [NeZero n]
    (hΔ : 1 ≤ Δ) (hw : 64 ≤ Nat.log 2 w) (hn_lo : (Real.log w) / 4 ≤ (Nat.log 2 n : ℝ))
    (hX_ge : (512 : ℝ) ^ (Nat.fib (2 * Δ + 2) - 2) ≤
      Real.log w / (131072 * (Δ : ℝ) * Real.log (Real.log w)))
    {d : ℕ}
    (hd_eq : d = Nat.floor ((Real.log w / (131072 * (Δ : ℝ) * Real.log (Real.log w))) ^
      (((Nat.fib (2 * Δ + 2) - 1 : ℕ) : ℝ) / ((Nat.fib (2 * Δ + 2) - 2 : ℕ) : ℝ))))
    (e : Fin N → Fin d × Fin n × Fin n) {F : SPFormula K⸨X⸩ N} (hFΔ : F.productDepth ≤ Δ)
    (hFP : Approximates (rename e F.polynomial) (imm K n d)) :
    (n : ℝ) ^ ((Real.log w / (131072 * (Δ : ℝ) * Real.log (Real.log w))) ^
      (1 / ((Nat.fib (2 * Δ + 2) - 2 : ℕ) : ℝ)) / 1024) ≤ F.nodeCount := by
  set E := Nat.fib (2 * Δ + 2) - 1
  set E' := Nat.fib (2 * Δ + 2) - 2
  have hf_ge : 3 ≤ Nat.fib (2 * Δ + 2) :=
    (by decide : 3 ≤ Nat.fib 4).trans (Nat.fib_mono (by omega))
  have hE_ge : 2 ≤ E := by omega
  have hE'_ge : 1 ≤ E' := by omega
  have hE_pos : (0 : ℝ) < E := by exact_mod_cast (by omega : 0 < E)
  have hE'_pos : (0 : ℝ) < E' := by exact_mod_cast (by omega : 0 < E')
  have hEE' : (E : ℝ) = (E' : ℝ) + 1 := by exact_mod_cast (by omega : E = E' + 1)
  obtain ⟨hlogw_ge, hloglog_ge⟩ := log_ge_three_of_log2_ge hw
  set X : ℝ := Real.log w / (131072 * (Δ : ℝ) * Real.log (Real.log w))
  have hΔR : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hΔ_pos : (0 : ℝ) < Δ := by linarith only [hΔR]
  have hlogw_pos : 0 < Real.log w := by linarith only [hlogw_ge]
  have hloglog_pos : 0 < Real.log (Real.log w) := by linarith only [hloglog_ge]
  have hX_pos : 0 < X := div_pos hlogw_pos (mul_pos (mul_pos (by norm_num) hΔ_pos) hloglog_pos)
  have hX_le_logw : X ≤ Real.log w := div_le_self hlogw_pos.le (by
    have := one_le_mul_of_one_le_of_one_le hΔR hloglog_ge
    linarith only [this])
  have h512_nn : (0 : ℝ) ≤ 512 := by norm_num
  have hY_ge : (512 : ℝ) ^ E ≤ X ^ ((E : ℝ) / (E' : ℝ)) := by
    calc (512 : ℝ) ^ E = ((512 : ℝ) ^ E') ^ ((E : ℝ) / (E' : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul h512_nn,
            mul_div_cancel₀ _ hE'_pos.ne']
      _ ≤ X ^ ((E : ℝ) / (E' : ℝ)) :=
          Real.rpow_le_rpow (pow_nonneg h512_nn _) hX_ge (div_nonneg hE_pos.le hE'_pos.le)
  have h2E_le_Y : ((2 ^ E : ℕ) : ℝ) ≤ X ^ ((E : ℝ) / (E' : ℝ)) :=
    (show ((2 ^ E : ℕ) : ℝ) ≤ (512 : ℝ) ^ E by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      exact pow_le_pow_left₀ zero_le_two (by norm_num) E).trans hY_ge
  have hd_ge_2E : 2 ^ E ≤ d := hd_eq ▸ Nat.le_floor h2E_le_Y
  have hd_ge_1 : 1 ≤ d := (Nat.one_le_pow _ _ two_pos).trans hd_ge_2E
  have hd_le_Y : (d : ℝ) ≤ X ^ ((E : ℝ) / (E' : ℝ)) :=
    hd_eq ▸ Nat.floor_le (Real.rpow_nonneg hX_pos.le _)
  have hhalf_Y_le_d : X ^ ((E : ℝ) / (E' : ℝ)) / 2 ≤ (d : ℝ) := by
    have hlt : X ^ ((E : ℝ) / (E' : ℝ)) < (d : ℝ) + 1 := hd_eq ▸ Nat.lt_floor_add_one _
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd_ge_1
    linarith only [hlt, hd1]
  have hX_rpow_ge_512 : (512 : ℝ) ≤ X ^ (1 / (E' : ℝ)) := by
    calc (512 : ℝ) = ((512 : ℝ) ^ E') ^ (1 / (E' : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h512_nn, mul_one_div_cancel hE'_pos.ne',
            Real.rpow_one]
      _ ≤ X ^ (1 / (E' : ℝ)) :=
          Real.rpow_le_rpow (pow_nonneg h512_nn _) hX_ge (one_div_nonneg.mpr hE'_pos.le)
  have hd_rpow_ge : X ^ (1 / (E' : ℝ)) / 2 ≤ (d : ℝ) ^ (1 / (E : ℝ)) := by
    have h2rpow : (2 : ℝ) ^ (1 / (E : ℝ)) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two
        (div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ E)) hE_pos.le)).trans_eq
        (Real.rpow_one 2)
    calc X ^ (1 / (E' : ℝ)) / 2
        ≤ X ^ (1 / (E' : ℝ)) / (2 : ℝ) ^ (1 / (E : ℝ)) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hX_pos.le _)
            (Real.rpow_pos_of_pos two_pos _) h2rpow
      _ = (X ^ ((E : ℝ) / (E' : ℝ)) / 2) ^ (1 / (E : ℝ)) := by
          rw [Real.div_rpow (Real.rpow_nonneg hX_pos.le _) zero_le_two, ← Real.rpow_mul hX_pos.le]
          congr 2
          rw [mul_one_div, div_right_comm, div_self hE_pos.ne']
      _ ≤ (d : ℝ) ^ (1 / (E : ℝ)) :=
          Real.rpow_le_rpow (div_nonneg (Real.rpow_nonneg hX_pos.le _) zero_le_two)
            hhalf_Y_le_d (one_div_nonneg.mpr hE_pos.le)
  have hd_rpow_ge_256 : (256 : ℝ) ≤ (d : ℝ) ^ (1 / (E : ℝ)) := by
    linarith only [hX_rpow_ge_512, hd_rpow_ge]
  have hfrac_le_2 : (E : ℝ) / (E' : ℝ) ≤ 2 := by
    have hE'1 : (1 : ℝ) ≤ E' := by exact_mod_cast hE'_ge
    rw [div_le_iff₀ hE'_pos]
    linarith only [hEE', hE'1]
  have hd_le_logw_sq : (d : ℝ) ≤ (Real.log w) ^ 2 :=
    (hd_le_Y.trans (Real.rpow_le_rpow hX_pos.le hX_le_logw (div_nonneg hE_pos.le hE'_pos.le))).trans
      ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogw_ge]) hfrac_le_2).trans_eq
        (Real.rpow_two _))
  have hlog2d : ((Nat.log 2 (d + 1) + 1 : ℕ) : ℝ) ≤ 7 * Real.log (Real.log w) := by
    have hpow : ((2 : ℝ) ^ Nat.log 2 (d + 1)) ≤ (Real.log w) ^ 3 := by
      have h1 : ((2 ^ Nat.log 2 (d + 1) : ℕ) : ℝ) ≤ (d + 1 : ℕ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero d)
      rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at h1
      calc (2 : ℝ) ^ Nat.log 2 (d + 1) ≤ (d : ℝ) + 1 := h1
        _ ≤ (Real.log w) ^ 2 + 1 := by linarith only [hd_le_logw_sq]
        _ ≤ (Real.log w) ^ 3 := by nlinarith only [hlogw_ge]
    have hlog := Real.log_le_log (pow_pos two_pos _) hpow
    rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat] at hlog
    have hlog2_gt : (1 : ℝ) / 2 < Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hnat : (Nat.log 2 (d + 1) : ℝ) ≤ 6 * Real.log (Real.log w) := by
      nlinarith only [hlog, hlog2_gt, Nat.cast_nonneg (α := ℝ) (Nat.log 2 (d + 1))]
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [hnat, hloglog_ge]
  set k := Nat.log 2 n
  have hk_ge_1 : 1 ≤ k := by
    have h34 : (3 : ℝ) / 4 ≤ (k : ℝ) := by linarith only [hlogw_ge, hn_lo]
    by_contra hk0
    have : (k : ℝ) = 0 := by exact_mod_cast (show k = 0 by omega)
    linarith only [h34, this]
  have hd_E'E : (d : ℝ) ^ ((E' : ℝ) / (E : ℝ)) ≤ X := by
    calc (d : ℝ) ^ ((E' : ℝ) / (E : ℝ))
        ≤ (X ^ ((E : ℝ) / (E' : ℝ))) ^ ((E' : ℝ) / (E : ℝ)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg d) hd_le_Y (div_nonneg hE'_pos.le hE_pos.le)
      _ = X ^ (((E : ℝ) / (E' : ℝ)) * ((E' : ℝ) / (E : ℝ))) :=
          (Real.rpow_mul hX_pos.le _ _).symm
      _ = X := by rw [div_mul_div_cancel₀ hE'_pos.ne', div_self hE_pos.ne', Real.rpow_one]
  have hk_fibQ : fibQ (Nat.floor ((d : ℝ) ^ (1 / (E : ℝ)) / 2)) (2 * Δ) ≤ k := by
    refine fibQ_le_of_ceil_rpow_le (by omega) hd_ge_2E ?_
    refine Nat.ceil_le.mpr ?_
    have hF_le : ((Nat.fib (2 * Δ + 1) - 1 : ℕ) : ℝ) / (E : ℝ) ≤ (E' : ℝ) / (E : ℝ) := by
      apply div_le_div_of_nonneg_right _ hE_pos.le
      have hf2 : 1 ≤ Nat.fib (2 * Δ) := Nat.fib_pos.mpr (by omega)
      have hrec : Nat.fib (2 * Δ + 2) = Nat.fib (2 * Δ) + Nat.fib (2 * Δ + 1) := Nat.fib_add_two
      exact_mod_cast (by omega : Nat.fib (2 * Δ + 1) - 1 ≤ E')
    have hd1R : (1 : ℝ) ≤ d := by exact_mod_cast hd_ge_1
    have hX_le_k : X ≤ (k : ℝ) := by
      have h1 : X ≤ Real.log w / 4 := by
        refine div_le_div_of_nonneg_left hlogw_pos.le (by norm_num) ?_
        have := one_le_mul_of_one_le_of_one_le hΔR hloglog_ge
        linarith only [this]
      linarith only [h1, hn_lo]
    exact (Real.rpow_le_rpow_of_exponent_le hd1R hF_le).trans (hd_E'E.trans hX_le_k)
  -- Check `smCost d ^ Δ ≤ 2 ^ (k * (d ^ (1 / E) / 512))`.
  have hsm_exp : (8 * Δ * d * (Nat.log 2 (d + 1) + 1) : ℝ) ≤
      (k : ℝ) * ((d : ℝ) ^ (1 / (E : ℝ)) / 512) := by
    have hd_split : (d : ℝ) = (d : ℝ) ^ ((E' : ℝ) / (E : ℝ)) * (d : ℝ) ^ (1 / (E : ℝ)) := by
      rw [← Real.rpow_add (by exact_mod_cast hd_ge_1), ← add_div, ← hEE', div_self hE_pos.ne',
        Real.rpow_one]
    have hX_mul : 4096 * (Δ : ℝ) * X * (7 * Real.log (Real.log w)) ≤ (k : ℝ) := by
      have hcalc : 4096 * (Δ : ℝ) * X * (7 * Real.log (Real.log w)) =
          7 / 32 * Real.log w := by
        simp only [X]
        field_simp [hΔ_pos.ne', hloglog_pos.ne']
        ring
      rw [hcalc]
      linarith only [hlogw_pos, hn_lo]
    have hcoef : 4096 * (Δ : ℝ) * (d : ℝ) ^ ((E' : ℝ) / (E : ℝ)) *
        ((Nat.log 2 (d + 1) + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
      calc 4096 * (Δ : ℝ) * (d : ℝ) ^ ((E' : ℝ) / (E : ℝ)) * ((Nat.log 2 (d + 1) + 1 : ℕ) : ℝ)
          ≤ 4096 * (Δ : ℝ) * X * (7 * Real.log (Real.log w)) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left hd_E'E (mul_nonneg (by norm_num) hΔ_pos.le)) hlog2d
              (Nat.cast_nonneg _)
              (mul_nonneg (mul_nonneg (by norm_num) hΔ_pos.le) hX_pos.le)
        _ ≤ (k : ℝ) := hX_mul
    calc (8 * Δ * d * (Nat.log 2 (d + 1) + 1) : ℝ)
        = (4096 * (Δ : ℝ) * (d : ℝ) ^ ((E' : ℝ) / (E : ℝ)) *
            ((Nat.log 2 (d + 1) + 1 : ℕ) : ℝ)) * ((d : ℝ) ^ (1 / (E : ℝ)) / 512) := by
          conv_lhs => rw [hd_split]
          rw [Nat.cast_add, Nat.cast_one]
          ring
      _ ≤ (k : ℝ) * ((d : ℝ) ^ (1 / (E : ℝ)) / 512) :=
          mul_le_mul_of_nonneg_right hcoef
            (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _) (by norm_num))
  have hsm_le : ((SPFormula.smCost d ^ Δ : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((k : ℝ) * ((d : ℝ) ^ (1 / (E : ℝ)) / 512)) := by
    have hnat : SPFormula.smCost d ^ Δ ≤ 2 ^ (8 * Δ * d * (Nat.log 2 (d + 1) + 1)) := by
      calc SPFormula.smCost d ^ Δ
          ≤ (2 ^ (8 * d * (Nat.log 2 (d + 1) + 1))) ^ Δ :=
            Nat.pow_le_pow_left (smCost_le_two_pow_mul_log hd_ge_1) Δ
        _ = 2 ^ (8 * Δ * d * (Nat.log 2 (d + 1) + 1)) := by rw [← pow_mul]; congr 1; ring
    have hcast : ((SPFormula.smCost d ^ Δ : ℕ) : ℝ) ≤
        (2 : ℝ) ^ ((8 * Δ * d * (Nat.log 2 (d + 1) + 1) : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hnat
    exact hcast.trans (Real.rpow_le_rpow_of_exponent_le one_le_two
      (by simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hsm_exp))
  -- Combine with the main Fibonacci border formula lower bound.
  have hmain := SPFormula.two_rpow_fib_le_of_approximates_imm e hΔ hd_ge_2E hk_fibQ
    (Nat.pow_log_le_self 2 (NeZero.ne n)) hFΔ hFP
  set R : ℝ := (d : ℝ) ^ (1 / (E : ℝ))
  have h2 : (2 : ℝ) ^ ((k : ℝ) * (2 * (R / 512) + R / 512)) ≤
      (2 : ℝ) ^ ((k : ℝ) * (R / 128 - 1 / 2)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_mul_of_nonneg_left (by linarith only [hd_rpow_ge_256]) (Nat.cast_nonneg k))
  have h3 : (SPFormula.smCost d : ℝ) ^ Δ * (F.nodeCount : ℝ) ≤
      (2 : ℝ) ^ ((k : ℝ) * (R / 512)) * (F.nodeCount : ℝ) := by
    have hsm_le' : (SPFormula.smCost d : ℝ) ^ Δ ≤ (2 : ℝ) ^ ((k : ℝ) * (R / 512)) := by
      simpa only [Nat.cast_pow] using hsm_le
    exact mul_le_mul_of_nonneg_right hsm_le' (Nat.cast_nonneg _)
  have hsplit : (2 : ℝ) ^ ((k : ℝ) * (R / 512)) * (2 : ℝ) ^ ((k : ℝ) * (2 * (R / 512))) =
      (2 : ℝ) ^ ((k : ℝ) * (2 * (R / 512) + R / 512)) := by
    rw [← Real.rpow_add two_pos]
    congr 1
    ring
  have h2pow : (2 : ℝ) ^ ((k : ℝ) * (2 * (R / 512))) ≤ F.nodeCount :=
    le_of_mul_le_mul_left (hsplit.trans_le (h2.trans (hmain.trans h3)))
      (Real.rpow_pos_of_pos two_pos _)
  have hn_le_2pow : (n : ℝ) ≤ (2 : ℝ) ^ (2 * (k : ℝ)) := by
    have hlt : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self one_lt_two n
    have hle : n ≤ 2 ^ (2 * k) := hlt.le.trans (Nat.pow_le_pow_right two_pos (by omega))
    have hcast : (n : ℝ) ≤ ((2 ^ (2 * k) : ℕ) : ℝ) := by exact_mod_cast hle
    simpa only [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_mul] using hcast
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  calc (n : ℝ) ^ (X ^ (1 / (E' : ℝ)) / 1024)
      ≤ (n : ℝ) ^ (R / 512) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hd_rpow_ge])
    _ ≤ ((2 : ℝ) ^ (2 * (k : ℝ))) ^ (R / 512) :=
        Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le_2pow
          (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _) (by norm_num))
    _ = (2 : ℝ) ^ ((k : ℝ) * (2 * (R / 512))) := by
        rw [← Real.rpow_mul zero_le_two]
        congr 1
        ring
    _ ≤ F.nodeCount := h2pow

/-- Explicit threshold helper: for `w ≥ w₀(Δ)`, `64 ≤ Nat.log 2 w`,
`(Real.log w) ^ 2 ≤ 2 ^ (Nat.log 2 w / 2)`, and `X ≥ 512 ^ (F_{2Δ+2} - 2)`. -/
private theorem exists_fib_quant_threshold {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    ∃ w₀ : ℕ, ∀ w : ℕ, w₀ ≤ w →
      64 ≤ Nat.log 2 w ∧
      (512 : ℝ) ^ (Nat.fib (2 * Δ + 2) - 2) ≤
        Real.log w / (131072 * (Δ : ℝ) * Real.log (Real.log w)) ∧
      (Real.log w) ^ 2 ≤ (2 : ℝ) ^ (Nat.log 2 w / 2) := by
  set E' := Nat.fib (2 * Δ + 2) - 2
  set C : ℕ := Nat.ceil ((2 * 131072 * (Δ : ℝ) * (512 : ℝ) ^ E') ^ 2)
  set B : ℕ := 2 * (C + 1)
  refine ⟨2 ^ max 64 B, fun w hw => ?_⟩
  have hL_ge : max 64 B ≤ Nat.log 2 w := Nat.le_log_of_pow_le one_lt_two hw
  have hL64 : 64 ≤ Nat.log 2 w := (le_max_left _ _).trans hL_ge
  have hLB : B ≤ Nat.log 2 w := (le_max_right _ _).trans hL_ge
  have hw_pos : 0 < w := lt_of_lt_of_le (Nat.two_pow_pos _) hw
  have h2L : ((2 ^ Nat.log 2 w : ℕ) : ℝ) ≤ (w : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hw_pos.ne'
  have hlog2_gt : (1 : ℝ) / 2 < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlogw_ge : (Nat.log 2 w : ℝ) / 2 ≤ Real.log w := by
    have h1 := Real.log_le_log (by exact_mod_cast Nat.two_pow_pos (Nat.log 2 w)) h2L
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
    nlinarith only [h1, hlog2_gt, Nat.cast_nonneg (α := ℝ) (Nat.log 2 w)]
  have hL64R : (64 : ℝ) ≤ Nat.log 2 w := by exact_mod_cast hL64
  have hlogw_pos : 0 < Real.log w := by linarith only [hlogw_ge, hL64R]
  have hlog_sqrt : Real.log (Real.log w) ≤ 2 * √(Real.log w) := by
    have hsq : Real.log w = (√(Real.log w)) ^ 2 := (Real.sq_sqrt hlogw_pos.le).symm
    have hspos : 0 < √(Real.log w) := Real.sqrt_pos.mpr hlogw_pos
    have h1 : Real.log (√(Real.log w)) ≤ √(Real.log w) - 1 := Real.log_le_sub_one_of_pos hspos
    calc Real.log (Real.log w) = Real.log ((√(Real.log w)) ^ 2) := by rw [← hsq]
      _ = 2 * Real.log (√(Real.log w)) := by rw [Real.log_pow]; ring
      _ ≤ 2 * √(Real.log w) := by linarith only [h1]
  have hloglog_pos : 0 < Real.log (Real.log w) :=
    Real.log_pos (by linarith only [hlogw_ge, hL64R])
  have hΔpos : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have h512_nn : (0 : ℝ) ≤ (512 : ℝ) ^ E' := pow_nonneg (by norm_num) _
  have hX_ge : (512 : ℝ) ^ E' ≤ Real.log w / (131072 * (Δ : ℝ) * Real.log (Real.log w)) := by
    have hB_le : (2 * 131072 * (Δ : ℝ) * (512 : ℝ) ^ E') ^ 2 ≤ Real.log w := by
      have h1 : (C : ℝ) ≤ (Nat.log 2 w : ℝ) / 2 := by
        have hcast : ((2 * C : ℕ) : ℝ) ≤ (Nat.log 2 w : ℝ) := by
          exact_mod_cast (by omega : 2 * C ≤ Nat.log 2 w)
        rw [Nat.cast_mul, Nat.cast_ofNat] at hcast
        linarith only [hcast]
      exact (Nat.le_ceil _).trans (h1.trans hlogw_ge)
    have hsqrt_ge : 2 * 131072 * (Δ : ℝ) * (512 : ℝ) ^ E' ≤ √(Real.log w) := by
      rw [← Real.sqrt_sq (mul_nonneg (mul_nonneg (by norm_num) hΔpos.le) h512_nn)]
      exact Real.sqrt_le_sqrt hB_le
    rw [le_div_iff₀ (mul_pos (mul_pos (by norm_num) hΔpos) hloglog_pos)]
    have hsq : Real.log w = √(Real.log w) * √(Real.log w) := (Real.mul_self_sqrt hlogw_pos.le).symm
    calc (512 : ℝ) ^ E' * (131072 * (Δ : ℝ) * Real.log (Real.log w))
        ≤ (512 : ℝ) ^ E' * (131072 * (Δ : ℝ) * (2 * √(Real.log w))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hlog_sqrt (mul_nonneg (by norm_num) hΔpos.le)) h512_nn
      _ = (2 * 131072 * (Δ : ℝ) * (512 : ℝ) ^ E') * √(Real.log w) := by ring
      _ ≤ √(Real.log w) * √(Real.log w) := mul_le_mul_of_nonneg_right hsqrt_ge (Real.sqrt_nonneg _)
      _ = Real.log w := hsq.symm
  have hlogw_sq : (Real.log w) ^ 2 ≤ (2 : ℝ) ^ (Nat.log 2 w / 2) := by
    have hw_lt : (w : ℝ) < (2 : ℝ) ^ (Nat.log 2 w + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two w
    have hlog2_lt : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
    have hlogw_le : Real.log w ≤ 2 * (Nat.log 2 w : ℝ) := by
      have h1 := Real.log_le_log (by exact_mod_cast hw_pos) hw_lt.le
      rw [Real.log_pow] at h1
      have hL1 : (1 : ℝ) ≤ Nat.log 2 w := by linarith only [hL64R]
      rw [Nat.cast_add, Nat.cast_one] at h1; nlinarith only [h1, hlog2_lt, hL1]
    have hpow_nat : ∀ k, 32 ≤ k → 4 * (2 * k + 1) ^ 2 ≤ 2 ^ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have hstep : (2 * (k + 1) + 1) ^ 2 ≤ 2 * (2 * k + 1) ^ 2 := by nlinarith only [hk]
        calc 4 * (2 * (k + 1) + 1) ^ 2 ≤ 2 * (4 * (2 * k + 1) ^ 2) := by omega
          _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (k + 1) := by ring
    have hhalf : 32 ≤ Nat.log 2 w / 2 := by omega
    have h1 : 4 * (Nat.log 2 w) ^ 2 ≤ 2 ^ (Nat.log 2 w / 2) := by
      have h2 : Nat.log 2 w ≤ 2 * (Nat.log 2 w / 2) + 1 := by omega
      exact (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h2 2)).trans (hpow_nat _ hhalf)
    have h1R : 4 * (Nat.log 2 w : ℝ) ^ 2 ≤ (2 : ℝ) ^ (Nat.log 2 w / 2) := by exact_mod_cast h1
    nlinarith only [hlogw_pos, hlogw_le, h1R]
  exact ⟨hL64, hX_ge, hlogw_sq⟩

/-- Helper: when `M = X ^ (E / E')`, `64 ≤ Nat.log 2 w`, and `(Real.log w) ^ 2 ≤ 2 ^ (L / 2)`,
the floor `d = ⌊M⌋₊` satisfies `d ≤ 2 ^ (Nat.log 2 w / 2)`. -/
private theorem floor_X_rpow_le_two_pow_half {w Δ : ℕ} (hΔ : 1 ≤ Δ) (hL64 : 64 ≤ Nat.log 2 w)
    (hlogw_sq : (Real.log w) ^ 2 ≤ (2 : ℝ) ^ (Nat.log 2 w / 2)) :
    Nat.floor ((Real.log w / (131072 * (Δ : ℝ) * Real.log (Real.log w))) ^
      (((Nat.fib (2 * Δ + 2) - 1 : ℕ) : ℝ) / ((Nat.fib (2 * Δ + 2) - 2 : ℕ) : ℝ))) ≤
      2 ^ (Nat.log 2 w / 2) := by
  set E := Nat.fib (2 * Δ + 2) - 1
  set E' := Nat.fib (2 * Δ + 2) - 2
  set X : ℝ := Real.log w / (131072 * (Δ : ℝ) * Real.log (Real.log w))
  obtain ⟨hlogw_ge, hloglog_ge⟩ := log_ge_three_of_log2_ge hL64
  have hf_ge : 3 ≤ Nat.fib (2 * Δ + 2) :=
    (by decide : 3 ≤ Nat.fib 4).trans (Nat.fib_mono (by omega))
  have hE'_pos : (0 : ℝ) < E' := by exact_mod_cast (by omega : 0 < E')
  have hfrac : (E : ℝ) / (E' : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hE'_pos]
    have : (E : ℝ) = (E' : ℝ) + 1 := by exact_mod_cast (by omega : E = E' + 1)
    have : (1 : ℝ) ≤ E' := by exact_mod_cast (by omega : 1 ≤ E')
    linarith
  have hX_le : X ≤ Real.log w := by
    refine div_le_self (by linarith) ?_
    have := one_le_mul_of_one_le_of_one_le (show (1 : ℝ) ≤ Δ by exact_mod_cast hΔ) hloglog_ge
    linarith only [this]
  have hX_pos : 0 ≤ X := by positivity
  have hdR : (Nat.floor (X ^ ((E : ℝ) / (E' : ℝ))) : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 w / 2) := by
    calc (Nat.floor (X ^ ((E : ℝ) / (E' : ℝ))) : ℝ)
        ≤ X ^ ((E : ℝ) / (E' : ℝ)) := Nat.floor_le (by positivity)
      _ ≤ (Real.log w) ^ ((E : ℝ) / (E' : ℝ)) :=
          Real.rpow_le_rpow hX_pos hX_le (by positivity)
      _ ≤ (Real.log w) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hfrac
      _ = (Real.log w) ^ 2 := Real.rpow_two _
      _ ≤ (2 : ℝ) ^ (Nat.log 2 w / 2) := hlogw_sq
  exact_mod_cast hdR

private theorem log_div_four_le_natLog2 {m n : ℕ} (hL64 : 64 ≤ Nat.log 2 m)
    (hmn : Nat.log 2 m / 2 ≤ Nat.log 2 n) :
    Real.log m / 4 ≤ (Nat.log 2 n : ℝ) := by
  have hm_pos : 0 < m := by
    by_contra h0; have : m = 0 := by omega
    rw [this, Nat.log_zero_right] at hL64; omega
  have hm_lt : (m : ℝ) < (2 : ℝ) ^ (Nat.log 2 m + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two m
  have h1 := Real.log_le_log (by exact_mod_cast hm_pos) hm_lt.le
  rw [Real.log_pow] at h1
  have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hL2 : (Nat.log 2 m : ℝ) ≤ 2 * (Nat.log 2 m / 2 : ℕ) + 1 := by
    exact_mod_cast (by omega : Nat.log 2 m ≤ 2 * (Nat.log 2 m / 2) + 1)
  have hlognR : ((Nat.log 2 m / 2 : ℕ) : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hmn
  have hhalf_ge : (32 : ℝ) ≤ (Nat.log 2 m / 2 : ℕ) := by
    exact_mod_cast (by omega : 32 ≤ Nat.log 2 m / 2)
  push_cast at h1; nlinarith only [h1, hlog2_lt, hL2, hlognR, hhalf_ge]

/-- **Quantitative all-field unrestricted-pole border lower bound for square `IMM_{w,w}`**
with explicit `log (log w)` denominator and Fibonacci exponent `1 / (Nat.fib (2 * Δ + 2) - 2)`
(`1/6, 1/19, 1/53` vs. `1/15, 1/63, 1/255` at `Δ = 2, 3, 4`). -/
theorem SPCircuit.rpow_fib_le_wireCount_of_approximates_imm_square {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    ∃ w₀ : ℕ, ∀ (K : Type u) [Field K] {w : ℕ}, w₀ ≤ w → ∀ [NeZero w] {N : ℕ}
      (e : Fin N → Fin w × Fin w × Fin w) (C : SPCircuit K⸨X⸩ N),
      C.productDepth ≤ Δ → Approximates (rename e C.polynomial) (imm K w w) →
      (w : ℝ) ^ ((Real.log w / (131072 * (Δ : ℝ) * Real.log (Real.log w))) ^
        (1 / ((Nat.fib (2 * Δ + 2) - 2 : ℕ) : ℝ)) / (1024 * (2 * Δ + 1 : ℕ))) ≤
        (C.wireCount + C.size + N + 1 : ℕ) := by
  obtain ⟨w₀, hw₀⟩ := exists_fib_quant_threshold hΔ
  refine ⟨w₀, fun K _ w hw _ N e C hCΔ hCP => ?_⟩
  obtain ⟨hL64, hX_ge, hlogw_sq⟩ := hw₀ w hw
  set E := Nat.fib (2 * Δ + 2) - 1
  set E' := Nat.fib (2 * Δ + 2) - 2
  set X : ℝ := Real.log w / (131072 * (Δ : ℝ) * Real.log (Real.log w))
  set d := Nat.floor (X ^ ((E : ℝ) / (E' : ℝ)))
  have hdw : d ≤ w :=
    (floor_X_rpow_le_two_pow_half hΔ hL64 hlogw_sq).trans
      ((Nat.pow_le_pow_right two_pos (Nat.div_le_self _ 2)).trans
        (Nat.pow_log_le_self 2 (NeZero.ne w)))
  obtain ⟨G, hGP, hGnode, hGΔ⟩ :=
    SPFormula.exists_approximates_of_isProjection e (immVarEquiv w d) (F := C.toSPFormula)
      (by simpa only [SPCircuit.polynomial_toSPFormula] using hCP)
      (isProjection_imm_of_le hdw)
  have hF := fib_quant_formula_core hΔ hL64
    (log_div_four_le_natLog2 hL64 (Nat.div_le_self _ 2)) hX_ge rfl (immVarEquiv w d)
    (hGΔ.trans ((SPCircuit.productDepth_toSPFormula_le C).trans hCΔ)) hGP
  have hpow : (G.nodeCount : ℝ) ≤ ((C.wireCount + C.size + N + 1 : ℕ) : ℝ) ^ (2 * Δ + 1) := by
    exact_mod_cast hGnode.trans ((SPCircuit.nodeCount_toSPFormula_le_wireCount C).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))
  simpa only [div_div] using border_rpow_div_of_pow (Nat.succ_ne_zero _) (Nat.cast_nonneg _)
    (hF.trans hpow)

/-- Shared quantitative matrix-family border lower bound for `detFamily` and `permFamily`. -/
private theorem rpow_fib_le_wireCount_of_approximates_matrix_family
    (P : ∀ (K : Type u) [Field K] (m : ℕ), MvPolynomial (Fin (m * m)) K)
    (hP : ∀ (K : Type u) [Field K] {m d n : ℕ} [NeZero n],
      1 ≤ d → (d - 1) * n + 1 ≤ m → IsProjection (imm K n d) (P K m))
    {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    ∃ m₀ : ℕ, ∀ (K : Type u) [Field K] {m : ℕ}, m₀ ≤ m →
      ∀ C : SPCircuit K⸨X⸩ (m * m),
        C.productDepth ≤ Δ → Approximates C.polynomial (P K m) →
        (m : ℝ) ^ ((Real.log m / (131072 * (Δ : ℝ) * Real.log (Real.log m))) ^
          (1 / ((Nat.fib (2 * Δ + 2) - 2 : ℕ) : ℝ)) / (3072 * (2 * Δ + 1 : ℕ))) ≤
          (C.wireCount + C.size + m * m + 1 : ℕ) := by
  obtain ⟨m₀, hm₀⟩ := exists_fib_quant_threshold hΔ
  refine ⟨m₀, fun K _ m hm C hCΔ hCP => ?_⟩
  obtain ⟨hL64, hX_ge, hlogm_sq⟩ := hm₀ m hm
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, Nat.log_zero_right] at hL64; omega
  set E := Nat.fib (2 * Δ + 2) - 1
  set E' := Nat.fib (2 * Δ + 2) - 2
  set X : ℝ := Real.log m / (131072 * (Δ : ℝ) * Real.log (Real.log m))
  set d := Nat.floor (X ^ ((E : ℝ) / (E' : ℝ)))
  have hf_ge : 3 ≤ Nat.fib (2 * Δ + 2) :=
    (by decide : 3 ≤ Nat.fib 4).trans (Nat.fib_mono (by omega))
  have hE_ge : 2 ≤ E := by omega
  have hE'_ge : 1 ≤ E' := by omega
  have hE'_pos : (0 : ℝ) < E' := by exact_mod_cast (by omega : 0 < E')
  have hY_ge : (512 : ℝ) ^ E ≤ X ^ ((E : ℝ) / (E' : ℝ)) := by
    calc (512 : ℝ) ^ E = ((512 : ℝ) ^ E') ^ ((E : ℝ) / (E' : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
            mul_div_cancel₀ _ hE'_pos.ne']
      _ ≤ X ^ ((E : ℝ) / (E' : ℝ)) := Real.rpow_le_rpow (by positivity) hX_ge (by positivity)
  have hd1 : 1 ≤ d := by
    have h1 : (1 : ℝ) ≤ X ^ ((E : ℝ) / (E' : ℝ)) :=
      (by norm_num : (1 : ℝ) ≤ 512 ^ 1).trans
        ((pow_le_pow_right₀ (by norm_num) (by omega)).trans hY_ge)
    exact Nat.le_floor (by simpa only [Nat.cast_one] using h1)
  have hd_le_half : d ≤ 2 ^ (Nat.log 2 m / 2) := floor_X_rpow_le_two_pow_half hΔ hL64 hlogm_sq
  set n := m / d
  have h2half : 2 ^ (Nat.log 2 m / 2) ≤ n := by
    refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
    calc 2 ^ (Nat.log 2 m / 2) * d ≤ 2 ^ (Nat.log 2 m / 2) * 2 ^ (Nat.log 2 m / 2) :=
          Nat.mul_le_mul_left _ hd_le_half
      _ = 2 ^ (Nat.log 2 m / 2 + Nat.log 2 m / 2) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ Nat.log 2 m := Nat.pow_le_pow_right two_pos (by omega)
      _ ≤ m := Nat.pow_log_le_self 2 hm_pos.ne'
  have : NeZero n := ⟨by have := Nat.one_le_two_pow (n := Nat.log 2 m / 2); omega⟩
  have hsz : (d - 1) * n + 1 ≤ m := by
    have hmul : d * n ≤ m := Nat.mul_div_le m d
    have hsub : (d - 1) * n + n = d * n := by
      have : (d - 1) + 1 = d := by omega
      calc (d - 1) * n + n = ((d - 1) + 1) * n := by ring
        _ = d * n := by rw [this]
    have hn1 : 1 ≤ n := NeZero.pos n
    omega
  have hm_lt_n3 : m < n ^ 3 := by
    calc m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self one_lt_two m
      _ ≤ 2 ^ (3 * (Nat.log 2 m / 2)) := Nat.pow_le_pow_right two_pos (by omega)
      _ = (2 ^ (Nat.log 2 m / 2)) ^ 3 := by rw [pow_mul']
      _ ≤ n ^ 3 := Nat.pow_le_pow_left h2half 3
  have hn_lo : Real.log m / 4 ≤ (Nat.log 2 n : ℝ) :=
    log_div_four_le_natLog2 hL64 (Nat.le_log_of_pow_le one_lt_two h2half)
  have hCP_id : Approximates (rename (id : Fin (m * m) → Fin (m * m)) C.toSPFormula.polynomial)
      (P K m) := by
    simpa only [rename_id, AlgHom.id_apply, SPCircuit.polynomial_toSPFormula] using hCP
  obtain ⟨G, hGP, hGnode, hGΔ⟩ :=
    SPFormula.exists_approximates_of_isProjection id (immVarEquiv n d) hCP_id (hP K hd1 hsz)
  have hF := fib_quant_formula_core hΔ hL64 hn_lo hX_ge rfl (immVarEquiv n d)
    (hGΔ.trans ((SPCircuit.productDepth_toSPFormula_le C).trans hCΔ)) hGP
  have hm_le_n : (m : ℝ) ^ (X ^ (1 / (E' : ℝ)) / 3072) ≤ (n : ℝ) ^ (X ^ (1 / (E' : ℝ)) / 1024) := by
    have hX_nonneg : 0 ≤ X := le_trans (by positivity) hX_ge
    have h1 : (m : ℝ) ≤ (n : ℝ) ^ (3 : ℝ) := by
      rw [Real.rpow_ofNat]; exact_mod_cast hm_lt_n3.le
    calc (m : ℝ) ^ (X ^ (1 / (E' : ℝ)) / 3072)
        ≤ ((n : ℝ) ^ (3 : ℝ)) ^ (X ^ (1 / (E' : ℝ)) / 3072) :=
          Real.rpow_le_rpow (Nat.cast_nonneg m) h1 (by positivity)
      _ = (n : ℝ) ^ (X ^ (1 / (E' : ℝ)) / 1024) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg n)]; ring_nf
  have hpow : (G.nodeCount : ℝ) ≤ ((C.wireCount + C.size + m * m + 1 : ℕ) : ℝ) ^ (2 * Δ + 1) := by
    exact_mod_cast hGnode.trans ((SPCircuit.nodeCount_toSPFormula_le_wireCount C).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))
  simpa only [div_div] using border_rpow_div_of_pow (Nat.succ_ne_zero _) (Nat.cast_nonneg _)
    ((hm_le_n.trans hF).trans hpow)

/-- **Quantitative all-field unrestricted-pole border lower bound for `detFamily K`** with explicit
`log (log m)` denominator and Fibonacci exponent `1 / (Nat.fib (2 * Δ + 2) - 2)`. -/
theorem SPCircuit.rpow_fib_le_wireCount_of_approximates_detFamily {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    ∃ m₀ : ℕ, ∀ (K : Type u) [Field K] {m : ℕ}, m₀ ≤ m →
      ∀ C : SPCircuit K⸨X⸩ ((detFamily K).vars m),
        C.productDepth ≤ Δ → Approximates C.polynomial ((detFamily K).poly m) →
        (m : ℝ) ^ ((Real.log m / (131072 * (Δ : ℝ) * Real.log (Real.log m))) ^
          (1 / ((Nat.fib (2 * Δ + 2) - 2 : ℕ) : ℝ)) / (3072 * (2 * Δ + 1 : ℕ))) ≤
          (C.wireCount + C.size + (detFamily K).vars m + 1 : ℕ) :=
  rpow_fib_le_wireCount_of_approximates_matrix_family.{u}
    (fun K _ m => (detFamily K).poly m)
    (fun K _ _ _ _ _ hd1 hsz => isProjection_det_mono hsz (isProjection_imm_det (K := K) hd1)) hΔ

/-- **Quantitative all-field unrestricted-pole border lower bound for `permFamily K`** with explicit
`log (log m)` denominator and Fibonacci exponent `1 / (Nat.fib (2 * Δ + 2) - 2)` (all fields,
including `char K = 2`). -/
theorem SPCircuit.rpow_fib_le_wireCount_of_approximates_permFamily {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    ∃ m₀ : ℕ, ∀ (K : Type u) [Field K] {m : ℕ}, m₀ ≤ m →
      ∀ C : SPCircuit K⸨X⸩ ((permFamily K).vars m),
        C.productDepth ≤ Δ → Approximates C.polynomial ((permFamily K).poly m) →
        (m : ℝ) ^ ((Real.log m / (131072 * (Δ : ℝ) * Real.log (Real.log m))) ^
          (1 / ((Nat.fib (2 * Δ + 2) - 2 : ℕ) : ℝ)) / (3072 * (2 * Δ + 1 : ℕ))) ≤
          (C.wireCount + C.size + (permFamily K).vars m + 1 : ℕ) :=
  rpow_fib_le_wireCount_of_approximates_matrix_family.{u}
    (fun K _ m => (permFamily K).poly m)
    (fun K _ _ _ _ _ hd1 hsz =>
      isProjection_permanent_mono hsz (isProjection_imm_permanent (K := K) hd1)) hΔ

end QuantitativeCorollaries

end Cslib.Circuits.Arithmetic
