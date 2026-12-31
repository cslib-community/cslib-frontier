/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Nat.Size
import CslibFrontier.Foundations.Analysis.Asymptotics.GrowthDominance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Polynomial-versus-size and power dominance bounds on `ℕ`

Elementary eventual dominance inequalities on `ℕ` comparing polynomials in `Nat.size n` (binary
bit length) against `n`, and comparing polynomial factors in `n` and `Nat.size k` against `k ^ n`
for bases `k ≥ 2`.

## Main results

* `Cslib.Nat.exists_poly_add_size_le`: for every `C K : ℕ`, there is a constant `C₀ ≥ 1` such that
  `C * (s + n.size + 1) ^ K ≤ n` whenever `C₀ * (s + 1) ^ K ≤ n`.
* `Cslib.Nat.exists_poly_mul_size_le_pow`: for every `C K D : ℕ`, there is a threshold `N₀` such
  that `C * (n + 1) ^ K * (k.size + 1) ^ D ≤ k ^ n` for all `n ≥ N₀` and `k ≥ 2`.

## References

* Growth threshold shapes motivated by recursive compression bounds informed by Thomas Vidick,
  `https://github.com/vidick/MIPRE-formalization` (commit
  `5926bdff5db621f44682a101007ef2fe3ae8d970`, Apache-2.0; architectural/math reference only, no
  code copied).
-/

public section

namespace Cslib.Nat

open Filter

private theorem exists_poly_size_le_self (C K : ℕ) :
    ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → C * (n.size + 1) ^ K ≤ n := by
  have hEv := tendsto_natCast_atTop_atTop.eventually
    (Real.eventually_mul_log_rpow_le_rpow (C * 4 ^ K : ℝ) (K : ℝ) one_pos)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hEv
  refine ⟨max N 4, fun n hn => ?_⟩
  have hn4 : 4 ≤ n := (le_max_right N 4).trans hn
  have hsz : 3 ≤ n.size := Nat.lt_size.mpr (by omega : 2 ^ 2 ≤ n)
  have h2k : (2 : ℝ) ^ (n.size - 1) ≤ n := by exact_mod_cast Nat.lt_size.mp (by omega)
  have hlog_ge : (n.size - 1 : ℕ) * Real.log 2 ≤ Real.log n := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ (n.size - 1)) h2k
    simpa only [Real.log_pow] using h
  have h1log : (1 : ℝ) ≤ Real.log n := by
    have h4 : (2 : ℝ) ^ 2 ≤ n := by
      norm_num
      exact_mod_cast hn4
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 2) h4
    rw [Real.log_pow, Nat.cast_ofNat] at h
    linarith [Cslib.ForMathlib.Real.half_le_log_two]
  have hlin : (n.size : ℝ) + 1 ≤ 4 * Real.log n := by
    have hcast : ((n.size - 1 : ℕ) : ℝ) = (n.size : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n.size), Nat.cast_one]
    rw [hcast] at hlog_ge
    nlinarith [Cslib.ForMathlib.Real.half_le_log_two]
  have hdom : (C * 4 ^ K : ℝ) * Real.log n ^ K ≤ n := by
    simpa only [Function.comp_apply, Real.rpow_natCast, Real.rpow_one] using
      hN n ((le_max_left N 4).trans hn)
  have hreal : (C : ℝ) * ((n.size : ℝ) + 1) ^ K ≤ n := by
    calc (C : ℝ) * ((n.size : ℝ) + 1) ^ K
        ≤ (C : ℝ) * (4 * Real.log n) ^ K :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlin K) (Nat.cast_nonneg C)
      _ = (C * 4 ^ K : ℝ) * Real.log n ^ K := by rw [mul_pow, mul_assoc]
      _ ≤ n := hdom
  exact_mod_cast hreal

/-- For every `C K : ℕ`, there is a polynomial threshold constant `C₀ ≥ 1` such that
`C * (s + n.size + 1) ^ K ≤ n` whenever `C₀ * (s + 1) ^ K ≤ n`. -/
theorem exists_poly_add_size_le (C K : ℕ) :
    ∃ C₀ : ℕ, 1 ≤ C₀ ∧ ∀ s n : ℕ, C₀ * (s + 1) ^ K ≤ n → C * (s + n.size + 1) ^ K ≤ n := by
  obtain ⟨N₀, hN₀⟩ := exists_poly_size_le_self (C * 2 ^ K) K
  let C₀ := max (max (C * 2 ^ K) N₀) 1
  refine ⟨C₀, le_max_right _ _, fun s n hn => ?_⟩
  have h1 : 1 ≤ (s + 1) ^ K := Nat.one_le_pow K (s + 1) (Nat.succ_pos s)
  have hNle : N₀ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans
    ((Nat.le_mul_of_pos_right C₀ h1).trans hn)
  rcases le_total (s + 1) n.size with hle | hle
  · calc C * (s + n.size + 1) ^ K
        ≤ C * (2 * (n.size + 1)) ^ K :=
          Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) K)
      _ = C * 2 ^ K * (n.size + 1) ^ K := by rw [Nat.mul_pow, Nat.mul_assoc]
      _ ≤ n := hN₀ n hNle
  · calc C * (s + n.size + 1) ^ K
        ≤ C * (2 * (s + 1)) ^ K :=
          Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) K)
      _ = C * 2 ^ K * (s + 1) ^ K := by rw [Nat.mul_pow, Nat.mul_assoc]
      _ ≤ C₀ * (s + 1) ^ K :=
          Nat.mul_le_mul_right _ ((le_max_left _ _).trans (le_max_left _ _))
      _ ≤ n := hn

/-- For every `C K D : ℕ`, there is a threshold `N₀` such that
`C * (n + 1) ^ K * (k.size + 1) ^ D ≤ k ^ n` for all `n ≥ N₀` and `k ≥ 2`. -/
theorem exists_poly_mul_size_le_pow (C K D : ℕ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ k ≥ 2, C * (n + 1) ^ K * (k.size + 1) ^ D ≤ k ^ n := by
  obtain ⟨N, hN⟩ := exists_poly_size_le_self (C * 4 ^ K) K
  refine ⟨max (N.size + 4 * D + 2) 2, fun n hn k hk => ?_⟩
  set e₁ := n - 2 * D
  have h2pow : N ≤ 2 ^ e₁ :=
    (Nat.lt_size_self N).le.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hsz : (2 ^ e₁).size = e₁ + 1 := Nat.size_pow
  have h1_raw : C * 4 ^ K * (e₁ + 2) ^ K ≤ 2 ^ e₁ := by
    have h := hN (2 ^ e₁) h2pow
    rwa [hsz] at h
  have hpart1 : C * (n + 1) ^ K ≤ k ^ e₁ := by
    calc C * (n + 1) ^ K
        ≤ C * (4 * (e₁ + 2)) ^ K :=
          Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) K)
      _ = C * 4 ^ K * (e₁ + 2) ^ K := by rw [Nat.mul_pow, Nat.mul_assoc]
      _ ≤ 2 ^ e₁ := h1_raw
      _ ≤ k ^ e₁ := Nat.pow_le_pow_left hk e₁
  have hpart2 : (k.size + 1) ^ D ≤ k ^ (2 * D) := by
    have hk2 : k.size + 1 ≤ k ^ 2 := by
      have hks : k.size ≤ k := _root_.Nat.size_le.mpr _root_.Nat.lt_two_pow_self
      nlinarith
    calc (k.size + 1) ^ D ≤ (k ^ 2) ^ D := Nat.pow_le_pow_left hk2 D
      _ = k ^ (2 * D) := (Nat.pow_mul k 2 D).symm
  calc C * (n + 1) ^ K * (k.size + 1) ^ D
      ≤ k ^ e₁ * k ^ (2 * D) := Nat.mul_le_mul hpart1 hpart2
    _ = k ^ (e₁ + 2 * D) := (Nat.pow_add k e₁ (2 * D)).symm
    _ = k ^ n := by rw [Nat.sub_add_cancel (by omega)]

end Cslib.Nat
