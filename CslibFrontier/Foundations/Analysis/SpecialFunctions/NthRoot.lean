/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.NthRoot.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Tactic.Positivity

/-! # Real power bounds for `Nat.nthRoot` and real-exponent dominance

Sandwiches `(n : ℝ) ^ ((r : ℝ)⁻¹)` between `(Nat.nthRoot r n : ℝ)` and `(Nat.nthRoot r n : ℝ) + 1`
for `r ≠ 0` (`Nat.cast_nthRoot_le_rpow`, `Real.rpow_lt_natCast_nthRoot_add_one`), establishes
monotonicity `Nat.nthRoot_mono`, root-power composition `Nat.nthRoot_pow_le_nthRoot`, real ceiling
comparison `Nat.nthRoot_le_ceil_rpow`, rational-power floor reduction
`Nat.floor_rpow_div_natCast_eq_nthRoot_pow`, and the asymptotic power dominance lemma
`Real.eventually_mul_rpow_le_rpow`.
-/

public section

/-- For `r ≠ 0`, `Nat.nthRoot r` is monotone in its radicand. -/
theorem Nat.nthRoot_mono {r a b : ℕ} (hr : r ≠ 0) (hab : a ≤ b) :
    Nat.nthRoot r a ≤ Nat.nthRoot r b :=
  (Nat.le_nthRoot_iff hr).2 ((Nat.pow_nthRoot_le (Or.inl hr)).trans hab)

/-- For `k ≠ 0` and `s ≠ 0`, `Nat.nthRoot (k * s) n ^ k ≤ Nat.nthRoot s n`. -/
theorem Nat.nthRoot_pow_le_nthRoot {k s : ℕ} (hk : k ≠ 0) (hs : s ≠ 0) (n : ℕ) :
    Nat.nthRoot (k * s) n ^ k ≤ Nat.nthRoot s n := by
  rw [Nat.le_nthRoot_iff hs, ← pow_mul]
  exact Nat.pow_nthRoot_le_iff.2 (Or.inl (Nat.mul_ne_zero hk hs))

/-- For `r ≠ 0`, the integer `r`-th root `(Nat.nthRoot r n : ℝ)` is at most `(n : ℝ) ^ ((r : ℝ)⁻¹)`.
-/
theorem Nat.cast_nthRoot_le_rpow (r n : ℕ) (hr : r ≠ 0) :
    (Nat.nthRoot r n : ℝ) ≤ (n : ℝ) ^ ((r : ℝ)⁻¹) := by
  have h : (Nat.nthRoot r n : ℝ) ^ r ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_nthRoot_le (n := r) (a := n) (Or.inl hr)
  have h' := Real.rpow_le_rpow (by positivity) h (by positivity : (0 : ℝ) ≤ (r : ℝ)⁻¹)
  rwa [Real.pow_rpow_inv_natCast (by positivity) hr] at h'

/-- For `s ≠ 0` and `1 / s ≤ ε`, `Nat.nthRoot s n ≤ ⌈(n : ℝ) ^ ε⌉₊`. -/
theorem Nat.nthRoot_le_ceil_rpow {s : ℕ} (hs : s ≠ 0) {ε : ℝ} (hε : (1 : ℝ) / s ≤ ε)
    (n : ℕ) : Nat.nthRoot s n ≤ ⌈(n : ℝ) ^ ε⌉₊ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.nthRoot_zero_right hs]
  have h1 : (Nat.nthRoot s n : ℝ) ≤ (n : ℝ) ^ ((s : ℝ)⁻¹) := Nat.cast_nthRoot_le_rpow s n hs
  have h2 : (n : ℝ) ^ ((s : ℝ)⁻¹) ≤ (n : ℝ) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by simpa [one_div] using hε)
  exact_mod_cast (h1.trans h2).trans (Nat.le_ceil _)

/-- For `r ≠ 0`, `(n : ℝ) ^ ((r : ℝ)⁻¹)` is strictly less than `(Nat.nthRoot r n : ℝ) + 1`. -/
theorem Real.rpow_lt_natCast_nthRoot_add_one (r n : ℕ) (hr : r ≠ 0) :
    (n : ℝ) ^ ((r : ℝ)⁻¹) < (Nat.nthRoot r n : ℝ) + 1 := by
  have h : (n : ℝ) < ((Nat.nthRoot r n + 1 : ℕ) : ℝ) ^ r := by
    exact_mod_cast Nat.lt_pow_nthRoot_add_one hr n
  have h' := Real.rpow_lt_rpow (by positivity) h (by positivity : (0 : ℝ) < (r : ℝ)⁻¹)
  rwa [Real.pow_rpow_inv_natCast (by positivity) hr, Nat.cast_add, Nat.cast_one] at h'

/-- For any real exponents `a < b` and real constant `c`, `c * (n : ℝ) ^ a ≤ (n : ℝ) ^ b` holds
eventually as `n → ∞`. -/
theorem Real.eventually_mul_rpow_le_rpow {a b : ℝ} (hab : a < b) (c : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, c * (n : ℝ) ^ a ≤ (n : ℝ) ^ b := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop c, Filter.eventually_ge_atTop 1] with n hn h1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h1
  calc c * (n : ℝ) ^ a
      ≤ (n : ℝ) ^ (b - a) * (n : ℝ) ^ a :=
        mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hn0.le a)
    _ = (n : ℝ) ^ b := by rw [← Real.rpow_add hn0, sub_add_cancel]

/-- The floor of a natural number raised to a nonnegative rational power is an integer root. -/
theorem Nat.floor_rpow_div_natCast_eq_nthRoot_pow (p q n : ℕ) (hq : q ≠ 0) :
    ⌊(n : ℝ) ^ ((p : ℝ) / q)⌋₊ = Nat.nthRoot q (n ^ p) := by
  have heq : (((n ^ p : ℕ) : ℝ)) ^ ((q : ℝ)⁻¹) = (n : ℝ) ^ ((p : ℝ) / q) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), div_eq_mul_inv]
  rw [← heq, Nat.floor_eq_iff (by positivity)]
  exact ⟨Nat.cast_nthRoot_le_rpow q _ hq, Real.rpow_lt_natCast_nthRoot_add_one q _ hq⟩
