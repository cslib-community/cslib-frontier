/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
public import Mathlib.Data.Nat.Bits
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Size
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomials below `2 ^ Nat.nthRoot r n`

A polynomial in `n` is eventually at most `2 ^ Nat.nthRoot r n` for every `r > 0`, so a circuit or
a machine of size `2 ^ (n ^ (1 / r))` absorbs any polynomial overhead. The square of the root of
order `2 r` is eventually at most the root of order `r`, which absorbs a subexponential factor
`2 ^ (K * Nat.nthRoot (2 * r) n)` as well. The module is separate so that the few clients that
need it do not widen the import fan-out of a hub such as
`CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure`.

## Main results

* `Nat.mul_pow_succ_le_two_pow`: `C * (n + 1) ^ K ≤ 2 ^ (C.size + K * (log₂ (n + 1) + 1))`.
* `Nat.eventually_mul_pow_mul_two_pow_le_two_pow_nthRoot`: for `0 < r`, a polynomial times
  `2 ^ (K₂ * Nat.nthRoot (2 * r) n)` is eventually at most `2 ^ Nat.nthRoot r n`.
* `Nat.eventually_mul_pow_le_two_pow_nthRoot`: for `0 < r`, every polynomial is eventually at
  most `2 ^ Nat.nthRoot r n`.
* `Nat.eventually_two_pow_log_pow_le_two_pow_nthRoot`: for `0 < r`, if `V` is polynomially
  bounded and `S ≤ c * 2 ^ Nat.nthRoot ((k₀ + 1) * r) n`, then
  `2 ^ (c₀ * (log₂ (V + S) + 1) ^ k₀)` is eventually at most `2 ^ Nat.nthRoot r n`.
* `Nat.eventually_poly_two_pow_nthRoot_le_two_pow`: stretched-exponential domination
  `K * (2 ^ Nat.nthRoot (d_p + 2) (C_p * (n + 1) ^ d_p) + 1) ^ d_o ≤ 2 ^ n`.
-/

public section

open Filter

/-- **A polynomial below a power of two**:
`C * (n + 1) ^ K ≤ 2 ^ (C.size + K * (log₂ (n + 1) + 1))`, since `C < 2 ^ C.size` and
`n + 1 ≤ 2 ^ (log₂ (n + 1) + 1)`. -/
theorem Nat.mul_pow_succ_le_two_pow (C K n : ℕ) :
    C * (n + 1) ^ K ≤ 2 ^ (C.size + K * (Nat.log 2 (n + 1) + 1)) := by
  have hC : C ≤ 2 ^ C.size := (Nat.lt_size_self C).le
  have hn : n + 1 ≤ 2 ^ (Nat.log 2 (n + 1) + 1) :=
    (Nat.lt_pow_succ_log_self Nat.one_lt_two (n + 1)).le
  calc C * (n + 1) ^ K
      ≤ 2 ^ C.size * (2 ^ (Nat.log 2 (n + 1) + 1)) ^ K :=
        Nat.mul_le_mul hC (Nat.pow_le_pow_left hn K)
    _ = 2 ^ (C.size + K * (Nat.log 2 (n + 1) + 1)) := by
        rw [← pow_mul, pow_add, mul_comm (Nat.log 2 (n + 1) + 1) K]

/-- **A growth lemma for roots of order `2 r` and `r`.** For `0 < r`, a polynomial times
`2 ^ (K₂ * Nat.nthRoot (2 * r) n)` is eventually at most `2 ^ Nat.nthRoot r n`: the square of
the root of order `2 r` is at most the root of order `r`, and beats any linear function of it. -/
theorem Nat.eventually_mul_pow_mul_two_pow_le_two_pow_nthRoot {r : ℕ} (hr : 0 < r)
    (C K₁ K₂ : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      C * (n + 1) ^ K₁ * 2 ^ (K₂ * Nat.nthRoot (2 * r) n) ≤ 2 ^ Nat.nthRoot r n := by
  have h2r : 2 * r ≠ 0 := by omega
  filter_upwards [eventually_ge_atTop ((2 * r * K₁ + K₂ + (C.size + 2 * r * K₁) + 1) ^ (2 * r))]
    with n hn
  set a := Nat.nthRoot (2 * r) n
  have haT : 2 * r * K₁ + K₂ + (C.size + 2 * r * K₁) + 1 ≤ a := (Nat.le_nthRoot_iff h2r).2 hn
  have han : a ^ (2 * r) ≤ n := Nat.pow_nthRoot_le_iff.2 (Or.inl h2r)
  have hlt : n < (a + 1) ^ (2 * r) := Nat.lt_pow_nthRoot_add_one h2r n
  have hlog : Nat.log 2 (n + 1) < 2 * r * (a + 1) := by
    apply Nat.log_lt_of_lt_pow (by omega)
    calc n + 1 ≤ (a + 1) ^ (2 * r) := hlt
      _ < (2 ^ (a + 1)) ^ (2 * r) := Nat.pow_lt_pow_left Nat.lt_two_pow_self h2r
      _ = 2 ^ (2 * r * (a + 1)) := by rw [← pow_mul, mul_comm]
  have h1 : K₁ * (Nat.log 2 (n + 1) + 1) ≤ K₁ * (2 * r * (a + 1)) := Nat.mul_le_mul_left _ hlog
  have h3 : (2 * r * K₁ + K₂) * a + (C.size + 2 * r * K₁) ≤ a ^ 2 := by
    nlinarith [Nat.mul_le_mul_right a haT]
  have hexp : C.size + K₁ * (Nat.log 2 (n + 1) + 1) + K₂ * a ≤ a ^ 2 := by
    have : C.size + K₁ * (2 * r * (a + 1)) + K₂ * a =
        (2 * r * K₁ + K₂) * a + (C.size + 2 * r * K₁) := by ring
    linarith
  have hroot : a ^ 2 ≤ Nat.nthRoot r n := by
    refine (Nat.le_nthRoot_iff hr.ne').2 ?_
    calc (a ^ 2) ^ r = a ^ (2 * r) := by rw [← pow_mul]
      _ ≤ n := han
  calc C * (n + 1) ^ K₁ * 2 ^ (K₂ * a)
      ≤ 2 ^ (C.size + K₁ * (Nat.log 2 (n + 1) + 1)) * 2 ^ (K₂ * a) :=
        Nat.mul_le_mul_right _ (Nat.mul_pow_succ_le_two_pow C K₁ n)
    _ = 2 ^ (C.size + K₁ * (Nat.log 2 (n + 1) + 1) + K₂ * a) := (pow_add _ _ _).symm
    _ ≤ 2 ^ Nat.nthRoot r n := Nat.pow_le_pow_right (by norm_num) (hexp.trans hroot)

/-- Every polynomial is eventually at most `2 ^ Nat.nthRoot r n`, for `0 < r`. -/
theorem Nat.eventually_mul_pow_le_two_pow_nthRoot {r : ℕ} (hr : 0 < r) (C k : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * (n + 1) ^ k ≤ 2 ^ Nat.nthRoot r n :=
  (Nat.eventually_mul_pow_mul_two_pow_le_two_pow_nthRoot hr C k 0).mono fun n h => by
    simpa using h

/-- **A quasi-polynomial in a polynomial plus a root-exponential fits below `2 ^ Nat.nthRoot r n`**:
for `0 < r`, if `V ≤ a * (n + 1) ^ k` and `S ≤ c * 2 ^ Nat.nthRoot ((k₀ + 1) * r) n`, then
`2 ^ (c₀ * (log₂ (V + S) + 1) ^ k₀)` is eventually at most `2 ^ Nat.nthRoot r n`. -/
theorem Nat.eventually_two_pow_log_pow_le_two_pow_nthRoot {r : ℕ} (hr : 0 < r)
    (c₀ k₀ a c k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ V S : ℕ, V ≤ a * (n + 1) ^ k →
      S ≤ c * 2 ^ Nat.nthRoot ((k₀ + 1) * r) n →
      2 ^ (c₀ * (Nat.log 2 (V + S) + 1) ^ k₀) ≤ 2 ^ Nat.nthRoot r n := by
  have hR : 0 < (k₀ + 1) * r := Nat.mul_pos (Nat.succ_pos _) hr
  filter_upwards [Nat.eventually_mul_pow_le_two_pow_nthRoot hR 1 k,
    eventually_ge_atTop ((a + c + 1 + c₀ * 2 ^ k₀) ^ ((k₀ + 1) * r))] with n hpoly hn V S hV hS
  have htn : Nat.nthRoot ((k₀ + 1) * r) n ^ ((k₀ + 1) * r) ≤ n :=
    Nat.pow_nthRoot_le_iff.2 (Or.inl hR.ne')
  have hMt : a + c + 1 + c₀ * 2 ^ k₀ ≤ Nat.nthRoot ((k₀ + 1) * r) n :=
    (Nat.le_nthRoot_iff hR.ne').2 hn
  generalize Nat.nthRoot ((k₀ + 1) * r) n = t at hpoly hS htn hMt
  have hsum : V + S ≤ 2 ^ (a + c + t) := by
    rw [pow_add]
    calc V + S ≤ a * 2 ^ t + c * 2 ^ t :=
          Nat.add_le_add (hV.trans (Nat.mul_le_mul_left _ (by simpa using hpoly))) hS
      _ = (a + c) * 2 ^ t := (Nat.add_mul _ _ _).symm
      _ ≤ 2 ^ (a + c) * 2 ^ t := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  have hlog : Nat.log 2 (V + S) + 1 ≤ 2 * t := by
    have := (Nat.log_mono_right (b := 2) hsum).trans (Nat.log_pow (by norm_num) _).le
    omega
  have hexp : c₀ * (Nat.log 2 (V + S) + 1) ^ k₀ ≤ t ^ (k₀ + 1) :=
    calc c₀ * (Nat.log 2 (V + S) + 1) ^ k₀ ≤ c₀ * (2 * t) ^ k₀ :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog _)
      _ = c₀ * 2 ^ k₀ * t ^ k₀ := by rw [mul_pow, mul_assoc]
      _ ≤ t * t ^ k₀ := Nat.mul_le_mul_right _ (by omega)
      _ = t ^ (k₀ + 1) := by rw [pow_succ']
  refine Nat.pow_le_pow_right (by norm_num) ((Nat.le_nthRoot_iff hr.ne').2 ?_)
  calc (c₀ * (Nat.log 2 (V + S) + 1) ^ k₀) ^ r
      ≤ (t ^ (k₀ + 1)) ^ r := Nat.pow_le_pow_left hexp r
    _ = t ^ ((k₀ + 1) * r) := by rw [← pow_mul]
    _ ≤ n := htn

/-- **Stretched-exponential domination by `2 ^ n`**: for any fixed `C_p, d_p, K, d_o`,
`K * (2 ^ Nat.nthRoot (d_p + 2) (C_p * (n + 1) ^ d_p) + 1) ^ d_o ≤ 2 ^ n` for all
sufficiently large `n`. -/
theorem Nat.eventually_poly_two_pow_nthRoot_le_two_pow (C_p d_p K d_o : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      K * (2 ^ Nat.nthRoot (d_p + 2) (C_p * (n + 1) ^ d_p) + 1) ^ d_o ≤ 2 ^ n := by
  let D : ℕ := max d_o 1
  filter_upwards [eventually_ge_atTop
    (max (2 * (K.size + d_o) + 2) ((2 * D) ^ (d_p + 2) * C_p * 2 ^ d_p + 1))] with n hn
  have hB : 2 * (K.size + d_o) + 2 ≤ n := (le_max_left _ _).trans hn
  have hC : (2 * D) ^ (d_p + 2) * C_p * 2 ^ d_p + 1 ≤ n := (le_max_right _ _).trans hn
  set a := Nat.nthRoot (d_p + 2) (C_p * (n + 1) ^ d_p)
  have hpow_le : (2 * D * a) ^ (d_p + 2) ≤ n ^ (d_p + 2) := by
    have ha : a ^ (d_p + 2) ≤ C_p * (n + 1) ^ d_p :=
      Nat.pow_nthRoot_le (n := d_p + 2) (a := C_p * (n + 1) ^ d_p) (Or.inl (by omega))
    have h2n : (n + 1) ^ d_p ≤ 2 ^ d_p * n ^ d_p := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) d_p
    calc (2 * D * a) ^ (d_p + 2) = (2 * D) ^ (d_p + 2) * a ^ (d_p + 2) := mul_pow _ _ _
      _ ≤ (2 * D) ^ (d_p + 2) * (C_p * (2 ^ d_p * n ^ d_p)) :=
          Nat.mul_le_mul_left _ (ha.trans (Nat.mul_le_mul_left C_p h2n))
      _ = ((2 * D) ^ (d_p + 2) * C_p * 2 ^ d_p) * n ^ d_p := by ring
      _ ≤ n * n ^ d_p := Nat.mul_le_mul_right _ (by omega)
      _ ≤ n ^ 2 * n ^ d_p := Nat.mul_le_mul_right _ (by rw [sq]; exact Nat.le_mul_self n)
      _ = n ^ (d_p + 2) := by rw [← pow_add, Nat.add_comm]
  have h2Da : 2 * D * a ≤ n := (Nat.pow_le_pow_iff_left (by omega : d_p + 2 ≠ 0)).mp hpow_le
  have h1 : K * (2 ^ a + 1) ^ d_o ≤ 2 ^ (K.size + d_o * (a + 1)) := by
    rw [pow_add]
    refine Nat.mul_le_mul (Nat.lt_size_self K).le ?_
    calc (2 ^ a + 1) ^ d_o ≤ (2 ^ (a + 1)) ^ d_o :=
          Nat.pow_le_pow_left (by rw [pow_succ]; have := Nat.one_le_two_pow (n := a); omega) d_o
      _ = 2 ^ (d_o * (a + 1)) := by rw [← pow_mul, mul_comm]
  refine h1.trans (Nat.pow_le_pow_right two_pos ?_)
  have hdD : 2 * (d_o * a) ≤ n := by
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right a (Nat.mul_le_mul_left 2 (le_max_left d_o 1))).trans h2Da
  rw [Nat.mul_add, Nat.mul_one]
  omega
