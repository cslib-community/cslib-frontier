/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.Nat.PolynomialBound
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Filter.AtTopBot.Basic
import CslibFrontier.Foundations.Data.Nat.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quasi-polynomial bounds

A function `s : ℕ → ℕ` is quasi-polynomially bounded when `s n ≤ 2 ^ (c (log₂ n + 1) ^ k)` for
some `c` and `k`, the sizes `2 ^ (log n) ^ O(1)` of quasi-polynomial time and circuits
[MurrayWilliams2018].

## Main definitions

* `Cslib.QuasiPolynomiallyBounded`: a quasi-polynomially bounded function.

## Main results

* `Cslib.PolynomiallyBounded.exists_le_two_pow_log`: a polynomial bound is a quasi-polynomial one of
  degree one.
* `Cslib.QuasiPolynomiallyBounded.eventually_le_two_pow_nthRoot`: a quasi-polynomially bounded
  function is eventually below `2 ^ Nat.nthRoot r n`, for every `r > 0`.

## References

* [C. D. Murray, R. R. Williams, *Circuit lower bounds for nondeterministic quasi-polytime: an
  easy witness lemma for NP and NQP*][MurrayWilliams2018]
-/

open Filter

@[expose] public section

namespace Cslib

/-- A polynomially bounded function is below `2 ^ (c (log₂ n + 1))` for some `c`. -/
theorem PolynomiallyBounded.exists_le_two_pow_log {s : ℕ → ℕ} (hs : PolynomiallyBounded s) :
    ∃ c : ℕ, ∀ n, s n ≤ 2 ^ (c * (Nat.log 2 n + 1)) := by
  obtain ⟨a, b, h⟩ := polynomiallyBounded_iff_le.mp hs
  refine ⟨a + b, fun n => (h n).trans ?_⟩
  have hn : n + 1 ≤ 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  calc a * (n + 1) ^ b ≤ 2 ^ a * (2 ^ (Nat.log 2 n + 1)) ^ b :=
        Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hn b)
    _ = 2 ^ (a + (Nat.log 2 n + 1) * b) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ ((a + b) * (Nat.log 2 n + 1)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

/-- `s` is quasi-polynomially bounded: `s n ≤ 2 ^ (c * (log₂ n + 1) ^ k)` for some `c` and `k`. -/
def QuasiPolynomiallyBounded (s : ℕ → ℕ) : Prop :=
  ∃ c k : ℕ, ∀ n, s n ≤ 2 ^ (c * (Nat.log 2 n + 1) ^ k)

namespace QuasiPolynomiallyBounded

variable {s t p : ℕ → ℕ}

/-- A function below a quasi-polynomially bounded one is quasi-polynomially bounded. -/
theorem of_le (ht : QuasiPolynomiallyBounded t) (h : ∀ n, s n ≤ t n) :
    QuasiPolynomiallyBounded s := by
  obtain ⟨c, k, hc⟩ := ht
  exact ⟨c, k, fun n => (h n).trans (hc n)⟩

/-- A constant is quasi-polynomially bounded. -/
theorem const (a : ℕ) : QuasiPolynomiallyBounded fun _ => a :=
  ⟨a, 0, fun _ => by simpa using (Nat.lt_two_pow_self (n := a)).le⟩

/-- A polynomially bounded function is quasi-polynomially bounded. -/
theorem of_polynomiallyBounded (hs : PolynomiallyBounded s) : QuasiPolynomiallyBounded s :=
  let ⟨c, h⟩ := hs.exists_le_two_pow_log
  ⟨c, 1, fun n => by simpa only [pow_one] using h n⟩

/-- Sums of quasi-polynomially bounded functions are quasi-polynomially bounded. -/
theorem add (hs : QuasiPolynomiallyBounded s) (ht : QuasiPolynomiallyBounded t) :
    QuasiPolynomiallyBounded fun n => s n + t n := by
  obtain ⟨c, k, h⟩ := hs
  obtain ⟨d, l, h'⟩ := ht
  refine ⟨c + d + 1, max k l, fun n => ?_⟩
  have hL : 1 ≤ Nat.log 2 n + 1 := Nat.le_add_left 1 _
  have hk := Nat.pow_le_pow_right hL (le_max_left k l)
  have hl := Nat.pow_le_pow_right hL (le_max_right k l)
  have hm : 1 ≤ (Nat.log 2 n + 1) ^ max k l := Nat.one_le_pow _ _ hL
  have h1 : s n ≤ 2 ^ (c * (Nat.log 2 n + 1) ^ max k l) :=
    (h n).trans (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hk))
  have h2 : t n ≤ 2 ^ (d * (Nat.log 2 n + 1) ^ max k l) :=
    (h' n).trans (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hl))
  generalize (Nat.log 2 n + 1) ^ max k l = X at *
  have h3 : 2 ^ (c * X) ≤ 2 ^ (c * X + d * X) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)
  have h4 : 2 ^ (d * X) ≤ 2 ^ (c * X + d * X) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _)
  calc s n + t n ≤ 2 ^ (c * X + d * X + 1) := by rw [pow_succ]; omega
    _ ≤ 2 ^ ((c + d + 1) * X) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

/-- Products of quasi-polynomially bounded functions are quasi-polynomially bounded. -/
theorem mul (hs : QuasiPolynomiallyBounded s) (ht : QuasiPolynomiallyBounded t) :
    QuasiPolynomiallyBounded fun n => s n * t n := by
  obtain ⟨c, k, h⟩ := hs
  obtain ⟨d, l, h'⟩ := ht
  refine ⟨c + d, max k l, fun n => (Nat.mul_le_mul (h n) (h' n)).trans ?_⟩
  have hL : 1 ≤ Nat.log 2 n + 1 := Nat.le_add_left 1 _
  rw [← pow_add, add_mul]
  exact Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL (le_max_left k l)))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL (le_max_right k l))))

/-- Powers of a quasi-polynomially bounded function are quasi-polynomially bounded. -/
theorem pow (hs : QuasiPolynomiallyBounded s) (d : ℕ) :
    QuasiPolynomiallyBounded fun n => s n ^ d := by
  obtain ⟨c, k, h⟩ := hs
  refine ⟨c * d, k, fun n => (Nat.pow_le_pow_left (h n) d).trans_eq ?_⟩
  rw [← pow_mul]
  ring_nf

/-- A quasi-polynomially bounded function of a polynomially bounded one is quasi-polynomially
bounded. -/
theorem comp (hs : QuasiPolynomiallyBounded s) (hp : PolynomiallyBounded p) :
    QuasiPolynomiallyBounded fun n => s (p n) := by
  obtain ⟨c, k, h⟩ := hs
  obtain ⟨a, b, h'⟩ := polynomiallyBounded_iff_le.mp hp
  refine ⟨c * (a + b + 2) ^ k, k, fun n => (h (p n)).trans (Nat.pow_le_pow_right (by norm_num) ?_)⟩
  have hn : n + 1 ≤ 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  have hpn : p n ≤ 2 ^ (a + (Nat.log 2 n + 1) * b) := by
    calc p n ≤ a * (n + 1) ^ b := h' n
      _ ≤ 2 ^ a * (2 ^ (Nat.log 2 n + 1)) ^ b :=
          Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hn b)
      _ = 2 ^ (a + (Nat.log 2 n + 1) * b) := by rw [← pow_mul, ← pow_add]
  have hlog : Nat.log 2 (p n) + 1 ≤ (a + b + 2) * (Nat.log 2 n + 1) := by
    have := (Nat.log_mono_right (b := 2) hpn).trans (Nat.log_pow (by norm_num) _).le
    nlinarith
  rw [mul_assoc, ← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog k)

/-- A quasi-polynomially bounded function is eventually below `2 ^ Nat.nthRoot r n`, for every
`r > 0`. -/
theorem eventually_le_two_pow_nthRoot (hs : QuasiPolynomiallyBounded s) {r : ℕ} (hr : 0 < r) :
    ∀ᶠ n in atTop, s n ≤ 2 ^ Nat.nthRoot r n := by
  obtain ⟨c, k, h⟩ := hs
  filter_upwards [eventually_ge_atTop (2 ^ (2 * c ^ r + 4 * (k * r + 2) ^ 2))] with n hn
  refine (h n).trans (Nat.pow_le_pow_right (by norm_num) ((Nat.le_nthRoot_iff hr.ne').2 ?_))
  have hn0 : n ≠ 0 := by
    have := Nat.one_le_two_pow (n := 2 * c ^ r + 4 * (k * r + 2) ^ 2)
    omega
  have hL : 2 * c ^ r + 4 * (k * r + 2) ^ 2 ≤ Nat.log 2 n :=
    (Nat.le_log_iff_pow_le (by norm_num) hn0).2 hn
  have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn0
  have hbig : (Nat.log 2 n + 1) ^ (k * r + 2) ≤ 2 ^ (Nat.log 2 n + 1) :=
    Nat.pow_le_two_pow (by omega) (by omega)
  have hstep : 2 * c ^ r * (Nat.log 2 n + 1) ^ (k * r) ≤ (Nat.log 2 n + 1) ^ (k * r + 2) := by
    rw [pow_add, mul_comm ((Nat.log 2 n + 1) ^ (k * r))]
    refine Nat.mul_le_mul_right _ ?_
    have : Nat.log 2 n + 1 ≤ (Nat.log 2 n + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
    omega
  have htwo : 2 ^ (Nat.log 2 n + 1) = 2 * 2 ^ Nat.log 2 n := pow_succ' 2 _
  rw [mul_pow, ← pow_mul]
  rw [mul_assoc] at hstep
  omega

/-- A quasi-polynomially bounded function is below a multiple of `2 ^ Nat.nthRoot r n` at every
`n`, for every `r > 0`. -/
theorem exists_le_mul_two_pow_nthRoot (hs : QuasiPolynomiallyBounded s) {r : ℕ} (hr : 0 < r) :
    ∃ C, ∀ n, s n ≤ C * 2 ^ Nat.nthRoot r n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hs.eventually_le_two_pow_nthRoot hr)
  refine ⟨(Finset.range N).sup s + 1, fun n => ?_⟩
  have h1 : 1 ≤ 2 ^ Nat.nthRoot r n := Nat.one_le_two_pow
  rcases lt_or_ge n N with h | h
  · exact ((Finset.le_sup (Finset.mem_range.2 h)).trans (Nat.le_succ _)).trans
      (Nat.le_mul_of_pos_right _ h1)
  · exact (hN n h).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

/-- A quasi-polynomially bounded function is below a monotone one. -/
theorem exists_monotone (hs : QuasiPolynomiallyBounded s) :
    ∃ t : ℕ → ℕ, Monotone t ∧ QuasiPolynomiallyBounded t ∧ ∀ n, s n ≤ t n := by
  obtain ⟨c, k, h⟩ := hs
  refine ⟨fun n => 2 ^ (c * (Nat.log 2 n + 1) ^ k), fun a b hab => ?_, ⟨c, k, fun _ => le_rfl⟩, h⟩
  exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_mono_right hab) 1) _))

end QuasiPolynomiallyBounded

end Cslib
