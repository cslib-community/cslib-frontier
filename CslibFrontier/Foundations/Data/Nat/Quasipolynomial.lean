/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
public import Mathlib.Data.Nat.NthRoot.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
import CslibFrontier.Foundations.Analysis.SpecialFunctions.NthRoot
import CslibFrontier.Foundations.Data.Nat.LogRpow
import CslibFrontier.Foundations.Data.Nat.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Quasipolynomial growth bounds on natural-valued functions

`Cslib.QuasipolynomiallyBounded f` expresses that `f(n) ≤ 2 ^ (a * (Nat.log 2 (n + 2) + 1) ^ p)`
for fixed natural numbers `a, p` and all `n : ℕ`. Shifting the logarithm argument by `2` and adding
`1` keeps the base strictly positive at `n = 0, 1` without side conditions.

The closure lemmas establish closure under polynomial growth, constants, sums, products, fixed
powers, and composition with quasipolynomial circuit-size envelopes
`n ↦ 2 ^ (c * (Nat.log 2 (f n + 2)) ^ k + c)`, together with eventual dominance by any stretched
exponential `2 ^ Nat.nthRoot r n` (`r > 0`).

## Main definitions

* `Cslib.QuasipolynomiallyBounded`: quasipolynomial growth `2 ^ (O((log₂(n + 2) + 1) ^ p))`.
* `Cslib.quasipolyBound`: concrete 1-parameter diagonal schedule
  `2 ^ (k * (⌊log₂(n + 2)⌋ + 1) ^ k)` for `QuasipolynomiallyBounded`.
* `Cslib.QuasiPolyBound`: for one number, the bound `a ≤ 2 ^ u ^ e`. With `u ≥ 2` these bounds are
  closed under sums, products and powers by raising the exponent, so no constants need to be
  tracked.

## Main results

* `Cslib.PolynomiallyBounded.exists_le_two_pow_log`, `Cslib.succ_pow_le_two_pow_two_mul_log`:
  polynomial bounds in terms of `2 ^ O(log₂(n + 2))`.
* `Cslib.eventually_mul_two_pow_mul_log_pow_le`, `Cslib.exists_mul_two_pow_log_pow_ge`:
  absorbing multiplicative constants and linear exponent factors into `2 ^ (log₂(n + 2)) ^ (k + 1)`.
* `Cslib.QuasipolynomiallyBounded.of_polynomiallyBounded`,
  `Cslib.QuasipolynomiallyBounded.const`, `Cslib.QuasipolynomiallyBounded.add`,
  `Cslib.QuasipolynomiallyBounded.mul`, `Cslib.QuasipolynomiallyBounded.pow`,
  `Cslib.QuasipolynomiallyBounded.comp_two_pow_log_pow`: closure rules.
* `Cslib.QuasipolynomiallyBounded.eventually_le_two_pow_log_pow`: eventual absorption into
  `2 ^ (log₂(n + 2)) ^ k`.
* `Cslib.eventually_two_pow_polylog_le_two_pow_nthRoot`,
  `Cslib.QuasipolynomiallyBounded.eventually_le_two_pow_nthRoot`: eventual dominance by
  `2 ^ Nat.nthRoot r n` for every `r > 0`.
* `Cslib.QuasipolynomiallyBounded.of_le`,
  `Cslib.QuasipolynomiallyBounded.comp`: closure under pointwise domination and under composition;
  `Cslib.QuasipolynomiallyBounded.exists_monotone`: a monotone bound of the same kind.
* `Cslib.QuasipolynomiallyBounded.exists_le_two_pow_log_succ`,
  `Cslib.QuasipolynomiallyBounded.of_le_two_pow_log_succ`: the bound with `log₂ n` in place of
  `log₂ (n + 2)`, in both directions.
* `Cslib.QuasipolynomiallyBounded.exists_le_mul_two_pow_nthRoot`: a multiple of
  `2 ^ Nat.nthRoot r n` bounds the function at every `n`.
* `Cslib.quasipolyBound_mono`, `Cslib.QuasipolynomiallyBounded.exists_le_quasipolyBound`:
  monotonicity and pointwise absorption into the 1-parameter schedule `quasipolyBound`.
-/

public section

namespace Cslib

open Filter

/-- A natural-valued function is quasipolynomially bounded when
`f n ≤ 2 ^ (a * (log₂(n + 2) + 1) ^ p)` for fixed `a, p : ℕ` and all `n : ℕ`. -/
@[expose] def QuasipolynomiallyBounded (f : ℕ → ℕ) : Prop :=
  ∃ a p : ℕ, ∀ n, f n ≤ 2 ^ (a * (Nat.log 2 (n + 2) + 1) ^ p)

/-- Every polynomially bounded function is bounded by `2 ^ (c * Nat.log 2 (n + 2) + c)` for a
fixed `c : ℕ`. -/
theorem PolynomiallyBounded.exists_le_two_pow_log {f : ℕ → ℕ} (hf : PolynomiallyBounded f) :
    ∃ c : ℕ, ∀ n, f n ≤ 2 ^ (c * Nat.log 2 (n + 2) + c) := by
  obtain ⟨c, k, hle⟩ := polynomiallyBounded_iff_le.1 hf
  refine ⟨c.size + k, fun n => (hle n).trans ?_⟩
  have hn1 : n + 1 ≤ 2 ^ (Nat.log 2 (n + 2) + 1) :=
    (Nat.le_succ (n + 1)).trans (Nat.lt_pow_succ_log_self Nat.one_lt_two (n + 2)).le
  have hpow : (n + 1) ^ k ≤ 2 ^ (k * (Nat.log 2 (n + 2) + 1)) := by
    simpa only [← pow_mul, mul_comm] using Nat.pow_le_pow_left hn1 k
  have hmul : c * (n + 1) ^ k ≤ 2 ^ (c.size + k * (Nat.log 2 (n + 2) + 1)) :=
    (Nat.mul_le_mul (Nat.lt_size_self c).le hpow).trans_eq (pow_add 2 _ _).symm
  exact hmul.trans (Nat.pow_le_pow_right Nat.one_lt_two.le (by nlinarith))

/-- Every polynomial power `(n + 1) ^ d` is bounded by `2 ^ (2 * d * Nat.log 2 (n + 2))`. -/
theorem succ_pow_le_two_pow_two_mul_log (n d : ℕ) :
    (n + 1) ^ d ≤ 2 ^ (2 * d * Nat.log 2 (n + 2)) := by
  have hlog1 : 1 ≤ Nat.log 2 (n + 2) := Nat.log_pos Nat.one_lt_two (by omega)
  have hn1 : n + 1 ≤ 2 ^ (Nat.log 2 (n + 2) + 1) :=
    (Nat.le_succ _).trans (Nat.lt_pow_succ_log_self Nat.one_lt_two (n + 2)).le
  calc (n + 1) ^ d
      ≤ (2 ^ (Nat.log 2 (n + 2) + 1)) ^ d := Nat.pow_le_pow_left hn1 d
    _ = 2 ^ (d * (Nat.log 2 (n + 2) + 1)) := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ 2 ^ (2 * d * Nat.log 2 (n + 2)) := Nat.pow_le_pow_right Nat.one_lt_two.le (by nlinarith)

/-- Eventual absorption: any `c * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k)` is eventually bounded by
`2 ^ ((Nat.log 2 (n + 2)) ^ (k + 1))`. -/
theorem eventually_mul_two_pow_mul_log_pow_le (c d k : ℕ) :
    ∀ᶠ n in atTop, c * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k) ≤ 2 ^ (Nat.log 2 (n + 2)) ^ (k + 1) := by
  filter_upwards [eventually_ge_atTop (2 ^ (c + d + 2))] with n hn
  have hlog : c + d + 2 ≤ Nat.log 2 (n + 2) :=
    (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega)).2 (hn.trans (by omega))
  set L := Nat.log 2 (n + 2)
  have hLk : 1 ≤ L ^ k := Nat.one_le_pow k L (by omega)
  have hexp : c + d * L ^ k ≤ L ^ (k + 1) := by
    have h1 : c ≤ c * L ^ k := Nat.le_mul_of_pos_right c hLk
    have h2 : (c + d) * L ^ k ≤ L * L ^ k := Nat.mul_le_mul_right _ (by omega)
    rw [pow_succ']
    nlinarith
  calc c * 2 ^ (d * L ^ k)
      ≤ 2 ^ c * 2 ^ (d * L ^ k) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 2 ^ (c + d * L ^ k) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ (L ^ (k + 1)) := Nat.pow_le_pow_right Nat.one_lt_two.le hexp

/-- Uniform absorption: any `c * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k)` is bounded at every `n` by
`C * 2 ^ ((Nat.log 2 (n + 2)) ^ (k + 1))`. -/
theorem exists_mul_two_pow_log_pow_ge (c d k : ℕ) :
    ∃ C : ℕ, ∀ n : ℕ,
      c * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k) ≤ C * 2 ^ (Nat.log 2 (n + 2)) ^ (k + 1) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (eventually_mul_two_pow_mul_log_pow_le c d k)
  refine ⟨max 1 (c * 2 ^ (d * (Nat.log 2 (N₀ + 2)) ^ k)), fun n => ?_⟩
  by_cases hn : N₀ ≤ n
  · exact (hN₀ n hn).trans (Nat.le_mul_of_pos_left _ (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
  · have hmono : Nat.log 2 (n + 2) ≤ Nat.log 2 (N₀ + 2) := Nat.log_mono_right (by omega)
    have hle : c * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k) ≤
        c * 2 ^ (d * (Nat.log 2 (N₀ + 2)) ^ k) :=
      Nat.mul_le_mul_left c (Nat.pow_le_pow_right Nat.one_lt_two.le
        (Nat.mul_le_mul_left d (Nat.pow_le_pow_left hmono k)))
    exact hle.trans ((le_max_right 1 _).trans (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow))

namespace QuasipolynomiallyBounded

/-- Every quasipolynomially bounded function is eventually bounded by
`2 ^ (Nat.log 2 (n + 2)) ^ k` for some `k`. -/
theorem eventually_le_two_pow_log_pow {f : ℕ → ℕ} (hf : QuasipolynomiallyBounded f) :
    ∃ k : ℕ, ∀ᶠ n in atTop, f n ≤ 2 ^ (Nat.log 2 (n + 2)) ^ k := by
  obtain ⟨a, p, ha⟩ := hf
  refine ⟨p + 1, ?_⟩
  filter_upwards [eventually_mul_two_pow_mul_log_pow_le 1 (a * 2 ^ p) p] with n hn
  have hL : 1 ≤ Nat.log 2 (n + 2) := Nat.log_pos Nat.one_lt_two (by omega)
  have hpow : (Nat.log 2 (n + 2) + 1) ^ p ≤ 2 ^ p * (Nat.log 2 (n + 2)) ^ p :=
    (Nat.pow_le_pow_left (by omega : Nat.log 2 (n + 2) + 1 ≤ 2 * Nat.log 2 (n + 2)) p).trans_eq
      (mul_pow ..)
  refine (ha n).trans ((Nat.pow_le_pow_right Nat.one_lt_two.le ?_).trans
    (by simpa only [one_mul] using hn))
  calc a * (Nat.log 2 (n + 2) + 1) ^ p ≤ a * (2 ^ p * (Nat.log 2 (n + 2)) ^ p) :=
        Nat.mul_le_mul_left a hpow
    _ = a * 2 ^ p * (Nat.log 2 (n + 2)) ^ p := by rw [mul_assoc]

/-- Every polynomially bounded function is quasipolynomially bounded. -/
theorem of_polynomiallyBounded {f : ℕ → ℕ} (hf : PolynomiallyBounded f) :
    QuasipolynomiallyBounded f := by
  obtain ⟨c, hle⟩ := hf.exists_le_two_pow_log
  refine ⟨c, 1, fun n => (hle n).trans (Nat.pow_le_pow_right Nat.one_lt_two.le ?_)⟩
  rw [pow_one]
  nlinarith

/-- Constant functions are quasipolynomially bounded. -/
theorem const (C : ℕ) : QuasipolynomiallyBounded (fun _ => C) :=
  of_polynomiallyBounded (by fun_prop)

/-- Pointwise sums of quasipolynomially bounded functions are quasipolynomially bounded. -/
theorem add {f g : ℕ → ℕ} (hf : QuasipolynomiallyBounded f) (hg : QuasipolynomiallyBounded g) :
    QuasipolynomiallyBounded (fun n => f n + g n) := by
  obtain ⟨af, pf, hfa⟩ := hf
  obtain ⟨ag, pg, hga⟩ := hg
  refine ⟨max af ag + 1, max pf pg, fun n => ?_⟩
  set L := Nat.log 2 (n + 2) + 1
  have hL : 1 ≤ L := Nat.succ_pos _
  have hLpow : 1 ≤ L ^ max pf pg := Nat.one_le_pow _ _ hL
  have h1 : f n ≤ 2 ^ (max af ag * L ^ max pf pg) :=
    (hfa n).trans (Nat.pow_le_pow_right Nat.one_lt_two.le
      (Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_right hL (le_max_left _ _))))
  have h2 : g n ≤ 2 ^ (max af ag * L ^ max pf pg) :=
    (hga n).trans (Nat.pow_le_pow_right Nat.one_lt_two.le
      (Nat.mul_le_mul (le_max_right _ _) (Nat.pow_le_pow_right hL (le_max_right _ _))))
  have hsum : f n + g n ≤ 2 ^ (max af ag * L ^ max pf pg + 1) := by
    rw [pow_succ]; omega
  exact hsum.trans (Nat.pow_le_pow_right Nat.one_lt_two.le (by nlinarith))

/-- Pointwise products of quasipolynomially bounded functions are quasipolynomially bounded. -/
theorem mul {f g : ℕ → ℕ} (hf : QuasipolynomiallyBounded f) (hg : QuasipolynomiallyBounded g) :
    QuasipolynomiallyBounded (fun n => f n * g n) := by
  obtain ⟨af, pf, hfa⟩ := hf
  obtain ⟨ag, pg, hga⟩ := hg
  refine ⟨af + ag, max pf pg, fun n => ?_⟩
  set L := Nat.log 2 (n + 2) + 1
  have hL : 1 ≤ L := Nat.succ_pos _
  have h1 : f n ≤ 2 ^ (af * L ^ max pf pg) :=
    (hfa n).trans (Nat.pow_le_pow_right Nat.one_lt_two.le
      (Nat.mul_le_mul_left af (Nat.pow_le_pow_right hL (le_max_left _ _))))
  have h2 : g n ≤ 2 ^ (ag * L ^ max pf pg) :=
    (hga n).trans (Nat.pow_le_pow_right Nat.one_lt_two.le
      (Nat.mul_le_mul_left ag (Nat.pow_le_pow_right hL (le_max_right _ _))))
  exact (Nat.mul_le_mul h1 h2).trans_eq (by rw [← pow_add, ← Nat.add_mul])

/-- Fixed powers of quasipolynomially bounded functions are quasipolynomially bounded. -/
theorem pow {f : ℕ → ℕ} (hf : QuasipolynomiallyBounded f) (e : ℕ) :
    QuasipolynomiallyBounded (fun n => (f n) ^ e) := by
  obtain ⟨a, p, ha⟩ := hf
  refine ⟨e * a, p, fun n => ?_⟩
  have h := Nat.pow_le_pow_left (ha n) e
  rwa [← pow_mul, mul_comm (a * _), ← mul_assoc] at h

/-- Composing a quasipolynomial circuit-size envelope `m ↦ 2 ^ (cE * (log₂(m + 2)) ^ kE + cE)` with
a quasipolynomially bounded function remains quasipolynomially bounded. -/
theorem comp_two_pow_log_pow {f : ℕ → ℕ} (hf : QuasipolynomiallyBounded f) (cE kE : ℕ) :
    QuasipolynomiallyBounded (fun n => 2 ^ (cE * (Nat.log 2 (f n + 2)) ^ kE + cE)) := by
  obtain ⟨a, p, ha⟩ := hf
  refine ⟨cE * (a + 2) ^ kE + cE, p * kE, fun n => Nat.pow_le_pow_right Nat.one_lt_two.le ?_⟩
  set L := Nat.log 2 (n + 2) + 1
  have hpow1 : 1 ≤ L ^ p := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hpow2 : 1 ≤ L ^ (p * kE) := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hlog_lt : Nat.log 2 (f n + 2) < a * L ^ p + 2 := by
    refine Nat.log_lt_of_lt_pow (by omega) ?_
    have h1 : 1 ≤ 2 ^ (a * L ^ p) := Nat.one_le_two_pow
    have hf' : f n ≤ 2 ^ (a * L ^ p) := ha n
    calc f n + 2 ≤ 2 ^ (a * L ^ p) + 2 * 2 ^ (a * L ^ p) := by omega
      _ < 2 ^ (a * L ^ p + 2) := by rw [pow_add]; omega
  have hlog : Nat.log 2 (f n + 2) ≤ (a + 2) * L ^ p := by nlinarith
  have hlk : (Nat.log 2 (f n + 2)) ^ kE ≤ (a + 2) ^ kE * L ^ (p * kE) := by
    calc (Nat.log 2 (f n + 2)) ^ kE
        ≤ ((a + 2) * L ^ p) ^ kE := Nat.pow_le_pow_left hlog kE
      _ = (a + 2) ^ kE * L ^ (p * kE) := by rw [mul_pow, ← pow_mul]
  nlinarith

end QuasipolynomiallyBounded

/-- Every quasipolynomial bound `2 ^ (C * (log₂(n + 2) + 1) ^ K)` is eventually dominated by
`2 ^ Nat.nthRoot r n` for any `r > 0`. -/
theorem eventually_two_pow_polylog_le_two_pow_nthRoot {r : ℕ} (hr : 0 < r) (C K : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      2 ^ (C * (Nat.log 2 (n + 2) + 1) ^ K) ≤ 2 ^ Nat.nthRoot r n := by
  have hlog := Nat.eventually_mul_log_add_pow_le_rpow (b := 2) Nat.one_lt_two 2 1 K
    (K := (C + 1 : ℝ)) (by positivity) (by positivity : (0 : ℝ) < (r : ℝ)⁻¹)
  filter_upwards [hlog] with n hln
  refine Nat.pow_le_pow_right Nat.one_lt_two.le ?_
  have hbase_ge : (1 : ℝ) ≤ ((Nat.log 2 (n + 2) : ℝ) + 1) ^ K :=
    one_le_pow₀ (by linarith [(Nat.cast_nonneg (Nat.log 2 (n + 2)) : (0 : ℝ) ≤ _)])
  have hreal : ((C * (Nat.log 2 (n + 2) + 1) ^ K : ℕ) : ℝ) + 1 ≤
      (n : ℝ) ^ ((r : ℝ)⁻¹) := by
    push_cast at hln ⊢
    nlinarith only [hln, hbase_ge]
  have hlt := Real.rpow_lt_natCast_nthRoot_add_one r n hr.ne'
  exact (Nat.cast_lt.mp (by linarith : ((C * (Nat.log 2 (n + 2) + 1) ^ K : ℕ) : ℝ) < _)).le

/-- Every quasipolynomially bounded function is eventually at most `2 ^ Nat.nthRoot r n` for any
`r > 0`. -/
theorem QuasipolynomiallyBounded.eventually_le_two_pow_nthRoot {f : ℕ → ℕ}
    (hf : QuasipolynomiallyBounded f) {r : ℕ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, f n ≤ 2 ^ Nat.nthRoot r n := by
  obtain ⟨a, p, ha⟩ := hf
  filter_upwards [eventually_two_pow_polylog_le_two_pow_nthRoot hr a p] with n hn
  exact (ha n).trans hn

/-- `log₂ (n + 2) ≤ log₂ n + 1`. -/
theorem log_add_two_le (n : ℕ) : Nat.log 2 (n + 2) ≤ Nat.log 2 n + 1 := by
  have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two n
  have h2 : 2 ≤ 2 ^ (Nat.log 2 n + 1) := by
    have := Nat.lt_two_pow_self (n := Nat.log 2 n + 1)
    omega
  have h3 : n + 2 < 2 ^ (Nat.log 2 n + 1 + 1) := by rw [pow_succ]; omega
  have := Nat.log_lt_of_lt_pow (by omega) h3
  omega

namespace QuasipolynomiallyBounded

/-- A function below a quasipolynomially bounded function is quasipolynomially bounded. -/
theorem of_le {f g : ℕ → ℕ} (hg : QuasipolynomiallyBounded g) (h : ∀ n, f n ≤ g n) :
    QuasipolynomiallyBounded f := by
  obtain ⟨a, q, hga⟩ := hg
  exact ⟨a, q, fun n => (h n).trans (hga n)⟩

/-- A quasipolynomially bounded function is below a monotone quasipolynomially bounded one. -/
theorem exists_monotone {f : ℕ → ℕ} (hf : QuasipolynomiallyBounded f) :
    ∃ t : ℕ → ℕ, Monotone t ∧ QuasipolynomiallyBounded t ∧ ∀ n, f n ≤ t n := by
  obtain ⟨a, p, ha⟩ := hf
  refine ⟨fun n => 2 ^ (a * (Nat.log 2 (n + 2) + 1) ^ p), fun x y hxy => ?_,
    ⟨a, p, fun _ => le_rfl⟩, ha⟩
  exact Nat.pow_le_pow_right Nat.one_lt_two.le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.add_le_add_right (Nat.log_mono_right (Nat.add_le_add_right hxy 2)) 1) _))

/-- A quasipolynomial bound with the logarithm of `n` rather than of `n + 2`:
`f n ≤ 2 ^ (c * (log₂ n + 1) ^ k)` for some `c` and `k`. -/
theorem exists_le_two_pow_log_succ {f : ℕ → ℕ} (hf : QuasipolynomiallyBounded f) :
    ∃ c k : ℕ, ∀ n, f n ≤ 2 ^ (c * (Nat.log 2 n + 1) ^ k) := by
  obtain ⟨a, p, ha⟩ := hf
  refine ⟨a * 2 ^ p, p, fun n => (ha n).trans (Nat.pow_le_pow_right Nat.one_lt_two.le ?_)⟩
  have h := Nat.pow_le_pow_left (show Nat.log 2 (n + 2) + 1 ≤ 2 * (Nat.log 2 n + 1) by
    have := log_add_two_le n
    omega) p
  rw [mul_pow] at h
  calc a * (Nat.log 2 (n + 2) + 1) ^ p ≤ a * (2 ^ p * (Nat.log 2 n + 1) ^ p) :=
        Nat.mul_le_mul_left _ h
    _ = a * 2 ^ p * (Nat.log 2 n + 1) ^ p := by ring

/-- The converse of `exists_le_two_pow_log_succ`. -/
theorem of_le_two_pow_log_succ {f : ℕ → ℕ} {c k : ℕ}
    (h : ∀ n, f n ≤ 2 ^ (c * (Nat.log 2 n + 1) ^ k)) : QuasipolynomiallyBounded f :=
  ⟨c, k, fun n => (h n).trans (Nat.pow_le_pow_right Nat.one_lt_two.le (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.log_mono_right (Nat.le_add_right n 2))) k)))⟩

/-- A quasipolynomially bounded function of a quasipolynomially bounded one is quasipolynomially
bounded. -/
theorem comp {f g : ℕ → ℕ} (hf : QuasipolynomiallyBounded f) (hg : QuasipolynomiallyBounded g) :
    QuasipolynomiallyBounded fun n => f (g n) := by
  obtain ⟨a, k, ha⟩ := hf
  refine of_le (comp_two_pow_log_pow hg (a * 2 ^ k) k) fun n => ?_
  refine (ha (g n)).trans (Nat.pow_le_pow_right Nat.one_lt_two.le ?_)
  set L := Nat.log 2 (g n + 2)
  have hL : 0 < L := Nat.log_pos Nat.one_lt_two (by omega)
  have h : (L + 1) ^ k ≤ 2 ^ k * L ^ k + 2 ^ k :=
    calc (L + 1) ^ k ≤ (2 * L) ^ k := Nat.pow_le_pow_left (by omega) k
      _ = 2 ^ k * L ^ k := mul_pow _ _ _
      _ ≤ 2 ^ k * L ^ k + 2 ^ k := Nat.le_add_right _ _
  calc a * (L + 1) ^ k ≤ a * (2 ^ k * L ^ k + 2 ^ k) := Nat.mul_le_mul_left _ h
    _ = a * 2 ^ k * L ^ k + a * 2 ^ k := by ring

/-- A quasipolynomially bounded function is below a multiple of `2 ^ Nat.nthRoot r n` at every
`n`, for every `r > 0`. -/
theorem exists_le_mul_two_pow_nthRoot {f : ℕ → ℕ} (hf : QuasipolynomiallyBounded f) {r : ℕ}
    (hr : 0 < r) : ∃ C, ∀ n, f n ≤ C * 2 ^ Nat.nthRoot r n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hf.eventually_le_two_pow_nthRoot hr)
  refine ⟨(Finset.range N).sup f + 1, fun n => ?_⟩
  have h1 : 1 ≤ 2 ^ Nat.nthRoot r n := Nat.one_le_two_pow
  rcases lt_or_ge n N with h | h
  · exact ((Finset.le_sup (Finset.mem_range.2 h)).trans (Nat.le_succ _)).trans
      (Nat.le_mul_of_pos_right _ h1)
  · exact (hN n h).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

end QuasipolynomiallyBounded

/-- Concrete 1-parameter quasipolynomial schedule `2 ^ (k * (⌊log₂(n + 2)⌋ + 1) ^ k)`: the
diagonal witness family (`a = p = k`) for `Cslib.QuasipolynomiallyBounded`, complementary to the
per-number predicate `Cslib.QuasiPolyBound`. -/
@[expose] def quasipolyBound (k n : ℕ) : ℕ :=
  2 ^ (k * (Nat.log 2 (n + 2) + 1) ^ k)

/-- `quasipolyBound k` is monotone in `n`. -/
theorem quasipolyBound_mono (k : ℕ) : Monotone (quasipolyBound k) := fun _ _ hxy =>
  Nat.pow_le_pow_right Nat.one_lt_two.le (Nat.mul_le_mul_left k
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_mono_right (Nat.add_le_add_right hxy 2)) 1)
      k))

/-- Every quasipolynomially bounded function is pointwise bounded by `quasipolyBound k` for some
`k`. -/
theorem QuasipolynomiallyBounded.exists_le_quasipolyBound {f : ℕ → ℕ}
    (hf : QuasipolynomiallyBounded f) : ∃ k : ℕ, ∀ n : ℕ, f n ≤ quasipolyBound k n := by
  obtain ⟨a, p, ha⟩ := hf
  refine ⟨max a p, fun n => (ha n).trans (Nat.pow_le_pow_right Nat.one_lt_two.le ?_)⟩
  exact Nat.mul_le_mul (le_max_left a p)
    (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right a p))

/-- `QuasiPolyBound u a e` says `a ≤ 2 ^ u ^ e`: `a` is quasi-polynomial of degree `e` in `u`. -/
@[expose] def QuasiPolyBound (u a e : ℕ) : Prop := a ≤ 2 ^ u ^ e

namespace QuasiPolyBound

variable {u a b e e₁ e₂ : ℕ}

/-- Twice the larger of two powers of `u ≥ 2` is below the next power. -/
private theorem pow_max_facts (hu : 2 ≤ u) (e₁ e₂ : ℕ) :
    u ^ e₁ ≤ u ^ max e₁ e₂ ∧ u ^ e₂ ≤ u ^ max e₁ e₂ ∧
      2 * u ^ max e₁ e₂ ≤ u ^ (max e₁ e₂ + 1) := by
  refine ⟨Nat.pow_le_pow_right (by omega) (le_max_left _ _),
    Nat.pow_le_pow_right (by omega) (le_max_right _ _), ?_⟩
  rw [pow_succ, mul_comm (u ^ _)]
  exact Nat.mul_le_mul_right _ hu

/-- Raising the exponent preserves a bound. -/
theorem mono (hu : 2 ≤ u) (h : QuasiPolyBound u a e₁) (he : e₁ ≤ e₂) :
    QuasiPolyBound u a e₂ :=
  h.trans (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by omega) he))

/-- A product of bounded numbers is bounded. -/
theorem mul (hu : 2 ≤ u) (ha : QuasiPolyBound u a e₁) (hb : QuasiPolyBound u b e₂) :
    QuasiPolyBound u (a * b) (max e₁ e₂ + 1) := by
  obtain ⟨h1, h2, h3⟩ := pow_max_facts hu e₁ e₂
  calc a * b ≤ 2 ^ u ^ e₁ * 2 ^ u ^ e₂ := Nat.mul_le_mul ha hb
    _ = 2 ^ (u ^ e₁ + u ^ e₂) := (pow_add _ _ _).symm
    _ ≤ 2 ^ u ^ (max e₁ e₂ + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- A sum of bounded numbers is bounded. -/
theorem add (hu : 2 ≤ u) (ha : QuasiPolyBound u a e₁) (hb : QuasiPolyBound u b e₂) :
    QuasiPolyBound u (a + b) (max e₁ e₂ + 1) := by
  obtain ⟨h1, h2, h3⟩ := pow_max_facts hu e₁ e₂
  have h4 : 1 ≤ u ^ max e₁ e₂ := Nat.one_le_pow _ _ (by omega)
  have h5 : 2 ^ u ^ e₁ ≤ 2 ^ u ^ max e₁ e₂ := Nat.pow_le_pow_right (by norm_num) h1
  have h6 : 2 ^ u ^ e₂ ≤ 2 ^ u ^ max e₁ e₂ := Nat.pow_le_pow_right (by norm_num) h2
  calc a + b ≤ 2 ^ u ^ max e₁ e₂ + 2 ^ u ^ max e₁ e₂ :=
        Nat.add_le_add (ha.trans h5) (hb.trans h6)
    _ = 2 ^ (u ^ max e₁ e₂ + 1) := by rw [pow_succ]; ring
    _ ≤ 2 ^ u ^ (max e₁ e₂ + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- A power of a bounded number is bounded. -/
theorem pow (hu : 2 ≤ u) (ha : QuasiPolyBound u a e) (d : ℕ) :
    QuasiPolyBound u (a ^ d) (e + d) := by
  calc a ^ d ≤ (2 ^ u ^ e) ^ d := Nat.pow_le_pow_left ha d
    _ = 2 ^ (d * u ^ e) := by rw [← pow_mul, mul_comm]
    _ ≤ 2 ^ u ^ (e + d) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_pow_le_pow_of_add_le hu (by omega))

/-- A constant is bounded. -/
theorem const (hu : 2 ≤ u) (c : ℕ) : QuasiPolyBound u c c :=
  ((Nat.lt_two_pow_self (n := c)).le).trans (Nat.pow_le_pow_right (by norm_num)
    ((Nat.lt_two_pow_self (n := c)).le.trans (Nat.pow_le_pow_left hu c)))

/-- A multiple of a quasi-polynomial bound is bounded. -/
theorem of_le_mul (hu : 2 ≤ u) {c : ℕ} (h : a ≤ c * 2 ^ u ^ e) :
    QuasiPolyBound u a (e + c) := by
  have h1 : c < 2 ^ c := Nat.lt_two_pow_self
  have h3 : 1 ≤ u ^ e := Nat.one_le_pow _ _ (by omega)
  have h4 : u ^ e + c ≤ u ^ (e + c) := by
    have hc1 : c + 1 ≤ u ^ c := h1.trans_le (Nat.pow_le_pow_left hu c)
    calc u ^ e + c ≤ (c + 1) * u ^ e := by nlinarith [Nat.mul_le_mul_left c h3]
      _ ≤ u ^ c * u ^ e := Nat.mul_le_mul_right _ hc1
      _ = u ^ (e + c) := by rw [pow_add, mul_comm]
  calc a ≤ c * 2 ^ u ^ e := h
    _ ≤ 2 ^ c * 2 ^ u ^ e := Nat.mul_le_mul_right _ h1.le
    _ = 2 ^ (u ^ e + c) := by rw [← pow_add, add_comm]
    _ ≤ 2 ^ u ^ (e + c) := Nat.pow_le_pow_right (by norm_num) h4

end QuasiPolyBound

end Cslib
